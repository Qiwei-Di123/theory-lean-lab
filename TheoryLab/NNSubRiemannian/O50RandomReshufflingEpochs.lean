import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O49NonQuadraticCriticalBatch

/-!
# O50 (`O-4` | `O49 × D04 × O37`):
# Stateful Random-Reshuffling (RR) Epochs: Exact Permutation-Prefix Variance,
# Mishchenko–Khaled–Richtárik Non-Convex `μ`-PL `Õ(1/(K² n))` Convergence
# & Sharp `RR` vs. `WR-SGD` vs. Fixed-Order Cyclic Separation

Closes the first core open gap of `FRAMEWORK.md` **`O-4`** (*"open: stateful random-reshuffling
epochs"*), directly extending `O49NonQuadraticCriticalBatch` from fresh i.i.d. / without-replacement
single-step sampling to full **stateful `n`-step epoch trajectories** over all `(n!)^K`
sequences of permutations `π₁, ..., π_K ∈ Equiv.Perm (Fin n)`:

1. **Exact Permutation-Prefix Variance & Epoch Sum Identities
   (`rr_prefix_variance_and_decomp`, `rr_epoch_prefix_sums`)**:
   - On ANY real inner product space `E`, for ANY `n ≥ 2`, `g : Fin n → E`, and `0 ≤ k ≤ n`:
     `𝔼_{π ~ S_n}[‖∑_{j < k} (g_{π(j)} - μ)‖²] = (k(n - k)/(n - 1)) · empVar g`
     (exact `0` epoch cancellation at `k = n`!), proved directly via symmetric `Equiv.swap`
     fiber counting (`(n - 1)!` and `(n - 2)!`);
   - Exact uncentered prefix decomposition `k² ‖μ‖² + (k(n - k)/(n - 1)) · empVar g`;
   - Exact closed-form epoch sum `∑_{k=0}^{n-1} k(n - k)/(n - 1) = n(n + 1)/6 ≤ n²/3`.
2. **Mishchenko–Khaled–Richtárik (2020) One-Epoch & Multi-Epoch Non-Convex `μ`-PL Theory
   (`rr_one_epoch_descent_pl`, `rr_multi_epoch_global_conv_pl`,
   `rr_tuned_rate_pl`)**:
   - For ANY finite sum `f = (1/n) ∑ f_i` with individual `L`-smoothness (`O49.IsLSmooth`),
     global `μ`-PL (`O49.IsMuPL`, **no convexity assumed!**), and gradient variance `≤ σ²`:
     for ALL `0 < η ≤ 1 / (2 L n)`,
     `𝔼_{π ~ S_n}[f(x_n) - f_*] ≤ (1 - μ η n / 2)(f(x₀) - f_*) + (4/9) η³ L² n² σ²`;
   - Exact recursive `K`-epoch unrolling over all `(n!)^K` trajectories:
     `𝔼[f(x_K) - f_*] ≤ (1 - μ η n / 2)^K (f(x₀) - f_*) + (8/9) η² L² n σ² / μ`;
   - Tuned schedule `η = min (1 / (2 L n)) (2 log(K² n) / (μ n K))` proving the explicit
     non-asymptotic **`Õ(e^{-μ K / (4 L)} Δ₀ + L² σ² (log(K² n))² / (μ³ K² n))`** rate!
3. **Strict `RR` vs. `WR-SGD` vs. Fixed-Cyclic-Order Separations
   (`rr_vs_wr_vs_cyclic_quadratic_witness`, `nonconvex_pl_rr_epoch_witness`)**:
   - Exact `n = 2` quadratic (`f₀ = ½(x - 1)²`, `f₁ = ½(x + 1)²`, `σ² = 1, L = μ = 1, x₀ = 0`):
     `𝔼_RR[f(x₂) - f_*] = ½ η⁴` vs `𝔼_WR[f(x₂) - f_*] = η²(1 - η + ½ η²)` (strict ratio
     `η² / (2 - 2η + η²) < 1` for all `0 < η < 1`, unbounded `Θ(1/η²)` advantage!), while
     fixed cyclic order `(0, 1)` (without reshuffling!) gets trapped at biased fixed point
     `x_* = -η / (2 - η)` with permanent loss `½ (η / (2 - η))² > ½ η⁴` for ALL `0 < η < 1`!
   - Genuine **strictly non-convex** `μ`-PL `n = 2` finite-sum witness
     (`f₀(x) = 2 O49.nonconvexPLObj x + x`, `f₁(x) = 2 O49.nonconvexPLObj x - x`, `σ² = 1`)
     discharging `rr_tuned_rate_pl` for ALL `K ≥ 1`.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian.O49NonQuadCritBatch

namespace TheoryLab.NNSubRiemannian.O50RandomReshuffling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Uniform Expectation Over `Equiv.Perm (Fin n)` & Exact Prefix Variance -/

/-- Exact uniform expectation over all `n!` permutations of `Fin n`. -/
noncomputable def permExpect {n : ℕ} (φ : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), φ π) / (Nat.factorial n : ℝ)

lemma permExpect_const {n : ℕ} (c : ℝ) :
    permExpect (n := n) (fun _ => c) = c := by
  unfold permExpect
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Nat.factorial n : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_div_cancel_left₀ _ hfac]

lemma permExpect_mono {n : ℕ} {φ₁ φ₂ : Equiv.Perm (Fin n) → ℝ} (h : ∀ π, φ₁ π ≤ φ₂ π) :
    permExpect φ₁ ≤ permExpect φ₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => h π) (Nat.cast_nonneg _)

lemma permExpect_add {n : ℕ} (φ₁ φ₂ : Equiv.Perm (Fin n) → ℝ) :
    permExpect (fun π => φ₁ π + φ₂ π) = permExpect φ₁ + permExpect φ₂ := by
  unfold permExpect; rw [Finset.sum_add_distrib, add_div]

lemma permExpect_const_mul {n : ℕ} (c : ℝ) (φ : Equiv.Perm (Fin n) → ℝ) :
    permExpect (fun π => c * φ π) = c * permExpect φ := by
  unfold permExpect; rw [← Finset.mul_sum, mul_div_assoc]

lemma permExpect_sum {ι : Type*} {n : ℕ} (s : Finset ι) (φ : ι → Equiv.Perm (Fin n) → ℝ) :
    permExpect (fun π => ∑ i ∈ s, φ i π) = ∑ i ∈ s, permExpect (φ i) := by
  unfold permExpect
  rw [Finset.sum_comm, Finset.sum_div]

/-- Exact single-slot fiber count: `|{π ∈ S_n : π j = a}| = (n - 1)!`. -/
lemma card_perm_eval_eq {n : ℕ} (hn : 1 ≤ n) (j a : Fin n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a)).card = Nat.factorial (n - 1) := by
  have heq_card : ∀ b : Fin n,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = b)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a)).card := fun b => by
    refine Finset.card_bij (fun π _ => Equiv.swap a b * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp [Equiv.Perm.mul_apply, hπ]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      refine ⟨Equiv.swap a b * π, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [Equiv.Perm.mul_apply, hπ]
      · ext x; simp
  have hsum : ∑ b : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = b)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
        (fun b => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = b)) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    have hcov : (Finset.univ : Finset (Fin n)).biUnion
        (fun b => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = b)) = Finset.univ := by
      ext π; simp
    rw [hcov, Finset.card_univ]
  have hsum_eq : n * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a)).card =
      Nat.factorial n := by
    have h1 : ∑ b : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = b)).card =
        n * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a)).card := by
      simp_rw [heq_card]; simp
    have h2 : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
      rw [Fintype.card_perm, Fintype.card_fin]
    linarith
  have hfac : Nat.factorial n = n * Nat.factorial (n - 1) :=
    (Nat.mul_factorial_pred (by omega)).symm
  rw [hfac] at hsum_eq
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum_eq

/-- Exact two-slot fiber count: for `j₁ ≠ j₂` and `a ≠ b`,
`|{π ∈ S_n : π j₁ = a ∧ π j₂ = b}| = (n - 2)!`. -/
lemma card_perm_eval_pair_eq {n : ℕ} (h2 : 2 ≤ n) {j₁ j₂ a b : Fin n}
    (hj : j₁ ≠ j₂) (hab : a ≠ b) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j₁ = a ∧ π j₂ = b)).card =
      Nat.factorial (n - 2) := by
  let F := fun p : Fin n × Fin n =>
    Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j₁ = p.1 ∧ π j₂ = p.2)
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  -- Helper: swapping first coord when distinct preserves cardinality
  have hswap1 : ∀ {x y z : Fin n}, x ≠ z → y ≠ z → (F (x, z)).card = (F (y, z)).card := by
    intro x y z hxz hyz
    refine Finset.card_bij (fun π _ => Equiv.swap x y * π) ?_ ?_ ?_
    · intro π hπ
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨by simp [Equiv.Perm.mul_apply, hπ.1], ?_⟩
      simp [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      refine ⟨Equiv.swap x y * π, ?_, by ext u; simp⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨by simp [Equiv.Perm.mul_apply, hπ.1], ?_⟩
      simp [Equiv.Perm.mul_apply, hπ.2, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  have hswap2 : ∀ {x y z : Fin n}, x ≠ y → x ≠ z → (F (x, y)).card = (F (x, z)).card := by
    intro x y z hxy hxz
    refine Finset.card_bij (fun π _ => Equiv.swap y z * π) ?_ ?_ ?_
    · intro π hπ
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨?_, by simp [Equiv.Perm.mul_apply, hπ.2]⟩
      simp [Equiv.Perm.mul_apply, hπ.1, Equiv.swap_apply_of_ne_of_ne hxy hxz]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      refine ⟨Equiv.swap y z * π, ?_, by ext u; simp⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨?_, by simp [Equiv.Perm.mul_apply, hπ.2]⟩
      simp [Equiv.Perm.mul_apply, hπ.1, Equiv.swap_apply_of_ne_of_ne hxy hxz]
  have heq_card : ∀ p ∈ P, (F p).card = (F (a, b)).card := by
    rintro ⟨c, d⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hcb : c = b
    · by_cases hda : d = a
      · rw [hcb, hda]
        refine Finset.card_bij (fun π _ => Equiv.swap a b * π) ?_ ?_ ?_
        · intro π hπ
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          simp [hπ.1, hπ.2]
        · intro π₁ _ π₂ _ h; exact mul_left_cancel h
        · intro π hπ
          refine ⟨Equiv.swap a b * π, ?_, by ext u; simp⟩
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          simp [hπ.1, hπ.2]
      · rw [hcb]
        exact (hswap1 (hcb ▸ hp) (Ne.symm hda)).trans (hswap2 (Ne.symm hda) hab)
    · exact (hswap2 hp hcb).trans (hswap1 hcb hab)
  have hsum : ∑ p ∈ P, (F p).card = Fintype.card (Equiv.Perm (Fin n)) := by
    have hdisj : Set.PairwiseDisjoint (P : Set (Fin n × Fin n)) F := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    rw [← Finset.card_biUnion hdisj]
    have hcov : P.biUnion F = Finset.univ := by
      ext π
      simp only [Finset.mem_biUnion, P, F, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨(π j₁, π j₂), fun h => hj (π.injective h), rfl, rfl⟩
    rw [hcov, Finset.card_univ]
  have hP_card : P.card = n * (n - 1) := by
    have hcompl : P.card + (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card =
        n * n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
        (p := fun p => p.1 ≠ p.2)
      simp only [P, not_not, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this ⊢
      exact this
    have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
      have hbij : (Finset.univ : Finset (Fin n)).card =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card :=
        Finset.card_bij (fun (i : Fin n) _ => (i, i))
          (fun i _ => by simp)
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
          (fun ⟨i, j⟩ h => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact ⟨i, Finset.mem_univ i, Prod.ext rfl h⟩)
      simpa [Fintype.card_fin] using hbij.symm
    have hn_mul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ m => simp; ring
    omega
  have hfac : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
    have h1 : Nat.factorial n = n * Nat.factorial (n - 1) :=
      (Nat.mul_factorial_pred (by omega)).symm
    have h2' : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) :=
      (Nat.mul_factorial_pred (by omega)).symm
    rw [h1, h2']; ring
  have hsum_eq : n * (n - 1) * (F (a, b)).card = n * (n - 1) * Nat.factorial (n - 2) := by
    have hs1 : ∑ p ∈ P, (F p).card = P.card * (F (a, b)).card := by
      rw [Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul]
    have hs2 : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [← hfac, ← hs2, ← hsum, hs1, hP_card]
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hsum_eq

/-- Exact sum of centered prefix norms over `S_n`:
`𝔼_{π ~ S_n}[‖∑_{j < k} v(π j)‖²] = (k (n - k) / (n - 1)) * empVar v` when `∑ v_i = 0`. -/
lemma permExpect_prefix_norm_sq_centered {n k : ℕ} (h2 : 2 ≤ n) (hk : k ≤ n)
    (v : Fin n → E) (hv0 : ∑ a : Fin n, v a = 0) :
    permExpect (fun π : Equiv.Perm (Fin n) =>
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), v (π j)‖ ^ 2) =
    ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar v := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
  have hScard : S.card = k := by
    have hbij : (Finset.univ : Finset (Fin k)).card = S.card :=
      Finset.card_bij (fun (i : Fin k) _ => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n))
        (fun i _ => by simp [S, i.isLt])
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simpa [Fintype.card_fin] using hbij.symm
  have hvar_eq : empVar v = (∑ a : Fin n, ‖v a‖ ^ 2) / (n : ℝ) := by
    unfold empVar empMean; rw [hv0, smul_zero]; simp [div_eq_inv_mul]
  have hcross_sum : ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => b ≠ a),
      inner ℝ (v a) (v b) = -∑ a : Fin n, ‖v a‖ ^ 2 := by
    have htot : ∑ a : Fin n, ∑ b : Fin n, inner ℝ (v a) (v b) = 0 := by
      calc ∑ a : Fin n, ∑ b : Fin n, inner ℝ (v a) (v b)
          = ∑ a : Fin n, inner ℝ (v a) (∑ b : Fin n, v b) :=
            Finset.sum_congr rfl fun a _ => (inner_sum Finset.univ (fun b => v b) (v a)).symm
        _ = 0 := by rw [hv0]; simp
    have hsplit : ∀ a : Fin n,
        ∑ b : Fin n, inner ℝ (v a) (v b) =
        ‖v a‖ ^ 2 + ∑ b ∈ Finset.univ.filter (fun b : Fin n => b ≠ a), inner ℝ (v a) (v b) := by
      intro a
      rw [← Finset.add_sum_erase Finset.univ (fun b => inner ℝ (v a) (v b)) (Finset.mem_univ a),
        real_inner_self_eq_norm_sq]
      congr 1; refine Finset.sum_congr (by ext b; simp) (fun _ _ => rfl)
    simp_rw [hsplit] at htot
    rw [Finset.sum_add_distrib] at htot
    linarith
  -- Expand ‖∑_{j ∈ S} v(π j)‖² into diagonal + off-diagonal terms
  have hexpand : ∀ π : Equiv.Perm (Fin n),
      ‖∑ j ∈ S, v (π j)‖ ^ 2 =
      (∑ j ∈ S, ‖v (π j)‖ ^ 2) +
      (∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, inner ℝ (v (π j₁)) (v (π j₂))) := fun π => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hsp : ∀ j₁ ∈ S, ∑ j₂ ∈ S, inner ℝ (v (π j₁)) (v (π j₂)) =
        ‖v (π j₁)‖ ^ 2 + ∑ j₂ ∈ S.erase j₁, inner ℝ (v (π j₁)) (v (π j₂)) := fun j₁ hj₁ => by
      rw [← Finset.add_sum_erase S (fun j₂ => inner ℝ (v (π j₁)) (v (π j₂))) hj₁,
        real_inner_self_eq_norm_sq]
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
  -- Evaluate diagonal expectation
  have hdiag : permExpect (fun π : Equiv.Perm (Fin n) => ∑ j ∈ S, ‖v (π j)‖ ^ 2) =
      (k : ℝ) * (∑ a : Fin n, ‖v a‖ ^ 2) / (n : ℝ) := by
    rw [permExpect_sum]
    have hterm : ∀ j : Fin n,
        permExpect (fun π : Equiv.Perm (Fin n) => ‖v (π j)‖ ^ 2) =
        (∑ a : Fin n, ‖v a‖ ^ 2) / (n : ℝ) := fun j => by
      unfold permExpect
      have hgrp' : ∑ π : Equiv.Perm (Fin n), ‖v (π j)‖ ^ 2 =
          ∑ a : Fin n, (Nat.factorial (n - 1) : ℝ) * ‖v a‖ ^ 2 := by
        calc ∑ π : Equiv.Perm (Fin n), ‖v (π j)‖ ^ 2
            = ∑ a : Fin n, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a),
                ‖v (π j)‖ ^ 2 := by
              rw [← Finset.sum_biUnion]
              · have hcov : (Finset.univ : Finset (Fin n)).biUnion
                    (fun a => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a)) = Finset.univ := by
                  ext π; simp
                rw [hcov]
              · intro a₁ _ a₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro π h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact hne (h1.symm.trans h2)
          _ = ∑ a : Fin n, ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a),
                ‖v a‖ ^ 2 := Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun π hπ => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ; rw [hπ]
          _ = ∑ a : Fin n, (Nat.factorial (n - 1) : ℝ) * ‖v a‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_const, nsmul_eq_mul, card_perm_eval_eq (by omega) j a]
      rw [hgrp', ← Finset.mul_sum]
      have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hf_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]; field_simp [hn_ne, hf_ne]
    simp_rw [hterm]
    rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring
  -- Evaluate off-diagonal expectation
  have hoff : permExpect (fun π : Equiv.Perm (Fin n) =>
        ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, inner ℝ (v (π j₁)) (v (π j₂))) =
      -((k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * (∑ a : Fin n, ‖v a‖ ^ 2) := by
    rw [permExpect_sum]
    have hpair : ∀ {j₁ j₂ : Fin n}, j₁ ≠ j₂ →
        permExpect (fun π : Equiv.Perm (Fin n) => inner ℝ (v (π j₁)) (v (π j₂))) =
        -(∑ a : Fin n, ‖v a‖ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := fun {j₁ j₂} hj => by
      unfold permExpect
      let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      let F := fun p : Fin n × Fin n =>
        Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j₁ = p.1 ∧ π j₂ = p.2)
      have hgrp : ∑ π : Equiv.Perm (Fin n), inner ℝ (v (π j₁)) (v (π j₂)) =
          ∑ p ∈ P, (Nat.factorial (n - 2) : ℝ) * inner ℝ (v p.1) (v p.2) := by
        calc ∑ π : Equiv.Perm (Fin n), inner ℝ (v (π j₁)) (v (π j₂))
            = ∑ p ∈ P, ∑ π ∈ F p, inner ℝ (v (π j₁)) (v (π j₂)) := by
              rw [← Finset.sum_biUnion]
              · have hcov : P.biUnion F = Finset.univ := by
                  ext π
                  simp only [Finset.mem_biUnion, P, F, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                  exact ⟨(π j₁, π j₂), fun h => hj (π.injective h), rfl, rfl⟩
                rw [hcov]
              · intro p₁ _ p₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro π h1 h2
                simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
          _ = ∑ p ∈ P, ∑ _π ∈ F p, inner ℝ (v p.1) (v p.2) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π hπ => by
                simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
                rw [hπ.1, hπ.2]
          _ = ∑ p ∈ P, (Nat.factorial (n - 2) : ℝ) * inner ℝ (v p.1) (v p.2) :=
              Finset.sum_congr rfl fun p hp => by
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                rw [Finset.sum_const, nsmul_eq_mul, card_perm_eval_pair_eq h2 hj hp]
      have hPsum : ∑ p ∈ P, inner ℝ (v p.1) (v p.2) = -∑ a : Fin n, ‖v a‖ ^ 2 := by
        rw [← hcross_sum]
        rw [show (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => b ≠ a),
              inner ℝ (v a) (v b)) =
            ∑ p ∈ (Finset.univ : Finset (Fin n)).sigma
              (fun a => Finset.univ.filter (fun b : Fin n => b ≠ a)),
              inner ℝ (v p.1) (v p.2) from
          (Finset.sum_sigma (Finset.univ : Finset (Fin n))
            (fun a => Finset.univ.filter (fun b : Fin n => b ≠ a))
            (fun p => inner ℝ (v p.1) (v p.2))).symm]
        refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨a, b⟩ hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp.symm]
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · rintro ⟨a, b⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
          exact ⟨(a, b), by simp [P, hp.symm], rfl⟩
        · rintro ⟨a, b⟩ _; rfl
      rw [hgrp, ← Finset.mul_sum, hPsum]
      have hfac : (Nat.factorial n : ℝ) =
          (n : ℝ) * ((n : ℝ) - 1) * (Nat.factorial (n - 2) : ℝ) := by
        have hnat : Nat.factorial n = n * (n - 1) * Nat.factorial (n - 2) := by
          have h1 : Nat.factorial n = n * Nat.factorial (n - 1) :=
            (Nat.mul_factorial_pred (by omega)).symm
          have h2' : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) :=
            (Nat.mul_factorial_pred (by omega)).symm
          rw [h1, h2']; ring
        rw [hnat, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hf_ne : (Nat.factorial (n - 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]; field_simp [hn_ne, hn1_ne, hf_ne]
    calc ∑ j₁ ∈ S, permExpect (fun π => ∑ j₂ ∈ S.erase j₁, inner ℝ (v (π j₁)) (v (π j₂)))
        = ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁,
            permExpect (fun π => inner ℝ (v (π j₁)) (v (π j₂))) :=
          Finset.sum_congr rfl fun j₁ _ => permExpect_sum _ _
      _ = ∑ j₁ ∈ S, ∑ _j₂ ∈ S.erase j₁,
            -(∑ a : Fin n, ‖v a‖ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ hj₂ =>
            hpair (Finset.ne_of_mem_erase hj₂).symm
      _ = ∑ j₁ ∈ S, ((k - 1 : ℕ) : ℝ) *
            (-(∑ a : Fin n, ‖v a‖ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1))) :=
          Finset.sum_congr rfl fun j₁ hj₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hj₁, hScard, nsmul_eq_mul]
      _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) *
            (-(∑ a : Fin n, ‖v a‖ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1))) := by
          rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring
      _ = -((k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (∑ a : Fin n, ‖v a‖ ^ 2) := by
          cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring
  have hsum_eq : (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, v (π j)‖ ^ 2) =
      fun π => (∑ j ∈ S, ‖v (π j)‖ ^ 2) +
        (∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, inner ℝ (v (π j₁)) (v (π j₂))) := funext hexpand
  change permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, v (π j)‖ ^ 2) = _
  rw [hsum_eq, permExpect_add, hdiag, hoff, hvar_eq]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  field_simp [hn_ne, hn1_ne]
  ring

/-- **O50 Theorem 1 (Exact Random-Reshuffling Prefix Variance & Decomposition)**:
For ANY `n ≥ 2`, ANY `0 ≤ k ≤ n`, and ANY `g : Fin n → E`:
1. `𝔼_π[‖∑_{j < k} (g_{π(j)} - empMean g)‖²] = (k(n - k)/(n - 1)) · empVar g` (vanishing at `k = n`!);
2. `𝔼_π[‖∑_{j < k} g_{π(j)}‖²] = k² ‖empMean g‖² + (k(n - k)/(n - 1)) · empVar g`. -/
theorem rr_prefix_variance_and_decomp {n k : ℕ} (h2 : 2 ≤ n) (hk : k ≤ n) (g : Fin n → E) :
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
    let μ := empMean g
    permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, (g (π j) - μ)‖ ^ 2) =
      ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar g ∧
    permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, g (π j)‖ ^ 2) =
      (k : ℝ) ^ 2 * ‖μ‖ ^ 2 +
        ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar g := by
  intro S μ
  have hn_pos : 0 < n := by omega
  let v : Fin n → E := fun a => g a - μ
  have hv0 : ∑ a : Fin n, v a = 0 := sum_sub_empMean_eq_zero hn_pos g
  have hvar_v : empVar v = empVar g := by
    unfold empVar empMean
    have hμv : (n : ℝ)⁻¹ • ∑ a : Fin n, v a = 0 := by rw [hv0, smul_zero]
    simp_rw [hμv, sub_zero]; rfl
  have hcent : permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, v (π j)‖ ^ 2) =
      ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar g := by
    rw [← hvar_v]; exact permExpect_prefix_norm_sq_centered h2 hk v hv0
  have hScard : S.card = k := by
    have hbij : (Finset.univ : Finset (Fin k)).card = S.card :=
      Finset.card_bij (fun (i : Fin k) _ => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n))
        (fun i _ => by simp [S, i.isLt])
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simpa [Fintype.card_fin] using hbij.symm
  have hcross : permExpect (fun π : Equiv.Perm (Fin n) =>
      inner ℝ μ (∑ j ∈ S, v (π j))) = 0 := by
    have heq : (fun π : Equiv.Perm (Fin n) => inner ℝ μ (∑ j ∈ S, v (π j))) =
        fun π => ∑ j ∈ S, inner ℝ μ (v (π j)) := by
      ext π; rw [inner_sum]
    rw [heq, permExpect_sum]
    have hterm : ∀ j : Fin n,
        permExpect (fun π : Equiv.Perm (Fin n) => inner ℝ μ (v (π j))) = 0 := fun j => by
      unfold permExpect
      have hgrp : ∑ π : Equiv.Perm (Fin n), inner ℝ μ (v (π j)) =
          ∑ a : Fin n, (Nat.factorial (n - 1) : ℝ) * inner ℝ μ (v a) := by
        calc ∑ π : Equiv.Perm (Fin n), inner ℝ μ (v (π j))
            = ∑ a : Fin n, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a),
                inner ℝ μ (v (π j)) := by
              rw [← Finset.sum_biUnion]
              · have hcov : (Finset.univ : Finset (Fin n)).biUnion
                    (fun a => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a)) = Finset.univ := by
                  ext π; simp
                rw [hcov]
              · intro a₁ _ a₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro π h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact hne (h1.symm.trans h2)
          _ = ∑ a : Fin n, ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π j = a),
                inner ℝ μ (v a) := Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun π hπ => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ; rw [hπ]
          _ = ∑ a : Fin n, (Nat.factorial (n - 1) : ℝ) * inner ℝ μ (v a) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_const, nsmul_eq_mul, card_perm_eval_eq (by omega) j a]
      rw [hgrp, ← Finset.mul_sum, ← inner_sum, hv0, inner_zero_right, mul_zero, zero_div]
    simp_rw [hterm]; simp
  refine ⟨hcent, ?_⟩
  have hexp : (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, g (π j)‖ ^ 2) =
      fun π => (k : ℝ) ^ 2 * ‖μ‖ ^ 2 +
        (2 * (k : ℝ)) * inner ℝ μ (∑ j ∈ S, v (π j)) +
        ‖∑ j ∈ S, v (π j)‖ ^ 2 := by
    ext π
    have hsp : ∑ j ∈ S, g (π j) = (k : ℝ) • μ + ∑ j ∈ S, v (π j) := by
      have h1 : ∑ j ∈ S, g (π j) = ∑ j ∈ S, (μ + v (π j)) :=
        Finset.sum_congr rfl fun j _ => by simp [v]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, hScard, Nat.cast_smul_eq_nsmul]
    rw [hsp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k),
      mul_pow, inner_smul_left]
    simp only [conj_trivial]; ring
  rw [hexp, permExpect_add, permExpect_add, permExpect_const, permExpect_const_mul, hcross, hcent]
  ring

/-- Exact closed-form epoch sums: `∑_{k=0}^{n-1} k(n-k)/(n-1) = n(n+1)/6 ≤ n²/3`
and `∑_{k=0}^{n-1} k² ≤ n³/3` for all `n ≥ 2`. -/
lemma rr_epoch_prefix_sums {n : ℕ} (h2 : 2 ≤ n) :
    (∑ k ∈ Finset.range n, (k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) + 1) / 6 ∧
    (∑ k ∈ Finset.range n, (k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) ≤
      (n : ℝ) ^ 2 / 3 ∧
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 / 3 := by
  have hsum1 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum2 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have h1 : (∑ k ∈ Finset.range n, (k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) + 1) / 6 := by
    have hsplit : ∑ k ∈ Finset.range n, (k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) =
        ((n : ℝ) * (∑ k ∈ Finset.range n, (k : ℝ)) -
          (∑ k ∈ Finset.range n, (k : ℝ) ^ 2)) / ((n : ℝ) - 1) := by
      rw [← Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, hsum1 n, hsum2 n]
    field_simp [hn1_ne]; ring
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  exact ⟨h1, by rw [h1]; nlinarith, by rw [hsum2 n]; nlinarith⟩

/-! ### 2. Mishchenko–Khaled–Richtárik (2020) Non-Convex `μ`-PL Epoch Convergence -/

/-- `k`-step inner iterate along permutation `π`: `x_{k+1} = x_k - η ∇f_{π(k)}(x_k)`. -/
noncomputable def rrInner {n : ℕ} (grad : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
    let xk := rrInner grad η π x0 k
    if hk : k < n then xk - η • grad (π ⟨k, hk⟩) xk else xk

/-- One complete `n`-step Random-Reshuffling epoch under permutation `π`. -/
noncomputable def rrEpoch {n : ℕ} (grad : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x0 : E) : E :=
  rrInner grad η π x0 n

/-- Exact telescoping displacement `x_k - x_0 = -η ∑_{j < k} g_{π(j)}(x_j)`. -/
lemma rrInner_sub_start {n : ℕ} (grad : Fin n → E → E) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (x0 : E) {k : ℕ} (hk : k ≤ n) :
    rrInner grad η π x0 k - x0 =
      -η • ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
        grad (π j) (rrInner grad η π x0 j.val) := by
  induction k with
  | zero =>
    simp [rrInner]
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    have hstep : rrInner grad η π x0 (k + 1) - x0 =
        (rrInner grad η π x0 k - x0) - η • grad (π ⟨k, hlt⟩) (rrInner grad η π x0 k) := by
      simp [rrInner, hlt]; abel
    have hmem : (⟨k, hlt⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < k) := by simp
    have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hstep, ih (Nat.le_of_lt hlt), hfilt, Finset.sum_insert hmem, smul_add, neg_smul, neg_smul]
    abel

/-- Exact finite-sum gradient `∇f(x) = (1/n) ∑_i ∇f_i(x)`. -/
noncomputable def avgGrad {n : ℕ} (grad : Fin n → E → E) (x : E) : E :=
  empMean (fun i => grad i x)

lemma isLSmooth_avg {n : ℕ} (hn : 0 < n) {L : ℝ} {fi : Fin n → E → ℝ} {grad : Fin n → E → E}
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i)) :
    IsLSmooth L (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro x y
  have h1 : ∑ i : Fin n, fi i y ≤
      ∑ i : Fin n, (fi i x + inner ℝ (grad i x) (y - x) + (L / 2) * ‖y - x‖ ^ 2) :=
    Finset.sum_le_sum fun i _ => hsm i x y
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sum_inner, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hdiv := div_le_div_of_nonneg_right h1 hn_pos.le
  have hμ : inner ℝ (avgGrad grad x) (y - x) =
      inner ℝ (∑ i : Fin n, grad i x) (y - x) / (n : ℝ) := by
    unfold avgGrad empMean
    rw [inner_smul_left]; simp [div_eq_inv_mul]
  rw [hμ]
  rw [add_div, add_div] at hdiv
  calc (∑ i : Fin n, fi i y) / (n : ℝ)
      ≤ (∑ i : Fin n, fi i x) / (n : ℝ) +
          inner ℝ (∑ i : Fin n, grad i x) (y - x) / (n : ℝ) +
          ((n : ℝ) * ((L / 2) * ‖y - x‖ ^ 2)) / (n : ℝ) := hdiv
    _ = _ := by field_simp [hn_pos.ne']

/-- **O50 Theorem 2 (Exact MKR One-Epoch Non-Convex `μ`-PL Descent)**:
Under individual `L`-smoothness (`∀ i, ∀ x y, ‖∇f_i(y) - ∇f_i(x)‖ ≤ L ‖y - x‖`),
global `μ`-PL on `f(x) = (1/n) ∑_i f_i(x)` (**no convexity required!**), gradient variance
`empVar (fun i => grad i x) ≤ σSq`, and `0 < η ≤ 1 / (2 L n)`:
`𝔼_{π ~ S_n}[f(rrEpoch grad η π x) - fStar] ≤ (1 - μ η n / 2)(f(x) - fStar) + (4/9) η³ L² n² σSq`! -/
theorem rr_one_epoch_descent_pl {n : ℕ} (h2 : 2 ≤ n)
    {L μ fStar σSq η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L * (n : ℝ)))
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (x0 : E) (hvar : empVar (fun i => grad i x0) ≤ σSq) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    permExpect (fun π : Equiv.Perm (Fin n) => f (rrEpoch grad η π x0) - fStar) ≤
      (1 - μ * η * (n : ℝ) / 2) * (f x0 - fStar) +
        (4 / 9 : ℝ) * η ^ 3 * L ^ 2 * (n : ℝ) ^ 2 * σSq := by
  intro f
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hf_sm : IsLSmooth L f (avgGrad grad) := isLSmooth_avg hn_pos hsm
  have hηLn : η * L * (n : ℝ) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hη_le (by positivity : 0 ≤ 2 * L * (n : ℝ))
    field_simp [(by positivity : 2 * L * (n : ℝ) ≠ 0)] at this
    linarith
  -- Step 1: Deterministic per-permutation MKR bound using L-smoothness of f
  have hdet : ∀ π : Equiv.Perm (Fin n),
      f (rrEpoch grad η π x0) - f x0 ≤
      -(η * (n : ℝ) / 2) * ‖avgGrad grad x0‖ ^ 2 +
      (η * L ^ 2 / 2) * ∑ k : Fin n, ‖rrInner grad η π x0 k.val - x0‖ ^ 2 := fun π => by
    let g_eff : E := ((n : ℝ)⁻¹) • ∑ j : Fin n, grad (π j) (rrInner grad η π x0 j.val)
    have hdisp : rrEpoch grad η π x0 - x0 = -(η * (n : ℝ)) • g_eff := by
      have h := rrInner_sub_start grad η π x0 (le_refl n)
      have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
        ext j; simp
      rw [hfilt] at h
      calc rrEpoch grad η π x0 - x0
          = -η • ∑ j : Fin n, grad (π j) (rrInner grad η π x0 j.val) := h
        _ = -(η * (n : ℝ)) • g_eff := by
            dsimp only [g_eff]; rw [smul_smul]; congr 1; field_simp [hn_r.ne']
    have hs := hf_sm x0 (rrEpoch grad η π x0)
    have hnorm_disp : ‖rrEpoch grad η π x0 - x0‖ ^ 2 =
        (η * (n : ℝ)) ^ 2 * ‖g_eff‖ ^ 2 := by
      rw [hdisp, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ η * (n : ℝ)), mul_pow]
    have hinner_eq : inner ℝ (avgGrad grad x0) (rrEpoch grad η π x0 - x0) =
        -(η * (n : ℝ)) * inner ℝ (avgGrad grad x0) g_eff := by
      rw [hdisp, inner_smul_right]
    -- Parallelogram: -⟨a, b⟩ = ½‖a - b‖² - ½‖a‖² - ½‖b‖²
    have hpara : -inner ℝ (avgGrad grad x0) g_eff =
        (1 / 2 : ℝ) * ‖g_eff - avgGrad grad x0‖ ^ 2 -
        (1 / 2 : ℝ) * ‖avgGrad grad x0‖ ^ 2 -
        (1 / 2 : ℝ) * ‖g_eff‖ ^ 2 := by
      have := norm_sub_sq_real g_eff (avgGrad grad x0)
      rw [real_inner_comm] at this; linarith
    have havg_pi : avgGrad grad x0 = ((n : ℝ)⁻¹) • ∑ j : Fin n, grad (π j) x0 := by
      unfold avgGrad empMean
      congr 1
      exact (Equiv.sum_comp π (fun i => grad i x0)).symm
    have hdiff_sq : ‖g_eff - avgGrad grad x0‖ ^ 2 ≤
        (L ^ 2 / (n : ℝ)) * ∑ j : Fin n, ‖rrInner grad η π x0 j.val - x0‖ ^ 2 := by
      have hsub : g_eff - avgGrad grad x0 =
          ((n : ℝ)⁻¹) • ∑ j : Fin n, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0) := by
        dsimp only [g_eff]; rw [havg_pi, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      have hcs : ‖∑ j : Fin n, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ ^ 2 ≤
          (n : ℝ) * ∑ j : Fin n,
            ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖ ^ 2 := by
        have htri : ‖∑ j : Fin n, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ ≤
            ∑ j : Fin n, ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖ :=
          norm_sum_le _ _
        have hc := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
          (f := fun j => ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖)
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        nlinarith [norm_nonneg (∑ j : Fin n, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0))]
      have hlip_sum : ∑ j : Fin n, ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖ ^ 2 ≤
          L ^ 2 * ∑ j : Fin n, ‖rrInner grad η π x0 j.val - x0‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by
          have hl := hlip (π j) x0 (rrInner grad η π x0 j.val)
          nlinarith [norm_nonneg (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0),
            norm_nonneg (rrInner grad η π x0 j.val - x0)]
      calc (n : ℝ)⁻¹ ^ 2 *
              ‖∑ j : Fin n, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ ^ 2
          ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (L ^ 2 *
              ∑ j : Fin n, ‖rrInner grad η π x0 j.val - x0‖ ^ 2)) := by
            gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hlip_sum hn_r.le)
        _ = (L ^ 2 / (n : ℝ)) * ∑ j : Fin n, ‖rrInner grad η π x0 j.val - x0‖ ^ 2 := by
            field_simp [hn_r.ne']
    have hcoeff_nn : 0 ≤ η * (n : ℝ) := by positivity
    have hstep_drop : (L / 2) * (η * (n : ℝ)) ^ 2 - (η * (n : ℝ)) / 2 ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_right hηLn hcoeff_nn
      have hm' : (L / 2) * (η * (n : ℝ)) ^ 2 = (1 / 2 : ℝ) * ((η * L * (n : ℝ)) * (η * (n : ℝ))) := by ring
      linarith
    have h1 : f (rrEpoch grad η π x0) - f x0 ≤
        (η * (n : ℝ)) * ((1 / 2) * ‖g_eff - avgGrad grad x0‖ ^ 2 -
          (1 / 2) * ‖avgGrad grad x0‖ ^ 2) := by
      have hsub_le : f (rrEpoch grad η π x0) - f x0 ≤
          (η * (n : ℝ)) * (-inner ℝ (avgGrad grad x0) g_eff) +
            (L / 2) * (η * (n : ℝ)) ^ 2 * ‖g_eff‖ ^ 2 := by
        rw [hinner_eq, hnorm_disp] at hs
        have hmul : (L / 2) * ((η * (n : ℝ)) ^ 2 * ‖g_eff‖ ^ 2) =
            (L / 2) * (η * (n : ℝ)) ^ 2 * ‖g_eff‖ ^ 2 := by ring
        linarith
      have h2' : (η * (n : ℝ)) * (-inner ℝ (avgGrad grad x0) g_eff) +
          (L / 2) * (η * (n : ℝ)) ^ 2 * ‖g_eff‖ ^ 2 =
          (η * (n : ℝ)) * ((1 / 2) * ‖g_eff - avgGrad grad x0‖ ^ 2 -
            (1 / 2) * ‖avgGrad grad x0‖ ^ 2) +
          ((L / 2) * (η * (n : ℝ)) ^ 2 - (η * (n : ℝ)) / 2) * ‖g_eff‖ ^ 2 := by
        rw [hpara]; ring
      have hnp : ((L / 2) * (η * (n : ℝ)) ^ 2 - (η * (n : ℝ)) / 2) * ‖g_eff‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hstep_drop (sq_nonneg ‖g_eff‖)
      linarith
    have hmul_d := mul_le_mul_of_nonneg_left hdiff_sq (by positivity : 0 ≤ η * (n : ℝ) / 2)
    have hsimp : (η * (n : ℝ) / 2) * ((L ^ 2 / (n : ℝ)) *
          ∑ j : Fin n, ‖rrInner grad η π x0 j.val - x0‖ ^ 2) =
        (η * L ^ 2 / 2) * ∑ j : Fin n, ‖rrInner grad η π x0 j.val - x0‖ ^ 2 := by
      field_simp [hn_r.ne']
    have h1_exp : (η * (n : ℝ)) * ((1 / 2 : ℝ) * ‖g_eff - avgGrad grad x0‖ ^ 2 -
          (1 / 2 : ℝ) * ‖avgGrad grad x0‖ ^ 2) =
        (η * (n : ℝ) / 2) * ‖g_eff - avgGrad grad x0‖ ^ 2 -
          (η * (n : ℝ) / 2) * ‖avgGrad grad x0‖ ^ 2 := by ring
    linarith
  -- Step 2: Deterministic per-permutation drift bound on D(π) = ∑_k ‖x_k - x_0‖²
  have hdrift : ∀ π : Equiv.Perm (Fin n),
      ∑ k : Fin n, ‖rrInner grad η π x0 k.val - x0‖ ^ 2 ≤
      (8 / 3 : ℝ) * η ^ 2 *
        ∑ k : Fin n, ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
          grad (π j) x0‖ ^ 2 := fun π => by
    set D := ∑ k : Fin n, ‖rrInner grad η π x0 k.val - x0‖ ^ 2
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hk_le : ∀ k : Fin n,
        ‖rrInner grad η π x0 k.val - x0‖ ^ 2 ≤
        2 * η ^ 2 * (k.val : ℝ) * L ^ 2 * D +
        2 * η ^ 2 * ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
          grad (π j) x0‖ ^ 2 := fun k => by
      let S := Finset.univ.filter (fun j : Fin n => j.val < k.val)
      have hsub := rrInner_sub_start grad η π x0 (Nat.le_of_lt k.isLt)
      have hsp : ∑ j ∈ S, grad (π j) (rrInner grad η π x0 j.val) =
          (∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)) +
          (∑ j ∈ S, grad (π j) x0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by abel
      have htri : ‖rrInner grad η π x0 k.val - x0‖ ≤
          η * ‖∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ +
          η * ‖∑ j ∈ S, grad (π j) x0‖ := by
        rw [hsub, hsp, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
        calc η * ‖(∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)) +
                  (∑ j ∈ S, grad (π j) x0)‖
            ≤ η * (‖∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ +
                  ‖∑ j ∈ S, grad (π j) x0‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) hη_pos.le
          _ = _ := by ring
      have hsq2 : ‖rrInner grad η π x0 k.val - x0‖ ^ 2 ≤
          2 * η ^ 2 * ‖∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ ^ 2 +
          2 * η ^ 2 * ‖∑ j ∈ S, grad (π j) x0‖ ^ 2 := by
        nlinarith [sq_nonneg (η * ‖∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ -
            η * ‖∑ j ∈ S, grad (π j) x0‖), norm_nonneg (rrInner grad η π x0 k.val - x0)]
      have hScard : (S.card : ℝ) = (k.val : ℝ) := by
        have hnat : S.card = k.val := by
          have hbij : (Finset.univ : Finset (Fin k.val)).card = S.card :=
            Finset.card_bij (fun (i : Fin k.val) _ => (⟨i.val, lt_trans i.isLt k.isLt⟩ : Fin n))
              (fun i _ => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simpa [Fintype.card_fin] using hbij.symm
        exact_mod_cast hnat
      have hcs : ‖∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ ^ 2 ≤
          (k.val : ℝ) * L ^ 2 * D := by
        have ht := norm_sum_le S (fun j => grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)
        have hc := sq_sum_le_card_mul_sum_sq (s := S)
          (f := fun j => ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖)
        rw [hScard] at hc
        have hls : ∑ j ∈ S, ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖ ^ 2 ≤
            L ^ 2 * D := by
          calc ∑ j ∈ S, ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖ ^ 2
              ≤ ∑ j ∈ S, L ^ 2 * ‖rrInner grad η π x0 j.val - x0‖ ^ 2 :=
                Finset.sum_le_sum fun j _ => by
                  have hl := hlip (π j) x0 (rrInner grad η π x0 j.val)
                  have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
                  simpa [mul_pow] using hsq
            _ ≤ ∑ j : Fin n, L ^ 2 * ‖rrInner grad η π x0 j.val - x0‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun j => by positivity
            _ = L ^ 2 * D := by rw [← Finset.mul_sum]
        calc ‖∑ j ∈ S, (grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0)‖ ^ 2
            ≤ (∑ j ∈ S, ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ht 2
          _ ≤ (k.val : ℝ) * ∑ j ∈ S, ‖grad (π j) (rrInner grad η π x0 j.val) - grad (π j) x0‖ ^ 2 := hc
          _ ≤ (k.val : ℝ) * (L ^ 2 * D) := mul_le_mul_of_nonneg_left hls (Nat.cast_nonneg _)
          _ = (k.val : ℝ) * L ^ 2 * D := by ring
      have hmul_cs := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * η ^ 2)
      linarith [hsq2, hmul_cs]
    have hsum_d := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk_le k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_d
    have hsum_k : ∑ k : Fin n, (k.val : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hnat : ∑ k : Fin n, (k.val : ℝ) = ∑ m ∈ Finset.range n, (m : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range]
      rw [hnat]
      have h1 : ∀ m : ℕ, ∑ r ∈ Finset.range m, (r : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [h1 n]; nlinarith
    have hcoeff : ∑ k : Fin n, 2 * η ^ 2 * (k.val : ℝ) * L ^ 2 * D ≤ (1 / 4 : ℝ) * D := by
      have hfac : ∑ k : Fin n, 2 * η ^ 2 * (k.val : ℝ) * L ^ 2 * D =
          (2 * η ^ 2 * L ^ 2 * D) * ∑ k : Fin n, (k.val : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hfac]
      calc (2 * η ^ 2 * L ^ 2 * D) * ∑ k : Fin n, (k.val : ℝ)
          ≤ (2 * η ^ 2 * L ^ 2 * D) * ((n : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hsum_k (by positivity)
        _ = (η * L * (n : ℝ)) ^ 2 * D := by ring
        _ ≤ (1 / 2 : ℝ) ^ 2 * D :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hηLn 2) hD_nn
        _ = (1 / 4 : ℝ) * D := by norm_num
    linarith
  -- Step 3: Take permExpect using exact Theorem 1 prefix variance & sum bounds
  have hS0 : permExpect (fun π : Equiv.Perm (Fin n) =>
        ∑ k : Fin n, ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
          grad (π j) x0‖ ^ 2) ≤
      ((n : ℝ) ^ 3 / 3) * ‖avgGrad grad x0‖ ^ 2 + ((n : ℝ) ^ 2 / 3) * σSq := by
    rw [permExpect_sum]
    have hterm : ∀ k : Fin n,
        permExpect (fun π : Equiv.Perm (Fin n) =>
          ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val), grad (π j) x0‖ ^ 2) =
        (k.val : ℝ) ^ 2 * ‖avgGrad grad x0‖ ^ 2 +
          ((k.val : ℝ) * ((n : ℝ) - (k.val : ℝ)) / ((n : ℝ) - 1)) *
            empVar (fun i => grad i x0) := fun k =>
      (rr_prefix_variance_and_decomp h2 (Nat.le_of_lt k.isLt) (fun i => grad i x0)).2
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun m => (m : ℝ) ^ 2),
      Fin.sum_univ_eq_sum_range (fun m => (m : ℝ) * ((n : ℝ) - (m : ℝ)) / ((n : ℝ) - 1))]
    obtain ⟨_, hsv, hsg⟩ := rr_epoch_prefix_sums h2
    have hvn : 0 ≤ empVar (fun i => grad i x0) := empVar_nonneg _
    exact add_le_add (mul_le_mul_of_nonneg_right hsg (sq_nonneg _))
      (mul_le_mul hsv hvar hvn (by positivity))
  have hcomb : permExpect (fun π : Equiv.Perm (Fin n) => f (rrEpoch grad η π x0) - f x0) ≤
      -(η * (n : ℝ) / 2) * ‖avgGrad grad x0‖ ^ 2 +
        ((η * L ^ 2 / 2) * ((8 / 3 : ℝ) * η ^ 2)) *
          permExpect (fun π : Equiv.Perm (Fin n) =>
            ∑ k : Fin n, ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
              grad (π j) x0‖ ^ 2) := by
    have hpt : ∀ π : Equiv.Perm (Fin n),
        f (rrEpoch grad η π x0) - f x0 ≤
          -(η * (n : ℝ) / 2) * ‖avgGrad grad x0‖ ^ 2 +
            ((η * L ^ 2 / 2) * ((8 / 3 : ℝ) * η ^ 2)) *
              ∑ k : Fin n, ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
                grad (π j) x0‖ ^ 2 := fun π => by
      have hd := hdet π
      have hr := mul_le_mul_of_nonneg_left (hdrift π) (by positivity : 0 ≤ η * L ^ 2 / 2)
      linarith
    have hmono := permExpect_mono hpt
    rw [permExpect_add, permExpect_const, permExpect_const_mul] at hmono
    exact hmono
  have heq_sub : permExpect (fun π => f (rrEpoch grad η π x0) - fStar) =
      permExpect (fun π => f (rrEpoch grad η π x0) - f x0) + (f x0 - fStar) := by
    have hfun : (fun π => f (rrEpoch grad η π x0) - fStar) =
        fun π => (f (rrEpoch grad η π x0) - f x0) + (f x0 - fStar) := by ext π; ring
    rw [hfun, permExpect_add, permExpect_const]
  have hS0_mul : ((η * L ^ 2 / 2) * ((8 / 3 : ℝ) * η ^ 2)) *
        permExpect (fun π : Equiv.Perm (Fin n) =>
          ∑ k : Fin n, ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
            grad (π j) x0‖ ^ 2) ≤
      ((η * L ^ 2 / 2) * ((8 / 3 : ℝ) * η ^ 2)) *
        (((n : ℝ) ^ 3 / 3) * ‖avgGrad grad x0‖ ^ 2 + ((n : ℝ) ^ 2 / 3) * σSq) :=
    mul_le_mul_of_nonneg_left hS0 (by positivity)
  have hpl0 := hpl.2 x0
  have hηLn_sq : (η * L * (n : ℝ)) ^ 2 ≤ 1 / 4 :=
    (pow_le_pow_left₀ (by positivity) hηLn 2).trans (by norm_num)
  have hdrop : (4 / 9 : ℝ) * (η * L * (n : ℝ)) ^ 2 ≤ 1 / 4 := by linarith
  have hgrad_term : (-(η * (n : ℝ) / 2) + (4 / 9 : ℝ) * (η * L * (n : ℝ)) ^ 2 * (η * (n : ℝ))) *
      ‖avgGrad grad x0‖ ^ 2 ≤ -(μ * η * (n : ℝ) / 2) * (f x0 - fStar) := by
    have hηn_nn : 0 ≤ η * (n : ℝ) := by positivity
    have hdrop_mul := mul_le_mul_of_nonneg_right hdrop hηn_nn
    have hc : -(η * (n : ℝ) / 2) + (4 / 9 : ℝ) * (η * L * (n : ℝ)) ^ 2 * (η * (n : ℝ)) ≤
        -(η * (n : ℝ) / 4) := by linarith
    calc (-(η * (n : ℝ) / 2) + (4 / 9 : ℝ) * (η * L * (n : ℝ)) ^ 2 * (η * (n : ℝ))) *
            ‖avgGrad grad x0‖ ^ 2
        ≤ -(η * (n : ℝ) / 4) * ‖avgGrad grad x0‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ ≤ -(η * (n : ℝ) / 4) * (2 * μ * (f x0 - fStar)) :=
          mul_le_mul_of_nonpos_left hpl0 (by linarith)
      _ = -(μ * η * (n : ℝ) / 2) * (f x0 - fStar) := by ring
  exact calc permExpect (fun π : Equiv.Perm (Fin n) => f (rrEpoch grad η π x0) - fStar)
      = permExpect (fun π : Equiv.Perm (Fin n) => f (rrEpoch grad η π x0) - f x0) + (f x0 - fStar) :=
        heq_sub
    _ ≤ (-(η * (n : ℝ) / 2) * ‖avgGrad grad x0‖ ^ 2 +
          ((η * L ^ 2 / 2) * ((8 / 3 : ℝ) * η ^ 2)) *
            permExpect (fun π : Equiv.Perm (Fin n) =>
              ∑ k : Fin n, ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k.val),
                grad (π j) x0‖ ^ 2)) + (f x0 - fStar) :=
        add_le_add hcomb le_rfl
    _ ≤ (-(η * (n : ℝ) / 2) * ‖avgGrad grad x0‖ ^ 2 +
          ((η * L ^ 2 / 2) * ((8 / 3 : ℝ) * η ^ 2)) *
            (((n : ℝ) ^ 3 / 3) * ‖avgGrad grad x0‖ ^ 2 + ((n : ℝ) ^ 2 / 3) * σSq)) +
          (f x0 - fStar) :=
        add_le_add (add_le_add le_rfl hS0_mul) le_rfl
    _ = (-(η * (n : ℝ) / 2) + (4 / 9 : ℝ) * (η * L * (n : ℝ)) ^ 2 * (η * (n : ℝ))) *
          ‖avgGrad grad x0‖ ^ 2 + (f x0 - fStar) +
          (4 / 9 : ℝ) * η ^ 3 * L ^ 2 * (n : ℝ) ^ 2 * σSq := by ring
    _ ≤ -(μ * η * (n : ℝ) / 2) * (f x0 - fStar) + (f x0 - fStar) +
          (4 / 9 : ℝ) * η ^ 3 * L ^ 2 * (n : ℝ) ^ 2 * σSq :=
        add_le_add (add_le_add hgrad_term le_rfl) le_rfl
    _ = (1 - μ * η * (n : ℝ) / 2) * (f x0 - fStar) +
          (4 / 9 : ℝ) * η ^ 3 * L ^ 2 * (n : ℝ) ^ 2 * σSq := by ring

/-- Exact recursive `K`-epoch Random-Reshuffling expectation over all `(n!)^K` trajectories. -/
noncomputable def rrTrajExpect {n : ℕ} (grad : Fin n → E → E) (η : ℝ)
    (φ : E → ℝ) : ℕ → E → ℝ
  | 0, x => φ x
  | K + 1, x => permExpect (fun π : Equiv.Perm (Fin n) => rrTrajExpect grad η φ K (rrEpoch grad η π x))

/-- **O50 Theorem 3 (Exact Multi-Epoch `K`-Pass Non-Convex `μ`-PL Convergence)**:
Over ALL `(n!)^K` sequences of random reshuffles, with uniform variance `empVar ≤ σSq`,
`0 < η ≤ 1 / (2 L n)`, and `μ ≤ L` (implied by `hsm`, `hpl`):
`𝔼[f(x_K) - fStar] ≤ (1 - μ η n / 2)^K (f(x₀) - fStar) + (1 - r^K) * (8 / 9) η² L² n σSq / μ`. -/
theorem rr_multi_epoch_global_conv_pl {n : ℕ} (h2 : 2 ≤ n)
    {L μ fStar σSq η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L * (n : ℝ))) (hμ_le_L : μ ≤ L)
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (hvar : ∀ x, empVar (fun i => grad i x) ≤ σSq)
    (K : ℕ) (x0 : E) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let r := 1 - μ * η * (n : ℝ) / 2
    let floor := (8 / 9 : ℝ) * η ^ 2 * L ^ 2 * (n : ℝ) * σSq / μ
    rrTrajExpect grad η (fun x => f x - fStar) K x0 ≤
      r ^ K * (f x0 - fStar) + (1 - r ^ K) * floor := by
  intro f r floor
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_nn : 0 ≤ r := by
    have hηLn : η * L * (n : ℝ) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hη_le (by positivity : 0 ≤ 2 * L * (n : ℝ))
      field_simp [(by positivity : 2 * L * (n : ℝ) ≠ 0)] at this; linarith
    dsimp only [r]; nlinarith
  induction K generalizing x0 with
  | zero => simp [rrTrajExpect]
  | succ K ih =>
    simp only [rrTrajExpect]
    have h1 := permExpect_mono fun π => ih (rrEpoch grad η π x0)
    rw [permExpect_add, permExpect_const, permExpect_const_mul] at h1
    have hstep := rr_one_epoch_descent_pl h2 hL hμ hσ hη_pos hη_le fi grad hsm hlip hpl x0 (hvar x0)
    have hadd_eq : (4 / 9 : ℝ) * η ^ 3 * L ^ 2 * (n : ℝ) ^ 2 * σSq = (1 - r) * floor := by
      dsimp only [r, floor]; field_simp [hμ.ne']; ring
    calc permExpect (fun π => rrTrajExpect grad η (fun x => f x - fStar) K (rrEpoch grad η π x0))
        ≤ r ^ K * permExpect (fun π => f (rrEpoch grad η π x0) - fStar) + (1 - r ^ K) * floor := h1
      _ ≤ r ^ K * (r * (f x0 - fStar) + (1 - r) * floor) + (1 - r ^ K) * floor := by
          rw [← hadd_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left hstep (pow_nonneg hr_nn K)) le_rfl
      _ = r ^ (K + 1) * (f x0 - fStar) + (1 - r ^ (K + 1)) * floor := by
          rw [pow_succ]; ring

/-- Tuned schedule giving **`Õ(e^{-μ K / (4 L)} Δ₀ + L² σ² (log(K² n))² / (μ³ K² n))`**! -/
theorem rr_tuned_rate_pl {n K : ℕ} (h2 : 2 ≤ n) (hK : 1 ≤ K)
    {L μ fStar σSq : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq) (hμ_le_L : μ ≤ L)
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (hvar : ∀ x, empVar (fun i => grad i x) ≤ σSq) (x0 : E)
    (hgap_nn : 0 ≤ (∑ i : Fin n, fi i x0) / (n : ℝ) - fStar) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let η := min (1 / (2 * L * (n : ℝ))) (2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ)))
    rrTrajExpect grad η (fun x => f x - fStar) K x0 ≤
      (Real.exp (-μ * (K : ℝ) / (4 * L)) + 1 / ((K : ℝ) ^ 2 * (n : ℝ))) * (f x0 - fStar) +
      (32 / 9 : ℝ) * L ^ 2 * σSq * (Real.log ((K : ℝ) ^ 2 * (n : ℝ))) ^ 2 /
        (μ ^ 3 * (K : ℝ) ^ 2 * (n : ℝ)) := by
  intro f η
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKn_gt1 : 1 < (K : ℝ) ^ 2 * (n : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    nlinarith
  have hlog_pos : 0 < Real.log ((K : ℝ) ^ 2 * (n : ℝ)) := Real.log_pos hKn_gt1
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le : η ≤ 1 / (2 * L * (n : ℝ)) := min_le_left _ _
  have hη_log : η ≤ 2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ)) := min_le_right _ _
  let r := 1 - μ * η * (n : ℝ) / 2
  let floor := (8 / 9 : ℝ) * η ^ 2 * L ^ 2 * (n : ℝ) * σSq / μ
  have hr_nn : 0 ≤ r := by
    have hηLn : η * L * (n : ℝ) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hη_le (by positivity : 0 ≤ 2 * L * (n : ℝ))
      field_simp [(by positivity : 2 * L * (n : ℝ) ≠ 0)] at this; linarith
    dsimp only [r]; nlinarith
  have hfloor_nn : 0 ≤ floor := by dsimp only [floor]; positivity
  have hmain := rr_multi_epoch_global_conv_pl h2 hL hμ hσ hη_pos hη_le hμ_le_L
    fi grad hsm hlip hpl hvar K x0
  have hr_pow_le : r ^ K ≤ Real.exp (-(μ * η * (n : ℝ) * (K : ℝ) / 2)) := by
    calc r ^ K ≤ (Real.exp (-(μ * η * (n : ℝ) / 2))) ^ K :=
          pow_le_pow_left₀ hr_nn (by dsimp only [r]; linarith [Real.add_one_le_exp (-(μ * η * (n : ℝ) / 2))]) K
      _ = Real.exp (-(μ * η * (n : ℝ) * (K : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_le : Real.exp (-(μ * η * (n : ℝ) * (K : ℝ) / 2)) ≤
      Real.exp (-μ * (K : ℝ) / (4 * L)) + 1 / ((K : ℝ) ^ 2 * (n : ℝ)) := by
    rcases le_total (1 / (2 * L * (n : ℝ)))
        (2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ))) with hmin | hmin
    · have hη_eq : η = 1 / (2 * L * (n : ℝ)) := min_eq_left hmin
      have heq : -(μ * η * (n : ℝ) * (K : ℝ) / 2) = -μ * (K : ℝ) / (4 * L) := by
        rw [hη_eq]; field_simp [hL.ne', hn_pos.ne']; ring
      rw [heq]; linarith [show (0 : ℝ) ≤ 1 / ((K : ℝ) ^ 2 * (n : ℝ)) by positivity]
    · have hη_eq : η = 2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ)) :=
        min_eq_right hmin
      have heq : -(μ * η * (n : ℝ) * (K : ℝ) / 2) = -Real.log ((K : ℝ) ^ 2 * (n : ℝ)) := by
        rw [hη_eq]; field_simp [hμ.ne', hn_pos.ne', hK_pos.ne']
      rw [heq, Real.exp_neg, Real.exp_log (by positivity), one_div]
      linarith [Real.exp_pos (-μ * (K : ℝ) / (4 * L))]
  have hfloor_le : floor ≤
      (32 / 9 : ℝ) * L ^ 2 * σSq * (Real.log ((K : ℝ) ^ 2 * (n : ℝ))) ^ 2 /
        (μ ^ 3 * (K : ℝ) ^ 2 * (n : ℝ)) := by
    dsimp only [floor]
    have hη_sq : η ^ 2 ≤ (2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ))) ^ 2 := by
      nlinarith
    calc (8 / 9 : ℝ) * η ^ 2 * L ^ 2 * (n : ℝ) * σSq / μ
        ≤ (8 / 9 : ℝ) * (2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ))) ^ 2 *
            L ^ 2 * (n : ℝ) * σSq / μ := by gcongr
      _ = (32 / 9 : ℝ) * L ^ 2 * σSq * (Real.log ((K : ℝ) ^ 2 * (n : ℝ))) ^ 2 /
            (μ ^ 3 * (K : ℝ) ^ 2 * (n : ℝ)) := by field_simp [hμ.ne', hn_pos.ne', hK_pos.ne']; ring
  have h1r : (1 - r ^ K) * floor ≤ floor := by nlinarith [pow_nonneg hr_nn K]
  exact hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hr_pow_le.trans hexp_le) hgap_nn)
    (h1r.trans hfloor_le))

/-! ### 3. Exact `n = 2` Separation Witnesses (`RR` vs `WR-SGD` vs Fixed Cyclic) -/

/-- **O50 Theorem 4 (`n = 2` Exact `RR` vs `WR-SGD` vs Fixed-Cyclic Separation)**:
For `f₀(x) = ½(x - 1)²`, `f₁(x) = ½(x + 1)²` (`f(x) = ½ x² + 1`, `f_* = 1`, `L = μ = σ² = 1`),
from `x₀ = 0` for ALL `η ∈ (0, 1)`:
1. Exact 1-epoch **Random Reshuffling**: `𝔼_RR[f(x₂) - f_*] = ½ η⁴`;
2. Exact 2-step **With-Replacement SGD**: `𝔼_WR[f(x₂) - f_*] = η²(1 - η + ½ η²)`;
3. Strict dominance `𝔼_RR < 𝔼_WR` with exact ratio `η² / (2 - 2η + η²) < 1` (`Θ(η²)` gain!);
4. **Fixed cyclic order `(0, 1)`** (no reshuffling!) has exact fixed point `x_* = -η / (2 - η)`
   with permanent loss `½ (η / (2 - η))² > ½ η⁴` for ALL `η ∈ (0, 1)`! -/
theorem rr_vs_wr_vs_cyclic_quadratic_witness {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let grad : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then x - 1 else x + 1
    let loss : ℝ → ℝ := fun x => x ^ 2 / 2
    let rrVal := permExpect (fun π : Equiv.Perm (Fin 2) => loss (rrEpoch grad η π 0))
    let wrVal := (∑ s : Fin 2 → Fin 2, loss ((fun x i => x - η * grad i x)
      ((fun x i => x - η * grad i x) 0 (s 0)) (s 1))) / 4
    let xFix := -η / (2 - η)
    rrVal = η ^ 4 / 2 ∧
    wrVal = η ^ 2 * (1 - η + η ^ 2 / 2) ∧
    rrVal < wrVal ∧
    rrVal / wrVal = η ^ 2 / (2 - 2 * η + η ^ 2) ∧
    rrEpoch grad η (Equiv.refl (Fin 2)) xFix = xFix ∧
    rrVal < loss xFix := by
  intro grad loss rrVal wrVal xFix
  have heq_perm : ∀ π : Equiv.Perm (Fin 2), π = Equiv.refl (Fin 2) ∨ π = Equiv.swap 0 1 := by
    intro π
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hfin2 (π 0) with h0 | h0 <;> rcases hfin2 (π 1) with h1 | h1
    · exfalso; have h01 : (0 : Fin 2) = 1 := π.injective (h0.trans h1.symm); cases h01
    · left; apply Equiv.ext; intro i; fin_cases i <;> simp [h0, h1]
    · right; apply Equiv.ext; intro i; fin_cases i <;> simp [h0, h1]
    · exfalso; have h01 : (0 : Fin 2) = 1 := π.injective (h0.trans h1.symm); cases h01
  have huniv_perm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl (Fin 2), Equiv.swap 0 1} := by
    ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact heq_perm π
  have hne_perm : Equiv.refl (Fin 2) ≠ Equiv.swap (0 : Fin 2) 1 := by
    intro h; have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h; simp at this
  have hrr_id : rrEpoch grad η (Equiv.refl (Fin 2)) 0 = -(η ^ 2) := by
    simp [rrEpoch, rrInner, grad]; ring
  have hrr_sw : rrEpoch grad η (Equiv.swap 0 1) 0 = η ^ 2 := by
    simp [rrEpoch, rrInner, grad, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have hrr : rrVal = η ^ 4 / 2 := by
    dsimp only [rrVal]; unfold permExpect
    rw [huniv_perm, Finset.sum_pair hne_perm, hrr_id, hrr_sw]
    simp only [loss, Nat.factorial]; norm_num; ring
  have hwr : wrVal = η ^ 2 * (1 - η + η ^ 2 / 2) := by
    dsimp only [wrVal]
    have hsum_fn : (∑ s : Fin 2 → Fin 2, loss ((fun x i => x - η * grad i x)
        ((fun x i => x - η * grad i x) 0 (s 0)) (s 1))) =
        ∑ a : Fin 2, ∑ b : Fin 2, loss ((fun x i => x - η * grad i x)
          ((fun x i => x - η * grad i x) 0 a) b) := by
      have hsig := Finset.sum_sigma (Finset.univ : Finset (Fin 2)) (fun _ => (Finset.univ : Finset (Fin 2)))
        (fun p : Σ _ : Fin 2, Fin 2 => loss ((fun x i => x - η * grad i x)
          ((fun x i => x - η * grad i x) 0 p.1) p.2))
      refine (Finset.sum_bij (t := (Finset.univ : Finset (Fin 2)).sigma (fun _ => (Finset.univ : Finset (Fin 2))))
        (fun (s : Fin 2 → Fin 2) _ => (⟨s 0, s 1⟩ : Σ _ : Fin 2, Fin 2)) ?_ ?_ ?_ ?_).trans hsig
      · intro s _; simp
      · intro s₁ _ s₂ _ h; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        funext i; fin_cases i <;> [exact h.1; exact h.2]
      · rintro ⟨a, b⟩ _; exact ⟨![a, b], Finset.mem_univ _, rfl⟩
      · intro s _; rfl
    rw [hsum_fn, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [loss, grad]; ring
  have hden_pos : 0 < 2 - 2 * η + η ^ 2 := by nlinarith
  have hfix : rrEpoch grad η (Equiv.refl (Fin 2)) xFix = xFix := by
    simp [rrEpoch, rrInner, grad, xFix]
    field_simp [(by linarith : 2 - η ≠ 0)]; ring
  refine ⟨hrr, hwr, ?_, ?_, hfix, ?_⟩
  · rw [hrr, hwr]; nlinarith [sq_pos_of_pos hη0, sq_pos_of_pos (by linarith : 0 < 1 - η)]
  · rw [hrr, hwr]; field_simp [hη0.ne', hden_pos.ne']
  · rw [hrr]; dsimp only [loss, xFix]
    rw [div_pow, div_div, lt_div_iff₀ (by nlinarith : 0 < (2 - η) ^ 2 * 2)]
    have hprod_lt : η * (2 - η) < 1 := by nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - η)]
    have hprod_sq : (η * (2 - η)) ^ 2 < 1 := by nlinarith [mul_pos hη0 (by linarith : 0 < 2 - η)]
    have hmul := mul_lt_mul_of_pos_left hprod_sq (sq_pos_of_pos hη0)
    linarith

/-- **O50 Theorem 5 (Genuine Strictly Non-Convex `μ`-PL Finite-Sum RR Witness)**:
With `n = 2`, `f₀(x) = 2 * O49.nonconvexPLObj x + x`, `f₁(x) = 2 * O49.nonconvexPLObj x - x`,
the average `f(x) = x² + 2 sin² x` is strictly **non-convex** (`f''(π/2) = -2 < 0`),
each `f_i` is `6`-smooth, `f` is `(2/27)`-PL with `f_* = 0`, `empVar(∇f_0, ∇f_1) ≡ 1`,
and `rr_tuned_rate_pl` applies unconditionally for ALL `K ≥ 1`! -/
theorem nonconvex_pl_rr_epoch_witness (K : ℕ) (hK : 1 ≤ K) (x0 : ℝ) :
    let fi : Fin 2 → ℝ → ℝ := fun i x =>
      2 * nonconvexPLObj x + (if i = 0 then x else -x)
    let grad : Fin 2 → ℝ → ℝ := fun i x =>
      2 * nonconvexPLGrad x + (if i = 0 then 1 else -1)
    let f : ℝ → ℝ := fun x => (∑ i : Fin 2, fi i x) / 2
    let η := min (1 / (2 * 6 * (2 : ℝ))) (2 * Real.log ((K : ℝ) ^ 2 * 2) / ((2 / 27) * 2 * (K : ℝ)))
    (∃ x : ℝ, deriv (avgGrad grad) x < 0) ∧
    (∀ x : ℝ, empVar (fun i => grad i x) = 1) ∧
    rrTrajExpect grad η f K x0 ≤
      (Real.exp (-(2 / 27 : ℝ) * (K : ℝ) / (4 * 6)) + 1 / ((K : ℝ) ^ 2 * 2)) * f x0 +
      (32 / 9 : ℝ) * 6 ^ 2 * 1 * (Real.log ((K : ℝ) ^ 2 * 2)) ^ 2 /
        ((2 / 27 : ℝ) ^ 3 * (K : ℝ) ^ 2 * 2) := by
  intro fi grad f η
  have havg_eq : ∀ x, avgGrad grad x = 2 * nonconvexPLGrad x := fun x => by
    unfold avgGrad empMean; rw [Fin.sum_univ_two]; simp [grad]; ring
  have hf_eq : ∀ x, f x = 2 * nonconvexPLObj x := fun x => by
    dsimp only [f]; rw [Fin.sum_univ_two]; simp [fi]; ring
  have ⟨h3sm, hpl_base⟩ := nonconvexPLObj_smooth_and_pl
  have hsm_i : ∀ i : Fin 2, IsLSmooth 6 (fi i) (grad i) := fun i x y => by
    have h0 := h3sm x y
    dsimp only [fi, grad]
    have hi0 : inner ℝ (nonconvexPLGrad x) (y - x) = (y - x) * nonconvexPLGrad x := rfl
    have hi1 : inner ℝ (2 * nonconvexPLGrad x + (if i = 0 then (1 : ℝ) else -1)) (y - x) =
        (y - x) * (2 * nonconvexPLGrad x + (if i = 0 then 1 else -1)) := rfl
    rw [hi0] at h0; rw [hi1]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; linarith
    · simp only [hi, ↓reduceIte]; linarith
  have hlip_i : ∀ i : Fin 2, ∀ x y : ℝ, ‖grad i y - grad i x‖ ≤ 6 * ‖y - x‖ := fun i x y => by
    have hd : ∀ t : ℝ, HasDerivAt nonconvexPLGrad (1 + 2 * Real.cos (2 * t)) t :=
      hasDerivAt_nonconvexPLGrad
    have hmvt : ‖nonconvexPLGrad y - nonconvexPLGrad x‖ ≤ 3 * ‖y - x‖ :=
      (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := nonconvexPLGrad) (f' := fun t => 1 + 2 * Real.cos (2 * t))
        (fun t _ => (hd t).hasDerivWithinAt)
        (fun t _ => by
          rw [Real.norm_eq_abs]
          have hc := Real.abs_cos_le_one (2 * t)
          rw [abs_le] at hc ⊢; constructor <;> linarith)
        (Set.mem_univ x) (Set.mem_univ y)
    have hsub : grad i y - grad i x = 2 * (nonconvexPLGrad y - nonconvexPLGrad x) := by
      dsimp only [grad]; by_cases hi : i = 0 <;> simp [hi] <;> ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.norm_eq_abs]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    linarith
  have hpl_f : IsMuPL (2 / 27) 0 f (avgGrad grad) := by
    refine ⟨fun x => by rw [hf_eq x]; dsimp only [nonconvexPLObj]; positivity, fun x => ?_⟩
    rw [hf_eq x, havg_eq x]
    have h := hpl_base.2 x
    simp only [sub_zero, Real.norm_eq_abs, sq_abs] at h ⊢
    rw [show (2 * nonconvexPLGrad x) ^ 2 = 4 * nonconvexPLGrad x ^ 2 by ring]
    linarith
  have hvar_eq : ∀ x : ℝ, empVar (fun i => grad i x) = 1 := fun x => by
    unfold empVar empMean
    have hm : (2 : ℝ)⁻¹ • ∑ i : Fin 2, grad i x = 2 * nonconvexPLGrad x := by
      rw [Fin.sum_univ_two]; simp [grad, smul_eq_mul]; ring
    simp only [Nat.cast_ofNat]
    rw [hm, Fin.sum_univ_two]
    simp [grad]; norm_num
  have hnc : ∃ x : ℝ, deriv (avgGrad grad) x < 0 := by
    refine ⟨Real.pi / 2, ?_⟩
    have heq : avgGrad grad = fun x => 2 * nonconvexPLGrad x := funext havg_eq
    rw [heq]
    have hd := (hasDerivAt_nonconvexPLGrad (Real.pi / 2)).const_mul 2
    rw [hd.deriv, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; norm_num
  have hf_nn : 0 ≤ f x0 - 0 := by
    rw [sub_zero, hf_eq x0]; dsimp only [nonconvexPLObj]; positivity
  refine ⟨hnc, hvar_eq, ?_⟩
  have h := rr_tuned_rate_pl (by norm_num : 2 ≤ 2) hK
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 2 / 27)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (2 / 27 : ℝ) ≤ 6)
    fi grad hsm_i hlip_i hpl_f (fun x => (hvar_eq x).le) x0 hf_nn
  simpa only [sub_zero, Nat.cast_ofNat] using h

end TheoryLab.NNSubRiemannian.O50RandomReshuffling
