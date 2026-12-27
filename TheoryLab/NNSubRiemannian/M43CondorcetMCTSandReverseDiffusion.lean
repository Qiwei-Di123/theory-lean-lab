import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M39TestTimeScalingAndDiffusionKL

/-!
# M43 (`M-9` | Level-2 Deepening): Condorcet Majority Vote & Branching-Tree Phase Transition,
# UCB1 / PUCT MCTS Regret & `d`-D Reverse-Diffusion Score-Error KL / `W₂` Contraction

Deepens the **Level-2 Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws (`M-9`)**
frontier (**203rd Lean file in `TheoryLab`!**), directly reusing `M39.gaussKL` and extending `M39`
from beam-1 / 1D forward DDPM to multi-branch search, UCB1/PUCT MCTS, and `d`-D reverse diffusion:

1. **`majority_vote_condorcet_and_branching_backtracking`**:
   - Exact odd-sample `(2m + 1)` Condorcet majority-vote error `majErr p m` and win probability
     `majWin p m = 1 - majErr p m`: exact symmetry `majErr p m + majErr (1 - p) m = 1`, exact
     1-step recurrence `majErr p (m + 1) - majErr p m = C(2m + 1, m) p^{m+1} (1 - p)^{m+1} (1 - 2p)`,
     sharp `p = 1/2` phase transition, elementary Chernoff decay
     `majErr p m ≤ (1 - p) (4 p (1 - p))^m → 0` for `p > 1/2` (and `→ 1` for `p < 1/2`).
   - Depth-`H`, `B`-branch Galton–Watson backtracking reasoning-tree extinction recursion
     `gwExtinct p B (H + 1) = (1 - p + p * gwExtinct p B H)^B`: subcritical decay
     `1 - gwExtinct ≤ (B p)^H → 0` (`B p < 1`), critical `B = 2, p = 1/2` decay `≤ 4 / (H + 4) → 0`,
     supercritical exact fixed point `q* ∈ (0, 1)` & uniform survival `≥ 1 - q* > 0` (`B ≥ 2, B p > 1`),
     and exact `B = 2, p > 1/2` closed form `q* = ((1 - p) / p)²`, survival `≥ (2p - 1) / p²`.

2. **`ucb1_mcts_regret_and_optimistic_allocation`**:
   - Deterministic finite-sample UCB1 separation lemma (`n_i ≥ 4 c log t / Δ_i² ⇒ ucbScore(i) ≤ ucbScore(i*)`
     under confidence containment, strict when `>`).
   - Problem-dependent logarithmic regret `Regret(T) ≤ ∑_{i ≠ i*} (4 c log T / Δ_i + Δ_i)` and
     gap-free worst-case bound `Regret(T) ≤ 2 √(4 c K T log T) + K` vs linear `Ω(T)` uniform
     round-robin exploration.
   - AlphaZero PUCT strict monotonicity in `(Q, P)`, strict decrease in `n`, and exact equal-`Q`
     prior-proportional equilibrium `P₁ / (1 + n₁) = P₂ / (1 + n₂)`.

3. **`multidim_reverse_diffusion_score_error_kl_and_w2`**:
   - Exact `d`-D isotropic Gaussian transition KL `‖μ₁ - μ₂‖₂² / (2 v)` yielding exact 1-step
     reverse-diffusion score-error KL `h_k ‖s*_k - ŝ_k‖₂²`, `K`-step chain-rule path-KL bound
     `KL_init + ∑ h_k εSq_k`, `d`-D diagonal VP-DDPM forward prior contraction reusing `M39.gaussKL`
     (`≤ (1 - β)^T diagGaussKL μ₀ v₀ → 0`), and Pinsker TV generation error bound.
   - Arbitrary real-normed-space synchronous-coupling `W₂` error recursion distinguishing strongly
     log-concave uniform boundedness (`0 ≤ ρ < 1 ⇒ ≤ ρ^k ‖Δ₀‖ + δ / (1 - ρ)`) from non-log-concave
     exponential drift (`1 < ρ ⇒ ≤ ρ^k ‖Δ₀‖ + (ρ^k - 1) / (ρ - 1) · δ`).

4. **`reasoning_search_diffusion_m43_witness`**:
   - Concrete witnesses for Condorcet (`p = 3/4` vs `1/4`), Galton–Watson `B = 2` (`p = 1/3` vs
     `p = 3/4` `8/9` floor), UCB1 (`K = 2, Δ = 1/2, c = 2`) & PUCT, and `d = 4` reverse diffusion
     (`h = 1/10, K = 10, ε = 1/5`, `ρ = 1/2` vs `ρ = 3/2`).
-/

open BigOperators Filter
open scoped Topology

namespace TheoryLab.NNSubRiemannian.M43

noncomputable section

/-! ### Part 1: Condorcet Majority Vote & Galton–Watson Reasoning-Tree Phase Transition -/

def binTerm (p : ℝ) (n k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

def majErr (p : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), binTerm p (2 * m + 1) k

def majWin (p : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (m + 1) (2 * m + 2), binTerm p (2 * m + 1) k

def gwExtinct (p : ℝ) (B : ℕ) : ℕ → ℝ
  | 0 => 0
  | H + 1 => (1 - p + p * gwExtinct p B H) ^ B

private lemma binTerm_sum_one (p : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binTerm p n k = 1 := by
  have h := add_pow p (1 - p) n
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binTerm; ring

private lemma majErr_add_majWin (p : ℝ) (m : ℕ) :
    majErr p m + majWin p m = 1 := by
  unfold majErr majWin
  rw [Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ 2 * m + 2)]
  exact binTerm_sum_one p (2 * m + 1)

private lemma majErr_one_sub (p : ℝ) (m : ℕ) :
    majErr (1 - p) m = majWin p m := by
  unfold majErr majWin
  refine Finset.sum_nbij (fun k => 2 * m + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at hab; omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj
    exact ⟨2 * m + 1 - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hle : k ≤ 2 * m + 1 := by omega
    unfold binTerm
    have hch : Nat.choose (2 * m + 1) (2 * m + 1 - k) = Nat.choose (2 * m + 1) k :=
      Nat.choose_symm hle
    have hsub : 2 * m + 1 - (2 * m + 1 - k) = k := by omega
    have h1p : 1 - (1 - p) = p := by ring
    rw [hch, hsub, h1p]; ring

private lemma majErr_sym (p : ℝ) (m : ℕ) :
    majErr p m + majErr (1 - p) m = 1 := by
  rw [majErr_one_sub, majErr_add_majWin]

private lemma binTerm_step_two (p : ℝ) (n k : ℕ) :
    binTerm p (n + 2) k =
      (1 - p) ^ 2 * binTerm p n k +
      2 * p * (1 - p) * (if k = 0 then 0 else binTerm p n (k - 1)) +
      p ^ 2 * (if k ≤ 1 then 0 else binTerm p n (k - 2)) := by
  unfold binTerm
  match k with
  | 0 =>
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      ↓reduceIte, mul_zero, add_zero, show (0 : ℕ) ≤ 1 by omega]
    ring
  | 1 =>
    simp only [↓reduceIte,
      Nat.sub_self, show (1 : ℕ) ≤ 1 by omega, mul_zero, add_zero, Nat.choose_one_right,
      Nat.choose_zero_right, pow_one, pow_zero, Nat.sub_zero]
    have hsub : n + 2 - 1 = n + 1 := by omega
    have hsub2 : n + 1 - 1 = n := by omega
    rw [hsub]
    push_cast
    by_cases hn : n = 0
    · subst hn; simp
    · have : n - 1 + 1 = n := by omega
      have hpw : (1 - p) ^ n = (1 - p) ^ (n - 1) * (1 - p) := by
        conv_lhs => rw [← this]
        rw [pow_succ]
      have hpw1 : (1 - p) ^ (n + 1) = (1 - p) ^ n * (1 - p) := pow_succ _ _
      rw [hpw1, hpw]; ring
  | j + 2 =>
    have hne0 : j + 2 ≠ 0 := by omega
    have hnot1 : ¬ j + 2 ≤ 1 := by omega
    simp only [hne0, hnot1, ↓reduceIte, show j + 2 - 1 = j + 1 by omega,
      show j + 2 - 2 = j by omega]
    have hch : Nat.choose (n + 2) (j + 2) =
        Nat.choose n (j + 2) + 2 * Nat.choose n (j + 1) + Nat.choose n j := by
      rw [Nat.choose_succ_succ (n + 1) (j + 1), Nat.choose_succ_succ n (j + 1),
        Nat.choose_succ_succ n j]; ring
    have hchR : (Nat.choose (n + 2) (j + 2) : ℝ) =
        (Nat.choose n (j + 2) : ℝ) + 2 * (Nat.choose n (j + 1) : ℝ) + (Nat.choose n j : ℝ) := by
      exact_mod_cast hch
    rw [hchR]
    have hs1 : n + 2 - (j + 2) = n - j := by omega
    rw [hs1]
    have ht1 : (1 - p) ^ 2 * ((Nat.choose n (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - (j + 2))) =
        (Nat.choose n (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - j) := by
      by_cases hle : j + 2 ≤ n
      · have : n - (j + 2) + 2 = n - j := by omega
        calc (1 - p) ^ 2 * ((Nat.choose n (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - (j + 2)))
            = (Nat.choose n (j + 2) : ℝ) * p ^ (j + 2) * ((1 - p) ^ (n - (j + 2)) * (1 - p) ^ 2) := by ring
          _ = (Nat.choose n (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - (j + 2) + 2) := by rw [← pow_add]
          _ = (Nat.choose n (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - j) := by rw [this]
      · have hlt : n < j + 2 := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    have ht2 : 2 * p * (1 - p) * ((Nat.choose n (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1))) =
        2 * (Nat.choose n (j + 1) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - j) := by
      by_cases hle : j + 1 ≤ n
      · have : n - (j + 1) + 1 = n - j := by omega
        calc 2 * p * (1 - p) * ((Nat.choose n (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)))
            = 2 * (Nat.choose n (j + 1) : ℝ) * (p ^ (j + 1) * p) * ((1 - p) ^ (n - (j + 1)) * (1 - p)) := by ring
          _ = 2 * (Nat.choose n (j + 1) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - (j + 1) + 1) := by
              rw [← pow_succ, ← pow_succ]
          _ = 2 * (Nat.choose n (j + 1) : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - j) := by rw [this]
      · have hlt : n < j + 1 := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    have ht3 : p ^ 2 * ((Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)) =
        (Nat.choose n j : ℝ) * p ^ (j + 2) * (1 - p) ^ (n - j) := by
      rw [show p ^ (j + 2) = p ^ j * p ^ 2 by rw [← pow_add]]
      ring
    rw [ht1, ht2, ht3]; ring

private lemma majErr_succ_sub (p : ℝ) (m : ℕ) :
    majErr p (m + 1) - majErr p m =
      (Nat.choose (2 * m + 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (1 - 2 * p) := by
  have hrec : majErr p (m + 1) =
      (1 - p) ^ 2 * (majErr p m + binTerm p (2 * m + 1) (m + 1)) +
      2 * p * (1 - p) * majErr p m +
      p ^ 2 * (majErr p m - binTerm p (2 * m + 1) m) := by
    unfold majErr
    have hn : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hn]
    have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.range (m + 2)) =>
      binTerm_step_two p (2 * m + 1) k
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs1 : ∑ k ∈ Finset.range (m + 2), binTerm p (2 * m + 1) k =
        (∑ k ∈ Finset.range (m + 1), binTerm p (2 * m + 1) k) + binTerm p (2 * m + 1) (m + 1) :=
      Finset.sum_range_succ _ (m + 1)
    have hs2 : ∑ k ∈ Finset.range (m + 2), (if k = 0 then (0 : ℝ) else binTerm p (2 * m + 1) (k - 1)) =
        ∑ k ∈ Finset.range (m + 1), binTerm p (2 * m + 1) k := by
      rw [Finset.sum_range_succ']; simp
    have hs3 : ∑ k ∈ Finset.range (m + 2), (if k ≤ 1 then (0 : ℝ) else binTerm p (2 * m + 1) (k - 2)) =
        (∑ k ∈ Finset.range (m + 1), binTerm p (2 * m + 1) k) - binTerm p (2 * m + 1) m := by
      cases m with
      | zero => simp [Finset.sum_range_succ]
      | succ m' =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [show (0 : ℕ) ≤ 1 by omega, show (0 : ℕ) + 1 ≤ 1 by omega,
          ↓reduceIte, add_zero,
          show ∀ k : ℕ, ¬ (k + 1 + 1 ≤ 1) by intro k; omega,
          show ∀ k : ℕ, k + 1 + 1 - 2 = k by intro k; omega]
        rw [show 2 * (m' + 1) + 1 = 2 * m' + 3 by omega]
        rw [Finset.sum_range_succ _ (m' + 1)]
        ring
    rw [hs1, hs2, hs3]
  have hch : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this
  have hbt1 : binTerm p (2 * m + 1) (m + 1) =
      (Nat.choose (2 * m + 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ m := by
    unfold binTerm
    rw [hch, show 2 * m + 1 - (m + 1) = m by omega]
  have hbt0 : binTerm p (2 * m + 1) m =
      (Nat.choose (2 * m + 1) m : ℝ) * p ^ m * (1 - p) ^ (m + 1) := by
    unfold binTerm
    rw [show 2 * m + 1 - m = m + 1 by omega]
  rw [hrec, hbt1, hbt0, pow_succ p m, pow_succ (1 - p) m]
  ring

private lemma choose_half_sum (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℝ) = (2 : ℝ) ^ (2 * m) := by
  have htot := Nat.sum_range_choose (2 * m + 1)
  have hsplit : (∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) k) +
      (∑ k ∈ Finset.Ico (m + 1) (2 * m + 2), Nat.choose (2 * m + 1) k) = 2 ^ (2 * m + 1) := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ 2 * m + 2)]
    exact htot
  have hsym : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 2), Nat.choose (2 * m + 1) k =
      ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) k := by
    refine Finset.sum_nbij (fun k => 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨2 * m + 1 - j, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact (Nat.choose_symm (by omega : k ≤ 2 * m + 1)).symm
  rw [hsym] at hsplit
  have h2 : 2 * ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) k = 2 * 2 ^ (2 * m) := by
    rw [show 2 * 2 ^ (2 * m) = 2 ^ (2 * m + 1) by rw [pow_succ]; ring]; omega
  have hnat : ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) k = 2 ^ (2 * m) := by omega
  exact_mod_cast hnat

private lemma one_sub_mul_le_pow_local {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (B : ℕ) :
    1 - (B : ℝ) * x ≤ (1 - x) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [pow_succ]
    have hnn : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (B : ℝ) * x) * (1 - x) ≤ (1 - x) ^ B * (1 - x) :=
      mul_le_mul_of_nonneg_right ih hnn
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg B) (sq_nonneg x)]

private lemma gwExtinct_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : ℕ) (H : ℕ) :
    0 ≤ gwExtinct p B H ∧ gwExtinct p B H ≤ gwExtinct p B (H + 1) ∧ gwExtinct p B H ≤ 1 := by
  induction H with
  | zero =>
    simp only [gwExtinct]
    exact ⟨le_rfl, pow_nonneg (by linarith) B, zero_le_one⟩
  | succ H ih =>
    have hb_nn : 0 ≤ 1 - p + p * gwExtinct p B H := by nlinarith
    have hb_le1 : 1 - p + p * gwExtinct p B H ≤ 1 := by nlinarith
    have hb_next : 1 - p + p * gwExtinct p B H ≤ 1 - p + p * gwExtinct p B (H + 1) := by nlinarith
    exact ⟨pow_nonneg hb_nn B,
      pow_le_pow_left₀ hb_nn hb_next B,
      pow_le_one₀ hb_nn hb_le1⟩

/-- **Theorem 1 (`M-9`)**: Exact odd-sample Condorcet majority-vote symmetry, 1-step recurrence,
sharp `p = 1/2` phase transition, elementary Chernoff decay, and Galton–Watson `B`-branch
reasoning-tree subcritical/critical/supercritical phase transition. -/
theorem majority_vote_condorcet_and_branching_backtracking :
    -- (1) Condorcet odd-sample majority vote
    (∀ (p : ℝ) (m : ℕ), majErr p m + majWin p m = 1) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p m + majErr (1 - p) m = 1) ∧
    (∀ m : ℕ, majErr (1 / 2) m = 1 / 2) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p (m + 1) - majErr p m =
      (Nat.choose (2 * m + 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (1 - 2 * p)) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      (∀ m : ℕ, majErr p m ≤ (1 - p) * (4 * p * (1 - p)) ^ m) ∧
      Tendsto (majErr p) atTop (𝓝 0) ∧
      (p < 1 → ∀ m : ℕ, 1 ≤ m → majErr p m < 1 - p ∧ p < majWin p m)) ∧
    (∀ (p : ℝ), 0 ≤ p → p < 1 / 2 →
      Tendsto (majErr p) atTop (𝓝 1) ∧
      (0 < p → ∀ m : ℕ, 1 ≤ m → 1 - p < majErr p m ∧ majWin p m < p)) ∧
    -- (2) Galton–Watson B-branch backtracking reasoning tree
    (∀ (p : ℝ) (B H : ℕ), 0 ≤ p → p ≤ 1 →
      0 ≤ gwExtinct p B H ∧ gwExtinct p B H ≤ gwExtinct p B (H + 1) ∧ gwExtinct p B H ≤ 1 ∧
      1 - gwExtinct p B H ≤ ((B : ℝ) * p) ^ H) ∧
    (∀ (p : ℝ) (B : ℕ), 0 ≤ p → p ≤ 1 → (B : ℝ) * p < 1 →
      Tendsto (fun H : ℕ => 1 - gwExtinct p B H) atTop (𝓝 0)) ∧
    (∀ (p : ℝ) (B : ℕ), 0 < p → p < 1 → 2 ≤ B → 1 < (B : ℝ) * p →
      ∃ qStar : ℝ, 0 < qStar ∧ qStar < 1 ∧ (1 - p + p * qStar) ^ B = qStar ∧
        ∀ H : ℕ, 1 - qStar ≤ 1 - gwExtinct p B H) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      let qStar := ((1 - p) / p) ^ 2
      qStar < 1 ∧ (1 - p + p * qStar) ^ 2 = qStar ∧
      ∀ H : ℕ, (2 * p - 1) / p ^ 2 ≤ 1 - gwExtinct p 2 H) ∧
    (∀ H : ℕ, 1 - gwExtinct (1 / 2) 2 H ≤ 4 / ((H : ℝ) + 4)) := by
  have hhalf : ∀ m : ℕ, majErr (1 / 2) m = 1 / 2 := fun m => by
    have h := majErr_sym (1 / 2) m
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; linarith
  have hchernoff : ∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      ∀ m : ℕ, majErr p m ≤ (1 - p) * (4 * p * (1 - p)) ^ m := by
    intro p hp1 hp2 m
    unfold majErr
    have hterm : ∀ k ∈ Finset.range (m + 1),
        binTerm p (2 * m + 1) k ≤ (Nat.choose (2 * m + 1) k : ℝ) * ((p * (1 - p)) ^ m * (1 - p)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hkm : k ≤ m := by omega
      unfold binTerm
      have hpow_le : p ^ k * (1 - p) ^ (2 * m + 1 - k) ≤ (p * (1 - p)) ^ m * (1 - p) := by
        have hsub : 2 * m + 1 - k = (m - k) + (m + 1) := by omega
        have hmk : k + (m - k) = m := by omega
        rw [hsub, pow_add, mul_pow, pow_succ (1 - p) m]
        have h1mp_le_p : 1 - p ≤ p := by linarith
        have hle : (1 - p) ^ (m - k) ≤ p ^ (m - k) :=
          pow_le_pow_left₀ (by linarith) h1mp_le_p (m - k)
        calc p ^ k * ((1 - p) ^ (m - k) * ((1 - p) ^ m * (1 - p)))
            ≤ p ^ k * (p ^ (m - k) * ((1 - p) ^ m * (1 - p))) := by
              apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) k)
              exact mul_le_mul_of_nonneg_right hle (mul_nonneg (pow_nonneg (by linarith) m) (by linarith))
          _ = (p ^ k * p ^ (m - k)) * ((1 - p) ^ m * (1 - p)) := by ring
          _ = p ^ m * ((1 - p) ^ m * (1 - p)) := by rw [← pow_add, hmk]
          _ = p ^ m * (1 - p) ^ m * (1 - p) := by ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    calc ∑ k ∈ Finset.range (m + 1), binTerm p (2 * m + 1) k
        ≤ ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * m + 1) k : ℝ) * ((p * (1 - p)) ^ m * (1 - p)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℝ)) *
            ((p * (1 - p)) ^ m * (1 - p)) := (Finset.sum_mul ..).symm
      _ = (2 : ℝ) ^ (2 * m) * ((p * (1 - p)) ^ m * (1 - p)) := by rw [choose_half_sum m]
      _ = (1 - p) * (4 * p * (1 - p)) ^ m := by
          have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
          rw [h4]
          calc (4 : ℝ) ^ m * ((p * (1 - p)) ^ m * (1 - p))
              = (1 - p) * ((4 : ℝ) ^ m * (p * (1 - p)) ^ m) := by ring
            _ = (1 - p) * (4 * (p * (1 - p))) ^ m := by rw [← mul_pow]
            _ = (1 - p) * (4 * p * (1 - p)) ^ m := by ring
  have hgt_tend : ∀ (p : ℝ), 1 / 2 < p → p ≤ 1 → Tendsto (majErr p) atTop (𝓝 0) := by
    intro p hp1 hp2
    have hr0 : 0 ≤ 4 * p * (1 - p) := by nlinarith
    have hr1 : 4 * p * (1 - p) < 1 := by nlinarith
    have hhi : Tendsto (fun m : ℕ => (1 - p) * (4 * p * (1 - p)) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (1 - p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi ?_ (hchernoff p hp1 hp2)
    intro m; unfold majErr
    exact Finset.sum_nonneg fun k _ => by
      unfold binTerm; positivity [show (0 : ℝ) ≤ 1 - p by linarith, show (0 : ℝ) ≤ p by linarith]
  have hstrict_gt : ∀ (p : ℝ), 1 / 2 < p → p < 1 →
      ∀ m : ℕ, 1 ≤ m → majErr p m < 1 - p ∧ p < majWin p m := by
    intro p hp1 hp2 m hm
    have hmono : ∀ j : ℕ, majErr p (j + 1) < majErr p j := fun j => by
      have h := majErr_succ_sub p j
      have hch_pos : (0 : ℝ) < Nat.choose (2 * j + 1) j := by
        exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j + 1)
      have hprod_pos : 0 < (Nat.choose (2 * j + 1) j : ℝ) * p ^ (j + 1) * (1 - p) ^ (j + 1) := by
        positivity [show 0 < p by linarith, show 0 < 1 - p by linarith]
      nlinarith
    have hlt : majErr p m < majErr p 0 := by
      induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => exact hmono 0
        | succ k' => exact lt_trans (hmono (k' + 1)) (ih (by omega))
    have h0 : majErr p 0 = 1 - p := by simp [majErr, binTerm]
    rw [h0] at hlt
    exact ⟨hlt, by linarith [majErr_add_majWin p m]⟩
  have hsub_bd : ∀ (p : ℝ) (B H : ℕ), 0 ≤ p → p ≤ 1 →
      1 - gwExtinct p B H ≤ ((B : ℝ) * p) ^ H := by
    intro p B H hp0 hp1
    induction H with
    | zero => simp [gwExtinct]
    | succ H ih =>
      simp only [gwExtinct]
      have hq := gwExtinct_bounds hp0 hp1 B H
      set x := p * (1 - gwExtinct p B H)
      have hx0 : 0 ≤ x := mul_nonneg hp0 (by linarith [hq.2.2])
      have hx1 : x ≤ 1 := by nlinarith [hq.1]
      have hbern := one_sub_mul_le_pow_local hx0 hx1 B
      have hrew : 1 - p + p * gwExtinct p B H = 1 - x := by ring
      rw [hrew, pow_succ]
      calc 1 - (1 - x) ^ B ≤ (B : ℝ) * x := by linarith
        _ = (B : ℝ) * p * (1 - gwExtinct p B H) := by ring
        _ ≤ (B : ℝ) * p * ((B : ℝ) * p) ^ H :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg (Nat.cast_nonneg B) hp0)
        _ = ((B : ℝ) * p) ^ H * ((B : ℝ) * p) := by ring
  refine ⟨majErr_add_majWin, majErr_sym, hhalf, majErr_succ_sub,
    fun p hp1 hp2 => ⟨hchernoff p hp1 hp2, hgt_tend p hp1 hp2, fun hlt => hstrict_gt p hp1 hlt⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    have ht1 : Tendsto (fun m : ℕ => 1 - majErr (1 - p) m) atTop (𝓝 1) := by
      simpa using (hgt_tend (1 - p) (by linarith) (by linarith)).const_sub 1
    refine ⟨ht1.congr fun m => by linarith [majErr_sym p m], fun hp_pos m hm => ?_⟩
    have hs := hstrict_gt (1 - p) (by linarith) (by linarith) m hm
    have hsym := majErr_sym p m
    have hmw := majErr_add_majWin p m
    exact ⟨by linarith [hs.1], by linarith [hs.1]⟩
  · intro p B H hp0 hp1
    have hb := gwExtinct_bounds hp0 hp1 B H
    exact ⟨hb.1, hb.2.1, hb.2.2, hsub_bd p B H hp0 hp1⟩
  · intro p B hp0 hp1 hBp
    have hhi : Tendsto (fun H : ℕ => ((B : ℝ) * p) ^ H) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (Nat.cast_nonneg B) hp0) hBp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun H => by linarith [(gwExtinct_bounds hp0 hp1 B H).2.2])
      (fun H => hsub_bd p B H hp0 hp1)
  · intro p B hp0 hp1 hB hBp
    let g : ℝ → ℝ := fun q => (1 - p + p * q) ^ B - q
    have hg_deriv : ∀ q : ℝ, HasDerivAt g ((B : ℝ) * p * (1 - p + p * q) ^ (B - 1) - 1) q := by
      intro q
      have hlin : HasDerivAt (fun u : ℝ => 1 - p + p * u) p q := by
        simpa using ((hasDerivAt_id q).const_mul p).const_add (1 - p)
      have hpow := hlin.pow B
      convert hpow.sub (hasDerivAt_id q) using 1; ring
    have hg1 : g 1 = 0 := by simp [g]
    have hg0 : 0 < g 0 := by
      simp only [g, mul_zero, add_zero, sub_zero]
      exact pow_pos (by linarith) B
    have hg'1 : 0 < (B : ℝ) * p - 1 := by linarith
    have hdg1 : HasDerivAt g ((B : ℝ) * p - 1) 1 := by
      simpa using hg_deriv 1
    -- Near 1⁻, g(r) < 0 because g(1) = 0 and g'(1) > 0
    have hslope := hdg1.tendsto_slope_zero_left
    have hneg_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (g (1 + t) - g 1) > 0 := by
      filter_upwards [hslope.eventually (Ioi_mem_nhds hg'1)] with t ht
      exact ht
    have hmem_Ioo : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Ioo (-1 : ℝ) 0 := Ioo_mem_nhdsLT (by norm_num)
    have hex_t : ∃ t : ℝ, t ∈ Set.Ioo (-1 : ℝ) 0 ∧ 0 < t⁻¹ * (g (1 + t) - g 1) := by
      rcases (hmem_Ioo.and hneg_ev).exists with ⟨t, ht1, ht2⟩
      exact ⟨t, ht1, by simpa [smul_eq_mul] using ht2⟩
    rcases hex_t with ⟨t, ⟨ht_lo, ht_hi⟩, hpos_s⟩
    set r := 1 + t
    have hr_pos : 0 < r := by linarith
    have hr_lt1 : r < 1 := by linarith
    have hgr_neg : g r < 0 := by
      rw [hg1, sub_zero] at hpos_s
      have ht_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_hi
      nlinarith
    have hg_cont : ContinuousOn g (Set.Icc 0 r) :=
      fun q _ => (hg_deriv q).continuousAt.continuousWithinAt
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g r) (g 0) := ⟨hgr_neg.le, hg0.le⟩
    rcases intermediate_value_Icc' hr_pos.le hg_cont hzero_mem with ⟨qStar, ⟨hq_nn, hq_le_r⟩, hq_eq⟩
    have hq_pos : 0 < qStar := by
      rcases eq_or_lt_of_le hq_nn with rfl | hpos
      · linarith
      · exact hpos
    have hq_lt1 : qStar < 1 := lt_of_le_of_lt hq_le_r hr_lt1
    have hfp : (1 - p + p * qStar) ^ B = qStar := by
      simp only [g] at hq_eq; linarith
    refine ⟨qStar, hq_pos, hq_lt1, hfp, fun H => ?_⟩
    have hle : gwExtinct p B H ≤ qStar := by
      induction H with
      | zero => simpa [gwExtinct] using hq_pos.le
      | succ H ih =>
        simp only [gwExtinct]
        calc (1 - p + p * gwExtinct p B H) ^ B
            ≤ (1 - p + p * qStar) ^ B :=
              pow_le_pow_left₀ (by nlinarith [(gwExtinct_bounds hp0.le hp1.le B H).1]) (by nlinarith) B
          _ = qStar := hfp
    linarith
  · intro p hp1 hp2
    have hp_pos : 0 < p := by linarith
    set qStar := ((1 - p) / p) ^ 2
    have hq_lt1 : qStar < 1 := by
      have h0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp_pos.le
      have h1 : (1 - p) / p < 1 := (div_lt_one hp_pos).mpr (by linarith)
      nlinarith
    have hfp : (1 - p + p * qStar) ^ 2 = qStar := by
      dsimp only [qStar]; field_simp [hp_pos.ne']; ring
    refine ⟨hq_lt1, hfp, fun H => ?_⟩
    have hle : gwExtinct p 2 H ≤ qStar := by
      induction H with
      | zero => simpa [gwExtinct] using sq_nonneg ((1 - p) / p)
      | succ H ih =>
        simp only [gwExtinct]
        calc (1 - p + p * gwExtinct p 2 H) ^ 2
            ≤ (1 - p + p * qStar) ^ 2 :=
              pow_le_pow_left₀ (by nlinarith [(gwExtinct_bounds hp_pos.le hp2 2 H).1]) (by nlinarith) 2
          _ = qStar := hfp
    have hsurv : 1 - qStar = (2 * p - 1) / p ^ 2 := by
      dsimp only [qStar]; field_simp [hp_pos.ne']; ring
    linarith
  · intro H
    induction H with
    | zero => simp [gwExtinct]
    | succ H ih =>
      simp only [gwExtinct]
      set s := 1 - gwExtinct (1 / 2) 2 H
      have hb := gwExtinct_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 2 H
      have hs0 : 0 ≤ s := by linarith [hb.2.2]
      have hs1 : s ≤ 1 := by linarith [hb.1]
      have hstep : 1 - (1 - 1 / 2 + 1 / 2 * gwExtinct (1 / 2) 2 H) ^ 2 = s - s ^ 2 / 4 := by
        dsimp only [s]; ring
      rw [hstep]
      have hden1 : 0 < (H : ℝ) + 4 := by positivity
      have hden2 : 0 < ((H + 1 : ℕ) : ℝ) + 4 := by positivity
      have hmono_quad : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ 4 / ((H : ℝ) + 4) → u - u ^ 2 / 4 ≤
          4 / ((H : ℝ) + 4) - (4 / ((H : ℝ) + 4)) ^ 2 / 4 := by
        intro u hu0 hu1 hle_bd
        have hbd_le1 : 4 / ((H : ℝ) + 4) ≤ 1 := (div_le_one hden1).mpr (by linarith [Nat.cast_nonneg (α := ℝ) H])
        nlinarith
      calc s - s ^ 2 / 4
          ≤ 4 / ((H : ℝ) + 4) - (4 / ((H : ℝ) + 4)) ^ 2 / 4 := hmono_quad s hs0 hs1 ih
        _ ≤ 4 / (((H + 1 : ℕ) : ℝ) + 4) := by
            rw [show (((H + 1 : ℕ) : ℝ) + 4) = (H : ℝ) + 5 by push_cast; ring]
            rw [sub_le_iff_le_add]
            have hdiff : 4 / ((H : ℝ) + 4) - 4 / ((H : ℝ) + 5) = 4 / (((H : ℝ) + 4) * ((H : ℝ) + 5)) := by
              field_simp [hden1.ne', (by linarith : (H : ℝ) + 5 ≠ 0)]; ring
            have hsq_eq : (4 / ((H : ℝ) + 4)) ^ 2 / 4 = 4 / ((H : ℝ) + 4) ^ 2 := by
              field_simp [hden1.ne']
            have hle_sq : 4 / (((H : ℝ) + 4) * ((H : ℝ) + 5)) ≤ 4 / ((H : ℝ) + 4) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            linarith

/-! ### Part 2: UCB1 / MCTS Regret & AlphaZero PUCT Optimistic Allocation -/

def ucbRad (c t n : ℝ) : ℝ :=
  Real.sqrt (c * Real.log t / n)

def ucbScore (μhat c t n : ℝ) : ℝ :=
  μhat + ucbRad c t n

def puctScore (Q P cpuct N n : ℝ) : ℝ :=
  Q + cpuct * P * Real.sqrt N / (1 + n)

/-- **Theorem 2 (`M-9`)**: Finite-sample UCB1 separation lemma, problem-dependent `O(log T)`
regret, gap-free `O(√(K T log T))` regret vs linear `Ω(T)` uniform exploration, and AlphaZero PUCT
monotonicity & equal-`Q` prior-proportional equilibrium. -/
theorem ucb1_mcts_regret_and_optimistic_allocation
    {K : ℕ} (hK : 1 ≤ K) (iStar : Fin K) (μ : Fin K → ℝ)
    (hμ_lo : ∀ i : Fin K, 0 ≤ μ i) (hμ_hi : ∀ i : Fin K, μ i ≤ 1)
    (hopt : ∀ i : Fin K, μ i ≤ μ iStar)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let Δ := fun i : Fin K => μ iStar - μ i
    -- (1) Deterministic UCB1 separation lemma
    (∀ (i : Fin K) (μhat_i μhat_star t ni nStar : ℝ),
      1 ≤ t → 0 < ni → 0 < nStar → 0 < Δ i →
      |μhat_i - μ i| ≤ ucbRad c t ni →
      |μhat_star - μ iStar| ≤ ucbRad c t nStar →
      4 * c * Real.log t / (Δ i) ^ 2 ≤ ni →
      ucbScore μhat_i c t ni ≤ ucbScore μhat_star c t nStar ∧
      (4 * c * Real.log t / (Δ i) ^ 2 < ni →
        ucbScore μhat_i c t ni < ucbScore μhat_star c t nStar)) ∧
    -- (2) Problem-dependent O(log T) regret under concentration counts
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, 0 < Δ i →
        (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        ∑ i ∈ Finset.univ.erase iStar,
          (if 0 < Δ i then 4 * c * Real.log T / Δ i + Δ i else 0)) ∧
    -- (3) Gap-free O(√(K T log T)) worst-case regret
    (∀ (N : Fin K → ℕ),
      ∑ i : Fin K, (N i : ℝ) ≤ T →
      (∀ i : Fin K, 0 < Δ i → (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        2 * Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) + (K : ℝ)) ∧
    -- (4) Linear Ω(T) regret of uniform round-robin exploration
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, T / (K : ℝ) ≤ (N i : ℝ)) →
      (T / (K : ℝ)) * ∑ i ∈ Finset.univ.erase iStar, Δ i ≤ ∑ i : Fin K, Δ i * (N i : ℝ)) ∧
    -- (5) AlphaZero PUCT monotonicity & equal-Q prior-proportional equilibrium
    (∀ (Q1 Q2 P1 P2 cpuct N_tot n1 n2 : ℝ),
      0 < cpuct → 0 < N_tot → 0 ≤ n1 → 0 ≤ n2 →
      (Q1 < Q2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q2 P1 cpuct N_tot n1) ∧
      (P1 < P2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q1 P2 cpuct N_tot n1) ∧
      (0 < P1 → n1 < n2 → puctScore Q1 P1 cpuct N_tot n2 < puctScore Q1 P1 cpuct N_tot n1) ∧
      (puctScore Q1 P1 cpuct N_tot n1 = puctScore Q1 P2 cpuct N_tot n2 ↔
        P1 / (1 + n1) = P2 / (1 + n2))) := by
  dsimp only
  have hΔ_nn : ∀ i : Fin K, 0 ≤ μ iStar - μ i := fun i => by linarith [hopt i]
  have hΔ_le1 : ∀ i : Fin K, μ iStar - μ i ≤ 1 := fun i => by linarith [hμ_lo i, hμ_hi iStar]
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i μhat_i μhat_star t ni nStar ht hni hnS hΔi hci hcs hni_ge
    have hlo_s : μ iStar ≤ ucbScore μhat_star c t nStar := by
      unfold ucbScore; linarith [(abs_le.mp hcs).1]
    have hhi_i : ucbScore μhat_i c t ni ≤ μ i + 2 * ucbRad c t ni := by
      unfold ucbScore; linarith [(abs_le.mp hci).2]
    have hrad_le : 2 * ucbRad c t ni ≤ μ iStar - μ i := by
      unfold ucbRad
      have hsq : 4 * (c * Real.log t / ni) ≤ (μ iStar - μ i) ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hni]
        have := (div_le_iff₀ (sq_pos_of_pos hΔi)).mp hni_ge
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq
      have h4 : Real.sqrt (4 * (c * Real.log t / ni)) = 2 * Real.sqrt (c * Real.log t / ni) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [h4, Real.sqrt_sq hΔi.le] at hsqrt
      exact hsqrt
    refine ⟨by linarith, fun hni_gt => ?_⟩
    have hsq : 4 * (c * Real.log t / ni) < (μ iStar - μ i) ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hni]
      have := (div_lt_iff₀ (sq_pos_of_pos hΔi)).mp hni_gt
      linarith
    have hsqrt := Real.sqrt_lt_sqrt (by
      exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hc.le (Real.log_nonneg ht)) hni.le)) hsq
    have h4 : Real.sqrt (4 * (c * Real.log t / ni)) = 2 * Real.sqrt (c * Real.log t / ni) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h4, Real.sqrt_sq hΔi.le] at hsqrt
    unfold ucbRad at hhi_i
    linarith
  · intro N hN
    rw [← Finset.add_sum_erase Finset.univ (fun i => (μ iStar - μ i) * (N i : ℝ)) (Finset.mem_univ iStar)]
    simp only [sub_self, zero_mul, zero_add]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with hΔ
    · have := mul_le_mul_of_nonneg_left (hN i hi hΔ) hΔ.le
      calc (μ iStar - μ i) * (N i : ℝ)
          ≤ (μ iStar - μ i) * (4 * c * Real.log T / (μ iStar - μ i) ^ 2 + 1) := this
        _ = 4 * c * Real.log T / (μ iStar - μ i) + (μ iStar - μ i) := by
            field_simp [hΔ.ne']
    · have h0 : μ iStar - μ i = 0 := le_antisymm (le_of_not_gt hΔ) (hΔ_nn i)
      simp [h0]
  · intro N hsumN hN
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hT_pos : (0 : ℝ) < T := by linarith
    by_cases hlog0 : Real.log T = 0
    · rw [hlog0, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
      calc ∑ i : Fin K, (μ iStar - μ i) * (N i : ℝ)
          ≤ ∑ i : Fin K, 1 * (N i : ℝ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hΔ_le1 i) (Nat.cast_nonneg _)
        _ = ∑ i : Fin K, (N i : ℝ) := by simp
        _ ≤ T := hsumN
        _ ≤ (K : ℝ) := by
            have hT1 : T = 1 := by
              have := Real.log_eq_zero.mp hlog0
              rcases this with h0 | h1 | hm1 <;> linarith
            rw [hT1]; exact_mod_cast hK
    · have hlog_pos : 0 < Real.log T := lt_of_le_of_ne hlog_nn (Ne.symm hlog0)
      set δ := Real.sqrt (4 * c * (K : ℝ) * Real.log T / T)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      let small : Finset (Fin K) := Finset.univ.filter fun i => μ iStar - μ i ≤ δ
      let big : Finset (Fin K) := Finset.univ.filter fun i => δ < μ iStar - μ i
      have hsplit : ∑ i : Fin K, (μ iStar - μ i) * (N i : ℝ) =
          (∑ i ∈ small, (μ iStar - μ i) * (N i : ℝ)) +
          (∑ i ∈ big, (μ iStar - μ i) * (N i : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => μ iStar - μ i ≤ δ)]
        congr 1; exact Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, big, not_le]) fun _ _ => rfl
      have hsm : ∑ i ∈ small, (μ iStar - μ i) * (N i : ℝ) ≤
          Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) := by
        calc ∑ i ∈ small, (μ iStar - μ i) * (N i : ℝ)
            ≤ ∑ i ∈ small, δ * (N i : ℝ) :=
              Finset.sum_le_sum fun i hi =>
                mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (Nat.cast_nonneg _)
          _ = δ * ∑ i ∈ small, (N i : ℝ) := (Finset.mul_sum ..).symm
          _ ≤ δ * ∑ i : Fin K, (N i : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg _) hδ_pos.le
          _ ≤ δ * T := mul_le_mul_of_nonneg_left hsumN hδ_pos.le
          _ = Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) := by
              calc δ * T = δ * Real.sqrt (T ^ 2) := by rw [Real.sqrt_sq hT_pos.le]
                _ = Real.sqrt ((4 * c * (K : ℝ) * Real.log T / T) * T ^ 2) :=
                    (Real.sqrt_mul (by positivity : 0 ≤ 4 * c * (K : ℝ) * Real.log T / T) _).symm
                _ = Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) := by congr 1; field_simp [hT_pos.ne']
      have hbg : ∑ i ∈ big, (μ iStar - μ i) * (N i : ℝ) ≤
          Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) + (K : ℝ) := by
        have hstep : ∑ i ∈ big, (μ iStar - μ i) * (N i : ℝ) ≤
            ∑ i ∈ big, (4 * c * Real.log T / δ + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hgt : δ < μ iStar - μ i := (Finset.mem_filter.mp hi).2
          have hΔ_pos : 0 < μ iStar - μ i := lt_trans hδ_pos hgt
          calc (μ iStar - μ i) * (N i : ℝ)
              ≤ (μ iStar - μ i) * (4 * c * Real.log T / (μ iStar - μ i) ^ 2 + 1) :=
                mul_le_mul_of_nonneg_left (hN i hΔ_pos) hΔ_pos.le
            _ = 4 * c * Real.log T / (μ iStar - μ i) + (μ iStar - μ i) := by
                field_simp [hΔ_pos.ne']
            _ ≤ 4 * c * Real.log T / δ + 1 :=
                add_le_add
                  (div_le_div_of_nonneg_left (by positivity) hδ_pos hgt.le)
                  (hΔ_le1 i)
        have hcard : (big.card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_le_univ big : big.card ≤ K)
        calc ∑ i ∈ big, (μ iStar - μ i) * (N i : ℝ)
            ≤ ∑ _i ∈ big, (4 * c * Real.log T / δ + 1) := hstep
          _ = (big.card : ℝ) * (4 * c * Real.log T / δ + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (4 * c * Real.log T / δ + 1) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (K : ℝ) * (4 * c * Real.log T / δ) + (K : ℝ) := by ring
          _ = Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) + (K : ℝ) := by
              congr 1
              have hδ2 : δ ^ 2 = 4 * c * (K : ℝ) * Real.log T / T :=
                Real.sq_sqrt (by positivity)
              have hlhs : 0 ≤ (K : ℝ) * (4 * c * Real.log T / δ) := by positivity
              rw [← Real.sqrt_sq hlhs]
              congr 1
              have hcalc : ((K : ℝ) * (4 * c * Real.log T / δ)) ^ 2 =
                  (4 * c * (K : ℝ) * Real.log T) ^ 2 / δ ^ 2 := by ring
              rw [hcalc, hδ2]
              field_simp [hK_pos.ne', hT_pos.ne', hc.ne', hlog_pos.ne']
      rw [hsplit]; linarith
  · intro N hN
    rw [← Finset.add_sum_erase Finset.univ (fun i => (μ iStar - μ i) * (N i : ℝ)) (Finset.mem_univ iStar)]
    simp only [sub_self, zero_mul, zero_add, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      have := mul_le_mul_of_nonneg_left (hN i hi) (hΔ_nn i)
      linarith
  · intro Q1 Q2 P1 P2 cpuct N_tot n1 n2 hcp hNtot hn1 hn2
    have hsqrt_pos : 0 < Real.sqrt N_tot := Real.sqrt_pos.mpr hNtot
    have h1_pos : 0 < 1 + n1 := by linarith
    have h2_pos : 0 < 1 + n2 := by linarith
    unfold puctScore
    refine ⟨fun hQ => by linarith, fun hP => ?_, fun hP hn => ?_, ?_⟩
    · have hfac : 0 < cpuct * Real.sqrt N_tot / (1 + n1) := by positivity
      have hsub : 0 < (P2 - P1) * (cpuct * Real.sqrt N_tot / (1 + n1)) := mul_pos (by linarith) hfac
      have heq : (P2 - P1) * (cpuct * Real.sqrt N_tot / (1 + n1)) =
          cpuct * P2 * Real.sqrt N_tot / (1 + n1) - cpuct * P1 * Real.sqrt N_tot / (1 + n1) := by ring
      linarith
    · have hnum : 0 < cpuct * P1 * Real.sqrt N_tot := by positivity
      have hlt := div_lt_div_of_pos_left hnum h1_pos (by linarith : 1 + n1 < 1 + n2)
      linarith
    · have hfac_ne : cpuct * Real.sqrt N_tot ≠ 0 := by positivity
      constructor
      · intro h
        have h' : cpuct * Real.sqrt N_tot * (P1 / (1 + n1)) =
            cpuct * Real.sqrt N_tot * (P2 / (1 + n2)) := by
          have : cpuct * P1 * Real.sqrt N_tot / (1 + n1) =
              cpuct * P2 * Real.sqrt N_tot / (1 + n2) := by linarith
          calc cpuct * Real.sqrt N_tot * (P1 / (1 + n1))
              = cpuct * P1 * Real.sqrt N_tot / (1 + n1) := by ring
            _ = cpuct * P2 * Real.sqrt N_tot / (1 + n2) := this
            _ = cpuct * Real.sqrt N_tot * (P2 / (1 + n2)) := by ring
        exact mul_left_cancel₀ hfac_ne h'
      · intro h
        have : cpuct * P1 * Real.sqrt N_tot / (1 + n1) =
            cpuct * P2 * Real.sqrt N_tot / (1 + n2) := by
          calc cpuct * P1 * Real.sqrt N_tot / (1 + n1)
              = cpuct * Real.sqrt N_tot * (P1 / (1 + n1)) := by ring
            _ = cpuct * Real.sqrt N_tot * (P2 / (1 + n2)) := by rw [h]
            _ = cpuct * P2 * Real.sqrt N_tot / (1 + n2) := by ring
        linarith

/-! ### Part 3: `d`-D Reverse-Diffusion Score-Error KL (Girsanov) & `W₂` Coupling Contraction -/

def vecSqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

def gaussKLVec {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) (v : ℝ) : ℝ :=
  vecSqNorm (fun i => μ₁ i - μ₂ i) / (2 * v)

def diagGaussKL {d : ℕ} (μ v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, TheoryLab.NNSubRiemannian.M39.gaussKL (μ i) (v i)

private lemma gaussKL_vp_iter {β μ v : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hv : 0 < v) (T : ℕ) :
    TheoryLab.NNSubRiemannian.M39.gaussKL
      ((Real.sqrt (1 - β)) ^ T * μ) ((1 - β) ^ T * v + (1 - (1 - β) ^ T)) ≤
    (1 - β) ^ T * TheoryLab.NNSubRiemannian.M39.gaussKL μ v := by
  have hstep := (TheoryLab.NNSubRiemannian.M39.discrete_markov_diffusion_kl_contraction
    (α := Fin 1) (fun _ _ => 1) (fun _ => 1) (1 / 2)
    (by norm_num) (by norm_num) (by intro _; norm_num) (by simp)
    (by intro _; simp) (by intro _ _; norm_num)).2.2.1
  induction T with
  | zero => simp
  | succ T ih =>
    have h1β : 0 < 1 - β := by linarith
    have hvt_pos : 0 < (1 - β) ^ T * v + (1 - (1 - β) ^ T) := by
      have hp_pos : 0 < (1 - β) ^ T := pow_pos h1β T
      have hp_le1 : (1 - β) ^ T ≤ 1 := pow_le_one₀ h1β.le (by linarith)
      nlinarith
    have hs := hstep β ((Real.sqrt (1 - β)) ^ T * μ) ((1 - β) ^ T * v + (1 - (1 - β) ^ T))
      hβ0 hβ1 hvt_pos
    have hμ_eq : Real.sqrt (1 - β) * ((Real.sqrt (1 - β)) ^ T * μ) =
        (Real.sqrt (1 - β)) ^ (T + 1) * μ := by rw [pow_succ']; ring
    have hv_eq : (1 - β) * ((1 - β) ^ T * v + (1 - (1 - β) ^ T)) + β =
        (1 - β) ^ (T + 1) * v + (1 - (1 - β) ^ (T + 1)) := by rw [pow_succ']; ring
    rw [hμ_eq, hv_eq] at hs
    calc TheoryLab.NNSubRiemannian.M39.gaussKL
            ((Real.sqrt (1 - β)) ^ (T + 1) * μ)
            ((1 - β) ^ (T + 1) * v + (1 - (1 - β) ^ (T + 1)))
        ≤ (1 - β) * TheoryLab.NNSubRiemannian.M39.gaussKL
            ((Real.sqrt (1 - β)) ^ T * μ) ((1 - β) ^ T * v + (1 - (1 - β) ^ T)) := hs
      _ ≤ (1 - β) * ((1 - β) ^ T * TheoryLab.NNSubRiemannian.M39.gaussKL μ v) :=
          mul_le_mul_of_nonneg_left ih h1β.le
      _ = (1 - β) ^ (T + 1) * TheoryLab.NNSubRiemannian.M39.gaussKL μ v := by rw [pow_succ']; ring

private lemma coupling_unroll {E : Type*} [SeminormedAddCommGroup E]
    (X Xhat : ℕ → E) {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ k : ℕ, ‖X (k + 1) - Xhat (k + 1)‖ ≤ ρ * ‖X k - Xhat k‖ + δ) (k : ℕ) :
    ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range k, ρ ^ j) * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖X (k + 1) - Xhat (k + 1)‖
        ≤ ρ * ‖X k - Xhat k‖ + δ := hstep k
      _ ≤ ρ * (ρ ^ k * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range k, ρ ^ j) * δ) + δ := by
          linarith [mul_le_mul_of_nonneg_left ih hρ]
      _ = ρ ^ (k + 1) * ‖X 0 - Xhat 0‖ +
            (1 + ∑ j ∈ Finset.range k, ρ ^ (j + 1)) * δ := by
          have hsum_eq : ρ * (∑ j ∈ Finset.range k, ρ ^ j) = ∑ j ∈ Finset.range k, ρ ^ (j + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => (pow_succ' ρ j).symm
          calc ρ * (ρ ^ k * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range k, ρ ^ j) * δ) + δ
              = (ρ * ρ ^ k) * ‖X 0 - Xhat 0‖ + (1 + ρ * (∑ j ∈ Finset.range k, ρ ^ j)) * δ := by ring
            _ = ρ ^ (k + 1) * ‖X 0 - Xhat 0‖ + (1 + ∑ j ∈ Finset.range k, ρ ^ (j + 1)) * δ := by
                rw [← pow_succ', hsum_eq]
      _ = ρ ^ (k + 1) * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range (k + 1), ρ ^ j) * δ := by
          rw [Finset.sum_range_succ']; simp [add_comm]

/-- **Theorem 3 (`M-9`)**: Exact `d`-D isotropic Gaussian transition KL & reverse-diffusion
score-error KL identity, `K`-step path-KL & Pinsker TV bounds, `d`-D diagonal VP-DDPM forward
prior decay reusing `M39.gaussKL`, and arbitrary normed-space synchronous-coupling `W₂` error
contraction (`ρ < 1`) vs exponential drift (`ρ > 1`). -/
theorem multidim_reverse_diffusion_score_error_kl_and_w2
    {d K : ℕ} {E : Type*} [SeminormedAddCommGroup E] :
    -- (1) Exact d-D isotropic Gaussian KL & 1-step reverse-diffusion score-error KL
    (∀ (μ₁ μ₂ : Fin d → ℝ) (v : ℝ), 0 < v →
      0 ≤ gaussKLVec μ₁ μ₂ v ∧ (gaussKLVec μ₁ μ₂ v = 0 ↔ μ₁ = μ₂)) ∧
    (∀ (x sStar sHat : Fin d → ℝ) (h : ℝ), 0 < h →
      gaussKLVec (fun i => x i + h * (x i + 2 * sStar i))
        (fun i => x i + h * (x i + 2 * sHat i)) (2 * h) =
      h * vecSqNorm (fun i => sStar i - sHat i)) ∧
    -- (2) K-step chain-rule path-KL & Pinsker TV error bound
    (∀ (h εSq stepKL : Fin K → ℝ) (klPath klInit tv : ℝ),
      (∀ k, 0 ≤ h k) →
      (∀ k, stepKL k ≤ h k * εSq k) →
      klPath ≤ klInit + ∑ k : Fin K, stepKL k →
      0 ≤ klPath →
      tv ≤ Real.sqrt (klPath / 2) →
      klPath ≤ klInit + ∑ k : Fin K, h k * εSq k ∧
      tv ≤ Real.sqrt ((klInit + ∑ k : Fin K, h k * εSq k) / 2)) ∧
    -- (3) d-D diagonal VP-DDPM forward prior KL decay (reusing M39.gaussKL)
    (∀ (μ₀ v₀ : Fin d → ℝ) (β : ℝ), 0 < β → β < 1 → (∀ i, 0 < v₀ i) →
      (∀ T : ℕ,
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T)) ≤
        (1 - β) ^ T * diagGaussKL μ₀ v₀) ∧
      Tendsto (fun T : ℕ =>
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T))) atTop (𝓝 0)) ∧
    -- (4) Arbitrary normed-space synchronous-coupling W₂ error recursion
    (∀ (F Fhat : E → E) (X Xhat : ℕ → E) (ξ : ℕ → E) (ρ h ε : ℝ),
      0 ≤ ρ → 0 ≤ h → 0 ≤ ε →
      (∀ k, X (k + 1) = F (X k) + ξ k) →
      (∀ k, Xhat (k + 1) = Fhat (Xhat k) + ξ k) →
      (∀ a b, ‖F a - F b‖ ≤ ρ * ‖a - b‖) →
      (∀ y, ‖F y - Fhat y‖ ≤ 2 * h * ε) →
      (∀ k : ℕ, ‖X k - Xhat k‖ ≤
        ρ ^ k * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range k, ρ ^ j) * (2 * h * ε)) ∧
      (ρ < 1 → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (1 - ρ ^ k) / (1 - ρ) * (2 * h * ε) ∧
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (2 * h * ε) / (1 - ρ)) ∧
      (1 < ρ → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (ρ ^ k - 1) / (ρ - 1) * (2 * h * ε))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ₁ μ₂ v hv
    unfold gaussKLVec vecSqNorm
    have hsum_nn : 0 ≤ ∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨div_nonneg hsum_nn (by positivity), ?_⟩
    constructor
    · intro h0
      have hsq0 : ∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2 = 0 := by
        have := (div_eq_zero_iff.mp h0)
        rcases this with hs | hd
        · exact hs
        · linarith
      funext i
      have hi0 : (μ₁ i - μ₂ i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsq0 i (Finset.mem_univ i)
      nlinarith
    · intro heq; subst heq; simp
  · intro x sStar sHat h hh
    unfold gaussKLVec vecSqNorm
    have hterm : ∑ i : Fin d,
        ((x i + h * (x i + 2 * sStar i)) - (x i + h * (x i + 2 * sHat i))) ^ 2 =
        4 * h ^ 2 * ∑ i : Fin d, (sStar i - sHat i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hterm]; field_simp [hh.ne']; ring
  · intro h εSq stepKL klPath klInit tv _ hstep hpath _ htv
    have hkl : klPath ≤ klInit + ∑ k : Fin K, h k * εSq k := by
      calc klPath ≤ klInit + ∑ k : Fin K, stepKL k := hpath
        _ ≤ klInit + ∑ k : Fin K, h k * εSq k :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => hstep k)
    exact ⟨hkl, le_trans htv (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkl (by norm_num)))⟩
  · intro μ₀ v₀ β hβ0 hβ1 hv₀
    have hbd : ∀ T : ℕ,
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T)) ≤
        (1 - β) ^ T * diagGaussKL μ₀ v₀ := fun T => by
      unfold diagGaussKL
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => gaussKL_vp_iter hβ0 hβ1 (hv₀ i) T
    refine ⟨hbd, ?_⟩
    have hnn : ∀ T : ℕ, 0 ≤ diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
        (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T)) := fun T => by
      unfold diagGaussKL
      refine Finset.sum_nonneg fun i _ => ?_
      have h1β : 0 < 1 - β := by linarith
      have hp_pos : 0 < (1 - β) ^ T := pow_pos h1β T
      have hp_le1 : (1 - β) ^ T ≤ 1 := pow_le_one₀ h1β.le (by linarith)
      have hv_pos : 0 < (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T) := by nlinarith [hv₀ i]
      unfold TheoryLab.NNSubRiemannian.M39.gaussKL
      have hlog := Real.log_le_sub_one_of_pos hv_pos
      nlinarith [sq_nonneg ((Real.sqrt (1 - β)) ^ T * μ₀ i)]
    have hhi : Tendsto (fun T : ℕ => (1 - β) ^ T * diagGaussKL μ₀ v₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - β) (by linarith)).mul_const
        (diagGaussKL μ₀ v₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi hnn hbd
  · intro F Fhat X Xhat ξ ρ h ε hρ hh hε hX hXhat hLip hErr
    have hstep : ∀ k : ℕ, ‖X (k + 1) - Xhat (k + 1)‖ ≤ ρ * ‖X k - Xhat k‖ + 2 * h * ε := by
      intro k
      rw [hX k, hXhat k, add_sub_add_right_eq_sub]
      calc ‖F (X k) - Fhat (Xhat k)‖
          = ‖(F (X k) - F (Xhat k)) + (F (Xhat k) - Fhat (Xhat k))‖ := by
            congr 1; abel
        _ ≤ ‖F (X k) - F (Xhat k)‖ + ‖F (Xhat k) - Fhat (Xhat k)‖ := norm_add_le _ _
        _ ≤ ρ * ‖X k - Xhat k‖ + 2 * h * ε := add_le_add (hLip _ _) (hErr _)
    have hunroll := coupling_unroll X Xhat hρ hstep
    refine ⟨hunroll, ?_, ?_⟩
    · intro hρ1 k
      have hgeom : ∑ j ∈ Finset.range k, ρ ^ j = (1 - ρ ^ k) / (1 - ρ) := by
        have h := geom_sum_mul ρ k
        have hne : 1 - ρ ≠ 0 := by linarith
        field_simp [hne]; linarith
      have h1 : ‖X k - Xhat k‖ ≤
          ρ ^ k * ‖X 0 - Xhat 0‖ + (1 - ρ ^ k) / (1 - ρ) * (2 * h * ε) := by
        simpa [hgeom] using hunroll k
      have h2 : (1 - ρ ^ k) / (1 - ρ) ≤ 1 / (1 - ρ) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ k]) (by linarith)
      refine ⟨h1, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * h * ε)
      rw [one_div_mul_eq_div] at hmul
      linarith
    · intro hρ1 k
      have hgeom : ∑ j ∈ Finset.range k, ρ ^ j = (ρ ^ k - 1) / (ρ - 1) := by
        have h := geom_sum_mul ρ k
        have hne : ρ - 1 ≠ 0 := by linarith
        field_simp [hne]; linarith
      simpa [hgeom] using hunroll k

/-! ### Part 4: Concrete Witnesses (`M43`) -/

/-- **Theorem 4 (`M-9` Witnesses)**:
- Condorcet `p = 3/4`: `majErr = 1/4 → 5/32 < 1/4`, decaying `≤ (1/4)(3/4)^m`; vs `p = 1/4`:
  `majErr = 3/4 → 27/32 > 3/4`.
- Galton–Watson `B = 2`: `p = 1/3` subcritical `≤ (2/3)^H` vs `p = 3/4` supercritical uniform
  survival `≥ 8/9` for ALL `H`.
- UCB1 `K = 2, Δ = 1/2, c = 2`: `N₁ ≤ 32 log T + 1 ⇒ Regret ≤ 16 log T + 1/2`; PUCT equal-`Q`
  equilibrium `P₁ = 2/3, P₂ = 1/3, n₁ = 3, n₂ = 1`.
- `d = 4` reverse diffusion: `h = 1/10, K = 10, s* - ŝ = (1/10,…,1/10)` gives exact 1-step KL
  `1/250`, 10-step sum `1/25`, strongly log-concave `ρ = 1/2` uniform cap `≤ 2/25` vs
  non-log-concave `ρ = 3/2` amplification. -/
theorem reasoning_search_diffusion_m43_witness :
    -- Condorcet witnesses
    majErr (3 / 4) 0 = 1 / 4 ∧
    majErr (3 / 4) 1 = 5 / 32 ∧
    majErr (1 / 4) 1 = 27 / 32 ∧
    (∀ m : ℕ, majErr (3 / 4) m ≤ (1 / 4) * (3 / 4) ^ m) ∧
    -- Galton–Watson B = 2 witnesses
    (∀ H : ℕ, 1 - gwExtinct (1 / 3) 2 H ≤ (2 / 3) ^ H) ∧
    (∀ H : ℕ, (8 / 9 : ℝ) ≤ 1 - gwExtinct (3 / 4) 2 H) ∧
    -- UCB1 & PUCT witnesses
    (∀ (T : ℝ) (N : Fin 2 → ℕ), 1 ≤ T →
      (N 1 : ℝ) ≤ 32 * Real.log T + 1 →
      (1 / 2 : ℝ) * (N 1 : ℝ) ≤ 16 * Real.log T + 1 / 2) ∧
    puctScore (1 / 2) (2 / 3) 2 16 3 = puctScore (1 / 2) (1 / 3) 2 16 1 ∧
    -- d = 4 reverse diffusion witnesses
    gaussKLVec (fun _ : Fin 4 => (0 : ℝ) + (1 / 10) * (0 + 2 * (1 / 10)))
      (fun _ : Fin 4 => 0) (2 * (1 / 10)) = 1 / 250 ∧
    (∑ _k : Fin 10, (1 / 10 : ℝ) * (1 / 25 : ℝ)) = 1 / 25 ∧
    (1 - (1 / 2 : ℝ) ^ 10) / (1 - (1 / 2 : ℝ)) * (1 / 25) ≤ 2 / 25 ∧
    (1 : ℝ) < ((3 / 2 : ℝ) ^ 10 - 1) / ((3 / 2 : ℝ) - 1) * (1 / 25) := by
  have hm := majority_vote_condorcet_and_branching_backtracking
  have hpuct := (ucb1_mcts_regret_and_optimistic_allocation (K := 2) (by norm_num) 0 ![1, 1 / 2]
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (c := 2) (T := 1) (by norm_num) le_rfl).2.2.2.2
  have hrev := (multidim_reverse_diffusion_score_error_kl_and_w2 (d := 4) (K := 10) (E := ℝ)).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [majErr, binTerm]; norm_num
  · simp [majErr, binTerm, Finset.sum_range_succ, Nat.choose]; norm_num
  · simp [majErr, binTerm, Finset.sum_range_succ, Nat.choose]; norm_num
  · intro m
    have h := (hm.2.2.2.2.1 (3 / 4) (by norm_num) (by norm_num)).1 m
    norm_num at h ⊢; exact h
  · intro H
    have h := (hm.2.2.2.2.2.2.1 (1 / 3) 2 H (by norm_num) (by norm_num)).2.2.2
    norm_num at h ⊢; exact h
  · intro H
    have h := (hm.2.2.2.2.2.2.2.2.2.1 (3 / 4) (by norm_num) (by norm_num)).2.2 H
    norm_num at h ⊢; exact h
  · intro T N _ hN; linarith
  · exact (hpuct (1 / 2) (1 / 2) (2 / 3) (1 / 3) 2 16 3 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.mpr (by norm_num)
  · have h := hrev (fun _ => 0) (fun _ => 1 / 10) (fun _ => 0) (1 / 10) (by norm_num)
    simp only [vecSqNorm, mul_zero, add_zero, zero_add, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h ⊢
    norm_num at h ⊢; exact h
  · simp
  · norm_num
  · norm_num

end

end TheoryLab.NNSubRiemannian.M43
