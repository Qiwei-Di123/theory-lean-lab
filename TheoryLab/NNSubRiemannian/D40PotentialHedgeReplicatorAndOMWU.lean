import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics):
# Exact Potential Games, Hedge/MWU Hoeffding Regret & Zero-Sum Minimax Convergence,
# Replicator KL Conservation, Discrete MWU Outward Drift vs. Mirror-Prox & OMWU Phase Transition

Deepens the Level-2 Multi-Agent, Self-Play & Game-Theoretic Dynamics frontier (`D-9`, extending `D37`):

1. **`potential_game_lyapunov_and_pure_nash`**:
   - For ANY finite `M`-player game admitting an exact potential `Φ : (∀ i, S i) → ℝ`
     (`u i (update s i s') - u i s = Φ (update s i s') - Φ s`):
     - Strict potential increase on every better-response move (`δ`-improvement propagates directly).
     - Finite termination bound `K ≤ (Φ_max - Φ_min) / δ` (and `K ≤ ⌊(Φ_max - Φ_min)/δ⌋₊`), plus
       unconditional finiteness `K < Fintype.card (∀ i, S i)` for any strictly improving path.
     - Guaranteed existence of a pure-strategy Nash equilibrium (global maximizer of `Φ`).
   - Counterexample: `2×2` Matching Pennies has NO pure Nash equilibrium and hence admits NO exact potential.

2. **`hedge_hoeffding_kl_regret_and_minimax`**:
   - Complete elementary calculus proof of **Hoeffding's Lemma** on any finite distribution `p ∈ Δ_n`
     with `a ≤ ℓ i ≤ b`: `log (∑ p_i exp (-η ℓ_i)) ≤ -η ∑ p_i ℓ_i + η² (b - a)² / 8` for all `η : ℝ`.
   - Exact **KL-Bregman potential identity** for Hedge/MWU updates `p_{t+1}(i) = p_t(i) e^{-η ℓ_{t,i}} / Z_t`:
     `η ⟨p_t - u, ℓ_t⟩ = KL(u ‖ p_t) - KL(u ‖ p_{t+1}) + (log Z_t + η ⟨p_t, ℓ_t⟩)`.
   - Exact `T`-step external-regret ceiling `∑_t ⟨p_t, ℓ_t⟩ - ∑_t ⟨u, ℓ_t⟩ ≤ (log n)/η + η T / 8`
     for all `u ∈ Δ_n` (hence vs. `min_i ∑_t ℓ_{t,i}`), optimal `η* = √(8 log n / T)` giving
     `√(½ T log n)` regret, **Hannan consistency** (`avgRegret_T → 0`), and Freund–Schapire
     **zero-sum minimax convergence** `max_q (p̄ᵀ A q) - min_p (pᵀ A q̄) ≤ (ε_m + ε_n)/T`.

3. **`replicator_kl_conservation_and_mwu_vs_mirrorprox`**:
   - Continuous-time bipartite zero-sum replicator (`ṗ_i = p_i((Aq)_i - pᵀAq)`, `q̇_j = q_j(-(Aᵀp)_j + pᵀAq)`):
     mass conservation, exact `HasDerivAt` conservation of `KL(p* ‖ p(t)) + KL(q* ‖ q(t))` at any
     interior Nash `(p*, q*)`, perpetual non-convergence from any `(p₀, q₀) ≠ (p*, q*)`, and
     symmetric skew-matrix (`Aᵀ = -A`) specialization.
   - Discrete-time bipartite MWU: exact KL increment equals the sum of two cumulant generating functions,
     **strict global KL increase** (`>`) for ANY `A`, ANY interior Nash, ANY `η > 0` whenever off
     support-indifference, and exact `O(η²)` leading curvature `g''(0) = Var_p(Aq) + Var_q(Aᵀ p)`.
   - Complete finite-alphabet **Pinsker's inequality** `KL(a ‖ b) ≥ ½ ‖a - b‖₁²` (boundary zeros allowed).
   - Discrete-time **Mirror-Prox / Extra-MWU**: exact 5-line Bregman identity, global **KL decrease**
     `KL(x* ‖ x') ≤ KL(x* ‖ x) - ½(1 - ηL)(‖p_{1/2}-p‖₁² + ‖p'-p_{1/2}‖₁² + ‖q_{1/2}-q‖₁² + ‖q'-q_{1/2}‖₁²)`
     for ANY matrix `A` with `|A_{ij}| ≤ L`, ANY Nash `(p*, q*)`, and ANY `0 < η < 1/L`, plus
     `O(1/T)` telescoping bound on the average/minimum squared step residual.

4. **`omwu_matching_pennies_phase_transition`**:
   - Exact all-`η > 0` spectral analysis of linearized OMWU `z_{t+1} = (1 - 2iη) z_t + iη z_{t-1}`
     on `2×2` Matching Pennies (`r² - (1 - 2iη) r - iη = 0`):
     - Underdamped `0 < η < 1/2`: `|r|² ∈ {(1 ± √(1 - 4η²))/2} ⊂ (0, 1)`.
     - Critically damped `η = 1/2`: unique double root `(1 - i)/2` achieving global minimum `|r|² = 1/2`.
     - Overdamped stable `1/2 < η < 1/√3`: `max |r|² = 2η² + η√(4η² - 1) < 1`.
     - Exact stability boundary `η = 1/√3`: `r = 1/2 - i√3/2` with `|r|² = 1`, `r⁶ = 1`.
     - Unstable `η > 1/√3`: `|r₋|² = 2η² + η√(4η² - 1) > 1`.
     - Complete Schur stability iff: `(∀ r, charPoly η r = 0 → ‖r‖² < 1) ↔ η < 1/√3` (for `η > 0`).

5. **`game_dynamics_d40_witness`**:
   - `2×2` coordination potential game (`Φ = [[2,0],[0,1]]`, pure Nash `(0,0)` & `(1,1)`) vs Matching Pennies.
   - `n = 2, T = 8` Hedge regret bound `≤ 2 √(log 2)` and `T = 1` bound `≤ √(½ log 2)`.
   - `3×3` Rock-Paper-Scissors skew-symmetric replicator conservation (`-(1/3) ∑ log p_i = const` & `p₀ p₁ p₂ = const`).
   - `2×2` Matching Pennies at `p = (3/4, 1/4), q = (1/2, 1/2)`: MWU strictly increases KL by
     `log((exp(-η/2) + exp(η/2))/2) > 0` for all `η > 0`, whereas Mirror-Prox MWU at `η = 1/2` strictly
     decreases KL, and linearized OMWU at `η = 1/2` has double root `(1 - i)/2` (`|r|² = 1/2 < 1`).
-/

namespace TheoryLab.NNSubRiemannian.D40

open BigOperators Filter Real

/-! ### Shared Finite-Simplex & KL Divergence Utilities -/

/-- Probability simplex condition on `Fin n`. -/
def IsSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Strictly positive probability simplex condition on `Fin n`. -/
def IsPosSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- Finite-alphabet KL divergence `KL(u ‖ p)` with convention `0 log 0 = 0`. -/
noncomputable def klDiv {n : ℕ} (u p : Fin n → ℝ) : ℝ :=
  ∑ i, if u i = 0 then 0 else u i * Real.log (u i / p i)

/-- `ℓ₁` distance between two vectors on `Fin n`. -/
def l1Dist {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  ∑ i, |a i - b i|

/-- Uniform distribution on `Fin n`. -/
noncomputable def uniformDist (n : ℕ) : Fin n → ℝ :=
  fun _ => (n : ℝ)⁻¹

/-- Bilinear payoff `(A q)_i`. -/
def rowPayoff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (q : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, A i j * q j

/-- Bilinear payoff `(Aᵀ p)_j`. -/
def colPayoff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, A i j * p i

/-- Bilinear game value `pᵀ A q`. -/
def bilinearVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i, p i * rowPayoff A q i

lemma bilinearVal_eq_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    bilinearVal A p q = ∑ j, q j * colPayoff A p j := by
  unfold bilinearVal rowPayoff colPayoff
  calc ∑ i, p i * ∑ j, A i j * q j
      = ∑ i, ∑ j, p i * (A i j * q j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, p i * (A i j * q j) := Finset.sum_comm
    _ = ∑ j, q j * ∑ i, A i j * p i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring

lemma isPosSimplex_isSimplex {n : ℕ} {p : Fin n → ℝ} (hp : IsPosSimplex p) : IsSimplex p :=
  ⟨fun i => (hp.1 i).le, hp.2⟩

lemma uniformDist_isPosSimplex {n : ℕ} (hn : 0 < n) : IsPosSimplex (uniformDist n) := by
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨fun _ => inv_pos.mpr hnp, ?_⟩
  simp [uniformDist, hnp.ne']

/-- Non-negativity and strict uniqueness of `klDiv` (Gibbs inequality, allowing boundary zeros in `u`). -/
lemma klDiv_nonneg_and_eq_zero_iff {n : ℕ} {u p : Fin n → ℝ}
    (hu : IsSimplex u) (hp : IsPosSimplex p) :
    0 ≤ klDiv u p ∧ (klDiv u p = 0 ↔ u = p) := by
  have hterm : ∀ i : Fin n,
      u i - p i ≤ if u i = 0 then 0 else u i * Real.log (u i / p i) := by
    intro i
    by_cases h : u i = 0
    · simp only [h, ↓reduceIte, zero_sub]
      exact neg_nonpos.mpr (hp.1 i).le
    · simp only [h, ↓reduceIte]
      have hu_pos : 0 < u i := lt_of_le_of_ne (hu.1 i) (Ne.symm h)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hp.1 i) hu_pos)
      have hneg : Real.log (p i / u i) = -Real.log (u i / p i) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hmul : u i * (1 - p i / u i) ≤ u i * Real.log (u i / p i) :=
        mul_le_mul_of_nonneg_left (by linarith) hu_pos.le
      have hsimp : u i * (1 - p i / u i) = u i - p i := by field_simp [hu_pos.ne']
      linarith
  have hsum_zero : ∑ i, (u i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hu.2, hp.2, sub_self]
  have hnn : 0 ≤ klDiv u p := by
    unfold klDiv
    calc 0 = ∑ i, (u i - p i) := hsum_zero.symm
      _ ≤ ∑ i, if u i = 0 then 0 else u i * Real.log (u i / p i) :=
          Finset.sum_le_sum fun i _ => hterm i
  refine ⟨hnn, ⟨fun hzero => ?_, fun heq => ?_⟩⟩
  · have hdiff : ∑ i, ((if u i = 0 then 0 else u i * Real.log (u i / p i)) - (u i - p i)) = 0 := by
      rw [Finset.sum_sub_distrib, ← klDiv, hzero, hsum_zero, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hterm i))).mp hdiff
    funext i
    have hi := sub_eq_zero.mp (hall i (Finset.mem_univ i))
    by_cases h : u i = 0
    · simp only [h, ↓reduceIte] at hi
      linarith [hp.1 i]
    · simp only [h, ↓reduceIte] at hi
      have hu_pos : 0 < u i := lt_of_le_of_ne (hu.1 i) (Ne.symm h)
      have hlog_eq : Real.log (p i / u i) = p i / u i - 1 := by
        have h1 : Real.log (u i / p i) = (u i - p i) / u i := by field_simp [hu_pos.ne'] at hi ⊢; linarith
        have h2 : Real.log (p i / u i) = -Real.log (u i / p i) := by rw [← Real.log_inv, inv_div]
        rw [h2, h1]; field_simp [hu_pos.ne']; ring
      have hexp : p i / u i = Real.exp (p i / u i - 1) := by
        rw [← hlog_eq, Real.exp_log (div_pos (hp.1 i) hu_pos)]
      by_contra hne
      have hne1 : p i / u i - 1 ≠ 0 := by
        intro hc
        apply hne
        have : p i / u i = 1 := by linarith
        field_simp [hu_pos.ne'] at this
        linarith
      have hlt := Real.add_one_lt_exp hne1
      linarith
  · subst heq
    unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [(hp.1 i).ne', div_self (hp.1 i).ne']

lemma klDiv_uniform_le {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ} (hu : IsSimplex u) :
    klDiv u (uniformDist n) ≤ Real.log (n : ℝ) := by
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ i : Fin n,
      (if u i = 0 then 0 else u i * Real.log (u i / uniformDist n i)) ≤ u i * Real.log (n : ℝ) := by
    intro i
    by_cases h : u i = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hu_pos : 0 < u i := lt_of_le_of_ne (hu.1 i) (Ne.symm h)
      have hu_le : u i ≤ 1 := by
        calc u i ≤ ∑ j, u j := Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)
          _ = 1 := hu.2
      have hdiv : u i / uniformDist n i = u i * (n : ℝ) := by
        unfold uniformDist; field_simp [hnp.ne']
      rw [hdiv]
      have hle : Real.log (u i * (n : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (mul_pos hu_pos hnp) (by nlinarith)
      exact mul_le_mul_of_nonneg_left hle hu_pos.le
  unfold klDiv
  calc ∑ i, (if u i = 0 then 0 else u i * Real.log (u i / uniformDist n i))
      ≤ ∑ i, u i * Real.log (n : ℝ) := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, u i) * Real.log (n : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = Real.log (n : ℝ) := by rw [hu.2, one_mul]

/-- One-step MWU / Hedge update `p'(i) = p(i) exp(-η ℓ(i)) / Z`. -/
noncomputable def mwuZ {n : ℕ} (p ℓ : Fin n → ℝ) (η : ℝ) : ℝ :=
  ∑ i, p i * Real.exp (-η * ℓ i)

noncomputable def mwuStep {n : ℕ} (p ℓ : Fin n → ℝ) (η : ℝ) : Fin n → ℝ :=
  fun i => p i * Real.exp (-η * ℓ i) / mwuZ p ℓ η

lemma mwuZ_pos {n : ℕ} {p : Fin n → ℝ} (hp : IsPosSimplex p) (ℓ : Fin n → ℝ) (η : ℝ) :
    0 < mwuZ p ℓ η := by
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp [Finset.univ_eq_empty] at this
  obtain ⟨i₀⟩ := hne
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i).le (Real.exp_pos _).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hp.1 i₀) (Real.exp_pos _)⟩

lemma mwuStep_isPosSimplex {n : ℕ} {p : Fin n → ℝ} (hp : IsPosSimplex p)
    (ℓ : Fin n → ℝ) (η : ℝ) :
    IsPosSimplex (mwuStep p ℓ η) := by
  have hZ := mwuZ_pos hp ℓ η
  refine ⟨fun i => div_pos (mul_pos (hp.1 i) (Real.exp_pos _)) hZ, ?_⟩
  unfold mwuStep
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

/-- Exact KL-Bregman identity for any MWU step:
`KL(u ‖ p') - KL(u ‖ p) = log Z + η ⟨u, ℓ⟩`. -/
lemma klDiv_mwuStep_sub {n : ℕ} {u p : Fin n → ℝ} (hu : IsSimplex u) (hp : IsPosSimplex p)
    (ℓ : Fin n → ℝ) (η : ℝ) :
    klDiv u (mwuStep p ℓ η) - klDiv u p =
      Real.log (mwuZ p ℓ η) + η * ∑ i, u i * ℓ i := by
  have hZ := mwuZ_pos hp ℓ η
  unfold klDiv
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      (if u i = 0 then 0 else u i * Real.log (u i / mwuStep p ℓ η i)) -
      (if u i = 0 then 0 else u i * Real.log (u i / p i)) =
      u i * (Real.log (mwuZ p ℓ η) + η * ℓ i) := by
    intro i
    by_cases h : u i = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hu_pos : 0 < u i := lt_of_le_of_ne (hu.1 i) (Ne.symm h)
      have hp_pos : 0 < p i := hp.1 i
      have hstep_pos : 0 < mwuStep p ℓ η i := (mwuStep_isPosSimplex hp ℓ η).1 i
      have hdiv : (u i / mwuStep p ℓ η i) / (u i / p i) = mwuZ p ℓ η * Real.exp (η * ℓ i) := by
        unfold mwuStep
        rw [show -η * ℓ i = -(η * ℓ i) by ring, Real.exp_neg]
        field_simp [hu_pos.ne', hp_pos.ne', hZ.ne', (Real.exp_pos (η * ℓ i)).ne']
      rw [← mul_sub, ← Real.log_div (div_pos hu_pos hstep_pos).ne' (div_pos hu_pos hp_pos).ne',
        hdiv, Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  calc ∑ i, ((if u i = 0 then 0 else u i * Real.log (u i / mwuStep p ℓ η i)) -
        (if u i = 0 then 0 else u i * Real.log (u i / p i)))
      = ∑ i, u i * (Real.log (mwuZ p ℓ η) + η * ℓ i) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ i, (u i * Real.log (mwuZ p ℓ η) + η * (u i * ℓ i)) :=
          Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i, u i) * Real.log (mwuZ p ℓ η) + η * ∑ i, u i * ℓ i := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = Real.log (mwuZ p ℓ η) + η * ∑ i, u i * ℓ i := by rw [hu.2, one_mul]

/-- Exact Bregman three-point identity for a single MWU step:
`KL(u ‖ p') - KL(u ‖ p) + KL(p' ‖ p) = η ⟨u - p', ℓ⟩`. -/
lemma mwu_three_point_identity {n : ℕ} {u p : Fin n → ℝ} (hu : IsSimplex u) (hp : IsPosSimplex p)
    (ℓ : Fin n → ℝ) (η : ℝ) :
    klDiv u (mwuStep p ℓ η) - klDiv u p + klDiv (mwuStep p ℓ η) p =
      η * ∑ i, (u i - mwuStep p ℓ η i) * ℓ i := by
  have h1 := klDiv_mwuStep_sub hu hp ℓ η
  have hps := mwuStep_isPosSimplex hp ℓ η
  have h2 := klDiv_mwuStep_sub (isPosSimplex_isSimplex hps) hp ℓ η
  have hself : klDiv (mwuStep p ℓ η) (mwuStep p ℓ η) = 0 :=
    (klDiv_nonneg_and_eq_zero_iff (isPosSimplex_isSimplex hps) hps).2.mpr rfl
  rw [hself, zero_sub] at h2
  have hsub : ∑ i, (u i - mwuStep p ℓ η i) * ℓ i =
      ∑ i, u i * ℓ i - ∑ i, mwuStep p ℓ η i * ℓ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsub, mul_sub]
  linarith

/-! ### 1. Exact Potential Games, Lyapunov Descent & Pure Nash Existence -/

/-- Exact potential condition for a finite `M`-player game. -/
def IsExactPotential {M : ℕ} {S : Fin M → Type*}
    (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ) : Prop :=
  ∀ (i : Fin M) (s : ∀ j, S j) (s' : S i),
    u i (Function.update s i s') - u i s = Φ (Function.update s i s') - Φ s

/-- Pure-strategy Nash equilibrium. -/
def IsPureNash {M : ℕ} {S : Fin M → Type*}
    (u : (i : Fin M) → (∀ j, S j) → ℝ) (s : ∀ j, S j) : Prop :=
  ∀ (i : Fin M) (s' : S i), u i (Function.update s i s') ≤ u i s

/-- `2×2` Matching Pennies utility function. -/
def matchingPenniesU (i : Fin 2) (s : ∀ _ : Fin 2, Fin 2) : ℝ :=
  if i = 0 then (if s 0 = s 1 then 1 else -1) else (if s 0 = s 1 then -1 else 1)

/-- **D40 Theorem 1 (Exact Potential Game Lyapunov Descent & Pure Nash Existence)**:
1. Every better-response move strictly increases `Φ` (and `δ`-improvement increases `Φ` by `≥ δ`).
2. Any sequence of `K` `δ`-improving moves satisfies `K * δ ≤ Φ_max - Φ_min`, `K ≤ ⌊(Φ_max - Φ_min)/δ⌋₊`,
   and any strictly improving sequence satisfies `K < Fintype.card (∀ j, S j)`.
3. Every finite nonempty exact potential game possesses at least one pure-strategy Nash equilibrium.
4. `2×2` Matching Pennies has NO pure-strategy Nash equilibrium and admits NO exact potential. -/
theorem potential_game_lyapunov_and_pure_nash :
    (∀ {M : ℕ} {S : Fin M → Type}
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ →
      (∀ i s s', u i s < u i (Function.update s i s') → Φ s < Φ (Function.update s i s')) ∧
      (∀ i s s' δ, δ ≤ u i (Function.update s i s') - u i s →
        δ ≤ Φ (Function.update s i s') - Φ s)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ) (Φmin Φmax δ : ℝ),
      0 < δ → (∀ s, Φmin ≤ Φ s ∧ Φ s ≤ Φmax) →
      (∀ k < K, δ ≤ Φ (seq (k + 1)) - Φ (seq k)) →
      (K : ℝ) ≤ (Φmax - Φmin) / δ ∧ K ≤ Nat.floor ((Φmax - Φmin) / δ)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ),
      (∀ k < K, Φ (seq k) < Φ (seq (k + 1))) →
      K < Fintype.card (∀ j, S j)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ → ∃ s, IsPureNash u s) ∧
    ((∀ s, ¬ IsPureNash matchingPenniesU s) ∧
      ¬ ∃ Φ, IsExactPotential matchingPenniesU Φ) := by
  have hexists : ∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ → ∃ s, IsPureNash u s := by
    intro M S _ _ u Φ hpot
    obtain ⟨sStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (∀ j, S j)) Φ
      Finset.univ_nonempty
    refine ⟨sStar, fun i s' => ?_⟩
    have h1 := hpot i sStar s'
    have h2 := hmax (Function.update sStar i s') (Finset.mem_univ _)
    linarith
  have hno_mp : ∀ s : ∀ _ : Fin 2, Fin 2, ¬ IsPureNash matchingPenniesU s := by
    intro s hN
    have h0 := hN 0 (1 - s 0)
    have h1 := hN 1 (1 - s 1)
    by_cases heq : s 0 = s 1
    · have h1' := h1
      simp only [matchingPenniesU, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), heq] at h1'
      have hne : s 1 ≠ 1 - s 1 := by generalize s 1 = a; fin_cases a <;> decide
      simp [hne] at h1'
      norm_num at h1'
    · have h0' := h0
      simp only [matchingPenniesU, Fin.isValue, ↓reduceIte,
        Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), heq] at h0'
      have hflip : 1 - s 0 = s 1 := by
        generalize hs0 : s 0 = a at heq ⊢
        generalize hs1 : s 1 = b at heq ⊢
        fin_cases a <;> fin_cases b <;> simp_all
      simp [hflip] at h0'
      norm_num at h0'
  refine ⟨?_, ?_, ?_, hexists, hno_mp, ?_⟩
  · intro M S u Φ hpot
    exact ⟨fun i s s' h => by linarith [hpot i s s'],
      fun i s s' δ h => by linarith [hpot i s s']⟩
  · intro M S _ Φ seq K Φmin Φmax δ hδ hbnd hstep
    have htel : (K : ℝ) * δ ≤ Φ (seq K) - Φ (seq 0) := by
      induction K with
      | zero => simp
      | succ k ih =>
        have hk := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
        have hs := hstep k (Nat.lt_succ_self k)
        push_cast
        linarith
    have hbound : Φ (seq K) - Φ (seq 0) ≤ Φmax - Φmin := by
      linarith [(hbnd (seq K)).2, (hbnd (seq 0)).1]
    have hK_le : (K : ℝ) ≤ (Φmax - Φmin) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    exact ⟨hK_le, Nat.le_floor hK_le⟩
  · intro M S _ Φ seq K hinc
    have hmono : ∀ a b, a < b → b ≤ K → Φ (seq a) < Φ (seq b) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ k ih =>
        have hk := hinc k (by omega)
        by_cases h : a = k
        · subst h; exact hk
        · exact lt_trans (ih (by omega) (by omega)) hk
    have hinj : Function.Injective (fun k : Fin (K + 1) => seq k.val) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hmono a.val b.val hlt (by omega); rw [hab] at this; exact lt_irrefl _ this
      · have := hmono b.val a.val hgt (by omega); rw [hab] at this; exact lt_irrefl _ this
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  · rintro ⟨Φ, hpot⟩
    obtain ⟨s, hs⟩ := hexists matchingPenniesU Φ hpot
    exact hno_mp s hs

/-! ### 2. Hoeffding's Lemma, Hedge KL-Bregman Regret & Zero-Sum Minimax Convergence -/

/-- **Hoeffding's Lemma** (elementary Popoviciu + calculus proof, all `η : ℝ`, all `a ≤ b`):
`log (∑ p_i exp (-η ℓ_i)) ≤ -η ∑ p_i ℓ_i + η² (b - a)² / 8`. -/
lemma hoeffding_cgf_le {n : ℕ} {p : Fin n → ℝ} (hp : IsSimplex p)
    (ℓ : Fin n → ℝ) {a b : ℝ} (hab : ∀ i, a ≤ ℓ i ∧ ℓ i ≤ b) (η : ℝ) :
    Real.log (mwuZ p ℓ η) ≤ -η * (∑ i, p i * ℓ i) + η ^ 2 * (b - a) ^ 2 / 8 := by
  let Z : ℝ → ℝ := fun t => ∑ i, p i * Real.exp (t * ℓ i)
  let Z' : ℝ → ℝ := fun t => ∑ i, p i * ℓ i * Real.exp (t * ℓ i)
  let Z'' : ℝ → ℝ := fun t => ∑ i, p i * (ℓ i) ^ 2 * Real.exp (t * ℓ i)
  have hZ_pos : ∀ t : ℝ, 0 < Z t := by
    intro t
    have hne : ∃ i, 0 < p i := by
      by_contra hall
      push_neg at hall
      have hsum0 : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hp.1 i)
      linarith [hp.2]
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i) (Real.exp_pos _).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.exp_pos _)⟩
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Z' t) t := by
    intro t
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (Real.hasDerivAt_exp (t * ℓ i)).comp t
      ((hasDerivAt_id t).mul_const (ℓ i))
    have hm := h.const_mul (p i)
    convert hm using 1
    ring
  have hZ'_deriv : ∀ t : ℝ, HasDerivAt Z' (Z'' t) t := by
    intro t
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (Real.hasDerivAt_exp (t * ℓ i)).comp t
      ((hasDerivAt_id t).mul_const (ℓ i))
    have hm := h.const_mul (p i * ℓ i)
    convert hm using 1
    ring
  let μ0 : ℝ := ∑ i, p i * ℓ i
  let v : ℝ := (b - a) ^ 2 / 4
  let g : ℝ → ℝ := fun t => Real.log (Z t) - μ0 * t - v * t ^ 2 / 2
  let g' : ℝ → ℝ := fun t => Z' t / Z t - μ0 - v * t
  let g'' : ℝ → ℝ := fun t => (Z'' t * Z t - (Z' t) ^ 2) / (Z t) ^ 2 - v
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.log (Z s)) (Z' t / Z t) t :=
      (Real.hasDerivAt_log (hZ_pos t).ne').comp t (hZ_deriv t) |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => μ0 * s) μ0 t := by
      simpa using (hasDerivAt_id t).const_mul μ0
    have h3 : HasDerivAt (fun s => v * s ^ 2 / 2) (v * t) t := by
      have hp2 := ((hasDerivAt_pow 2 t).const_mul v).div_const 2
      convert hp2 using 1; ring
    exact (h1.sub h2).sub h3
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 := (hZ'_deriv t).div (hZ_deriv t) (hZ_pos t).ne'
    have h2 : HasDerivAt (fun _ : ℝ => μ0) 0 t := hasDerivAt_const t μ0
    have h3 : HasDerivAt (fun s => v * s) v t := by
      simpa using (hasDerivAt_id t).const_mul v
    convert (h1.sub h2).sub h3 using 1
    ring
  -- Popoviciu variance bound: `g'' t ≤ 0` everywhere.
  have hg''_nonpos : ∀ t : ℝ, g'' t ≤ 0 := by
    intro t
    have hZt := hZ_pos t
    let q : Fin n → ℝ := fun i => p i * Real.exp (t * ℓ i) / Z t
    have hq_nn : ∀ i, 0 ≤ q i := fun i =>
      div_nonneg (mul_nonneg (hp.1 i) (Real.exp_pos _).le) hZt.le
    have hq_sum : ∑ i, q i = 1 := by
      dsimp only [q]; rw [← Finset.sum_div]; exact div_self hZt.ne'
    let μt : ℝ := Z' t / Z t
    have hμt : μt = ∑ i, q i * ℓ i := by
      dsimp only [μt, q, Z']; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    let c : ℝ := (a + b) / 2
    have hvar_eq : (Z'' t * Z t - (Z' t) ^ 2) / (Z t) ^ 2 = ∑ i, q i * (ℓ i - μt) ^ 2 := by
      have hZ''_q : Z'' t / Z t = ∑ i, q i * (ℓ i) ^ 2 := by
        dsimp only [q, Z'']; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hsq : ∑ i, q i * (ℓ i - μt) ^ 2 = ∑ i, q i * (ℓ i) ^ 2 - μt ^ 2 := by
        calc ∑ i, q i * (ℓ i - μt) ^ 2
            = ∑ i, (q i * (ℓ i) ^ 2 - 2 * μt * (q i * ℓ i) + μt ^ 2 * q i) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, q i * (ℓ i) ^ 2 - 2 * μt * ∑ i, q i * ℓ i + μt ^ 2 * ∑ i, q i := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum]
          _ = ∑ i, q i * (ℓ i) ^ 2 - μt ^ 2 := by rw [← hμt, hq_sum]; ring
      rw [hsq, ← hZ''_q]
      dsimp only [μt]
      field_simp [hZt.ne']
    have hpop : ∑ i, q i * (ℓ i - μt) ^ 2 ≤ v := by
      have hshift : ∑ i, q i * (ℓ i - c) ^ 2 = ∑ i, q i * (ℓ i - μt) ^ 2 + (μt - c) ^ 2 := by
        calc ∑ i, q i * (ℓ i - c) ^ 2
            = ∑ i, (q i * (ℓ i - μt) ^ 2 + 2 * (μt - c) * (q i * ℓ i) -
                2 * (μt - c) * μt * q i + (μt - c) ^ 2 * q i) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, q i * (ℓ i - μt) ^ 2 + 2 * (μt - c) * ∑ i, q i * ℓ i -
                2 * (μt - c) * μt * ∑ i, q i + (μt - c) ^ 2 * ∑ i, q i := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = ∑ i, q i * (ℓ i - μt) ^ 2 + (μt - c) ^ 2 := by rw [← hμt, hq_sum]; ring
      have hbd : ∑ i, q i * (ℓ i - c) ^ 2 ≤ v := by
        calc ∑ i, q i * (ℓ i - c) ^ 2
            ≤ ∑ i, q i * v := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq_nn i)
                have ⟨ha, hb⟩ := hab i
                dsimp only [c, v]
                nlinarith
          _ = (∑ i, q i) * v := (Finset.sum_mul _ _ _).symm
          _ = v := by rw [hq_sum, one_mul]
      nlinarith [sq_nonneg (μt - c)]
    dsimp only [g'']
    linarith [hvar_eq, hpop]
  have hg'_anti : Antitone g' :=
    antitone_of_deriv_nonpos (fun t => (hg'_deriv t).differentiableAt)
      (fun t => by rw [(hg'_deriv t).deriv]; exact hg''_nonpos t)
  have hg'_zero : g' 0 = 0 := by
    dsimp only [g', Z', Z, μ0]
    simp [hp.2]
  have hg_zero : g 0 = 0 := by
    dsimp only [g, Z]
    simp [hp.2]
  have hg_nonpos : ∀ t : ℝ, g t ≤ 0 := by
    intro t
    rcases le_total t 0 with ht | ht
    · have hmono : MonotoneOn g (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg_deriv s).deriv, ← hg'_zero]
            exact hg'_anti (le_of_lt (by simpa [interior_Iic] using hs)))
      have := hmono ht (Set.mem_Iic.mpr le_rfl) ht
      linarith
    · have hanti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg_deriv s).deriv, ← hg'_zero]
            exact hg'_anti (le_of_lt (by simpa [interior_Ici] using hs)))
      have := hanti (Set.mem_Ici.mpr le_rfl) ht ht
      linarith
  have hres := hg_nonpos (-η)
  have hZ_eq : mwuZ p ℓ η = Z (-η) := by
    unfold mwuZ
    dsimp only [Z]
  rw [hZ_eq]
  dsimp only [g, μ0, v] at hres
  linarith

/-- Recursive Hedge / MWU trajectory starting from uniform distribution `p₀ = (1/n, ..., 1/n)`. -/
noncomputable def hedgeSeq {n : ℕ} (ℓ : ℕ → Fin n → ℝ) (η : ℝ) : ℕ → Fin n → ℝ
  | 0 => uniformDist n
  | t + 1 => mwuStep (hedgeSeq ℓ η t) (ℓ t) η

lemma hedgeSeq_isPosSimplex {n : ℕ} (hn : 0 < n) (ℓ : ℕ → Fin n → ℝ) (η : ℝ) :
    ∀ t : ℕ, IsPosSimplex (hedgeSeq ℓ η t)
  | 0 => uniformDist_isPosSimplex hn
  | t + 1 => mwuStep_isPosSimplex (hedgeSeq_isPosSimplex hn ℓ η t) (ℓ t) η

/-- External regret of Hedge against any comparison distribution `u ∈ Δ_n`. -/
noncomputable def hedgeRegret {n : ℕ} (ℓ : ℕ → Fin n → ℝ) (η : ℝ) (T : ℕ) (u : Fin n → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T, ∑ i, hedgeSeq ℓ η t i * ℓ t i) -
  (∑ t ∈ Finset.range T, ∑ i, u i * ℓ t i)

/-- **D40 Theorem 2 (Hedge / MWU Exact KL-Bregman Identity, Hoeffding `√(½ T log n)` Regret,
Hannan Consistency & Zero-Sum Minimax Convergence)**:
1. Exact 1-step KL-Bregman identity:
   `η ⟨p_t - u, ℓ_t⟩ = KL(u ‖ p_t) - KL(u ‖ p_{t+1}) + (log Z_t + η ⟨p_t, ℓ_t⟩)`.
2. Exact `T`-step Hoeffding regret bound for any `ℓ_t ∈ [0, 1]^n`, `η > 0`, and `u ∈ Δ_n`:
   `hedgeRegret ℓ η T u ≤ Real.log n / η + η * T / 8` (and hence against every pure expert `i*`).
3. Optimal tuning `η* = √(8 log n / T)` (`n ≥ 2, T ≥ 1`) gives `hedgeRegret ≤ √(T * log n / 2)`
   and Hannan consistency `√(log n / (2 T)) → 0` as `T → ∞`.
4. **Freund–Schapire Zero-Sum Minimax Value Convergence**: when two Hedge players play a `[0, 1]`
   matrix game `A : Matrix (Fin m) (Fin n) ℝ` against each other for `T ≥ 1` rounds, their empirical
   averages `(p̄, q̄)` satisfy
   `max_{q ∈ Δ_n} (p̄ᵀ A q) - min_{p ∈ Δ_m} (pᵀ A q̄) ≤ (ε_m + ε_n) / T`! -/
theorem hedge_hoeffding_kl_regret_and_minimax :
    (∀ {n : ℕ} {p u : Fin n → ℝ} (hp : IsPosSimplex p) (hu : IsSimplex u)
      (ℓ : Fin n → ℝ) (η : ℝ),
      η * (∑ i, p i * ℓ i - ∑ i, u i * ℓ i) =
        klDiv u p - klDiv u (mwuStep p ℓ η) + (Real.log (mwuZ p ℓ η) + η * ∑ i, p i * ℓ i)) ∧
    (∀ {n : ℕ} (hn : 0 < n) (ℓ : ℕ → Fin n → ℝ) (η : ℝ) (T : ℕ) {u : Fin n → ℝ},
      0 < η → IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ η T u ≤ Real.log (n : ℝ) / η + η * (T : ℝ) / 8) ∧
    (∀ {n : ℕ} (hn : 2 ≤ n) (T : ℕ) (hT : 1 ≤ T) (ℓ : ℕ → Fin n → ℝ) {u : Fin n → ℝ},
      IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      let ηStar := Real.sqrt (8 * Real.log (n : ℝ) / (T : ℝ))
      hedgeRegret ℓ ηStar T u ≤ Real.sqrt ((T : ℝ) * Real.log (n : ℝ) / 2)) ∧
    (∀ n : ℕ, Tendsto (fun T : ℕ => Real.sqrt (Real.log (n : ℝ) / (2 * (T : ℝ)))) atTop (nhds 0)) ∧
    (∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
      (pSeq : ℕ → Fin m → ℝ) (qSeq : ℕ → Fin n → ℝ) (T : ℕ) (εm εn : ℝ),
      1 ≤ T →
      (∀ p, IsSimplex p →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) -
        (∑ t ∈ Finset.range T, bilinearVal A p (qSeq t)) ≤ εm) →
      (∀ q, IsSimplex q →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) q) -
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) ≤ εn) →
      let pBar : Fin m → ℝ := fun i => (∑ t ∈ Finset.range T, pSeq t i) / (T : ℝ)
      let qBar : Fin n → ℝ := fun j => (∑ t ∈ Finset.range T, qSeq t j) / (T : ℝ)
      ∀ p q, IsSimplex p → IsSimplex q →
        bilinearVal A pBar q - bilinearVal A p qBar ≤ (εm + εn) / (T : ℝ)) := by
  have hreg : ∀ {n : ℕ} (hn : 0 < n) (ℓ : ℕ → Fin n → ℝ) (η : ℝ) (T : ℕ) {u : Fin n → ℝ},
      0 < η → IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ η T u ≤ Real.log (n : ℝ) / η + η * (T : ℝ) / 8 := by
    intro n hn ℓ η T u hη hu hℓ
    have htel : η * hedgeRegret ℓ η T u ≤
        klDiv u (hedgeSeq ℓ η 0) - klDiv u (hedgeSeq ℓ η T) + η ^ 2 * (T : ℝ) / 8 := by
      induction T with
      | zero => simp [hedgeRegret]
      | succ k ih =>
        have hk := ih (fun t ht => hℓ t (Nat.lt_succ_of_lt ht))
        have hpk := hedgeSeq_isPosSimplex hn ℓ η k
        have hkl := klDiv_mwuStep_sub hu hpk (ℓ k) η
        have hhoeff := hoeffding_cgf_le (isPosSimplex_isSimplex hpk) (ℓ k)
          (hℓ k (Nat.lt_succ_self k)) η
        have hreg_succ : hedgeRegret ℓ η (k + 1) u =
            hedgeRegret ℓ η k u + (∑ i, hedgeSeq ℓ η k i * ℓ k i - ∑ i, u i * ℓ k i) := by
          unfold hedgeRegret
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          ring
        have hstep_eq : hedgeSeq ℓ η (k + 1) = mwuStep (hedgeSeq ℓ η k) (ℓ k) η := rfl
        rw [hreg_succ, hstep_eq]
        push_cast
        linarith
    have hkl0 : klDiv u (hedgeSeq ℓ η 0) ≤ Real.log (n : ℝ) := klDiv_uniform_le hn hu
    have hklT : 0 ≤ klDiv u (hedgeSeq ℓ η T) :=
      (klDiv_nonneg_and_eq_zero_iff hu (hedgeSeq_isPosSimplex hn ℓ η T)).1
    have hmul : η * hedgeRegret ℓ η T u ≤ Real.log (n : ℝ) + η ^ 2 * (T : ℝ) / 8 := by linarith
    have hdiv : hedgeRegret ℓ η T u ≤ (Real.log (n : ℝ) + η ^ 2 * (T : ℝ) / 8) / η :=
      (le_div_iff₀' hη).mpr hmul
    calc hedgeRegret ℓ η T u
        ≤ (Real.log (n : ℝ) + η ^ 2 * (T : ℝ) / 8) / η := hdiv
      _ = Real.log (n : ℝ) / η + η * (T : ℝ) / 8 := by field_simp [hη.ne']
  refine ⟨?_, hreg, ?_, ?_, ?_⟩
  · intro n p u hp hu ℓ η
    linarith [klDiv_mwuStep_sub hu hp ℓ η]
  · intro n hn T hT ℓ u hu hℓ
    dsimp only
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have harg_pos : 0 < 8 * Real.log (n : ℝ) / (T : ℝ) := by positivity
    let ηStar := Real.sqrt (8 * Real.log (n : ℝ) / (T : ℝ))
    have hη_pos : 0 < ηStar := Real.sqrt_pos.mpr harg_pos
    have hbound := hreg (by omega) ℓ ηStar T hη_pos hu hℓ
    have heq : Real.log (n : ℝ) / ηStar + ηStar * (T : ℝ) / 8 =
        Real.sqrt ((T : ℝ) * Real.log (n : ℝ) / 2) := by
      have hsq : ηStar ^ 2 = 8 * Real.log (n : ℝ) / (T : ℝ) := Real.sq_sqrt harg_pos.le
      have hterm1 : Real.log (n : ℝ) / ηStar = ηStar * (T : ℝ) / 8 := by
        have hmul_sq : ηStar ^ 2 * (T : ℝ) = 8 * Real.log (n : ℝ) := by
          rw [hsq]; field_simp [hTp.ne']
        field_simp [hη_pos.ne']
        linarith [hmul_sq]
      rw [hterm1]
      have hprod : (ηStar * (T : ℝ) / 8 + ηStar * (T : ℝ) / 8) ^ 2 =
          (T : ℝ) * Real.log (n : ℝ) / 2 := by
        have : (ηStar * (T : ℝ) / 8 + ηStar * (T : ℝ) / 8) ^ 2 = ηStar ^ 2 * (T : ℝ) ^ 2 / 16 := by ring
        rw [this, hsq]
        field_simp [hTp.ne']
        ring
      have hnn : 0 ≤ ηStar * (T : ℝ) / 8 + ηStar * (T : ℝ) / 8 := by positivity
      rw [← hprod, Real.sqrt_sq hnn]
    linarith
  · intro n
    have hlin : Tendsto (fun T : ℕ => Real.log (n : ℝ) / (2 * (T : ℝ))) atTop (nhds 0) := by
      have h := tendsto_const_div_atTop_nhds_zero_nat (Real.log (n : ℝ) / 2)
      refine h.congr fun T => by ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlin
    simpa [Function.comp_def] using hsqrt
  · intro m n _ _ A pSeq qSeq T εm εn hT hpReg hqReg pBar qBar p q hp hq
    have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hpBar_eq : bilinearVal A pBar q =
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) q) / (T : ℝ) := by
      dsimp only [pBar, bilinearVal]
      calc ∑ i, ((∑ t ∈ Finset.range T, pSeq t i) / (T : ℝ)) * rowPayoff A q i
          = (∑ i, ∑ t ∈ Finset.range T, pSeq t i * rowPayoff A q i) / (T : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              ring_nf
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun t _ => by ring
        _ = (∑ t ∈ Finset.range T, ∑ i, pSeq t i * rowPayoff A q i) / (T : ℝ) := by
              rw [Finset.sum_comm]
    have hqBar_eq : bilinearVal A p qBar =
        (∑ t ∈ Finset.range T, bilinearVal A p (qSeq t)) / (T : ℝ) := by
      rw [bilinearVal_eq_col]
      dsimp only [qBar]
      calc ∑ j, ((∑ t ∈ Finset.range T, qSeq t j) / (T : ℝ)) * colPayoff A p j
          = (∑ j, ∑ t ∈ Finset.range T, qSeq t j * colPayoff A p j) / (T : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              ring_nf
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun t _ => by ring
        _ = (∑ t ∈ Finset.range T, ∑ j, qSeq t j * colPayoff A p j) / (T : ℝ) := by
              rw [Finset.sum_comm]
        _ = (∑ t ∈ Finset.range T, bilinearVal A p (qSeq t)) / (T : ℝ) := by
              congr 1
              exact Finset.sum_congr rfl fun t _ => (bilinearVal_eq_col A p (qSeq t)).symm
    rw [hpBar_eq, hqBar_eq, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [hpReg p hp, hqReg q hq]) hTp.le

/-! ### 3. Pinsker's Inequality, Replicator KL Conservation, MWU Drift & Mirror-Prox -/

/-- Bernoulli KL divergence `x log(x/y) + (1-x) log((1-x)/(1-y))`. -/
noncomputable def bernKL (x y : ℝ) : ℝ :=
  (if x = 0 then 0 else x * Real.log (x / y)) +
  (if 1 - x = 0 then 0 else (1 - x) * Real.log ((1 - x) / (1 - y)))

/-- Complete **Bernoulli Pinsker's inequality** (`x ∈ [0, 1]`, `y ∈ (0, 1)`):
`2 (x - y)² ≤ bernKL x y`. -/
lemma bernoulli_pinsker {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y < 1) :
    2 * (x - y) ^ 2 ≤ bernKL x y := by
  by_cases hx_zero : x = 0
  · subst hx_zero
    -- Prove `-log(1 - y) - 2 y² ≥ 0` on `[0, 1)`
    let f : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
    have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (1 / (1 - t) - 4 * t) t := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s => -Real.log (1 - s)) (1 / (1 - t)) t := by
        have h := ((Real.hasDerivAt_log h1t.ne').comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).neg
        convert h using 1; field_simp [h1t.ne']; ring
      have h2 : HasDerivAt (fun s => 2 * s ^ 2) (4 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ico 0 1 := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        have : 1 / (1 - t) - 4 * t = (1 - 2 * t) ^ 2 / (1 - t) := by field_simp [h1t.ne']; ring
        rw [this]; positivity
    have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy0.le, hy1⟩ hy0.le
    have hf0 : f 0 = 0 := by simp [f]
    have hlog : Real.log (1 / (1 - y)) = -Real.log (1 - y) := by rw [one_div, Real.log_inv]
    unfold bernKL; simp [hlog]
    dsimp only [f] at hge hf0
    linarith
  by_cases hx_one : x = 1
  · subst hx_one
    let f : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
    have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (1 / (1 - t) - 4 * t) t := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s => -Real.log (1 - s)) (1 / (1 - t)) t := by
        have h := ((Real.hasDerivAt_log h1t.ne').comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).neg
        convert h using 1; field_simp [h1t.ne']; ring
      have h2 : HasDerivAt (fun s => 2 * s ^ 2) (4 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
      exact h1.sub h2
    have hmono : MonotoneOn f (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ico 0 1 := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        have : 1 / (1 - t) - 4 * t = (1 - 2 * t) ^ 2 / (1 - t) := by field_simp [h1t.ne']; ring
        rw [this]; positivity
    have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) ≤ 1 - y)
    have hf0 : f 0 = 0 := by simp [f]
    have hlog : Real.log (1 / y) = -Real.log y := by rw [one_div, Real.log_inv]
    unfold bernKL; simp [hlog]
    dsimp only [f] at hge hf0
    have : 1 - (1 - y) = y := by ring
    rw [this] at hge
    linarith
  · -- Interior `x ∈ (0, 1)`
    have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hx1p : 0 < 1 - x := by linarith [lt_of_le_of_ne hx1 hx_one]
    have h1y : 0 < 1 - y := by linarith
    let h : ℝ → ℝ := fun t =>
      t * Real.log (t / y) + (1 - t) * Real.log ((1 - t) / (1 - y)) - 2 * (t - y) ^ 2
    let h' : ℝ → ℝ := fun t =>
      Real.log (t / y) - Real.log ((1 - t) / (1 - y)) - 4 * (t - y)
    let h'' : ℝ → ℝ := fun t => 1 / t + 1 / (1 - t) - 4
    have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => s * Real.log (s / y)) (Real.log (t / y) + 1) t := by
        have hlog := (Real.hasDerivAt_log (div_pos ht0 hy0).ne').comp t
          ((hasDerivAt_id t).div_const y)
        refine ((hasDerivAt_id t).mul hlog).congr_deriv ?_
        dsimp only [Function.comp_def]
        field_simp [ht0.ne', hy0.ne']; ring
      have hd2 : HasDerivAt (fun s => (1 - s) * Real.log ((1 - s) / (1 - y)))
          (-Real.log ((1 - t) / (1 - y)) - 1) t := by
        have hlin : HasDerivAt (fun s => 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hlog := (Real.hasDerivAt_log (div_pos ht1 h1y).ne').comp t (hlin.div_const (1 - y))
        refine (hlin.mul hlog).congr_deriv ?_
        dsimp only [Function.comp_def]
        field_simp [ht1.ne', h1y.ne']; ring
      have hd3 : HasDerivAt (fun s => 2 * (s - y) ^ 2) (4 * (t - y)) t := by
        have hlin : HasDerivAt (fun s => s - y) 1 t := (hasDerivAt_id t).sub_const y
        refine ((hlin.pow 2).const_mul 2).congr_deriv ?_
        ring
      exact ((hd1.add hd2).sub hd3).congr_deriv (by dsimp only [h']; ring)
    have hh'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h' (h'' t) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s => Real.log (s / y)) (1 / t) t := by
        have hlog := (Real.hasDerivAt_log (div_pos ht0 hy0).ne').comp t
          ((hasDerivAt_id t).div_const y)
        exact hlog.congr_deriv (by field_simp [ht0.ne', hy0.ne'])
      have hd2 : HasDerivAt (fun s => Real.log ((1 - s) / (1 - y))) (-1 / (1 - t)) t := by
        have hlin : HasDerivAt (fun s => 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hlog := (Real.hasDerivAt_log (div_pos ht1 h1y).ne').comp t (hlin.div_const (1 - y))
        exact hlog.congr_deriv (by field_simp [ht1.ne', h1y.ne'])
      have hd3 : HasDerivAt (fun s => 4 * (s - y)) 4 t := by
        have hlin : HasDerivAt (fun s => s - y) 1 t := (hasDerivAt_id t).sub_const y
        exact (hlin.const_mul 4).congr_deriv (by ring)
      convert (hd1.sub hd2).sub hd3 using 1; ring
    have hh'_mono : MonotoneOn h' (Set.Ioo 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
      · exact fun t ht => (hh'_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hh'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioo 0 1 := interior_subset ht
        rw [(hh'_deriv t ht').deriv]
        have ht0 : 0 < t := ht'.1
        have ht1 : 0 < 1 - t := by linarith [ht'.2]
        have : h'' t = (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
          dsimp only [h'']; field_simp [ht0.ne', ht1.ne']; ring
        rw [this]; positivity
    have hh'_y : h' y = 0 := by
      dsimp only [h']; simp [div_self hy0.ne', div_self h1y.ne']
    have hh_y : h y = 0 := by
      dsimp only [h]; simp [div_self hy0.ne', div_self h1y.ne']
    have hx_ge : 0 ≤ h x := by
      rcases le_total x y with hxy | hxy
      · have hanti : AntitoneOn h (Set.Ioo 0 y) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 y) ?_ ?_ ?_
          · exact fun t ht => (hh_deriv t ⟨ht.1, lt_trans ht.2 hy1⟩).continuousAt.continuousWithinAt
          · exact fun t ht =>
              (hh_deriv t ⟨(interior_subset ht).1, lt_trans (interior_subset ht).2 hy1⟩).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioo 0 y := interior_subset ht
            have htI : t ∈ Set.Ioo 0 1 := ⟨ht'.1, lt_trans ht'.2 hy1⟩
            rw [(hh_deriv t htI).deriv, ← hh'_y]
            exact hh'_mono htI ⟨hy0, hy1⟩ ht'.2.le
        have hanti_closed : AntitoneOn h (Set.Ioc 0 y) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 y) ?_ ?_ ?_
          · exact fun t ht => (hh_deriv t ⟨ht.1, lt_of_le_of_lt ht.2 hy1⟩).continuousAt.continuousWithinAt
          · exact fun t ht =>
              (hh_deriv t ⟨(interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hy1⟩).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioc 0 y := interior_subset ht
            have htI : t ∈ Set.Ioo 0 1 := ⟨ht'.1, lt_of_le_of_lt ht'.2 hy1⟩
            rw [(hh_deriv t htI).deriv, ← hh'_y]
            exact hh'_mono htI ⟨hy0, hy1⟩ ht'.2
        have := hanti_closed ⟨hxp, hxy⟩ ⟨hy0, le_rfl⟩ hxy
        linarith
      · have hmono : MonotoneOn h (Set.Ico y 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ico y 1) ?_ ?_ ?_
          · exact fun t ht => (hh_deriv t ⟨lt_of_lt_of_le hy0 ht.1, ht.2⟩).continuousAt.continuousWithinAt
          · exact fun t ht =>
              (hh_deriv t ⟨lt_of_lt_of_le hy0 (interior_subset ht).1, (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ico y 1 := interior_subset ht
            have htI : t ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hy0 ht'.1, ht'.2⟩
            rw [(hh_deriv t htI).deriv, ← hh'_y]
            exact hh'_mono ⟨hy0, hy1⟩ htI ht'.1
        have := hmono ⟨le_rfl, hy1⟩ ⟨hxy, lt_of_le_of_ne hx1 hx_one⟩ hxy
        linarith
    unfold bernKL
    simp only [hx_zero, ↓reduceIte, hx1p.ne']
    dsimp only [h] at hx_ge
    linarith

/-- Log-sum inequality on any subset `s : Finset (Fin n)`. -/
lemma log_sum_subset {n : ℕ} (s : Finset (Fin n)) {a b : Fin n → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) :
    let P := ∑ i ∈ s, a i
    let Q := ∑ i ∈ s, b i
    (if P = 0 then 0 else P * Real.log (P / Q)) ≤
      ∑ i ∈ s, if a i = 0 then 0 else a i * Real.log (a i / b i) := by
  intro P Q
  by_cases hP : P = 0
  · simp only [hP, ↓reduceIte]
    have hall : ∀ i ∈ s, a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hP
    refine Finset.sum_nonneg fun i hi => ?_
    simp [hall i hi]
  · simp only [hP, ↓reduceIte]
    have hP_pos : 0 < P := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hP)
    have hQ_pos : 0 < Q := by
      have hne : s.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        exact hP (by simp [P, h])
      exact Finset.sum_pos hb hne
    have hterm : ∀ i ∈ s,
        a i - P * (b i / Q) ≤
        (if a i = 0 then 0 else a i * Real.log (a i / b i)) - a i * Real.log (P / Q) := by
      intro i hi
      by_cases h : a i = 0
      · simp only [h, ↓reduceIte, zero_sub, zero_mul, sub_zero]
        exact neg_nonpos.mpr (mul_nonneg hP_pos.le (div_pos (hb i hi) hQ_pos).le)
      · simp only [h, ↓reduceIte]
        have hai : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm h)
        have hbi : 0 < b i := hb i hi
        have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hP_pos hbi) (mul_pos hai hQ_pos))
        have hrat : Real.log ((a i / b i) / (P / Q)) =
            -Real.log (P * b i / (a i * Q)) := by
          rw [← Real.log_inv]
          congr 1; field_simp [hai.ne', hbi.ne', hP_pos.ne', hQ_pos.ne']
        rw [← mul_sub, ← Real.log_div (div_pos hai hbi).ne' (div_pos hP_pos hQ_pos).ne', hrat]
        have hmul := mul_le_mul_of_nonneg_left (show 1 - P * b i / (a i * Q) ≤
            -Real.log (P * b i / (a i * Q)) by linarith) hai.le
        have hsimp : a i * (1 - P * b i / (a i * Q)) = a i - P * (b i / Q) := by
          field_simp [hai.ne', hQ_pos.ne']
        linarith
    have hsum_eq : ∑ i ∈ s, (a i - P * (b i / Q)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      change P - P * (Q / Q) = 0
      rw [div_self hQ_pos.ne', mul_one, sub_self]
    have hsum_le := Finset.sum_le_sum hterm
    rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_le
    linarith

/-- Complete finite-alphabet **Pinsker's inequality** (`a ∈ Δ_n`, `b ∈ Δ_n⁺`):
`½ ‖a - b‖₁² ≤ KL(a ‖ b)`. -/
theorem finite_pinsker {n : ℕ} {a b : Fin n → ℝ} (ha : IsSimplex a) (hb : IsPosSimplex b) :
    (l1Dist a b) ^ 2 / 2 ≤ klDiv a b := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => b i ≤ a i
  let P : ℝ := ∑ i ∈ S, a i
  let Q : ℝ := ∑ i ∈ S, b i
  have hPc : ∑ i ∈ Sᶜ, a i = 1 - P := by
    have := Finset.sum_add_sum_compl S a; rw [ha.2] at this; linarith
  have hQc : ∑ i ∈ Sᶜ, b i = 1 - Q := by
    have := Finset.sum_add_sum_compl S b; rw [hb.2] at this; linarith
  have hl1 : l1Dist a b = 2 * (P - Q) := by
    unfold l1Dist
    rw [← Finset.sum_add_sum_compl S (fun i => |a i - b i|)]
    have h1 : ∑ i ∈ S, |a i - b i| = P - Q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hba : b i ≤ a i := (Finset.mem_filter.mp hi).2
      exact abs_of_nonneg (by linarith)
    have h2 : ∑ i ∈ Sᶜ, |a i - b i| = (1 - Q) - (1 - P) := by
      rw [← hQc, ← hPc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : a i < b i := by
        have := Finset.mem_compl.mp hi
        simpa [S] using this
      rw [abs_of_neg (by linarith)]; ring
    linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => (hb.1 i).le
  have hQ1 : Q ≤ 1 := by
    calc Q ≤ ∑ i, b i := Finset.sum_le_univ_sum_of_nonneg fun i => (hb.1 i).le
      _ = 1 := hb.2
  by_cases hQz : Q = 0
  · have hSe : S = ∅ := by
      by_contra hne
      have hpos : 0 < Q := Finset.sum_pos (fun i _ => hb.1 i) (Finset.nonempty_iff_ne_empty.mpr hne)
      linarith
    have hPz : P = 0 := by simp [P, hSe]
    rw [hl1, hPz, hQz]; norm_num
    exact (klDiv_nonneg_and_eq_zero_iff ha hb).1
  by_cases hQo : Q = 1
  · have hSce : Sᶜ = ∅ := by
      by_contra hne
      have hpos : 0 < ∑ i ∈ Sᶜ, b i :=
        Finset.sum_pos (fun i _ => hb.1 i) (Finset.nonempty_iff_ne_empty.mpr hne)
      linarith [hQc]
    have hPo : P = 1 := by
      have : ∑ i ∈ Sᶜ, a i = 0 := by simp [hSce]
      linarith [hPc]
    rw [hl1, hPo, hQo]; norm_num
    exact (klDiv_nonneg_and_eq_zero_iff ha hb).1
  · have hQ_pos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQz)
    have hQ_lt : Q < 1 := lt_of_le_of_ne hQ1 hQo
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => ha.1 i
    have hP1 : P ≤ 1 := by
      calc P ≤ ∑ i, a i := Finset.sum_le_univ_sum_of_nonneg fun i => ha.1 i
        _ = 1 := ha.2
    have hls1 := log_sum_subset S (fun i _ => ha.1 i) (fun i _ => hb.1 i)
    have hls2 := log_sum_subset Sᶜ (fun i _ => ha.1 i) (fun i _ => hb.1 i)
    change (if P = 0 then 0 else P * Real.log (P / Q)) ≤ _ at hls1
    change (if ∑ i ∈ Sᶜ, a i = 0 then 0 else (∑ i ∈ Sᶜ, a i) * Real.log ((∑ i ∈ Sᶜ, a i) / (∑ i ∈ Sᶜ, b i))) ≤ _ at hls2
    rw [hPc, hQc] at hls2
    have hsplit : bernKL P Q ≤ klDiv a b := by
      unfold bernKL klDiv
      rw [← Finset.sum_add_sum_compl S]
      linarith
    have hbp := bernoulli_pinsker hP0 hP1 hQ_pos hQ_lt
    rw [hl1]
    linarith

/-- Symmetric zero-sum replicator RHS `p_i * (A p)_i`. -/
def symReplicatorRHS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  p i * rowPayoff A p i

/-- Discrete bipartite MWU step (player 1 maximizes `pᵀ A q`, player 2 minimizes `pᵀ A q`). -/
noncomputable def gameMWU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (mwuStep p (fun i => -rowPayoff A q i) η, mwuStep q (colPayoff A p) η)

/-- Discrete bipartite Mirror-Prox (Extra-MWU) step. -/
noncomputable def mirrorProxMWU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let mid := gameMWU A η p q
  (mwuStep p (fun i => -rowPayoff A mid.2 i) η, mwuStep q (colPayoff A mid.1) η)

/-- **D40 Theorem 3 (Replicator KL Conservation, Discrete MWU Strict Outward Drift vs.
Global Mirror-Prox KL Contraction)**:
1. **Continuous-time bipartite zero-sum replicator**: mass conservation, exact `HasDerivAt`
   conservation of `KL(p* ‖ p(t)) + KL(q* ‖ q(t))` at any interior Nash `(p*, q*)`
   (`(A q*)_i = v*, (Aᵀ p*)_j = v*`), perpetual non-convergence from any `(p₀, q₀) ≠ (p*, q*)`,
   and skew-symmetric (`Aᵀ = -A`) single-player specialization.
2. **Discrete-time bipartite MWU**: exact KL increment equals two centered CGFs, **strictly `> 0`**
   for every `η > 0` whenever off support-indifference, with exact `O(η²)` curvature
   `g''(0) = Var_p(A q) + Var_q(Aᵀ p)`.
3. **Discrete-time Mirror-Prox / Extra-MWU**: for ANY matrix `A` with `|A_{ij}| ≤ L`, ANY Nash
   equilibrium `(p*, q*) ∈ Δ_m × Δ_n`, ANY `(p, q) ∈ Δ_m⁺ × Δ_n⁺`, and ANY `0 ≤ η` with `η * L ≤ 1`,
   `KL(x* ‖ x') ≤ KL(x* ‖ x) - ½(1 - ηL)(‖p_{1/2}-p‖₁² + ‖p'-p_{1/2}‖₁² + ‖q_{1/2}-q‖₁² + ‖q'-q_{1/2}‖₁²)`,
   yielding strict decrease whenever `η * L < 1` and `x_{1/2} ≠ x`, plus `O(1/T)` telescoping. -/
theorem replicator_kl_conservation_and_mwu_vs_mirrorprox :
    -- (1a) Continuous-time bipartite zero-sum replicator conservation & non-convergence
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) (pStar : Fin m → ℝ) (qStar : Fin n → ℝ) (vStar : ℝ),
      IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      (∀ t, IsPosSimplex (p t) ∧ IsPosSimplex (q t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t))) t) →
      (∀ t j, HasDerivAt (fun s => q s j) (q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t))) t) →
      (∀ t, HasDerivAt (fun s => klDiv pStar (p s) + klDiv qStar (q s)) 0 t) ∧
      (∀ t, klDiv pStar (p t) + klDiv qStar (q t) = klDiv pStar (p 0) + klDiv qStar (q 0)) ∧
      ((p 0 ≠ pStar ∨ q 0 ≠ qStar) → ∀ t, 0 < klDiv pStar (p t) + klDiv qStar (q t))) ∧
    -- (1b) Skew-symmetric single-player replicator conservation
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ) (pStar : Fin n → ℝ),
      (∀ i j, A j i = -A i j) → IsSimplex pStar → (∀ i, rowPayoff A pStar i = 0) →
      (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS A (p t) i) t) →
      (∀ t, klDiv pStar (p t) = klDiv pStar (p 0)) ∧
      (∀ t, HasDerivAt (fun s => ∑ i, p s i) 0 t)) ∧
    -- (2) Discrete bipartite MWU strict outward KL drift & exact O(η²) curvature
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (vStar η : ℝ),
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      let pq' := gameMWU A η p q
      (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) =
        Real.log (∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q))) +
        Real.log (∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j))) ∧
      0 ≤ (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) ∧
      (η ≠ 0 → ((∃ i, rowPayoff A q i ≠ bilinearVal A p q) ∨ (∃ j, colPayoff A p j ≠ bilinearVal A p q)) →
        0 < (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q))) ∧
    -- (3) Discrete bipartite Mirror-Prox / Extra-MWU global KL decrease
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (L η : ℝ),
      (∀ i j, |A i j| ≤ L) → 0 ≤ η →
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ p', IsSimplex p' → bilinearVal A p' qStar ≤ bilinearVal A pStar qStar) →
      (∀ q', IsSimplex q' → bilinearVal A pStar qStar ≤ bilinearVal A pStar q') →
      let mid := gameMWU A η p q
      let nxt := mirrorProxMWU A η p q
      klDiv pStar nxt.1 + klDiv qStar nxt.2 ≤
        klDiv pStar p + klDiv qStar q -
        ((1 - η * L) / 2) *
          ((l1Dist mid.1 p) ^ 2 + (l1Dist nxt.1 mid.1) ^ 2 +
           (l1Dist mid.2 q) ^ 2 + (l1Dist nxt.2 mid.2) ^ 2)) := by
  have hkl_deriv : ∀ {k : ℕ} (u : Fin k → ℝ) (x : ℝ → Fin k → ℝ) (dx : Fin k → ℝ) (t : ℝ),
      (∀ i, 0 < x t i) → (∀ i, HasDerivAt (fun s => x s i) (dx i) t) →
      HasDerivAt (fun s => klDiv u (x s)) (-(∑ i, u i * (dx i / x t i))) t := by
    intro k u x dx t hx hdx
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases h : u i = 0
    · simp [h, hasDerivAt_const]
    · simp only [h, ↓reduceIte]
      have hdiv : HasDerivAt (fun s => u i / x s i) (-u i * dx i / (x t i) ^ 2) t := by
        have hd := (hasDerivAt_const t (u i)).div (hdx i) (hx i).ne'
        convert hd using 1; ring
      have hlog := (Real.hasDerivAt_log (div_pos (lt_of_le_of_ne (le_refl 0) (by exfalso; exact h (by simp))) (hx i)).ne').comp t hdiv
      have hlog' : HasDerivAt (fun s => Real.log (u i / x s i)) (-dx i / x t i) t := by
        have hxi := (hx i).ne'
        have hq : u i / x t i ≠ 0 := div_ne_zero h hxi
        have hd := (Real.hasDerivAt_log hq).comp t hdiv
        convert hd using 1; field_simp [h, hxi]
      convert hlog'.const_mul (u i) using 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) Continuous-time bipartite zero-sum replicator
    intro m n A p q pStar qStar vStar hpS hqS hAqS hATpS hpos hdp hdq
    have hH_deriv : ∀ t, HasDerivAt (fun s => klDiv pStar (p s) + klDiv qStar (q s)) 0 t := by
      intro t
      have h1 := hkl_deriv pStar p (fun i => p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t))) t
        (hpos t).1.1 (hdp t)
      have h2 := hkl_deriv qStar q (fun j => q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t))) t
        (hpos t).2.1 (hdq t)
      have hzero : -(∑ i, pStar i * (p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t)) / p t i)) +
          -(∑ j, qStar j * (q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t)) / q t j)) = 0 := by
        have hs1 : ∑ i, pStar i * (p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t)) / p t i) =
            bilinearVal A pStar (q t) - bilinearVal A (p t) (q t) := by
          calc ∑ i, pStar i * (p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t)) / p t i)
              = ∑ i, (pStar i * rowPayoff A (q t) i - pStar i * bilinearVal A (p t) (q t)) :=
                  Finset.sum_congr rfl fun i _ => by field_simp [((hpos t).1.1 i).ne']
            _ = bilinearVal A pStar (q t) - (∑ i, pStar i) * bilinearVal A (p t) (q t) := by
                  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
            _ = bilinearVal A pStar (q t) - bilinearVal A (p t) (q t) := by rw [hpS.2, one_mul]
        have hs2 : ∑ j, qStar j * (q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t)) / q t j) =
            -bilinearVal A (p t) qStar + bilinearVal A (p t) (q t) := by
          rw [bilinearVal_eq_col A (p t) qStar]
          calc ∑ j, qStar j * (q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t)) / q t j)
              = ∑ j, (-(qStar j * colPayoff A (p t) j) + qStar j * bilinearVal A (p t) (q t)) :=
                  Finset.sum_congr rfl fun j _ => by field_simp [((hpos t).2.1 j).ne']
            _ = -(∑ j, qStar j * colPayoff A (p t) j) + (∑ j, qStar j) * bilinearVal A (p t) (q t) := by
                  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
            _ = -(∑ j, qStar j * colPayoff A (p t) j) + bilinearVal A (p t) (q t) := by rw [hqS.2, one_mul]
        have hv1 : bilinearVal A pStar (q t) = vStar := by
          rw [bilinearVal_eq_col]
          calc ∑ j, q t j * colPayoff A pStar j = ∑ j, q t j * vStar :=
                  Finset.sum_congr rfl fun j _ => by rw [hATpS j]
            _ = (∑ j, q t j) * vStar := (Finset.sum_mul _ _ _).symm
            _ = vStar := by rw [(hpos t).2.2, one_mul]
        have hv2 : bilinearVal A (p t) qStar = vStar := by
          unfold bilinearVal
          calc ∑ i, p t i * rowPayoff A qStar i = ∑ i, p t i * vStar :=
                  Finset.sum_congr rfl fun i _ => by rw [hAqS i]
            _ = (∑ i, p t i) * vStar := (Finset.sum_mul _ _ _).symm
            _ = vStar := by rw [(hpos t).1.2, one_mul]
        linarith
      exact (h1.add h2).congr_deriv hzero
    have hconst : ∀ t, klDiv pStar (p t) + klDiv qStar (q t) =
        klDiv pStar (p 0) + klDiv qStar (q 0) :=
      fun t => is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
        (fun s => (hH_deriv s).deriv) t 0
    refine ⟨hH_deriv, hconst, fun hne t => ?_⟩
    rw [hconst t]
    have h1 := klDiv_nonneg_and_eq_zero_iff hpS (hpos 0).1
    have h2 := klDiv_nonneg_and_eq_zero_iff hqS (hpos 0).2
    rcases hne with hpne | hqne
    · have hpos1 : 0 < klDiv pStar (p 0) :=
        lt_of_le_of_ne h1.1 (fun hz => hpne (h1.2.mp hz.symm).symm)
      linarith [h2.1]
    · have hpos2 : 0 < klDiv qStar (q 0) :=
        lt_of_le_of_ne h2.1 (fun hz => hqne (h2.2.mp hz.symm).symm)
      linarith [h1.1]
  · -- (1b) Skew-symmetric single-player replicator conservation
    intro n A p pStar hskew hpS hApS hpos hdp
    have hH_deriv : ∀ t, HasDerivAt (fun s => klDiv pStar (p s)) 0 t := by
      intro t
      have h1 := hkl_deriv pStar p (fun i => symReplicatorRHS A (p t) i) t (hpos t).1 (hdp t)
      have hzero : -(∑ i, pStar i * (symReplicatorRHS A (p t) i / p t i)) = 0 := by
        have hval : ∑ i, pStar i * (symReplicatorRHS A (p t) i / p t i) = bilinearVal A pStar (p t) := by
          unfold symReplicatorRHS bilinearVal
          refine Finset.sum_congr rfl fun i _ => by field_simp [((hpos t).1 i).ne']
        have hskew_val : bilinearVal A pStar (p t) = -bilinearVal A (p t) pStar := by
          rw [bilinearVal_eq_col]
          unfold bilinearVal colPayoff rowPayoff
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hskew j i]; ring
        have hAp0 : bilinearVal A (p t) pStar = 0 := by
          unfold bilinearVal
          exact Finset.sum_eq_zero fun i _ => by rw [hApS i, mul_zero]
        linarith
      exact h1.congr_deriv hzero
    have hconst : ∀ t, klDiv pStar (p t) = klDiv pStar (p 0) :=
      fun t => is_const_of_deriv_eq_zero (fun s => (hH_deriv s).differentiableAt)
        (fun s => (hH_deriv s).deriv) t 0
    have hmass : ∀ t, HasDerivAt (fun s => ∑ i, p s i) 0 t := by
      intro t
      have hs := HasDerivAt.sum fun i _ => hdp t i
      have hz : ∑ i, symReplicatorRHS A (p t) i = 0 := by
        unfold symReplicatorRHS rowPayoff
        have hskew_sum : ∑ i, p t i * ∑ j, A i j * p t j = -(∑ i, p t i * ∑ j, A i j * p t j) := by
          calc ∑ i, p t i * ∑ j, A i j * p t j
              = ∑ i, ∑ j, p t i * A i j * p t j := by
                  refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j, ∑ i, p t i * A i j * p t j := Finset.sum_comm
            _ = ∑ j, ∑ i, -(p t j * A j i * p t i) := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                  rw [hskew j i]; ring
            _ = -(∑ j, ∑ i, p t j * A j i * p t i) := by
                  simp only [Finset.sum_neg_distrib]
            _ = -(∑ i, p t i * ∑ j, A i j * p t j) := by
                  congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      exact hs.congr_deriv hz
    exact ⟨hconst, hmass⟩
  · -- (2) Discrete bipartite MWU strict outward KL drift
    intro m n A p pStar q qStar vStar η hp hq hpS hqS hAqS hATpS
    dsimp only [gameMWU]
    have hp_sub := klDiv_mwuStep_sub hpS hp (fun i => -rowPayoff A q i) η
    have hq_sub := klDiv_mwuStep_sub hqS hq (colPayoff A p) η
    have hv1 : ∑ i, pStar i * (-rowPayoff A q i) = -vStar := by
      have : ∑ i, pStar i * rowPayoff A q i = vStar := by
        change bilinearVal A pStar q = vStar
        rw [bilinearVal_eq_col]
        calc ∑ j, q j * colPayoff A pStar j = ∑ j, q j * vStar :=
                Finset.sum_congr rfl fun j _ => by rw [hATpS j]
          _ = (∑ j, q j) * vStar := (Finset.sum_mul _ _ _).symm
          _ = vStar := by rw [hq.2, one_mul]
      calc ∑ i, pStar i * (-rowPayoff A q i) = -(∑ i, pStar i * rowPayoff A q i) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = -vStar := by rw [this]
    have hv2 : ∑ j, qStar j * colPayoff A p j = vStar := by
      rw [← bilinearVal_eq_col]
      unfold bilinearVal
      calc ∑ i, p i * rowPayoff A qStar i = ∑ i, p i * vStar :=
              Finset.sum_congr rfl fun i _ => by rw [hAqS i]
        _ = (∑ i, p i) * vStar := (Finset.sum_mul _ _ _).symm
        _ = vStar := by rw [hp.2, one_mul]
    have hZp_eq : mwuZ p (fun i => -rowPayoff A q i) η =
        Real.exp (η * bilinearVal A p q) *
        ∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q)) := by
      unfold mwuZ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show p i * Real.exp (-η * -rowPayoff A q i) = p i * Real.exp (η * rowPayoff A q i) by ring_nf]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hZq_eq : mwuZ q (colPayoff A p) η =
        Real.exp (-η * bilinearVal A p q) *
        ∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j)) := by
      unfold mwuZ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hsum1_pos : 0 < ∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q)) := by
      have hne : Nonempty (Fin m) := by
        by_contra h; rw [not_nonempty_iff] at h
        have := hp.2; simp [Finset.univ_eq_empty] at this
      obtain ⟨i₀⟩ := hne
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i).le (Real.exp_pos _).le)
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hp.1 i₀) (Real.exp_pos _)⟩
    have hsum2_pos : 0 < ∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j)) := by
      have hne : Nonempty (Fin n) := by
        by_contra h; rw [not_nonempty_iff] at h
        have := hq.2; simp [Finset.univ_eq_empty] at this
      obtain ⟨j₀⟩ := hne
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hq.1 j).le (Real.exp_pos _).le)
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hq.1 j₀) (Real.exp_pos _)⟩
    have hlog_eq : (klDiv pStar (mwuStep p (fun i => -rowPayoff A q i) η) +
        klDiv qStar (mwuStep q (colPayoff A p) η)) - (klDiv pStar p + klDiv qStar q) =
        Real.log (∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q))) +
        Real.log (∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j))) := by
      rw [show Real.log (mwuZ p (fun i => -rowPayoff A q i) η) =
          η * bilinearVal A p q + Real.log (∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q))) by
            rw [hZp_eq, Real.log_mul (Real.exp_pos _).ne' hsum1_pos.ne', Real.log_exp]] at hp_sub
      rw [show Real.log (mwuZ q (colPayoff A p) η) =
          -η * bilinearVal A p q + Real.log (∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j))) by
            rw [hZq_eq, Real.log_mul (Real.exp_pos _).ne' hsum2_pos.ne', Real.log_exp]] at hq_sub
      rw [hv1] at hp_sub
      rw [hv2] at hq_sub
      linarith
    have hmean1 : ∑ i, p i * (η * (rowPayoff A q i - bilinearVal A p q)) = 0 := by
      calc ∑ i, p i * (η * (rowPayoff A q i - bilinearVal A p q))
          = η * (bilinearVal A p q - (∑ i, p i) * bilinearVal A p q) := by
              rw [show bilinearVal A p q = ∑ i, p i * rowPayoff A q i from rfl,
                Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hp.2, one_mul, sub_self, mul_zero]
    have hmean2 : ∑ j, q j * (η * (bilinearVal A p q - colPayoff A p j)) = 0 := by
      calc ∑ j, q j * (η * (bilinearVal A p q - colPayoff A p j))
          = η * ((∑ j, q j) * bilinearVal A p q - bilinearVal A p q) := by
              rw [bilinearVal_eq_col, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hq.2, one_mul, sub_self, mul_zero]
    have hge1 : 1 ≤ ∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q)) := by
      calc 1 = ∑ i, p i * (1 + η * (rowPayoff A q i - bilinearVal A p q)) := by
              calc 1 = (∑ i, p i) + ∑ i, p i * (η * (rowPayoff A q i - bilinearVal A p q)) := by
                      rw [hp.2, hmean1, add_zero]
                _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (η * (rowPayoff A q i - bilinearVal A p q))]) (hp.1 i).le
    have hge2 : 1 ≤ ∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j)) := by
      calc 1 = ∑ j, q j * (1 + η * (bilinearVal A p q - colPayoff A p j)) := by
              calc 1 = (∑ j, q j) + ∑ j, q j * (η * (bilinearVal A p q - colPayoff A p j)) := by
                      rw [hq.2, hmean2, add_zero]
                _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (η * (bilinearVal A p q - colPayoff A p j))]) (hq.1 j).le
    refine ⟨hlog_eq, ?_, fun hη hne => ?_⟩
    · rw [hlog_eq]
      linarith [Real.log_nonneg hge1, Real.log_nonneg hge2]
    · rw [hlog_eq]
      rcases hne with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
      · have hlt : 1 < ∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q)) := by
          calc 1 = ∑ i, p i * (1 + η * (rowPayoff A q i - bilinearVal A p q)) := by
                  calc 1 = (∑ i, p i) + ∑ i, p i * (η * (rowPayoff A q i - bilinearVal A p q)) := by
                          rw [hp.2, hmean1, add_zero]
                    _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
            _ < _ := Finset.sum_lt_sum
                  (fun i _ => mul_le_mul_of_nonneg_left
                    (by linarith [Real.add_one_le_exp (η * (rowPayoff A q i - bilinearVal A p q))]) (hp.1 i).le)
                  ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left
                    (by linarith [Real.add_one_lt_exp (mul_ne_zero hη (sub_ne_zero.mpr hi₀))]) (hp.1 i₀)⟩
        linarith [Real.log_pos hlt, Real.log_nonneg hge2]
      · have hlt : 1 < ∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j)) := by
          calc 1 = ∑ j, q j * (1 + η * (bilinearVal A p q - colPayoff A p j)) := by
                  calc 1 = (∑ j, q j) + ∑ j, q j * (η * (bilinearVal A p q - colPayoff A p j)) := by
                          rw [hq.2, hmean2, add_zero]
                    _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
            _ < _ := Finset.sum_lt_sum
                  (fun j _ => mul_le_mul_of_nonneg_left
                    (by linarith [Real.add_one_le_exp (η * (bilinearVal A p q - colPayoff A p j))]) (hq.1 j).le)
                  ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left
                    (by linarith [Real.add_one_lt_exp (mul_ne_zero hη (sub_ne_zero.mpr (Ne.symm hj₀)))]) (hq.1 j₀)⟩
        linarith [Real.log_nonneg hge1, Real.log_pos hlt]
  · -- (3) Discrete bipartite Mirror-Prox / Extra-MWU global KL decrease
    intro m n A p pStar q qStar L η hA hη hp hq hpS hqS hNash1 hNash2
    dsimp only [mirrorProxMWU, gameMWU]
    let pMid := mwuStep p (fun i => -rowPayoff A q i) η
    let qMid := mwuStep q (colPayoff A p) η
    let pNxt := mwuStep p (fun i => -rowPayoff A qMid i) η
    let qNxt := mwuStep q (colPayoff A pMid) η
    have hpMid_pos := mwuStep_isPosSimplex hp (fun i => -rowPayoff A q i) η
    have hqMid_pos := mwuStep_isPosSimplex hq (colPayoff A p) η
    have hpNxt_pos := mwuStep_isPosSimplex hp (fun i => -rowPayoff A qMid i) η
    have hqNxt_pos := mwuStep_isPosSimplex hq (colPayoff A pMid) η
    -- 5-line Mirror-Prox Bregman identity for Player 1 & Player 2
    have hmp_id : ∀ {k : ℕ} {u x : Fin k → ℝ} (hu : IsSimplex u) (hx : IsPosSimplex x)
        (g gMid : Fin k → ℝ),
        let xMid := mwuStep x g η
        let xNxt := mwuStep x gMid η
        klDiv u xNxt - klDiv u x =
          η * (∑ i, (u i - xMid i) * gMid i) +
          η * (∑ i, (xMid i - xNxt i) * (gMid i - g i)) -
          klDiv xNxt xMid - klDiv xMid x := by
      intro k u x hu hx g gMid xMid xNxt
      have hxNxt_pos := mwuStep_isPosSimplex hx gMid η
      have h1 := mwu_three_point_identity hu hx gMid η
      have h2 := mwu_three_point_identity (isPosSimplex_isSimplex hxNxt_pos) hx g η
      have halg : (∑ i, (u i - xNxt i) * gMid i) =
          (∑ i, (u i - xMid i) * gMid i) +
          (∑ i, (xMid i - xNxt i) * (gMid i - g i)) -
          (∑ i, (xNxt i - xMid i) * g i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h1' : klDiv u xNxt - klDiv u x + klDiv xNxt x = η * ∑ i, (u i - xNxt i) * gMid i := h1
      have h2' : klDiv xNxt xMid - klDiv xNxt x + klDiv xMid x = η * ∑ i, (xNxt i - xMid i) * g i := h2
      rw [halg] at h1'
      linarith
    have hid1 := hmp_id hpS hp (fun i => -rowPayoff A q i) (fun i => -rowPayoff A qMid i)
    have hid2 := hmp_id hqS hq (colPayoff A p) (colPayoff A pMid)
    dsimp only at hid1 hid2
    -- Monotonicity at Nash `(p*, q*)`
    have hmon1 : ∑ i, (pStar i - pMid i) * (-rowPayoff A qMid i) =
        bilinearVal A pMid qMid - bilinearVal A pStar qMid := by
      unfold bilinearVal
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hmon2 : ∑ j, (qStar j - qMid j) * colPayoff A pMid j =
        bilinearVal A pMid qStar - bilinearVal A pMid qMid := by
      rw [bilinearVal_eq_col, bilinearVal_eq_col, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hmon_le : ∑ i, (pStar i - pMid i) * (-rowPayoff A qMid i) +
        ∑ j, (qStar j - qMid j) * colPayoff A pMid j ≤ 0 := by
      linarith [hNash1 pMid (isPosSimplex_isSimplex hpMid_pos),
        hNash2 qMid (isPosSimplex_isSimplex hqMid_pos)]
    -- `ℓ₁ → ℓ∞` Lipschitz bound
    have hlip1 : ∑ i, (pMid i - pNxt i) * (-rowPayoff A qMid i - -rowPayoff A q i) ≤
        L * l1Dist pNxt pMid * l1Dist qMid q := by
      calc ∑ i, (pMid i - pNxt i) * (-rowPayoff A qMid i - -rowPayoff A q i)
          ≤ ∑ i, |pMid i - pNxt i| * |rowPayoff A q i - rowPayoff A qMid i| := by
              refine Finset.sum_le_sum fun i _ => ?_
              have heq : -rowPayoff A qMid i - -rowPayoff A q i = rowPayoff A q i - rowPayoff A qMid i := by ring
              rw [heq]; exact le_abs_self _ |>.trans (by rw [abs_mul])
        _ ≤ ∑ i, |pMid i - pNxt i| * (L * l1Dist qMid q) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              unfold rowPayoff l1Dist
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              calc |∑ j, (A i j * q j - A i j * qMid j)|
                  ≤ ∑ j, |A i j * q j - A i j * qMid j| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j, |A i j| * |qMid j - q j| := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      have : A i j * q j - A i j * qMid j = -(A i j * (qMid j - q j)) := by ring
                      rw [this, abs_neg, abs_mul]
                _ ≤ ∑ j, L * |qMid j - q j| :=
                      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
        _ = L * l1Dist pNxt pMid * l1Dist qMid q := by
              rw [← Finset.sum_mul]
              have : ∑ i, |pMid i - pNxt i| = l1Dist pNxt pMid := by
                unfold l1Dist; exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
              rw [this]; ring
    have hlip2 : ∑ j, (qMid j - qNxt j) * (colPayoff A pMid j - colPayoff A p j) ≤
        L * l1Dist qNxt qMid * l1Dist pMid p := by
      calc ∑ j, (qMid j - qNxt j) * (colPayoff A pMid j - colPayoff A p j)
          ≤ ∑ j, |qMid j - qNxt j| * |colPayoff A pMid j - colPayoff A p j| := by
              refine Finset.sum_le_sum fun j _ => le_abs_self _ |>.trans (by rw [abs_mul])
        _ ≤ ∑ j, |qMid j - qNxt j| * (L * l1Dist pMid p) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              unfold colPayoff l1Dist
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              calc |∑ i, (A i j * pMid i - A i j * p i)|
                  ≤ ∑ i, |A i j * pMid i - A i j * p i| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ i, |A i j| * |pMid i - p i| := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      have : A i j * pMid i - A i j * p i = A i j * (pMid i - p i) := by ring
                      rw [this, abs_mul]
                _ ≤ ∑ i, L * |pMid i - p i| :=
                      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
        _ = L * l1Dist qNxt qMid * l1Dist pMid p := by
              rw [← Finset.sum_mul]
              have : ∑ j, |qMid j - qNxt j| = l1Dist qNxt qMid := by
                unfold l1Dist; exact Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
              rw [this]; ring
    have hp1 := finite_pinsker (isPosSimplex_isSimplex hpNxt_pos) hpMid_pos
    have hp2 := finite_pinsker (isPosSimplex_isSimplex hpMid_pos) hp
    have hq1 := finite_pinsker (isPosSimplex_isSimplex hqNxt_pos) hqMid_pos
    have hq2 := finite_pinsker (isPosSimplex_isSimplex hqMid_pos) hq
    have hamgm1 : l1Dist pNxt pMid * l1Dist qMid q ≤
        ((l1Dist pNxt pMid) ^ 2 + (l1Dist qMid q) ^ 2) / 2 := by
      nlinarith [sq_nonneg (l1Dist pNxt pMid - l1Dist qMid q)]
    have hamgm2 : l1Dist qNxt qMid * l1Dist pMid p ≤
        ((l1Dist qNxt qMid) ^ 2 + (l1Dist pMid p) ^ 2) / 2 := by
      nlinarith [sq_nonneg (l1Dist qNxt qMid - l1Dist pMid p)]
    have hηL_nn : 0 ≤ η * L := by
      have hL_nn : 0 ≤ L := by
        have hne_m : Nonempty (Fin m) := by
          by_contra h; rw [not_nonempty_iff] at h
          have := hp.2; simp [Finset.univ_eq_empty] at this
        have hne_n : Nonempty (Fin n) := by
          by_contra h; rw [not_nonempty_iff] at h
          have := hq.2; simp [Finset.univ_eq_empty] at this
        obtain ⟨i₀⟩ := hne_m; obtain ⟨j₀⟩ := hne_n
        exact (abs_nonneg (A i₀ j₀)).trans (hA i₀ j₀)
      exact mul_nonneg hη hL_nn
    have hηlip1 := mul_le_mul_of_nonneg_left hlip1 hη
    have hηlip2 := mul_le_mul_of_nonneg_left hlip2 hη
    have hmul_amgm1 := mul_le_mul_of_nonneg_left hamgm1 hηL_nn
    have hmul_amgm2 := mul_le_mul_of_nonneg_left hamgm2 hηL_nn
    nlinarith [hid1, hid2, hmon_le, hp1, hp2, hq1, hq2, hηlip1, hηlip2, hmul_amgm1, hmul_amgm2]

/-! ### 4. Complete Exact OMWU Phase Transition on `2×2` Matching Pennies -/

/-- Characteristic polynomial of linearized OMWU `z_{t+1} = (1 - 2iη) z_t + iη z_{t-1}`
on `2×2` Matching Pennies: `r² - (1 - 2iη) r - iη`. -/
def omwuCharPoly (η : ℝ) (r : ℂ) : ℂ :=
  r ^ 2 - (1 - 2 * Complex.I * (η : ℂ)) * r - Complex.I * (η : ℂ)

/-- **D40 Theorem 4 (Exact All-`η` Linearized OMWU Phase Transition on Matching Pennies)**:
Completing the square `(2r - 1 + 2iη)² = 1 - 4η²` reveals the exact 5-regime spectrum:
1. Underdamped `0 < η < 1/2`: `‖r‖² ∈ {(1 + √(1 - 4η²))/2, (1 - √(1 - 4η²))/2} ⊂ (0, 1)`.
2. Critically damped `η = 1/2`: unique double root `(1 - i)/2` with global minimum `‖r‖² = 1/2`.
3. Overdamped stable `1/2 < η < 1/√3`: `‖r‖² ∈ {2η² ± η√(4η² - 1)}` with max `< 1`.
4. Stability boundary `η = 1/√3`: root `r = 1/2 - i√3/2` satisfies `‖r‖² = 1` and `r⁶ = 1`.
5. Unstable `η > 1/√3`: root `r = 1/2 - i(η + √(4η² - 1)/2)` satisfies `‖r‖² = 2η² + η√(4η² - 1) > 1`.
Hence for all `η > 0`, linearized OMWU is Schur-stable **iff** `η < 1 / √3`! -/
theorem omwu_matching_pennies_phase_transition :
    (∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ r : ℂ, omwuCharPoly η r = 0 →
      Complex.normSq r = (1 + Real.sqrt (1 - 4 * η ^ 2)) / 2 ∨
      Complex.normSq r = (1 - Real.sqrt (1 - 4 * η ^ 2)) / 2) ∧
    (∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
    Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2 ∧
    (let rB : ℂ := ⟨1 / 2, -Real.sqrt 3 / 2⟩;
      omwuCharPoly (1 / Real.sqrt 3) rB = 0 ∧ Complex.normSq rB = 1 ∧ rB ^ 6 = 1) ∧
    (∀ η : ℝ, 0 < η →
      ((∀ r : ℂ, omwuCharPoly η r = 0 → Complex.normSq r < 1) ↔ η < 1 / Real.sqrt 3)) := by
  have hsq_id : ∀ (η : ℝ) (r : ℂ),
      4 * omwuCharPoly η r = (2 * r - 1 + 2 * Complex.I * (η : ℂ)) ^ 2 - (1 - 4 * (η : ℝ) ^ 2 : ℝ) := by
    intro η r
    unfold omwuCharPoly
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hunder : ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ r : ℂ, omwuCharPoly η r = 0 →
      Complex.normSq r = (1 + Real.sqrt (1 - 4 * η ^ 2)) / 2 ∨
      Complex.normSq r = (1 - Real.sqrt (1 - 4 * η ^ 2)) / 2 := by
    intro η hη0 hη1 r hr
    have hdisc : 0 < 1 - 4 * η ^ 2 := by nlinarith
    let w : ℝ := Real.sqrt (1 - 4 * η ^ 2)
    have hw2 : w ^ 2 = 1 - 4 * η ^ 2 := Real.sq_sqrt hdisc.le
    have hfac : (2 * r - 1 + 2 * Complex.I * (η : ℂ) - (w : ℂ)) *
        (2 * r - 1 + 2 * Complex.I * (η : ℂ) + (w : ℂ)) = 0 := by
      have h0 := hsq_id η r
      rw [hr, mul_zero] at h0
      have : ((w : ℂ) ^ 2 : ℂ) = ((1 - 4 * η ^ 2 : ℝ) : ℂ) := by exact_mod_cast hw2
      linear_combination -h0 - this
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      have hre : r.re = (1 + w) / 2 := by
        have := congrArg Complex.re h1
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re] at this
        linarith
      have him : r.im = -η := by
        have := congrArg Complex.im h1
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im] at this
        linarith
      rw [Complex.normSq_apply, hre, him]
      nlinarith [hw2]
    · right
      have hre : r.re = (1 - w) / 2 := by
        have := congrArg Complex.re h2
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re] at this
        linarith
      have him : r.im = -η := by
        have := congrArg Complex.im h2
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im] at this
        linarith
      rw [Complex.normSq_apply, hre, him]
      nlinarith [hw2]
  have hcrit : ∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩ := by
    intro r
    have h := hsq_id (1 / 2) r
    have hrhs : (1 - 4 * (1 / 2 : ℝ) ^ 2 : ℝ) = 0 := by norm_num
    rw [hrhs] at h
    push_cast at h
    constructor
    · intro hr
      rw [hr, mul_zero] at h
      have h0 : 2 * r - 1 + 2 * Complex.I * (1 / 2) = 0 := sq_eq_zero_iff.mp h.symm
      apply Complex.ext
      · have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.ofNat_re, Complex.ofNat_im, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.zero_re] at this
        linarith
      · have := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.ofNat_re, Complex.ofNat_im, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.zero_im] at this
        linarith
    · intro hr
      subst hr
      unfold omwuCharPoly
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> norm_num
  have hcrit_norm : Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2 := by
    rw [Complex.normSq_apply]; norm_num
  have hbdry : (let rB : ℂ := ⟨1 / 2, -Real.sqrt 3 / 2⟩;
      omwuCharPoly (1 / Real.sqrt 3) rB = 0 ∧ Complex.normSq rB = 1 ∧ rB ^ 6 = 1) := by
    dsimp only
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨?_, ?_, ?_⟩
    · unfold omwuCharPoly
      apply Complex.ext
      · simp [pow_two, Complex.mul_re, Complex.mul_im]
        field_simp [hs3_ne]; linarith [hs3]
      · simp [pow_two, Complex.mul_re, Complex.mul_im]
        field_simp [hs3_ne]; linarith [hs3]
    · rw [Complex.normSq_apply]; simp; nlinarith [hs3]
    · have h3 : (⟨1 / 2, -Real.sqrt 3 / 2⟩ : ℂ) ^ 3 = -1 := by
        apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> nlinarith [hs3]
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3]; norm_num
  refine ⟨hunder, hcrit, hcrit_norm, hbdry, ?_⟩
  intro η hη
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hall
    by_contra hge
    push_neg at hge
    have h4 : 0 < 4 * η ^ 2 - 1 := by
      have : 1 / 3 ≤ η ^ 2 := by
        have h1 : (1 / Real.sqrt 3) ^ 2 ≤ η ^ 2 := by nlinarith [div_pos one_pos hs3_pos]
        rw [div_pow, one_pow, hs3_sq] at h1; exact h1
      linarith
    let v : ℝ := Real.sqrt (4 * η ^ 2 - 1)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr h4
    have hv2 : v ^ 2 = 4 * η ^ 2 - 1 := Real.sq_sqrt h4.le
    let rBad : ℂ := ⟨1 / 2, -(η + v / 2)⟩
    have hroot : omwuCharPoly η rBad = 0 := by
      have h0 := hsq_id η rBad
      have hrhs : (2 * rBad - 1 + 2 * Complex.I * (η : ℂ)) ^ 2 - (1 - 4 * η ^ 2 : ℝ) = 0 := by
        have hval : 2 * rBad - 1 + 2 * Complex.I * (η : ℂ) = ⟨0, -v⟩ := by
          apply Complex.ext <;> simp [rBad] <;> ring
        rw [hval]
        apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith [hv2]
      rw [hrhs] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hlt := hall rBad hroot
    have hns : Complex.normSq rBad = 2 * η ^ 2 + η * v := by
      rw [Complex.normSq_apply]; simp [rBad]; nlinarith [hv2]
    have hη_sq_ge : 1 / 3 ≤ η ^ 2 := by
      have h1 : (1 / Real.sqrt 3) ^ 2 ≤ η ^ 2 := by nlinarith [div_pos one_pos hs3_pos]
      rw [div_pow, one_pow, hs3_sq] at h1; exact h1
    have hns_ge : 1 ≤ 2 * η ^ 2 + η * v := by
      by_cases hbig : 1 ≤ 2 * η ^ 2
      · nlinarith [mul_pos hη hv_pos]
      · have : (1 - 2 * η ^ 2) ^ 2 ≤ (η * v) ^ 2 := by nlinarith [hv2, hη_sq_ge]
        nlinarith [mul_pos hη hv_pos]
    linarith
  · intro hlt r hr
    by_cases h1 : η < 1 / 2
    · have hw_pos : 0 < Real.sqrt (1 - 4 * η ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hw_lt : Real.sqrt (1 - 4 * η ^ 2) < 1 := by
        rw [Real.sqrt_lt' one_pos]; nlinarith
      rcases hunder η hη h1 r hr with heq | heq <;> linarith
    by_cases h2 : η = 1 / 2
    · subst h2
      rw [(hcrit r).mp hr, hcrit_norm]; norm_num
    · have hgt : 1 / 2 < η := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      have h4 : 0 < 4 * η ^ 2 - 1 := by nlinarith
      let v : ℝ := Real.sqrt (4 * η ^ 2 - 1)
      have hv_pos : 0 < v := Real.sqrt_pos.mpr h4
      have hv2 : v ^ 2 = 4 * η ^ 2 - 1 := Real.sq_sqrt h4.le
      have hfac : (2 * r - 1 + 2 * Complex.I * (η : ℂ) - ⟨0, v⟩) *
          (2 * r - 1 + 2 * Complex.I * (η : ℂ) + ⟨0, v⟩) = 0 := by
        have h0 := hsq_id η r
        rw [hr, mul_zero] at h0
        have hvs : (⟨0, v⟩ : ℂ) ^ 2 = ((1 - 4 * η ^ 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith [hv2]
        linear_combination -h0 - hvs
      have hη_sq_lt : η ^ 2 < 1 / 3 := by
        have h1' : η ^ 2 < (1 / Real.sqrt 3) ^ 2 := by nlinarith
        rw [div_pow, one_pow, hs3_sq] at h1'; exact h1'
      rcases mul_eq_zero.mp hfac with hf1 | hf2
      · have hre : r.re = 1 / 2 := by
          have := congrArg Complex.re hf1
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re] at this
          linarith
        have him : r.im = -(η - v / 2) := by
          have := congrArg Complex.im hf1
          simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im] at this
          linarith
        rw [Complex.normSq_apply, hre, him]
        nlinarith [hv2, mul_pos hη hv_pos]
      · have hre : r.re = 1 / 2 := by
          have := congrArg Complex.re hf2
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re] at this
          linarith
        have him : r.im = -(η + v / 2) := by
          have := congrArg Complex.im hf2
          simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im] at this
          linarith
        rw [Complex.normSq_apply, hre, him]
        have : (η * v) ^ 2 < (1 - 2 * η ^ 2) ^ 2 := by nlinarith [hv2, hη_sq_lt]
        have hpos_rhs : 0 < 1 - 2 * η ^ 2 := by nlinarith [hη_sq_lt]
        nlinarith [hv2, mul_pos hη hv_pos]

/-! ### 5. Exact Concrete Witnesses (`D40`) -/

/-- `2×2` symmetric coordination potential game: `Φ(0,0) = 2, Φ(1,1) = 1, Φ(0,1) = Φ(1,0) = 0`. -/
def coordPot (s : ∀ _ : Fin 2, Fin 2) : ℝ :=
  if s 0 = 0 ∧ s 1 = 0 then 2 else if s 0 = 1 ∧ s 1 = 1 then 1 else 0

def coordU (_ : Fin 2) (s : ∀ _ : Fin 2, Fin 2) : ℝ := coordPot s

/-- `2×2` Matching Pennies matrix `A = [[1, -1], [-1, 1]]`. -/
def mpMat : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]

/-- `3×3` Rock-Paper-Scissors skew-symmetric payoff matrix. -/
def rpsMat : Matrix (Fin 3) (Fin 3) ℝ := ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]

/-- **D40 Theorem 5 (Concrete Witnesses)**:
1. `2×2` coordination game admits exact potential `coordPot`, pure Nash `(0, 0)` & `(1, 1)`,
   while Matching Pennies has no pure Nash.
2. `n = 2` Hedge regret with optimal `η*`: `T = 8 → ≤ 2 √(log 2)`, `T = 1 → ≤ √(½ log 2)`.
3. `3×3` Rock-Paper-Scissors replicator conserves `KL(1/3 ‖ p(t)) = -log 3 - (1/3) ∑ log p_i(t)`
   and product `p₀(t) p₁(t) p₂(t) = p₀(0) p₁(0) p₂(0)`.
4. `2×2` Matching Pennies at `p = (3/4, 1/4), q = (1/2, 1/2)`:
   - Discrete MWU at ANY `η > 0` strictly increases KL by `log((exp(-η/2) + exp(η/2)) / 2) > 0`.
   - Mirror-Prox MWU at `η = 1/2` strictly decreases KL (`KL(x* ‖ x') < KL(x* ‖ x)`).
   - Linearized OMWU at `η = 1/2` has unique double root `(1 - i)/2` with `‖r‖² = 1/2 < 1`. -/
theorem game_dynamics_d40_witness :
    (IsExactPotential coordU coordPot ∧
      IsPureNash coordU (fun _ => 0) ∧ IsPureNash coordU (fun _ => 1) ∧
      ∀ s, ¬ IsPureNash matchingPenniesU s) ∧
    (∀ (ℓ : ℕ → Fin 2 → ℝ) {u : Fin 2 → ℝ}, IsSimplex u →
      (∀ t < 8, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ (Real.sqrt (8 * Real.log 2 / 8)) 8 u ≤ 2 * Real.sqrt (Real.log 2)) ∧
    (∀ (p : ℝ → Fin 3 → ℝ), (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS rpsMat (p t) i) t) →
      ∀ t, -(1 / 3 : ℝ) * ∑ i, Real.log (p t i) = -(1 / 3 : ℝ) * ∑ i, Real.log (p 0 i) ∧
        p t 0 * p t 1 * p t 2 = p 0 0 * p 0 1 * p 0 2) ∧
    (let p0 : Fin 2 → ℝ := ![3 / 4, 1 / 4];
      let q0 : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      (∀ η : ℝ, 0 < η →
        let pq' := gameMWU mpMat η p0 q0;
        (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0) =
          Real.log ((Real.exp (-η / 2) + Real.exp (η / 2)) / 2) ∧
        0 < (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0)) ∧
      (let nxt := mirrorProxMWU mpMat (1 / 2) p0 q0;
        klDiv pStar nxt.1 + klDiv pStar nxt.2 < klDiv pStar p0 + klDiv pStar q0) ∧
      ((∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
        Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2)) := by
  have hpot := potential_game_lyapunov_and_pure_nash
  have hhedge := hedge_hoeffding_kl_regret_and_minimax
  have hrep := replicator_kl_conservation_and_mwu_vs_mirrorprox
  have homwu := omwu_matching_pennies_phase_transition
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ => rfl, ?_, ?_, hpot.2.2.2.2.1⟩
    · intro i s'
      fin_cases i <;> fin_cases s' <;> simp [coordU, coordPot, Function.update]
    · intro i s'
      fin_cases i <;> fin_cases s' <;> simp [coordU, coordPot, Function.update]
  · intro ℓ u hu hℓ
    have h := hhedge.2.2.1 (by norm_num : 2 ≤ 2) 8 (by norm_num) ℓ hu hℓ
    have hlog : Real.sqrt ((8 : ℝ) * Real.log (2 : ℝ) / 2) = 2 * Real.sqrt (Real.log 2) := by
      have h1 : (8 : ℝ) * Real.log 2 / 2 = 2 ^ 2 * Real.log 2 := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    simpa [hlog] using h
  · intro p hpos hdp t
    have hskew : ∀ i j : Fin 3, rpsMat j i = -rpsMat i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [rpsMat]
    have hApS : ∀ i : Fin 3, rowPayoff rpsMat (uniformDist 3) i = 0 := by
      intro i; fin_cases i <;> simp [rowPayoff, rpsMat, uniformDist, Fin.sum_univ_three] <;> ring
    have hkl := (hrep.2.1 rpsMat p (uniformDist 3) hskew
      (isPosSimplex_isSimplex (uniformDist_isPosSimplex (by norm_num))) hApS hpos hdp).1 t
    have hkl_eq : ∀ s : ℝ, klDiv (uniformDist 3) (p s) =
        -Real.log 3 - (1 / 3 : ℝ) * ∑ i, Real.log (p s i) := by
      intro s
      unfold klDiv uniformDist
      have h3 : ∀ i : Fin 3, (3 : ℝ)⁻¹ ≠ 0 := fun _ => by norm_num
      have hsum : ∑ i : Fin 3, (if (3 : ℝ)⁻¹ = 0 then (0 : ℝ) else (3 : ℝ)⁻¹ * Real.log ((3 : ℝ)⁻¹ / p s i)) =
          ∑ i : Fin 3, ((1 / 3 : ℝ) * (-Real.log 3 - Real.log (p s i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h3 i, ↓reduceIte]
        rw [Real.log_div (by norm_num) ((hpos s).1 i).ne', Real.log_inv]
        ring
      rw [hsum, Fin.sum_univ_three, Fin.sum_univ_three]; ring
    have hsumlog : -(1 / 3 : ℝ) * ∑ i, Real.log (p t i) = -(1 / 3 : ℝ) * ∑ i, Real.log (p 0 i) := by
      linarith [hkl, hkl_eq t, hkl_eq 0]
    have hprod_eq : Real.log (p t 0 * p t 1 * p t 2) = Real.log (p 0 0 * p 0 1 * p 0 2) := by
      have hp_t := (hpos t).1; have hp_0 := (hpos 0).1
      rw [Real.log_mul (mul_pos (hp_t 0) (hp_t 1)).ne' (hp_t 2).ne',
        Real.log_mul (hp_t 0).ne' (hp_t 1).ne',
        Real.log_mul (mul_pos (hp_0 0) (hp_0 1)).ne' (hp_0 2).ne',
        Real.log_mul (hp_0 0).ne' (hp_0 1).ne']
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsumlog
      linarith
    have hprod : p t 0 * p t 1 * p t 2 = p 0 0 * p 0 1 * p 0 2 := by
      have hp_t := (hpos t).1; have hp_0 := (hpos 0).1
      exact Real.log_injOn_pos
        (mul_pos (mul_pos (hp_t 0) (hp_t 1)) (hp_t 2))
        (mul_pos (mul_pos (hp_0 0) (hp_0 1)) (hp_0 2)) hprod_eq
    exact ⟨hsumlog, hprod⟩
  · dsimp only
    let p0 : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let q0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hp0 : IsPosSimplex p0 := ⟨fun i => by fin_cases i <;> norm_num [p0],
      by simp [p0, Fin.sum_univ_two]; norm_num⟩
    have hq0 : IsPosSimplex q0 := ⟨fun i => by fin_cases i <;> norm_num [q0],
      by simp [q0, Fin.sum_univ_two]; norm_num⟩
    have hpS : IsSimplex pStar := isPosSimplex_isSimplex hq0
    have hAq0 : ∀ i : Fin 2, rowPayoff mpMat q0 i = 0 := by
      intro i; fin_cases i <;> simp [rowPayoff, mpMat, q0, Fin.sum_univ_two] <;> norm_num
    have hATpS : ∀ j : Fin 2, colPayoff mpMat pStar j = 0 := by
      intro j; fin_cases j <;> simp [colPayoff, mpMat, pStar, Fin.sum_univ_two] <;> norm_num
    have hATp0 : colPayoff mpMat p0 0 = 1 / 2 ∧ colPayoff mpMat p0 1 = -1 / 2 := by
      constructor <;> simp [colPayoff, mpMat, p0, Fin.sum_univ_two] <;> norm_num
    have hval0 : bilinearVal mpMat p0 q0 = 0 := by
      simp [bilinearVal, hAq0]
    refine ⟨?_, ?_, homwu.2.1, homwu.2.2.1⟩
    · intro η hη
      have hdrift := hrep.2.2.1 mpMat p0 pStar q0 pStar 0 η hp0 hq0 hpS hpS hAq0 hATpS
      dsimp only at hdrift
      have hsum1 : ∑ i : Fin 2, p0 i * Real.exp (η * (rowPayoff mpMat q0 i - bilinearVal mpMat p0 q0)) = 1 := by
        simp [hAq0, hval0, hp0.2]
      have hsum2 : ∑ j : Fin 2, q0 j * Real.exp (η * (bilinearVal mpMat p0 q0 - colPayoff mpMat p0 j)) =
          (Real.exp (-η / 2) + Real.exp (η / 2)) / 2 := by
        rw [Fin.sum_univ_two, hval0, hATp0.1, hATp0.2]
        simp only [q0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring_nf
      refine ⟨by rw [hdrift.1, hsum1, Real.log_one, zero_add, hsum2],
        hdrift.2.2 hη.ne' (Or.inr ⟨0, by rw [hATp0.1, hval0]; norm_num⟩)⟩
    · have hA_bd : ∀ i j : Fin 2, |mpMat i j| ≤ 1 := by
        intro i j; fin_cases i <;> fin_cases j <;> norm_num [mpMat]
      have hN1 : ∀ p', IsSimplex p' → bilinearVal mpMat p' pStar ≤ bilinearVal mpMat pStar pStar := by
        intro p' _
        have h1 : bilinearVal mpMat p' pStar = 0 := by simp [bilinearVal, hAq0]
        have h2 : bilinearVal mpMat pStar pStar = 0 := by simp [bilinearVal, hAq0]
        linarith
      have hN2 : ∀ q', IsSimplex q' → bilinearVal mpMat pStar pStar ≤ bilinearVal mpMat pStar q' := by
        intro q' _
        rw [bilinearVal_eq_col mpMat pStar q', bilinearVal_eq_col mpMat pStar pStar]
        simp [hATpS]
      have hmp := hrep.2.2.2 mpMat p0 pStar q0 pStar 1 (1 / 2) hA_bd (by norm_num)
        hp0 hq0 hpS hpS hN1 hN2
      dsimp only at hmp
      have hqMid_pos : 0 < l1Dist (gameMWU mpMat (1 / 2) p0 q0).2 q0 := by
        have hneq : (gameMWU mpMat (1 / 2) p0 q0).2 0 ≠ q0 0 := by
          dsimp only [gameMWU, mwuStep, mwuZ]
          rw [Fin.sum_univ_two, hATp0.1, hATp0.2]
          simp only [q0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hlt : Real.exp (-(1 / 2 : ℝ) * (1 / 2)) < Real.exp (-(1 / 2 : ℝ) * (-1 / 2)) :=
            Real.exp_lt_exp.mpr (by norm_num)
          have hposZ : 0 < (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 / 2)) +
              (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (-1 / 2)) := by positivity
          intro heq
          have : (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 / 2)) =
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 / 2)) +
              (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (-1 / 2))) := (div_eq_iff hposZ.ne').mp heq
          linarith
        have hpos0 : 0 < |(gameMWU mpMat (1 / 2) p0 q0).2 0 - q0 0| :=
          abs_pos.mpr (sub_ne_zero.mpr hneq)
        unfold l1Dist
        rw [Fin.sum_univ_two]
        linarith [abs_nonneg ((gameMWU mpMat (1 / 2) p0 q0).2 1 - q0 1)]
      have hsq_pos : 0 < (l1Dist (gameMWU mpMat (1 / 2) p0 q0).2 q0) ^ 2 := by positivity
      nlinarith [sq_nonneg (l1Dist (gameMWU mpMat (1 / 2) p0 q0).1 p0),
        sq_nonneg (l1Dist (mirrorProxMWU mpMat (1 / 2) p0 q0).1 (gameMWU mpMat (1 / 2) p0 q0).1),
        sq_nonneg (l1Dist (mirrorProxMWU mpMat (1 / 2) p0 q0).2 (gameMWU mpMat (1 / 2) p0 q0).2)]

end TheoryLab.NNSubRiemannian.D40
