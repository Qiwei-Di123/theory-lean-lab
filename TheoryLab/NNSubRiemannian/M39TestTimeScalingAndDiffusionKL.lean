import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# M39 (`M-9` | Level-2 Frontier: Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws):
# Best-of-`N` vs. Verifier Tree Search Scaling, CoT Error vs. Self-Correction Phase Transition,
# Imperfect-Verifier Goodhart Collapse & Discrete-Time Markov / DDPM Diffusion KL Contraction

First module in the Level-2 Test-Time Scaling, Reasoning Search & Generative Sample-Quality frontier (`M-9`).
We prove five core theorems with zero `sorry` and zero custom axioms:

1. **`bestOfN_vs_prm_tree_search_scaling`**:
   - Flat oracle Best-of-`N` over horizon `H ≥ 1` with per-step accuracy `p ∈ (0, 1)` succeeds with
     probability `bonSuccess p H N = 1 - (1 - p^H)^N` and step compute `N * H`.
   - Necessary exponential lower bound: `bonSuccess p H N ≥ 1 - η → N ≥ (1 - η) * p^{-H}`
     (and sharp log bound `N ≥ (1 - p^H) * p^{-H} * log (1 / η)`).
   - Sufficient bound: `N ≥ p^{-H} * log (1 / η) → bonSuccess p H N ≥ 1 - η`.
   - Oracle step-level verifier / PRM branching search (`B` candidates/step) achieves
     `prmSuccess p H B = (1 - (1 - p)^B)^H` with quasi-linear sufficient compute:
     `B ≥ (1 / p) * log (H / η) → prmSuccess p H B ≥ 1 - η` (step budget `B * H = O((H/p) log(H/η))`).
   - Exact pointwise combinatorial dominance `prmSuccess p H B ≥ bonSuccess p H B` for all
     `p ∈ [0, 1], H, B` (strict for `0 < p < 1, H ≥ 2, B ≥ 2`), proved by summing over `Fin H × Fin B → Bool`.
   - Noisy PRM (TPR `1 - δ`, FPR `ε`): exact horizon success
     `noisyPrmSuccess p δ ε H B = ((1 - (1 - sPass)^B) * qStep)^H`, monotone ceiling `qStep^H < 1`
     when `ε > 0`, impossibility to reach `1 - η` if `qStep^H ≤ 1 - η`, and polynomial-compute
     attainment if `qStep^H > 1 - η`!

2. **`cot_error_vs_self_correction_phase_transition`**:
   - 2-state Markov reasoning chain `p_{t+1} = (1 - α) p_t + β (1 - p_t)`.
   - Exact closed form `p_t = β/(α+β) + (1 - α - β)^t (p₀ - β/(α+β))` for all `α + β ≠ 0`.
   - Strict geometric convergence `p_t → β / (α + β)` whenever `α, β ∈ (0, 1)`.
   - Monotone side-preservation (`α + β ≤ 1`) vs alternating oscillation (`α + β > 1`).
   - Sharp asymptotic majority phase transition: `β / (α + β) > 1/2 ↔ β > α` (and `< 1/2 ↔ β < α`,
     `= 1/2 ↔ β = α`), yielding eventual `p_t > 1/2` for `β > α` and `p_t < 1/2` for `β < α`.
   - Uncorrectable contrast (`β = 0, 0 < α < 1`): exact decay `p_t = (1 - α)^t p₀ → 0`, strictly
     below any `β > 0` trajectory for all `t ≥ 1`.

3. **`imperfect_verifier_best_of_n_goodhart_ceiling`**:
   - Binary noisy verifier (`q ∈ (0, 1)`, false-negative `δ ∈ [0, 1)`, false-positive `ε ∈ (0, 1)`):
     exact conditional precision `P(correct | pass) = q(1-δ)/(q(1-δ)+(1-q)ε) < 1` independent of `N`,
     exact unconditional Best-of-`N` curve `pBoNNoisy(N) = precPass - sFail^N (precPass - precFail)`
     starting at `q` for `N = 1` and converging to `precPass < 1`.
   - Exact strict monotonicity dichotomy: strictly increases toward `precPass` iff `1 - δ > ε`,
     constant at `q` iff `1 - δ = ε`, and **strictly degrades below random sampling `q`** iff `1 - δ < ε`.
   - 3-type Goodhart proxy-reward Best-of-`N` (`ε` hacked wrong score 2, `q` genuine correct score 1,
     `1 - q - ε` low wrong score 0): exact curve `pBoNHack N = (1 - ε)^N - (1 - q - ε)^N`, initial
     gain at `N = 2` iff `q + 2ε < 1`, sharp unimodal rise-then-fall threshold
     `((1 - ε)/(1 - q - ε))^N < (q + ε)/ε`, eventual drop strictly below baseline `q`, and
     total Goodhart collapse `pBoNHack N → 0` as `N → ∞` (contrasted with `ε = 0 → 1`).

4. **`discrete_markov_diffusion_kl_contraction`**:
   - General finite-state `klDiv p q = ∑ x, klTerm (p x) (q x)` with `klTerm 0 b = 0`: Gibbs inequality
     `klDiv p q ≥ 0` (`= 0 ↔ p = q`), exact joint convexity of `klTerm`, Markov kernel monotonicity
     `klDiv (markovStep K p) (markovStep K q) ≤ klDiv p q` (handling boundary zeros `K x y = 0`).
   - Doeblin minorization (`∀ x y, K x y ≥ α ν y`, `0 < α < 1`, `ν` probability distribution):
     strict 1-step contraction `klDiv (markovStep K p) (markovStep K q) ≤ (1 - α) * klDiv p q`,
     iterated `T`-step contraction `≤ (1 - α)^T * klDiv p q → 0`.
   - Exact 1D Gaussian variance-preserving DDPM forward noising step (`μ' = √(1 - β) μ`,
     `v' = (1 - β) v + β`, `0 < β < 1`, `v > 0`): exact contraction
     `gaussKL μ' v' ≤ (1 - β) * gaussKL μ v` and `T`-step decay `≤ (1 - β)^T * gaussKL μ₀ v₀ → 0`.

5. **`test_time_scaling_m39_witness`**:
   - Concrete numerical separations: `p = 1/2, H = 6` (`N ≥ 48`, `C_BoN ≥ 288` vs PRM `B = 7`, `C_PRM = 42`,
     success `> 3/4`), equal-budget `p = 1/2, H = 2, B = 2` (`9/16 > 7/16`), CoT `α = 1/10, β = 1/5`
     (`2/3` vs `(9/10)^10 < 2/3`), binary noisy verifier (`9/11` vs `2/5 < 1/2`), 3-type Goodhart
     (`q = 1/2, ε = 1/10`: `1/2 → 65/100 → (9/10)^10 - (4/10)^10 < 1/2`), 2-state Markov diffusion
     (`α = 1/2`, `(1/2)^T`), and DDPM (`β = 1/4`, `(3/4)^T`).
-/

namespace TheoryLab.NNSubRiemannian.M39

open Filter Topology

/-! ### Auxiliary elementary inequalities -/

lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc 1 - ((n : ℝ) + 1) * x
        ≤ (1 - (n : ℝ) * x) * (1 - x) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
      _ ≤ (1 - x) ^ n * (1 - x) := by
          apply mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - x) ^ (n + 1) := by ring

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have := Real.add_one_le_exp (-x)
  linarith

lemma one_sub_ge_exp_neg_div {x : ℝ} (hx1 : x < 1) :
    Real.exp (-x / (1 - x)) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hsimp : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp
    ring
  rw [hsimp] at hlog
  have hneg : -x / (1 - x) ≤ Real.log (1 - x) := by
    rw [neg_div]
    linarith
  calc Real.exp (-x / (1 - x))
      ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr hneg
    _ = 1 - x := Real.exp_log hpos

/-! ### Part 1: Best-of-`N` vs. Verifier-Guided Branching Tree Search (PRM) -/

def bonSuccess (p : ℝ) (H N : ℕ) : ℝ := 1 - (1 - p ^ H) ^ N

def prmSuccess (p : ℝ) (H B : ℕ) : ℝ := (1 - (1 - p) ^ B) ^ H

def prmStepPass (p δ ε : ℝ) : ℝ := p * (1 - δ) + (1 - p) * ε

noncomputable def verifierPrecision (q δ ε : ℝ) : ℝ := q * (1 - δ) / (q * (1 - δ) + (1 - q) * ε)

noncomputable def noisyPrmSuccess (p δ ε : ℝ) (H B : ℕ) : ℝ :=
  ((1 - (1 - prmStepPass p δ ε) ^ B) * verifierPrecision p δ ε) ^ H

/-- Bernoulli matrix weight for an `H × B` i.i.d. Bernoulli(`p`) grid. -/
private def gridWeight (p : ℝ) (H B : ℕ) (X : Fin H → Fin B → Bool) : ℝ :=
  ∏ t : Fin H, ∏ b : Fin B, if X t b then p else 1 - p

private lemma row_sum_weight (p : ℝ) (B : ℕ) :
    ∑ row : Fin B → Bool, ∏ b : Fin B, (if row b then p else 1 - p) = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin B) (v : Bool) => if v then p else 1 - p)
  rw [← h]
  simp

private lemma row_sum_any_true (p : ℝ) (B : ℕ) :
    ∑ row : Fin B → Bool, (if ∃ b : Fin B, row b = true then (1 : ℝ) else 0) *
      (∏ b : Fin B, if row b then p else 1 - p) = 1 - (1 - p) ^ B := by
  have htotal : ∑ row : Fin B → Bool, ∏ b : Fin B, (if row b then p else 1 - p) = 1 :=
    row_sum_weight p B
  have hsplit : ∑ row : Fin B → Bool, ∏ b : Fin B, (if row b then p else 1 - p) =
      (∑ row : Fin B → Bool, (if ∃ b : Fin B, row b = true then (1 : ℝ) else 0) *
        (∏ b : Fin B, if row b then p else 1 - p)) +
      (∑ row : Fin B → Bool, (if ∀ b : Fin B, row b = false then (1 : ℝ) else 0) *
        (∏ b : Fin B, if row b then p else 1 - p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun row _ => ?_
    by_cases h : ∃ b : Fin B, row b = true
    · have hnf : ¬ ∀ b : Fin B, row b = false := by
        rcases h with ⟨b, hb⟩
        intro hf
        have := hf b
        simp [hb] at this
      simp [h, hnf]
    · have hf : ∀ b : Fin B, row b = false := by
        intro b
        cases hb : row b
        · rfl
        · exact False.elim (h ⟨b, hb⟩)
      simp [h, hf]
  have hallfalse : ∑ row : Fin B → Bool,
      (if ∀ b : Fin B, row b = false then (1 : ℝ) else 0) *
        (∏ b : Fin B, if row b then p else 1 - p) = (1 - p) ^ B := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro row _ hne
      have hnf : ¬ ∀ b : Fin B, row b = false := by
        intro hf
        apply hne
        ext b
        exact hf b
      simp [hnf]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  linarith

private lemma sum_grid_prm (p : ℝ) (H B : ℕ) :
    ∑ X : Fin H → Fin B → Bool,
      (if ∀ t : Fin H, ∃ b : Fin B, X t b = true then (1 : ℝ) else 0) * gridWeight p H B X =
    prmSuccess p H B := by
  have hfactor : ∀ X : Fin H → Fin B → Bool,
      (if ∀ t : Fin H, ∃ b : Fin B, X t b = true then (1 : ℝ) else 0) * gridWeight p H B X =
      ∏ t : Fin H, ((if ∃ b : Fin B, X t b = true then (1 : ℝ) else 0) *
        ∏ b : Fin B, if X t b then p else 1 - p) := by
    intro X
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ t : Fin H, ∃ b : Fin B, X t b = true
    · simp [h]
    · simp only [h, ↓reduceIte]
      push_neg at h
      rcases h with ⟨t₀, ht₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      have hn : ¬ ∃ b : Fin B, X t₀ b = true := by
        intro ⟨b, hb⟩
        exact ht₀ b hb
      simp [hn]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (_ : Fin H) (row : Fin B → Bool) =>
    (if ∃ b : Fin B, row b = true then (1 : ℝ) else 0) *
      ∏ b : Fin B, if row b then p else 1 - p)]
  simp_rw [row_sum_any_true]
  simp [prmSuccess]

private lemma sum_grid_bon (p : ℝ) (H B : ℕ) :
    ∑ X : Fin H → Fin B → Bool,
      (if ∃ b : Fin B, ∀ t : Fin H, X t b = true then (1 : ℝ) else 0) * gridWeight p H B X =
    bonSuccess p H B := by
  have htotal : ∑ X : Fin H → Fin B → Bool, gridWeight p H B X = 1 := by
    unfold gridWeight
    rw [← Fintype.prod_sum (fun (_ : Fin H) (row : Fin B → Bool) =>
      ∏ b : Fin B, if row b then p else 1 - p)]
    simp_rw [row_sum_weight]
    simp
  have hsplit : ∑ X : Fin H → Fin B → Bool, gridWeight p H B X =
      (∑ X : Fin H → Fin B → Bool,
        (if ∃ b : Fin B, ∀ t : Fin H, X t b = true then (1 : ℝ) else 0) * gridWeight p H B X) +
      (∑ X : Fin H → Fin B → Bool,
        (if ∀ b : Fin B, ∃ t : Fin H, X t b = false then (1 : ℝ) else 0) * gridWeight p H B X) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases h : ∃ b : Fin B, ∀ t : Fin H, X t b = true
    · have hnf : ¬ ∀ b : Fin B, ∃ t : Fin H, X t b = false := by
        rcases h with ⟨b, hb⟩
        intro hf
        rcases hf b with ⟨t, ht⟩
        have := hb t
        simp [ht] at this
      simp [h, hnf]
    · have hf : ∀ b : Fin B, ∃ t : Fin H, X t b = false := by
        intro b
        by_contra hb
        push_neg at hb
        apply h
        refine ⟨b, fun t => ?_⟩
        cases htb : X t b
        · exact False.elim (hb t htb)
        · rfl
      simp [h, hf]
  let boolNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let e : (Fin H → Fin B → Bool) ≃ (Fin B → Fin H → Bool) :=
    (Equiv.piComm _).trans (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => boolNot)
  have hcomp : ∑ X : Fin H → Fin B → Bool,
      (if ∀ b : Fin B, ∃ t : Fin H, X t b = false then (1 : ℝ) else 0) * gridWeight p H B X =
      (1 - p ^ H) ^ B := by
    have hswap := Equiv.sum_comp e.symm (fun X =>
      (if ∀ b : Fin B, ∃ t : Fin H, X t b = false then (1 : ℝ) else 0) * gridWeight p H B X)
    rw [← hswap]
    have heq_term : ∀ Y : Fin B → Fin H → Bool,
        (if ∀ b : Fin B, ∃ t : Fin H, e.symm Y t b = false then (1 : ℝ) else 0) *
          gridWeight p H B (e.symm Y) =
        (if ∀ b : Fin B, ∃ t : Fin H, Y b t = true then (1 : ℝ) else 0) *
          gridWeight (1 - p) B H Y := by
      intro Y
      have he_symm : ∀ (b : Fin B) (t : Fin H), e.symm Y t b = !(Y b t) := fun b t => by
        simp [e, boolNot, Equiv.piComm]
      have hpred : (∀ b : Fin B, ∃ t : Fin H, e.symm Y t b = false) ↔
          (∀ b : Fin B, ∃ t : Fin H, Y b t = true) := by
        refine forall_congr' fun b => exists_congr fun t => ?_
        rw [he_symm b t]
        cases Y b t <;> simp
      have hw : gridWeight p H B (e.symm Y) = gridWeight (1 - p) B H Y := by
        unfold gridWeight
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun t _ => ?_
        rw [he_symm b t]
        cases Y b t <;> simp
      simp [hpred, hw]
    simp_rw [heq_term]
    rw [sum_grid_prm (1 - p) B H]
    simp [prmSuccess, sub_sub_cancel]
  unfold bonSuccess
  linarith [htotal, hsplit, hcomp]

theorem bestOfN_vs_prm_tree_search_scaling
    (p η δ ε : ℝ) (H : ℕ)
    (hp0 : 0 < p) (hp1 : p < 1) (hH : 1 ≤ H) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    -- (a) Flat oracle Best-of-N exponential lower bound (necessary N) & log-factor lower bound
    (∀ N : ℕ, 1 - η ≤ bonSuccess p H N → (1 - η) * (p ^ H)⁻¹ ≤ (N : ℝ)) ∧
    (∀ N : ℕ, 1 - η ≤ bonSuccess p H N →
      (1 - p ^ H) * (p ^ H)⁻¹ * Real.log (η⁻¹) ≤ (N : ℝ)) ∧
    -- (b) Flat oracle Best-of-N sufficient N
    (∀ N : ℕ, (p ^ H)⁻¹ * Real.log (η⁻¹) ≤ (N : ℝ) → 1 - η ≤ bonSuccess p H N) ∧
    -- (c) Oracle PRM quasi-linear sufficient branching B (step budget B * H = O((H/p) log(H/η)))
    (∀ B : ℕ, p⁻¹ * Real.log ((H : ℝ) / η) ≤ (B : ℝ) → 1 - η ≤ prmSuccess p H B) ∧
    -- (d) Exact equal-budget dominance: PRM ≥ BoN always, strict for H ≥ 2, B ≥ 2
    (∀ B : ℕ, bonSuccess p H B ≤ prmSuccess p H B) ∧
    (∀ B : ℕ, 2 ≤ H → 2 ≤ B → bonSuccess p H B < prmSuccess p H B) ∧
    -- (e) Noisy PRM exact horizon ceiling & phase transition at qStep^H vs 1 - η
    (0 < prmStepPass p δ ε ∧ prmStepPass p δ ε < 1) ∧
    (0 < verifierPrecision p δ ε ∧ verifierPrecision p δ ε ≤ 1) ∧
    (0 < ε → verifierPrecision p δ ε < 1) ∧
    (∀ B : ℕ, noisyPrmSuccess p δ ε H B < (verifierPrecision p δ ε) ^ H) ∧
    Tendsto (fun B : ℕ => noisyPrmSuccess p δ ε H B) atTop (nhds ((verifierPrecision p δ ε) ^ H)) ∧
    ((verifierPrecision p δ ε) ^ H ≤ 1 - η → ∀ B : ℕ, noisyPrmSuccess p δ ε H B < 1 - η) ∧
    (1 - η < (verifierPrecision p δ ε) ^ H →
      ∀ B : ℕ, (prmStepPass p δ ε)⁻¹ * Real.log ((H : ℝ) / (1 - (1 - η) / (verifierPrecision p δ ε) ^ H)) ≤ (B : ℝ) →
        1 - η ≤ noisyPrmSuccess p δ ε H B) := by
  have hpH_pos : 0 < p ^ H := pow_pos hp0 H
  have hpH_lt1 : p ^ H < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have h1mpH_pos : 0 < 1 - p ^ H := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hq_num_pos : 0 < p * (1 - δ) := mul_pos hp0 (by linarith)
  have hfp_nonneg : 0 ≤ (1 - p) * ε := mul_nonneg (by linarith) hε0
  have hpass_pos : 0 < prmStepPass p δ ε := by unfold prmStepPass; linarith
  have hpass_lt1 : prmStepPass p δ ε < 1 := by
    unfold prmStepPass
    have h1 : p * (1 - δ) ≤ p := by nlinarith
    have h2 : (1 - p) * ε < 1 - p := by nlinarith
    linarith
  have hprec_pos : 0 < verifierPrecision p δ ε := div_pos hq_num_pos hpass_pos
  have hprec_le1 : verifierPrecision p δ ε ≤ 1 := by
    change p * (1 - δ) / prmStepPass p δ ε ≤ 1
    rw [div_le_one hpass_pos]
    unfold prmStepPass
    linarith
  have hprec_lt1 : 0 < ε → verifierPrecision p δ ε < 1 := fun hεp => by
    change p * (1 - δ) / prmStepPass p δ ε < 1
    rw [div_lt_one hpass_pos]
    unfold prmStepPass
    have : 0 < (1 - p) * ε := mul_pos h1mp_pos hεp
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨hpass_pos, hpass_lt1⟩, ⟨hprec_pos, hprec_le1⟩, hprec_lt1, ?_, ?_, ?_, ?_⟩
  · -- (a1) Bernoulli lower bound
    intro N hN
    unfold bonSuccess at hN
    have hbern := one_sub_pow_ge_one_sub_mul hpH_pos.le hpH_lt1.le N
    have hmul : 1 - η ≤ (N : ℝ) * p ^ H := by linarith
    have := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpH_pos.le)
    field_simp [hpH_pos.ne'] at this ⊢
    linarith
  · -- (a2) Log lower bound via 1 - x ≥ exp(-x/(1-x))
    intro N hN
    unfold bonSuccess at hN
    have hpow_le : (1 - p ^ H) ^ N ≤ η := by linarith
    have hexp_le : Real.exp (-((N : ℝ) * p ^ H) / (1 - p ^ H)) ≤ η := by
      have h1 := one_sub_ge_exp_neg_div hpH_lt1
      have h2 : (Real.exp (-(p ^ H) / (1 - p ^ H))) ^ N ≤ (1 - p ^ H) ^ N :=
        pow_le_pow_left₀ (Real.exp_pos _).le h1 N
      rw [← Real.exp_nat_mul] at h2
      have harg : (N : ℝ) * (-(p ^ H) / (1 - p ^ H)) = -((N : ℝ) * p ^ H) / (1 - p ^ H) := by ring
      rw [harg] at h2
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    rw [Real.log_inv]
    have h1 : (N : ℝ) * p ^ H / (1 - p ^ H) ≥ -Real.log η := by
      rw [neg_div] at hlog
      linarith
    have h2 : (1 - p ^ H) * (-Real.log η) ≤ (N : ℝ) * p ^ H := by
      have := (le_div_iff₀ h1mpH_pos).mp h1
      linarith
    have h3 : (1 - p ^ H) * (p ^ H)⁻¹ * (-Real.log η) = ((1 - p ^ H) * (-Real.log η)) / p ^ H := by ring
    rw [h3]
    exact (div_le_iff₀ hpH_pos).mpr h2
  · -- (b) Sufficient Best-of-N
    intro N hN
    unfold bonSuccess
    have h1 : Real.log (η⁻¹) ≤ (N : ℝ) * p ^ H := by
      have h := mul_le_mul_of_nonneg_right hN hpH_pos.le
      have hc : (p ^ H)⁻¹ * Real.log (η⁻¹) * p ^ H = Real.log (η⁻¹) := by field_simp
      linarith
    have h2 : (1 - p ^ H) ^ N ≤ Real.exp (-((N : ℝ) * p ^ H)) := by
      have := pow_le_pow_left₀ h1mpH_pos.le (one_sub_le_exp_neg (p ^ H)) N
      rw [← Real.exp_nat_mul] at this
      have heq : (N : ℝ) * -(p ^ H) = -((N : ℝ) * p ^ H) := by ring
      rwa [heq] at this
    have h3 : Real.exp (-((N : ℝ) * p ^ H)) ≤ η := by
      rw [Real.log_inv] at h1
      have hneg : -((N : ℝ) * p ^ H) ≤ Real.log η := by linarith
      calc Real.exp (-((N : ℝ) * p ^ H))
          ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr hneg
        _ = η := Real.exp_log hη0
    linarith
  · -- (c) Sufficient oracle PRM branching B
    intro B hB
    unfold prmSuccess
    have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have h1 : Real.log ((H : ℝ) / η) ≤ (B : ℝ) * p := by
      have h := mul_le_mul_of_nonneg_right hB hp0.le
      have hc : p⁻¹ * Real.log ((H : ℝ) / η) * p = Real.log ((H : ℝ) / η) := by field_simp
      linarith
    have h2 : (1 - p) ^ B ≤ η / (H : ℝ) := by
      have hle_exp : (1 - p) ^ B ≤ Real.exp (-((B : ℝ) * p)) := by
        have := pow_le_pow_left₀ h1mp_pos.le (one_sub_le_exp_neg p) B
        rw [← Real.exp_nat_mul] at this
        have heq : (B : ℝ) * -p = -((B : ℝ) * p) := by ring
        rwa [heq] at this
      have hneg : -((B : ℝ) * p) ≤ Real.log (η / (H : ℝ)) := by
        have hinv : Real.log ((H : ℝ) / η) = -Real.log (η / (H : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      calc (1 - p) ^ B
          ≤ Real.exp (-((B : ℝ) * p)) := hle_exp
        _ ≤ Real.exp (Real.log (η / (H : ℝ))) := Real.exp_le_exp.mpr hneg
        _ = η / (H : ℝ) := Real.exp_log (div_pos hη0 hHpos)
    have hx0 : 0 ≤ (1 - p) ^ B := pow_nonneg h1mp_pos.le B
    have hx1 : (1 - p) ^ B ≤ 1 := pow_le_one₀ h1mp_pos.le (by linarith)
    have hbern := one_sub_pow_ge_one_sub_mul hx0 hx1 H
    have hHmul : (H : ℝ) * (1 - p) ^ B ≤ η := by
      have := mul_le_mul_of_nonneg_left h2 hHpos.le
      field_simp [hHpos.ne'] at this
      linarith
    linarith
  · -- (d1) Equal-budget dominance: PRM ≥ BoN
    intro B
    rw [← sum_grid_bon p H B, ← sum_grid_prm p H B]
    refine Finset.sum_le_sum fun X _ => ?_
    have hw : 0 ≤ gridWeight p H B X :=
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
    refine mul_le_mul_of_nonneg_right ?_ hw
    by_cases h : ∃ b : Fin B, ∀ t : Fin H, X t b = true
    · have h' : ∀ t : Fin H, ∃ b : Fin B, X t b = true := by
        rcases h with ⟨b, hb⟩
        exact fun t => ⟨b, hb t⟩
      simp [h, h']
    · simp only [h, ↓reduceIte]
      split_ifs <;> norm_num
  · -- (d2) Strict equal-budget dominance for H ≥ 2, B ≥ 2
    intro B hH2 hB2
    rw [← sum_grid_bon p H B, ← sum_grid_prm p H B]
    let X₀ : Fin H → Fin B → Bool := fun t b =>
      decide (t.val = 0 ∧ b.val = 0) || decide (t.val ≠ 0 ∧ b.val = 1)
    have hX₀_prm : ∀ t : Fin H, ∃ b : Fin B, X₀ t b = true := by
      intro t
      by_cases ht : t.val = 0
      · exact ⟨⟨0, by omega⟩, by simp [X₀, ht]⟩
      · exact ⟨⟨1, by omega⟩, by simp [X₀, ht]⟩
    have hX₀_not_bon : ¬ ∃ b : Fin B, ∀ t : Fin H, X₀ t b = true := by
      intro ⟨b, hb⟩
      have h0 := hb ⟨0, by omega⟩
      have h1 := hb ⟨1, by omega⟩
      simp [X₀] at h0 h1
      omega
    have hX₀_pos : 0 < gridWeight p H B X₀ :=
      Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by split_ifs <;> linarith
    refine Finset.sum_lt_sum (fun X _ => ?_) ⟨X₀, Finset.mem_univ X₀, ?_⟩
    · have hw : 0 ≤ gridWeight p H B X :=
        Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
      refine mul_le_mul_of_nonneg_right ?_ hw
      by_cases h : ∃ b : Fin B, ∀ t : Fin H, X t b = true
      · have h' : ∀ t : Fin H, ∃ b : Fin B, X t b = true := by
          rcases h with ⟨b, hb⟩
          exact fun t => ⟨b, hb t⟩
        simp [h, h']
      · simp only [h, ↓reduceIte]
        split_ifs <;> norm_num
    · simp only [hX₀_not_bon, ↓reduceIte, hX₀_prm, zero_mul, one_mul, implies_true]
      exact hX₀_pos
  · -- (e1) Strict ceiling bound for every finite B
    intro B
    unfold noisyPrmSuccess
    have h1 : 0 ≤ 1 - (1 - prmStepPass p δ ε) ^ B := by
      have : (1 - prmStepPass p δ ε) ^ B ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have h2 : 1 - (1 - prmStepPass p δ ε) ^ B < 1 := by
      have : 0 < (1 - prmStepPass p δ ε) ^ B := pow_pos (by linarith) B
      linarith
    have hbase_lt : (1 - (1 - prmStepPass p δ ε) ^ B) * verifierPrecision p δ ε <
        verifierPrecision p δ ε := by nlinarith
    exact pow_lt_pow_left₀ hbase_lt (mul_nonneg h1 hprec_pos.le) (by omega)
  · -- (e2) Convergence to ceiling as B → ∞
    have hpow : Tendsto (fun B : ℕ => (1 - prmStepPass p δ ε) ^ B) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have h1 : Tendsto (fun B : ℕ => (1 - (1 - prmStepPass p δ ε) ^ B) * verifierPrecision p δ ε)
        atTop (nhds ((1 - 0) * verifierPrecision p δ ε)) :=
      (tendsto_const_nhds.sub hpow).mul_const _
    simpa [noisyPrmSuccess] using h1.pow H
  · -- (e3) Impossibility when ceiling ≤ 1 - η
    intro hceil B
    unfold noisyPrmSuccess
    have h1 : 0 ≤ 1 - (1 - prmStepPass p δ ε) ^ B := by
      have : (1 - prmStepPass p δ ε) ^ B ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have h2 : 1 - (1 - prmStepPass p δ ε) ^ B < 1 := by
      have : 0 < (1 - prmStepPass p δ ε) ^ B := pow_pos (by linarith) B
      linarith
    have hlt : ((1 - (1 - prmStepPass p δ ε) ^ B) * verifierPrecision p δ ε) ^ H <
        (verifierPrecision p δ ε) ^ H :=
      pow_lt_pow_left₀ (by nlinarith) (mul_nonneg h1 hprec_pos.le) (by omega)
    linarith
  · -- (e4) Polynomial-compute attainment when ceiling > 1 - η
    intro hceil B hB
    unfold noisyPrmSuccess
    set η' : ℝ := 1 - (1 - η) / (verifierPrecision p δ ε) ^ H
    have hqH_pos : 0 < (verifierPrecision p δ ε) ^ H := pow_pos hprec_pos H
    have hη'_pos : 0 < η' := by
      dsimp [η']
      have : (1 - η) / (verifierPrecision p δ ε) ^ H < 1 := (div_lt_one hqH_pos).mpr hceil
      linarith
    have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have h1 : Real.log ((H : ℝ) / η') ≤ (B : ℝ) * prmStepPass p δ ε := by
      have h := mul_le_mul_of_nonneg_right hB hpass_pos.le
      have hc : (prmStepPass p δ ε)⁻¹ * Real.log ((H : ℝ) / η') * prmStepPass p δ ε =
          Real.log ((H : ℝ) / η') := by field_simp
      linarith
    have h2 : (1 - prmStepPass p δ ε) ^ B ≤ η' / (H : ℝ) := by
      have hle_exp : (1 - prmStepPass p δ ε) ^ B ≤ Real.exp (-((B : ℝ) * prmStepPass p δ ε)) := by
        have := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg (prmStepPass p δ ε)) B
        rw [← Real.exp_nat_mul] at this
        have heq : (B : ℝ) * -(prmStepPass p δ ε) = -((B : ℝ) * prmStepPass p δ ε) := by ring
        rwa [heq] at this
      have hneg : -((B : ℝ) * prmStepPass p δ ε) ≤ Real.log (η' / (H : ℝ)) := by
        have hinv : Real.log ((H : ℝ) / η') = -Real.log (η' / (H : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      calc (1 - prmStepPass p δ ε) ^ B
          ≤ Real.exp (-((B : ℝ) * prmStepPass p δ ε)) := hle_exp
        _ ≤ Real.exp (Real.log (η' / (H : ℝ))) := Real.exp_le_exp.mpr hneg
        _ = η' / (H : ℝ) := Real.exp_log (div_pos hη'_pos hHpos)
    have h1mp_nn : 0 ≤ 1 - prmStepPass p δ ε := by linarith [hpass_lt1]
    have h1mp_le1 : 1 - prmStepPass p δ ε ≤ 1 := by linarith [hpass_pos]
    have hbern := one_sub_pow_ge_one_sub_mul
      (pow_nonneg h1mp_nn B) (pow_le_one₀ h1mp_nn h1mp_le1) H
    have hHmul : (H : ℝ) * (1 - prmStepPass p δ ε) ^ B ≤ η' := by
      have := mul_le_mul_of_nonneg_left h2 hHpos.le
      field_simp [hHpos.ne'] at this
      linarith
    have hpass_pow : (1 - η) / (verifierPrecision p δ ε) ^ H ≤
        (1 - (1 - prmStepPass p δ ε) ^ B) ^ H := by
      dsimp [η'] at hHmul
      linarith
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_right hpass_pow hqH_pos.le
    field_simp [hqH_pos.ne'] at this
    linarith

/-! ### Part 2: Chain-of-Thought Error Accumulation vs. Self-Correction Phase Transition -/

def cotAcc (α β p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | t + 1 => (1 - α) * cotAcc α β p₀ t + β * (1 - cotAcc α β p₀ t)

theorem cot_error_vs_self_correction_phase_transition
    (α β p₀ : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let pStar := β / (α + β)
    -- (a) Exact closed-form trajectory
    (∀ t : ℕ, cotAcc α β p₀ t = pStar + (1 - α - β) ^ t * (p₀ - pStar)) ∧
    -- (b) Exact contraction ratio and global convergence to β/(α+β)
    |1 - α - β| < 1 ∧
    Tendsto (cotAcc α β p₀) atTop (nhds pStar) ∧
    -- (c) Monotone regime (α + β ≤ 1) vs sign-alternating regime (α + β > 1)
    (α + β ≤ 1 → ∀ t : ℕ, |cotAcc α β p₀ (t + 1) - pStar| ≤ |cotAcc α β p₀ t - pStar| ∧
      0 ≤ (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar)) ∧
    (1 < α + β → ∀ t : ℕ,
      (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar) =
        (1 - α - β) * (cotAcc α β p₀ t - pStar) ^ 2 ∧
      (cotAcc α β p₀ t ≠ pStar → (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar) < 0)) ∧
    -- (d) Sharp majority-accuracy phase transition iff β > α
    ((1 / 2 < pStar ↔ α < β) ∧ (pStar = 1 / 2 ↔ α = β) ∧ (pStar < 1 / 2 ↔ β < α)) ∧
    (α < β → ∀ᶠ t in atTop, 1 / 2 < cotAcc α β p₀ t) ∧
    (β < α → ∀ᶠ t in atTop, cotAcc α β p₀ t < 1 / 2) ∧
    -- (e) Uncorrectable contrast (β = 0): exact exponential decay (1 - α)^t p₀ → 0, strictly worse
    (∀ t : ℕ, cotAcc α 0 p₀ t = (1 - α) ^ t * p₀) ∧
    Tendsto (cotAcc α 0 p₀) atTop (nhds 0) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, cotAcc α 0 p₀ t ≤ cotAcc α β p₀ t) ∧
    (0 ≤ p₀ → p₀ < 1 → ∀ t : ℕ, 1 ≤ t → cotAcc α 0 p₀ t < cotAcc α β p₀ t) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, 2 ≤ t → cotAcc α 0 p₀ t < cotAcc α β p₀ t) := by
  intro pStar
  have hsum_pos : 0 < α + β := by linarith
  have hclosed : ∀ t : ℕ, cotAcc α β p₀ t = pStar + (1 - α - β) ^ t * (p₀ - pStar) := by
    intro t
    induction t with
    | zero => simp [cotAcc]
    | succ t ih =>
      simp only [cotAcc, ih, pow_succ]
      dsimp [pStar]
      field_simp [hsum_pos.ne']
      ring
  have habs_lt : |1 - α - β| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have htend : Tendsto (cotAcc α β p₀) atTop (nhds pStar) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs_lt
    have h := (hpow.mul_const (p₀ - pStar)).const_add pStar
    have heq : cotAcc α β p₀ = fun t => pStar + (1 - α - β) ^ t * (p₀ - pStar) :=
      funext hclosed
    rw [heq]
    simpa using h
  have hzero_closed : ∀ t : ℕ, cotAcc α 0 p₀ t = (1 - α) ^ t * p₀ := by
    intro t
    induction t with
    | zero => simp [cotAcc]
    | succ t ih =>
      simp only [cotAcc, ih, pow_succ]
      ring
  have hzero_tend : Tendsto (cotAcc α 0 p₀) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - α) (by linarith) (by linarith)
    have h := hpow.mul_const p₀
    have heq : cotAcc α 0 p₀ = fun t => (1 - α) ^ t * p₀ := funext hzero_closed
    rw [heq]
    simpa using h
  have hiff_gt : 1 / 2 < pStar ↔ α < β := by
    dsimp [pStar]
    rw [lt_div_iff₀ hsum_pos]
    constructor <;> intro h <;> linarith
  have hiff_eq : pStar = 1 / 2 ↔ α = β := by
    dsimp [pStar]
    rw [div_eq_iff hsum_pos.ne']
    constructor <;> intro h <;> linarith
  have hiff_lt : pStar < 1 / 2 ↔ β < α := by
    dsimp [pStar]
    rw [div_lt_iff₀ hsum_pos]
    constructor <;> intro h <;> linarith
  have hmem01 : 0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, 0 ≤ cotAcc α β p₀ t ∧ cotAcc α β p₀ t ≤ 1 := by
    intro hp0 hp1 t
    induction t with
    | zero => exact ⟨hp0, hp1⟩
    | succ t ih =>
      simp only [cotAcc]
      constructor <;> nlinarith [ih.1, ih.2]
  have hle_zero : 0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, cotAcc α 0 p₀ t ≤ cotAcc α β p₀ t := by
    intro hp0 hp1 t
    induction t with
    | zero => simp [cotAcc]
    | succ t ih =>
      simp only [cotAcc]
      have h1 := (hmem01 hp0 hp1 t).2
      nlinarith
  have hlt_from_lt1 : 0 ≤ p₀ → p₀ < 1 → ∀ t : ℕ, 1 ≤ t → cotAcc α 0 p₀ t < cotAcc α β p₀ t := by
    intro hp0 hp1 t ht
    induction t with
    | zero => omega
    | succ t ih =>
      simp only [cotAcc]
      by_cases ht0 : t = 0
      · subst ht0; simp only [cotAcc]; nlinarith
      · have hprev := ih (by omega)
        have h1 := (hmem01 hp0 hp1.le t).2
        nlinarith
  refine ⟨hclosed, habs_lt, htend, ?_, ?_, ⟨hiff_gt, hiff_eq, hiff_lt⟩, ?_, ?_, hzero_closed, hzero_tend,
    hle_zero, hlt_from_lt1, ?_⟩
  · -- Monotone regime
    intro hle t
    have hstep : cotAcc α β p₀ (t + 1) - pStar = (1 - α - β) * (cotAcc α β p₀ t - pStar) := by
      rw [hclosed t, hclosed (t + 1), pow_succ]
      ring
    rw [hstep, abs_mul]
    constructor
    · have : |1 - α - β| ≤ 1 := habs_lt.le
      nlinarith [abs_nonneg (cotAcc α β p₀ t - pStar)]
    · have h0 : 0 ≤ 1 - α - β := by linarith
      nlinarith [sq_nonneg (cotAcc α β p₀ t - pStar)]
  · -- Alternating regime
    intro hgt t
    have hstep : cotAcc α β p₀ (t + 1) - pStar = (1 - α - β) * (cotAcc α β p₀ t - pStar) := by
      rw [hclosed t, hclosed (t + 1), pow_succ]
      ring
    have heq : (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar) =
        (1 - α - β) * (cotAcc α β p₀ t - pStar) ^ 2 := by rw [hstep]; ring
    refine ⟨heq, fun hne => ?_⟩
    rw [heq]
    have hsq : 0 < (cotAcc α β p₀ t - pStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  · -- Eventual majority for β > α
    intro hgt
    exact htend.eventually (lt_mem_nhds (hiff_gt.mpr hgt))
  · -- Eventual sub-majority for β < α
    intro hlt
    exact htend.eventually (gt_mem_nhds (hiff_lt.mpr hlt))
  · -- Strict dominance over β = 0 for all t ≥ 2 (even at p₀ = 1!)
    intro hp0 hp1 t ht
    induction t with
    | zero => omega
    | succ t ih =>
      simp only [cotAcc]
      by_cases ht1 : t = 1
      · subst ht1
        have h1_lt : cotAcc α β p₀ 1 < 1 := by
          simp only [cotAcc]
          by_cases hpeq : p₀ = 1
          · subst hpeq; linarith
          · have : p₀ < 1 := lt_of_le_of_ne hp1 hpeq
            nlinarith
        have hle1 := hle_zero hp0 hp1 1
        nlinarith
      · have hprev := ih (by omega)
        have hle := (hmem01 hp0 hp1 t).2
        nlinarith

/-! ### Part 3: Imperfect-Verifier Best-of-`N` Goodhart Ceiling & Rise-Then-Collapse -/

noncomputable def bonNoisyAcc (q δ ε : ℝ) (N : ℕ) : ℝ :=
  let sPass := q * (1 - δ) + (1 - q) * ε
  let sFail := 1 - sPass
  let precPass := q * (1 - δ) / sPass
  let precFail := q * δ / sFail
  (1 - sFail ^ N) * precPass + sFail ^ N * precFail

def bonHackAcc (q ε : ℝ) (N : ℕ) : ℝ := (1 - ε) ^ N - (1 - q - ε) ^ N

theorem imperfect_verifier_best_of_n_goodhart_ceiling
    (q δ ε : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let sPass := q * (1 - δ) + (1 - q) * ε
    let sFail := 1 - sPass
    let precPass := verifierPrecision q δ ε
    let precFail := q * δ / sFail
    -- (a) Exact finite-N conditional precision (independent of N, cancels 1 - sFail^N) & ceiling < 1
    (∀ N : ℕ, 1 ≤ N →
      (q * (1 - δ) * (∑ k ∈ Finset.range N, sFail ^ k)) / (1 - sFail ^ N) = precPass) ∧
    precPass < 1 ∧
    -- (b) Exact unconditional Best-of-N curve (N = 1 gives q, converges to precPass < 1)
    (bonNoisyAcc q δ ε 1 = q) ∧
    (∀ N : ℕ, bonNoisyAcc q δ ε N = precPass - sFail ^ N * (precPass - precFail)) ∧
    Tendsto (bonNoisyAcc q δ ε) atTop (nhds precPass) ∧
    -- (c) Exact Goodhart monotonicity trichotomy (beats vs equals vs strictly degrades below random q)
    (precPass - q = q * (1 - q) * (1 - δ - ε) / sPass) ∧
    (precPass - precFail = q * (1 - q) * (1 - δ - ε) / (sPass * sFail)) ∧
    (ε < 1 - δ → StrictMono (bonNoisyAcc q δ ε) ∧ ∀ N : ℕ, 1 ≤ N → q ≤ bonNoisyAcc q δ ε N) ∧
    (1 - δ = ε → ∀ N : ℕ, bonNoisyAcc q δ ε N = q) ∧
    (1 - δ < ε → StrictAnti (bonNoisyAcc q δ ε) ∧ precPass < q ∧
      ∀ N : ℕ, 2 ≤ N → bonNoisyAcc q δ ε N < q) ∧
    -- (d) 3-type proxy-reward Goodhart rise-then-collapse (when q + ε < 1)
    (q + ε < 1 →
      (q < bonHackAcc q ε 2 ↔ q + 2 * ε < 1) ∧
      (∀ N : ℕ, bonHackAcc q ε N < bonHackAcc q ε (N + 1) ↔
        ((1 - ε) / (1 - q - ε)) ^ N < (q + ε) / ε) ∧
      (∀ N : ℕ, bonHackAcc q ε (N + 1) < bonHackAcc q ε N ↔
        (q + ε) / ε < ((1 - ε) / (1 - q - ε)) ^ N) ∧
      Tendsto (bonHackAcc q ε) atTop (nhds 0) ∧
      (∀ᶠ N in atTop, bonHackAcc q ε N < q) ∧
      Tendsto (bonHackAcc q 0) atTop (nhds 1)) := by
  intro sPass sFail precPass precFail
  have h1mq : 0 < 1 - q := by linarith
  have hsPass_pos : 0 < sPass := by
    dsimp [sPass]
    nlinarith
  have hsFail_eq : sFail = q * δ + (1 - q) * (1 - ε) := by dsimp [sFail, sPass]; ring
  have hsFail_pos : 0 < sFail := by
    rw [hsFail_eq]
    have h1 : 0 ≤ q * δ := mul_nonneg hq0.le hδ0
    have h2 : 0 < (1 - q) * (1 - ε) := mul_pos h1mq (by linarith)
    linarith
  have hsFail_lt1 : sFail < 1 := by dsimp [sFail]; linarith
  have hprec_lt1 : precPass < 1 := by
    dsimp [precPass, verifierPrecision]
    rw [div_lt_one hsPass_pos]
    have : 0 < (1 - q) * ε := mul_pos h1mq hε0
    linarith
  have hdiff_q : precPass - q = q * (1 - q) * (1 - δ - ε) / sPass := by
    have h1 : precPass = q * (1 - δ) / sPass := rfl
    rw [h1]
    field_simp [hsPass_pos.ne']
    dsimp [sPass]
    ring
  have hdiff_pf : precPass - precFail = q * (1 - q) * (1 - δ - ε) / (sPass * sFail) := by
    dsimp [precPass, verifierPrecision, precFail, sFail, sPass]
    field_simp [hsPass_pos.ne', (show q * (1 - δ) + (1 - q) * ε ≠ 0 from hsPass_pos.ne'),
      (show 1 - (q * (1 - δ) + (1 - q) * ε) ≠ 0 from hsFail_pos.ne')]
    ring
  have hcurve : ∀ N : ℕ, bonNoisyAcc q δ ε N = precPass - sFail ^ N * (precPass - precFail) := by
    intro N
    unfold bonNoisyAcc
    dsimp [precPass, verifierPrecision, precFail, sFail, sPass]
    ring
  have hbon1 : bonNoisyAcc q δ ε 1 = q := by
    rw [hcurve 1]
    simp only [pow_one]
    dsimp [precPass, verifierPrecision, precFail, sFail, sPass]
    field_simp [hsPass_pos.ne', (show q * (1 - δ) + (1 - q) * ε ≠ 0 from hsPass_pos.ne'),
      (show 1 - (q * (1 - δ) + (1 - q) * ε) ≠ 0 from hsFail_pos.ne')]
    ring
  have htend_noisy : Tendsto (bonNoisyAcc q δ ε) atTop (nhds precPass) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hsFail_pos.le hsFail_lt1
    have h := (tendsto_const_nhds (x := precPass)).sub (hpow.mul_const (precPass - precFail))
    have heq : bonNoisyAcc q δ ε = fun N => precPass - sFail ^ N * (precPass - precFail) :=
      funext hcurve
    rw [heq]
    simpa using h
  refine ⟨?_, hprec_lt1, hbon1, hcurve, htend_noisy, hdiff_q, hdiff_pf, ?_, ?_, ?_, ?_⟩
  · -- Exact finite-N conditional precision cancellation
    intro N hN
    have hgeom : (∑ k ∈ Finset.range N, sFail ^ k) * (1 - sFail) = 1 - sFail ^ N := by
      have := geom_sum_mul sFail N
      linarith
    have h1msf : 1 - sFail = sPass := by dsimp [sFail]; ring
    rw [h1msf] at hgeom
    have hden_pos : 0 < 1 - sFail ^ N := by
      have : sFail ^ N < 1 := pow_lt_one₀ hsFail_pos.le hsFail_lt1 (by omega)
      linarith
    dsimp [precPass, verifierPrecision]
    rw [div_eq_div_iff hden_pos.ne' hsPass_pos.ne']
    calc q * (1 - δ) * (∑ k ∈ Finset.range N, sFail ^ k) * sPass
        = q * (1 - δ) * ((∑ k ∈ Finset.range N, sFail ^ k) * sPass) := by ring
      _ = q * (1 - δ) * (1 - sFail ^ N) := by rw [hgeom]
  · -- Informative verifier: StrictMono
    intro hinf
    have hgap_pos : 0 < precPass - precFail := by
      rw [hdiff_pf]
      exact div_pos (mul_pos (mul_pos hq0 h1mq) (by linarith)) (mul_pos hsPass_pos hsFail_pos)
    have hmono : StrictMono (bonNoisyAcc q δ ε) := fun m n hmn => by
      rw [hcurve m, hcurve n]
      have hpow : sFail ^ n < sFail ^ m := pow_lt_pow_right_of_lt_one₀ hsFail_pos hsFail_lt1 hmn
      nlinarith
    refine ⟨hmono, fun N hN => ?_⟩
    calc q = bonNoisyAcc q δ ε 1 := hbon1.symm
      _ ≤ bonNoisyAcc q δ ε N := hmono.monotone hN
  · -- Uninformative verifier: constant q
    intro heq N
    have hgap0 : precPass - precFail = 0 := by rw [hdiff_pf]; simp [show 1 - δ - ε = 0 by linarith]
    have hpq : precPass = q := by
      have : precPass - q = 0 := by rw [hdiff_q]; simp [show 1 - δ - ε = 0 by linarith]
      linarith
    rw [hcurve N, hgap0, hpq]
    ring
  · -- Inverted / hacked verifier: StrictAnti below random sampling q
    intro hinv
    have hgap_neg : precPass - precFail < 0 := by
      rw [hdiff_pf]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hq0 h1mq) (by linarith))
        (mul_pos hsPass_pos hsFail_pos)
    have hpq_lt : precPass < q := by
      have : precPass - q < 0 := by
        rw [hdiff_q]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hq0 h1mq) (by linarith)) hsPass_pos
      linarith
    have hanti : StrictAnti (bonNoisyAcc q δ ε) := fun m n hmn => by
      rw [hcurve m, hcurve n]
      have hpow : sFail ^ n < sFail ^ m := pow_lt_pow_right_of_lt_one₀ hsFail_pos hsFail_lt1 hmn
      nlinarith
    refine ⟨hanti, hpq_lt, fun N hN => ?_⟩
    calc bonNoisyAcc q δ ε N < bonNoisyAcc q δ ε 1 := hanti (show 1 < N by omega)
      _ = q := hbon1
  · -- 3-type Goodhart rise-then-collapse
    intro hsum
    have h1m_pos : 0 < 1 - q - ε := by linarith
    have h1me_pos : 0 < 1 - ε := by linarith
    have hstep_diff : ∀ N : ℕ, bonHackAcc q ε (N + 1) - bonHackAcc q ε N =
        (q + ε) * (1 - q - ε) ^ N - ε * (1 - ε) ^ N := by
      intro N
      unfold bonHackAcc
      rw [pow_succ, pow_succ]
      ring
    have htend0 : Tendsto (bonHackAcc q ε) atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one h1me_pos.le (by linarith)
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one h1m_pos.le (by linarith)
      simpa [bonHackAcc] using h1.sub h2
    have htend1 : Tendsto (bonHackAcc q 0) atTop (nhds 1) := by
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one h1mq.le (by linarith [hq0])
      have heq : bonHackAcc q 0 = fun N => 1 - (1 - q) ^ N := by
        ext N; simp [bonHackAcc]
      rw [heq]
      simpa using tendsto_const_nhds.sub h2
    refine ⟨?_, ?_, ?_, htend0, htend0.eventually (gt_mem_nhds hq0), htend1⟩
    · unfold bonHackAcc
      have hf : (1 - ε) ^ 2 - (1 - q - ε) ^ 2 - q = q * (1 - q - 2 * ε) := by ring
      constructor <;> intro h <;> nlinarith
    · intro N
      have hp : 0 < (1 - q - ε) ^ N := pow_pos h1m_pos N
      rw [div_pow, div_lt_div_iff₀ hp hε0]
      constructor <;> intro h <;> linarith [hstep_diff N]
    · intro N
      have hp : 0 < (1 - q - ε) ^ N := pow_pos h1m_pos N
      rw [div_pow, div_lt_div_iff₀ hε0 hp]
      constructor <;> intro h <;> linarith [hstep_diff N]

/-! ### Part 4: Discrete-Time Markov / Doeblin & DDPM Gaussian Diffusion KL Contraction -/

noncomputable def klTerm (a b : ℝ) : ℝ :=
  if a = 0 then 0 else a * Real.log (a / b)

noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, klTerm (p x) (q x)

def markovStep {α : Type*} [Fintype α] (K : α → α → ℝ) (p : α → ℝ) (y : α) : ℝ :=
  ∑ x : α, p x * K x y

noncomputable def gaussKL (μ v : ℝ) : ℝ := (μ ^ 2 + v - 1 - Real.log v) / 2

lemma klTerm_nonneg_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ klTerm a b := by
  unfold klTerm
  by_cases ha0 : a = 0
  · simp [ha0]; linarith
  · simp only [ha0, ↓reduceIte]
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb hap)
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hap.le
    have hc : a * (b / a - 1) = b - a := by field_simp [hap.ne']
    linarith

lemma klDiv_nonneg_and_eq_zero_iff {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hsp : ∑ x, p x = 1) (hsq : ∑ x, q x = 1) :
    0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q) := by
  have hge : 0 ≤ klDiv p q := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => klTerm_nonneg_sub (hp x) (hq x)
    rw [Finset.sum_sub_distrib, hsp, hsq, sub_self] at h
    exact h
  refine ⟨hge, ?_, fun heq => ?_⟩
  · intro hz
    have hpoint : ∀ x : α, klTerm (p x) (q x) = p x - q x := by
      have hnonneg : ∀ x : α, 0 ≤ klTerm (p x) (q x) - (p x - q x) := fun x =>
        sub_nonneg.mpr (klTerm_nonneg_sub (hp x) (hq x))
      have hsum0 : ∑ x : α, (klTerm (p x) (q x) - (p x - q x)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsp, hsq, sub_self, sub_zero]
        exact hz
      intro x
      have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnonneg y)).mp hsum0 x (Finset.mem_univ x)
      linarith
    ext x
    have hx := hpoint x
    unfold klTerm at hx
    by_cases hp0 : p x = 0
    · simp [hp0] at hx
      linarith [hq x]
    · simp only [hp0, ↓reduceIte] at hx
      have hpp : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hp0)
      have hlog_eq : Real.log (q x / p x) = q x / p x - 1 := by
        have hinv : Real.log (q x / p x) = -Real.log (p x / q x) := by rw [← Real.log_inv, inv_div]
        rw [hinv]
        have : p x * Real.log (p x / q x) = p x - q x := hx
        have h1 : Real.log (p x / q x) = 1 - q x / p x := by
          field_simp [hpp.ne'] at this ⊢
          linarith
        linarith
      have hrat_pos : 0 < q x / p x := div_pos (hq x) hpp
      have hrat_eq1 : q x / p x = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos hrat_pos hne
        linarith
      field_simp [hpp.ne'] at hrat_eq1
      linarith
  · subst heq
    unfold klDiv klTerm
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [(hq x).ne']

lemma klTerm_convex_pair {u₁ u₂ v₁ v₂ α : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    klTerm (α * u₁ + (1 - α) * u₂) (α * v₁ + (1 - α) * v₂) ≤
      α * klTerm u₁ v₁ + (1 - α) * klTerm u₂ v₂ := by
  by_cases hαz : α = 0
  · subst hαz; simp
  by_cases hαo : α = 1
  · subst hαo; simp
  have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
  have h1mαp : 0 < 1 - α := by linarith [lt_of_le_of_ne hα1 hαo]
  have hv_pos : 0 < α * v₁ + (1 - α) * v₂ := by positivity
  unfold klTerm
  by_cases h1 : u₁ = 0
  · subst h1
    by_cases h2 : u₂ = 0
    · subst h2; simp
    · have hu2p : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm h2)
      have hne : (1 - α) * u₂ ≠ 0 := by positivity
      simp only [↓reduceIte, mul_zero, zero_add, h2, hne]
      have hratio : ((1 - α) * u₂) / (α * v₁ + (1 - α) * v₂) ≤ u₂ / v₂ := by
        rw [div_le_div_iff₀ hv_pos hv₂]
        nlinarith [mul_pos (mul_pos hαp hv₁) hu2p]
      have hlog := Real.log_le_log (div_pos (mul_pos h1mαp hu2p) hv_pos) hratio
      nlinarith [mul_pos h1mαp hu2p]
  · by_cases h2 : u₂ = 0
    · subst h2
      have hu1p : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm h1)
      have hne : α * u₁ ≠ 0 := by positivity
      simp only [h1, ↓reduceIte, mul_zero, add_zero, hne]
      have hratio : (α * u₁) / (α * v₁ + (1 - α) * v₂) ≤ u₁ / v₁ := by
        rw [div_le_div_iff₀ hv_pos hv₁]
        nlinarith [mul_pos (mul_pos h1mαp hv₂) hu1p]
      have hlog := Real.log_le_log (div_pos (mul_pos hαp hu1p) hv_pos) hratio
      nlinarith [mul_pos hαp hu1p]
    · have hu1p : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm h1)
      have hu2p : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm h2)
      set u := α * u₁ + (1 - α) * u₂
      set v := α * v₁ + (1 - α) * v₂
      have hup : 0 < u := by dsimp [u]; positivity
      simp only [h1, h2, hup.ne', ↓reduceIte]
      have hl1 := Real.log_le_sub_one_of_pos (show 0 < (u * v₁) / (v * u₁) by positivity)
      have hl2 := Real.log_le_sub_one_of_pos (show 0 < (u * v₂) / (v * u₂) by positivity)
      have hsplit1 : Real.log ((u * v₁) / (v * u₁)) = Real.log (u / v) - Real.log (u₁ / v₁) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hup.ne' hv₁.ne', Real.log_mul hv_pos.ne' hu1p.ne',
          Real.log_div hup.ne' hv_pos.ne', Real.log_div hu1p.ne' hv₁.ne']
        ring
      have hsplit2 : Real.log ((u * v₂) / (v * u₂)) = Real.log (u / v) - Real.log (u₂ / v₂) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hup.ne' hv₂.ne', Real.log_mul hv_pos.ne' hu2p.ne',
          Real.log_div hup.ne' hv_pos.ne', Real.log_div hu2p.ne' hv₂.ne']
        ring
      rw [hsplit1] at hl1
      rw [hsplit2] at hl2
      have hm1 := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hα0 hu1p.le)
      have hm2 := mul_le_mul_of_nonneg_left hl2 (mul_nonneg h1mαp.le hu2p.le)
      have hc1 : α * u₁ * ((u * v₁) / (v * u₁) - 1) = α * (u * v₁ / v - u₁) := by
        field_simp [hv_pos.ne', hu1p.ne']
      have hc2 : (1 - α) * u₂ * ((u * v₂) / (v * u₂) - 1) = (1 - α) * (u * v₂ / v - u₂) := by
        field_simp [hv_pos.ne', hu2p.ne']
      have hsum0 : α * (u * v₁ / v - u₁) + (1 - α) * (u * v₂ / v - u₂) = 0 := by
        have hvdef : α * v₁ + (1 - α) * v₂ = v := rfl
        have hudef : α * u₁ + (1 - α) * u₂ = u := rfl
        field_simp [hv_pos.ne']
        nlinarith [hvdef, hudef]
      linarith

lemma klDiv_markov_mono {α : Type*} [Fintype α]
    (K : α → α → ℝ) (p q : α → ℝ)
    (hKnn : ∀ x y, 0 ≤ K x y) (hKrow : ∀ x, ∑ y, K x y = 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) :
    klDiv (markovStep K p) (markovStep K q) ≤ klDiv p q := by
  have hpoint : ∀ y : α, klTerm (markovStep K p y) (markovStep K q y) ≤
      ∑ x : α, K x y * klTerm (p x) (q x) := by
    intro y
    by_cases hqz : markovStep K q y = 0
    · have hall : ∀ x : α, K x y = 0 := fun x => by
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => mul_nonneg (hq z).le (hKnn z y))).mp hqz x (Finset.mem_univ x)
        exact (mul_eq_zero.mp h).resolve_left (hq x).ne'
      have hpz : markovStep K p y = 0 := Finset.sum_eq_zero fun x _ => by simp [hall x]
      simp [klTerm, hpz, hall]
    · have hqpos : 0 < markovStep K q y :=
        lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_nonneg (hq x).le (hKnn x y)) (Ne.symm hqz)
      have hex : ∃ x : α, 0 < K x y := by
        by_contra h
        push_neg at h
        have : markovStep K q y = 0 := Finset.sum_eq_zero fun x _ => by
          simp [le_antisymm (h x) (hKnn x y)]
        exact hqz this
      have hppos : 0 < markovStep K p y := by
        rcases hex with ⟨x₀, hx₀⟩
        exact lt_of_lt_of_le (mul_pos (hp x₀) hx₀)
          (Finset.single_le_sum (fun x _ => mul_nonneg (hp x).le (hKnn x y)) (Finset.mem_univ x₀))
      unfold klTerm
      simp only [hppos.ne', ↓reduceIte]
      have hterm : ∀ x : α,
          p x * K x y * (Real.log (markovStep K p y / markovStep K q y) -
            Real.log (p x / q x)) ≤
          p x * K x y * ((markovStep K p y * q x) / (markovStep K q y * p x) - 1) := by
        intro x
        have hl := Real.log_le_sub_one_of_pos
          (show 0 < (markovStep K p y * q x) / (markovStep K q y * p x) by
            have := hp x; have := hq x; positivity)
        have hsp : Real.log ((markovStep K p y * q x) / (markovStep K q y * p x)) =
            Real.log (markovStep K p y / markovStep K q y) - Real.log (p x / q x) := by
          rw [Real.log_div (by have := hq x; positivity) (by have := hp x; positivity),
            Real.log_mul hppos.ne' (hq x).ne', Real.log_mul hqpos.ne' (hp x).ne',
            Real.log_div hppos.ne' hqpos.ne', Real.log_div (hp x).ne' (hq x).ne']
          ring
        rw [hsp] at hl
        exact mul_le_mul_of_nonneg_left hl (mul_nonneg (hp x).le (hKnn x y))
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
      have hrhs : ∑ x : α, p x * K x y *
          ((markovStep K p y * q x) / (markovStep K q y * p x) - 1) = 0 := by
        have hsimp : ∀ x : α, p x * K x y *
            ((markovStep K p y * q x) / (markovStep K q y * p x) - 1) =
            (markovStep K p y / markovStep K q y) * (q x * K x y) - p x * K x y := fun x => by
          field_simp [(hp x).ne', hqpos.ne']
        simp_rw [hsimp]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (markovStep K p y / markovStep K q y) * markovStep K q y - markovStep K p y = 0
        field_simp [hqpos.ne']
        ring
      have hlhs : ∑ x : α, p x * K x y *
          (Real.log (markovStep K p y / markovStep K q y) - Real.log (p x / q x)) =
          markovStep K p y * Real.log (markovStep K p y / markovStep K q y) -
          ∑ x : α, K x y * (if p x = 0 then 0 else p x * Real.log (p x / q x)) := by
        have hsp : ∀ x : α, p x * K x y *
            (Real.log (markovStep K p y / markovStep K q y) - Real.log (p x / q x)) =
            p x * K x y * Real.log (markovStep K p y / markovStep K q y) -
            K x y * (if p x = 0 then 0 else p x * Real.log (p x / q x)) := fun x => by
          simp [(hp x).ne']; ring
        simp_rw [hsp]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      linarith
  calc klDiv (markovStep K p) (markovStep K q)
      ≤ ∑ y : α, ∑ x : α, K x y * klTerm (p x) (q x) := Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ x : α, ∑ y : α, K x y * klTerm (p x) (q x) := Finset.sum_comm
    _ = ∑ x : α, (∑ y : α, K x y) * klTerm (p x) (q x) := by
        refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul ..).symm
    _ = klDiv p q := by simp_rw [hKrow, one_mul]; rfl

theorem discrete_markov_diffusion_kl_contraction {α : Type*} [Fintype α]
    (K : α → α → ℝ) (ν : α → ℝ) (a : ℝ)
    (hα0 : 0 < a) (hα1 : a < 1)
    (hνnn : ∀ y, 0 ≤ ν y) (hνsum : ∑ y, ν y = 1)
    (hKrow : ∀ x, ∑ y, K x y = 1)
    (hdoeblin : ∀ x y, a * ν y ≤ K x y) :
    -- (a) Strict 1-step Doeblin KL contraction (handling boundary zeros in K and ν)
    (∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      klDiv (markovStep K p) (markovStep K q) ≤ (1 - a) * klDiv p q) ∧
    -- (b) Iterated T-step exponential KL contraction & convergence to 0
    (∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      (∀ T : ℕ, klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) ≤ (1 - a) ^ T * klDiv p q) ∧
      Tendsto (fun T : ℕ => klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q)) atTop (nhds 0)) ∧
    -- (c) Exact 1D Gaussian variance-preserving DDPM KL contraction (1-step & T-step → 0)
    (∀ β μ v : ℝ, 0 < β → β < 1 → 0 < v →
      gaussKL (Real.sqrt (1 - β) * μ) ((1 - β) * v + β) ≤ (1 - β) * gaussKL μ v) ∧
    (∀ β μ₀ v₀ : ℝ, 0 < β → β < 1 → 0 < v₀ →
      let step : ℝ × ℝ → ℝ × ℝ := fun s => (Real.sqrt (1 - β) * s.1, (1 - β) * s.2 + β)
      (∀ T : ℕ, gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2 ≤
        (1 - β) ^ T * gaussKL μ₀ v₀) ∧
      Tendsto (fun T : ℕ => gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2) atTop (nhds 0)) := by
  have hKnn : ∀ x y, 0 ≤ K x y := fun x y =>
    le_trans (mul_nonneg hα0.le (hνnn y)) (hdoeblin x y)
  have h1ma_pos : 0 < 1 - a := by linarith
  let R : α → α → ℝ := fun x y => (K x y - a * ν y) / (1 - a)
  have hRnn : ∀ x y, 0 ≤ R x y := fun x y =>
    div_nonneg (sub_nonneg.mpr (hdoeblin x y)) h1ma_pos.le
  have hRrow : ∀ x, ∑ y, R x y = 1 := fun x => by
    dsimp [R]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hKrow x, ← Finset.mul_sum, hνsum, mul_one]
    exact div_self h1ma_pos.ne'
  have hdecomp : ∀ (p : α → ℝ), ∑ x, p x = 1 → ∀ y : α,
      markovStep K p y = a * ν y + (1 - a) * markovStep R p y := fun p hsp y => by
    unfold markovStep
    have hKeq : ∀ x, K x y = a * ν y + (1 - a) * R x y := fun x => by
      dsimp [R]; field_simp [h1ma_pos.ne']; ring
    simp_rw [hKeq, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsp, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hstep1 : ∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      klDiv (markovStep K p) (markovStep K q) ≤ (1 - a) * klDiv p q := by
    intro p q hp hq hsp hsq
    have hterm : ∀ y : α, klTerm (markovStep K p y) (markovStep K q y) ≤
        (1 - a) * klTerm (markovStep R p y) (markovStep R q y) := by
      intro y
      rw [hdecomp p hsp y, hdecomp q hsq y]
      by_cases hqz : markovStep R q y = 0
      · have hall : ∀ x, R x y = 0 := fun x => by
          have h := (Finset.sum_eq_zero_iff_of_nonneg
            (fun z _ => mul_nonneg (hq z).le (hRnn z y))).mp hqz x (Finset.mem_univ x)
          exact (mul_eq_zero.mp h).resolve_left (hq x).ne'
        have hpz : markovStep R p y = 0 := Finset.sum_eq_zero fun x _ => by simp [hall x]
        rw [hpz, hqz, mul_zero, add_zero]
        unfold klTerm
        by_cases hνz : ν y = 0
        · simp [hνz]
        · have : a * ν y ≠ 0 := mul_ne_zero hα0.ne' hνz
          simp [this]
      · have hqpos : 0 < markovStep R q y :=
          lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_nonneg (hq x).le (hRnn x y)) (Ne.symm hqz)
        have hex : ∃ x : α, 0 < R x y := by
          by_contra h; push_neg at h
          exact hqz (Finset.sum_eq_zero fun x _ => by simp [le_antisymm (h x) (hRnn x y)])
        have hppos : 0 < markovStep R p y := by
          rcases hex with ⟨x₀, hx₀⟩
          exact lt_of_lt_of_le (mul_pos (hp x₀) hx₀)
            (Finset.single_le_sum (fun x _ => mul_nonneg (hp x).le (hRnn x y)) (Finset.mem_univ x₀))
        by_cases hνz : ν y = 0
        · simp only [hνz, mul_zero, zero_add]
          unfold klTerm
          have hne : (1 - a) * markovStep R p y ≠ 0 := mul_ne_zero h1ma_pos.ne' hppos.ne'
          simp only [hne, hppos.ne', ↓reduceIte]
          rw [mul_div_mul_left _ _ h1ma_pos.ne']
          exact le_of_eq (by ring)
        · have hνp : 0 < ν y := lt_of_le_of_ne (hνnn y) (Ne.symm hνz)
          have hconv := klTerm_convex_pair hνp.le hppos.le hνp hqpos hα0.le hα1.le
          have hself : klTerm (ν y) (ν y) = 0 := by simp [klTerm, hνp.ne']
          rw [hself, mul_zero, zero_add] at hconv
          exact hconv
    calc klDiv (markovStep K p) (markovStep K q)
        ≤ ∑ y : α, (1 - a) * klTerm (markovStep R p y) (markovStep R q y) :=
          Finset.sum_le_sum fun y _ => hterm y
      _ = (1 - a) * klDiv (markovStep R p) (markovStep R q) := (Finset.mul_sum ..).symm
      _ ≤ (1 - a) * klDiv p q :=
          mul_le_mul_of_nonneg_left (klDiv_markov_mono R p q hRnn hRrow hp hq) h1ma_pos.le
  -- Handle boundary zeros in ν and R cleanly so iteration holds for all T : ℕ
  have hstep_iter : ∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      (∀ T : ℕ, klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) ≤ (1 - a) ^ T * klDiv p q) := by
    have hsum_pres : ∀ r : α → ℝ, ∑ x, r x = 1 → ∑ y, markovStep K r y = 1 := fun r hr => by
      unfold markovStep
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hKrow, mul_one, hr]
    have hstep1_supp : ∀ p q : α → ℝ,
        (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → (∀ x, p x = 0 ↔ q x = 0) →
        ∑ x, p x = 1 → ∑ x, q x = 1 →
        klDiv (markovStep K p) (markovStep K q) ≤ (1 - a) * klDiv p q := by
      intro p q hp hq hsupp hsp hsq
      have hRmono : klDiv (markovStep R p) (markovStep R q) ≤ klDiv p q := by
        have hpoint : ∀ y : α, klTerm (markovStep R p y) (markovStep R q y) ≤
            ∑ x : α, R x y * klTerm (p x) (q x) := by
          intro y
          by_cases hqz : markovStep R q y = 0
          · have hall : ∀ x : α, p x * R x y = 0 := fun x => by
              have h := (Finset.sum_eq_zero_iff_of_nonneg
                (fun z _ => mul_nonneg (hq z) (hRnn z y))).mp hqz x (Finset.mem_univ x)
              rcases mul_eq_zero.mp h with hqx | hrx
              · simp [(hsupp x).mpr hqx]
              · simp [hrx]
            have hpz : markovStep R p y = 0 := Finset.sum_eq_zero fun x _ => hall x
            have hsum_nn : 0 ≤ ∑ x : α, R x y * klTerm (p x) (q x) :=
              Finset.sum_nonneg fun x _ => by
                by_cases hrx : R x y = 0
                · simp [hrx]
                · have hqnz : q x = 0 := by
                    by_contra hqn
                    have hpnz : p x ≠ 0 := fun hpx => hqn ((hsupp x).mp hpx)
                    exact mul_ne_zero hpnz hrx (hall x)
                  unfold klTerm
                  simp [(hsupp x).mpr hqnz]
            simp only [klTerm, hpz, ↓reduceIte]
            exact hsum_nn
          · have hqpos : 0 < markovStep R q y :=
              lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_nonneg (hq x) (hRnn x y)) (Ne.symm hqz)
            have hex : ∃ x : α, 0 < q x * R x y := by
              by_contra h; push_neg at h
              exact hqz (Finset.sum_eq_zero fun x _ => le_antisymm (h x) (mul_nonneg (hq x) (hRnn x y)))
            have hppos : 0 < markovStep R p y := by
              rcases hex with ⟨x₀, hx₀⟩
              have hqx0 : 0 < q x₀ := (mul_pos_iff.mp hx₀).resolve_right (by intro ⟨h1, _⟩; linarith [hq x₀]) |>.1
              have hrx0 : 0 < R x₀ y := (mul_pos_iff.mp hx₀).resolve_right (by intro ⟨h1, _⟩; linarith [hq x₀]) |>.2
              have hpx0 : 0 < p x₀ := lt_of_le_of_ne (hp x₀) (fun h0 => hqx0.ne' ((hsupp x₀).mp h0.symm))
              exact lt_of_lt_of_le (mul_pos hpx0 hrx0)
                (Finset.single_le_sum (fun x _ => mul_nonneg (hp x) (hRnn x y)) (Finset.mem_univ x₀))
            unfold klTerm
            simp only [hppos.ne', ↓reduceIte]
            have hterm' : ∀ x : α,
                (if p x = 0 then 0 else p x * R x y * Real.log (markovStep R p y / markovStep R q y)) -
                R x y * (if p x = 0 then 0 else p x * Real.log (p x / q x)) ≤
                (markovStep R p y / markovStep R q y) * (q x * R x y) - p x * R x y := by
              intro x
              by_cases hpx : p x = 0
              · have hqx : q x = 0 := (hsupp x).mp hpx
                simp [hpx, hqx]
              · have hqx : q x ≠ 0 := fun h0 => hpx ((hsupp x).mpr h0)
                have hpp : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
                have hqp : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
                simp only [hpx, ↓reduceIte]
                have hl := Real.log_le_sub_one_of_pos
                  (show 0 < (markovStep R p y * q x) / (markovStep R q y * p x) by positivity)
                have hsp : Real.log ((markovStep R p y * q x) / (markovStep R q y * p x)) =
                    Real.log (markovStep R p y / markovStep R q y) - Real.log (p x / q x) := by
                  rw [Real.log_div (by positivity) (by positivity),
                    Real.log_mul hppos.ne' hqp.ne', Real.log_mul hqpos.ne' hpp.ne',
                    Real.log_div hppos.ne' hqpos.ne', Real.log_div hpp.ne' hqp.ne']
                  ring
                rw [hsp] at hl
                have hm := mul_le_mul_of_nonneg_left hl (mul_nonneg hpp.le (hRnn x y))
                have hc : p x * R x y * ((markovStep R p y * q x) / (markovStep R q y * p x) - 1) =
                    (markovStep R p y / markovStep R q y) * (q x * R x y) - p x * R x y := by
                  field_simp [hpp.ne', hqpos.ne']
                linarith
            have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm' x
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
            have hl1 : ∑ x : α, (if p x = 0 then (0 : ℝ) else
                p x * R x y * Real.log (markovStep R p y / markovStep R q y)) =
                markovStep R p y * Real.log (markovStep R p y / markovStep R q y) := by
              have : ∀ x : α, (if p x = 0 then (0 : ℝ) else
                  p x * R x y * Real.log (markovStep R p y / markovStep R q y)) =
                  p x * R x y * Real.log (markovStep R p y / markovStep R q y) := fun x => by
                by_cases h : p x = 0 <;> simp [h]
              simp_rw [this, ← Finset.sum_mul]; rfl
            rw [hl1] at hsum
            have hr0 : (markovStep R p y / markovStep R q y) * (∑ x : α, q x * R x y) -
                ∑ x : α, p x * R x y = 0 := by
              change (markovStep R p y / markovStep R q y) * markovStep R q y - markovStep R p y = 0
              field_simp [hqpos.ne']; ring
            linarith
        calc klDiv (markovStep R p) (markovStep R q)
            ≤ ∑ y : α, ∑ x : α, R x y * klTerm (p x) (q x) := Finset.sum_le_sum fun y _ => hpoint y
          _ = ∑ x : α, ∑ y : α, R x y * klTerm (p x) (q x) := Finset.sum_comm
          _ = ∑ x : α, (∑ y : α, R x y) * klTerm (p x) (q x) :=
              Finset.sum_congr rfl fun x _ => (Finset.sum_mul ..).symm
          _ = klDiv p q := by simp_rw [hRrow, one_mul]; rfl
      have hterm : ∀ y : α, klTerm (markovStep K p y) (markovStep K q y) ≤
          (1 - a) * klTerm (markovStep R p y) (markovStep R q y) := by
        intro y
        rw [hdecomp p hsp y, hdecomp q hsq y]
        by_cases hqz : markovStep R q y = 0
        · have hpz : markovStep R p y = 0 := Finset.sum_eq_zero fun x _ => by
            have h := (Finset.sum_eq_zero_iff_of_nonneg
              (fun z _ => mul_nonneg (hq z) (hRnn z y))).mp hqz x (Finset.mem_univ x)
            rcases mul_eq_zero.mp h with hqx | hrx
            · simp [(hsupp x).mpr hqx]
            · simp [hrx]
          rw [hpz, hqz, mul_zero, add_zero]
          unfold klTerm
          by_cases hνz : ν y = 0
          · simp [hνz]
          · simp [mul_ne_zero hα0.ne' hνz]
        · have hqpos : 0 < markovStep R q y :=
            lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_nonneg (hq x) (hRnn x y)) (Ne.symm hqz)
          have hpnn : 0 ≤ markovStep R p y :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hRnn x y)
          by_cases hνz : ν y = 0
          · simp only [hνz, mul_zero, zero_add]
            unfold klTerm
            by_cases hpz : markovStep R p y = 0
            · simp [hpz]
            · simp only [mul_ne_zero h1ma_pos.ne' hpz, hpz, ↓reduceIte]
              rw [mul_div_mul_left _ _ h1ma_pos.ne']
              exact le_of_eq (by ring)
          · have hνp : 0 < ν y := lt_of_le_of_ne (hνnn y) (Ne.symm hνz)
            have hconv := klTerm_convex_pair hνp.le hpnn hνp hqpos hα0.le hα1.le
            have hself : klTerm (ν y) (ν y) = 0 := by simp [klTerm, hνp.ne']
            rw [hself, mul_zero, zero_add] at hconv
            exact hconv
      calc klDiv (markovStep K p) (markovStep K q)
          ≤ ∑ y : α, (1 - a) * klTerm (markovStep R p y) (markovStep R q y) :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (1 - a) * klDiv (markovStep R p) (markovStep R q) := (Finset.mul_sum ..).symm
        _ ≤ (1 - a) * klDiv p q := mul_le_mul_of_nonneg_left hRmono h1ma_pos.le
    have hsupp_pres : ∀ p q : α → ℝ,
        (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → (∀ x, p x = 0 ↔ q x = 0) →
        ∀ y, markovStep K p y = 0 ↔ markovStep K q y = 0 := by
      intro p q hp hq hsupp y
      constructor
      · intro hpz
        refine Finset.sum_eq_zero fun x _ => ?_
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => mul_nonneg (hp z) (hKnn z y))).mp hpz x (Finset.mem_univ x)
        rcases mul_eq_zero.mp h with hpx | hkx
        · simp [(hsupp x).mp hpx]
        · simp [hkx]
      · intro hqz
        refine Finset.sum_eq_zero fun x _ => ?_
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => mul_nonneg (hq z) (hKnn z y))).mp hqz x (Finset.mem_univ x)
        rcases mul_eq_zero.mp h with hqx | hkx
        · simp [(hsupp x).mpr hqx]
        · simp [hkx]
    intro p q hp hq hsp hsq T
    have hinv : ∀ t : ℕ,
        (∀ x, 0 ≤ (markovStep K)^[t] p x) ∧
        (∀ x, 0 ≤ (markovStep K)^[t] q x) ∧
        (∀ x, (markovStep K)^[t] p x = 0 ↔ (markovStep K)^[t] q x = 0) ∧
        (∑ x, (markovStep K)^[t] p x = 1) ∧
        (∑ x, (markovStep K)^[t] q x = 1) ∧
        klDiv ((markovStep K)^[t] p) ((markovStep K)^[t] q) ≤ (1 - a) ^ t * klDiv p q := by
      intro t
      induction t with
      | zero =>
        exact ⟨fun x => (hp x).le, fun x => (hq x).le,
          fun x => ⟨fun h => False.elim ((hp x).ne' h), fun h => False.elim ((hq x).ne' h)⟩,
          hsp, hsq, by simp⟩
      | succ t ih =>
        rcases ih with ⟨hpt, hqt, hst, hspt, hsqt, hkl⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hpt x) (hKnn x y),
          fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hqt x) (hKnn x y),
          hsupp_pres _ _ hpt hqt hst,
          hsum_pres _ hspt, hsum_pres _ hsqt, ?_⟩
        calc klDiv (markovStep K ((markovStep K)^[t] p)) (markovStep K ((markovStep K)^[t] q))
            ≤ (1 - a) * klDiv ((markovStep K)^[t] p) ((markovStep K)^[t] q) :=
              hstep1_supp _ _ hpt hqt hst hspt hsqt
          _ ≤ (1 - a) * ((1 - a) ^ t * klDiv p q) := mul_le_mul_of_nonneg_left hkl h1ma_pos.le
          _ = (1 - a) ^ (t + 1) * klDiv p q := by rw [pow_succ]; ring
    exact (hinv T).2.2.2.2.2
  have hddpm1 : ∀ β μ v : ℝ, 0 < β → β < 1 → 0 < v →
      gaussKL (Real.sqrt (1 - β) * μ) ((1 - β) * v + β) ≤ (1 - β) * gaussKL μ v := by
    intro β μ v hβ0 hβ1 hv0
    unfold gaussKL
    have h1mb : 0 < 1 - β := by linarith
    have hsq : (Real.sqrt (1 - β) * μ) ^ 2 = (1 - β) * μ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mb.le]
    have hconc : (1 - β) * Real.log v ≤ Real.log ((1 - β) * v + β) := by
      have hv1 : 0 < (1 - β) * v + β := by nlinarith
      have h := strictConcaveOn_log_Ioi.concaveOn.2 hv0 (show (0 : ℝ) < 1 by norm_num)
        h1mb.le hβ0.le (by ring)
      simpa using h
    rw [hsq]
    linarith
  refine ⟨hstep1, ?_, hddpm1, ?_⟩
  · -- Iterated Markov KL contraction & tendsto 0
    intro p q hp hq hsp hsq
    have hbd := hstep_iter p q hp hq hsp hsq
    refine ⟨hbd, ?_⟩
    have hnn : ∀ T : ℕ, 0 ≤ klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) := by
      -- Prove via klTerm_nonneg_sub with support equality
      intro T
      have hinv : (∀ x, 0 ≤ (markovStep K)^[T] p x) ∧ (∀ x, 0 ≤ (markovStep K)^[T] q x) ∧
          (∀ x, (markovStep K)^[T] p x = 0 ↔ (markovStep K)^[T] q x = 0) ∧
          (∑ x, (markovStep K)^[T] p x = 1) ∧ (∑ x, (markovStep K)^[T] q x = 1) := by
        induction T with
        | zero => exact ⟨fun x => (hp x).le, fun x => (hq x).le,
            fun x => ⟨fun h => False.elim ((hp x).ne' h), fun h => False.elim ((hq x).ne' h)⟩, hsp, hsq⟩
        | succ t ih =>
          rcases ih with ⟨hpt, hqt, hst, hspt, hsqt⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hpt x) (hKnn x y),
            fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hqt x) (hKnn x y), ?_, ?_, ?_⟩
          · intro y; constructor
            · intro hpz; refine Finset.sum_eq_zero fun x _ => ?_
              rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
                (fun z _ => mul_nonneg (hpt z) (hKnn z y))).mp hpz x (Finset.mem_univ x)) with h | h
              · simp [(hst x).mp h]
              · simp [h]
            · intro hqz; refine Finset.sum_eq_zero fun x _ => ?_
              rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
                (fun z _ => mul_nonneg (hqt z) (hKnn z y))).mp hqz x (Finset.mem_univ x)) with h | h
              · simp [(hst x).mpr h]
              · simp [h]
          · unfold markovStep; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hKrow, mul_one]; exact hspt
          · unfold markovStep; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hKrow, mul_one]; exact hsqt
      rcases hinv with ⟨hpt, hqt, hst, hspt, hsqt⟩
      have hterm : ∀ x, (markovStep K)^[T] p x - (markovStep K)^[T] q x ≤
          klTerm ((markovStep K)^[T] p x) ((markovStep K)^[T] q x) := fun x => by
        by_cases hqz : (markovStep K)^[T] q x = 0
        · simp [(hst x).mpr hqz, hqz, klTerm]
        · exact klTerm_nonneg_sub (hpt x) (lt_of_le_of_ne (hqt x) (Ne.symm hqz))
      have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
      rw [Finset.sum_sub_distrib, hspt, hsqt, sub_self] at h
      exact h
    have hupper : Tendsto (fun T : ℕ => (1 - a) ^ T * klDiv p q) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1ma_pos.le (by linarith)).mul_const _
    exact squeeze_zero hnn hbd hupper
  · -- Iterated DDPM Gaussian KL contraction & tendsto 0
    intro β μ₀ v₀ hβ0 hβ1 hv₀ step
    have h1mb : 0 < 1 - β := by linarith
    have hiter : ∀ T : ℕ, 0 < (step^[T] (μ₀, v₀)).2 ∧
        gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2 ≤ (1 - β) ^ T * gaussKL μ₀ v₀ := by
      intro T
      induction T with
      | zero => exact ⟨hv₀, by simp⟩
      | succ T ih =>
        rw [Function.iterate_succ_apply']
        have hv' : 0 < (step (step^[T] (μ₀, v₀))).2 := by dsimp [step]; nlinarith [ih.1]
        refine ⟨hv', ?_⟩
        calc gaussKL (step (step^[T] (μ₀, v₀))).1 (step (step^[T] (μ₀, v₀))).2
            ≤ (1 - β) * gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2 :=
              hddpm1 β _ _ hβ0 hβ1 ih.1
          _ ≤ (1 - β) * ((1 - β) ^ T * gaussKL μ₀ v₀) := mul_le_mul_of_nonneg_left ih.2 h1mb.le
          _ = (1 - β) ^ (T + 1) * gaussKL μ₀ v₀ := by rw [pow_succ]; ring
    have hnn : ∀ T : ℕ, 0 ≤ gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2 := fun T => by
      unfold gaussKL
      have hlog := Real.log_le_sub_one_of_pos (hiter T).1
      nlinarith [sq_nonneg (step^[T] (μ₀, v₀)).1]
    have hbd : ∀ T : ℕ, gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2 ≤
        (1 - β) ^ T * gaussKL μ₀ v₀ := fun T => (hiter T).2
    have hupper : Tendsto (fun T : ℕ => (1 - β) ^ T * gaussKL μ₀ v₀) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1mb.le (by linarith)).mul_const _
    exact ⟨hbd, squeeze_zero hnn hbd hupper⟩

/-! ### Part 5: Concrete Numerical Separation Witness -/

theorem test_time_scaling_m39_witness :
    -- (1) p = 1/2, H = 6, η = 1/4: BoN needs N ≥ 48 (step budget ≥ 288); PRM B = 7 succeeds (budget 42)
    (∀ N : ℕ, 3 / 4 ≤ bonSuccess (1 / 2) 6 N → 48 ≤ N ∧ 288 ≤ N * 6) ∧
    (3 / 4 < prmSuccess (1 / 2) 6 7 ∧ 7 * 6 = 42) ∧
    -- (2) Equal budget p = 1/2, H = 2, B = 2: PRM 9/16 > BoN 7/16
    (bonSuccess (1 / 2) 2 2 = 7 / 16 ∧ prmSuccess (1 / 2) 2 2 = 9 / 16) ∧
    -- (3) CoT α = 1/10, β = 1/5: equilibrium 2/3 > 1/2 vs uncorrectable (9/10)^10 < 2/3
    (Tendsto (cotAcc (1 / 10) (1 / 5) 0) atTop (nhds (2 / 3)) ∧
      cotAcc (1 / 10) (1 / 5) 0 1 = 1 / 5 ∧
      cotAcc (1 / 10) 0 1 10 = (9 / 10) ^ 10 ∧
      cotAcc (1 / 10) 0 1 10 < 2 / 3) ∧
    -- (4) Binary noisy verifier: informative 9/11 ∈ (1/2, 1) vs inverted 2/5 < 1/2
    (verifierPrecision (1 / 2) (1 / 10) (1 / 5) = 9 / 11 ∧
      verifierPrecision (1 / 2) (3 / 5) (3 / 5) = 2 / 5 ∧
      bonNoisyAcc (1 / 2) (3 / 5) (3 / 5) 2 < 1 / 2) ∧
    -- (5) 3-type Goodhart Best-of-N (q = 1/2, ε = 1/10): rises 1/2 → 65/100, then collapses < 1/2 → 0
    (bonHackAcc (1 / 2) (1 / 10) 1 = 1 / 2 ∧
      bonHackAcc (1 / 2) (1 / 10) 2 = 65 / 100 ∧
      bonHackAcc (1 / 2) (1 / 10) 10 < 1 / 2 ∧
      Tendsto (bonHackAcc (1 / 2) (1 / 10)) atTop (nhds 0)) ∧
    -- (6) 2-state Markov diffusion (α = 1/2) & DDPM (β = 1/4) exact exponential KL contraction
    (let K : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     ∀ p q : Fin 2 → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
       ∀ T : ℕ, klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) ≤ (1 / 2) ^ T * klDiv p q) ∧
    (∀ μ v : ℝ, 0 < v →
      gaussKL (Real.sqrt (3 / 4) * μ) ((3 / 4) * v + 1 / 4) ≤ (3 / 4) * gaussKL μ v) := by
  have hm := bestOfN_vs_prm_tree_search_scaling (1 / 2) (1 / 4) 0 0 6
    (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cot_error_vs_self_correction_phase_transition (1 / 10) (1 / 5) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgh := imperfect_verifier_best_of_n_goodhart_ceiling (1 / 2) 0 (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let K : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
  let ν : Fin 2 → ℝ := fun _ => 1 / 2
  have hdiff := discrete_markov_diffusion_kl_contraction K ν (1 / 2)
    (by norm_num) (by norm_num)
    (fun _ => by norm_num)
    (by simp [ν])
    (fun i => by fin_cases i <;> simp [Fin.sum_univ_two, K] <;> norm_num)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [K, ν] <;> norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    have hlow : (1 - 1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ 6)⁻¹) ≤ (N : ℝ) := hm.1 N (by linarith)
    norm_num at hlow
    have hN48 : 48 ≤ N := by exact_mod_cast hlow
    exact ⟨hN48, by omega⟩
  · exact ⟨by unfold prmSuccess; norm_num, by norm_num⟩
  · exact ⟨by unfold bonSuccess; norm_num, by unfold prmSuccess; norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert hc.2.2.1 using 2; norm_num
    · simp [cotAcc]
    · have hz := (cot_error_vs_self_correction_phase_transition (1 / 10) (1 / 5) 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.1 10
      rw [hz]; norm_num
    · have hz := (cot_error_vs_self_correction_phase_transition (1 / 10) (1 / 5) 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.1 10
      rw [hz]
      norm_num
  · refine ⟨by unfold verifierPrecision; norm_num, by unfold verifierPrecision; norm_num, ?_⟩
    unfold bonNoisyAcc; norm_num
  · refine ⟨by unfold bonHackAcc; norm_num, by unfold bonHackAcc; norm_num, ?_, ?_⟩
    · unfold bonHackAcc; norm_num
    · exact (hgh.2.2.2.2.2.2.2.2.2.2 (by norm_num)).2.2.2.1
  · dsimp only
    intro p q hp hq hsp hsq T
    convert (hdiff.2.1 p q hp hq hsp hsq).1 T using 2
    norm_num
  · intro μ v hv
    convert hdiff.2.2.1 (1 / 4) μ v (by norm_num) (by norm_num) hv using 2 <;> norm_num

end TheoryLab.NNSubRiemannian.M39
