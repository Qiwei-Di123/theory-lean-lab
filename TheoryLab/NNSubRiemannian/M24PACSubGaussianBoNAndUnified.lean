import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A23SoftmaxJacobianSparsemaxAndRMS
import TheoryLab.NNSubRiemannian.D23HoeffdingChernoffAndGibbs
import TheoryLab.NNSubRiemannian.O24PPOMuonNuclearAndHedge

/-!
# M24 (`M13 × M16 × M22 × M23 × D23 × O24 × A23` | Deepens `M-1`, `M-4`, `M-5` — closes Round 15):
# Finite-Class `PAC` Generalization Sample Complexity, Sub-Gaussian `Best-of-N` Expected-Reward Ceiling & Unified Round-15 Post-Training Certificate

Closes Round 15 (`A23 → O24 → D23 → M24`) by uniting `D23`, `O24`, and `A23`:

1. **Finite-Class `PAC` Union-Bound Sample Complexity Law (`pac_finite_class_sample_complexity`)**:
   - Reuses `D23.hoeffding_chernoff_tail_and_iid_mgf`.
   - For ANY `H ≥ 1, K ≥ 1, n ≥ 1`, positive `p ∈ Δ_K`, losses `ℓ : Fin H → Fin K → ℝ` bounded in `[a, b]`
     (`a < b`), `ε > 0`, `δ ∈ (0, 1)`, if
     **`(b - a) ^ 2 * (Real.log (2 * H) + Real.log (1 / δ)) / (2 * ε ^ 2) ≤ n`**:
     - Sum of per-hypothesis two-sided tails: **`∑ h : Fin H, P_n(|L̂_n(h) - L(h)| ≥ ε) ≤ δ`**;
     - Exact union-bound bad-event probability:
       **`∑_{x : ∃ h, ε ≤ |L̂_n(h, x) - L(h)|} ∏_j p(x_j) ≤ δ`**!

2. **Exact Sub-Gaussian `Best-of-N` (`BoN`) Expected-Reward Ceiling (`subgaussian_bon_expected_reward_ceiling`)**:
   - Reuses `D23.discrete_hoeffding_lemma`.
   - For ANY `K ≥ 1, N ≥ 2`, strictly positive `q ∈ Δ_K`, bounded reward `r ∈ [a, b]` (`a < b`),
     mean `μ = E_q[r]`, and `M(x) = max_{j ∈ Fin N} r(x_j)` on `Fin N → Fin K`:
     - Exact lower bound: **`μ ≤ E_{q^⊗N}[M]`**;
     - Exact sub-Gaussian `√(log N)` ceiling:
       **`E_{q^⊗N}[M] ≤ μ + (b - a) * Real.sqrt (Real.log N / 2)`**!

3. **Unified Round-15 `Softmax-Lip × PPO × Hedge × RLHF-Gibbs` Certificate (`unified_round15_rlhf_certificate`)**:
   - Composes `A23.softmax_jacobian_popoviciu_bound`, `O24.ppo_clipped_surrogate_trust_region`,
     `O24.hedge_optimal_sqrt_regret`, and `D23.boltzmann_gibbs_free_energy_hoeffding`.

4. **Concrete Quantitative Witnesses (`pac_bon_unified_m24_witness`)**:
   - Concrete `PAC` (`H = 8, ε = 1/2, δ = 1/10, b - a = 1, n = 12`, proving `2 * (log 16 + log 10) ≤ 12` via `exp 1 > 2.718`!);
   - Concrete `Best-of-N` (`N = 2` Rademacher exact `E[max] = 1/2 ≤ √(2 log 2)` and `N = 16` `0 ≤ E[max] ≤ √(2 log 16)`);
   - Unified Round-15 post-training certificate (`1/2`, `12/5`, `√(8 log 4)`, `∈ [0, 1/2]`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Finite-Class `PAC` Union-Bound Sample Complexity Law (`D23 × M23`) -/

section PACBound

/-- **M24 Theorem 1 (Finite-Class `PAC` Uniform-Convergence Sample Complexity)**:
Reusing `D23.hoeffding_chernoff_tail_and_iid_mgf`, for ANY `H ≥ 1, K ≥ 1, n ≥ 1`, positive `p ∈ Δ_K`,
bounded losses `ℓ : Fin H → Fin K → ℝ` in `[a, b]` (`a < b`), `ε > 0`, `δ ∈ (0, 1)`, and
`(b - a) ^ 2 * (log (2 * H) + log (1 / δ)) / (2 * ε ^ 2) ≤ n`:
1. `∑ h : Fin H, P_n(|L̂_n(h) - L(h)| ≥ ε) ≤ δ`;
2. `P_n(∃ h : Fin H, |L̂_n(h) - L(h)| ≥ ε) ≤ δ`! -/
theorem pac_finite_class_sample_complexity {H K n : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p : Fin K → ℝ) (ℓ : Fin H → Fin K → ℝ) (a b ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hab : a < b) (hℓ : ∀ h i, a ≤ ℓ h i ∧ ℓ h i ≤ b)
    (hε : 0 < ε) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H : ℝ)) + Real.log (1 / δ)) / (2 * ε ^ 2) ≤ (n : ℝ)) :
    let μ : Fin H → ℝ := fun h => ∑ i : Fin K, p i * ℓ h i
    let emp : Fin H → (Fin n → Fin K) → ℝ := fun h x => (∑ j : Fin n, ℓ h (x j)) / (n : ℝ)
    let w : (Fin n → Fin K) → ℝ := fun x => ∏ j : Fin n, p (x j)
    (∑ h : Fin H, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |emp h x - μ h|), w x ≤ δ) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ∃ h : Fin H, ε ≤ |emp h x - μ h|), w x ≤ δ) := by
  intro μ emp w
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hba_pos : 0 < b - a := by linarith
  have hw_nn : ∀ x : Fin n → Fin K, 0 ≤ w x := fun x => Finset.prod_nonneg fun j _ => (hp (x j)).le
  have hper_h : ∀ h : Fin H,
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |emp h x - μ h|), w x ≤ δ / (H : ℝ) := by
    intro h
    have hd23 := (hoeffding_chernoff_tail_and_iid_mgf hK hn p (ℓ h) a b ε hp hsp hab (hℓ h) hε).2.2.2
    have hmul : (b - a) ^ 2 * (Real.log (2 * (H : ℝ)) + Real.log (1 / δ)) ≤ 2 * (n : ℝ) * ε ^ 2 := by
      have hpos2 : 0 < 2 * ε ^ 2 := by positivity
      have := (div_le_iff₀ hpos2).mp hsamp
      linarith
    have hexp_arg : -2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2 ≤ Real.log (δ / (2 * (H : ℝ))) := by
      have hba2 : 0 < (b - a) ^ 2 := sq_pos_of_pos hba_pos
      have hlog_eq : Real.log (δ / (2 * (H : ℝ))) = -(Real.log (2 * (H : ℝ)) + Real.log (1 / δ)) := by
        rw [Real.log_div hδ0.ne' (by positivity), one_div, Real.log_inv]; ring
      rw [hlog_eq]
      have hdiv : Real.log (2 * (H : ℝ)) + Real.log (1 / δ) ≤ 2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2 :=
        (le_div_iff₀ hba2).mpr (by linarith)
      have hrhs : -(2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) = -2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2 := by ring
      linarith
    have h2exp : 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) ≤ δ / (H : ℝ) := by
      calc 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2)
          ≤ 2 * Real.exp (Real.log (δ / (2 * (H : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
        _ = 2 * (δ / (2 * (H : ℝ))) := by rw [Real.exp_log (by positivity)]
        _ = δ / (H : ℝ) := by field_simp [hHpos.ne']
    exact le_trans hd23 h2exp
  have hsum_le : ∑ h : Fin H,
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |emp h x - μ h|), w x ≤ δ := by
    calc _ ≤ ∑ _h : Fin H, δ / (H : ℝ) := Finset.sum_le_sum fun h _ => hper_h h
      _ = (H : ℝ) * (δ / (H : ℝ)) := by simp [Finset.sum_const]
      _ = δ := mul_div_cancel₀ δ hHpos.ne'
  have hunion_le : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ∃ h : Fin H, ε ≤ |emp h x - μ h|), w x ≤
      ∑ h : Fin H, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |emp h x - μ h|), w x := by
    have hrhs : ∑ h : Fin H, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |emp h x - μ h|), w x =
        ∑ x : Fin n → Fin K, ∑ h : Fin H, if ε ≤ |emp h x - μ h| then w x else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hrhs, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hex : ∃ h : Fin H, ε ≤ |emp h x - μ h|
    · rw [if_pos hex]
      rcases hex with ⟨h₀, hh₀⟩
      calc w x = (if ε ≤ |emp h₀ x - μ h₀| then w x else 0) := by rw [if_pos hh₀]
        _ ≤ ∑ h : Fin H, if ε ≤ |emp h x - μ h| then w x else 0 :=
            Finset.single_le_sum (f := fun h : Fin H => if ε ≤ |emp h x - μ h| then w x else 0)
              (fun h _ => by dsimp only; split_ifs <;> linarith [hw_nn x]) (Finset.mem_univ h₀)
    · rw [if_neg hex]
      exact Finset.sum_nonneg fun h _ => by split_ifs <;> linarith [hw_nn x]
  exact ⟨hsum_le, le_trans hunion_le hsum_le⟩

end PACBound

/-! ### 2. Exact Sub-Gaussian `Best-of-N` Expected-Reward Ceiling (`M13 × D23`) -/

section SubGaussianBoN

/-- **M24 Theorem 2 (Exact Sub-Gaussian `Best-of-N` Expected-Reward Ceiling)**:
Reusing `D23.discrete_hoeffding_lemma`:
For ANY `K ≥ 1`, `N ≥ 2`, strictly positive `q ∈ Δ_K`, bounded reward `r ∈ [a, b]` (`a < b`),
mean `μ = ∑ q_i r_i`, and `M(x) = max_{j ∈ Fin N} r(x_j)` on `Fin N → Fin K`:
1. Exact lower bound: **`μ ≤ E_{q^⊗N}[M]`**;
2. Exact sub-Gaussian `√(log N)` ceiling:
   **`E_{q^⊗N}[M] ≤ μ + (b - a) * Real.sqrt (Real.log N / 2)`**! -/
theorem subgaussian_bon_expected_reward_ceiling {K N : ℕ} (hK : 1 ≤ K) (hN : 2 ≤ N)
    (q r : Fin K → ℝ) (a b : ℝ) (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hab : a < b) (hr : ∀ i : Fin K, a ≤ r i ∧ r i ≤ b) :
    let hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let μ := ∑ i : Fin K, q i * r i
    let w : (Fin N → Fin K) → ℝ := fun x => ∏ j : Fin N, q (x j)
    let M : (Fin N → Fin K) → ℝ := fun x => Finset.univ.sup' hNne (fun j => r (x j))
    μ ≤ ∑ x : Fin N → Fin K, w x * M x ∧
    ∑ x : Fin N → Fin K, w x * M x ≤ μ + (b - a) * Real.sqrt (Real.log (N : ℝ) / 2) := by
  intro hNne μ w M
  have hba_pos : 0 < b - a := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hw_pos : ∀ x : Fin N → Fin K, 0 < w x := fun x => Finset.prod_pos fun j _ => hq (x j)
  have hsw : ∑ x : Fin N → Fin K, w x = 1 := by
    dsimp only [w]; rw [← Fintype.prod_sum]; simp [hsq]
  have hmarg : ∀ (j₀ : Fin N) (f : Fin K → ℝ),
      ∑ x : Fin N → Fin K, w x * f (x j₀) = ∑ i : Fin K, q i * f i := by
    intro j₀ f
    have hfac : ∑ x : Fin N → Fin K, w x * f (x j₀) =
        ∏ j : Fin N, ∑ i : Fin K, q i * (if j = j₀ then f i else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib]
      dsimp only [w]; congr 1
      simp [Finset.prod_ite_eq']
    rw [hfac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hother : ∏ j ∈ Finset.univ.erase j₀, ∑ i : Fin K, q i * (if j = j₀ then f i else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [hne, hsq]
    rw [hother, mul_one]; simp
  -- 1. Lower bound μ ≤ E[M]
  have hlo : μ ≤ ∑ x : Fin N → Fin K, w x * M x := by
    let j₀ : Fin N := ⟨0, by omega⟩
    calc μ = ∑ x : Fin N → Fin K, w x * r (x j₀) := (hmarg j₀ r).symm
      _ ≤ ∑ x : Fin N → Fin K, w x * M x :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin N => r (x j)) (Finset.mem_univ j₀))
              (hw_pos x).le
  -- 2. Sub-Gaussian upper bound
  set t := Real.sqrt (8 * Real.log (N : ℝ)) / (b - a)
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (by positivity)) hba_pos
  have hEexp_pos : 0 < ∑ x : Fin N → Fin K, w x * Real.exp (t * M x) :=
    Finset.sum_pos (fun x _ => mul_pos (hw_pos x) (Real.exp_pos _)) ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  set Eexp := ∑ x : Fin N → Fin K, w x * Real.exp (t * M x)
  -- Jensen: t * E[M] ≤ log E[exp(t M)]
  have hjensen : t * ∑ x : Fin N → Fin K, w x * M x ≤ Real.log Eexp := by
    have hg : ∑ x : Fin N → Fin K, w x * Real.log (Real.exp (t * M x) / Eexp) ≤
        ∑ x : Fin N → Fin K, w x * (Real.exp (t * M x) / Eexp - 1) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos _) hEexp_pos)) (hw_pos x).le
    have hrhs : ∑ x : Fin N → Fin K, w x * (Real.exp (t * M x) / Eexp - 1) = 0 := by
      have : ∀ x : Fin N → Fin K, w x * (Real.exp (t * M x) / Eexp - 1) =
          w x * Real.exp (t * M x) / Eexp - w x := fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, ← Finset.sum_div,
        div_self hEexp_pos.ne', hsw, sub_self]
    have hlhs : ∑ x : Fin N → Fin K, w x * Real.log (Real.exp (t * M x) / Eexp) =
        t * (∑ x : Fin N → Fin K, w x * M x) - Real.log Eexp := by
      have : ∀ x : Fin N → Fin K, w x * Real.log (Real.exp (t * M x) / Eexp) =
          t * (w x * M x) - w x * Real.log Eexp := fun x => by
        rw [Real.log_div (Real.exp_pos _).ne' hEexp_pos.ne', Real.log_exp]; ring
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hsw, one_mul]
    linarith
  -- Union bound: E[exp(t M)] ≤ N * E_q[exp(t r)]
  have hEexp_le : Eexp ≤ (N : ℝ) * ∑ i : Fin K, q i * Real.exp (t * r i) := by
    have hpt : ∀ x : Fin N → Fin K,
        Real.exp (t * M x) ≤ ∑ j : Fin N, Real.exp (t * r (x j)) := by
      intro x
      rcases Finset.exists_mem_eq_sup' hNne (fun j : Fin N => r (x j)) with ⟨j₀, hj₀, heq⟩
      have hMx : M x = r (x j₀) := heq
      rw [hMx]
      exact Finset.single_le_sum (f := fun j : Fin N => Real.exp (t * r (x j)))
        (fun j _ => (Real.exp_pos _).le) hj₀
    calc Eexp ≤ ∑ x : Fin N → Fin K, w x * ∑ j : Fin N, Real.exp (t * r (x j)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw_pos x).le
      _ = ∑ j : Fin N, ∑ x : Fin N → Fin K, w x * Real.exp (t * r (x j)) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ _j : Fin N, ∑ i : Fin K, q i * Real.exp (t * r i) :=
            Finset.sum_congr rfl fun j _ => hmarg j (fun i => Real.exp (t * r i))
      _ = (N : ℝ) * ∑ i : Fin K, q i * Real.exp (t * r i) := by simp [Finset.sum_const]
  have hZpos : 0 < ∑ i : Fin K, q i * Real.exp (t * r i) :=
    Finset.sum_pos (fun i _ => mul_pos (hq i) (Real.exp_pos _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlog_bd : Real.log Eexp ≤ Real.log (N : ℝ) + cgfVec q r t := by
    calc Real.log Eexp
        ≤ Real.log ((N : ℝ) * ∑ i : Fin K, q i * Real.exp (t * r i)) :=
          Real.log_le_log hEexp_pos hEexp_le
      _ = Real.log (N : ℝ) + cgfVec q r t := Real.log_mul hNpos.ne' hZpos.ne'
  have hhoeff := (discrete_hoeffding_lemma hK q r a b hq hsq hr).2.2 t
  have hdiv : ∑ x : Fin N → Fin K, w x * M x ≤
      μ + Real.log (N : ℝ) / t + t * (b - a) ^ 2 / 8 := by
    have hcomb : t * ∑ x : Fin N → Fin K, w x * M x ≤
        t * μ + Real.log (N : ℝ) + t ^ 2 * (b - a) ^ 2 / 8 := by linarith
    have hd := div_le_div_of_nonneg_right hcomb ht_pos.le
    rw [mul_div_cancel_left₀ _ ht_pos.ne'] at hd
    have hrhs : (t * μ + Real.log (N : ℝ) + t ^ 2 * (b - a) ^ 2 / 8) / t =
        μ + Real.log (N : ℝ) / t + t * (b - a) ^ 2 / 8 := by field_simp [ht_pos.ne']
    linarith
  have hopt_val : Real.log (N : ℝ) / t + t * (b - a) ^ 2 / 8 =
      (b - a) * Real.sqrt (Real.log (N : ℝ) / 2) := by
    have hsq_t : t ^ 2 = 8 * Real.log (N : ℝ) / (b - a) ^ 2 := by
      dsimp only [t]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hterm_eq : Real.log (N : ℝ) / t = t * (b - a) ^ 2 / 8 := by
      field_simp [ht_pos.ne']
      have : t ^ 2 * (b - a) ^ 2 = 8 * Real.log (N : ℝ) := by rw [hsq_t]; field_simp [hba_pos.ne']
      linarith
    have hsq_eq : (2 * (t * (b - a) ^ 2 / 8)) ^ 2 =
        ((b - a) * Real.sqrt (Real.log (N : ℝ) / 2)) ^ 2 := by
      rw [mul_pow (b - a), Real.sq_sqrt (by positivity)]
      calc (2 * (t * (b - a) ^ 2 / 8)) ^ 2
          = t ^ 2 * ((b - a) ^ 4 / 16) := by ring
        _ = (8 * Real.log (N : ℝ) / (b - a) ^ 2) * ((b - a) ^ 4 / 16) := by rw [hsq_t]
        _ = (b - a) ^ 2 * (Real.log (N : ℝ) / 2) := by field_simp [hba_pos.ne']; ring
    have hnn1 : 0 ≤ 2 * (t * (b - a) ^ 2 / 8) := by positivity
    have hnn2 : 0 ≤ (b - a) * Real.sqrt (Real.log (N : ℝ) / 2) := by positivity
    rw [hterm_eq]; nlinarith
  exact ⟨hlo, by linarith⟩

end SubGaussianBoN

/-! ### 3. Unified Round-15 Post-Training Certificate (`A23 × O24 × D23`) -/

section UnifiedRound15

/-- **M24 Theorem 3 (Unified Round-15 `Softmax-Lip × PPO × Hedge × RLHF-Gibbs` Certificate)**:
Composes `A23.softmax_jacobian_popoviciu_bound`, `O24.ppo_clipped_surrogate_trust_region`,
`O24.hedge_optimal_sqrt_regret`, and `D23.boltzmann_gibbs_free_energy_hoeffding`. -/
theorem unified_round15_rlhf_certificate {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T)
    {ε_ppo G β a b : ℝ} (hε0 : 0 < ε_ppo) (hε1 : ε_ppo < 1) (hG : 0 < G) (hβ : 0 < β)
    (z v q r : Fin K → ℝ) (vMin vMax : ℝ)
    (hv : ∀ i, vMin ≤ v i ∧ v i ≤ vMax)
    (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) :
    (Real.sqrt (∑ i : Fin K, (smaxJacApp (smaxVec z) v i) ^ 2) ≤
      (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2)) ∧
    (∀ ratio A : ℝ, 0 ≤ A → ppoClip ratio ε_ppo A ≤ (1 + ε_ppo) * A) ∧
    (let ηStar := Real.sqrt (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     Real.log (K : ℝ) / ηStar + (ηStar / 8) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2)) ∧
    (0 ≤ cgfVec q r β / β - ∑ i : Fin K, q i * r i ∧
      cgfVec q r β / β - ∑ i : Fin K, q i * r i ≤ β * (b - a) ^ 2 / 8) := by
  have hK1 : 1 ≤ K := by omega
  have ha23 := (softmax_jacobian_popoviciu_bound hK1 z v vMin vMax hv).2.2.2.2.2
  have ho_ppo := (ppo_clipped_surrogate_trust_region hε0 hε1).2.2.2.1
  have ho_h := (hedge_optimal_sqrt_regret hK hT hG).2.1.2.1
  have hd23 := boltzmann_gibbs_free_energy_hoeffding hK1 q r a b β hq hsq hr hβ
  exact ⟨ha23, fun ratio A hA => (ho_ppo ratio A hA).1, ho_h, hd23⟩

end UnifiedRound15

/-! ### 4. Concrete Quantitative Witnesses (`pac_bon_unified_m24_witness`) -/

section Witnesses

/-- **M24 Theorem 4 (Concrete Quantitative Witnesses — Round 15 Closure)**:
1. `PAC` (`H = 8, ε = 1/2, δ = 1/10, a = 0, b = 1, n = 12`):
   proves `160 < exp 6` via `Real.exp_one_gt_d9`, hence `2 * (log 16 + log 10) ≤ 12` and
   `P_12(∃ h, |L̂(h) - L(h)| ≥ 1/2) ≤ 1/10` for ANY bounded loss family `ℓ`!
2. `Best-of-N` (`K = 2`, Rademacher `q = (1/2, 1/2), r = (-1, 1)`):
   `N = 2` exact `E[max] = 1/2 ≤ √(2 log 2)` AND `N = 16` `0 ≤ E[max] ≤ √(2 log 16)`;
3. Unified Round-15 post-training certificate (`1/2`, `12/5`, `√(8 log 4)`, `∈ [0, 1/2]`)! -/
theorem pac_bon_unified_m24_witness :
    (∀ (ℓ : Fin 8 → Fin 2 → ℝ), (∀ h i, 0 ≤ ℓ h i ∧ ℓ h i ≤ 1) →
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let μ : Fin 8 → ℝ := fun h => ∑ i : Fin 2, p i * ℓ h i
      let emp : Fin 8 → (Fin 12 → Fin 2) → ℝ := fun h x => (∑ j : Fin 12, ℓ h (x j)) / 12
      ∑ x ∈ Finset.univ.filter (fun x : Fin 12 → Fin 2 => ∃ h : Fin 8, (1 / 2 : ℝ) ≤ |emp h x - μ h|),
        ∏ j : Fin 12, p (x j) ≤ 1 / 10) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let r : Fin 2 → ℝ := ![-1, 1]
     let h2 : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
     let h16 : (Finset.univ : Finset (Fin 16)).Nonempty := ⟨0, Finset.mem_univ _⟩
     (0 ≤ ∑ x : Fin 2 → Fin 2, (∏ j : Fin 2, q (x j)) * Finset.univ.sup' h2 (fun j => r (x j)) ∧
       ∑ x : Fin 2 → Fin 2, (∏ j : Fin 2, q (x j)) * Finset.univ.sup' h2 (fun j => r (x j)) ≤
         Real.sqrt (2 * Real.log 2)) ∧
     (0 ≤ ∑ x : Fin 16 → Fin 2, (∏ j : Fin 16, q (x j)) * Finset.univ.sup' h16 (fun j => r (x j)) ∧
       ∑ x : Fin 16 → Fin 2, (∏ j : Fin 16, q (x j)) * Finset.univ.sup' h16 (fun j => r (x j)) ≤
         Real.sqrt (2 * Real.log 16))) ∧
    (ppoClip (3 / 2) (1 / 5) 2 ≤ 12 / 5 ∧
     (let ηStar := Real.sqrt (8 * Real.log 4 / 16)
      Real.log 4 / ηStar + (ηStar / 8) * 16 = Real.sqrt (8 * Real.log 4)) ∧
     (0 ≤ cgfVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![-1, 1] : Fin 2 → ℝ) 1 ∧
      cgfVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![-1, 1] : Fin 2 → ℝ) 1 ≤ 1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ p μ emp
    have hlog_bd : (1 - 0 : ℝ) ^ 2 * (Real.log (2 * (8 : ℝ)) + Real.log (1 / (1 / 10))) /
        (2 * (1 / 2 : ℝ) ^ 2) ≤ (12 : ℝ) := by
      have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he6 : (160 : ℝ) ≤ Real.exp 6 := by
        have hpow : (2.71 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have hexp : (Real.exp 1) ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        linarith [show (160 : ℝ) ≤ (2.71 : ℝ) ^ 6 by norm_num]
      have hlog160 : Real.log 160 ≤ 6 := by
        calc Real.log 160 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) he6
          _ = 6 := Real.log_exp 6
      have hsum : Real.log (2 * (8 : ℝ)) + Real.log (1 / (1 / 10 : ℝ)) = Real.log 160 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      rw [hsum]
      have heq_f : (1 - 0 : ℝ) ^ 2 * Real.log 160 / (2 * (1 / 2 : ℝ) ^ 2) = 2 * Real.log 160 := by ring
      linarith
    have hp : ∀ i : Fin 2, 0 < p i := fun i => by fin_cases i <;> simp [p]
    have hsp : ∑ i : Fin 2, p i = 1 := by simp [p, Fin.sum_univ_two]; norm_num
    have hpac := (pac_finite_class_sample_complexity (H := 8) (K := 2) (n := 12)
      (by norm_num) (by norm_num) (by norm_num) p ℓ 0 1 (1 / 2) (1 / 10)
      hp hsp (by norm_num) hℓ (by norm_num) (by norm_num) (by norm_num) (by simpa using hlog_bd)).2
    exact hpac
  · dsimp only
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let r : Fin 2 → ℝ := ![-1, 1]
    have hq : ∀ i : Fin 2, 0 < q i := fun i => by fin_cases i <;> simp [q]
    have hsq : ∑ i : Fin 2, q i = 1 := by simp [q, Fin.sum_univ_two]; norm_num
    have hr : ∀ i : Fin 2, (-1 : ℝ) ≤ r i ∧ r i ≤ 1 := fun i => by fin_cases i <;> norm_num [r]
    have hμ : ∑ i : Fin 2, q i * r i = 0 := by simp [q, r, Fin.sum_univ_two]
    have hsq_eq : ∀ x : ℝ, (1 - -1 : ℝ) * Real.sqrt (x / 2) = Real.sqrt (2 * x) := fun x => by
      have : (1 - -1 : ℝ) * Real.sqrt (x / 2) = Real.sqrt 4 * Real.sqrt (x / 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
      rw [this, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have hb2 := subgaussian_bon_expected_reward_ceiling (K := 2) (N := 2) (by norm_num) (by norm_num)
      q r (-1) 1 hq hsq (by norm_num) hr
    have hb16 := subgaussian_bon_expected_reward_ceiling (K := 2) (N := 16) (by norm_num) (by norm_num)
      q r (-1) 1 hq hsq (by norm_num) hr
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hcast16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
    dsimp only at hb2 hb16
    rw [hμ, hcast2, zero_add, hsq_eq] at hb2
    rw [hμ, hcast16, zero_add, hsq_eq] at hb16
    exact ⟨hb2, hb16⟩
  · have hu := unified_round15_rlhf_certificate (K := 4) (T := 16) (by norm_num) (by norm_num)
      (ε_ppo := 1 / 5) (G := 1) (β := 1) (a := -1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => 0) (fun _ => 0) (fun _ => 1 / 4) (fun _ => 0) 0 0
      (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => by norm_num)
      (by simp) (fun _ => ⟨by norm_num, by norm_num⟩)
    have hp := hu.2.1 (3 / 2) 2 (by norm_num)
    have hh := hu.2.2.1
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
    rw [h4, h16] at hh
    simp only [one_pow, mul_one, one_mul] at hh
    have hg := boltzmann_gibbs_free_energy_hoeffding (K := 2) (by norm_num)
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![-1, 1] : Fin 2 → ℝ) (-1) 1 1
      (fun i => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
      (fun i => by fin_cases i <;> norm_num) (by norm_num)
    have hμ0 : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * (![-1, 1] : Fin 2 → ℝ) i = 0 := by
      simp [Fin.sum_univ_two]
    rw [hμ0] at hg; norm_num at hg
    exact ⟨by linarith,
      by simpa [show (16 : ℝ) * Real.log 4 / 2 = 8 * Real.log 4 by ring] using hh,
      hg⟩

end Witnesses

end TheoryLab.NNSubRiemannian
