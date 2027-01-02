import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sign
import Mathlib.Tactic

/-!
# A60 (`A-5` | General `E`-Expert Upgrade of `A50`):
# Optimal-Transport Dual Potential for Arbitrary Top-1 MoE Load Balancing,
# Global All-`E` DeepSeek-V3 Proportional Bias-Balanced Convergence (`0 < γ < 2 β`),
# Sharp All-`E` Cyclic Single-Expert Collapse (`γ > E β`), and
# Same-Problem Proportional-vs-Sign Separation at `E = 3, β = 1, γ = 3/2`

Upgrades `A50.deepseek_bias_bal_top1_moe_global_conv` (`E = 2`) to **arbitrary `E ≥ 2` experts**
and **arbitrary `N ≥ 1` tokens / affinity matrices `s : Fin N → Fin E → ℝ`**:

1. **General Convex Optimal-Transport Potential (`otPotential`, `otPotential_subgradient`)**:
   For ALL `N, E ≥ 1`, ANY affinity matrix `s : Fin N → Fin E → ℝ`, ANY bias `b : Fin E → ℝ`,
   and ANY Top-1 routing `r : Fin N → Fin E` obeying `∀ i e, s i e + b e ≤ s i (r i) + b (r i)`
   (arbitrary tie-breaking!), `loadErr r e = empLoad r e - 1 / E` is an exact subgradient of
   `otPotential s b = (1 / N) ∑_i max_e (s_{i,e} + b_e) - (1 / E) ∑_e b_e`, with exact
   shift invariance, zero sum, sharp `‖loadErr r‖₂² ≤ 1 - 1 / E`, exact `∑ b_e` conservation
   for proportional updates, and `O(1 / T) + (γ / 2)(1 - 1 / E)` regret rate (`otPotential_prop_subgrad_rate`).
   By contrast, DeepSeek-V3's sign update has exact mean drift `+γ (E - 2)` under single-expert
   collapse (`signBiasStep_collapse_drift`).

2. **All-`E` Proportional Bias-Balanced Top-1 MoE Global Convergence (`cluster_prop_moe_global_conv`)**:
   On `E`-cluster orthogonal affinities `clusterAff β c e = β · δ_{c, e}` with alternating
   conflicting targets `altTarget c = (-1)^c`, for ALL `E ≥ 2`, ALL `β > 0`, ALL `0 < γ < 2 β`,
   ALL `0 < η < 2 E`, ALL `(b₀, w₀) ∈ ℝ^E × ℝ^E`, and **ANY** tie-breaking rule:
   - Exact coercivity `β · misFrac r ≤ ∑_e loadErr r e · b_e` (`cluster_loadErr_inner_ge`),
   - Exact variance-by-misroute bound `‖loadErr r‖₂² ≤ misFrac r` (`cluster_loadErr_normSq_le_misFrac`),
   - Exact equivalence `loadErr r = 0 ↔ ∀ c, r c = c` (`cluster_balanced_iff_specialized`),
   - Finite-time escape `T_esc ≤ ⌊E ‖b₀ - b̄₀ 1‖₂² / (γ (2 β - γ))⌋₊` into exact balanced load
     and 100% specialization forever, permanently freezing `b` and driving
     `L_t = (1 - η / E)^{2(t - T_esc)} L_{T_esc} → 0` and `w_t e → altTarget e`!

3. **Sharp All-`E` Cyclic Collapse Counterexample (`cluster_prop_moe_cyclic_collapse`)**:
   For ALL `E ≥ 2`, ALL `β > 0`, ALL `γ > E β`, starting from `b₀ e = (γ / E)(E - 1 - e)`,
   every token strictly routes to expert `t mod E` (unique argmax, independent of tie-breaking!),
   leaving `E - 1` experts dead at every step and trapping `L(b_t, w) ≥ 4 / 9` forever
   for ALL `w : Fin E → ℝ` (and `≥ 1 / 2` for even `E`, generalizing `A50`'s `E = 2, γ = 3`!).

4. **Same-Problem `E = 3, β = 1, γ = 3 / 2` Proportional-vs-Sign Separation**:
   `deepseek_sign_e3_two_cycle_counterexample` proves DeepSeek-V3's sign update traps `b₀ = (0, 3/2, 3/2)`
   in an exact 2-cycle `(0, 3/2, 3/2) ↔ (3/2, 0, 3/2)` with `L ≥ 1/3` forever for ALL `w : Fin 3 → ℝ`,
   while at the exact same `(E = 3, β = 1, γ = 3/2)`, `cluster_prop_moe_global_conv` converges globally
   to `L = 0` from EVERY `(b₀, w₀) ∈ ℝ³ × ℝ³`!

5. **Concrete Witness (`a60_multi_expert_bias_bal_witness`)**.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian.A60MultiExpertBiasBalMoE

/-! ### 1. General Convex Optimal-Transport Potential for Arbitrary Top-1 MoE -/

/-- Sum of squared coordinates on `Fin n → ℝ`. -/
def vNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, (v i) ^ 2

lemma vNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Predicate asserting `r : Fin N → Fin E` is a valid Top-1 routing under affinities `s` and bias `b`
(allows **arbitrary** tie-breaking). -/
def IsTop1Route {N E : ℕ} (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) (r : Fin N → Fin E) : Prop :=
  ∀ i : Fin N, ∀ e : Fin E, s i e + b e ≤ s i (r i) + b (r i)

/-- Empirical routing load of expert `e`. -/
noncomputable def empLoad {N E : ℕ} (r : Fin N → Fin E) (e : Fin E) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, if r i = e then (1 : ℝ) else 0

/-- Centered load error `load_e - 1 / E`. -/
noncomputable def loadErr {N E : ℕ} (r : Fin N → Fin E) (e : Fin E) : ℝ :=
  empLoad r e - 1 / (E : ℝ)

/-- Exact convex Kantorovich / Optimal-Transport dual potential for arbitrary `(N, E)` Top-1 MoE:
`f(b) = (1 / N) ∑_i max_e (s_{i,e} + b_e) - (1 / E) ∑_e b_e`. -/
noncomputable def otPotential {N E : ℕ} [NeZero E] (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    Finset.univ.sup' Finset.univ_nonempty (fun e : Fin E => s i e + b e) -
  (1 / (E : ℝ)) * ∑ e : Fin E, b e

lemma empLoad_nonneg {N E : ℕ} (r : Fin N → Fin E) (e : Fin E) : 0 ≤ empLoad r e := by
  unfold empLoad
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  split_ifs <;> norm_num

lemma empLoad_sum_one {N E : ℕ} (hN : 0 < N) (r : Fin N → Fin E) :
    ∑ e : Fin E, empLoad r e = 1 := by
  unfold empLoad
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ i : Fin N, ∑ e : Fin E, (if r i = e then (1 : ℝ) else 0) = 1 := fun i => by
    simp [Finset.sum_ite_eq]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNne]

lemma loadErr_sum_zero {N E : ℕ} (hN : 0 < N) (hE : 0 < E) (r : Fin N → Fin E) :
    ∑ e : Fin E, loadErr r e = 0 := by
  unfold loadErr
  rw [Finset.sum_sub_distrib, empLoad_sum_one hN r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  field_simp [hEne]; ring

lemma loadErr_normSq_le {N E : ℕ} (hN : 0 < N) (hE : 0 < E) (r : Fin N → Fin E) :
    vNormSq (loadErr r) ≤ 1 - 1 / (E : ℝ) := by
  have hsum_l : ∑ e : Fin E, empLoad r e = 1 := empLoad_sum_one hN r
  have hsq_le : ∑ e : Fin E, (empLoad r e) ^ 2 ≤ (∑ e : Fin E, empLoad r e) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => empLoad_nonneg r e
  have hexp : vNormSq (loadErr r) = ∑ e : Fin E, (empLoad r e) ^ 2 - 1 / (E : ℝ) := by
    unfold vNormSq loadErr
    have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
    calc ∑ e : Fin E, (empLoad r e - 1 / (E : ℝ)) ^ 2
        = ∑ e : Fin E, (empLoad r e) ^ 2 - (2 / (E : ℝ)) * (∑ e : Fin E, empLoad r e) +
            (E : ℝ) * (1 / (E : ℝ)) ^ 2 := by
          have hterm : ∀ e : Fin E, (empLoad r e - 1 / (E : ℝ)) ^ 2 =
              (empLoad r e) ^ 2 - (2 / (E : ℝ)) * empLoad r e + (1 / (E : ℝ)) ^ 2 :=
            fun e => by ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ e : Fin E, (empLoad r e) ^ 2 - 1 / (E : ℝ) := by
          rw [hsum_l]; field_simp [hEne]; ring
  rw [hexp]
  rw [hsum_l, one_pow] at hsq_le
  linarith

lemma otPotential_shift_invariant {N E : ℕ} [NeZero E]
    (hN : 0 < N) (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) (c : ℝ) :
    otPotential s (fun e => b e + c) = otPotential s b := by
  unfold otPotential
  have hsup : ∀ i : Fin N,
      Finset.univ.sup' Finset.univ_nonempty (fun e : Fin E => s i e + (b e + c)) =
      Finset.univ.sup' Finset.univ_nonempty (fun e : Fin E => s i e + b e) + c := fun i => by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun e _ => ?_
      have h := Finset.le_sup' (f := fun e : Fin E => s i e + b e) (Finset.mem_univ e)
      linarith
    · have hmem := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun e : Fin E => s i e + b e)
      obtain ⟨e0, _, he0⟩ := hmem
      have h := Finset.le_sup' (f := fun e : Fin E => s i e + (b e + c)) (Finset.mem_univ e0)
      linarith
  simp only [hsup, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne E)
  field_simp [hNne, hEne]; ring

/-- Exact convex subgradient inequality: `loadErr r ∈ ∂ otPotential s b` for ANY `(N, E, s, b)`
and ANY valid Top-1 routing `r` (zero tie-breaking or symmetry assumptions). -/
theorem otPotential_subgradient {N E : ℕ} [NeZero E]
    {s : Fin N → Fin E → ℝ} {b b' : Fin E → ℝ} {r : Fin N → Fin E}
    (hr : IsTop1Route s b r) :
    otPotential s b + ∑ e : Fin E, loadErr r e * (b' e - b e) ≤ otPotential s b' := by
  have hmax_eq : ∀ i : Fin N,
      Finset.univ.sup' Finset.univ_nonempty (fun e : Fin E => s i e + b e) =
      s i (r i) + b (r i) := fun i =>
    le_antisymm (Finset.sup'_le _ _ fun e _ => hr i e)
      (Finset.le_sup' (f := fun e : Fin E => s i e + b e) (Finset.mem_univ (r i)))
  have hsum_load : ∑ e : Fin E, empLoad r e * (b' e - b e) =
      (1 / (N : ℝ)) * ∑ i : Fin N, (b' (r i) - b (r i)) := by
    unfold empLoad
    calc ∑ e : Fin E, ((1 / (N : ℝ)) * ∑ i : Fin N, if r i = e then (1 : ℝ) else 0) * (b' e - b e)
        = (1 / (N : ℝ)) * ∑ e : Fin E, ∑ i : Fin N,
            (if r i = e then b' e - b e else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e : Fin E,
            (if r i = e then b' e - b e else 0) := by rw [Finset.sum_comm]
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, (b' (r i) - b (r i)) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Finset.sum_ite_eq]
  have hdot : ∑ e : Fin E, loadErr r e * (b' e - b e) =
      (1 / (N : ℝ)) * ∑ i : Fin N, (b' (r i) - b (r i)) -
      (1 / (E : ℝ)) * ∑ e : Fin E, (b' e - b e) := by
    unfold loadErr
    calc ∑ e : Fin E, (empLoad r e - 1 / (E : ℝ)) * (b' e - b e)
        = ∑ e : Fin E, empLoad r e * (b' e - b e) -
            (1 / (E : ℝ)) * ∑ e : Fin E, (b' e - b e) := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, (b' (r i) - b (r i)) -
            (1 / (E : ℝ)) * ∑ e : Fin E, (b' e - b e) := by
          rw [hsum_load]
  have hterm : ∑ i : Fin N, (s i (r i) + b' (r i)) ≤
      ∑ i : Fin N, Finset.univ.sup' Finset.univ_nonempty (fun e : Fin E => s i e + b' e) :=
    Finset.sum_le_sum fun i _ =>
      Finset.le_sup' (f := fun e : Fin E => s i e + b' e) (Finset.mem_univ (r i))
  unfold otPotential
  simp only [hmax_eq]
  rw [hdot]
  have hlin : ∑ i : Fin N, (s i (r i) + b (r i)) + ∑ i : Fin N, (b' (r i) - b (r i)) =
      ∑ i : Fin N, (s i (r i) + b' (r i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hlin2 : ∑ e : Fin E, b e + ∑ e : Fin E, (b' e - b e) = ∑ e : Fin E, b' e := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
  have hmul := mul_le_mul_of_nonneg_left hterm (show 0 ≤ 1 / (N : ℝ) by positivity)
  have hl1 : (1 / (N : ℝ)) * ∑ i : Fin N, (s i (r i) + b (r i)) +
      (1 / (N : ℝ)) * ∑ i : Fin N, (b' (r i) - b (r i)) =
      (1 / (N : ℝ)) * ∑ i : Fin N, (s i (r i) + b' (r i)) := by rw [← mul_add, hlin]
  have hl2 : (1 / (E : ℝ)) * ∑ e : Fin E, b e +
      (1 / (E : ℝ)) * ∑ e : Fin E, (b' e - b e) =
      (1 / (E : ℝ)) * ∑ e : Fin E, b' e := by rw [← mul_add, hlin2]
  linarith only [hmul, hl1, hl2]

/-- Proportional bias update step: `b' = b - γ (load - 1 / E)`. -/
noncomputable def propBiasStep {N E : ℕ} (γ : ℝ) (r : Fin N → Fin E) (b : Fin E → ℝ) :
    Fin E → ℝ :=
  fun e => b e - γ * loadErr r e

/-- DeepSeek-V3 sign bias update step: `b' = b - γ sign(load - 1 / E)`. -/
noncomputable def signBiasStep {N E : ℕ} (γ : ℝ) (r : Fin N → Fin E) (b : Fin E → ℝ) :
    Fin E → ℝ :=
  fun e => b e - γ * Real.sign (loadErr r e)

/-- Exact sum conservation of proportional bias updates. -/
theorem propBiasStep_sum_conserved {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    (γ : ℝ) (r : Fin N → Fin E) (b : Fin E → ℝ) :
    ∑ e : Fin E, propBiasStep γ r b e = ∑ e : Fin E, b e := by
  unfold propBiasStep
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, loadErr_sum_zero hN hE r, mul_zero, sub_zero]

/-- Exact mean drift of DeepSeek-V3's sign update under single-expert collapse:
`∑_e b'_e - ∑_e b_e = γ (E - 2)` (zero iff `E = 2`, strictly positive for all `E ≥ 3`!). -/
theorem signBiasStep_collapse_drift {N E : ℕ} (hN : 0 < N) (hE : 2 ≤ E)
    (γ : ℝ) (e0 : Fin E) (b : Fin E → ℝ) :
    ∑ e : Fin E, signBiasStep γ (fun _ : Fin N => e0) b e =
      ∑ e : Fin E, b e + γ * ((E : ℝ) - 2) := by
  have hE_pos : 0 < E := by omega
  have hE_gt1 : (1 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 1 < E)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hEposR : (0 : ℝ) < (E : ℝ) := by linarith
  have hsign : ∀ e : Fin E,
      Real.sign (loadErr (fun _ : Fin N => e0) e) = if e = e0 then (1 : ℝ) else -1 := fun e => by
    unfold loadErr empLoad
    by_cases h : e = e0
    · subst h
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hval : 1 / (N : ℝ) * (N : ℝ) - 1 / (E : ℝ) > 0 := by
        rw [one_div_mul_cancel hNne]
        have : 1 / (E : ℝ) < 1 := (div_lt_one hEposR).mpr hE_gt1
        linarith
      exact Real.sign_of_pos hval
    · have hsum0 : ∑ _ : Fin N, (if e0 = e then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm h)
      rw [if_neg h, hsum0, mul_zero, zero_sub]
      exact Real.sign_of_neg (neg_neg_of_pos (div_pos one_pos hEposR))
  unfold signBiasStep
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [hsign]
  have hsum : ∑ e : Fin E, (if e = e0 then (1 : ℝ) else -1) = 2 - (E : ℝ) := by
    have : ∀ e : Fin E, (if e = e0 then (1 : ℝ) else -1) = (if e = e0 then (2 : ℝ) else 0) - 1 :=
      fun e => by split_ifs <;> norm_num
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ e0),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum]; ring

/-- Universal `O(1 / T) + (γ / 2)(1 - 1 / E)` regret bound for proportional bias updates on
**arbitrary** `(N, E)` affinities `s` and **arbitrary** tie-breaking routes. -/
theorem otPotential_prop_subgrad_rate {N E : ℕ} [NeZero E]
    (hN : 0 < N) {γ : ℝ} (hγ : 0 < γ)
    (s : Fin N → Fin E → ℝ) (b : ℕ → Fin E → ℝ) (r : ℕ → Fin N → Fin E)
    (hr : ∀ t, IsTop1Route s (b t) (r t))
    (hstep : ∀ t, b (t + 1) = propBiasStep γ (r t) (b t))
    (bStar : Fin E → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (otPotential s (b t) - otPotential s bStar) ≤
      (vNormSq (fun e => b 0 e - bStar e) + (T : ℝ) * γ ^ 2 * (1 - 1 / (E : ℝ))) / (2 * γ) := by
  have hE : 0 < E := Nat.pos_of_ne_zero (NeZero.ne E)
  have hstep_sq : ∀ t : ℕ,
      2 * γ * (otPotential s (b t) - otPotential s bStar) ≤
        vNormSq (fun e => b t e - bStar e) - vNormSq (fun e => b (t + 1) e - bStar e) +
        γ ^ 2 * (1 - 1 / (E : ℝ)) := fun t => by
    have hexp : vNormSq (fun e => b (t + 1) e - bStar e) =
        vNormSq (fun e => b t e - bStar e) +
        2 * γ * ∑ e : Fin E, loadErr (r t) e * (bStar e - b t e) +
        γ ^ 2 * vNormSq (loadErr (r t)) := by
      unfold vNormSq
      rw [hstep t]
      simp only [propBiasStep, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have hsub := otPotential_subgradient (b' := bStar) (hr t)
    have hvn := loadErr_normSq_le hN hE (r t)
    have h1 := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 * γ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hvn (sq_nonneg γ)
    linarith
  have hsum : 2 * γ * ∑ t ∈ Finset.range T, (otPotential s (b t) - otPotential s bStar) ≤
      vNormSq (fun e => b 0 e - bStar e) - vNormSq (fun e => b T e - bStar e) +
      (T : ℝ) * γ ^ 2 * (1 - 1 / (E : ℝ)) := by
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hk := hstep_sq k
      push_cast; linarith
  have hnn := vNormSq_nonneg (fun e => b T e - bStar e)
  rw [le_div_iff₀ (by positivity : 0 < 2 * γ)]
  linarith

/-! ### 2. All-`E` DeepSeek-V3 Orthogonal-Cluster Bias-Balanced Top-1 MoE -/

/-- `E`-cluster routing affinity matrix: `s_{c, e} = β` if `c = e`, else `0`. -/
def clusterAff {E : ℕ} (β : ℝ) (c e : Fin E) : ℝ := if c = e then β else 0

/-- Alternating conflicting cluster targets (`+1, -1, +1, -1, ...`). -/
def altTarget {E : ℕ} (c : Fin E) : ℝ := if c.val % 2 = 0 then 1 else -1

/-- Number of misrouted clusters (`r c ≠ c`). -/
def misCount {E : ℕ} (r : Fin E → Fin E) : ℕ :=
  (Finset.univ.filter (fun c : Fin E => r c ≠ c)).card

/-- Fraction of misrouted clusters (`misCount r / E`). -/
noncomputable def misFrac {E : ℕ} (r : Fin E → Fin E) : ℝ :=
  (misCount r : ℝ) / (E : ℝ)

/-- Exact task MSE of hard Top-1 routing `r` and expert weights `w` on `altTarget`. -/
noncomputable def clusterTaskLoss {E : ℕ} (r : Fin E → Fin E) (w : Fin E → ℝ) : ℝ :=
  (1 / (2 * (E : ℝ))) * ∑ c : Fin E, (w (r c) - altTarget c) ^ 2

/-- Exact hard Top-1 expert SGD update: `w'_e = w_e - (η / E) ∑_{c : r c = e} (w_e - altTarget c)`. -/
noncomputable def clusterExpertStep {E : ℕ} (η : ℝ) (r : Fin E → Fin E) (w : Fin E → ℝ) :
    Fin E → ℝ :=
  fun e => w e - (η / (E : ℝ)) * ∑ c : Fin E, if r c = e then w e - altTarget c else 0

/-- Canonical smallest-index tie-breaking Top-1 router on `clusterAff β`. -/
noncomputable def clusterCanonRoute {E : ℕ} [NeZero E] (β : ℝ) (b : Fin E → ℝ) (c : Fin E) :
    Fin E :=
  let m := Finset.univ.sup' Finset.univ_nonempty (fun e : Fin E => clusterAff β c e + b e)
  (Finset.univ.filter (fun e : Fin E => clusterAff β c e + b e = m)).min'
    (by
      obtain ⟨e0, _, he0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun e : Fin E => clusterAff β c e + b e)
      exact ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ e0, he0.symm⟩⟩)

lemma clusterCanonRoute_isTop1 {E : ℕ} [NeZero E] (β : ℝ) (b : Fin E → ℝ) :
    IsTop1Route (clusterAff β) b (clusterCanonRoute β b) := fun c e => by
  have hm := Finset.min'_mem
    (Finset.univ.filter (fun e' : Fin E =>
      clusterAff β c e' + b e' =
      Finset.univ.sup' Finset.univ_nonempty (fun e'' : Fin E => clusterAff β c e'' + b e'')))
    (by
      obtain ⟨e0, _, he0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun e'' : Fin E => clusterAff β c e'' + b e'')
      exact ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ e0, he0.symm⟩⟩)
  have heq : clusterAff β c (clusterCanonRoute β b c) + b (clusterCanonRoute β b c) =
      Finset.univ.sup' Finset.univ_nonempty (fun e'' : Fin E => clusterAff β c e'' + b e'') :=
    (Finset.mem_filter.mp hm).2
  rw [heq]
  exact Finset.le_sup' (f := fun e'' : Fin E => clusterAff β c e'' + b e'') (Finset.mem_univ e)

/-- Exact coercivity on `E`-cluster affinities:
`β · misFrac r ≤ ⟨loadErr r, b⟩` for **ALL** `E ≥ 1`, **ALL** `β, b`, and **ANY** tie-breaking! -/
theorem cluster_loadErr_inner_ge {E : ℕ} (hE : 0 < E) {β : ℝ}
    {b : Fin E → ℝ} {r : Fin E → Fin E} (hr : IsTop1Route (clusterAff β) b r) :
    β * misFrac r ≤ ∑ e : Fin E, loadErr r e * b e := by
  have hpt : ∀ c : Fin E, (if r c ≠ c then β else 0) ≤ b (r c) - b c := fun c => by
    have h := hr c c
    unfold clusterAff at h
    simp only [↓reduceIte] at h
    by_cases heq : r c = c
    · simp [heq]
    · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
      have hne : c ≠ r c := Ne.symm heq
      simp only [hne, ↓reduceIte] at h
      linarith
  have hsum_ineq : β * (misCount r : ℝ) ≤ ∑ c : Fin E, (b (r c) - b c) := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hpt c
    have hlhs : ∑ c : Fin E, (if r c ≠ c then β else 0) = β * (misCount r : ℝ) := by
      simp [misCount, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hinner : ∑ e : Fin E, loadErr r e * b e =
      (1 / (E : ℝ)) * ∑ c : Fin E, (b (r c) - b c) := by
    unfold loadErr empLoad
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_sub]
    congr 1
    calc ∑ e : Fin E, ((1 / (E : ℝ)) * ∑ c : Fin E, if r c = e then (1 : ℝ) else 0) * b e
        = (1 / (E : ℝ)) * ∑ e : Fin E, ∑ c : Fin E, (if r c = e then b e else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_assoc, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      _ = (1 / (E : ℝ)) * ∑ c : Fin E, ∑ e : Fin E, (if r c = e then b e else 0) := by
          rw [Finset.sum_comm]
      _ = (1 / (E : ℝ)) * ∑ c : Fin E, b (r c) := by
          congr 1; refine Finset.sum_congr rfl fun c _ => by simp [Finset.sum_ite_eq]
  rw [hinner, show β * misFrac r = (1 / (E : ℝ)) * (β * (misCount r : ℝ)) by
    unfold misFrac; ring]
  exact mul_le_mul_of_nonneg_left hsum_ineq (by positivity)

/-- Exact zero-error specialization equivalence: `loadErr r = 0 ↔ ∀ c, r c = c`. -/
theorem cluster_balanced_iff_specialized {E : ℕ} (hE : 0 < E) {β : ℝ} (hβ : 0 < β)
    {b : Fin E → ℝ} {r : Fin E → Fin E} (hr : IsTop1Route (clusterAff β) b r) :
    (∀ e : Fin E, loadErr r e = 0) ↔ (∀ c : Fin E, r c = c) := by
  constructor
  · intro hbal
    have hge := cluster_loadErr_inner_ge hE hr
    simp only [hbal, zero_mul, Finset.sum_const_zero] at hge
    have hm0 : misFrac r ≤ 0 := by nlinarith
    have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
    have hmc0 : misCount r = 0 := by
      have : (misCount r : ℝ) ≤ 0 := by
        unfold misFrac at hm0; rwa [div_le_iff₀ hEpos, zero_mul] at hm0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    intro c
    by_contra hne
    have hmem : c ∈ Finset.univ.filter (fun c' : Fin E => r c' ≠ c') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
    have hpos : 0 < misCount r := Finset.card_pos.mpr ⟨c, hmem⟩
    omega
  · intro hsp e
    unfold loadErr empLoad
    have : ∑ c : Fin E, (if r c = e then (1 : ℝ) else 0) = 1 := by
      simp [hsp, Finset.sum_ite_eq']
    rw [this, mul_one, sub_self]

/-- Exact sharp all-`E` load-error norm bound: `‖loadErr r‖₂² ≤ misFrac r` for ALL `E ≥ 1`!
(Sharp: exact equality `1/2 = 1/2` at `E = 2, k = 1`.) -/
theorem cluster_loadErr_normSq_le_misFrac {E : ℕ} (hE : 0 < E) (r : Fin E → Fin E) :
    vNormSq (loadErr r) ≤ misFrac r := by
  let inDeg : Fin E → ℕ := fun e => (Finset.univ.filter (fun c : Fin E => r c = e ∧ c ≠ e)).card
  let outDeg : Fin E → ℕ := fun e => if r e ≠ e then 1 else 0
  have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hdiff_eq : ∀ e : Fin E, (E : ℝ) * loadErr r e = (inDeg e : ℝ) - (outDeg e : ℝ) := fun e => by
    unfold loadErr empLoad
    have hsplit : ∑ c : Fin E, (if r c = e then (1 : ℝ) else 0) =
        (inDeg e : ℝ) + (if r e = e then (1 : ℝ) else 0) := by
      have h1 : ∀ c : Fin E, (if r c = e then (1 : ℝ) else 0) =
          (if r c = e ∧ c ≠ e then (1 : ℝ) else 0) + (if r c = e ∧ c = e then (1 : ℝ) else 0) :=
        fun c => by by_cases hc : c = e <;> simp [hc]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp [inDeg]
      · rw [Finset.sum_eq_single e]
        · by_cases h : r e = e <;> simp [h]
        · intro c _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ e)).elim
    have hsub : (if r e = e then (1 : ℝ) else 0) - 1 = -(outDeg e : ℝ) := by
      dsimp only [outDeg]; by_cases h : r e = e <;> simp [h]
    rw [show (E : ℝ) * ((1 / (E : ℝ)) * ∑ c : Fin E, (if r c = e then (1 : ℝ) else 0) - 1 / (E : ℝ)) =
      ∑ c : Fin E, (if r c = e then (1 : ℝ) else 0) - 1 by field_simp [hEne]]
    rw [hsplit]; linarith
  have hin_le : ∀ e : Fin E, inDeg e ≤ E - 1 := fun e => by
    have hsub : Finset.univ.filter (fun c : Fin E => r c = e ∧ c ≠ e) ⊆
        Finset.univ.erase e := fun c hc =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.2, Finset.mem_univ c⟩
    have hc := Finset.card_le_card hsub
    simpa [inDeg, Finset.card_erase_of_mem (Finset.mem_univ e)] using hc
  have hsum_in : ∑ e : Fin E, inDeg e = misCount r := by
    unfold misCount
    have h1 : ∀ e : Fin E, inDeg e = ∑ c : Fin E, if r c = e ∧ c ≠ e then 1 else 0 :=
      fun e => by simp [inDeg]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ c : Fin E, ∑ e : Fin E, (if r c = e ∧ c ≠ e then 1 else 0) =
        if r c ≠ c then 1 else 0 := fun c => by
      by_cases h : r c = c
      · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun e _ => by
          split_ifs with ha
          · exact (ha.2 ha.1).elim
          · rfl
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
        have : ∀ e : Fin E, (if r c = e ∧ c ≠ e then 1 else 0) =
            if e = r c then 1 else 0 := fun e => by
          by_cases he : e = r c
          · subst he; simp [Ne.symm h]
          · simp [he, Ne.symm he]
        simp_rw [this]; simp [Finset.sum_ite_eq']
    simp_rw [h2]; simp [Finset.sum_ite]
  have hsum_out : ∑ e : Fin E, outDeg e = misCount r := by
    simp [outDeg, misCount, Finset.sum_ite]
  have hsum_in_sq : ∑ e : Fin E, (inDeg e : ℝ) ^ 2 ≤ ((E : ℝ) - 1) * (misCount r : ℝ) := by
    calc ∑ e : Fin E, (inDeg e : ℝ) ^ 2
        ≤ ∑ e : Fin E, ((E : ℝ) - 1) * (inDeg e : ℝ) := Finset.sum_le_sum fun e _ => by
          have hle : (inDeg e : ℝ) ≤ (E : ℝ) - 1 := by
            have := hin_le e
            have hE1 : 1 ≤ E := hE
            calc (inDeg e : ℝ) ≤ ((E - 1 : ℕ) : ℝ) := by exact_mod_cast this
              _ = (E : ℝ) - 1 := by rw [Nat.cast_sub hE1, Nat.cast_one]
          nlinarith [Nat.cast_nonneg (α := ℝ) (inDeg e)]
      _ = ((E : ℝ) - 1) * ∑ e : Fin E, (inDeg e : ℝ) := by rw [← Finset.mul_sum]
      _ = ((E : ℝ) - 1) * (misCount r : ℝ) := by
          congr 1; exact_mod_cast hsum_in
  have hsum_out_sq : ∑ e : Fin E, (outDeg e : ℝ) ^ 2 = (misCount r : ℝ) := by
    have : ∀ e : Fin E, (outDeg e : ℝ) ^ 2 = (outDeg e : ℝ) := fun e => by
      dsimp only [outDeg]; split_ifs <;> norm_num
    simp_rw [this]; exact_mod_cast hsum_out
  have hE2_le : (E : ℝ) ^ 2 * vNormSq (loadErr r) ≤ (E : ℝ) * (misCount r : ℝ) := by
    unfold vNormSq
    calc (E : ℝ) ^ 2 * ∑ e : Fin E, (loadErr r e) ^ 2
        = ∑ e : Fin E, ((E : ℝ) * loadErr r e) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e : Fin E, ((inDeg e : ℝ) - (outDeg e : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun e _ => by rw [hdiff_eq e]
      _ ≤ ∑ e : Fin E, ((inDeg e : ℝ) ^ 2 + (outDeg e : ℝ) ^ 2) :=
          Finset.sum_le_sum fun e _ => by
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (inDeg e))
              (Nat.cast_nonneg (α := ℝ) (outDeg e))]
      _ = ∑ e : Fin E, (inDeg e : ℝ) ^ 2 + ∑ e : Fin E, (outDeg e : ℝ) ^ 2 :=
          Finset.sum_add_distrib
      _ ≤ (E : ℝ) * (misCount r : ℝ) := by linarith
  unfold misFrac
  rw [le_div_iff₀ hEpos]
  nlinarith

/-- **Global All-`E` DeepSeek-V3 Proportional Bias-Balanced Top-1 MoE Convergence**:
For ALL `E ≥ 2`, ALL `β > 0`, ALL `0 < γ < 2 β`, ALL `0 < η < 2 E`, ALL `(b₀, w₀) ∈ ℝ^E × ℝ^E`,
and **ANY** tie-breaking routing map `route`:
1. Escapes imbalance in exact finite time `T_esc ≤ ⌊E ‖b₀ - b̄₀ 1‖₂² / (γ (2 β - γ))⌋₊`,
2. Freezes `b` permanently at balanced specialization (`loadErr = 0`, `∀ c, route b_t c = c`),
3. Drives `L(b_t, w_t) = (1 - η / E)^{2(t - T_esc)} L(b_{T_esc}, w_{T_esc}) → 0` and `w_t → altTarget`. -/
theorem cluster_prop_moe_global_conv {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_hi : γ < 2 * β)
    (hη0 : 0 < η) (hη_hi : η < 2 * (E : ℝ))
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (b₀ w₀ : Fin E → ℝ) :
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    let c₀ : ℝ := (1 / (E : ℝ)) * ∑ e : Fin E, b₀ e
    let Tmax : ℕ := Nat.floor ((E : ℝ) * vNormSq (fun e => b₀ e - c₀) / (γ * (2 * β - γ)))
    ∃ Tesc : ℕ, Tesc ≤ Tmax ∧
      (∀ t ≥ Tesc,
        (step^[t] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
        (∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0) ∧
        (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c) ∧
        clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 =
          (1 - η / (E : ℝ)) ^ (2 * (t - Tesc)) *
            clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2) ∧
      Tendsto (fun t => clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)
        atTop (𝓝 0) ∧
      (∀ e : Fin E, Tendsto (fun t => (step^[t] (b₀, w₀)).2 e) atTop (𝓝 (altTarget e))) := by
  intro step c₀ Tmax
  have hE_pos : 0 < E := by omega
  have hEposR : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
  have hgap_pos : 0 < γ * (2 * β - γ) := by nlinarith
  have hdrop : ∀ b : Fin E → ℝ,
      vNormSq (fun e => propBiasStep γ (route b) b e - c₀) ≤
        vNormSq (fun e => b e - c₀) - γ * (2 * β - γ) * misFrac (route b) := fun b => by
    have hsum0 : ∑ e : Fin E, loadErr (route b) e * c₀ = 0 := by
      rw [← Finset.sum_mul, loadErr_sum_zero hE_pos hE_pos (route b), zero_mul]
    have hinner : γ * (2 * β) * misFrac (route b) ≤
        2 * γ * ∑ e : Fin E, loadErr (route b) e * (b e - c₀) := by
      have h1 := cluster_loadErr_inner_ge hE_pos (hroute b)
      have heq : ∑ e : Fin E, loadErr (route b) e * (b e - c₀) =
          ∑ e : Fin E, loadErr (route b) e * b e := by
        simp only [mul_sub, Finset.sum_sub_distrib, hsum0, sub_zero]
      rw [heq]; nlinarith
    have hns := mul_le_mul_of_nonneg_left (cluster_loadErr_normSq_le_misFrac hE_pos (route b))
      (sq_nonneg γ)
    have hexp : vNormSq (fun e => propBiasStep γ (route b) b e - c₀) =
        vNormSq (fun e => b e - c₀) -
        2 * γ * ∑ e : Fin E, loadErr (route b) e * (b e - c₀) +
        γ ^ 2 * vNormSq (loadErr (route b)) := by
      unfold vNormSq propBiasStep
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    linarith
  have hdec_ind : ∀ k : ℕ,
      (∀ j < k, ¬ (∀ e : Fin E, loadErr (route (step^[j] (b₀, w₀)).1) e = 0)) →
      vNormSq (fun e => (step^[k] (b₀, w₀)).1 e - c₀) ≤
        vNormSq (fun e => b₀ e - c₀) - (k : ℝ) * (γ * (2 * β - γ) / (E : ℝ)) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hno
      have hm := ih fun j hj => hno j (Nat.lt_succ_of_lt hj)
      have hnot := hno m (Nat.lt_succ_self m)
      have hmc_ge1 : (1 : ℝ) ≤ (misCount (route (step^[m] (b₀, w₀)).1) : ℝ) := by
        by_contra hlt; push_neg at hlt
        have hmc0 : misCount (route (step^[m] (b₀, w₀)).1) = 0 := by
          have : misCount (route (step^[m] (b₀, w₀)).1) < 1 := by exact_mod_cast hlt
          omega
        have hall : ∀ c : Fin E, route (step^[m] (b₀, w₀)).1 c = c := fun c => by
          by_contra hne
          have hmem : c ∈ Finset.univ.filter
              (fun c' : Fin E => route (step^[m] (b₀, w₀)).1 c' ≠ c') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
          have hpos : 0 < misCount (route (step^[m] (b₀, w₀)).1) := Finset.card_pos.mpr ⟨c, hmem⟩
          omega
        exact hnot ((cluster_balanced_iff_specialized hE_pos hβ (hroute _)).mpr hall)
      have hmf_ge : 1 / (E : ℝ) ≤ misFrac (route (step^[m] (b₀, w₀)).1) := by
        unfold misFrac; exact div_le_div_of_nonneg_right hmc_ge1 hEposR.le
      have hst : (step^[m + 1] (b₀, w₀)).1 =
          propBiasStep γ (route (step^[m] (b₀, w₀)).1) (step^[m] (b₀, w₀)).1 := by
        rw [Function.iterate_succ_apply']
      rw [hst]
      have hd := hdrop (step^[m] (b₀, w₀)).1
      have hmul := mul_le_mul_of_nonneg_left hmf_ge hgap_pos.le
      have hrew : γ * (2 * β - γ) * (1 / (E : ℝ)) = γ * (2 * β - γ) / (E : ℝ) := by ring
      push_cast; linarith
  have hex : ∃ t : ℕ, t ≤ Tmax ∧
      ∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0 := by
    by_contra hno; push_neg at hno
    have hall : ∀ j < Tmax + 1,
        ¬ (∀ e : Fin E, loadErr (route (step^[j] (b₀, w₀)).1) e = 0) := fun j hj hbal => by
      obtain ⟨e, he⟩ := hno j (by omega); exact he (hbal e)
    have hbd := hdec_ind (Tmax + 1) hall
    have hnn := vNormSq_nonneg (fun e => (step^[Tmax + 1] (b₀, w₀)).1 e - c₀)
    have hfl : (E : ℝ) * vNormSq (fun e => b₀ e - c₀) / (γ * (2 * β - γ)) <
        ((Tmax + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hmul : vNormSq (fun e => b₀ e - c₀) <
        ((Tmax + 1 : ℕ) : ℝ) * (γ * (2 * β - γ) / (E : ℝ)) := by
      rw [div_lt_iff₀ hgap_pos] at hfl
      have hdiv : vNormSq (fun e => b₀ e - c₀) <
          ((Tmax + 1 : ℕ) : ℝ) * (γ * (2 * β - γ)) / (E : ℝ) := by
        rw [lt_div_iff₀ hEposR]; linarith
      linarith [show ((Tmax + 1 : ℕ) : ℝ) * (γ * (2 * β - γ)) / (E : ℝ) =
        ((Tmax + 1 : ℕ) : ℝ) * (γ * (2 * β - γ) / (E : ℝ)) by ring]
    linarith
  let Tesc := Nat.find hex
  have hTspec := Nat.find_spec hex
  have hfreeze : ∀ k : ℕ,
      (step^[Tesc + k] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
      (∀ e : Fin E, (step^[Tesc + k] (b₀, w₀)).2 e - altTarget e =
        (1 - η / (E : ℝ)) ^ k * ((step^[Tesc] (b₀, w₀)).2 e - altTarget e)) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hbal_m : ∀ e : Fin E, loadErr (route (step^[Tesc + m] (b₀, w₀)).1) e = 0 := by
        rw [ih.1]; exact hTspec.2
      have hsp_m : ∀ c : Fin E, route (step^[Tesc + m] (b₀, w₀)).1 c = c :=
        (cluster_balanced_iff_specialized hE_pos hβ (hroute _)).mp hbal_m
      have hstep_m : step^[Tesc + (m + 1)] (b₀, w₀) = step (step^[Tesc + m] (b₀, w₀)) := by
        rw [show Tesc + (m + 1) = (Tesc + m) + 1 by omega, Function.iterate_succ_apply']
      refine ⟨?_, fun e => ?_⟩
      · rw [hstep_m]; dsimp only [step]
        have : propBiasStep γ (route (step^[Tesc + m] (b₀, w₀)).1) (step^[Tesc + m] (b₀, w₀)).1 =
            (step^[Tesc + m] (b₀, w₀)).1 := by
          funext e; simp [propBiasStep, hbal_m e]
        rw [this, ih.1]
      · rw [hstep_m]; dsimp only [step, clusterExpertStep]
        have hsum_e : ∑ c : Fin E, (if route (step^[Tesc + m] (b₀, w₀)).1 c = e then
            (step^[Tesc + m] (b₀, w₀)).2 e - altTarget c else 0) =
            (step^[Tesc + m] (b₀, w₀)).2 e - altTarget e := by
          simp [hsp_m, Finset.sum_ite_eq']
        rw [hsum_e]
        have hrew : (step^[Tesc + m] (b₀, w₀)).2 e -
            η / (E : ℝ) * ((step^[Tesc + m] (b₀, w₀)).2 e - altTarget e) - altTarget e =
            (1 - η / (E : ℝ)) * ((step^[Tesc + m] (b₀, w₀)).2 e - altTarget e) := by ring
        rw [hrew, ih.2 e, pow_succ']; ring
  have hmain_ge : ∀ t ≥ Tesc,
      (step^[t] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
      (∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0) ∧
      (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c) ∧
      clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 =
        (1 - η / (E : ℝ)) ^ (2 * (t - Tesc)) *
          clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2 := by
    intro t ht
    obtain ⟨hb, hw⟩ := hfreeze (t - Tesc)
    rw [show Tesc + (t - Tesc) = t by omega] at hb hw
    have hbal : ∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0 := by
      rw [hb]; exact hTspec.2
    have hsp : ∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c :=
      (cluster_balanced_iff_specialized hE_pos hβ (hroute _)).mp hbal
    have hsp0 : ∀ c : Fin E, route (step^[Tesc] (b₀, w₀)).1 c = c :=
      (cluster_balanced_iff_specialized hE_pos hβ (hroute _)).mp hTspec.2
    refine ⟨hb, hbal, hsp, ?_⟩
    unfold clusterTaskLoss
    simp only [hsp, hsp0]
    calc (1 / (2 * (E : ℝ))) * ∑ c : Fin E, ((step^[t] (b₀, w₀)).2 c - altTarget c) ^ 2
        = (1 / (2 * (E : ℝ))) * ∑ c : Fin E,
            ((1 - η / (E : ℝ)) ^ (t - Tesc)) ^ 2 *
              ((step^[Tesc] (b₀, w₀)).2 c - altTarget c) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun c _ => by rw [hw c, mul_pow]
      _ = (1 - η / (E : ℝ)) ^ (2 * (t - Tesc)) *
            ((1 / (2 * (E : ℝ))) * ∑ c : Fin E, ((step^[Tesc] (b₀, w₀)).2 c - altTarget c) ^ 2) := by
          rw [← Finset.mul_sum, ← pow_mul, mul_comm (t - Tesc) 2]; ring
  have hρ_lt1 : |1 - η / (E : ℝ)| < 1 := by
    rw [abs_lt]
    constructor
    · have : η / (E : ℝ) < 2 := (div_lt_iff₀ hEposR).mpr hη_hi; linarith
    · have : 0 < η / (E : ℝ) := div_pos hη0 hEposR; linarith
  have hpow_sq : Tendsto (fun k : ℕ => ((1 - η / (E : ℝ)) ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      (by rw [← sq_abs]; nlinarith [abs_nonneg (1 - η / (E : ℝ))])
  have hL_tend : Tendsto (fun t => clusterTaskLoss (route (step^[t] (b₀, w₀)).1)
      (step^[t] (b₀, w₀)).2) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ => clusterTaskLoss (route (step^[Tesc + k] (b₀, w₀)).1)
        (step^[Tesc + k] (b₀, w₀)).2) atTop (𝓝 0) := by
      have heq : (fun k : ℕ => clusterTaskLoss (route (step^[Tesc + k] (b₀, w₀)).1)
          (step^[Tesc + k] (b₀, w₀)).2) =
          fun k => ((1 - η / (E : ℝ)) ^ 2) ^ k *
            clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2 := by
        funext k
        have h := (hmain_ge (Tesc + k) (by omega)).2.2.2
        rw [Nat.add_sub_cancel_left, pow_mul] at h; exact h
      rw [heq]
      simpa using hpow_sq.mul_const
        (clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2)
    exact (tendsto_add_atTop_iff_nat Tesc).mp (by simpa only [Nat.add_comm _ Tesc] using hshift)
  have hw_tend : ∀ e : Fin E,
      Tendsto (fun t => (step^[t] (b₀, w₀)).2 e) atTop (𝓝 (altTarget e)) := fun e => by
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ_lt1
    have hshift : Tendsto (fun k : ℕ => (step^[Tesc + k] (b₀, w₀)).2 e) atTop (𝓝 (altTarget e)) := by
      have heq : (fun k : ℕ => (step^[Tesc + k] (b₀, w₀)).2 e) =
          fun k => (1 - η / (E : ℝ)) ^ k * ((step^[Tesc] (b₀, w₀)).2 e - altTarget e) +
            altTarget e := by
        funext k; linarith [(hfreeze k).2 e]
      rw [heq]
      simpa using (hpow.mul_const ((step^[Tesc] (b₀, w₀)).2 e - altTarget e)).add_const (altTarget e)
    exact (tendsto_add_atTop_iff_nat Tesc).mp (by simpa only [Nat.add_comm _ Tesc] using hshift)
  exact ⟨Tesc, hTspec.1, hmain_ge, hL_tend, hw_tend⟩

/-! ### 3. Exact All-`E` Cyclic Single-Expert Collapse (`γ > E β`) & `E = 3` Sign 2-Cycle -/

/-- Uniform loss lower bound when ALL `E ≥ 2` clusters collapse onto a single expert `eStar`:
`clusterTaskLoss (fun _ => eStar) w ≥ 4 / 9` for ALL `E ≥ 2` and ALL `w : Fin E → ℝ`
(and `≥ 1 / 2` for all even `E`). -/
theorem cluster_single_expert_loss_floor {E : ℕ} (hE : 2 ≤ E)
    (eStar : Fin E) (w : Fin E → ℝ) :
    (4 / 9 : ℝ) ≤ clusterTaskLoss (fun _ => eStar) w ∧
    (Even E → (1 / 2 : ℝ) ≤ clusterTaskLoss (fun _ => eStar) w) := by
  let n0 := (Finset.univ.filter (fun c : Fin E => c.val % 2 = 0)).card
  let n1 := (Finset.univ.filter (fun c : Fin E => c.val % 2 ≠ 0)).card
  have hsum_n : n0 + n1 = E := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin E)))
      (p := fun c : Fin E => c.val % 2 = 0)
    simpa [n0, n1] using this
  have hdiff : n0 = (E + 1) / 2 ∧ n1 = E / 2 := by
    have hbij : n1 = E / 2 := by
      have heq : n1 = (Finset.range (E / 2)).card := by
        refine Finset.card_bij (fun c _ => c.val / 2) ?_ ?_ ?_
        · intro c hc
          have hodd : c.val % 2 ≠ 0 := (Finset.mem_filter.mp hc).2
          exact Finset.mem_range.mpr (by dsimp only; have := c.isLt; omega)
        · intro c1 hc1 c2 hc2 h
          dsimp only at h
          have h1 : c1.val % 2 ≠ 0 := (Finset.mem_filter.mp hc1).2
          have h2 : c2.val % 2 ≠ 0 := (Finset.mem_filter.mp hc2).2
          exact Fin.ext (by omega)
        · intro k hk
          have hlt : k < E / 2 := Finset.mem_range.mp hk
          exact ⟨⟨2 * k + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩
      simpa using heq
    exact ⟨by omega, hbij⟩
  have hL_eq : clusterTaskLoss (fun _ => eStar) w =
      ((n0 : ℝ) * (w eStar - 1) ^ 2 + (n1 : ℝ) * (w eStar + 1) ^ 2) / (2 * (E : ℝ)) := by
    unfold clusterTaskLoss altTarget
    have hsplit : ∑ c : Fin E, (w eStar - if c.val % 2 = 0 then (1 : ℝ) else -1) ^ 2 =
        (n0 : ℝ) * (w eStar - 1) ^ 2 + (n1 : ℝ) * (w eStar + 1) ^ 2 := by
      have h1 : ∀ c : Fin E, (w eStar - if c.val % 2 = 0 then (1 : ℝ) else -1) ^ 2 =
          (if c.val % 2 = 0 then (w eStar - 1) ^ 2 else 0) +
          (if c.val % 2 ≠ 0 then (w eStar + 1) ^ 2 else 0) := fun c => by
        by_cases h : c.val % 2 = 0 <;> simp [h]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp [n0, n1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit]; ring
  have hmin : (2 * (n0 : ℝ) * (n1 : ℝ)) / (E : ℝ) ^ 2 ≤ clusterTaskLoss (fun _ => eStar) w := by
    rw [hL_eq]
    have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
    have hEsum : (n0 : ℝ) + (n1 : ℝ) = (E : ℝ) := by exact_mod_cast hsum_n
    rw [div_le_div_iff₀ (pow_pos hEpos 2) (by positivity)]
    have hsq : 0 ≤ (E : ℝ) * ((E : ℝ) * w eStar - ((n0 : ℝ) - (n1 : ℝ))) ^ 2 := by positivity
    have hkey : ((n0 : ℝ) * (w eStar - 1) ^ 2 + (n1 : ℝ) * (w eStar + 1) ^ 2) * (E : ℝ) ^ 2 -
        2 * (n0 : ℝ) * (n1 : ℝ) * (2 * (E : ℝ)) =
        (E : ℝ) * ((E : ℝ) * w eStar - ((n0 : ℝ) - (n1 : ℝ))) ^ 2 := by
      rw [← hEsum]; ring
    linarith [hsq, hkey]
  constructor
  · have h49 : (4 / 9 : ℝ) * (E : ℝ) ^ 2 ≤ 2 * (n0 : ℝ) * (n1 : ℝ) := by
      by_cases h2 : E = 2
      · subst h2; obtain ⟨h0, h1⟩ := hdiff; norm_num at h0 h1; rw [h0, h1]; norm_num
      · have hE3 : 3 ≤ E := by omega
        have hE3R : (3 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE3
        have hprodR : ((E : ℝ) ^ 2 - 1) / 2 ≤ 2 * (n0 : ℝ) * (n1 : ℝ) := by
          have : 4 * n0 * n1 ≥ (E - 1) * (E + 1) := by
            rcases Nat.even_or_odd E with ⟨k, hk⟩ | ⟨k, hk⟩
            · have h0 : n0 = k := by obtain ⟨h0, _⟩ := hdiff; omega
              have h1 : n1 = k := by obtain ⟨_, h1⟩ := hdiff; omega
              rw [h0, h1, hk]
              zify [show 1 ≤ k + k by omega]
              nlinarith
            · have h0 : n0 = k + 1 := by obtain ⟨h0, _⟩ := hdiff; omega
              have h1 : n1 = k := by obtain ⟨_, h1⟩ := hdiff; omega
              rw [h0, h1, hk]
              have heq_nat : (2 * k + 1 - 1) * (2 * k + 1 + 1) = 4 * (k + 1) * k := by
                have hsub : 2 * k + 1 - 1 = 2 * k := by omega
                rw [hsub]; ring
              exact heq_nat.le
          have hcast : ((E : ℝ) - 1) * ((E : ℝ) + 1) ≤ 4 * (n0 : ℝ) * (n1 : ℝ) := by
            have h1 : (((E - 1) * (E + 1) : ℕ) : ℝ) ≤ ((4 * n0 * n1 : ℕ) : ℝ) := by
              exact_mod_cast this
            push_cast [Nat.cast_sub (by omega : 1 ≤ E)] at h1; linarith
          linarith
        nlinarith
    have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
    exact ((le_div_iff₀ (pow_pos hEpos 2)).mpr h49).trans hmin
  · rintro ⟨k, hk⟩
    have h0 : n0 = k := by obtain ⟨h0, _⟩ := hdiff; omega
    have h1 : n1 = k := by obtain ⟨_, h1⟩ := hdiff; omega
    have hk_pos : 0 < k := by omega
    have heq : (2 * (n0 : ℝ) * (n1 : ℝ)) / (E : ℝ) ^ 2 = 1 / 2 := by
      rw [h0, h1, hk]; push_cast; field_simp [(by exact_mod_cast hk_pos.ne' : (k : ℝ) ≠ 0)]; ring
    linarith [hmin, heq]

/-- **Sharp All-`E` Cyclic Single-Expert Collapse (`γ > E β`)**:
For ALL `E ≥ 2`, ALL `β > 0`, ALL `γ > E β`, ALL `η : ℝ`, ALL `w₀ : Fin E → ℝ`, and **ANY**
tie-breaking router `route`, starting from `b₀ e = (γ / E)(E - 1 - e)`:
- At every step `t`, `b_t` is the exact cyclic shift of `b₀` (exact period `E`),
- ALL `E` tokens strictly route to the single expert `t mod E` (`E - 1` dead experts forever!),
- `clusterTaskLoss ≥ 4 / 9` forever (and `≥ 1 / 2` for even `E`), generalizing `A50`'s `E = 2, γ = 3`! -/
theorem cluster_prop_moe_cyclic_collapse {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ : (E : ℝ) * β < γ)
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (w₀ : Fin E → ℝ) :
    let b₀ : Fin E → ℝ := fun e => (γ / (E : ℝ)) * ((E : ℝ) - 1 - (e.val : ℝ))
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    (∀ t : ℕ,
      let et : Fin E := ⟨t % E, Nat.mod_lt t (by omega)⟩
      (∀ e : Fin E, (step^[t] (b₀, w₀)).1 e = b₀ ⟨(e.val + E - t % E) % E, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = et) ∧
      (4 / 9 : ℝ) ≤ clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 ∧
      (Even E → (1 / 2 : ℝ) ≤ clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)) ∧
    (step^[E] (b₀, w₀)).1 = b₀ := by
  intro b₀ step
  have hE_pos : 0 < E := by omega
  have hEposR : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
  have hEne : (E : ℝ) ≠ 0 := hEposR.ne'
  have hstep_gt : β < γ / (E : ℝ) := (lt_div_iff₀ hEposR).mpr (by linarith)
  have hunique : ∀ (b : Fin E → ℝ) (et : Fin E),
      (∀ e : Fin E, b e = b₀ ⟨(e.val + E - et.val) % E, Nat.mod_lt _ hE_pos⟩) →
      ∀ c : Fin E, route b c = et := fun b et hb c => by
    by_contra hne
    have hr := hroute b c et
    have hidx0 : (et.val + E - et.val) % E = 0 := by
      rw [show et.val + E - et.val = E by omega, Nat.mod_self]
    have hidx_pos : 1 ≤ ((route b c).val + E - et.val) % E := by
      have hne_v : (route b c).val ≠ et.val := fun h => hne (Fin.ext h)
      have h1 := (route b c).isLt
      have h2 := et.isLt
      by_cases hlt : (route b c).val < et.val
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show (route b c).val + E - et.val = ((route b c).val - et.val) + E by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hbet : b et = (γ / (E : ℝ)) * ((E : ℝ) - 1) := by
      rw [hb et]; dsimp only [b₀]; rw [hidx0]; simp
    have hbr : b (route b c) ≤ (γ / (E : ℝ)) * ((E : ℝ) - 2) := by
      rw [hb (route b c)]; dsimp only [b₀]
      have hge1 : (1 : ℝ) ≤ (((route b c).val + E - et.val) % E : ℕ) := by exact_mod_cast hidx_pos
      nlinarith
    have ha_et : 0 ≤ clusterAff β c et := by unfold clusterAff; split_ifs <;> linarith
    have ha_r : clusterAff β c (route b c) ≤ β := by unfold clusterAff; split_ifs <;> linarith
    linarith
  have hstate : ∀ t : ℕ,
      (∀ e : Fin E, (step^[t] (b₀, w₀)).1 e =
        b₀ ⟨(e.val + E - t % E) % E, Nat.mod_lt _ hE_pos⟩) := by
    intro t; induction t with
    | zero =>
      intro e; simp [Nat.mod_eq_of_lt e.isLt]
    | succ s ih =>
      intro e
      set es : Fin E := ⟨s % E, Nat.mod_lt s hE_pos⟩
      have hr_s : ∀ c : Fin E, route (step^[s] (b₀, w₀)).1 c = es :=
        hunique (step^[s] (b₀, w₀)).1 es ih
      have hsucc : (step^[s + 1] (b₀, w₀)).1 =
          propBiasStep γ (route (step^[s] (b₀, w₀)).1) (step^[s] (b₀, w₀)).1 := by
        rw [Function.iterate_succ_apply']
      rw [hsucc]; unfold propBiasStep loadErr empLoad
      simp only [hr_s]
      rw [ih e]
      have hE_lt : es.val < E := es.isLt
      have he_lt : e.val < E := e.isLt
      by_cases heq : e = es
      · subst heq
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        have hi1 : (es.val + E - es.val) % E = 0 := by
          rw [show es.val + E - es.val = E by omega, Nat.mod_self]
        have hi2 : (es.val + E - (s + 1) % E) % E = E - 1 := by
          have hmod_succ : (s + 1) % E = (es.val + 1) % E := (Nat.mod_add_mod s E 1).symm
          rw [hmod_succ]
          by_cases hlast : es.val + 1 = E
          · rw [hlast, Nat.mod_self, Nat.sub_zero,
                show es.val + E = (E - 1) + E by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          · have hlt1 : es.val + 1 < E := by omega
            rw [Nat.mod_eq_of_lt hlt1, show es.val + E - (es.val + 1) = E - 1 by omega,
                Nat.mod_eq_of_lt (by omega)]
        dsimp only [b₀]
        rw [hi1, hi2, Nat.cast_sub (by omega : 1 ≤ E), Nat.cast_one, Nat.cast_zero]
        field_simp [hEne]; ring
      · have hne : es ≠ e := Ne.symm heq
        have hne_v : e.val ≠ es.val := fun h => heq (Fin.ext h)
        simp only [hne, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_sub]
        have hidx_eq : (e.val + E - (s + 1) % E) % E + 1 = (e.val + E - es.val) % E := by
          have hmod_succ : (s + 1) % E = (es.val + 1) % E := (Nat.mod_add_mod s E 1).symm
          rw [hmod_succ]
          by_cases hlast : es.val + 1 = E
          · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
                Nat.mod_eq_of_lt he_lt,
                show e.val + E - es.val = e.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · have hlt1 : es.val + 1 < E := by omega
            rw [Nat.mod_eq_of_lt hlt1]
            by_cases hlt : e.val < es.val
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            · have hgt : es.val + 1 ≤ e.val := by omega
              rw [show e.val + E - (es.val + 1) = (e.val - es.val - 1) + E by omega,
                  show e.val + E - es.val = (e.val - es.val) + E by omega,
                  Nat.add_mod_right, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only [b₀]
        have hcast : (((e.val + E - (s + 1) % E) % E : ℕ) : ℝ) + 1 =
            (((e.val + E - es.val) % E : ℕ) : ℝ) := by exact_mod_cast hidx_eq
        rw [← hcast]; field_simp [hEne]; ring
  refine ⟨fun t => ?_, ?_⟩
  · set et : Fin E := ⟨t % E, Nat.mod_lt t hE_pos⟩
    have hr_t := hunique (step^[t] (b₀, w₀)).1 et (hstate t)
    have hfl := cluster_single_expert_loss_floor hE et (step^[t] (b₀, w₀)).2
    have hL_eq : clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 =
        clusterTaskLoss (fun _ => et) (step^[t] (b₀, w₀)).2 := by
      unfold clusterTaskLoss; simp only [hr_t]
    rw [hL_eq]
    exact ⟨hstate t, hr_t, hfl.1, hfl.2⟩
  · funext e
    rw [hstate E]; simp [Nat.mod_eq_of_lt e.isLt]

/-- **Same-Problem `E = 3, β = 1, γ = 3 / 2` DeepSeek-V3 Sign-Update 2-Cycle Counterexample**:
Starting from `b₀ = ![0, 3/2, 3/2]`, DeepSeek-V3's sign update oscillates strictly in a 2-cycle
`![0, 3/2, 3/2] ↔ ![3/2, 0, 3/2]`, permanently routing clusters `0` and `1` (conflicting targets
`+1` and `-1`) to the same expert and trapping `clusterTaskLoss ≥ 1 / 3` forever for ALL `w : Fin 3 → ℝ`
— whereas at the exact same `(E = 3, β = 1, γ = 3 / 2)`, `cluster_prop_moe_global_conv` converges
globally to `0` from EVERY `(b₀, w₀) ∈ ℝ³ × ℝ³`! -/
theorem deepseek_sign_e3_two_cycle_counterexample (η : ℝ) (w₀ : Fin 3 → ℝ) :
    let bA : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let bB : Fin 3 → ℝ := ![3 / 2, 0, 3 / 2]
    let r := clusterCanonRoute (E := 3) 1
    let step : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (3 / 2) (r b) b, clusterExpertStep η (r b) w)
    ∀ k : ℕ,
      (step^[2 * k] (bA, w₀)).1 = bA ∧
      (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
      (1 / 3 : ℝ) ≤ clusterTaskLoss (r (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
      (1 / 3 : ℝ) ≤ clusterTaskLoss (r (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2 := by
  intro bA bB r step
  have hcanon : ∀ (b : Fin 3 → ℝ) (c e0 : Fin 3),
      (∀ e : Fin 3, clusterAff 1 c e + b e ≤ clusterAff 1 c e0 + b e0) →
      (∀ e : Fin 3, e < e0 → clusterAff 1 c e + b e < clusterAff 1 c e0 + b e0) →
      r b c = e0 := fun b c e0 hle hlt => by
    let f : Fin 3 → ℝ := fun e => clusterAff 1 c e + b e
    have hsup : Finset.univ.sup' Finset.univ_nonempty f = f e0 :=
      le_antisymm (Finset.sup'_le _ _ fun e _ => hle e)
        (Finset.le_sup' (f := f) (Finset.mem_univ e0))
    have hne : (Finset.univ.filter (fun e' : Fin 3 => f e' = Finset.univ.sup' Finset.univ_nonempty f)).Nonempty :=
      ⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ e0, hsup.symm⟩⟩
    change (Finset.univ.filter (fun e' : Fin 3 => f e' = Finset.univ.sup' Finset.univ_nonempty f)).min' hne = e0
    apply le_antisymm
    · exact Finset.min'_le _ e0 (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, hsup.symm⟩)
    · by_contra hnot; push_neg at hnot
      have hm := Finset.min'_mem _ hne
      have heq := (Finset.mem_filter.mp hm).2.trans hsup
      linarith [hlt _ hnot]
  have hbA0 : bA 0 = 0 := rfl
  have hbA1 : bA 1 = 3 / 2 := rfl
  have hbA2 : bA 2 = 3 / 2 := rfl
  have hbB0 : bB 0 = 3 / 2 := rfl
  have hbB1 : bB 1 = 0 := rfl
  have hbB2 : bB 2 = 3 / 2 := rfl
  have haff20 : clusterAff (E := 3) 1 2 0 = 0 := if_neg (by decide)
  have haff21 : clusterAff (E := 3) 1 2 1 = 0 := if_neg (by decide)
  have haff22 : clusterAff (E := 3) 1 2 2 = 1 := if_pos rfl
  have h_all3 : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ e : Fin 3, P e := fun P h0 h1 h2 e => by
    fin_cases e
    · exact h0
    · exact h1
    · exact h2
  have hrA : r bA = ![1, 1, 2] := by
    funext c
    fin_cases c
    · refine hcanon bA 0 1 (fun e => by fin_cases e <;> norm_num [clusterAff, bA])
        (fun e he => by
          fin_cases e
          · norm_num [clusterAff, bA]
          · exact absurd he (by decide)
          · exact absurd he (by decide))
    · refine hcanon bA 1 1 (fun e => by fin_cases e <;> norm_num [clusterAff, bA])
        (fun e he => by
          fin_cases e
          · norm_num [clusterAff, bA]
          · exact absurd he (by decide)
          · exact absurd he (by decide))
    · refine hcanon bA 2 2
        (h_all3 _
          (by rw [haff20, haff22, hbA0, hbA2]; norm_num)
          (by rw [haff21, haff22, hbA1, hbA2]; norm_num)
          le_rfl)
        (h_all3 (fun e => e < 2 → _)
          (fun _ => by rw [haff20, haff22, hbA0, hbA2]; norm_num)
          (fun _ => by rw [haff21, haff22, hbA1, hbA2]; norm_num)
          (fun h => absurd h (lt_irrefl _)))
  have hrB : r bB = ![0, 0, 2] := by
    funext c
    fin_cases c
    · refine hcanon bB 0 0 (fun e => by fin_cases e <;> norm_num [clusterAff, bB])
        (fun e he => absurd he (Fin.not_lt_zero e))
    · refine hcanon bB 1 0 (fun e => by fin_cases e <;> norm_num [clusterAff, bB])
        (fun e he => absurd he (Fin.not_lt_zero e))
    · refine hcanon bB 2 2
        (h_all3 _
          (by rw [haff20, haff22, hbB0, hbB2]; norm_num)
          (by rw [haff21, haff22, hbB1, hbB2]; norm_num)
          le_rfl)
        (h_all3 (fun e => e < 2 → _)
          (fun _ => by rw [haff20, haff22, hbB0, hbB2]; norm_num)
          (fun _ => by rw [haff21, haff22, hbB1, hbB2]; norm_num)
          (fun h => absurd h (lt_irrefl _)))
  have hrA0 : r bA 0 = 1 := by rw [hrA]; rfl
  have hrA1 : r bA 1 = 1 := by rw [hrA]; rfl
  have hrA2 : r bA 2 = 2 := by rw [hrA]; rfl
  have hrB0 : r bB 0 = 0 := by rw [hrB]; rfl
  have hrB1 : r bB 1 = 0 := by rw [hrB]; rfl
  have hrB2 : r bB 2 = 2 := by rw [hrB]; rfl
  have hAB : signBiasStep (3 / 2) (r bA) bA = bB := by
    funext e; unfold signBiasStep loadErr empLoad; rw [Fin.sum_univ_three]
    simp only [hrA0, hrA1, hrA2]
    fin_cases e <;> simp only [Fin.ext_iff, bA, bB, Fin.val_two] <;> norm_num
    · rw [Real.sign_of_neg (by norm_num)]; norm_num
    · rw [Real.sign_of_pos (by norm_num)]; norm_num
  have hBA : signBiasStep (3 / 2) (r bB) bB = bA := by
    funext e; unfold signBiasStep loadErr empLoad; rw [Fin.sum_univ_three]
    simp only [hrB0, hrB1, hrB2]
    fin_cases e <;> simp only [Fin.ext_iff, bA, bB, Fin.val_two] <;> norm_num
    · rw [Real.sign_of_pos (by norm_num)]; norm_num
    · rw [Real.sign_of_neg (by norm_num)]; norm_num
  have hLA : ∀ w : Fin 3 → ℝ, (1 / 3 : ℝ) ≤ clusterTaskLoss (r bA) w := fun w => by
    unfold clusterTaskLoss altTarget; rw [Fin.sum_univ_three]
    simp only [hrA0, hrA1, hrA2]
    norm_num
    nlinarith [sq_nonneg (w 1), sq_nonneg (w 2 - 1)]
  have hLB : ∀ w : Fin 3 → ℝ, (1 / 3 : ℝ) ≤ clusterTaskLoss (r bB) w := fun w => by
    unfold clusterTaskLoss altTarget; rw [Fin.sum_univ_three]
    simp only [hrB0, hrB1, hrB2]
    norm_num
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 2 - 1)]
  have hcyc : ∀ k : ℕ, (step^[2 * k] (bA, w₀)).1 = bA ∧ (step^[2 * k + 1] (bA, w₀)).1 = bB := by
    intro k; induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      change signBiasStep (3 / 2) (r bA) bA = bB; exact hAB
    | succ m ih =>
      have h1 : (step^[2 * (m + 1)] (bA, w₀)).1 = bA := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply']
        change signBiasStep (3 / 2) (r (step^[2 * m + 1] (bA, w₀)).1)
          (step^[2 * m + 1] (bA, w₀)).1 = bA
        rw [ih.2]; exact hBA
      have h2 : (step^[2 * (m + 1) + 1] (bA, w₀)).1 = bB := by
        rw [Function.iterate_succ_apply']
        change signBiasStep (3 / 2) (r (step^[2 * (m + 1)] (bA, w₀)).1)
          (step^[2 * (m + 1)] (bA, w₀)).1 = bB
        rw [h1]; exact hAB
      exact ⟨h1, h2⟩
  intro k
  obtain ⟨h1, h2⟩ := hcyc k
  exact ⟨h1, h2, by rw [h1]; exact hLA _, by rw [h2]; exact hLB _⟩

/-! ### 4. Concrete `A60` Multi-Expert Witness -/

/-- **Concrete `A60` Witness (`E = 3, 4` DeepSeek-V3 Bias-Balanced Top-1 MoE)**:
1. `E = 3, β = 1, γ = 3/2, η = 3/2`: proportional update converges globally (`L_t → 0, w_t → ![1, -1, 1]`)
   from EVERY `(b₀, w₀)` including `(0, 3/2, 3/2)` — while DeepSeek-V3 sign update from the exact
   same `(0, 3/2, 3/2)` traps `L_t ≥ 1 / 3` forever in a 2-cycle!
2. `E = 3, β = 1, γ = 4`: proportional update collapses into an exact 3-cycle (`L_t ≥ 4 / 9` forever).
3. `E = 4, β = 1, γ = 5`: proportional update collapses into an exact 4-cycle (`L_t ≥ 1 / 2` forever).
4. `E = 4` single-expert collapse under sign update has exact mean drift `+2 γ`. -/
theorem a60_multi_expert_bias_bal_witness :
    let r3 := clusterCanonRoute (E := 3) 1
    let r4 := clusterCanonRoute (E := 4) 1
    let bA : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let stepProp3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep (3 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let stepSign3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (3 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let stepCol3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep 4 (r3 b) b, clusterExpertStep 1 (r3 b) w)
    let stepCol4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep 5 (r4 b) b, clusterExpertStep 1 (r4 b) w)
    Tendsto (fun t => clusterTaskLoss (r3 (stepProp3^[t] (bA, 0)).1) (stepProp3^[t] (bA, 0)).2)
      atTop (𝓝 0) ∧
    (∀ k : ℕ, (1 / 3 : ℝ) ≤ clusterTaskLoss (r3 (stepSign3^[2 * k] (bA, 0)).1)
      (stepSign3^[2 * k] (bA, 0)).2) ∧
    (∀ t : ℕ, (4 / 9 : ℝ) ≤ clusterTaskLoss
      (r3 (stepCol3^[t] (fun e : Fin 3 => (4 / 3 : ℝ) * (2 - (e.val : ℝ)), 0)).1)
      (stepCol3^[t] (fun e : Fin 3 => (4 / 3 : ℝ) * (2 - (e.val : ℝ)), 0)).2) ∧
    (∀ t : ℕ, (1 / 2 : ℝ) ≤ clusterTaskLoss
      (r4 (stepCol4^[t] (fun e : Fin 4 => (5 / 4 : ℝ) * (3 - (e.val : ℝ)), 0)).1)
      (stepCol4^[t] (fun e : Fin 4 => (5 / 4 : ℝ) * (3 - (e.val : ℝ)), 0)).2) ∧
    (∀ (γ : ℝ) (b : Fin 4 → ℝ),
      ∑ e : Fin 4, signBiasStep γ (fun _ : Fin 4 => (0 : Fin 4)) b e =
        ∑ e : Fin 4, b e + 2 * γ) := by
  intro r3 r4 bA stepProp3 stepSign3 stepCol3 stepCol4
  have hprop := cluster_prop_moe_global_conv (E := 3) (by decide) (β := 1) (γ := 3 / 2) (η := 3 / 2)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r3 (clusterCanonRoute_isTop1 1) bA 0
  have hsign := deepseek_sign_e3_two_cycle_counterexample (3 / 2) 0
  have hcol3 := cluster_prop_moe_cyclic_collapse (E := 3) (by decide) (β := 1) (γ := 4) (η := 1)
    one_pos (by norm_num) r3 (clusterCanonRoute_isTop1 1) 0
  have hcol4 := cluster_prop_moe_cyclic_collapse (E := 4) (by decide) (β := 1) (γ := 5) (η := 1)
    one_pos (by norm_num) r4 (clusterCanonRoute_isTop1 1) 0
  refine ⟨hprop.choose_spec.2.2.1, fun k => (hsign k).2.2.1, ?_, ?_, ?_⟩
  · intro t
    have hb3 : (fun e : Fin 3 => (4 / ((3 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) - 1 - (e.val : ℝ))) =
        (fun e : Fin 3 => (4 / 3 : ℝ) * (2 - (e.val : ℝ))) := by funext e; push_cast; ring
    have h := (hcol3.1 t).2.2.1
    change (4 / 9 : ℝ) ≤ clusterTaskLoss (r3 (stepCol3^[t] (fun e : Fin 3 =>
      (4 / ((3 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) - 1 - (e.val : ℝ)), 0)).1)
      (stepCol3^[t] (fun e : Fin 3 =>
      (4 / ((3 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) - 1 - (e.val : ℝ)), 0)).2 at h
    rw [hb3] at h; exact h
  · intro t
    have hb4 : (fun e : Fin 4 => (5 / ((4 : ℕ) : ℝ)) * (((4 : ℕ) : ℝ) - 1 - (e.val : ℝ))) =
        (fun e : Fin 4 => (5 / 4 : ℝ) * (3 - (e.val : ℝ))) := by funext e; push_cast; ring
    have h := (hcol4.1 t).2.2.2 (by decide : Even 4)
    change (1 / 2 : ℝ) ≤ clusterTaskLoss (r4 (stepCol4^[t] (fun e : Fin 4 =>
      (5 / ((4 : ℕ) : ℝ)) * (((4 : ℕ) : ℝ) - 1 - (e.val : ℝ)), 0)).1)
      (stepCol4^[t] (fun e : Fin 4 =>
      (5 / ((4 : ℕ) : ℝ)) * (((4 : ℕ) : ℝ) - 1 - (e.val : ℝ)), 0)).2 at h
    rw [hb4] at h; exact h
  · intro γ b
    have h := signBiasStep_collapse_drift (N := 4) (E := 4) (by decide) (by decide) γ 0 b
    push_cast at h; linarith

end TheoryLab.NNSubRiemannian.A60MultiExpertBiasBalMoE
