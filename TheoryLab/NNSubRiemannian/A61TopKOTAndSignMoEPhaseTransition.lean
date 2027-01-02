import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sign
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A60MultiExpertBiasBalMoE

/-!
# A61 (`A-5` | General Top-`k` & Sign-Update Upgrade of `A60`):
# Sharp `0 < γ < β` Global Convergence of Sign-Update Top-1 MoE,
# General Top-`k` (`1 ≤ k < E`) Optimal-Transport Dual Potential & `k ↔ E - k` Duality,
# and Tie-Free `k = 1` vs. `2 ≤ k < E` Balancing Dichotomy

Closes two core open gaps left by `A60` (`FRAMEWORK.md` row `A-5`, motivated by DeepSeek-V3
auxiliary-loss-free Top-`k` sign-update load balancing):

1. **Exact Global Convergence & Sharp `γ < β` Phase Transition for Sign-Update Top-1 MoE**:
   On `E`-cluster orthogonal affinities `A60.clusterAff β` with alternating conflicting targets
   `A60.altTarget`, for **ALL `E ≥ 2`, `β > 0`, `0 < η < 2 E`, `(b₀, w₀) ∈ ℝ^E × ℝ^E`**:
   - **`0 < γ < β` (`cluster_sign_moe_global_conv`)**: For **ANY** tie-breaking rule `route`,
     DeepSeek-V3's sign update `b' = b - γ · sign(load - 1 / E)` preserves `[min b₀, max b₀]`
     at every step, strictly decreases the coset-lattice rank `signRank b₀ γ b` whenever any
     cluster is misrouted, escapes in explicit finite time
     `T_esc ≤ E^2 * (⌊(max b₀ - min b₀) / γ⌋₊ + 1)`, permanently freezes `b` at 100%
     specialization (`loadErr = 0`, `∀ c, route b_t c = c`), and drives
     `L_t = (1 - η / E)^{2(t - T_esc)} * L_{T_esc} → 0` and `w_t → altTarget`!
   - **`γ = β` (`cluster_sign_moe_boundary_tie_two_cycle`)**: Exact boundary fails under valid
     tie-breaking (exact 2-cycle trapping `L_t ≥ 1 / E` forever for all `w`).
   - **`γ > β` (`cluster_sign_moe_two_cycle_all_E`)**: For **ALL** tie-breaking rules, starting
     from `b₀ = (0, γ, γ - β/2, ..., γ - β/2)`, every argmax is strictly unique and `b_t`
     enters an exact 2-cycle trapping `L_t ≥ 1 / E` forever for all `w` (strengthening `A60`'s
     `E = 3, γ = 3/2` single-point counterexample to the exact sharp threshold `γ = β` across
     all `E ≥ 2`!).

2. **General Top-`k` (`1 ≤ k ≤ E`) Semi-Discrete OT Dual Potential & `k ↔ E - k` Duality**:
   For **ALL `N ≥ 1`, `E ≥ 1`, `k ≤ E`**, arbitrary affinity matrices `s : Fin N → Fin E → ℝ`,
   biases `b : Fin E → ℝ`, and arbitrary tie-breaking Top-`k` routings `r : Fin N → Finset (Fin E)`:
   - Exact zero-sum load error (`topKLoadErr_sum_zero`), sharp variance bound
     `‖topKLoadErr k r‖₂² ≤ k (1 - k / E)` (`topKLoadErr_normSq_le`),
   - Exact shift invariance (`topKPotential_shift_invariant`) and subgradient law
     `topKLoadErr k r ∈ ∂ topKPotential k hk s b` (`topKPotential_subgradient`),
   - Universal `O(1 / T) + (γ / 2) k (1 - k / E)` proportional-update regret bound
     (`topKPotential_prop_subgrad_rate`),
   - Exact `k ↔ E - k` particle-hole complement duality (`topK_complement_duality`).

3. **Sharp `k = 1` vs. `2 ≤ k < E` Tie-Free Top-`k` Balancing Dichotomy**:
   On `clusterAff β` with `E ≥ 2`, `β > 0`, and ANY bias `b` with `∀ e₁ e₂, b e₁ - b e₂ < β`:
   - **`k = 1` (`cluster_topk_k1_unique_balanced`)**: `r c = {c}` is unique and `topKLoadErr = 0`.
   - **`2 ≤ k < E`, injective `b` (`cluster_topk_injective_imbalance_exact`)**: The unique Top-`k`
     routing forces `k - 1` experts to load `1`, `1` expert to load `k / E`, and `E - k` experts
     to load `1 / E`, yielding the exact strictly positive variance
     `‖topKLoadErr k r‖₂² = (k - 1)(E - k)(E - 1) / E² > 0`! Hence NO injective bias inside the
     margin polytope can ever achieve zero load error or be a fixed point of proportional or
     sign bias updates (`cluster_topk_injective_no_fixed_point`).
   - **Equal-bias contrast (`cluster_topk_equal_bias_cyclic_balanced`)**: At `b = c₀ · 1`, cyclic
     window routing achieves `IsTopKRoute` AND exact `topKLoadErr = 0`.

4. **Concrete Witness (`a61_topk_ot_and_sign_phase_transition_witness`)**.
-/

open scoped BigOperators
open Real Filter Topology
open TheoryLab.NNSubRiemannian.A60MultiExpertBiasBalMoE

namespace TheoryLab.NNSubRiemannian.A61TopKOTAndSignMoE

/-! ### 1. Exact Global Convergence & Sharp `γ < β` Threshold for Sign-Update Top-1 MoE -/

/-- Maximum coordinate of a vector on `Fin E` (`E ≥ 1`). -/
noncomputable def maxVec {E : ℕ} [NeZero E] (b : Fin E → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty b

/-- Minimum coordinate of a vector on `Fin E` (`E ≥ 1`). -/
noncomputable def minVec {E : ℕ} [NeZero E] (b : Fin E → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty b

/-- Finite union of coset grid points `(b₀ e + ℤ · γ) ∩ [minVec b₀, maxVec b₀]` covering every
coordinate ever visited by sign updates starting from `b₀`. -/
noncomputable def reachVals {E : ℕ} [NeZero E] (b₀ : Fin E → ℝ) (γ : ℝ) : Finset ℝ :=
  let m₀ := minVec b₀
  let M₀ := maxVec b₀
  let K := Nat.floor ((M₀ - m₀) / γ) + 1
  Finset.univ.biUnion fun e : Fin E =>
    (Finset.range K).image fun j : ℕ =>
      b₀ e - (Nat.floor ((b₀ e - m₀) / γ) : ℝ) * γ + (j : ℝ) * γ

/-- Strict natural-number Lyapunov rank for sign-update Top-1 MoE:
`(number of reachable grid values strictly below maxVec b) * E + #{e | b e = maxVec b}`. -/
noncomputable def signRank {E : ℕ} [NeZero E] (b₀ : Fin E → ℝ) (γ : ℝ) (b : Fin E → ℝ) : ℕ :=
  E * ((reachVals b₀ γ).filter fun v => v < maxVec b).card +
    (Finset.univ.filter fun e : Fin E => b e = maxVec b).card

lemma le_maxVec {E : ℕ} [NeZero E] (b : Fin E → ℝ) (e : Fin E) : b e ≤ maxVec b :=
  Finset.le_sup' (f := b) (Finset.mem_univ e)

lemma minVec_le {E : ℕ} [NeZero E] (b : Fin E → ℝ) (e : Fin E) : minVec b ≤ b e :=
  Finset.inf'_le (f := b) (Finset.mem_univ e)

lemma exists_eq_maxVec {E : ℕ} [NeZero E] (b : Fin E → ℝ) : ∃ e : Fin E, b e = maxVec b := by
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin E)) b
  exact ⟨e, he.symm⟩

lemma exists_eq_minVec {E : ℕ} [NeZero E] (b : Fin E → ℝ) : ∃ e : Fin E, b e = minVec b := by
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin E)) b
  exact ⟨e, he.symm⟩

private lemma cluster_loadErr_pos_iff {E : ℕ} (hE : 0 < E) (r : Fin E → Fin E) (e : Fin E) :
    0 < loadErr r e ↔ 2 ≤ (Finset.univ.filter fun c : Fin E => r c = e).card := by
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hrew : loadErr r e =
      (((Finset.univ.filter fun c : Fin E => r c = e).card : ℝ) - 1) / (E : ℝ) := by
    unfold loadErr empLoad
    have hs : ∑ c : Fin E, (if r c = e then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun c : Fin E => r c = e).card : ℝ) := by
      simp
    rw [hs]; ring
  rw [hrew, div_pos_iff_of_pos_right hEpos]
  constructor
  · intro h
    have h1 : (1 : ℝ) < ((Finset.univ.filter fun c : Fin E => r c = e).card : ℝ) := by linarith
    have h2 : 1 < (Finset.univ.filter fun c : Fin E => r c = e).card := by exact_mod_cast h1
    omega
  · intro h
    have h1 : (2 : ℝ) ≤ ((Finset.univ.filter fun c : Fin E => r c = e).card : ℝ) := by
      exact_mod_cast h
    linarith

private lemma cluster_loadErr_neg_iff {E : ℕ} (hE : 0 < E) (r : Fin E → Fin E) (e : Fin E) :
    loadErr r e < 0 ↔ (Finset.univ.filter fun c : Fin E => r c = e).card = 0 := by
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hrew : loadErr r e =
      (((Finset.univ.filter fun c : Fin E => r c = e).card : ℝ) - 1) / (E : ℝ) := by
    unfold loadErr empLoad
    have hs : ∑ c : Fin E, (if r c = e then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun c : Fin E => r c = e).card : ℝ) := by
      simp
    rw [hs]; ring
  rw [hrew, div_neg_iff]
  constructor
  · rintro (⟨hpos, _⟩ | ⟨hneg, _⟩)
    · linarith
    · have h1 : ((Finset.univ.filter fun c : Fin E => r c = e).card : ℝ) < 1 := by linarith
      have h2 : (Finset.univ.filter fun c : Fin E => r c = e).card < 1 := by exact_mod_cast h1
      omega
  · intro h0
    right
    refine ⟨by rw [h0]; norm_num, hEpos⟩

/-- One-step interval preservation and strict `maxVec`-level decrease for sign updates with
`0 < γ < β` on `clusterAff β`. -/
lemma signBiasStep_cluster_step_bounds {E : ℕ} [NeZero E] {β γ : ℝ}
    (_hβ : 0 < β) (hγ0 : 0 < γ) (hγ_lt : γ < β)
    {b : Fin E → ℝ} {r : Fin E → Fin E} (hr : IsTop1Route (clusterAff β) b r) :
    let b' := signBiasStep γ r b
    (∀ e : Fin E, minVec b ≤ b' e ∧ b' e ≤ maxVec b) ∧
    (∀ e : Fin E, b' e = maxVec b → b e = maxVec b) ∧
    ((∃ c : Fin E, r c ≠ c) →
      maxVec b' < maxVec b ∨
        (maxVec b' = maxVec b ∧
          (Finset.univ.filter fun e : Fin E => b' e = maxVec b').card <
          (Finset.univ.filter fun e : Fin E => b e = maxVec b).card)) := by
  intro b'
  have hE : 0 < E := Nat.pos_of_ne_zero (NeZero.ne E)
  have hcoord : ∀ e : Fin E,
      minVec b ≤ b' e ∧ b' e ≤ maxVec b ∧ (loadErr r e ≠ 0 → b' e < maxVec b) := fun e => by
    dsimp only [b', signBiasStep]
    rcases lt_trichotomy (loadErr r e) 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg]
      have hc0 : (Finset.univ.filter fun c : Fin E => r c = e).card = 0 :=
        (cluster_loadErr_neg_iff hE r e).mp hneg
      have hre : r e ≠ e := fun heq => by
        have hmem : e ∈ Finset.univ.filter (fun c : Fin E => r c = e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, heq⟩
        have hcp : 0 < (Finset.univ.filter fun c : Fin E => r c = e).card :=
          Finset.card_pos.mpr ⟨e, hmem⟩
        omega
      have hloss := hr e e
      unfold clusterAff at hloss
      rw [if_pos rfl, if_neg (Ne.symm hre)] at hloss
      have hle_M : b (r e) ≤ maxVec b := le_maxVec b (r e)
      have hm_le : minVec b ≤ b e := minVec_le b e
      exact ⟨by linarith, by linarith, fun _ => by linarith⟩
    · rw [hzero, Real.sign_zero]
      have hm_le : minVec b ≤ b e := minVec_le b e
      have hle_M : b e ≤ maxVec b := le_maxVec b e
      exact ⟨by linarith, by linarith, fun h => absurd rfl h⟩
    · rw [Real.sign_of_pos hpos]
      have hc2 : 2 ≤ (Finset.univ.filter fun c : Fin E => r c = e).card :=
        (cluster_loadErr_pos_iff hE r e).mp hpos
      have hex_ne : ∃ c : Fin E, r c = e ∧ c ≠ e := by
        by_contra hall; push_neg at hall
        have hsub : Finset.univ.filter (fun c : Fin E => r c = e) ⊆ {e} := fun c hc => by
          rw [Finset.mem_singleton]
          exact hall c (Finset.mem_filter.mp hc).2
        have hle1 := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle1
        omega
      obtain ⟨c, hrc, hce⟩ := hex_ne
      have hwin := hr c c
      unfold clusterAff at hwin
      rw [if_pos rfl, hrc, if_neg hce] at hwin
      have hm_le : minVec b ≤ b c := minVec_le b c
      have hle_M : b e ≤ maxVec b := le_maxVec b e
      exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  have hkeep : ∀ e : Fin E, b' e = maxVec b → b e = maxVec b := fun e he => by
    have h0 : loadErr r e = 0 := by
      by_contra hne
      linarith [(hcoord e).2.2 hne]
    dsimp only [b', signBiasStep] at he
    rw [h0, Real.sign_zero, mul_zero, sub_zero] at he
    exact he
  have hM_le : maxVec b' ≤ maxVec b :=
    Finset.sup'_le _ _ fun e _ => (hcoord e).2.1
  refine ⟨fun e => ⟨(hcoord e).1, (hcoord e).2.1⟩, hkeep, ?_⟩
  rintro ⟨c, hne⟩
  rcases hM_le.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    rw [heq]
    have hsub : (Finset.univ.filter fun e : Fin E => b' e = maxVec b) ⊆
        (Finset.univ.filter fun e : Fin E => b e = maxVec b) := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, hkeep e (Finset.mem_filter.mp he).2⟩
    obtain ⟨eMax, heMax⟩ := exists_eq_maxVec b
    have hbc_lt : b c < maxVec b := by
      have h := hr c c
      unfold clusterAff at h
      rw [if_pos rfl, if_neg (Ne.symm hne)] at h
      linarith [le_maxVec b (r c)]
    have hc_ne_max : c ≠ eMax := fun h => by rw [h, heMax] at hbc_lt; linarith
    have hbrc_eq : b (r c) = maxVec b := by
      apply le_antisymm (le_maxVec b (r c))
      have h := hr c eMax
      unfold clusterAff at h
      rw [if_neg (Ne.symm hne), if_neg hc_ne_max] at h
      linarith
    have hr_self : r (r c) = r c := by
      by_contra hne2
      have h := hr (r c) (r c)
      unfold clusterAff at h
      rw [if_pos rfl, if_neg (Ne.symm hne2)] at h
      linarith [le_maxVec b (r (r c))]
    have hpair_sub : ({c, r c} : Finset (Fin E)) ⊆
        Finset.univ.filter (fun c' : Fin E => r c' = r c) := fun x hx => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl
      · rfl
      · exact hr_self
    have hcard_ge2 : 2 ≤ (Finset.univ.filter fun c' : Fin E => r c' = r c).card := by
      have hc2 := Finset.card_le_card hpair_sub
      rwa [Finset.card_pair hne.symm] at hc2
    have hpos_rc : 0 < loadErr r (r c) := (cluster_loadErr_pos_iff hE r (r c)).mpr hcard_ge2
    have hrc_mem : r c ∈ Finset.univ.filter fun e : Fin E => b e = maxVec b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbrc_eq⟩
    have hrc_not : r c ∉ Finset.univ.filter fun e : Fin E => b' e = maxVec b := fun hm => by
      have hb' := (Finset.mem_filter.mp hm).2
      linarith [(hcoord (r c)).2.2 hpos_rc.ne']
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun hsame => hrc_not (hsame ▸ hrc_mem)⟩)

private lemma mem_reachVals_of_coset {E : ℕ} [NeZero E] {b₀ b : Fin E → ℝ} {γ : ℝ}
    (hγ : 0 < γ)
    (hbox : ∀ e : Fin E, minVec b₀ ≤ b e ∧ b e ≤ maxVec b₀)
    (hcoset : ∀ e : Fin E, ∃ k : ℤ, b e = b₀ e + (k : ℝ) * γ)
    (e : Fin E) : b e ∈ reachVals b₀ γ := by
  obtain ⟨k, hk⟩ := hcoset e
  set m₀ := minVec b₀
  set M₀ := maxVec b₀
  set n₀ : ℕ := Nat.floor ((b₀ e - m₀) / γ)
  have hb0_ge : 0 ≤ (b₀ e - m₀) / γ := div_nonneg (sub_nonneg.mpr (minVec_le b₀ e)) hγ.le
  have hfl_le : (n₀ : ℝ) * γ ≤ b₀ e - m₀ := (le_div_iff₀ hγ).mp (Nat.floor_le hb0_ge)
  have hfl_lt : b₀ e - m₀ < ((n₀ : ℝ) + 1) * γ := (div_lt_iff₀ hγ).mp (Nat.lt_floor_add_one _)
  set a : ℝ := b₀ e - (n₀ : ℝ) * γ
  have ha_ge : m₀ ≤ a := by linarith
  have ha_lt : a < m₀ + γ := by linarith
  have hb_eq : b e = a + ((((n₀ : ℤ) + k : ℤ)) : ℝ) * γ := by
    rw [hk]; dsimp only [a]; push_cast; ring
  have hz_ge : (0 : ℤ) ≤ (n₀ : ℤ) + k := by
    by_contra hlt; push_neg at hlt
    have hle_m1 : ((((n₀ : ℤ) + k : ℤ)) : ℝ) ≤ -1 := by
      exact_mod_cast (by omega : (n₀ : ℤ) + k ≤ -1)
    have hprod : ((((n₀ : ℤ) + k : ℤ)) : ℝ) * γ ≤ -γ := by nlinarith
    have hb_ge : m₀ ≤ b e := (hbox e).1
    linarith
  set j : ℕ := ((n₀ : ℤ) + k).toNat
  have hj_cast : (j : ℝ) = ((((n₀ : ℤ) + k : ℤ)) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz_ge
  have hb_j : b e = a + (j : ℝ) * γ := by rw [hb_eq, ← hj_cast]
  have hj_le_floor : j ≤ Nat.floor ((M₀ - m₀) / γ) := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hγ]
    have hb_le : b e ≤ M₀ := (hbox e).2
    linarith
  unfold reachVals
  exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_floor), hb_j.symm⟩⟩

private lemma reachVals_card_le {E : ℕ} [NeZero E] (b₀ : Fin E → ℝ) (γ : ℝ) :
    (reachVals b₀ γ).card ≤ E * (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1) := by
  unfold reachVals
  calc (Finset.univ.biUnion fun e : Fin E =>
          (Finset.range (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1)).image fun j : ℕ =>
            b₀ e - (Nat.floor ((b₀ e - minVec b₀) / γ) : ℝ) * γ + (j : ℝ) * γ).card
      ≤ ∑ e : Fin E, ((Finset.range (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1)).image
          fun j : ℕ => b₀ e - (Nat.floor ((b₀ e - minVec b₀) / γ) : ℝ) * γ + (j : ℝ) * γ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e : Fin E, (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1) :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
    _ = E * (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1) := by
        simp [Finset.sum_const, Fintype.card_fin]

/-- **Global All-`E` DeepSeek-V3 Sign-Update Top-1 MoE Convergence (`0 < γ < β`)**:
For **ALL** `E ≥ 2`, `β > 0`, `0 < γ < β`, `0 < η < 2 E`, `(b₀, w₀) ∈ ℝ^E × ℝ^E`, and **ANY**
tie-breaking routing map `route`:
1. Keeps `minVec b₀ ≤ b_t e ≤ maxVec b₀` at every step `t`,
2. Escapes imbalance in explicit finite time `T_esc ≤ E^2 * (⌊(maxVec b₀ - minVec b₀) / γ⌋₊ + 1)`,
3. Permanently freezes `b` at 100% specialization (`loadErr = 0`, `∀ c, route b_t c = c`),
4. Drives `L_t = (1 - η / E)^{2(t - T_esc)} * L_{T_esc} → 0` and `w_t → altTarget`. -/
theorem cluster_sign_moe_global_conv {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_lt : γ < β)
    (hη0 : 0 < η) (hη_hi : η < 2 * (E : ℝ))
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (b₀ w₀ : Fin E → ℝ) :
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    let Tmax : ℕ := E * E * (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1)
    ∃ Tesc : ℕ, Tesc ≤ Tmax ∧
      (∀ t : ℕ, ∀ e : Fin E, minVec b₀ ≤ (step^[t] (b₀, w₀)).1 e ∧
        (step^[t] (b₀, w₀)).1 e ≤ maxVec b₀) ∧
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
  intro step Tmax
  have hE_pos : 0 < E := by omega
  have hEposR : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
  have hinv : ∀ t : ℕ,
      (∀ e : Fin E, minVec b₀ ≤ (step^[t] (b₀, w₀)).1 e ∧ (step^[t] (b₀, w₀)).1 e ≤ maxVec b₀) ∧
      (∀ e : Fin E, ∃ k : ℤ, (step^[t] (b₀, w₀)).1 e = b₀ e + (k : ℝ) * γ) := by
    intro t; induction t with
    | zero =>
      exact ⟨fun e => ⟨minVec_le b₀ e, le_maxVec b₀ e⟩, fun e => ⟨0, by simp⟩⟩
    | succ s ih =>
      have hst : (step^[s + 1] (b₀, w₀)).1 =
          signBiasStep γ (route (step^[s] (b₀, w₀)).1) (step^[s] (b₀, w₀)).1 := by
        rw [Function.iterate_succ_apply']
      have hsb := (signBiasStep_cluster_step_bounds hβ hγ0 hγ_lt (hroute (step^[s] (b₀, w₀)).1)).1
      have hmin_ge : minVec b₀ ≤ minVec (step^[s] (b₀, w₀)).1 :=
        Finset.le_inf' _ _ fun e _ => (ih.1 e).1
      have hmax_le : maxVec (step^[s] (b₀, w₀)).1 ≤ maxVec b₀ :=
        Finset.sup'_le _ _ fun e _ => (ih.1 e).2
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [hst]
        exact ⟨hmin_ge.trans (hsb e).1, (hsb e).2.trans hmax_le⟩
      · rw [hst]; unfold signBiasStep
        obtain ⟨k, hk⟩ := ih.2 e
        rcases lt_trichotomy (loadErr (route (step^[s] (b₀, w₀)).1) e) 0 with hneg | hzero | hpos
        · rw [Real.sign_of_neg hneg]; exact ⟨k + 1, by rw [hk]; push_cast; ring⟩
        · rw [hzero, Real.sign_zero]; exact ⟨k, by rw [hk]; ring⟩
        · rw [Real.sign_of_pos hpos]; exact ⟨k - 1, by rw [hk]; push_cast; ring⟩
  have hmem_max : ∀ t : ℕ, maxVec (step^[t] (b₀, w₀)).1 ∈ reachVals b₀ γ := fun t => by
    obtain ⟨e, he⟩ := exists_eq_maxVec (step^[t] (b₀, w₀)).1
    rw [← he]
    exact mem_reachVals_of_coset hγ0 (hinv t).1 (hinv t).2 e
  have hrank_dec : ∀ t : ℕ, (∃ c : Fin E, route (step^[t] (b₀, w₀)).1 c ≠ c) →
      signRank b₀ γ (step^[t + 1] (b₀, w₀)).1 + 1 ≤ signRank b₀ γ (step^[t] (b₀, w₀)).1 := by
    intro t hmis
    have hst : (step^[t + 1] (b₀, w₀)).1 =
        signBiasStep γ (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).1 := by
      rw [Function.iterate_succ_apply']
    have hd := (signBiasStep_cluster_step_bounds hβ hγ0 hγ_lt (hroute (step^[t] (b₀, w₀)).1)).2.2 hmis
    rw [hst]
    unfold signRank
    rcases hd with hlt | ⟨heq, hcard_lt⟩
    · have hsub : ((reachVals b₀ γ).filter fun v => v < maxVec (signBiasStep γ (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).1)) ⊂
          ((reachVals b₀ γ).filter fun v => v < maxVec (step^[t] (b₀, w₀)).1) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun hsame => ?_⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
            (Finset.mem_filter.mp hv).2.trans hlt⟩
        · have hm : maxVec (step^[t + 1] (b₀, w₀)).1 ∈
              (reachVals b₀ γ).filter fun v => v < maxVec (step^[t] (b₀, w₀)).1 :=
            Finset.mem_filter.mpr ⟨hmem_max (t + 1), by simpa only [hst] using hlt⟩
          rw [← hsame] at hm
          simp only [hst] at hm
          exact lt_irrefl _ (Finset.mem_filter.mp hm).2
      have hc1 := Finset.card_lt_card hsub
      have hc2_le : (Finset.univ.filter fun e : Fin E =>
          signBiasStep γ (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).1 e =
            maxVec (signBiasStep γ (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).1)).card ≤ E :=
        (Finset.card_filter_le _ _).trans (by simp [Fintype.card_fin])
      obtain ⟨eMax, heMax⟩ := exists_eq_maxVec (step^[t] (b₀, w₀)).1
      have hc2_pos : 1 ≤ (Finset.univ.filter fun e : Fin E =>
          (step^[t] (b₀, w₀)).1 e = maxVec (step^[t] (b₀, w₀)).1).card :=
        Finset.card_pos.mpr ⟨eMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heMax⟩⟩
      nlinarith
    · rw [heq] at hcard_lt; rw [heq]; omega
  have hrank0_le : signRank b₀ γ b₀ ≤ Tmax := by
    unfold signRank
    have hfilt_le : ((reachVals b₀ γ).filter fun v => v < maxVec b₀).card ≤
        (reachVals b₀ γ).card - 1 := by
      have hsub : ((reachVals b₀ γ).filter fun v => v < maxVec b₀) ⊆
          (reachVals b₀ γ).erase (maxVec b₀) := fun v hv =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.ne, (Finset.mem_filter.mp hv).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simpa using hmem_max 0)] at hc
      exact hc
    have hcard_le_E : (Finset.univ.filter fun e : Fin E => b₀ e = maxVec b₀).card ≤ E :=
      (Finset.card_filter_le _ _).trans (by simp [Fintype.card_fin])
    have hr_le := reachVals_card_le b₀ γ
    have hr_pos : 1 ≤ (reachVals b₀ γ).card := Finset.card_pos.mpr ⟨maxVec b₀, by simpa using hmem_max 0⟩
    have hmul : E * ((reachVals b₀ γ).filter fun v => v < maxVec b₀).card + E ≤
        E * (reachVals b₀ γ).card := by
      calc E * ((reachVals b₀ γ).filter fun v => v < maxVec b₀).card + E
          ≤ E * ((reachVals b₀ γ).card - 1) + E := by nlinarith
        _ = E * (reachVals b₀ γ).card := by
            rw [show E * ((reachVals b₀ γ).card - 1) + E =
              E * (((reachVals b₀ γ).card - 1) + 1) by ring, Nat.sub_add_cancel hr_pos]
    calc E * ((reachVals b₀ γ).filter fun v => v < maxVec b₀).card +
            (Finset.univ.filter fun e : Fin E => b₀ e = maxVec b₀).card
        ≤ E * ((reachVals b₀ γ).filter fun v => v < maxVec b₀).card + E := by omega
      _ ≤ E * (reachVals b₀ γ).card := hmul
      _ ≤ E * (E * (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1)) := Nat.mul_le_mul_left E hr_le
      _ = Tmax := by dsimp only [Tmax]; ring
  have hex : ∃ t : ℕ, t ≤ Tmax ∧ ∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c := by
    by_contra hno; push_neg at hno
    have hdec : ∀ k ≤ Tmax + 1, signRank b₀ γ (step^[k] (b₀, w₀)).1 + k ≤ signRank b₀ γ b₀ := by
      intro k; induction k with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' := ih (by omega)
        have hstep := hrank_dec m (hno m (by omega))
        omega
    have hfin := hdec (Tmax + 1) le_rfl
    omega
  let Tesc := Nat.find hex
  have hTspec := Nat.find_spec hex
  have hfreeze : ∀ k : ℕ,
      (step^[Tesc + k] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
      (∀ e : Fin E, (step^[Tesc + k] (b₀, w₀)).2 e - altTarget e =
        (1 - η / (E : ℝ)) ^ k * ((step^[Tesc] (b₀, w₀)).2 e - altTarget e)) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hsp_m : ∀ c : Fin E, route (step^[Tesc + m] (b₀, w₀)).1 c = c := by
        rw [ih.1]; exact hTspec.2
      have hbal_m : ∀ e : Fin E, loadErr (route (step^[Tesc + m] (b₀, w₀)).1) e = 0 :=
        (cluster_balanced_iff_specialized hE_pos hβ (hroute _)).mpr hsp_m
      have hstep_m : step^[Tesc + (m + 1)] (b₀, w₀) = step (step^[Tesc + m] (b₀, w₀)) := by
        rw [show Tesc + (m + 1) = (Tesc + m) + 1 by omega, Function.iterate_succ_apply']
      refine ⟨?_, fun e => ?_⟩
      · rw [hstep_m]; dsimp only [step]
        have : signBiasStep γ (route (step^[Tesc + m] (b₀, w₀)).1) (step^[Tesc + m] (b₀, w₀)).1 =
            (step^[Tesc + m] (b₀, w₀)).1 := by
          funext e; simp [signBiasStep, hbal_m e, Real.sign_zero]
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
    have hsp : ∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c := by rw [hb]; exact hTspec.2
    have hbal : ∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0 :=
      (cluster_balanced_iff_specialized hE_pos hβ (hroute _)).mpr hsp
    have hsp0 : ∀ c : Fin E, route (step^[Tesc] (b₀, w₀)).1 c = c := hTspec.2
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
    exact ⟨by have : η / (E : ℝ) < 2 := (div_lt_iff₀ hEposR).mpr hη_hi; linarith,
           by have : 0 < η / (E : ℝ) := div_pos hη0 hEposR; linarith⟩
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
  exact ⟨Tesc, hTspec.1, fun t => (hinv t).1, hmain_ge, hL_tend, hw_tend⟩

private lemma clusterTaskLoss_collision_floor {E : ℕ} (hE : 2 ≤ E)
    (r : Fin E → Fin E) (w : Fin E → ℝ) (eStar : Fin E)
    (h0 : r ⟨0, by omega⟩ = eStar) (h1 : r ⟨1, by omega⟩ = eStar) :
    (1 / (E : ℝ)) ≤ clusterTaskLoss r w := by
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
  let c0 : Fin E := ⟨0, by omega⟩
  let c1 : Fin E := ⟨1, by omega⟩
  have hne : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; norm_num [c0, c1] at this
  have hsub : ({c0, c1} : Finset (Fin E)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge : ∑ c ∈ ({c0, c1} : Finset (Fin E)), (w (r c) - altTarget c) ^ 2 ≤
      ∑ c : Fin E, (w (r c) - altTarget c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [Finset.sum_pair hne, h0, h1] at hsum_ge
  have ht0 : altTarget c0 = 1 := by simp [altTarget, c0]
  have ht1 : altTarget c1 = -1 := by simp [altTarget, c1]
  rw [ht0, ht1] at hsum_ge
  have hge2 : (2 : ℝ) ≤ ∑ c : Fin E, (w (r c) - altTarget c) ^ 2 := by
    nlinarith [sq_nonneg (w eStar)]
  unfold clusterTaskLoss
  calc (1 / (E : ℝ)) = (1 / (2 * (E : ℝ))) * 2 := by field_simp [hEpos.ne']
    _ ≤ (1 / (2 * (E : ℝ))) * ∑ c : Fin E, (w (r c) - altTarget c) ^ 2 :=
        mul_le_mul_of_nonneg_left hge2 (by positivity)

/-- **Sharp `γ > β` All-`E` Sign-Update 2-Cycle (Unique Argmax, Arbitrary Tie-Breaking)**:
For ALL `E ≥ 2`, `β > 0`, `γ > β`, `η : ℝ`, `w₀ : Fin E → ℝ`, and **ANY** tie-breaking rule
`route`, starting from `bA = (0, γ, γ - β/2, ..., γ - β/2)`, every argmax is strictly unique
and `b_t` alternates `bA ↔ bB`, colliding conflicting clusters `0` (`+1`) and `1` (`-1`) so
`clusterTaskLoss ≥ 1 / E` forever! -/
theorem cluster_sign_moe_two_cycle_all_E {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ : β < γ)
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then γ else γ - β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then γ else γ - β / 2
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    ∀ k : ℕ,
      (step^[2 * k] (bA, w₀)).1 = bA ∧
      (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2 := by
  intro bA bB step
  have hE_pos : 0 < E := by omega
  let e0 : Fin E := ⟨0, by omega⟩
  let e1 : Fin E := ⟨1, by omega⟩
  have hrA : ∀ c : Fin E, route bA c = if c.val = 0 then e1 else c := fun c => by
    by_contra hne
    have h := hroute bA c (if c.val = 0 then e1 else c)
    unfold clusterAff at h
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte] at h hne
      have hr_ne : route bA c ≠ e1 := hne
      have hrv_ne1 : (route bA c).val ≠ 1 := fun hv => hr_ne (Fin.ext hv)
      have hc_eq : c = e0 := Fin.ext hc0
      have hc_ne_e1 : c ≠ e1 := by intro he; have := congrArg Fin.val he; norm_num [hc0, e1] at this
      rw [if_neg hc_ne_e1] at h
      dsimp only [bA] at h
      simp only [show e1.val = 1 from rfl, one_ne_zero, ↓reduceIte] at h
      by_cases hrc : (route bA c).val = 0
      · rw [if_pos (Fin.ext (by omega : c.val = (route bA c).val)), if_pos hrc] at h
        linarith
      · rw [if_neg (by intro he; exact hrc (by rw [← he]; exact hc0)), if_neg hrc, if_neg hrv_ne1] at h
        linarith
    · simp only [hc0, ↓reduceIte] at h hne
      rw [if_neg (Ne.symm hne)] at h
      dsimp only [bA] at h
      by_cases hc1 : c.val = 1
      · simp only [hc1, one_ne_zero, ↓reduceIte] at h
        by_cases hrv0 : (route bA c).val = 0
        · rw [if_pos hrv0] at h; linarith
        · by_cases hrv1 : (route bA c).val = 1
          · exact hne (Fin.ext (by omega))
          · rw [if_neg hrv0, if_neg hrv1] at h; linarith
      · simp only [hc0, hc1, ↓reduceIte] at h
        by_cases hrv0 : (route bA c).val = 0
        · rw [if_pos hrv0] at h; linarith
        · by_cases hrv1 : (route bA c).val = 1
          · rw [if_neg hrv0, if_pos hrv1] at h; linarith
          · rw [if_neg hrv0, if_neg hrv1] at h; linarith
  have hrB : ∀ c : Fin E, route bB c = if c.val = 1 then e0 else c := fun c => by
    by_contra hne
    have h := hroute bB c (if c.val = 1 then e0 else c)
    unfold clusterAff at h
    by_cases hc1 : c.val = 1
    · simp only [hc1, ↓reduceIte] at h hne
      have hrv_ne0 : (route bB c).val ≠ 0 := fun hv => hne (Fin.ext hv)
      have hc_ne_e0 : c ≠ e0 := by intro he; have := congrArg Fin.val he; norm_num [hc1, e0] at this
      rw [if_neg hc_ne_e0] at h
      dsimp only [bB] at h
      simp only [show e0.val = 0 from rfl, zero_ne_one, ↓reduceIte] at h
      by_cases hrc : (route bB c).val = 1
      · rw [if_pos (Fin.ext (by omega : c.val = (route bB c).val)), if_pos hrc] at h
        linarith
      · rw [if_neg (by intro he; exact hrc (by rw [← he]; exact hc1)), if_neg hrc, if_neg hrv_ne0] at h
        linarith
    · simp only [hc1, ↓reduceIte] at h hne
      rw [if_neg (Ne.symm hne)] at h
      dsimp only [bB] at h
      by_cases hc0 : c.val = 0
      · simp only [hc0, zero_ne_one, ↓reduceIte] at h
        by_cases hrv1 : (route bB c).val = 1
        · rw [if_pos hrv1] at h; linarith
        · by_cases hrv0 : (route bB c).val = 0
          · exact hne (Fin.ext (by omega))
          · rw [if_neg hrv1, if_neg hrv0] at h; linarith
      · simp only [hc1, hc0, ↓reduceIte] at h
        by_cases hrv1 : (route bB c).val = 1
        · rw [if_pos hrv1] at h; linarith
        · by_cases hrv0 : (route bB c).val = 0
          · rw [if_neg hrv1, if_pos hrv0] at h; linarith
          · rw [if_neg hrv1, if_neg hrv0] at h; linarith
  have hAB : signBiasStep γ (route bA) bA = bB := by
    funext e; unfold signBiasStep; dsimp only [bA, bB]
    have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
    by_cases he0 : e.val = 0
    · have hc0 : (Finset.univ.filter fun c : Fin E => route bA c = e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _; rw [hrA c]; split_ifs with h
        · intro heq; have := congrArg Fin.val heq; simp only [e1, he0] at this; omega
        · intro heq; exact h (by rw [heq, he0])
      have hneg : loadErr (route bA) e < 0 := (cluster_loadErr_neg_iff hE_pos _ e).mpr hc0
      rw [Real.sign_of_neg hneg]; simp [he0]
    · by_cases he1 : e.val = 1
      · have he_eq : e = e1 := Fin.ext he1
        have hpair : ({e0, e1} : Finset (Fin E)) ⊆ Finset.univ.filter fun c : Fin E => route bA c = e := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rw [hrA x]; rcases hx with rfl | rfl
          · simp [e0, he_eq]
          · simp [e1, he_eq]
        have hne01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; norm_num [e0, e1] at this
        have hc2 : 2 ≤ (Finset.univ.filter fun c : Fin E => route bA c = e).card := by
          have := Finset.card_le_card hpair; rwa [Finset.card_pair hne01] at this
        have hpos : 0 < loadErr (route bA) e := (cluster_loadErr_pos_iff hE_pos _ e).mpr hc2
        rw [Real.sign_of_pos hpos]; simp [he1]
      · have hfilt : Finset.univ.filter (fun c : Fin E => route bA c = e) = {e} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hrA c]; split_ifs with h
          · constructor
            · intro heq; exfalso; have := congrArg Fin.val heq; simp [e1] at this; exact he1 this.symm
            · intro heq; exfalso; exact he0 (by rw [← heq, h])
          · rfl
        have hload0 : loadErr (route bA) e = 0 := by
          unfold loadErr empLoad
          have hs : ∑ c : Fin E, (if route bA c = e then (1 : ℝ) else 0) = 1 := by
            simp [hfilt]
          rw [hs, mul_one, sub_self]
        rw [hload0, Real.sign_zero]; simp [he0, he1]
  have hBA : signBiasStep γ (route bB) bB = bA := by
    funext e; unfold signBiasStep; dsimp only [bA, bB]
    by_cases he1 : e.val = 1
    · have hc0 : (Finset.univ.filter fun c : Fin E => route bB c = e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _; rw [hrB c]; split_ifs with h
        · intro heq; have := congrArg Fin.val heq; simp only [e0, he1] at this; omega
        · intro heq; exact h (by rw [heq, he1])
      have hneg : loadErr (route bB) e < 0 := (cluster_loadErr_neg_iff hE_pos _ e).mpr hc0
      rw [Real.sign_of_neg hneg]; simp [he1]
    · by_cases he0 : e.val = 0
      · have he_eq : e = e0 := Fin.ext he0
        have hpair : ({e0, e1} : Finset (Fin E)) ⊆ Finset.univ.filter fun c : Fin E => route bB c = e := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rw [hrB x]; rcases hx with rfl | rfl
          · simp [e0, he_eq]
          · simp [e1, he_eq]
        have hne01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; norm_num [e0, e1] at this
        have hc2 : 2 ≤ (Finset.univ.filter fun c : Fin E => route bB c = e).card := by
          have := Finset.card_le_card hpair; rwa [Finset.card_pair hne01] at this
        have hpos : 0 < loadErr (route bB) e := (cluster_loadErr_pos_iff hE_pos _ e).mpr hc2
        rw [Real.sign_of_pos hpos]; simp [he0]
      · have hfilt : Finset.univ.filter (fun c : Fin E => route bB c = e) = {e} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hrB c]; split_ifs with h
          · constructor
            · intro heq; exfalso; have := congrArg Fin.val heq; simp [e0] at this; exact he0 this.symm
            · intro heq; exfalso; exact he1 (by rw [← heq, h])
          · rfl
        have hload0 : loadErr (route bB) e = 0 := by
          unfold loadErr empLoad
          have hs : ∑ c : Fin E, (if route bB c = e then (1 : ℝ) else 0) = 1 := by
            simp [hfilt]
          rw [hs, mul_one, sub_self]
        rw [hload0, Real.sign_zero]; simp [he0, he1]
  have hcyc : ∀ k : ℕ, (step^[2 * k] (bA, w₀)).1 = bA ∧ (step^[2 * k + 1] (bA, w₀)).1 = bB := by
    intro k; induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      change signBiasStep γ (route bA) bA = bB; exact hAB
    | succ m ih =>
      have h1 : (step^[2 * (m + 1)] (bA, w₀)).1 = bA := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply']
        change signBiasStep γ (route (step^[2 * m + 1] (bA, w₀)).1)
          (step^[2 * m + 1] (bA, w₀)).1 = bA
        rw [ih.2]; exact hBA
      have h2 : (step^[2 * (m + 1) + 1] (bA, w₀)).1 = bB := by
        rw [Function.iterate_succ_apply']
        change signBiasStep γ (route (step^[2 * (m + 1)] (bA, w₀)).1)
          (step^[2 * (m + 1)] (bA, w₀)).1 = bB
        rw [h1]; exact hAB
      exact ⟨h1, h2⟩
  intro k
  obtain ⟨h1, h2⟩ := hcyc k
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1]; exact clusterTaskLoss_collision_floor hE (route bA) _ e1
      (by simp [hrA, e1]) (by simp [hrA, e1])
  · rw [h2]; exact clusterTaskLoss_collision_floor hE (route bB) _ e0
      (by simp [hrB, e0]) (by simp [hrB, e0])

/-- **Exact `γ = β` Boundary Tie-Breaking 2-Cycle (All `E ≥ 2`)**:
Shows strictness of `γ < β` in `cluster_sign_moe_global_conv`: at exact `γ = β`, there exists a
valid Top-1 routing rule `route` producing an exact 2-cycle with `clusterTaskLoss ≥ 1 / E` forever. -/
theorem cluster_sign_moe_boundary_tie_two_cycle {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β η : ℝ} (hβ : 0 < β) (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then β else β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then β else β / 2
    ∃ route : (Fin E → ℝ) → Fin E → Fin E,
      (∀ b, IsTop1Route (clusterAff β) b (route b)) ∧
      let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep β (route b) b, clusterExpertStep η (route b) w)
      ∀ k : ℕ,
        (step^[2 * k] (bA, w₀)).1 = bA ∧
        (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2 := by
  classical
  intro bA bB
  have hE_pos : 0 < E := by omega
  let e0 : Fin E := ⟨0, by omega⟩
  let e1 : Fin E := ⟨1, by omega⟩
  let rA : Fin E → Fin E := fun c => if c.val = 0 then e1 else c
  let rB : Fin E → Fin E := fun c => if c.val = 1 then e0 else c
  let route : (Fin E → ℝ) → Fin E → Fin E := fun b =>
    if b = bA then rA else if b = bB then rB else clusterCanonRoute β b
  have htopA : IsTop1Route (clusterAff β) bA rA := fun c e => by
    unfold clusterAff; dsimp only [rA, bA]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte]
      have hne_ce1 : c ≠ e1 := by intro h; have := congrArg Fin.val h; norm_num [hc0, e1] at this
      rw [if_neg hne_ce1, show e1.val = 1 from rfl, if_neg one_ne_zero, if_pos rfl]
      by_cases he0 : e.val = 0
      · rw [if_pos (Fin.ext (by omega : c.val = e.val)), if_pos he0]; linarith
      · rw [if_neg (by intro h; exact he0 (by rw [← h]; exact hc0)), if_neg he0]
        split_ifs <;> linarith
    · simp only [hc0, ↓reduceIte]
      by_cases heq : c = e
      · subst heq; simp [show c ≠ 0 from fun h => hc0 (by rw [h]; rfl)]
      · rw [if_neg heq]
        by_cases hc1 : c.val = 1
        · simp only [hc1, ↓reduceIte]
          by_cases he0 : e.val = 0
          · simp [he0]; linarith
          · have he1 : e.val ≠ 1 := fun hv => heq (Fin.ext (by omega))
            simp [he0, he1]; linarith
        · simp only [hc1, ↓reduceIte]
          by_cases he0 : e.val = 0
          · simp [he0]; linarith
          · by_cases he1 : e.val = 1
            · simp [he1]; linarith
            · simp [he0, he1]; linarith
  have htopB : IsTop1Route (clusterAff β) bB rB := fun c e => by
    unfold clusterAff; dsimp only [rB, bB]
    by_cases hc1 : c.val = 1
    · simp only [hc1, ↓reduceIte]
      have hne_ce0 : c ≠ e0 := by intro h; have := congrArg Fin.val h; norm_num [hc1, e0] at this
      rw [if_neg hne_ce0, show e0.val = 0 from rfl, if_neg zero_ne_one, if_pos rfl]
      by_cases he1 : e.val = 1
      · rw [if_pos (Fin.ext (by omega : c.val = e.val)), if_pos he1]; linarith
      · rw [if_neg (by intro h; exact he1 (by rw [← h]; exact hc1)), if_neg he1]
        split_ifs <;> linarith
    · simp only [hc1, ↓reduceIte]
      by_cases heq : c = e
      · subst heq; simp [hc1]
      · rw [if_neg heq]
        by_cases hc0 : c.val = 0
        · simp only [hc0, ↓reduceIte]
          by_cases he1 : e.val = 1
          · simp [he1]; linarith
          · have he0 : e.val ≠ 0 := fun hv => heq (Fin.ext (by omega))
            simp [he1, he0]; linarith
        · simp only [hc0, ↓reduceIte]
          by_cases he1 : e.val = 1
          · simp [he1]; linarith
          · by_cases he0 : e.val = 0
            · simp [he0]; linarith
            · simp [he1, he0]; linarith
  have hroute : ∀ b, IsTop1Route (clusterAff β) b (route b) := fun b => by
    dsimp only [route]; split_ifs with h1 h2
    · subst h1; exact htopA
    · subst h2; exact htopB
    · exact clusterCanonRoute_isTop1 β b
  have hAB_ne : bB ≠ bA := fun h => by
    have := congrFun h e0; dsimp only [bA, bB, e0] at this; norm_num at this; linarith
  have hrA_eq : route bA = rA := by simp [route]
  have hrB_eq : route bB = rB := by simp [route, hAB_ne]
  have hAB : signBiasStep β rA bA = bB := by
    funext e; unfold signBiasStep; dsimp only [bA, bB]
    by_cases he0 : e.val = 0
    · have hc0 : (Finset.univ.filter fun c : Fin E => rA c = e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _; dsimp only [rA]; split_ifs with h
        · intro heq; have := congrArg Fin.val heq; simp only [e1, he0] at this; omega
        · intro heq; exact h (by rw [heq, he0])
      rw [Real.sign_of_neg ((cluster_loadErr_neg_iff hE_pos rA e).mpr hc0)]; simp [he0]
    · by_cases he1 : e.val = 1
      · have he_eq : e = e1 := Fin.ext he1
        have hpair : ({e0, e1} : Finset (Fin E)) ⊆ Finset.univ.filter fun c : Fin E => rA c = e := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rcases hx with rfl | rfl <;> simp [rA, e0, e1, he_eq]
        have hne01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; norm_num [e0, e1] at this
        have hc2 : 2 ≤ (Finset.univ.filter fun c : Fin E => rA c = e).card := by
          have := Finset.card_le_card hpair; rwa [Finset.card_pair hne01] at this
        rw [Real.sign_of_pos ((cluster_loadErr_pos_iff hE_pos rA e).mpr hc2)]; simp [he1]
      · have hfilt : Finset.univ.filter (fun c : Fin E => rA c = e) = {e} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          dsimp only [rA]; split_ifs with h
          · constructor
            · intro heq; exfalso; have := congrArg Fin.val heq; simp [e1] at this; exact he1 this.symm
            · intro heq; exfalso; exact he0 (by rw [← heq, h])
          · rfl
        have hload0 : loadErr rA e = 0 := by
          unfold loadErr empLoad; simp [hfilt]
        rw [hload0, Real.sign_zero]; simp [he0, he1]
  have hBA : signBiasStep β rB bB = bA := by
    funext e; unfold signBiasStep; dsimp only [bA, bB]
    by_cases he1 : e.val = 1
    · have hc0 : (Finset.univ.filter fun c : Fin E => rB c = e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _; dsimp only [rB]; split_ifs with h
        · intro heq; have := congrArg Fin.val heq; simp only [e0, he1] at this; omega
        · intro heq; exact h (by rw [heq, he1])
      rw [Real.sign_of_neg ((cluster_loadErr_neg_iff hE_pos rB e).mpr hc0)]; simp [he1]
    · by_cases he0 : e.val = 0
      · have he_eq : e = e0 := Fin.ext he0
        have hpair : ({e0, e1} : Finset (Fin E)) ⊆ Finset.univ.filter fun c : Fin E => rB c = e := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          rcases hx with rfl | rfl <;> simp [rB, e0, e1, he_eq]
        have hne01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; norm_num [e0, e1] at this
        have hc2 : 2 ≤ (Finset.univ.filter fun c : Fin E => rB c = e).card := by
          have := Finset.card_le_card hpair; rwa [Finset.card_pair hne01] at this
        rw [Real.sign_of_pos ((cluster_loadErr_pos_iff hE_pos rB e).mpr hc2)]; simp [he0]
      · have hfilt : Finset.univ.filter (fun c : Fin E => rB c = e) = {e} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          dsimp only [rB]; split_ifs with h
          · constructor
            · intro heq; exfalso; have := congrArg Fin.val heq; simp [e0] at this; exact he0 this.symm
            · intro heq; exfalso; exact he1 (by rw [← heq, h])
          · rfl
        have hload0 : loadErr rB e = 0 := by
          unfold loadErr empLoad; simp [hfilt]
        rw [hload0, Real.sign_zero]; simp [he0, he1]
  refine ⟨route, hroute, ?_⟩
  intro step
  have hcyc : ∀ k : ℕ, (step^[2 * k] (bA, w₀)).1 = bA ∧ (step^[2 * k + 1] (bA, w₀)).1 = bB := by
    intro k; induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      change signBiasStep β (route bA) bA = bB; rw [hrA_eq]; exact hAB
    | succ m ih =>
      have h1 : (step^[2 * (m + 1)] (bA, w₀)).1 = bA := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply']
        change signBiasStep β (route (step^[2 * m + 1] (bA, w₀)).1)
          (step^[2 * m + 1] (bA, w₀)).1 = bA
        rw [ih.2, hrB_eq]; exact hBA
      have h2 : (step^[2 * (m + 1) + 1] (bA, w₀)).1 = bB := by
        rw [Function.iterate_succ_apply']
        change signBiasStep β (route (step^[2 * (m + 1)] (bA, w₀)).1)
          (step^[2 * (m + 1)] (bA, w₀)).1 = bB
        rw [h1, hrA_eq]; exact hAB
      exact ⟨h1, h2⟩
  intro k
  obtain ⟨h1, h2⟩ := hcyc k
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, hrA_eq]; exact clusterTaskLoss_collision_floor hE rA _ e1 (by simp [rA, e1]) (by simp [rA, e1])
  · rw [h2, hrB_eq]; exact clusterTaskLoss_collision_floor hE rB _ e0 (by simp [rB, e0]) (by simp [rB, e0])

/-! ### 2. General Top-`k` (`1 ≤ k ≤ E`) Optimal-Transport Dual Potential & `k ↔ E - k` Duality -/

/-- Nonemptiness of the family of `k`-element subsets of `Fin E` whenever `k ≤ E`. -/
lemma topKPowersetNe {E k : ℕ} (hk : k ≤ E) :
    ((Finset.univ : Finset (Fin E)).powersetCard k).Nonempty := by
  have hk' : k ≤ (Finset.univ : Finset (Fin E)).card := by simpa [Fintype.card_fin] using hk
  exact Finset.powersetCard_nonempty.mpr hk'

/-- Predicate asserting `r : Fin N → Finset (Fin E)` is a valid Top-`k` routing under affinities
`s` and bias `b` (permits **arbitrary** tie-breaking). -/
def IsTopKRoute {N E : ℕ} (k : ℕ) (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ)
    (r : Fin N → Finset (Fin E)) : Prop :=
  ∀ i : Fin N, (r i).card = k ∧
    ∀ S : Finset (Fin E), S.card = k → ∑ e ∈ S, (s i e + b e) ≤ ∑ e ∈ r i, (s i e + b e)

/-- Empirical Top-`k` load of expert `e` (average number of tokens selecting `e`). -/
noncomputable def topKEmpLoad {N E : ℕ} (r : Fin N → Finset (Fin E)) (e : Fin E) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, if e ∈ r i then (1 : ℝ) else 0

/-- Centered Top-`k` load error `load_e - k / E`. -/
noncomputable def topKLoadErr {N E : ℕ} (k : ℕ) (r : Fin N → Finset (Fin E)) (e : Fin E) : ℝ :=
  topKEmpLoad r e - (k : ℝ) / (E : ℝ)

/-- Exact convex semi-discrete OT dual potential for arbitrary `(N, E, k)` Top-`k` MoE:
`F_k(b) = (1 / N) ∑_i max_{|S| = k} ∑_{e ∈ S} (s_{i,e} + b_e) - (k / E) ∑_e b_e`. -/
noncomputable def topKPotential {N E : ℕ} (k : ℕ) (hk : k ≤ E)
    (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    ((Finset.univ : Finset (Fin E)).powersetCard k).sup' (topKPowersetNe hk)
      (fun S => ∑ e ∈ S, (s i e + b e)) -
  ((k : ℝ) / (E : ℝ)) * ∑ e : Fin E, b e

/-- Top-`k` proportional bias update: `b' = b - γ (load - k / E)`. -/
noncomputable def topKPropBiasStep {N E : ℕ} (k : ℕ) (γ : ℝ)
    (r : Fin N → Finset (Fin E)) (b : Fin E → ℝ) : Fin E → ℝ :=
  fun e => b e - γ * topKLoadErr k r e

/-- Top-`k` DeepSeek-V3 sign bias update: `b' = b - γ sign(load - k / E)`. -/
noncomputable def topKSignBiasStep {N E : ℕ} (k : ℕ) (γ : ℝ)
    (r : Fin N → Finset (Fin E)) (b : Fin E → ℝ) : Fin E → ℝ :=
  fun e => b e - γ * Real.sign (topKLoadErr k r e)

lemma topKEmpLoad_bounds {N E : ℕ} (hN : 0 < N) (r : Fin N → Finset (Fin E)) (e : Fin E) :
    0 ≤ topKEmpLoad r e ∧ topKEmpLoad r e ≤ 1 := by
  unfold topKEmpLoad
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  · have hs : ∑ i : Fin N, (if e ∈ r i then (1 : ℝ) else 0) ≤ (N : ℝ) := by
      calc ∑ i : Fin N, (if e ∈ r i then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (N : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]
    calc (1 / (N : ℝ)) * ∑ i : Fin N, (if e ∈ r i then (1 : ℝ) else 0)
        ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 := one_div_mul_cancel hNpos.ne'

lemma topKEmpLoad_sum_eq {N E k : ℕ} (hN : 0 < N)
    {r : Fin N → Finset (Fin E)} (hcard : ∀ i : Fin N, (r i).card = k) :
    ∑ e : Fin E, topKEmpLoad r e = (k : ℝ) := by
  unfold topKEmpLoad
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ i : Fin N, ∑ e : Fin E, (if e ∈ r i then (1 : ℝ) else 0) = (k : ℝ) := fun i => by
    have : ∑ e : Fin E, (if e ∈ r i then (1 : ℝ) else 0) = ((r i).card : ℝ) := by
      simp
    rw [this, hcard i]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNne]

lemma topKLoadErr_sum_zero {N E k : ℕ} (hN : 0 < N) (hE : 0 < E)
    {r : Fin N → Finset (Fin E)} (hcard : ∀ i : Fin N, (r i).card = k) :
    ∑ e : Fin E, topKLoadErr k r e = 0 := by
  unfold topKLoadErr
  rw [Finset.sum_sub_distrib, topKEmpLoad_sum_eq hN hcard, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  field_simp [hEne]; ring

/-- **Sharp All-`(N, E, k)` Top-`k` Load-Error Variance Bound**:
`‖topKLoadErr k r‖₂² ≤ k (1 - k / E)` (reduces to `1 - 1 / E` at `k = 1` and `k = E - 1`!). -/
theorem topKLoadErr_normSq_le {N E k : ℕ} (hN : 0 < N) (hE : 0 < E)
    {r : Fin N → Finset (Fin E)} (hcard : ∀ i : Fin N, (r i).card = k) :
    vNormSq (topKLoadErr k r) ≤ (k : ℝ) * (1 - (k : ℝ) / (E : ℝ)) := by
  have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  have hsum_l := topKEmpLoad_sum_eq hN hcard
  have hsq_le : ∑ e : Fin E, (topKEmpLoad r e) ^ 2 ≤ (k : ℝ) := by
    calc ∑ e : Fin E, (topKEmpLoad r e) ^ 2
        ≤ ∑ e : Fin E, topKEmpLoad r e := Finset.sum_le_sum fun e _ => by
          obtain ⟨h0, h1⟩ := topKEmpLoad_bounds hN r e; nlinarith
      _ = (k : ℝ) := hsum_l
  have hexp : vNormSq (topKLoadErr k r) =
      ∑ e : Fin E, (topKEmpLoad r e) ^ 2 - (k : ℝ) ^ 2 / (E : ℝ) := by
    unfold vNormSq topKLoadErr
    calc ∑ e : Fin E, (topKEmpLoad r e - (k : ℝ) / (E : ℝ)) ^ 2
        = ∑ e : Fin E, (topKEmpLoad r e) ^ 2 -
            (2 * (k : ℝ) / (E : ℝ)) * ∑ e : Fin E, topKEmpLoad r e +
            (E : ℝ) * ((k : ℝ) / (E : ℝ)) ^ 2 := by
          have ht : ∀ e : Fin E, (topKEmpLoad r e - (k : ℝ) / (E : ℝ)) ^ 2 =
              (topKEmpLoad r e) ^ 2 - (2 * (k : ℝ) / (E : ℝ)) * topKEmpLoad r e +
              ((k : ℝ) / (E : ℝ)) ^ 2 := fun _ => by ring
          simp_rw [ht]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ e : Fin E, (topKEmpLoad r e) ^ 2 - (k : ℝ) ^ 2 / (E : ℝ) := by
          rw [hsum_l]; field_simp [hEne]; ring
  rw [hexp]
  have hrew : (k : ℝ) * (1 - (k : ℝ) / (E : ℝ)) = (k : ℝ) - (k : ℝ) ^ 2 / (E : ℝ) := by ring
  linarith

lemma topKPotential_shift_invariant {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) (c : ℝ) :
    topKPotential k hk s (fun e => b e + c) = topKPotential k hk s b := by
  unfold topKPotential
  have hshift_S : ∀ i (S : Finset (Fin E)), S.card = k →
      ∑ e ∈ S, (s i e + (b e + c)) = ∑ e ∈ S, (s i e + b e) + (k : ℝ) * c := fun i S hS => by
    calc ∑ e ∈ S, (s i e + (b e + c))
        = ∑ e ∈ S, (s i e + b e) + ∑ _e ∈ S, c := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ e ∈ S, (s i e + b e) + (k : ℝ) * c := by
          rw [Finset.sum_const, hS, nsmul_eq_mul]
  have hsup : ∀ i : Fin N,
      ((Finset.univ : Finset (Fin E)).powersetCard k).sup' (topKPowersetNe hk)
        (fun S => ∑ e ∈ S, (s i e + (b e + c))) =
      ((Finset.univ : Finset (Fin E)).powersetCard k).sup' (topKPowersetNe hk)
        (fun S => ∑ e ∈ S, (s i e + b e)) + (k : ℝ) * c := fun i => by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun S hS => ?_
      have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [hshift_S i S hc]
      linarith [Finset.le_sup' (f := fun T => ∑ e ∈ T, (s i e + b e)) hS]
    · obtain ⟨S0, hS0, heq⟩ := Finset.exists_mem_eq_sup' (topKPowersetNe hk)
        (fun T => ∑ e ∈ T, (s i e + b e))
      have hc : S0.card = k := (Finset.mem_powersetCard.mp hS0).2
      have hle := Finset.le_sup' (f := fun T => ∑ e ∈ T, (s i e + (b e + c))) hS0
      rw [hshift_S i S0 hc] at hle
      linarith
  simp_rw [hsup]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  field_simp [hNne, hEne]; ring

/-- **Exact Top-`k` Convex Subgradient Law**: `topKLoadErr k r ∈ ∂ topKPotential k hk s b` for
ALL `(N, E, k, s, b)` and ANY valid Top-`k` routing `r` (zero tie-breaking assumptions). -/
theorem topKPotential_subgradient {N E k : ℕ} (hk : k ≤ E)
    {s : Fin N → Fin E → ℝ} {b b' : Fin E → ℝ} {r : Fin N → Finset (Fin E)}
    (hr : IsTopKRoute k s b r) :
    topKPotential k hk s b + ∑ e : Fin E, topKLoadErr k r e * (b' e - b e) ≤
      topKPotential k hk s b' := by
  have hmax_eq : ∀ i : Fin N,
      ((Finset.univ : Finset (Fin E)).powersetCard k).sup' (topKPowersetNe hk)
        (fun S => ∑ e ∈ S, (s i e + b e)) = ∑ e ∈ r i, (s i e + b e) := fun i =>
    le_antisymm
      (Finset.sup'_le _ _ fun S hS => (hr i).2 S (Finset.mem_powersetCard.mp hS).2)
      (Finset.le_sup' (f := fun S => ∑ e ∈ S, (s i e + b e))
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hr i).1⟩))
  have hsum_load : ∑ e : Fin E, topKEmpLoad r e * (b' e - b e) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e ∈ r i, (b' e - b e) := by
    unfold topKEmpLoad
    calc ∑ e : Fin E, ((1 / (N : ℝ)) * ∑ i : Fin N, if e ∈ r i then (1 : ℝ) else 0) * (b' e - b e)
        = (1 / (N : ℝ)) * ∑ e : Fin E, ∑ i : Fin N,
            (if e ∈ r i then b' e - b e else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_assoc, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e : Fin E,
            (if e ∈ r i then b' e - b e else 0) := by rw [Finset.sum_comm]
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e ∈ r i, (b' e - b e) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          simp
  have hdot : ∑ e : Fin E, topKLoadErr k r e * (b' e - b e) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e ∈ r i, (b' e - b e) -
      ((k : ℝ) / (E : ℝ)) * ∑ e : Fin E, (b' e - b e) := by
    unfold topKLoadErr
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_load]
    simp only [Finset.sum_sub_distrib]
  have hterm : ∑ i : Fin N, ∑ e ∈ r i, (s i e + b' e) ≤
      ∑ i : Fin N, ((Finset.univ : Finset (Fin E)).powersetCard k).sup' (topKPowersetNe hk)
        (fun S => ∑ e ∈ S, (s i e + b' e)) :=
    Finset.sum_le_sum fun i _ =>
      Finset.le_sup' (f := fun S => ∑ e ∈ S, (s i e + b' e))
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hr i).1⟩)
  unfold topKPotential
  simp only [hmax_eq]; rw [hdot]
  have hlin1 : ∑ i : Fin N, ∑ e ∈ r i, (s i e + b e) + ∑ i : Fin N, ∑ e ∈ r i, (b' e - b e) =
      ∑ i : Fin N, ∑ e ∈ r i, (s i e + b' e) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hlin2 : ∑ e : Fin E, b e + ∑ e : Fin E, (b' e - b e) = ∑ e : Fin E, b' e := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hmul := mul_le_mul_of_nonneg_left hterm (show 0 ≤ 1 / (N : ℝ) by positivity)
  have hl1 : (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e ∈ r i, (s i e + b e) +
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e ∈ r i, (b' e - b e) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e ∈ r i, (s i e + b' e) := by rw [← mul_add, hlin1]
  have hl2 : ((k : ℝ) / (E : ℝ)) * ∑ e : Fin E, b e +
      ((k : ℝ) / (E : ℝ)) * ∑ e : Fin E, (b' e - b e) =
      ((k : ℝ) / (E : ℝ)) * ∑ e : Fin E, b' e := by rw [← mul_add, hlin2]
  linarith only [hmul, hl1, hl2]

/-- **Universal Top-`k` Proportional Subgradient Regret Rate**:
`O(1 / T) + (γ / 2) k (1 - k / E)` for arbitrary `(N, E, k, s)` and arbitrary tie-breaking. -/
theorem topKPotential_prop_subgrad_rate {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    {γ : ℝ} (hγ : 0 < γ)
    (s : Fin N → Fin E → ℝ) (b : ℕ → Fin E → ℝ) (r : ℕ → Fin N → Finset (Fin E))
    (hr : ∀ t, IsTopKRoute k s (b t) (r t))
    (hstep : ∀ t, b (t + 1) = topKPropBiasStep k γ (r t) (b t))
    (bStar : Fin E → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (topKPotential k hk s (b t) - topKPotential k hk s bStar) ≤
      (vNormSq (fun e => b 0 e - bStar e) +
        (T : ℝ) * γ ^ 2 * ((k : ℝ) * (1 - (k : ℝ) / (E : ℝ)))) / (2 * γ) := by
  have hstep_sq : ∀ t : ℕ,
      2 * γ * (topKPotential k hk s (b t) - topKPotential k hk s bStar) ≤
        vNormSq (fun e => b t e - bStar e) - vNormSq (fun e => b (t + 1) e - bStar e) +
        γ ^ 2 * ((k : ℝ) * (1 - (k : ℝ) / (E : ℝ))) := fun t => by
    have hexp : vNormSq (fun e => b (t + 1) e - bStar e) =
        vNormSq (fun e => b t e - bStar e) +
        2 * γ * ∑ e : Fin E, topKLoadErr k (r t) e * (bStar e - b t e) +
        γ ^ 2 * vNormSq (topKLoadErr k (r t)) := by
      unfold vNormSq; rw [hstep t]
      simp only [topKPropBiasStep, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hsub := topKPotential_subgradient hk (b' := bStar) (hr t)
    have hvn := topKLoadErr_normSq_le hN hE (fun i => (hr t i).1)
    have h1 := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 * γ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hvn (sq_nonneg γ)
    linarith
  have hsum : 2 * γ * ∑ t ∈ Finset.range T,
        (topKPotential k hk s (b t) - topKPotential k hk s bStar) ≤
      vNormSq (fun e => b 0 e - bStar e) - vNormSq (fun e => b T e - bStar e) +
      (T : ℝ) * γ ^ 2 * ((k : ℝ) * (1 - (k : ℝ) / (E : ℝ))) := by
    induction T with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hm := hstep_sq m
      push_cast; linarith
  have hnn := vNormSq_nonneg (fun e => b T e - bStar e)
  rw [le_div_iff₀ (by positivity : 0 < 2 * γ)]
  linarith

/-- **Exact `k ↔ E - k` Particle-Hole Complement Duality**:
Negating `(s, b)` and complementing every token's selected `k`-set preserves Top-`k` optimality,
negates `topKLoadErr`, and shifts `topKPotential` by the `b`-independent constant
`-(1 / N) ∑_i ∑_e s_{i,e}`. -/
theorem topK_complement_duality {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) (r : Fin N → Finset (Fin E)) :
    (IsTopKRoute k s b r ↔
      IsTopKRoute (E - k) (fun i e => -s i e) (fun e => -b e) (fun i => (r i)ᶜ)) ∧
    (∀ e : Fin E, topKLoadErr (E - k) (fun i => (r i)ᶜ) e = -topKLoadErr k r e) ∧
    (topKPotential (E - k) (Nat.sub_le E k) (fun i e => -s i e) (fun e => -b e) =
      topKPotential k hk s b - (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e : Fin E, s i e) := by
  have hcard_compl : ∀ S : Finset (Fin E), Sᶜ.card = E - S.card := fun S => by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsum_compl : ∀ (f : Fin E → ℝ) (S : Finset (Fin E)),
      ∑ e ∈ Sᶜ, (-f e) = ∑ e ∈ S, f e - ∑ e : Fin E, f e := fun f S => by
    have hsplit : ∑ e ∈ S, f e + ∑ e ∈ Sᶜ, f e = ∑ e : Fin E, f e :=
      Finset.sum_add_sum_compl S f
    rw [Finset.sum_neg_distrib]; linarith
  have hroute_iff : IsTopKRoute k s b r ↔
      IsTopKRoute (E - k) (fun i e => -s i e) (fun e => -b e) (fun i => (r i)ᶜ) := by
    constructor
    · intro hr i
      refine ⟨by rw [hcard_compl, (hr i).1], fun T hT => ?_⟩
      have hTc_card : Tᶜ.card = k := by rw [hcard_compl, hT]; omega
      have hle := (hr i).2 Tᶜ hTc_card
      have h1 := hsum_compl (fun e => s i e + b e) (r i)
      have h2 := hsum_compl (fun e => s i e + b e) Tᶜ
      rw [compl_compl] at h2
      have hrew1 : ∑ e ∈ T, (-s i e + -b e) = ∑ e ∈ T, -(s i e + b e) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have hrew2 : ∑ e ∈ (r i)ᶜ, (-s i e + -b e) = ∑ e ∈ (r i)ᶜ, -(s i e + b e) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew1, hrew2]; linarith
    · intro hr i
      have hrc : (r i).card = k := by
        have h := (hr i).1; rw [hcard_compl] at h
        have hleE : (r i).card ≤ E := (Finset.card_le_univ _).trans (by simp [Fintype.card_fin])
        omega
      refine ⟨hrc, fun S hS => ?_⟩
      have hSc : Sᶜ.card = E - k := by rw [hcard_compl, hS]
      have hle := (hr i).2 Sᶜ hSc
      have h1 := hsum_compl (fun e => s i e + b e) (r i)
      have h2 := hsum_compl (fun e => s i e + b e) S
      have hrew1 : ∑ e ∈ Sᶜ, (-s i e + -b e) = ∑ e ∈ Sᶜ, -(s i e + b e) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have hrew2 : ∑ e ∈ (r i)ᶜ, (-s i e + -b e) = ∑ e ∈ (r i)ᶜ, -(s i e + b e) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew1, hrew2] at hle; linarith
  have hload : ∀ e : Fin E, topKLoadErr (E - k) (fun i => (r i)ᶜ) e = -topKLoadErr k r e := fun e => by
    unfold topKLoadErr topKEmpLoad
    have hsum_c : ∑ i : Fin N, (if e ∈ (r i)ᶜ then (1 : ℝ) else 0) =
        (N : ℝ) - ∑ i : Fin N, (if e ∈ r i then (1 : ℝ) else 0) := by
      have ht : ∀ i : Fin N, (if e ∈ (r i)ᶜ then (1 : ℝ) else 0) =
          1 - (if e ∈ r i then (1 : ℝ) else 0) := fun i => by
        by_cases h : e ∈ r i <;> simp [h]
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
    rw [hsum_c, Nat.cast_sub hk]; field_simp [hNne, hEne]; ring
  have hpot : topKPotential (E - k) (Nat.sub_le E k) (fun i e => -s i e) (fun e => -b e) =
      topKPotential k hk s b - (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e : Fin E, s i e := by
    unfold topKPotential
    have hsup : ∀ i : Fin N,
        ((Finset.univ : Finset (Fin E)).powersetCard (E - k)).sup'
          (topKPowersetNe (Nat.sub_le E k)) (fun T => ∑ e ∈ T, (-s i e + -b e)) =
        ((Finset.univ : Finset (Fin E)).powersetCard k).sup'
          (topKPowersetNe hk) (fun S => ∑ e ∈ S, (s i e + b e)) -
        ∑ e : Fin E, (s i e + b e) := fun i => by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun T hT => ?_
        have hTc : Tᶜ.card = k := by
          rw [hcard_compl, (Finset.mem_powersetCard.mp hT).2]; omega
        have hrew : ∑ e ∈ T, (-s i e + -b e) = ∑ e ∈ T, -(s i e + b e) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hsc := hsum_compl (fun e => s i e + b e) Tᶜ
        rw [compl_compl] at hsc
        have hle := Finset.le_sup' (f := fun S => ∑ e ∈ S, (s i e + b e))
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Tᶜ, hTc⟩)
        rw [hrew]; linarith
      · obtain ⟨S0, hS0, heq⟩ := Finset.exists_mem_eq_sup' (topKPowersetNe hk)
          (fun S => ∑ e ∈ S, (s i e + b e))
        have hS0c : S0ᶜ.card = E - k := by
          rw [hcard_compl, (Finset.mem_powersetCard.mp hS0).2]
        have hle := Finset.le_sup' (f := fun T => ∑ e ∈ T, (-s i e + -b e))
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S0ᶜ, hS0c⟩)
        have hrew : ∑ e ∈ S0ᶜ, (-s i e + -b e) = ∑ e ∈ S0ᶜ, -(s i e + b e) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hsc := hsum_compl (fun e => s i e + b e) S0
        rw [hrew] at hle; linarith
    simp_rw [hsup]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk]
    have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
    field_simp [hEne]; ring
  exact ⟨hroute_iff, hload, hpot⟩

/-! ### 3. Sharp `k = 1` vs. `2 ≤ k < E` Tie-Free Top-`k` Balancing Dichotomy -/

/-- **At `k = 1` inside the margin polytope (`span(b) < β`), Top-1 routing is uniquely balanced
with zero load error for ALL `b` (no injectivity needed).** -/
theorem cluster_topk_k1_unique_balanced {E : ℕ} {β : ℝ}
    {b : Fin E → ℝ} (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute 1 (clusterAff β) b r) :
    (∀ c : Fin E, r c = {c}) ∧ (∀ e : Fin E, topKLoadErr 1 r e = 0) := by
  have hr_eq : ∀ c : Fin E, r c = {c} := fun c => by
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp (hr c).1
    rw [he0]
    congr 1
    by_contra hne
    have hle := (hr c).2 {c} (Finset.card_singleton c)
    rw [he0, Finset.sum_singleton, Finset.sum_singleton] at hle
    unfold clusterAff at hle
    rw [if_pos rfl, if_neg (Ne.symm hne)] at hle
    linarith [hspan e0 c]
  refine ⟨hr_eq, fun e => ?_⟩
  unfold topKLoadErr topKEmpLoad
  have hs : ∑ c : Fin E, (if e ∈ r c then (1 : ℝ) else 0) = 1 := by
    simp [hr_eq, Finset.sum_ite_eq]
  rw [hs, mul_one, Nat.cast_one, sub_self]

/-- **Sharp `2 ≤ k < E` Tie-Free Top-`k` Imbalance Theorem**:
On `clusterAff β` with `2 ≤ k < E`, `β > 0`, and ANY **injective** bias vector `b` satisfying
`∀ e₁ e₂, b e₁ - b e₂ < β`, the unique Top-`k` routing assigns `k - 1` experts load `1`,
`1` expert load `k / E`, and `E - k` experts load `1 / E`, yielding the **exact strictly positive
load-error variance** `‖topKLoadErr k r‖₂² = (k - 1)(E - k)(E - 1) / E² > 0`! -/
theorem cluster_topk_injective_imbalance_exact {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β : ℝ}
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    vNormSq (topKLoadErr k r) =
      (((k - 1 : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) * ((E - 1 : ℕ) : ℝ)) / (E : ℝ) ^ 2 ∧
    0 < vNormSq (topKLoadErr k r) := by
  have hE : 0 < E := by omega
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  -- Sort experts in strictly decreasing order of `b` via `Tuple.sort (-b)`.
  let σ : Equiv.Perm (Fin E) := Tuple.sort (fun e : Fin E => -b e)
  have hanti : ∀ i j : Fin E, i < j → b (σ j) < b (σ i) := fun i j hij => by
    have hle : -b (σ i) ≤ -b (σ j) := (Tuple.monotone_sort (fun e : Fin E => -b e)) hij.le
    have hne : b (σ i) ≠ b (σ j) := fun heq => hij.ne (σ.injective (hinj heq))
    exact lt_of_le_of_ne (by linarith) hne.symm
  have hmem_self : ∀ c : Fin E, c ∈ r c := fun c => by
    by_contra hnot
    have hne : (r c).Nonempty := Finset.card_pos.mp (by rw [(hr c).1]; omega)
    obtain ⟨e0, he0⟩ := hne
    have hce0 : c ≠ e0 := fun heq => hnot (heq ▸ he0)
    let S := insert c ((r c).erase e0)
    have hScard : S.card = k := by
      have hc_not : c ∉ (r c).erase e0 := fun hm => hnot (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem hc_not, Finset.card_erase_of_mem he0, (hr c).1]
      omega
    have hle := (hr c).2 S hScard
    have hsum_rc : ∑ e ∈ r c, (clusterAff β c e + b e) =
        (clusterAff β c e0 + b e0) + ∑ e ∈ (r c).erase e0, (clusterAff β c e + b e) :=
      (Finset.add_sum_erase (r c) (fun e => clusterAff β c e + b e) he0).symm
    have hsum_S : ∑ e ∈ S, (clusterAff β c e + b e) =
        (clusterAff β c c + b c) + ∑ e ∈ (r c).erase e0, (clusterAff β c e + b e) :=
      Finset.sum_insert fun hm => hnot (Finset.mem_of_mem_erase hm)
    rw [hsum_rc, hsum_S] at hle
    unfold clusterAff at hle
    rw [if_pos rfl, if_neg hce0] at hle
    linarith [hspan e0 c]
  -- Exact unique optimal Top-`k` set for token `σ j`.
  let optSet : Fin E → Finset (Fin E) := fun j =>
    if j.val < k then Finset.univ.filter fun e => (σ.symm e).val < k
    else insert (σ j) (Finset.univ.filter fun e => (σ.symm e).val < k - 1)
  have hopt_card : ∀ j : Fin E, (optSet j).card = k := fun j => by
    dsimp only [optSet]
    have hcard_lt : ∀ m ≤ E, (Finset.univ.filter fun e : Fin E => (σ.symm e).val < m).card = m :=
      fun m hm => by
        refine (Finset.card_bij (fun e _ => (σ.symm e).val) ?_ ?_ ?_).trans (Finset.card_range m)
        · intro e he; exact Finset.mem_range.mpr (Finset.mem_filter.mp he).2
        · intro e1 _ e2 _ h; exact σ.symm.injective (Fin.ext h)
        · intro idx hidx
          have hlt : idx < m := Finset.mem_range.mp hidx
          refine ⟨σ ⟨idx, by omega⟩, ?_, by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlt]⟩
    split_ifs with hj
    · simpa [Finset.card_range] using hcard_lt k (by omega)
    · have hnot : σ j ∉ Finset.univ.filter fun e : Fin E => (σ.symm e).val < k - 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]; omega
      rw [Finset.card_insert_of_notMem hnot,
          show (Finset.univ.filter fun e : Fin E => (σ.symm e).val < k - 1).card = k - 1 by
            simpa [Finset.card_range] using hcard_lt (k - 1) (by omega)]
      omega
  have hr_eq_opt : ∀ j : Fin E, r (σ j) = optSet j := fun j => by
    by_contra hne
    have hself := hmem_self (σ j)
    have hself_opt : σ j ∈ optSet j := by
      dsimp only [optSet]; split_ifs with hj
      · simp [hj]
      · exact Finset.mem_insert_self _ _
    -- Both `r (σ j)` and `optSet j` have size `k` and contain `σ j`; pick `x ∈ optSet \ r` and `y ∈ r \ optSet`.
    have hex_x : ∃ x ∈ optSet j, x ∉ r (σ j) := by
      by_contra hall; push_neg at hall
      have hsub : optSet j ⊆ r (σ j) := hall
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [(hr (σ j)).1, hopt_card j])).symm
    have hex_y : ∃ y ∈ r (σ j), y ∉ optSet j := by
      by_contra hall; push_neg at hall
      have hsub : r (σ j) ⊆ optSet j := hall
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [(hr (σ j)).1, hopt_card j]))
    obtain ⟨x, hx_opt, hx_not⟩ := hex_x
    obtain ⟨y, hy_r, hy_not⟩ := hex_y
    have hx_ne : σ j ≠ x := fun h => hx_not (h ▸ hself)
    have hy_ne : σ j ≠ y := fun h => hy_not (h ▸ hself_opt)
    have hbx_gt : b y < b x := by
      have hlt_idx : σ.symm x < σ.symm y := by
        dsimp only [optSet] at hx_opt hy_not
        split_ifs at hx_opt hy_not with hj
        · have hx1 : (σ.symm x).val < k := (Finset.mem_filter.mp hx_opt).2
          have hy1 : ¬ (σ.symm y).val < k := fun h => hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Fin.lt_def.mpr (by omega)
        · rw [Finset.mem_insert] at hx_opt
          have hx1 : (σ.symm x).val < k - 1 := by
            rcases hx_opt with rfl | hx_f
            · exact absurd rfl hx_ne
            · exact (Finset.mem_filter.mp hx_f).2
          have hy1 : ¬ (σ.symm y).val < k - 1 := fun h =>
            hy_not (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          exact Fin.lt_def.mpr (by omega)
      simpa using hanti (σ.symm x) (σ.symm y) hlt_idx
    -- Swap `y` for `x` inside `r (σ j)` to strictly increase the Top-`k` objective!
    let S := insert x ((r (σ j)).erase y)
    have hScard : S.card = k := by
      have hx_ne_er : x ∉ (r (σ j)).erase y := fun hm => hx_not (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem hx_ne_er, Finset.card_erase_of_mem hy_r, (hr (σ j)).1]
      omega
    have hle := (hr (σ j)).2 S hScard
    have hsum_r : ∑ e ∈ r (σ j), (clusterAff β (σ j) e + b e) =
        (clusterAff β (σ j) y + b y) + ∑ e ∈ (r (σ j)).erase y, (clusterAff β (σ j) e + b e) :=
      (Finset.add_sum_erase (r (σ j)) (fun e => clusterAff β (σ j) e + b e) hy_r).symm
    have hsum_S : ∑ e ∈ S, (clusterAff β (σ j) e + b e) =
        (clusterAff β (σ j) x + b x) + ∑ e ∈ (r (σ j)).erase y, (clusterAff β (σ j) e + b e) :=
      Finset.sum_insert fun hm => hx_not (Finset.mem_of_mem_erase hm)
    rw [hsum_r, hsum_S] at hle
    unfold clusterAff at hle
    rw [if_neg hx_ne, if_neg hy_ne] at hle
    linarith
  -- Compute exact load error of `σ i` for all `i : Fin E`.
  have hload_err : ∀ i : Fin E, topKLoadErr k r (σ i) =
      if i.val < k - 1 then ((E - k : ℕ) : ℝ) / (E : ℝ)
      else if i.val = k - 1 then 0
      else -(((k - 1 : ℕ) : ℝ) / (E : ℝ)) := fun i => by
    unfold topKLoadErr topKEmpLoad
    have hperm_sum : ∑ c : Fin E, (if σ i ∈ r c then (1 : ℝ) else 0) =
        ∑ j : Fin E, (if σ i ∈ optSet j then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp σ (fun c => if σ i ∈ r c then (1 : ℝ) else 0)]
      exact Finset.sum_congr rfl fun j _ => by rw [hr_eq_opt j]
    rw [hperm_sum]
    split_ifs with h1 h2
    · have hall : ∀ j : Fin E, σ i ∈ optSet j := fun j => by
        dsimp only [optSet]; split_ifs with hj
        · simp; omega
        · exact Finset.mem_insert_of_mem (by simp [h1])
      simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hkE.le]; field_simp [hEpos.ne']
    · have hfilt : (Finset.univ.filter fun j : Fin E => σ i ∈ optSet j) =
          Finset.univ.filter fun j : Fin E => j.val < k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [optSet]; split_ifs with hj
        · simp [h2, hj]; omega
        · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply, h2, lt_self_iff_false, or_false, hj, iff_false]
          intro heq; have := congrArg Fin.val (σ.injective heq); omega
      have hcard_k : (Finset.univ.filter fun j : Fin E => j.val < k).card = k := by
        refine (Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun idx hidx => ⟨⟨idx, by have := Finset.mem_range.mp hidx; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hidx⟩, rfl⟩)).trans
          (Finset.card_range k)
      have hs : ∑ j : Fin E, (if σ i ∈ optSet j then (1 : ℝ) else 0) = (k : ℝ) := by
        simp [hfilt, hcard_k]
      rw [hs]; ring
    · have hfilt : (Finset.univ.filter fun j : Fin E => σ i ∈ optSet j) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        dsimp only [optSet]; split_ifs with hj
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          constructor
          · intro hlt; omega
          · intro heq; subst heq; omega
        · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]
          constructor
          · rintro (heq | hlt)
            · exact (σ.injective heq).symm
            · omega
          · intro heq; left; exact congrArg σ heq.symm
      have hs : ∑ j : Fin E, (if σ i ∈ optSet j then (1 : ℝ) else 0) = 1 := by
        simp [hfilt]
      rw [hs, mul_one, Nat.cast_sub (by omega : 1 ≤ k)]; field_simp [hEpos.ne']; ring
  have hcount : ∀ (a b : ℕ), a ≤ b → b ≤ E →
      (Finset.univ.filter fun i : Fin E => a ≤ i.val ∧ i.val < b).card = b - a := fun a b hab hbE => by
    refine (Finset.card_bij (fun i _ => i.val - a) ?_ ?_ ?_).trans (Finset.card_range (b - a))
    · intro i hi; have h := (Finset.mem_filter.mp hi).2; dsimp only; exact Finset.mem_range.mpr (by omega)
    · intro i1 h1 i2 h2 heq
      have p1 := (Finset.mem_filter.mp h1).2
      have p2 := (Finset.mem_filter.mp h2).2
      dsimp only at heq; exact Fin.ext (by omega)
    · intro idx hidx
      have hlt : idx < b - a := Finset.mem_range.mp hidx
      exact ⟨⟨a + idx, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by dsimp only; omega⟩
  have hnorm_eq : vNormSq (topKLoadErr k r) =
      (((k - 1 : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) * ((E - 1 : ℕ) : ℝ)) / (E : ℝ) ^ 2 := by
    unfold vNormSq
    rw [← Equiv.sum_comp σ (fun e => (topKLoadErr k r e) ^ 2)]
    have hsplit : ∀ i : Fin E, (topKLoadErr k r (σ i)) ^ 2 =
        (if 0 ≤ i.val ∧ i.val < k - 1 then (((E - k : ℕ) : ℝ) / (E : ℝ)) ^ 2 else 0) +
        (if k ≤ i.val ∧ i.val < E then (((k - 1 : ℕ) : ℝ) / (E : ℝ)) ^ 2 else 0) := fun i => by
      rw [hload_err i]
      by_cases h1 : i.val < k - 1
      · simp [h1, show ¬ k ≤ i.val by omega]
      · by_cases h2 : i.val = k - 1
        · simp [h2, show ¬ k ≤ k - 1 by omega]
        · have h3 : k ≤ i.val := by omega
          simp [h1, h2, h3, i.isLt]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
    rw [hcount 0 (k - 1) (by omega) (by omega), hcount k E hkE.le le_rfl, Nat.sub_zero]
    have hadd_cast : ((E - k : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) = ((E - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkE.le, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ E)]
      push_cast; ring
    calc ((k - 1 : ℕ) : ℝ) * (((E - k : ℕ) : ℝ) / (E : ℝ)) ^ 2 +
            ((E - k : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) / (E : ℝ)) ^ 2
        = ((k - 1 : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) *
            (((E - k : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ)) / (E : ℝ) ^ 2 := by ring
      _ = (((k - 1 : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) * ((E - 1 : ℕ) : ℝ)) / (E : ℝ) ^ 2 := by
          rw [hadd_cast]
  have hpos : 0 < vNormSq (topKLoadErr k r) := by
    rw [hnorm_eq]
    have hp1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hp2 : (0 : ℝ) < ((E - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < E - k)
    have hp3 : (0 : ℝ) < ((E - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < E - 1)
    positivity
  exact ⟨hnorm_eq, hpos⟩

/-- **Non-Freezing Corollary for `2 ≤ k < E`**: No injective bias `b` inside the margin polytope
`span(b) < β` can be balanced or a fixed point of proportional or sign bias updates (`γ ≠ 0`). -/
theorem cluster_topk_injective_no_fixed_point {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β γ : ℝ} (hγ : γ ≠ 0)
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    topKPropBiasStep k γ r b ≠ b ∧ topKSignBiasStep k γ r b ≠ b := by
  have hpos := (cluster_topk_injective_imbalance_exact hk2 hkE hinj hspan hr).2
  have hex : ∃ e : Fin E, topKLoadErr k r e ≠ 0 := by
    by_contra hall; push_neg at hall
    unfold vNormSq at hpos; simp [hall] at hpos
  obtain ⟨e, he⟩ := hex
  refine ⟨fun hp => ?_, fun hs => ?_⟩
  · have := congrFun hp e; unfold topKPropBiasStep at this
    exact he ((mul_eq_zero.mp (by linarith)).resolve_left hγ)
  · have := congrFun hs e; unfold topKSignBiasStep at this
    have hsg0 : Real.sign (topKLoadErr k r e) = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hγ
    exact he (by
      rcases lt_trichotomy (topKLoadErr k r e) 0 with h | h | h
      · rw [Real.sign_of_neg h] at hsg0; norm_num at hsg0
      · exact h
      · rw [Real.sign_of_pos h] at hsg0; norm_num at hsg0)

/-- **Equal-Bias Cyclic Window Contrast**: For ALL `E ≥ 1`, `1 ≤ k ≤ E`, `β ≥ 0`, and constant
bias `b = c₀ · 1`, the cyclic window `r c = {c + j mod E | j < k}` IS a valid Top-`k` routing with
exact `topKLoadErr k r = 0`. -/
theorem cluster_topk_equal_bias_cyclic_balanced {E k : ℕ} (hE : 0 < E) (hk1 : 1 ≤ k) (hkE : k ≤ E)
    {β : ℝ} (hβ : 0 ≤ β) (c₀ : ℝ) :
    let r : Fin E → Finset (Fin E) := fun c =>
      (Finset.range k).image fun j : ℕ => ⟨(c.val + j) % E, Nat.mod_lt _ hE⟩
    IsTopKRoute k (clusterAff β) (fun _ => c₀) r ∧
    (∀ e : Fin E, topKLoadErr k r e = 0) := by
  intro r
  have hrcard : ∀ c : Fin E, (r c).card = k := fun c => by
    dsimp only [r]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j1 hj1 j2 hj2 heq
    have h1 : j1 < k := Finset.mem_range.mp hj1
    have h2 : j2 < k := Finset.mem_range.mp hj2
    have hm : (c.val + j1) % E = (c.val + j2) % E := congrArg Fin.val heq
    have hlt1 : j1 < E := by omega
    have hlt2 : j2 < E := by omega
    by_contra hne
    have := Nat.modEq_iff_dvd.mp (show (c.val + j1) ≡ (c.val + j2) [MOD E] from hm)
    rcases this with ⟨q, hq⟩
    push_cast at hq
    have hdiff : (j2 : ℤ) - (j1 : ℤ) = (E : ℤ) * q := by linarith
    have hq0 : q = 0 := by nlinarith
    have heq_j : (j2 : ℤ) = (j1 : ℤ) := by rw [hq0, mul_zero] at hdiff; linarith
    exact hne (by exact_mod_cast heq_j.symm)
  have hself : ∀ c : Fin E, c ∈ r c := fun c => by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    exact Fin.ext (by simp [Nat.mod_eq_of_lt c.isLt])
  have htop : IsTopKRoute k (clusterAff β) (fun _ => c₀) r := fun c => by
    refine ⟨hrcard c, fun S hS => ?_⟩
    have hsum_eq : ∀ T : Finset (Fin E), T.card = k →
        ∑ e ∈ T, (clusterAff β c e + c₀) = (if c ∈ T then β else 0) + (k : ℝ) * c₀ := fun T hT => by
      rw [Finset.sum_add_distrib, Finset.sum_const, hT, nsmul_eq_mul]
      congr 1; unfold clusterAff; simp [Finset.sum_ite_eq]
    rw [hsum_eq S hS, hsum_eq (r c) (hrcard c), if_pos (hself c)]
    split_ifs <;> linarith
  refine ⟨htop, fun e => ?_⟩
  unfold topKLoadErr topKEmpLoad
  have hcard_e : (Finset.univ.filter fun c : Fin E => e ∈ r c).card = k := by
    refine (Finset.card_bij (fun c _ => (e.val + E - c.val) % E) ?_ ?_ ?_).trans
      (Finset.card_range k)
    · intro c hc
      have hmem : e ∈ r c := (Finset.mem_filter.mp hc).2
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hmod : (c.val + j) % E = e.val := congrArg Fin.val heq
      have hmod_eq : (e.val + E - c.val) % E = j := by
        by_cases hsum : c.val + j < E
        · rw [Nat.mod_eq_of_lt hsum] at hmod
          rw [show e.val + E - c.val = j + E by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        · have hge : E ≤ c.val + j := by omega
          have hsub_lt : c.val + j - E < E := by have := c.isLt; omega
          have hval : c.val + j - E = e.val := by
            rw [show c.val + j = (c.val + j - E) + E by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hsub_lt] at hmod
            exact hmod
          rw [show e.val + E - c.val = j by omega, Nat.mod_eq_of_lt (by omega)]
      dsimp only; rw [hmod_eq]; exact hj
    · intro c1 hc1 c2 hc2 heq
      have hm : (e.val + E - c1.val) % E = (e.val + E - c2.val) % E := heq
      have h1 : c1.val < E := c1.isLt
      have h2 : c2.val < E := c2.isLt
      have := Nat.modEq_iff_dvd.mp (show (e.val + E - c1.val) ≡ (e.val + E - c2.val) [MOD E] from hm)
      rcases this with ⟨q, hq⟩
      have hd : (c1.val : ℤ) - (c2.val : ℤ) = (E : ℤ) * q := by
        have : ((e.val + E - c1.val : ℕ) : ℤ) = (e.val : ℤ) + E - c1.val := by omega
        have : ((e.val + E - c2.val : ℕ) : ℤ) = (e.val : ℤ) + E - c2.val := by omega
        linarith
      have hq0 : q = 0 := by nlinarith
      have hce : (c1.val : ℤ) = (c2.val : ℤ) := by rw [hq0, mul_zero] at hd; linarith
      exact Fin.ext (by exact_mod_cast hce)
    · intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      let c : Fin E := ⟨(e.val + E - j) % E, Nat.mod_lt _ hE⟩
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩, ?_⟩
      · refine Finset.mem_image.mpr ⟨j, hj, Fin.ext ?_⟩
        dsimp only [c]
        rw [Nat.mod_add_mod, show e.val + E - j + j = e.val + E by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt e.isLt]
      · dsimp only [c]
        have hcval : (e.val + E - j) % E = if j ≤ e.val then e.val - j else e.val + E - j := by
          by_cases hle : j ≤ e.val
          · rw [if_pos hle, show e.val + E - j = (e.val - j) + E by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hle, Nat.mod_eq_of_lt (by omega)]
        rw [hcval]
        by_cases hle : j ≤ e.val
        · rw [if_pos hle, show e.val + E - (e.val - j) = j + E by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hle, show e.val + E - (e.val + E - j) = j by omega,
              Nat.mod_eq_of_lt (by omega)]
  have hs : ∑ c : Fin E, (if e ∈ r c then (1 : ℝ) else 0) = (k : ℝ) := by
    simp [hcard_e]
  have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  rw [hs]; field_simp [hEne]; ring

/-! ### 4. Concrete `A61` Phase-Transition & Top-`k` Dichotomy Witness -/

/-- **Concrete `A61` Witness**:
1. **`E = 3, β = 1, γ = 1/2, η = 3/2`**: DeepSeek-V3's sign update converges globally (`L_t → 0`)
   even starting from `A60`'s 2-cycle vector `![0, 3/2, 3/2]` (contrasting `A60`'s `γ = 3/2` cycle!).
2. **`E = 3, β = 1, γ = 1`**: Exact boundary tie-breaking admits a permanent 2-cycle (`L ≥ 1/3`).
3. **`E = 4, β = 1, γ = 5/4`**: Unique-argmax 2-cycle (`L ≥ 1/4`) for ALL tie-breaking rules.
4. **`E = 4, k = 2, β = 1`**: Injective `b = ![3/10, 2/10, 1/10, 0]` forces exact imbalance
   `‖topKLoadErr‖₂² = 3/8 > 0`, whereas equal bias `b = 0` achieves exact `0` via cyclic windows. -/
theorem a61_topk_ot_and_sign_phase_transition_witness :
    let r3 := clusterCanonRoute (E := 3) 1
    let r4 := clusterCanonRoute (E := 4) 1
    let bA3 : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let stepConv3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (1 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let bA4 : Fin 4 → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then 5 / 4 else 3 / 4
    let stepCyc4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (5 / 4) (r4 b) b, clusterExpertStep 1 (r4 b) w)
    Tendsto (fun t => clusterTaskLoss (r3 (stepConv3^[t] (bA3, 0)).1) (stepConv3^[t] (bA3, 0)).2)
      atTop (𝓝 0) ∧
    (∃ route : (Fin 3 → ℝ) → Fin 3 → Fin 3,
      (∀ b, IsTop1Route (clusterAff 1) b (route b)) ∧
      let stepB : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep 1 (route b) b, clusterExpertStep 1 (route b) w)
      ∀ k : ℕ, (1 / 3 : ℝ) ≤ clusterTaskLoss
        (route (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).1)
        (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).2) ∧
    (∀ k : ℕ, (1 / 4 : ℝ) ≤ clusterTaskLoss (r4 (stepCyc4^[2 * k] (bA4, 0)).1)
      (stepCyc4^[2 * k] (bA4, 0)).2) ∧
    (∀ r : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) ![3 / 10, 2 / 10, 1 / 10, 0] r →
      vNormSq (topKLoadErr 2 r) = 3 / 8) ∧
    (∃ rEq : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) (fun _ => (0 : ℝ)) rEq ∧
      ∀ e : Fin 4, topKLoadErr 2 rEq e = 0) := by
  intro r3 r4 bA3 stepConv3 bA4 stepCyc4
  have hconv := cluster_sign_moe_global_conv (E := 3) (by decide) (β := 1) (γ := 1 / 2)
    (η := 3 / 2) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r3 (clusterCanonRoute_isTop1 1) bA3 0
  have hbd := cluster_sign_moe_boundary_tie_two_cycle (E := 3) (by decide) (β := 1) (η := 1)
    one_pos 0
  have hcyc4 := cluster_sign_moe_two_cycle_all_E (E := 4) (by decide) (β := 1) (γ := 5 / 4)
    (η := 1) one_pos (by norm_num) r4 (clusterCanonRoute_isTop1 1) 0
  have hcyc := cluster_topk_equal_bias_cyclic_balanced (E := 4) (k := 2) (by decide) (by decide)
    (by decide) (β := 1) (by norm_num) 0
  refine ⟨hconv.choose_spec.2.2.2.1, ?_, ?_, ?_, ⟨_, hcyc.1, hcyc.2⟩⟩
  · obtain ⟨route, hrt, hres⟩ := hbd
    refine ⟨route, hrt, fun k => ?_⟩
    have hstep_eq : (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (signBiasStep 1 (route x.1) x.1, clusterExpertStep 1 (route x.1) x.2)) =
        fun ⟨b, w⟩ => (signBiasStep 1 (route b) b, clusterExpertStep 1 (route b) w) := by
      funext ⟨b, w⟩; rfl
    have hb_eq : (fun e : Fin 3 => if e = 0 then (0 : ℝ) else if e.val = 1 then 1 else 1 / 2) =
        fun e : Fin 3 => if e.val = 0 then (0 : ℝ) else if e.val = 1 then 1 else 1 / 2 := by
      funext e; by_cases he : e.val = 0
      · have he0 : e = 0 := Fin.ext he
        simp [he, he0]
      · simp [he, show e ≠ 0 from fun h0 => he (by rw [h0]; rfl)]
    have h := (hres k).2.2.1
    norm_num at h
    rw [hb_eq, hstep_eq] at h; exact h
  · intro k
    have hb4 : (fun e : Fin 4 => if e.val = 0 then (0 : ℝ)
        else if e.val = 1 then 5 / 4 else 5 / 4 - 1 / 2) = bA4 := by
      funext e; dsimp only [bA4]; split_ifs <;> norm_num
    have h := (hcyc4 k).2.2.1
    have hstep4 : (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        (signBiasStep (5 / 4) (r4 x.1) x.1, clusterExpertStep 1 (r4 x.1) x.2)) = stepCyc4 := by
      funext ⟨b, w⟩; rfl
    rw [hstep4, hb4] at h; norm_num at h; exact h
  · intro r hr
    let bv : Fin 4 → ℝ := ![3 / 10, 2 / 10, 1 / 10, 0]
    have hbv : ∀ i : Fin 4, bv i =
        match i with | ⟨0, _⟩ => 3 / 10 | ⟨1, _⟩ => 2 / 10 | ⟨2, _⟩ => 1 / 10 | ⟨3, _⟩ => 0 := by
      intro i; fin_cases i <;> rfl
    have hinj : Function.Injective bv := fun i j h => by
      have hi := hbv i; have hj := hbv j
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; rw [hi, hj] at h; norm_num at h)
    have hspan : ∀ e₁ e₂ : Fin 4, bv e₁ - bv e₂ < 1 := fun e₁ e₂ => by
      rw [hbv e₁, hbv e₂]
      fin_cases e₁ <;> fin_cases e₂ <;> norm_num
    have h := (cluster_topk_injective_imbalance_exact (E := 4) (k := 2) (by decide) (by decide)
      hinj hspan hr).1
    norm_num at h; exact h

end TheoryLab.NNSubRiemannian.A61TopKOTAndSignMoE
