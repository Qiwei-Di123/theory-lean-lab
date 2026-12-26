import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O12AdafactorClipAndCosine

/-!
# D11 (`D03 × D04 × D09 × O12` | Deepens `D-2`, `D-3`, `D-5`):
# Neural Collapse Simplex `ETF`, Cosine Schedule Reflection Symmetry & `EMA` Drift-Lag vs. Variance Pareto

Couples representation geometry (`NC2` Simplex `ETF`), schedule integration (`O12.cosineLR`),
and online tracking dynamics (`D09` `EMA` variance factor):

1. **Neural Collapse (`NC2`, Papyan et al. 2020) Simplex `ETF` Exact Law (`neural_collapse_etf_bound_and_dist`)**:
   - For ANY `K ≥ 2` centered unit-norm prototypes `μ : Fin K → E` (`∑ μ_c = 0`, `‖μ_c‖ = 1`)
     in any real inner product space `E`:
     - Exact off-diagonal Gram sum `∑_i ∑_{j ≠ i} ⟪μ_i, μ_j⟫ = -K`;
     - Universal equiangular lower bound **`∃ i ≠ j, -1 / (K - 1) ≤ ⟪μ_i, μ_j⟫`**;
     - Exact Simplex `ETF` pairwise squared distance: if `∀ i ≠ j, ⟪μ_i, μ_j⟫ = -1 / (K - 1)`,
       then **`∀ i ≠ j, ‖μ_i - μ_j‖² = 2 K / (K - 1)`**!

2. **Cosine Decay Reflection Symmetry & Exact Midpoint-Grid Average (`cosineLR_reflection_symmetry_and_avg`)**:
   - Reusing `O12.cosineLR`, proves exact reflection symmetry
     `cosineLR η_min η_max T t + cosineLR η_min η_max T (T - t) = η_max + η_min`
     and exact discrete midpoint-grid average `(η_max + η_min) / 2` for ALL `N ≥ 1`!

3. **`EMA` Tracking Lag vs. Noise Variance Exact Pareto (`ema_linear_drift_lag_and_pareto`)**:
   - For causal `EMA` tracking linear drift `θ*_k = v * k` (`m_{k+1} = β m_k + (1 - β) θ*_{k+1}`,
     `0 < β < 1`), proves exact closed-form tracking lag
     `θ*_k - m_k = (β / (1 - β)) * v + β^k * (θ*_0 - m_0 - (β / (1 - β)) * v)`
     with exact fixed point `(β / (1 - β)) * v`, and exact Pareto product with `D09`'s variance
     factor `(1 - β) / (1 + β)`:
     **`(β / (1 - β)) * ((1 - β) / (1 + β)) = β / (1 + β) < 1 / 2`**!

4. **Concrete Quantitative Witnesses (`neural_collapse_cosine_ema_d11_witness`)**:
   - Explicit centered Simplex `ETF` constructions for **`K = 3`** (`-1/2`, dist² `3`) and
     **`K = 4`** (`-1/3`, dist² `8/3`) in `EuclideanSpace ℝ (Fin K)`;
   - Cosine reflection symmetry at `η_min = 1/10, η_max = 1, T = 100, t = 25` (`sum = 11/10`);
   - `EMA` at `β = 9/10, v = 1`: lag `9`, variance factor `1/19`, product `9/19 < 1/2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Neural Collapse (`NC2`) Simplex `ETF` Exact Law (`D03 × A04`) -/

section NeuralCollapseETF

/-- **D11 Theorem 1 (Neural Collapse Simplex `ETF` Universal Bound & Exact Pairwise Distance)**:
For any `K ≥ 2` centered unit-norm prototypes `μ : Fin K → E` (`∑ μ_c = 0`, `‖μ_c‖ = 1`)
in ANY real inner product space `E`:
1. Exact off-diagonal inner-product sum `∑ i, ∑ j ∈ univ.erase i, ⟪μ_i, μ_j⟫ = -K`;
2. Universal lower bound `∃ i j, i ≠ j ∧ -1 / (K - 1) ≤ ⟪μ_i, μ_j⟫`;
3. Exact `ETF` distance: `(∀ i j, i ≠ j → ⟪μ_i, μ_j⟫ = -1 / (K - 1)) → ∀ i j, i ≠ j → ‖μ_i - μ_j‖² = 2K/(K-1)`. -/
theorem neural_collapse_etf_bound_and_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 2 ≤ K) (μ : Fin K → E)
    (hsum : ∑ c : Fin K, μ c = 0) (hunit : ∀ c : Fin K, ‖μ c‖ = 1) :
    (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, inner ℝ (μ i) (μ j) = -(K : ℝ)) ∧
    (∃ i j : Fin K, i ≠ j ∧ -1 / ((K : ℝ) - 1) ≤ inner ℝ (μ i) (μ j)) ∧
    ((∀ i j : Fin K, i ≠ j → inner ℝ (μ i) (μ j) = -1 / ((K : ℝ) - 1)) →
      ∀ i j : Fin K, i ≠ j → ‖μ i - μ j‖ ^ 2 = 2 * (K : ℝ) / ((K : ℝ) - 1)) := by
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hoff : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, inner ℝ (μ i) (μ j) = -(K : ℝ) := by
    have h0 : inner ℝ (∑ i : Fin K, μ i) (∑ j : Fin K, μ j) = 0 := by rw [hsum, inner_zero_left]
    rw [sum_inner] at h0
    simp_rw [inner_sum] at h0
    have hsplit : ∀ i : Fin K,
        ∑ j : Fin K, inner ℝ (μ i) (μ j) =
          1 + ∑ j ∈ Finset.univ.erase i, inner ℝ (μ i) (μ j) := fun i => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq,
        hunit i, one_pow]
    simp_rw [hsplit] at h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h0
    linarith
  refine ⟨hoff, ?_, ?_⟩
  · by_contra hno
    push_neg at hno
    have hlt_row : ∀ i : Fin K,
        ∑ j ∈ Finset.univ.erase i, inner ℝ (μ i) (μ j) <
          ∑ _j ∈ Finset.univ.erase i, (-1 / ((K : ℝ) - 1)) := fun i => by
      have hne : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        omega
      exact Finset.sum_lt_sum_of_nonempty hne fun j hj => hno i j (Finset.ne_of_mem_erase hj).symm
    have hlt_tot : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, inner ℝ (μ i) (μ j) <
        ∑ i : Fin K, ∑ _j ∈ Finset.univ.erase i, (-1 / ((K : ℝ) - 1)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ => hlt_row i
    have hconst : ∑ i : Fin K, ∑ _j ∈ Finset.univ.erase i, (-1 / ((K : ℝ) - 1)) = -(K : ℝ) := by
      have hcard : ∀ i : Fin K, ((Finset.univ.erase i).card : ℝ) = (K : ℝ) - 1 := fun i => by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hKm1_pos.ne']
    linarith
  · intro hetf i j hij
    have hsq : ‖μ i - μ j‖ ^ 2 = ‖μ i‖ ^ 2 - 2 * inner ℝ (μ i) (μ j) + ‖μ j‖ ^ 2 :=
      norm_sub_sq_real (μ i) (μ j)
    rw [hsq, hunit i, hunit j, hetf i j hij]
    field_simp [hKm1_pos.ne']
    ring

end NeuralCollapseETF

/-! ### 2. Cosine Decay Reflection Symmetry & Exact Midpoint-Grid Average (`O12 × D04`) -/

section CosineSymmetry

/-- **D11 Theorem 2 (Cosine Decay Reflection Symmetry & Exact Midpoint-Grid Average)**:
Reusing `O12.cosineLR` (`T > 0`):
1. Exact pointwise reflection identity:
   `cosineLR η_min η_max T t + cosineLR η_min η_max T (T - t) = η_max + η_min`;
2. Exact discrete average over the `N`-point midpoint grid `t_k = T(2k+1)/(2N)` for ALL `N ≥ 1`:
   `(N : ℝ)⁻¹ * ∑ k : Fin N, cosineLR η_min η_max T (t_k) = (η_max + η_min) / 2`! -/
theorem cosineLR_reflection_symmetry_and_avg {η_min η_max T : ℝ} (hT : 0 < T) :
    (∀ t : ℝ, cosineLR η_min η_max T t + cosineLR η_min η_max T (T - t) = η_max + η_min) ∧
    (∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        cosineLR η_min η_max T (T * (2 * (k : ℝ) + 1) / (2 * (N : ℝ))) =
        (η_max + η_min) / 2) := by
  have hrefl : ∀ t : ℝ,
      cosineLR η_min η_max T t + cosineLR η_min η_max T (T - t) = η_max + η_min := fun t => by
    unfold cosineLR
    have harg : Real.pi * (T - t) / T = Real.pi - Real.pi * t / T := by
      field_simp [hT.ne']
    rw [harg, Real.cos_pi_sub]
    ring
  refine ⟨hrefl, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let tgrid : Fin N → ℝ := fun k => T * (2 * (k : ℝ) + 1) / (2 * (N : ℝ))
  have hrev_t : ∀ k : Fin N, tgrid k.rev = T - tgrid k := fun k => by
    unfold tgrid
    have hrev_val : ((k.rev : Fin N) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
      rw [Fin.val_rev]
      have hk : k.val + 1 ≤ N := k.isLt
      have h1 : N - (k.val + 1) = N - 1 - k.val := by omega
      rw [h1, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hrev_val]
    field_simp [hN_pos.ne']
    ring
  have hdouble : 2 * ∑ k : Fin N, cosineLR η_min η_max T (tgrid k) = (N : ℝ) * (η_max + η_min) := by
    have hrev_sum : ∑ k : Fin N, cosineLR η_min η_max T (tgrid k.rev) =
        ∑ k : Fin N, cosineLR η_min η_max T (tgrid k) :=
      Equiv.sum_comp Fin.revPerm (fun k => cosineLR η_min η_max T (tgrid k))
    calc 2 * ∑ k : Fin N, cosineLR η_min η_max T (tgrid k)
        = (∑ k : Fin N, cosineLR η_min η_max T (tgrid k)) +
            ∑ k : Fin N, cosineLR η_min η_max T (tgrid k.rev) := by rw [hrev_sum]; ring
      _ = ∑ k : Fin N, (cosineLR η_min η_max T (tgrid k) +
            cosineLR η_min η_max T (T - tgrid k)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by rw [hrev_t k]
      _ = ∑ _k : Fin N, (η_max + η_min) := Finset.sum_congr rfl fun k _ => hrefl (tgrid k)
      _ = (N : ℝ) * (η_max + η_min) := by simp; ring
  change (N : ℝ)⁻¹ * ∑ k : Fin N, cosineLR η_min η_max T (tgrid k) = (η_max + η_min) / 2
  field_simp [hN_pos.ne']
  linarith

end CosineSymmetry

/-! ### 3. `EMA` Tracking Lag vs. Noise Variance Exact Pareto (`D09 × D10`) -/

section EMADriftPareto

/-- Causal `EMA` sequence tracking linear drift `θ*_k = v * k`: `m_{k+1} = β m_k + (1 - β) θ*_{k+1}`. -/
def emaDrift (β v m₀ : ℝ) : ℕ → ℝ
  | 0 => m₀
  | k + 1 => β * emaDrift β v m₀ k + (1 - β) * (v * ((k + 1 : ℕ) : ℝ))

/-- **D11 Theorem 3 (`EMA` Exact Closed-Form Drift Lag & Lag–Variance Pareto Identity)**:
For any `0 < β < 1`, drift velocity `v`, and initial state `m₀`:
1. Exact lag closed form `v * k - emaDrift β v m₀ k = lag_∞ + β^k * (-m₀ - lag_∞)`,
   where `lag_∞ = (β / (1 - β)) * v`;
2. Exact Pareto product with `D09`'s steady-state `EMA` variance factor `(1 - β) / (1 + β)`:
   **`(β / (1 - β)) * ((1 - β) / (1 + β)) = β / (1 + β) < 1 / 2`**! -/
theorem ema_linear_drift_lag_and_pareto {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (v m₀ : ℝ) :
    let lagInf : ℝ := (β / (1 - β)) * v
    (∀ k : ℕ, v * (k : ℝ) - emaDrift β v m₀ k = lagInf + β ^ k * (-m₀ - lagInf)) ∧
    ((β / (1 - β)) * ((1 - β) / (1 + β)) = β / (1 + β) ∧ β / (1 + β) < 1 / 2) := by
  intro lagInf
  have h1m : 0 < 1 - β := by linarith
  have h1p : 0 < 1 + β := by linarith
  refine ⟨fun k => ?_, ?_, ?_⟩
  · induction k with
    | zero => simp [emaDrift]
    | succ k ih =>
      unfold emaDrift
      push_cast
      have hrec : v * ((k : ℝ) + 1) - (β * emaDrift β v m₀ k + (1 - β) * (v * ((k : ℝ) + 1))) =
          β * (v * (k : ℝ) - emaDrift β v m₀ k) + β * v := by ring
      rw [hrec, ih]
      have hfix : β * lagInf + β * v = lagInf := by
        dsimp only [lagInf]; field_simp [h1m.ne']; ring
      rw [pow_succ]
      linarith [hfix]
  · field_simp [h1m.ne', h1p.ne']
  · rw [div_lt_div_iff₀ h1p (by norm_num : (0 : ℝ) < 2)]
    linarith

end EMADriftPareto

/-! ### 4. Concrete Quantitative Witnesses -/

/-- Canonical centered Simplex `ETF` vectors in `EuclideanSpace ℝ (Fin K)`:
`μ_c = √(K / (K - 1)) • (e_c - (1 / K) 1_K)`. -/
private noncomputable def canonETF (K : ℕ) (c : Fin K) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun j : Fin K =>
    Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if j = c then (1 : ℝ) else 0) - 1 / (K : ℝ)))

private lemma canonETF_props {K : ℕ} (hK : 2 ≤ K) :
    (∑ c : Fin K, canonETF K c = 0) ∧
    (∀ c : Fin K, ‖canonETF K c‖ = 1) ∧
    (∀ i j : Fin K, i ≠ j → inner ℝ (canonETF K i) (canonETF K j) = -1 / ((K : ℝ) - 1)) := by
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hs_sq : Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) ^ 2 = (K : ℝ) / ((K : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg hK_pos.le hKm1_pos.le)
  have hinner : ∀ i j : Fin K,
      inner ℝ (canonETF K i) (canonETF K j) =
        ((K : ℝ) / ((K : ℝ) - 1)) * ((if i = j then (1 : ℝ) else 0) - 1 / (K : ℝ)) := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ k : Fin K,
        (Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if k = j then (1 : ℝ) else 0) - 1 / (K : ℝ))) *
        (Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if k = i then (1 : ℝ) else 0) - 1 / (K : ℝ))) = _
    have hfac : ∀ k : Fin K,
        (Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if k = j then (1 : ℝ) else 0) - 1 / (K : ℝ))) *
        (Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if k = i then (1 : ℝ) else 0) - 1 / (K : ℝ))) =
        ((K : ℝ) / ((K : ℝ) - 1)) *
          ((if k = j then (1 : ℝ) else 0) * (if k = i then (1 : ℝ) else 0) -
           (if k = j then (1 : ℝ) else 0) * (1 / (K : ℝ)) -
           (1 / (K : ℝ)) * (if k = i then (1 : ℝ) else 0) +
           (1 / (K : ℝ)) * (1 / (K : ℝ))) := fun k => by
      have hss : Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) =
          (K : ℝ) / ((K : ℝ) - 1) := by rw [← sq, hs_sq]
      rw [show
        (Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if k = j then (1 : ℝ) else 0) - 1 / (K : ℝ))) *
        (Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if k = i then (1 : ℝ) else 0) - 1 / (K : ℝ))) =
        (Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * Real.sqrt ((K : ℝ) / ((K : ℝ) - 1))) *
          (((if k = j then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
           ((if k = i then (1 : ℝ) else 0) - 1 / (K : ℝ))) by ring, hss]
      ring
    simp_rw [hfac, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : ∑ k : Fin K, (if k = j then (1 : ℝ) else 0) * (if k = i then (1 : ℝ) else 0) =
        if i = j then (1 : ℝ) else 0 := by
      have : ∀ k : Fin K, (if k = j then (1 : ℝ) else 0) * (if k = i then (1 : ℝ) else 0) =
          if k = j then (if j = i then 1 else 0) else 0 := fun k => by
        by_cases hkj : k = j <;> simp [hkj]
      simp_rw [this]
      simp [eq_comm]
    have h2 : ∑ k : Fin K, (if k = j then (1 : ℝ) else 0) = 1 := by simp
    have h3 : ∑ k : Fin K, (if k = i then (1 : ℝ) else 0) = 1 := by simp
    rw [h1, h2, h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
    change ∑ c : Fin K,
      Real.sqrt ((K : ℝ) / ((K : ℝ) - 1)) * ((if j = c then (1 : ℝ) else 0) - 1 / (K : ℝ)) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : ∑ c : Fin K, (if j = c then (1 : ℝ) else 0) = 1 := by simp
    rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']; ring
  · intro c
    have hsq : ‖canonETF K c‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner c c]
      simp; field_simp [hK_pos.ne', hKm1_pos.ne']
    nlinarith [norm_nonneg (canonETF K c)]
  · intro i j hij
    rw [hinner i j, if_neg hij]
    field_simp [hK_pos.ne', hKm1_pos.ne']; ring

/-- **D11 Concrete Witnesses**:
1. **Simplex `ETF`**: `K = 3` (`-1/2`, dist² `3`) and `K = 4` (`-1/3`, dist² `8/3`);
2. **Cosine Reflection Symmetry**: `η_min = 1/10, η_max = 1, T = 100, t = 25 → sum = 11/10`;
3. **`EMA` Drift-Lag vs. Variance**: `β = 9/10, v = 1 → lag_∞ = 9`, var factor `= 1/19`,
   product `= 9/19 < 1/2`! -/
theorem neural_collapse_cosine_ema_d11_witness :
    ((∀ i j : Fin 3, i ≠ j →
        inner ℝ (canonETF 3 i) (canonETF 3 j) = -1 / 2 ∧
        ‖canonETF 3 i - canonETF 3 j‖ ^ 2 = 3) ∧
     (∀ i j : Fin 4, i ≠ j →
        inner ℝ (canonETF 4 i) (canonETF 4 j) = -1 / 3 ∧
        ‖canonETF 4 i - canonETF 4 j‖ ^ 2 = 8 / 3)) ∧
    (cosineLR (1 / 10) 1 100 25 + cosineLR (1 / 10) 1 100 75 = 11 / 10) ∧
    (((9 / 10 : ℝ) / (1 - 9 / 10)) * 1 = 9 ∧
     (1 - (9 / 10 : ℝ)) / (1 + 9 / 10) = 1 / 19 ∧
     ((9 / 10 : ℝ) / (1 - 9 / 10)) * ((1 - 9 / 10) / (1 + 9 / 10)) < 1 / 2) := by
  refine ⟨⟨?_, ?_⟩, ?_, by norm_num, by norm_num, by norm_num⟩
  · intro i j hij
    have hp := canonETF_props (K := 3) (by norm_num)
    have hd := (neural_collapse_etf_bound_and_dist (K := 3) (by norm_num) (canonETF 3)
      hp.1 hp.2.1).2.2 hp.2.2 i j hij
    exact ⟨by norm_num [hp.2.2 i j hij], by norm_num at hd; exact hd⟩
  · intro i j hij
    have hp := canonETF_props (K := 4) (by norm_num)
    have hd := (neural_collapse_etf_bound_and_dist (K := 4) (by norm_num) (canonETF 4)
      hp.1 hp.2.1).2.2 hp.2.2 i j hij
    exact ⟨by norm_num [hp.2.2 i j hij], by norm_num at hd; exact hd⟩
  · have hr := (cosineLR_reflection_symmetry_and_avg (η_min := 1 / 10) (η_max := 1) (T := 100)
      (by norm_num)).1 25
    norm_num at hr
    exact hr

end TheoryLab.NNSubRiemannian
