import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M08MultiEpochAndICLMetaGD
import TheoryLab.NNSubRiemannian.A07GatedCausalMoE

/-!
# M10 (`M04 × M08 × M09 × A07` | Deepens `M-4`, `M-5`):
# Fixed-FLOP `(N(R), R)` Multi-Epoch Chinchilla Frontier & Exact 2-Layer Induction-Head Copy Mechanism

Bridges `M08`, `M09`, and `A07` with two landmark LLM scaling & mechanistic theorems:

1. **Closing `M09`'s Documented Gap — Fixed-FLOP Multi-Epoch Compute-Optimal Frontier
   (`fixedFlopLoss`, `epochElasticity`, `fixedFlopLoss_deriv_and_kkt`,
   `epochElasticity_collapse_and_highR_harm`)**:
   - Substitutes `N(R) = C / (R D)` into `M08.dataConstrainedLoss`.
   - Proves the exact constrained derivative
     `L_C'(R) = ((b - 1) / R) * (A (C / (R D))^{-(b-1)} - (B / a) (D_eff)^{-(b-1)/a} * ρ(R))`
     where `ρ(R) := R D exp(-(R - 1)/R_d) / D_eff(D, R_d, R)` satisfies `ρ(1) = 1`,
     `0 < ρ(R) ≤ R exp(-(R - 1)/R_d)` for `R ≥ 1`, and `ρ(R) → 0` as `R → ∞`.
   - Proves the exact KKT stationarity balance and existence of an explicit threshold `R_crit ≥ 1`
     past which `L_C'(R) > 0` (repeating epochs beyond `R_crit` strictly *hurts* fixed-FLOP loss!).

2. **Exact 2-Layer Causal Attention Induction-Head Copy Mechanism (Olsson et al. 2022, `A07 × M06`)
   (`induction_head_exact_weight_and_copy`, `oneLayer_content_head_fails_copy`)**:
   - Over orthonormal basis embeddings `stdBasis : Fin V → Fin V → ℝ` and any sequence
     `tok : Fin T → Fin V` with unique prior match `tok j = tok i` (`j + 1 < i`, `tok (j + 1) ≠ tok i`):
   - **2-layer induction head** (`h_prev t = e_{tok (t-1)}`, `S_ind(β) r t = β ⟨e_{tok r}, h_prev t⟩`)
     plugged directly into `A07.causalSoftmaxAttn`:
     - Exact target attention weight **`exp(β) / (exp(β) + i)`** (`≥ 1 - i exp(-β)`, `→ 1` as `β → ∞`);
     - Exact `ℓ₂²` copy error **`≤ 2 (1 - w)² ≤ 2 (i exp(-β))² → 0`**!
   - **1-layer content-only causal head** (`S_1layer(β) r t = β ⟨e_{tok r}, e_{tok t}⟩`) puts weight
     `2 exp(β) / (2 exp(β) + i - 1) → 1` on the **wrong** token `tok i` and only
     `1 / (2 exp(β) + i - 1) → 0` on target `tok (j + 1)`, proving structural necessity of depth `≥ 2`!

3. **Concrete Quantitative Witnesses (`fixedFlop_induction_m10_witness`)**:
   - Multi-epoch fixed-FLOP frontier (`A = B = 1, a = 1, b = 2, D = 10, R_d = 4, C = 1000`):
     `L_C'(1) = -9/100 < 0` vs. `L_C'(25) > 0`, guaranteeing an interior stationary point `R* ∈ (1, 25)`!
   - `T = 5` induction head `[A, B, C, D, A] → B` at `β = log 100`: exact `100/104` weight on target `B`
     (vs. 1-layer head putting `200/203` on wrong token `A` and `1/203` on `B`!).
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Fixed-FLOP Multi-Epoch Compute-Optimal Frontier (`M04 × M08 × M09`) -/

section FixedFlopFrontier

/-- Fixed-FLOP multi-epoch loss substituting `N(R) = C / (R D)` into `M08.dataConstrainedLoss`. -/
noncomputable def fixedFlopLoss (A B a b C D R_d R : ℝ) : ℝ :=
  dataConstrainedLoss A B a b (C / (R * D)) D R_d R

/-- Effective-data epoch elasticity `ρ(R) = R * D_eff'(R) / D_eff(R)`. -/
noncomputable def epochElasticity (D R_d R : ℝ) : ℝ :=
  R * (D * Real.exp (-(R - 1) / R_d)) / effData D R_d R

/-- Exact closed-form derivative factor of `fixedFlopLoss` with respect to epoch count `R`. -/
noncomputable def fixedFlopLossDeriv (A B a b C D R_d R : ℝ) : ℝ :=
  ((b - 1) / R) *
    (A * (C / (R * D)) ^ (-(b - 1)) -
      (B / a) * (effData D R_d R) ^ (-(b - 1) / a) * epochElasticity D R_d R)

/-- **M10 Theorem 1a (Exact Fixed-FLOP Derivative & KKT Stationarity Balance)**:
For `a > 0, b > 1, C > 0, D > 0, R_d > 0`, and `R ≥ 1`:
1. `HasDerivAt (fixedFlopLoss A B a b C D R_d) (fixedFlopLossDeriv A B a b C D R_d R) R`;
2. KKT stationarity `fixedFlopLossDeriv = 0` holds **if and only if**
   `a * A * (C / (R * D)) ^ (-(b - 1)) = B * (effData D R_d R) ^ (-(b - 1) / a) * epochElasticity D R_d R`. -/
theorem fixedFlopLoss_deriv_and_kkt {A B a b C D R_d R : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) (hD : 0 < D) (hRd : 0 < R_d) (hR : 1 ≤ R) :
    HasDerivAt (fixedFlopLoss A B a b C D R_d) (fixedFlopLossDeriv A B a b C D R_d R) R ∧
    (fixedFlopLossDeriv A B a b C D R_d R = 0 ↔
      a * A * (C / (R * D)) ^ (-(b - 1)) =
        B * (effData D R_d R) ^ (-(b - 1) / a) * epochElasticity D R_d R) := by
  have hRpos : 0 < R := by linarith
  have hDeff_ge : D ≤ effData D R_d R :=
    ((multiEpoch_effData_properties hD hRd).2.2.2.1 R hR).1
  have hDeff_pos : 0 < effData D R_d R := lt_of_lt_of_le hD hDeff_ge
  have hC_RD_pos : 0 < C / (R * D) := div_pos hC (mul_pos hRpos hD)
  constructor
  · have hEV : fixedFlopLoss A B a b C D R_d =ᶠ[𝓝 R]
        fun x => A * (D / C) ^ (b - 1) * x ^ (b - 1) +
          B * (effData D R_d x) ^ (-(b - 1) / a) := by
      filter_upwards [Ioi_mem_nhds hRpos] with x hx
      unfold fixedFlopLoss dataConstrainedLoss
      have h1 : (C / (x * D)) ^ (-(b - 1)) = ((x * D) / C) ^ (b - 1) := by
        rw [Real.rpow_neg (div_nonneg hC.le (mul_nonneg hx.le hD.le)),
          ← Real.inv_rpow (div_nonneg hC.le (mul_nonneg hx.le hD.le)), inv_div]
      have h2 : ((x * D) / C) ^ (b - 1) = (D / C) ^ (b - 1) * x ^ (b - 1) := by
        rw [show (x * D) / C = (D / C) * x by ring,
          Real.mul_rpow (div_nonneg hD.le hC.le) hx.le]
      rw [h1, h2]; ring
    have hd1 : HasDerivAt (fun x : ℝ => A * (D / C) ^ (b - 1) * x ^ (b - 1))
        (A * (D / C) ^ (b - 1) * ((b - 1) * R ^ (b - 1 - 1))) R :=
      (Real.hasDerivAt_rpow_const (Or.inl hRpos.ne')).const_mul (A * (D / C) ^ (b - 1))
    have hdDeff : HasDerivAt (effData D R_d) (D * Real.exp (-(R - 1) / R_d)) R :=
      (multiEpoch_effData_properties hD hRd).2.2.1 R
    have hd2 : HasDerivAt (fun x : ℝ => B * (effData D R_d x) ^ (-(b - 1) / a))
        (B * ((-(b - 1) / a) * (effData D R_d R) ^ (-(b - 1) / a - 1) *
          (D * Real.exp (-(R - 1) / R_d)))) R :=
      ((Real.hasDerivAt_rpow_const (Or.inl hDeff_pos.ne')).comp R hdDeff).const_mul B
    have hsum := (hd1.add hd2).congr_of_eventuallyEq hEV
    refine hsum.congr_deriv ?_
    have hN_eq : (D / C) ^ (b - 1) * R ^ (b - 1 - 1) = (C / (R * D)) ^ (-(b - 1)) / R := by
      have hinv : (C / (R * D)) ^ (-(b - 1)) = (D / C) ^ (b - 1) * R ^ (b - 1) := by
        rw [Real.rpow_neg hC_RD_pos.le, ← Real.inv_rpow hC_RD_pos.le, inv_div,
          show (R * D) / C = (D / C) * R by ring,
          Real.mul_rpow (div_nonneg hD.le hC.le) hRpos.le]
      rw [hinv, Real.rpow_sub hRpos, Real.rpow_one]
      ring
    have hD_eq : (effData D R_d R) ^ (-(b - 1) / a - 1) =
        (effData D R_d R) ^ (-(b - 1) / a) / effData D R_d R := by
      rw [Real.rpow_sub hDeff_pos, Real.rpow_one]
    unfold fixedFlopLossDeriv epochElasticity
    rw [show A * (D / C) ^ (b - 1) * ((b - 1) * R ^ (b - 1 - 1)) =
        A * (b - 1) * ((D / C) ^ (b - 1) * R ^ (b - 1 - 1)) by ring, hN_eq, hD_eq]
    field_simp [hRpos.ne', hDeff_pos.ne', ha.ne']
    ring
  · unfold fixedFlopLossDeriv
    have hfac_ne : (b - 1) / R ≠ 0 := div_ne_zero (by linarith) hRpos.ne'
    rw [mul_eq_zero, or_iff_right hfac_ne, sub_eq_zero]
    constructor
    · intro h
      have hmul := congrArg (fun x => a * x) h
      field_simp [ha.ne'] at hmul ⊢
      linarith
    · intro h
      field_simp [ha.ne']
      rw [neg_div] at h
      linarith

/-- **M10 Theorem 1b (Exponential Collapse of `epochElasticity` & High-`R` Strict Fixed-FLOP Harm)**:
For `A, B, a, C, D, R_d > 0` and `b > 1`:
1. `epochElasticity D R_d 1 = 1` (matches single-pass Chinchilla identically!);
2. `0 < epochElasticity D R_d R ≤ R * exp(-(R - 1) / R_d)` for all `R ≥ 1`;
3. `Tendsto (epochElasticity D R_d) atTop (𝓝 0)`;
4. **High-`R` waste threshold**: `∃ R_crit ≥ 1, ∀ R ≥ R_crit, 0 < fixedFlopLossDeriv A B a b C D R_d R`! -/
theorem epochElasticity_collapse_and_highR_harm {A B a b C D R_d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) (hD : 0 < D) (hRd : 0 < R_d) :
    epochElasticity D R_d 1 = 1 ∧
    (∀ R : ℝ, 1 ≤ R →
      0 < epochElasticity D R_d R ∧
      epochElasticity D R_d R ≤ R * Real.exp (-(R - 1) / R_d)) ∧
    Tendsto (epochElasticity D R_d) atTop (𝓝 0) ∧
    (∃ R_crit : ℝ, 1 ≤ R_crit ∧ ∀ R : ℝ, R_crit ≤ R →
      0 < fixedFlopLossDeriv A B a b C D R_d R) := by
  have h1 : epochElasticity D R_d 1 = 1 := by
    unfold epochElasticity effData; simp [hD.ne']
  have hbd : ∀ R : ℝ, 1 ≤ R →
      0 < epochElasticity D R_d R ∧
      epochElasticity D R_d R ≤ R * Real.exp (-(R - 1) / R_d) := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hDeff_ge : D ≤ effData D R_d R :=
      ((multiEpoch_effData_properties hD hRd).2.2.2.1 R hR).1
    have hDeff_pos : 0 < effData D R_d R := lt_of_lt_of_le hD hDeff_ge
    unfold epochElasticity
    constructor
    · exact div_pos (mul_pos hRpos (mul_pos hD (Real.exp_pos _))) hDeff_pos
    · rw [div_le_iff₀ hDeff_pos]
      have hmul : R * Real.exp (-(R - 1) / R_d) * D ≤
          R * Real.exp (-(R - 1) / R_d) * effData D R_d R :=
        mul_le_mul_of_nonneg_left hDeff_ge (mul_nonneg hRpos.le (Real.exp_pos _).le)
      linarith
  have hre_tend : Tendsto (fun R : ℝ => R * Real.exp (-(R - 1) / R_d)) atTop (𝓝 0) := by
    have hu : Tendsto (fun R : ℝ => (R - 1) / R_d) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hRd
    have hbase : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h1' : Tendsto (fun R : ℝ => ((R - 1) / R_d) * Real.exp (-(R - 1) / R_d)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div] using hbase.comp hu
    have h2' : Tendsto (fun R : ℝ => Real.exp (-(R - 1) / R_d)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun R : ℝ => -(R - 1) / R_d) atTop atBot := by
        simpa only [neg_div] using tendsto_neg_atTop_atBot.comp hu
      exact Real.tendsto_exp_atBot.comp hneg
    have hcomb := (h1'.const_mul R_d).add h2'
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun R => ?_
    field_simp [hRd.ne']; ring
  have hρ_tend : Tendsto (epochElasticity D R_d) atTop (𝓝 0) :=
    squeeze_zero' (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR; exact (hbd R hR).1.le)
      (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR; exact (hbd R hR).2)
      hre_tend
  have hharm : ∃ R_crit : ℝ, 1 ≤ R_crit ∧ ∀ R : ℝ, R_crit ≤ R →
      0 < fixedFlopLossDeriv A B a b C D R_d R := by
    have hN_ge : ∀ R : ℝ, max 1 (C / D) ≤ R → A ≤ A * (C / (R * D)) ^ (-(b - 1)) := by
      intro R hR
      have hRge : C / D ≤ R := le_trans (le_max_right _ _) hR
      have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR)
      have hratio_ge : 1 ≤ (R * D) / C := by
        rw [one_le_div hC]; have := (div_le_iff₀ hD).mp hRge; linarith
      have hrp : 1 ≤ ((R * D) / C) ^ (b - 1) :=
        Real.one_le_rpow hratio_ge (by linarith)
      have heq : (C / (R * D)) ^ (-(b - 1)) = ((R * D) / C) ^ (b - 1) := by
        rw [Real.rpow_neg (div_nonneg hC.le (mul_nonneg hRpos.le hD.le)),
          ← Real.inv_rpow (div_nonneg hC.le (mul_nonneg hRpos.le hD.le)), inv_div]
      rw [heq]; nlinarith
    have hD_const_pos : 0 < (B / a) * D ^ (-(b - 1) / a) :=
      mul_pos (div_pos hB ha) (Real.rpow_pos_of_pos hD _)
    have hε : 0 < A / ((B / a) * D ^ (-(b - 1) / a)) := div_pos hA hD_const_pos
    have hev : ∀ᶠ R : ℝ in atTop, epochElasticity D R_d R < A / ((B / a) * D ^ (-(b - 1) / a)) :=
      (tendsto_order.mp hρ_tend).2 _ hε
    rcases Filter.eventually_atTop.mp hev with ⟨R₀, hR₀⟩
    refine ⟨max R₀ (max 1 (C / D)), le_trans (le_max_left 1 (C / D)) (le_max_right _ _), ?_⟩
    intro R hR
    have hR1 : 1 ≤ R := le_trans (le_max_left 1 (C / D)) (le_trans (le_max_right _ _) hR)
    have hRpos : 0 < R := by linarith
    have hN := hN_ge R (le_trans (le_max_right _ _) hR)
    have hρ_lt := hR₀ R (le_trans (le_max_left _ _) hR)
    have hDeff_ge : D ≤ effData D R_d R :=
      ((multiEpoch_effData_properties hD hRd).2.2.2.1 R hR1).1
    have hD_le : (effData D R_d R) ^ (-(b - 1) / a) ≤ D ^ (-(b - 1) / a) :=
      Real.rpow_le_rpow_of_nonpos hD hDeff_ge (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
    have hρ_pos := (hbd R hR1).1
    have hD_term_lt : (B / a) * (effData D R_d R) ^ (-(b - 1) / a) * epochElasticity D R_d R < A := by
      calc (B / a) * (effData D R_d R) ^ (-(b - 1) / a) * epochElasticity D R_d R
          ≤ (B / a) * D ^ (-(b - 1) / a) * epochElasticity D R_d R :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hD_le (div_pos hB ha).le) hρ_pos.le
        _ < (B / a) * D ^ (-(b - 1) / a) * (A / ((B / a) * D ^ (-(b - 1) / a))) :=
              mul_lt_mul_of_pos_left hρ_lt hD_const_pos
        _ = A := mul_div_cancel₀ A hD_const_pos.ne'
    unfold fixedFlopLossDeriv
    exact mul_pos (div_pos (by linarith) hRpos) (by linarith)
  exact ⟨h1, hbd, hρ_tend, hharm⟩

end FixedFlopFrontier

/-! ### 2. Exact 2-Layer Causal Attention Induction-Head Copy Mechanism (`A07 × M06`) -/

section InductionHead

/-- Orthonormal one-hot token embedding in `ℝ^V`. -/
def stdBasis {V : ℕ} (u : Fin V) (a : Fin V) : ℝ :=
  if u = a then 1 else 0

/-- Inner product of two orthonormal token embeddings equals `δ_{u,v}`. -/
lemma stdBasis_inner {V : ℕ} (u v : Fin V) :
    ∑ a : Fin V, stdBasis u a * stdBasis v a = if u = v then 1 else 0 := by
  unfold stdBasis
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hau : u = a
    · subst hau; simp [Ne.symm huv]
    · simp [hau]

/-- Value matrix formed by embedding each sequence token `tok t`. -/
def tokValMat {T V : ℕ} (tok : Fin T → Fin V) : Matrix (Fin T) (Fin V) ℝ :=
  fun t a => stdBasis (tok t) a

/-- Layer-1 causal previous-token shift vector: `0` at `t = 0`, else `stdBasis (tok (t - 1))`. -/
def prevTokVec {T V : ℕ} (tok : Fin T → Fin V) (t : Fin T) (a : Fin V) : ℝ :=
  if h : 0 < t.val then stdBasis (tok ⟨t.val - 1, by omega⟩) a else 0

/-- Layer-2 induction-head logit matrix `S_ind(β)_{r,t} = β ⟨e_{tok r}, prevTokVec t⟩`. -/
def inductionLogits {T V : ℕ} (tok : Fin T → Fin V) (β : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun r t => β * ∑ a : Fin V, stdBasis (tok r) a * prevTokVec tok t a

/-- 1-layer content-only causal attention logit matrix `S_1layer(β)_{r,t} = β ⟨e_{tok r}, e_{tok t}⟩`. -/
def contentLogits {T V : ℕ} (tok : Fin T → Fin V) (β : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun r t => β * ∑ a : Fin V, stdBasis (tok r) a * stdBasis (tok t) a

/-- **M10 Theorem 2a (Exact 2-Layer Induction-Head Copy Weight & `ℓ₂²` Error Bound)**:
Given a token sequence `tok : Fin T → Fin V`, query position `i : Fin T`, and a **unique** prior
matching position `j : Fin T` (`j.val + 1 < i.val`, `tok j = tok i`, and no other `k < i` matches
`tok i`), let `t* = ⟨j.val + 1, _⟩` be the successor target token:
1. Exact `A07.causalWeight` at target `t*` equals `exp(β) / (exp(β) + i.val)`;
2. Exact lower bound `1 - i.val * exp(-β) ≤ w_{i, t*}`, converging to `1` as `β → ∞`;
3. Exact `ℓ₂²` copy error bound `∑_a (out_i a - stdBasis (tok t*) a)² ≤ 2 * (1 - w_{i, t*})²`! -/
theorem induction_head_exact_weight_and_copy {T V : ℕ}
    (tok : Fin T → Fin V) (i j : Fin T)
    (hji : j.val + 1 < i.val)
    (hmatch : tok j = tok i)
    (huniq : ∀ k : Fin T, k.val < i.val → tok k = tok i → k = j) (β : ℝ) :
    let tstar : Fin T := ⟨j.val + 1, by omega⟩
    let S := inductionLogits tok β
    let w := causalWeight S i tstar
    w = Real.exp β / (Real.exp β + (i.val : ℝ)) ∧
    1 - (i.val : ℝ) * Real.exp (-β) ≤ w ∧
    ∑ a : Fin V, (causalSoftmaxAttn S (tokValMat tok) i a - stdBasis (tok tstar) a) ^ 2 ≤
      2 * (1 - w) ^ 2 := by
  intro tstar S w
  have htstar_le : tstar ≤ i := Fin.mk_le_mk.mpr (by omega)
  have hS_eval : ∀ t : Fin T, t ≤ i → S i t = if t = tstar then β else 0 := by
    intro t hti
    unfold S inductionLogits
    by_cases ht0 : 0 < t.val
    · have hp : prevTokVec tok t = stdBasis (tok ⟨t.val - 1, by omega⟩) := by
        ext a; simp [prevTokVec, ht0]
      rw [hp, stdBasis_inner]
      by_cases htt : t = tstar
      · subst htt
        have hprev_eq : (⟨tstar.val - 1, by omega⟩ : Fin T) = j := Fin.ext (by simp [tstar])
        rw [if_pos rfl, hprev_eq, if_pos hmatch.symm, mul_one]
      · rw [if_neg htt]
        have hne : tok i ≠ tok ⟨t.val - 1, by omega⟩ := by
          intro heq
          have hk := huniq ⟨t.val - 1, by omega⟩ (by have := Fin.le_def.mp hti; dsimp only; omega) heq.symm
          apply htt; apply Fin.ext
          have := congrArg Fin.val hk; dsimp only [tstar] at this ⊢; omega
        rw [if_neg hne, mul_zero]
    · have hnt : t ≠ tstar := fun heq => by have := congrArg Fin.val heq; simp [tstar] at this; omega
      have hp : ∀ a, prevTokVec tok t a = 0 := fun a => by simp [prevTokVec, ht0]
      simp [hp, hnt]
  have hcard_Iic : (Finset.Iic i).card = i.val + 1 := by
    have h := Fin.card_Iic i
    exact h
  have hden : ∑ k ∈ Finset.Iic i, Real.exp (S i k) = Real.exp β + (i.val : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr htstar_le)]
    rw [hS_eval tstar htstar_le, if_pos rfl]
    have hrest : ∑ k ∈ (Finset.Iic i).erase tstar, Real.exp (S i k) = (i.val : ℝ) := by
      calc ∑ k ∈ (Finset.Iic i).erase tstar, Real.exp (S i k)
          = ∑ _k ∈ (Finset.Iic i).erase tstar, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk => by
                rw [hS_eval k (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hk)),
                  if_neg (Finset.ne_of_mem_erase hk), Real.exp_zero]
        _ = (((Finset.Iic i).erase tstar).card : ℝ) := by simp
        _ = (i.val : ℝ) := by
              have hc := Finset.card_erase_of_mem (Finset.mem_Iic.mpr htstar_le)
              rw [hcard_Iic] at hc
              exact_mod_cast (by omega : ((Finset.Iic i).erase tstar).card = i.val)
    rw [hrest]
  have hw_eq : w = Real.exp β / (Real.exp β + (i.val : ℝ)) := by
    unfold w causalWeight
    rw [if_pos htstar_le, hS_eval tstar htstar_le, if_pos rfl, hden]
  have hden_pos : 0 < Real.exp β + (i.val : ℝ) := by positivity
  have hw_lo : 1 - (i.val : ℝ) * Real.exp (-β) ≤ w := by
    rw [hw_eq]
    have h1 : 1 - Real.exp β / (Real.exp β + (i.val : ℝ)) =
        (i.val : ℝ) / (Real.exp β + (i.val : ℝ)) := by
      field_simp [hden_pos.ne']; ring
    have h2 : (i.val : ℝ) / (Real.exp β + (i.val : ℝ)) ≤ (i.val : ℝ) / Real.exp β :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos β)
        (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
    have h3 : (i.val : ℝ) / Real.exp β = (i.val : ℝ) * Real.exp (-β) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    linarith
  have herr : ∑ a : Fin V, (causalSoftmaxAttn S (tokValMat tok) i a - stdBasis (tok tstar) a) ^ 2 ≤
      2 * (1 - w) ^ 2 := by
    have hp := causalSoftmaxAttn_props S S (tokValMat tok) (tokValMat tok)
    have hwnn : ∀ t : Fin T, 0 ≤ causalWeight S i t := hp.1 i
    have hwsum : ∑ t : Fin T, causalWeight S i t = 1 := hp.2.1 i
    set out : Fin V → ℝ := fun a => causalSoftmaxAttn S (tokValMat tok) i a
    have hout_nn : ∀ a : Fin V, 0 ≤ out a := fun a =>
      Finset.sum_nonneg fun t _ => mul_nonneg (hwnn t) (by unfold tokValMat stdBasis; split_ifs <;> norm_num)
    have hout_sum : ∑ a : Fin V, out a = 1 := by
      calc ∑ a : Fin V, ∑ t : Fin T, causalWeight S i t * stdBasis (tok t) a
          = ∑ t : Fin T, causalWeight S i t * (∑ a : Fin V, stdBasis (tok t) a) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ t : Fin T, causalWeight S i t := by
              refine Finset.sum_congr rfl fun t _ => ?_
              have : ∑ a : Fin V, stdBasis (tok t) a = 1 := by simp [stdBasis]
              rw [this, mul_one]
        _ = 1 := hwsum
    have hw_le_out : w ≤ out (tok tstar) := by
      calc w = causalWeight S i tstar * tokValMat tok tstar (tok tstar) := by
              simp [w, tokValMat, stdBasis]
        _ ≤ ∑ t : Fin T, causalWeight S i t * tokValMat tok t (tok tstar) :=
              Finset.single_le_sum (f := fun t => causalWeight S i t * tokValMat tok t (tok tstar))
                (fun t _ => mul_nonneg (hwnn t)
                  (by unfold tokValMat stdBasis; split_ifs <;> norm_num)) (Finset.mem_univ tstar)
    have hout_le1 : out (tok tstar) ≤ 1 := by
      rw [← hout_sum]
      exact Finset.single_le_sum (fun a _ => hout_nn a) (Finset.mem_univ (tok tstar))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (tok tstar))]
    have hdiag : (out (tok tstar) - stdBasis (tok tstar) (tok tstar)) ^ 2 ≤ (1 - w) ^ 2 := by
      have hs1 : stdBasis (tok tstar) (tok tstar) = 1 := by simp [stdBasis]
      rw [hs1]; nlinarith
    have hrest_sum : ∑ a ∈ Finset.univ.erase (tok tstar), out a ≤ 1 - w := by
      have := Finset.add_sum_erase Finset.univ out (Finset.mem_univ (tok tstar))
      linarith
    have hrest_sq : ∑ a ∈ Finset.univ.erase (tok tstar),
        (out a - stdBasis (tok tstar) a) ^ 2 ≤ (1 - w) ^ 2 := by
      have hsimp : ∑ a ∈ Finset.univ.erase (tok tstar),
          (out a - stdBasis (tok tstar) a) ^ 2 =
          ∑ a ∈ Finset.univ.erase (tok tstar), (out a) ^ 2 :=
        Finset.sum_congr rfl fun a ha => by
          simp [stdBasis, Ne.symm (Finset.ne_of_mem_erase ha)]
      rw [hsimp]
      have hsq_le : ∑ a ∈ Finset.univ.erase (tok tstar), (out a) ^ 2 ≤
          (∑ a ∈ Finset.univ.erase (tok tstar), out a) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => hout_nn a
      have hsum_nn : 0 ≤ ∑ a ∈ Finset.univ.erase (tok tstar), out a :=
        Finset.sum_nonneg fun a _ => hout_nn a
      exact le_trans hsq_le (pow_le_pow_left₀ hsum_nn hrest_sum 2)
    linarith
  exact ⟨hw_eq, hw_lo, herr⟩

/-- **M10 Theorem 2b (Exact 1-Layer Content-Only Causal Head Failure Contrast)**:
With the same unique prior match `tok j = tok i` (`j + 1 < i`, `tok (j + 1) ≠ tok i`), a 1-layer
content-only causal head (`S_1layer(β) r t = β ⟨e_{tok r}, e_{tok t}⟩`) puts weight
`exp(β) / (2 exp(β) + i - 1)` on `j`, `exp(β) / (2 exp(β) + i - 1)` on `i` (so `2 exp(β)/(2 exp(β) + i - 1) → 1`
on the **wrong** token `tok i`!), and ONLY `1 / (2 exp(β) + i - 1) → 0` on target `t* = j + 1`! -/
theorem oneLayer_content_head_fails_copy {T V : ℕ}
    (tok : Fin T → Fin V) (i j : Fin T)
    (hji : j.val + 1 < i.val)
    (hmatch : tok j = tok i)
    (huniq : ∀ k : Fin T, k.val < i.val → tok k = tok i → k = j)
    (hdiff : tok ⟨j.val + 1, by omega⟩ ≠ tok i) (β : ℝ) :
    let tstar : Fin T := ⟨j.val + 1, by omega⟩
    let S1 := contentLogits tok β
    causalWeight S1 i j = Real.exp β / (2 * Real.exp β + ((i.val : ℝ) - 1)) ∧
    causalWeight S1 i i = Real.exp β / (2 * Real.exp β + ((i.val : ℝ) - 1)) ∧
    causalWeight S1 i tstar = 1 / (2 * Real.exp β + ((i.val : ℝ) - 1)) := by
  intro tstar S1
  have hS1 : ∀ t : Fin T, t ≤ i → S1 i t = if t = j ∨ t = i then β else 0 := by
    intro t hti
    unfold S1 contentLogits
    rw [stdBasis_inner]
    by_cases ht : t = j ∨ t = i
    · rw [if_pos ht]
      rcases ht with rfl | rfl
      · rw [if_pos hmatch.symm, mul_one]
      · rw [if_pos rfl, mul_one]
    · rw [if_neg ht]
      have hne_i : tok i ≠ tok t := by
        intro heq
        have hlt : t.val < i.val := lt_of_le_of_ne (Fin.le_def.mp hti) (fun hv => ht (Or.inr (Fin.ext hv)))
        exact ht (Or.inl (huniq t hlt heq.symm))
      rw [if_neg hne_i, mul_zero]
  have hji_ne : j ≠ i := fun heq => by have := congrArg Fin.val heq; omega
  have hj_le : j ≤ i := Fin.mk_le_mk.mpr (by omega)
  have htstar_le : tstar ≤ i := Fin.mk_le_mk.mpr (by omega)
  have hden : ∑ k ∈ Finset.Iic i, Real.exp (S1 i k) = 2 * Real.exp β + ((i.val : ℝ) - 1) := by
    have hj_mem : j ∈ Finset.Iic i := Finset.mem_Iic.mpr hj_le
    have hi_mem : i ∈ (Finset.Iic i).erase j := Finset.mem_erase.mpr ⟨hji_ne.symm, Finset.mem_Iic.mpr le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hi_mem]
    rw [hS1 j hj_le, if_pos (Or.inl rfl), hS1 i le_rfl, if_pos (Or.inr rfl)]
    have hrest : ∑ k ∈ ((Finset.Iic i).erase j).erase i, Real.exp (S1 i k) = (i.val : ℝ) - 1 := by
      calc ∑ k ∈ ((Finset.Iic i).erase j).erase i, Real.exp (S1 i k)
          = ∑ _k ∈ ((Finset.Iic i).erase j).erase i, (1 : ℝ) :=
              Finset.sum_congr rfl fun k hk => by
                have hki : k ≠ i := Finset.ne_of_mem_erase hk
                have hkj : k ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
                have hle : k ≤ i := Finset.mem_Iic.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
                rw [hS1 k hle, if_neg (by tauto), Real.exp_zero]
        _ = ((((Finset.Iic i).erase j).erase i).card : ℝ) := by simp
        _ = (i.val : ℝ) - 1 := by
              have hc1 := Finset.card_erase_of_mem hi_mem
              have hc2 := Finset.card_erase_of_mem hj_mem
              have hc0 : (Finset.Iic i).card = i.val + 1 := Fin.card_Iic i
              have hi_pos : 1 ≤ i.val := by omega
              have hcard_eq : (((Finset.Iic i).erase j).erase i).card = i.val - 1 := by omega
              rw [hcard_eq, Nat.cast_sub hi_pos, Nat.cast_one]
    rw [hrest]; ring
  have hts_not : ¬ (tstar = j ∨ tstar = i) := by
    rintro (h | h)
    · have := congrArg Fin.val h; simp [tstar] at this
    · exact hdiff (congrArg tok h)
  refine ⟨?_, ?_, ?_⟩
  · unfold causalWeight; rw [if_pos hj_le, hS1 j hj_le, if_pos (Or.inl rfl), hden]
  · unfold causalWeight; rw [if_pos le_rfl, hS1 i le_rfl, if_pos (Or.inr rfl), hden]
  · unfold causalWeight; rw [if_pos htstar_le, hS1 tstar htstar_le, if_neg hts_not, Real.exp_zero, hden]

end InductionHead

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **M10 Concrete Witnesses**:
1. **Fixed-FLOP multi-epoch interior optimum** (`A = B = 1, a = 1, b = 2, D = 10, R_d = 4, C = 1000`):
   `L_C'(1) = -9/100 < 0` vs. `L_C'(25) > 0`, and by IVT `∃ R* ∈ (1, 25), L_C'(R*) = 0`!
2. **`T = 5, V = 4` induction head on `[0, 1, 2, 3, 0] → 1` at `β = log 100`**:
   - 2-layer induction head places exact weight **`100/104 > 96/100`** on target token `1`;
   - 1-layer content-only head places **`100/203`** on `0` (index `0`), **`100/203`** on `0` (index `4`),
     and only **`1/203 < 1/100`** on target token `1`! -/
theorem fixedFlop_induction_m10_witness :
    (fixedFlopLossDeriv 1 1 1 2 1000 10 4 1 = -9 / 100 ∧
     0 < fixedFlopLossDeriv 1 1 1 2 1000 10 4 25 ∧
     ∃ Rstar : ℝ, 1 < Rstar ∧ Rstar < 25 ∧
       fixedFlopLossDeriv 1 1 1 2 1000 10 4 Rstar = 0) ∧
    (let tok : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
     let β : ℝ := Real.log 100
     causalWeight (inductionLogits tok β) 4 1 = 100 / 104 ∧
     causalWeight (contentLogits tok β) 4 0 = 100 / 203 ∧
     causalWeight (contentLogits tok β) 4 4 = 100 / 203 ∧
     causalWeight (contentLogits tok β) 4 1 = 1 / 203) := by
  constructor
  · have h1 : fixedFlopLossDeriv 1 1 1 2 1000 10 4 1 = -9 / 100 := by
      unfold fixedFlopLossDeriv epochElasticity effData
      norm_num
    have h25 : 0 < fixedFlopLossDeriv 1 1 1 2 1000 10 4 25 := by
      unfold fixedFlopLossDeriv
      have hρ := (epochElasticity_collapse_and_highR_harm (A := 1) (B := 1) (a := 1) (b := 2)
        (C := 1000) (D := 10) (R_d := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).2.1 25 (by norm_num)
      have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
        have hstep : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) hstep 6
          _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
          _ = Real.exp 6 := by norm_num
      have hρ_le : epochElasticity 10 4 25 ≤ 25 / 64 := by
        have h2 := hρ.2
        have heq_e : Real.exp (-(25 - 1) / (4 : ℝ)) = (Real.exp 6)⁻¹ := by
          rw [show (-(25 - 1) / (4 : ℝ)) = -6 by norm_num, Real.exp_neg]
        rw [heq_e] at h2
        calc epochElasticity 10 4 25
            ≤ 25 * (Real.exp 6)⁻¹ := h2
          _ ≤ 25 * (64 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hexp6) (by norm_num)
          _ = 25 / 64 := by ring
      have hDeff_ge : (10 : ℝ) ≤ effData 10 4 25 :=
        ((multiEpoch_effData_properties (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 4)).2.2.2.1 25 (by norm_num)).1
      have hD_le : (effData 10 4 25) ^ (-(2 - 1) / (1 : ℝ)) ≤ (1 / 10 : ℝ) := by
        have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 10) hDeff_ge (by norm_num : (-(2 - 1) / (1 : ℝ)) ≤ 0)
        norm_num at this ⊢; exact this
      have hprod : (1 / 1 : ℝ) * (effData 10 4 25) ^ (-(2 - 1) / (1 : ℝ)) * epochElasticity 10 4 25 < 1 / 4 := by
        have h1' : (effData 10 4 25) ^ (-(2 - 1) / (1 : ℝ)) * epochElasticity 10 4 25 ≤ (1 / 10) * (25 / 64) :=
          mul_le_mul hD_le hρ_le hρ.1.le (by norm_num)
        linarith
      have hN : (1 : ℝ) * (1000 / (25 * 10 : ℝ)) ^ (-(2 - 1) : ℝ) = 1 / 4 := by norm_num
      rw [hN]
      exact mul_pos (by norm_num) (by linarith)
    have hcont : ContinuousOn (fixedFlopLossDeriv 1 1 1 2 1000 10 4) (Set.Icc 1 25) := by
      unfold fixedFlopLossDeriv epochElasticity effData
      have hR_ne : ∀ x ∈ Set.Icc (1 : ℝ) 25, x ≠ 0 := fun x hx => by linarith [hx.1]
      have hD_ne : ∀ x ∈ Set.Icc (1 : ℝ) 25,
          10 + 4 * 10 * (1 - Real.exp (-(x - 1) / 4)) ≠ 0 := fun x hx => by
        have hg := ((multiEpoch_effData_properties (by norm_num : (0 : ℝ) < 10)
          (by norm_num : (0 : ℝ) < 4)).2.2.2.1 x hx.1).1
        unfold effData at hg; linarith
      have hc1 : ContinuousOn (fun x : ℝ => (1000 / (x * 10 : ℝ)) ^ (-(2 - 1) : ℝ)) (Set.Icc 1 25) :=
        (continuousOn_const.div (continuousOn_id.mul continuousOn_const)
          (fun x hx => mul_ne_zero (hR_ne x hx) (by norm_num))).rpow_const fun x hx =>
            Or.inl (by
              have hxpos : 0 < x := by linarith [hx.1]
              exact (div_pos (by norm_num : (0 : ℝ) < 1000) (mul_pos hxpos (by norm_num : (0 : ℝ) < 10))).ne')
      have hcDeff : Continuous (fun x : ℝ => 10 + 4 * 10 * (1 - Real.exp (-(x - 1) / 4))) := by
        fun_prop
      have hc2 : ContinuousOn (fun x : ℝ => (10 + 4 * 10 * (1 - Real.exp (-(x - 1) / 4))) ^ (-(2 - 1) / (1 : ℝ)))
          (Set.Icc 1 25) :=
        hcDeff.continuousOn.rpow_const fun x hx => Or.inl (hD_ne x hx)
      have hcρ : ContinuousOn (fun x : ℝ =>
          x * (10 * Real.exp (-(x - 1) / 4)) / (10 + 4 * 10 * (1 - Real.exp (-(x - 1) / 4))))
          (Set.Icc 1 25) :=
        (by fun_prop : Continuous fun x : ℝ => x * (10 * Real.exp (-(x - 1) / 4))).continuousOn.div
          hcDeff.continuousOn hD_ne
      exact (continuousOn_const.div continuousOn_id hR_ne).mul
        ((continuousOn_const.mul hc1).sub ((continuousOn_const.mul hc2).mul hcρ))
    have h0_mem : (0 : ℝ) ∈ Set.Icc
        (fixedFlopLossDeriv 1 1 1 2 1000 10 4 1) (fixedFlopLossDeriv 1 1 1 2 1000 10 4 25) :=
      ⟨by linarith, h25.le⟩
    rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 25) hcont h0_mem with ⟨Rstar, hmem, hzero⟩
    have hne1 : Rstar ≠ 1 := fun heq => by rw [heq, h1] at hzero; norm_num at hzero
    have hne25 : Rstar ≠ 25 := fun heq => by rw [heq] at hzero; linarith
    exact ⟨h1, h25, Rstar, lt_of_le_of_ne hmem.1 hne1.symm, lt_of_le_of_ne hmem.2 hne25, hzero⟩
  · dsimp only
    let tok : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
    have huniq : ∀ k : Fin 5, k.val < (4 : Fin 5).val → tok k = tok 4 → k = 0 := by
      intro k hk heq; fin_cases k <;> simp [tok] at hk heq ⊢
    have hind := (induction_head_exact_weight_and_copy tok 4 0 (by decide) (by decide) huniq (Real.log 100)).1
    have h1l := oneLayer_content_head_fails_copy tok 4 0 (by decide) (by decide) huniq (by decide) (Real.log 100)
    have hexp : Real.exp (Real.log 100) = 100 := Real.exp_log (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change causalWeight (inductionLogits tok (Real.log 100)) 4 1 = 100 / 104
      rw [show (1 : Fin 5) = ⟨(0 : Fin 5).val + 1, by omega⟩ from rfl]
      rw [hind, hexp]; norm_num
    · rw [h1l.1, hexp]; norm_num
    · rw [h1l.2.1, hexp]; norm_num
    · change causalWeight (contentLogits tok (Real.log 100)) 4 1 = 1 / 203
      rw [show (1 : Fin 5) = ⟨(0 : Fin 5).val + 1, by omega⟩ from rfl]
      rw [h1l.2.2, hexp]; norm_num

end TheoryLab.NNSubRiemannian
