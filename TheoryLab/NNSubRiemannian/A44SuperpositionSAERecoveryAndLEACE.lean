import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# A44 (`A-10` | New Level-2 Frontier: Mechanistic Interpretability, Superposition & Concept Erasure):
# Welch Bound & Superposition Phase Transition, Mutual-Coherence `ℓ₁` / SAE Recovery,
# and Exact LEACE Oblique Concept Erasure

Opens the brand-new **`A-10` Mechanistic Interpretability, Superposition & Sparse Representation
Geometry** frontier in `FRAMEWORK.md` (**208th Lean file in `TheoryLab`!**), establishing three
fundamental theorems of linear representation geometry:

1. **`welch_bound_and_superposition_phase`**:
   - **Exact Welch Bound (1974)** for any `d ≥ 1`, `m ≥ 2`, and unit vectors `W : Fin m → Fin d → ℝ`:
     exact Gram–frame duality `∑_{i,j} G_{ij}² = ∑_{r,s} C_{rs}²`, exact sum-of-squares gap
     `∑_{r,s} (C_{rs} - (m/d) δ_{rs})² = ∑_{i ≠ j} G_{ij}² - m(m - d)/d`, yielding
     `∑_{i ≠ j} G_{ij}² ≥ m(m - d)/d` with equality **iff** `C = (m/d) I_d` (tight frame); and for
     `m > d`, mutual coherence `μ ≥ √((m - d)/(d(m - 1)))` with equality **iff** `W` is an
     **Equiangular Tight Frame (ETF)**.
   - **Exact Zero-Loss Negative-Interference Superposition**: for ANY unit-norm dictionary with
     nonpositive off-diagonal Gram entries `G_{ij} ≤ 0` (`i ≠ j`), `ReLU(Wᵀ W x) = x` exactly on ALL
     `1`-sparse nonnegative inputs (`loss = 0`), instantiated for BOTH general `(d + 1)`-feature
     Simplex ETF in `1^⊥ ⊂ ℝ^{d+1}` (`G_{ij} = -1/d`) and `2d`-feature antipodal pairs `±e_r` in `ℝ^d`.
   - **Elhage et al. (2022) Toy Model of Superposition Phase Transition**: exact Mercedes-Benz
     `m = 3, d = 2` ETF vs. orthogonal truncation under i.i.d. `Bernoulli(p)` features:
     `superposRiskMB p = (3/2) p² + (3/2) p³` vs. `orthRiskMB p = p`, with sharp critical threshold
     `p_c = (√33 - 3)/6`: superposition strictly wins on `(0, p_c)`, ties at `p_c`, and loses on
     `(p_c, 1]`!

2. **`mutual_coherence_exact_l1_and_sae_recovery`**:
   - **Spark lower bound** (Donoho–Elad 2003): any nonzero `h ∈ ker(W)` satisfies
     `1 ≤ μ (|supp(h)| - 1)`.
   - **Exact Basis Pursuit (`ℓ₁`) Unique Recovery**: for ANY `(d, m)`, unit-norm dictionary `W` with
     mutual coherence `μ ≥ 0`, and ANY `s`-sparse vector `z` satisfying `(2 s - 1) μ < 1`, every
     distinct feasible `z'` (`W z' = W z, z' ≠ z`) satisfies strict `‖z‖₁ < ‖z'‖₁`.
   - **1-Step ReLU SAE vs. JumpReLU Trade-off**: exact zero false positives when `b ≥ s μ z_max`,
     exact true-positive retention & `ℓ_∞` error `≤ b + (s - 1) μ z_max` when
     `z_min > b + (s - 1) μ z_max`, strict shrinkage bias `ẑ_i = z_i - b < z_i` even for orthogonal
     dictionaries (`μ = 0, b > 0`), and exact zero-error recovery via `JumpReLU`.

3. **`leace_oblique_concept_erasure_and_linear_mediation`**:
   - **Exact Rank-1 LEACE Theorem (Belrose et al. 2023)** — works even for **singular PSD**
     covariance `Σ_XX` (`n < d` overparameterized residual streams!): given `c = covXy X y ≠ 0` and
     any `u` with `Σ_XX u = c`, proves `⟪u, c⟫ > 0`, exact erasure `iff` `⟪v, c⟫ = 1`, idempotence of
     `erase v`, exact **Pythagorean distortion optimality** of `P* = I - c (u/⟪u,c⟫)ᵀ` over all
     rank-1 linear erasers (with strict suboptimality whenever `Σ_XX (v - v*) ≠ 0`), **linear
     guardedness** `MSE(βᵀ P* X, y) = Var(y) + Var(βᵀ P* X) ≥ Var(y)`, and exact telescoping
     linear residual-stream **Direct Logit Attribution (DLA)** / subset activation patching.

4. **`mech_interp_a44_witness`**:
   - Mercedes-Benz `m = 3, d = 2`: exact Welch bound `μ = 1/2`, tight frame `C = (3/2) I₂`,
     `0` 1-sparse loss, and Bernoulli crossover `p = 1/4` (`15/128 < 1/4`) vs `p = 1/2` (`9/16 > 1/2`).
   - Coherence `ℓ₁` boundary on Mercedes-Benz (`μ = 1/2`): `s = 1` exact uniqueness vs. `s = 2`
     strict failure (`z = (1, 1, 0)` beaten by `z' = (0, 0, -1)` with `‖z'‖₁ = 1 < 2`).
   - Correlated `2×2` LEACE witness: `P*` (`v* = (1, 0)`) and naive orthogonal `P_⊥` (`v_⊥ = (1/2, 1/2)`)
     both erase `y`, yet LEACE has distortion `2 < 5/2 =` orthogonal distortion!
-/

open BigOperators
open scoped Classical

namespace TheoryLab.NNSubRiemannian.A44

noncomputable section

/-! ### Part 1: Welch Bound, ETF Tightness & Superposition Phase Transition -/

def relu (x : ℝ) : ℝ := max 0 x

def gramEntry {m d : ℕ} (W : Fin m → Fin d → ℝ) (i j : Fin m) : ℝ :=
  ∑ r : Fin d, W i r * W j r

def frameEntry {m d : ℕ} (W : Fin m → Fin d → ℝ) (r s : Fin d) : ℝ :=
  ∑ i : Fin m, W i r * W i s

def dictMul {m d : ℕ} (W : Fin m → Fin d → ℝ) (z : Fin m → ℝ) (r : Fin d) : ℝ :=
  ∑ i : Fin m, z i * W i r

def superposLoss {m d : ℕ} (W : Fin m → Fin d → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i - relu (∑ j : Fin m, gramEntry W i j * x j)) ^ 2

def simplexVec (d : ℕ) (i j : Fin (d + 1)) : ℝ :=
  Real.sqrt (((d + 1 : ℕ) : ℝ) / (d : ℝ)) *
    ((if i = j then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ))

def antipodalDict (d : ℕ) (i : Fin (2 * d)) (r : Fin d) : ℝ :=
  if h : i.val < d then (if r.val = i.val then 1 else 0)
  else (if r.val = i.val - d then -1 else 0)

def wMB : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![-1 / 2, Real.sqrt 3 / 2], ![-1 / 2, -Real.sqrt 3 / 2]]

def superposRiskMB (p : ℝ) : ℝ :=
  ∑ x : Fin 3 → Bool,
    (∏ i : Fin 3, if x i then p else 1 - p) *
      superposLoss wMB (fun i => if x i then 1 else 0)

def orthRiskMB (p : ℝ) : ℝ :=
  ∑ x : Fin 3 → Bool,
    (∏ i : Fin 3, if x i then p else 1 - p) *
      (if x 2 then (1 : ℝ) else 0) ^ 2

private lemma gram_frame_frob_eq {m d : ℕ} (W : Fin m → Fin d → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (gramEntry W i j) ^ 2 =
    ∑ r : Fin d, ∑ s : Fin d, (frameEntry W r s) ^ 2 := by
  have hL : ∑ i : Fin m, ∑ j : Fin m, (gramEntry W i j) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d, ∑ s : Fin d,
        W i r * W j r * (W i s * W j s) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      dsimp only [gramEntry]; rw [sq, Finset.sum_mul_sum]
  have hR : ∑ r : Fin d, ∑ s : Fin d, (frameEntry W r s) ^ 2 =
      ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin m, ∑ j : Fin m,
        W i r * W i s * (W j r * W j s) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
      dsimp only [frameEntry]; rw [sq, Finset.sum_mul_sum]
  rw [hL, hR]
  calc ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d, ∑ s : Fin d, W i r * W j r * (W i s * W j s)
      = ∑ i : Fin m, ∑ r : Fin d, ∑ j : Fin m, ∑ s : Fin d, W i r * W j r * (W i s * W j s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin d, ∑ i : Fin m, ∑ j : Fin m, ∑ s : Fin d, W i r * W j r * (W i s * W j s) :=
          Finset.sum_comm
    _ = ∑ r : Fin d, ∑ i : Fin m, ∑ s : Fin d, ∑ j : Fin m, W i r * W j r * (W i s * W j s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin m, ∑ j : Fin m, W i r * W j r * (W i s * W j s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin m, ∑ j : Fin m, W i r * W i s * (W j r * W j s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ x : Fin 3 → Bool, f x =
      f ![false, false, false] + f ![true, false, false] + f ![false, true, false] +
      f ![false, false, true] + f ![true, true, false] + f ![true, false, true] +
      f ![false, true, true] + f ![true, true, true] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun t => f (e t)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private lemma wMB_gram (i j : Fin 3) :
    gramEntry wMB i j = if i = j then 1 else -1 / 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [gramEntry, wMB, Fin.sum_univ_two] <;> nlinarith [hsq]

private lemma wMB_frame (r s : Fin 2) :
    frameEntry wMB r s = if r = s then 3 / 2 else 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases r <;> fin_cases s <;>
    simp [frameEntry, wMB, Fin.sum_univ_three] <;> nlinarith [hsq]

/-- **Theorem 1 (`A-10`)**: Exact Welch bound & tight-frame/ETF equality characterization,
zero-loss `1`-sparse superposition for nonpositive-interference dictionaries (Simplex ETF &
`2d` antipodal pairs), and exact Elhage et al. (2022) `Bernoulli(p)` phase transition
`p_c = (√33 - 3)/6` on Mercedes-Benz (`m = 3, d = 2`). -/
theorem welch_bound_and_superposition_phase :
    -- (1) Exact Welch sum-of-squares identity, lower bound & tight-frame iff
    (∀ (m d : ℕ) (hd : 0 < d) (W : Fin m → Fin d → ℝ),
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2) -
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) =
        ∑ r : Fin d, ∑ s : Fin d,
          (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 ∧
      (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 ∧
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 =
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ↔
        ∀ r s : Fin d, frameEntry W r s = if r = s then (m : ℝ) / (d : ℝ) else 0)) ∧
    -- (2) Mutual coherence Welch bound & exact ETF equality iff (m > d)
    (∀ (m d : ℕ) (hd : 0 < d) (hdm : d < m) (W : Fin m → Fin d → ℝ) (μ : ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      let wVal := Real.sqrt (((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1)))
      wVal ≤ μ ∧
      (μ = wVal ↔
        (∀ r s : Fin d, frameEntry W r s = if r = s then (m : ℝ) / (d : ℝ) else 0) ∧
        (∀ i j : Fin m, i ≠ j → |gramEntry W i j| = μ))) ∧
    -- (3) Zero-loss 1-sparse superposition for nonpositive off-diagonal Gram (incl. Simplex & ±e_r)
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (k : Fin m) (t : ℝ),
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → gramEntry W i j ≤ 0) →
      0 ≤ t →
      superposLoss W (fun i => if i = k then t else 0) = 0) ∧
    (∀ (d : ℕ) (hd : 0 < d),
      (∀ i : Fin (d + 1), ∑ j : Fin (d + 1), simplexVec d i j = 0) ∧
      (∀ i j : Fin (d + 1), gramEntry (simplexVec d) i j = if i = j then 1 else -1 / (d : ℝ)) ∧
      (∀ i j : Fin (2 * d),
        gramEntry (antipodalDict d) i j =
          if i = j then 1 else if i.val % d = j.val % d then -1 else 0)) ∧
    -- (4) Exact Elhage et al. (2022) Bernoulli(p) phase transition at p_c = (√33 - 3)/6
    (let pCrit := (Real.sqrt 33 - 3) / 6
     (∀ p : ℝ, superposRiskMB p = (3 / 2) * p ^ 2 + (3 / 2) * p ^ 3) ∧
     (∀ p : ℝ, orthRiskMB p = p) ∧
     (0 < pCrit ∧ pCrit < 1 / 2) ∧
     (∀ p : ℝ, 0 < p → p < pCrit → superposRiskMB p < orthRiskMB p) ∧
     superposRiskMB pCrit = orthRiskMB pCrit ∧
     (∀ p : ℝ, pCrit < p → p ≤ 1 → orthRiskMB p < superposRiskMB p)) := by
  have hwelch : ∀ (m d : ℕ) (hd : 0 < d) (W : Fin m → Fin d → ℝ),
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2) -
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) =
        ∑ r : Fin d, ∑ s : Fin d,
          (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 ∧
      (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 ∧
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 =
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ↔
        ∀ r s : Fin d, frameEntry W r s = if r = s then (m : ℝ) / (d : ℝ) else 0) := by
    intro m d hd W hunit
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have htr : ∑ r : Fin d, frameEntry W r r = (m : ℝ) := by
      dsimp only [frameEntry]; rw [Finset.sum_comm]
      have : ∀ i : Fin m, ∑ r : Fin d, W i r * W i r = 1 := fun i => by
        simpa [gramEntry] using hunit i
      simp [this]
    have hoff : ∑ i : Fin m, ∑ j : Fin m, (gramEntry W i j) ^ 2 =
        (m : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 := by
      have hsplit : ∀ i : Fin m, ∑ j : Fin m, (gramEntry W i j) ^ 2 =
          1 + ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 := fun i => by
        have := Finset.add_sum_erase Finset.univ (fun j => (gramEntry W i j) ^ 2) (Finset.mem_univ i)
        dsimp only at this
        rw [hunit i, one_pow] at this
        linarith
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsq_gap : ∑ r : Fin d, ∑ s : Fin d,
        (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 =
        (∑ r : Fin d, ∑ s : Fin d, (frameEntry W r s) ^ 2) - (m : ℝ) ^ 2 / (d : ℝ) := by
      have hexp : ∀ r s : Fin d,
          (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 =
          (frameEntry W r s) ^ 2 -
          2 * (if r = s then ((m : ℝ) / (d : ℝ)) * frameEntry W r s else 0) +
          (if r = s then ((m : ℝ) / (d : ℝ)) ^ 2 else 0) := fun r s => by
        split_ifs <;> ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, htr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']; ring
    have hid : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2) -
        (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) =
        ∑ r : Fin d, ∑ s : Fin d,
          (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 := by
      rw [hsq_gap, ← gram_frame_frob_eq W, hoff]
      field_simp [hd_pos.ne']; ring
    have hnn : 0 ≤ ∑ r : Fin d, ∑ s : Fin d,
        (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨hid, by linarith, ?_⟩
    constructor
    · intro heq r s
      have h0 : ∑ r' : Fin d, ∑ s' : Fin d,
          (frameEntry W r' s' - if r' = s' then (m : ℝ) / (d : ℝ) else 0) ^ 2 = 0 := by linarith
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
        Finset.sum_nonneg fun s' _ => sq_nonneg _).mp h0 r (Finset.mem_univ r)
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ => sq_nonneg _).mp hr0 s (Finset.mem_univ s)
      linarith [sq_eq_zero_iff.mp hs0]
    · intro hframe
      have h0 : ∑ r : Fin d, ∑ s : Fin d,
          (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by rw [hframe r s, sub_self, zero_pow two_ne_zero]
      linarith
  refine ⟨hwelch, ?_, ?_, ?_, ?_⟩
  · intro m d hd hdm W μ hμ hunit hcoh
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hmd_pos : (0 : ℝ) < (m : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < (m : ℝ) := by exact_mod_cast hdm
      linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hW1 := hwelch m d hd W hunit
    have hcard_e : ∀ i : Fin m, (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := fun i => by
      simp [Finset.card_erase_of_mem]
    have hup : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 ≤
        (m : ℝ) * ((m : ℝ) - 1) * μ ^ 2 := by
      have hpair : ∀ i : Fin m, ∀ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 ≤ μ ^ 2 := by
        intro i j hj
        have h := hcoh i j (Ne.symm (Finset.ne_of_mem_erase hj))
        have habs : |gramEntry W i j| ^ 2 ≤ μ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa [sq_abs] using habs
      calc ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2
          ≤ ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, μ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum (hpair i)
        _ = ∑ _i : Fin m, ((m - 1 : ℕ) : ℝ) * μ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, hcard_e i, nsmul_eq_mul]
        _ = (m : ℝ) * ((m : ℝ) - 1) * μ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            ring
    have hmu_sq : ((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1)) ≤ μ ^ 2 := by
      have h1 := le_trans hW1.2.1 hup
      have hden : 0 < (d : ℝ) * ((m : ℝ) - 1) := mul_pos hd_pos hm1_pos
      rw [div_le_iff₀ hden]
      have h1' : (m : ℝ) * ((m : ℝ) - (d : ℝ)) ≤ ((m : ℝ) * ((m : ℝ) - 1) * μ ^ 2) * (d : ℝ) :=
        (div_le_iff₀ hd_pos).mp h1
      nlinarith
    have hw_sq : (Real.sqrt (((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1)))) ^ 2 =
        ((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1)) := Real.sq_sqrt (by positivity)
    have hlb : Real.sqrt (((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1))) ≤ μ :=
      le_trans (Real.sqrt_le_sqrt hmu_sq) (by rw [Real.sqrt_sq hμ])
    refine ⟨hlb, ?_⟩
    constructor
    · intro heq
      have hsq_eq : (m : ℝ) * ((m : ℝ) - 1) * μ ^ 2 = (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) := by
        rw [heq, hw_sq]; field_simp [hd_pos.ne', hm1_pos.ne']
      have hsum_eq : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 =
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) := by linarith [hW1.2.1, hup]
      refine ⟨hW1.2.2.mp hsum_eq, ?_⟩
      have hgap0 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (μ ^ 2 - (gramEntry W i j) ^ 2) = 0 := by
        have : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (μ ^ 2 - (gramEntry W i j) ^ 2) =
            (m : ℝ) * ((m : ℝ) - 1) * μ ^ 2 -
              ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard_e, nsmul_eq_mul,
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          ring
        linarith
      intro i j hij
      have hle_ij : ∀ i' : Fin m, ∀ j' ∈ Finset.univ.erase i', 0 ≤ μ ^ 2 - (gramEntry W i' j') ^ 2 :=
        fun i' j' hj' => by
          have := pow_le_pow_left₀ (abs_nonneg _) (hcoh i' j' (Ne.symm (Finset.ne_of_mem_erase hj'))) 2
          rw [sq_abs] at this; linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg (hle_ij i')).mp hgap0 i (Finset.mem_univ i)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (hle_ij i)).mp hi0 j
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      have habs_sq : |gramEntry W i j| ^ 2 = μ ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (gramEntry W i j)]
    · rintro ⟨hframe, hequi⟩
      have hsum_eq := hW1.2.2.mpr hframe
      have hsum_mu : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 =
          (m : ℝ) * ((m : ℝ) - 1) * μ ^ 2 := by
        calc ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2
            = ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, μ ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
                have := hequi i j (Ne.symm (Finset.ne_of_mem_erase hj))
                rw [← sq_abs, this]
          _ = ∑ _i : Fin m, ((m - 1 : ℕ) : ℝ) * μ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, hcard_e i, nsmul_eq_mul]
          _ = (m : ℝ) * ((m : ℝ) - 1) * μ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              ring
      have hmu_sq_eq : μ ^ 2 = ((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1)) := by
        have h : (m : ℝ) * ((m : ℝ) - 1) * μ ^ 2 = (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) := by linarith
        field_simp [hd_pos.ne', hm1_pos.ne']
        have h' : ((m : ℝ) * ((m : ℝ) - 1) * μ ^ 2) * (d : ℝ) = (m : ℝ) * ((m : ℝ) - (d : ℝ)) :=
          (eq_div_iff hd_pos.ne').mp h
        nlinarith
      rw [← Real.sqrt_sq hμ, hmu_sq_eq]
  · intro m d W k t hunit hnonpos ht
    unfold superposLoss
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdot : ∑ j : Fin m, gramEntry W i j * (if j = k then t else 0) = gramEntry W i k * t := by
      simp
    rw [hdot]
    by_cases hik : i = k
    · subst hik; rw [hunit i, one_mul]; simp [relu, max_eq_right ht]
    · simp only [hik, ↓reduceIte]
      have hle : gramEntry W i k * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hnonpos i k hik) ht
      simp [relu, max_eq_left hle]
  · intro d hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold simplexVec
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin (d + 1), (if i = j then (1 : ℝ) else 0) = 1 := by simp
      have h2 : ∑ _j : Fin (d + 1), (1 / ((d + 1 : ℕ) : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hd1_pos.ne']
      rw [h1, h2, sub_self, mul_zero]
    · intro i j
      unfold gramEntry simplexVec
      have hsq : Real.sqrt (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * Real.sqrt (((d + 1 : ℕ) : ℝ) / (d : ℝ)) =
          ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
        rw [← sq, Real.sq_sqrt (by positivity)]
      have hpull : ∑ r : Fin (d + 1),
          (Real.sqrt (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * ((if i = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ))) *
          (Real.sqrt (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * ((if j = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ))) =
          (((d + 1 : ℕ) : ℝ) / (d : ℝ)) *
          ∑ r : Fin (d + 1), ((if i = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ)) *
            ((if j = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        calc _ = (Real.sqrt (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * Real.sqrt (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
              (((if i = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ)) *
               ((if j = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hsq]
      rw [hpull]
      have hinner : ∑ r : Fin (d + 1), ((if i = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ)) *
          ((if j = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ)) =
          (if i = j then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ) := by
        have hexp : ∀ r : Fin (d + 1),
            ((if i = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ)) *
            ((if j = r then (1 : ℝ) else 0) - 1 / ((d + 1 : ℕ) : ℝ)) =
            (if i = r then if j = r then (1 : ℝ) else 0 else 0) -
            (1 / ((d + 1 : ℕ) : ℝ)) * (if i = r then (1 : ℝ) else 0) -
            (1 / ((d + 1 : ℕ) : ℝ)) * (if j = r then (1 : ℝ) else 0) +
            (1 / ((d + 1 : ℕ) : ℝ)) ^ 2 := fun r => by
          by_cases h1 : i = r <;> by_cases h2 : j = r <;> simp [h1, h2] <;> field_simp [hd1_pos.ne'] <;> ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; field_simp [hd1_pos.ne']; ring
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte]; field_simp [hd1_pos.ne']; ring
      rw [hinner]
      push_cast
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by linarith)]; ring
      · simp only [hij, ↓reduceIte]; field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by linarith)]; ring
    · intro i j
      unfold gramEntry antipodalDict
      let ri : Fin d := ⟨i.val % d, Nat.mod_lt _ hd⟩
      let rj : Fin d := ⟨j.val % d, Nat.mod_lt _ hd⟩
      have hval : ∀ (a : Fin (2 * d)) (r : Fin d),
          (if h : a.val < d then (if r.val = a.val then (1 : ℝ) else 0)
           else (if r.val = a.val - d then (-1 : ℝ) else 0)) =
          (if r.val = a.val % d then (if a.val < d then (1 : ℝ) else -1) else 0) := by
        intro a r
        by_cases ha : a.val < d
        · simp [ha, Nat.mod_eq_of_lt ha]
        · have hmod : a.val % d = a.val - d := by
            have hlt : a.val - d < d := by omega
            have heq : a.val = (a.val - d) + d := by omega
            have h1 : a.val % d = ((a.val - d) + d) % d := congrArg (· % d) heq
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          simp [ha, hmod]
      simp only [hval]
      have hsum : ∑ r : Fin d,
          (if r.val = i.val % d then (if i.val < d then (1 : ℝ) else -1) else 0) *
          (if r.val = j.val % d then (if j.val < d then (1 : ℝ) else -1) else 0) =
          if i.val % d = j.val % d then
            (if i.val < d then (1 : ℝ) else -1) * (if j.val < d then (1 : ℝ) else -1)
          else 0 := by
        have hrew : ∀ r : Fin d,
            (if r.val = i.val % d then (if i.val < d then (1 : ℝ) else -1) else 0) =
            (if r = ri then (if i.val < d then (1 : ℝ) else -1) else 0) := fun r => by
          by_cases hr : r = ri
          · subst hr; simp [ri]
          · have : r.val ≠ i.val % d := fun heq => hr (Fin.ext heq)
            simp [hr, this]
        have hrew2 : ∀ r : Fin d,
            (if r.val = j.val % d then (if j.val < d then (1 : ℝ) else -1) else 0) =
            (if r = rj then (if j.val < d then (1 : ℝ) else -1) else 0) := fun r => by
          by_cases hr : r = rj
          · subst hr; simp [rj]
          · have : r.val ≠ j.val % d := fun heq => hr (Fin.ext heq)
            simp [hr, this]
        simp only [hrew, hrew2]
        have hpick : ∀ c₁ c₂ : ℝ, ∑ r : Fin d, (if r = ri then c₁ else 0) * (if r = rj then c₂ else 0) =
            if ri = rj then c₁ * c₂ else 0 := fun c₁ c₂ => by
          have : ∑ r : Fin d, (if r = ri then c₁ else 0) * (if r = rj then c₂ else 0) =
              ∑ r : Fin d, if r = ri then (if ri = rj then c₁ * c₂ else 0) else 0 :=
            Finset.sum_congr rfl fun r _ => by
              by_cases h1 : r = ri
              · subst h1; by_cases h2 : ri = rj <;> simp [h2]
              · simp [h1]
          rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_univ ri)]
        rw [hpick]
        by_cases hmod : ri = rj
        · have : i.val % d = j.val % d := congrArg Fin.val hmod
          simp [hmod, this]
        · have : i.val % d ≠ j.val % d := fun heq => hmod (Fin.ext heq)
          simp [hmod, this]
      rw [hsum]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; split_ifs <;> norm_num
      · simp only [hij, ↓reduceIte]
        by_cases hmod : i.val % d = j.val % d
        · simp only [hmod, ↓reduceIte]
          have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          by_cases hi : i.val < d <;> by_cases hj : j.val < d
          · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod; omega
          · simp [hi, hj]
          · simp [hi, hj]
          · have h1 : i.val % d = i.val - d := by
              have h := congrArg (· % d) (show i.val = (i.val - d) + d by omega)
              rwa [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
            have h2 : j.val % d = j.val - d := by
              have h := congrArg (· % d) (show j.val = (j.val - d) + d by omega)
              rwa [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
            omega
        · simp [hmod]
  · intro pCrit
    have hs_risk : ∀ p : ℝ, superposRiskMB p = (3 / 2) * p ^ 2 + (3 / 2) * p ^ 3 := by
      intro p
      unfold superposRiskMB
      rw [sum_fin3_bool]
      have hl : ∀ (b0 b1 b2 : Bool),
          superposLoss wMB (fun i => if (![b0, b1, b2] : Fin 3 → Bool) i then 1 else 0) =
          ∑ i : Fin 3, ((if (![b0, b1, b2] : Fin 3 → Bool) i then (1 : ℝ) else 0) -
            relu (∑ j : Fin 3, (if i = j then (1 : ℝ) else -1 / 2) *
              (if (![b0, b1, b2] : Fin 3 → Bool) j then (1 : ℝ) else 0))) ^ 2 :=
        fun b0 b1 b2 => by simp only [superposLoss, wMB_gram]
      have l000 : superposLoss wMB (fun i => if (![false, false, false] : Fin 3 → Bool) i then 1 else 0) = 0 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]
      have l100 : superposLoss wMB (fun i => if (![true, false, false] : Fin 3 → Bool) i then 1 else 0) = 0 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]; norm_num
      have l010 : superposLoss wMB (fun i => if (![false, true, false] : Fin 3 → Bool) i then 1 else 0) = 0 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]; norm_num
      have l001 : superposLoss wMB (fun i => if (![false, false, true] : Fin 3 → Bool) i then 1 else 0) = 0 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]; norm_num
      have l110 : superposLoss wMB (fun i => if (![true, true, false] : Fin 3 → Bool) i then 1 else 0) = 1 / 2 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]; norm_num
      have l101 : superposLoss wMB (fun i => if (![true, false, true] : Fin 3 → Bool) i then 1 else 0) = 1 / 2 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]; norm_num
      have l011 : superposLoss wMB (fun i => if (![false, true, true] : Fin 3 → Bool) i then 1 else 0) = 1 / 2 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]; norm_num
      have l111 : superposLoss wMB (fun i => if (![true, true, true] : Fin 3 → Bool) i then 1 else 0) = 3 := by
        rw [hl]; simp [Fin.sum_univ_three, relu]; norm_num
      rw [l000, l100, l010, l001, l110, l101, l011, l111]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true]
      ring
    have ho_risk : ∀ p : ℝ, orthRiskMB p = p := by
      intro p
      unfold orthRiskMB
      rw [sum_fin3_bool]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true]
      ring
    have hsqrt_lb : 5 < Real.sqrt 33 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_ub : Real.sqrt 33 < 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpc_quad : 3 * pCrit ^ 2 + 3 * pCrit - 2 = 0 := by
      dsimp only [pCrit]
      have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq]
    have hdiff : ∀ p : ℝ, orthRiskMB p - superposRiskMB p = -(p / 2) * (3 * p ^ 2 + 3 * p - 2) := fun p => by
      rw [hs_risk, ho_risk]; ring
    have hfac : ∀ p : ℝ, 3 * p ^ 2 + 3 * p - 2 = 3 * (p - pCrit) * (p + (pCrit + 1)) := fun p => by
      nlinarith [hpc_quad]
    refine ⟨hs_risk, ho_risk, ⟨by dsimp [pCrit]; linarith, by dsimp [pCrit]; linarith⟩, ?_, ?_, ?_⟩
    · intro p hp0 hp1
      have hneg : 3 * p ^ 2 + 3 * p - 2 < 0 := by
        rw [hfac]; nlinarith [show 0 < pCrit by dsimp [pCrit]; linarith]
      have := hdiff p; nlinarith
    · have := hdiff pCrit; rw [hpc_quad] at this; linarith
    · intro p hp1 _
      have hpos : 0 < 3 * p ^ 2 + 3 * p - 2 := by
        rw [hfac]; nlinarith [show 0 < pCrit by dsimp [pCrit]; linarith]
      have := hdiff p; nlinarith

/-! ### Part 2: Mutual-Coherence Spark, Exact Basis Pursuit `ℓ₁` Recovery & ReLU SAE -/

def jumpReLU (θ t : ℝ) : ℝ := if θ < t then t else 0

/-- **Theorem 2 (`A-10`)**: Donoho–Elad (2003) Spark lower bound & exact Basis Pursuit (`ℓ₁`)
unique recovery under `(2 s - 1) μ < 1`, plus exact 1-step ReLU SAE support recovery,
bias–interference trade-off, orthogonal shrinkage bias, and zero-error JumpReLU recovery. -/
theorem mutual_coherence_exact_l1_and_sae_recovery :
    -- (1) Exact Spark lower bound for any nonzero vector in ker(W)
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (h : Fin m → ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      (∀ r : Fin d, dictMul W h r = 0) → h ≠ 0 →
      let S := Finset.univ.filter (fun i : Fin m => h i ≠ 0)
      1 ≤ μ * ((S.card : ℝ) - 1)) ∧
    -- (2) Donoho–Elad exact Basis Pursuit (ℓ₁) unique minimizer theorem
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (z z' : Fin m → ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      let S := Finset.univ.filter (fun i : Fin m => z i ≠ 0)
      (2 * (S.card : ℝ) - 1) * μ < 1 →
      (∀ r : Fin d, dictMul W z' r = dictMul W z r) →
      z' ≠ z →
      ∑ i : Fin m, |z i| < ∑ i : Fin m, |z' i|) ∧
    -- (3) 1-step ReLU SAE support recovery, error bound, shrinkage bias & JumpReLU exactness
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (z : Fin m → ℝ) (b zMin zMax : ℝ),
      0 ≤ μ → 0 ≤ zMax → 0 ≤ b →
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      (∀ i : Fin m, 0 ≤ z i ∧ z i ≤ zMax) →
      let S := Finset.univ.filter (fun i : Fin m => z i ≠ 0)
      let zHat := fun i : Fin m => relu ((∑ r : Fin d, W i r * dictMul W z r) - b)
      (∀ i ∈ S, zMin ≤ z i) →
      ((S.card : ℝ) * μ * zMax ≤ b → ∀ i : Fin m, i ∉ S → zHat i = 0) ∧
      (1 ≤ S.card → b + ((S.card : ℝ) - 1) * μ * zMax < zMin →
        ∀ i ∈ S, 0 < zHat i ∧ |zHat i - z i| ≤ b + ((S.card : ℝ) - 1) * μ * zMax) ∧
      (μ = 0 → 0 < b → b < zMin →
        (∀ i ∈ S, zHat i = z i - b ∧ zHat i < z i) ∧
        (∀ θ : ℝ, 0 < θ → θ < zMin →
          ∀ i : Fin m, jumpReLU θ (∑ r : Fin d, W i r * dictMul W z r) = z i))) := by
  have hker_coord : ∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (h : Fin m → ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      (∀ r : Fin d, dictMul W h r = 0) →
      ∀ i : Fin m, (1 + μ) * |h i| ≤ μ * ∑ j : Fin m, |h j| := by
    intro m d W μ h _ hunit hcoh hker i
    have hdot : ∑ j : Fin m, gramEntry W i j * h j = 0 := by
      have h1 : ∑ r : Fin d, W i r * dictMul W h r = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hker r, mul_zero]
      have hswap : ∑ r : Fin d, W i r * dictMul W h r = ∑ j : Fin m, gramEntry W i j * h j := by
        dsimp only [dictMul, gramEntry]
        calc ∑ r : Fin d, W i r * ∑ j : Fin m, h j * W j r
            = ∑ r : Fin d, ∑ j : Fin m, W i r * (h j * W j r) :=
                Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          _ = ∑ j : Fin m, ∑ r : Fin d, (W i r * W j r) * h j := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ j : Fin m, (∑ r : Fin d, W i r * W j r) * h j :=
                Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
      linarith
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => gramEntry W i j * h j) (Finset.mem_univ i)
    dsimp only at hsplit
    rw [hunit i, one_mul, hdot] at hsplit
    have hhi : h i = -(∑ j ∈ Finset.univ.erase i, gramEntry W i j * h j) := by linarith
    have habs : |h i| ≤ μ * ∑ j ∈ Finset.univ.erase i, |h j| := by
      rw [hhi, abs_neg]
      calc |∑ j ∈ Finset.univ.erase i, gramEntry W i j * h j|
          ≤ ∑ j ∈ Finset.univ.erase i, |gramEntry W i j * h j| := Finset.abs_sum_le_sum_abs ..
        _ = ∑ j ∈ Finset.univ.erase i, |gramEntry W i j| * |h j| :=
            Finset.sum_congr rfl fun _ _ => abs_mul ..
        _ ≤ ∑ j ∈ Finset.univ.erase i, μ * |h j| :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_right (hcoh i j (Ne.symm (Finset.ne_of_mem_erase hj))) (abs_nonneg _)
        _ = μ * ∑ j ∈ Finset.univ.erase i, |h j| := (Finset.mul_sum ..).symm
    have htot := Finset.add_sum_erase Finset.univ (fun j => |h j|) (Finset.mem_univ i)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro m d W μ h hμ hunit hcoh hker hne S
    have hpos : 0 < ∑ j : Fin m, |h j| := by
      have hex : ∃ i : Fin m, h i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      rcases hex with ⟨i0, hi0⟩
      exact lt_of_lt_of_le (abs_pos.mpr hi0)
        (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i0))
    have hsum_eq : ∑ i ∈ S, |h i| = ∑ j : Fin m, |h j| := by
      have : S = Finset.univ.filter (fun i : Fin m => h i ≠ 0) := rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => h i ≠ 0) (fun i => |h i|)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬h i ≠ 0), |h i| = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_filter.mp hi).2; push_neg at this; simp [this]
      linarith
    have hle : (1 + μ) * ∑ i ∈ S, |h i| ≤ (S.card : ℝ) * (μ * ∑ j : Fin m, |h j|) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ S, (1 + μ) * |h i|
          ≤ ∑ _i ∈ S, μ * ∑ j : Fin m, |h j| :=
            Finset.sum_le_sum fun i _ => hker_coord m d W μ h hμ hunit hcoh hker i
        _ = (S.card : ℝ) * (μ * ∑ j : Fin m, |h j|) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq] at hle
    nlinarith
  · intro m d W μ z z' hμ hunit hcoh S hcond hfeq hne
    let h : Fin m → ℝ := fun i => z' i - z i
    have hker : ∀ r : Fin d, dictMul W h r = 0 := fun r => by
      dsimp only [dictMul, h]
      have : ∑ i : Fin m, (z' i - z i) * W i r =
          (∑ i : Fin m, z' i * W i r) - (∑ i : Fin m, z i * W i r) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hf := hfeq r
      dsimp only [dictMul] at hf
      linarith
    have hne_h : h ≠ 0 := fun h0 => hne (funext fun i => by
      have := congrFun h0 i; dsimp only [h] at this; exact sub_eq_zero.mp this)
    have hnorm_pos : 0 < ∑ j : Fin m, |h j| := by
      have hex : ∃ i : Fin m, h i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hne_h (funext hall)
      rcases hex with ⟨i0, hi0⟩
      exact lt_of_lt_of_le (abs_pos.mpr hi0)
        (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i0))
    have hS_bound : (1 + μ) * ∑ i ∈ S, |h i| ≤ (S.card : ℝ) * μ * ∑ j : Fin m, |h j| := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ S, (1 + μ) * |h i|
          ≤ ∑ _i ∈ S, μ * ∑ j : Fin m, |h j| :=
            Finset.sum_le_sum fun i _ => hker_coord m d W μ h hμ hunit hcoh hker i
        _ = (S.card : ℝ) * μ * ∑ j : Fin m, |h j| := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsplit_z : ∑ i : Fin m, |z' i| - ∑ i : Fin m, |z i| =
        (∑ i ∈ S, (|z' i| - |z i|)) + ∑ i ∈ Sᶜ, (|z' i| - |z i|) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl S]
    have hS_lb : -(∑ i ∈ S, |h i|) ≤ ∑ i ∈ S, (|z' i| - |z i|) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := abs_sub_abs_le_abs_sub (z i) (z' i)
      rw [abs_sub_comm] at this
      dsimp only [h]; linarith
    have hSc_eq : ∑ i ∈ Sᶜ, (|z' i| - |z i|) = ∑ i ∈ Sᶜ, |h i| :=
      Finset.sum_congr rfl fun i hi => by
        have hzi : z i = 0 := by
          have := (Finset.mem_compl.mp hi); simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
          push_neg at this; exact this
        simp [h, hzi]
    have htot_h : ∑ i ∈ S, |h i| + ∑ i ∈ Sᶜ, |h i| = ∑ j : Fin m, |h j| :=
      Finset.sum_add_sum_compl S (fun i => |h i|)
    have hgap : (1 + μ) * (∑ i : Fin m, |z' i| - ∑ i : Fin m, |z i|) ≥
        (1 - (2 * (S.card : ℝ) - 1) * μ) * ∑ j : Fin m, |h j| := by
      have hdiff_lb : ∑ j : Fin m, |h j| - 2 * ∑ i ∈ S, |h i| ≤
          ∑ i : Fin m, |z' i| - ∑ i : Fin m, |z i| := by linarith
      nlinarith
    have hpos_rhs : 0 < (1 - (2 * (S.card : ℝ) - 1) * μ) * ∑ j : Fin m, |h j| :=
      mul_pos (by linarith) hnorm_pos
    nlinarith
  · intro m d W μ z b zMin zMax hμ hzMax hb hunit hcoh hz S zHat hzMin
    have hcorr : ∀ i : Fin m,
        ∑ r : Fin d, W i r * dictMul W z r = z i + ∑ j ∈ S.erase i, gramEntry W i j * z j := by
      intro i
      have hswap : ∑ r : Fin d, W i r * dictMul W z r = ∑ j : Fin m, gramEntry W i j * z j := by
        dsimp only [dictMul, gramEntry]
        calc ∑ r : Fin d, W i r * ∑ j : Fin m, z j * W j r
            = ∑ r : Fin d, ∑ j : Fin m, W i r * (z j * W j r) :=
                Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          _ = ∑ j : Fin m, (∑ r : Fin d, W i r * W j r) * z j := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hswap]
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => gramEntry W i j * z j) (Finset.mem_univ i)
      dsimp only at hsplit
      rw [hunit i, one_mul] at hsplit
      have herase : ∑ j ∈ Finset.univ.erase i, gramEntry W i j * z j =
          ∑ j ∈ S.erase i, gramEntry W i j * z j := by
        symm
        refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ S)) fun j hj hjn => ?_
        have hjne : j ≠ i := Finset.ne_of_mem_erase hj
        have hzj : z j = 0 := by
          have : j ∉ S := fun hs => hjn (Finset.mem_erase.mpr ⟨hjne, hs⟩)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
          push_neg at this; exact this
        rw [hzj, mul_zero]
      linarith
    have hint_bound : ∀ i : Fin m,
        |∑ j ∈ S.erase i, gramEntry W i j * z j| ≤ ((S.erase i).card : ℝ) * μ * zMax := by
      intro i
      calc |∑ j ∈ S.erase i, gramEntry W i j * z j|
          ≤ ∑ j ∈ S.erase i, |gramEntry W i j * z j| := Finset.abs_sum_le_sum_abs ..
        _ = ∑ j ∈ S.erase i, |gramEntry W i j| * |z j| := Finset.sum_congr rfl fun _ _ => abs_mul ..
        _ ≤ ∑ _j ∈ S.erase i, μ * zMax :=
            Finset.sum_le_sum fun j hj =>
              mul_le_mul (hcoh i j (Ne.symm (Finset.ne_of_mem_erase hj)))
                (by rw [abs_of_nonneg (hz j).1]; exact (hz j).2)
                (abs_nonneg _) hμ
        _ = ((S.erase i).card : ℝ) * μ * zMax := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro hth i hi
      dsimp only [zHat]
      rw [hcorr i]
      have hzi : z i = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; push_neg at hi; exact hi
      have hcard : ((S.erase i).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_erase_le
      have hle : ∑ j ∈ S.erase i, gramEntry W i j * z j ≤ b := by
        have h1 := le_trans (le_abs_self _) (hint_bound i)
        have h2 : ((S.erase i).card : ℝ) * μ * zMax ≤ (S.card : ℝ) * μ * zMax := by
          nlinarith [mul_nonneg hμ hzMax]
        linarith
      rw [hzi, zero_add]; exact max_eq_left (by linarith)
    · intro hSpos hgap i hi
      dsimp only [zHat]
      rw [hcorr i]
      have hcard : ((S.erase i).card : ℝ) = (S.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hi, Nat.cast_sub hSpos, Nat.cast_one]
      have hbi := hint_bound i; rw [hcard] at hbi
      have harg_pos : 0 < z i + (∑ j ∈ S.erase i, gramEntry W i j * z j) - b := by
        linarith [(abs_le.mp hbi).1, hzMin i hi]
      refine ⟨by simp [relu, max_eq_right harg_pos.le, harg_pos], ?_⟩
      simp only [relu, max_eq_right harg_pos.le]
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp hbi).1], by linarith [(abs_le.mp hbi).2]⟩
    · intro hμ0 hb0 hbz
      have hint0 : ∀ i : Fin m, ∑ j ∈ S.erase i, gramEntry W i j * z j = 0 := fun i => by
        have h := hint_bound i; rw [hμ0] at h; norm_num at h; exact h
      refine ⟨?_, ?_⟩
      · intro i hi
        dsimp only [zHat]
        rw [hcorr i, hint0 i, add_zero]
        have hpos : 0 < z i - b := by linarith [hzMin i hi]
        exact ⟨by simp [relu, max_eq_right hpos.le], by simp [relu, max_eq_right hpos.le]; linarith⟩
      · intro θ hθ0 hθz i
        unfold jumpReLU
        rw [hcorr i, hint0 i, add_zero]
        by_cases hi : i ∈ S
        · simp [lt_of_lt_of_le hθz (hzMin i hi)]
        · have hzi : z i = 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; push_neg at hi; exact hi
          simp [hzi, not_lt.mpr hθ0.le]

/-! ### Part 3: Exact LEACE Oblique Concept Erasure & Linear Residual-Stream Mediation -/

def covXX {n d : ℕ} (X : Fin n → Fin d → ℝ) (r s : Fin d) : ℝ :=
  (∑ t : Fin n, X t r * X t s) / (n : ℝ)

def covXy {n d : ℕ} (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (r : Fin d) : ℝ :=
  (∑ t : Fin n, y t * X t r) / (n : ℝ)

def rank1Erase {d : ℕ} (c v x : Fin d → ℝ) (r : Fin d) : ℝ :=
  x r - (∑ s : Fin d, v s * x s) * c r

def avgDistSq {n d : ℕ} (X : Fin n → Fin d → ℝ) (c v : Fin d → ℝ) : ℝ :=
  (∑ t : Fin n, ∑ r : Fin d, (rank1Erase c v (X t) r - X t r) ^ 2) / (n : ℝ)

/-- **Theorem 3 (`A-10`)**: Exact Rank-1 LEACE Theorem (Belrose et al. 2023) — handles even
singular PSD covariance `Σ_XX` (`n < d` overparameterized residual streams!) — plus linear
guardedness (MSE probe optimality) and exact linear residual-stream DLA / activation patching. -/
theorem leace_oblique_concept_erasure_and_linear_mediation :
    -- (1) Exact rank-1 LEACE erasure iff, idempotence, Pythagorean optimality & linear guardedness
    (∀ (n d : ℕ) (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (u : Fin d → ℝ),
      let c := covXy X y
      c ≠ 0 →
      (∀ r : Fin d, ∑ s : Fin d, covXX X r s * u s = c r) →
      let α := ∑ r : Fin d, u r * c r
      let vStar := fun r : Fin d => u r / α
      0 < α ∧
      (∀ v : Fin d → ℝ,
        (∀ r : Fin d, covXy (fun t => rank1Erase c v (X t)) y r = 0) ↔
          ∑ r : Fin d, v r * c r = 1) ∧
      (∀ v : Fin d → ℝ, ∑ r : Fin d, v r * c r = 1 →
        ∀ x : Fin d → ℝ, rank1Erase c v (rank1Erase c v x) = rank1Erase c v x) ∧
      (∀ v : Fin d → ℝ, ∑ r : Fin d, v r * c r = 1 →
        avgDistSq X c v = avgDistSq X c vStar +
          (∑ r : Fin d, (c r) ^ 2) *
            ((∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2) / (n : ℝ)) ∧
        avgDistSq X c vStar ≤ avgDistSq X c v ∧
        (avgDistSq X c v = avgDistSq X c vStar ↔
          ∀ r : Fin d, ∑ s : Fin d, covXX X r s * (v s - vStar s) = 0)) ∧
      (∀ β : Fin d → ℝ,
        (∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) =
        (∑ t : Fin n, (y t) ^ 2) / (n : ℝ) +
          (∑ t : Fin n, (∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) ∧
        (∑ t : Fin n, (y t) ^ 2) / (n : ℝ) ≤
          (∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ))) ∧
    -- (2) Exact linear residual-stream DLA telescoping & additive subset activation patching
    (∀ (L d : ℕ) (h0 h0' u : Fin d → ℝ) (a m a' m' : Fin L → Fin d → ℝ) (S : Finset (Fin L)),
      let hClean := fun r : Fin d => h0 r + ∑ ℓ : Fin L, (a ℓ r + m ℓ r)
      let hPatch := fun r : Fin d =>
        h0' r + ∑ ℓ : Fin L, ((if ℓ ∈ S then a' ℓ r else a ℓ r) + (if ℓ ∈ S then m' ℓ r else m ℓ r))
      (∑ r : Fin d, u r * (hPatch r - hClean r)) =
        (∑ r : Fin d, u r * (h0' r - h0 r)) +
        ∑ ℓ ∈ S, ((∑ r : Fin d, u r * (a' ℓ r - a ℓ r)) + (∑ r : Fin d, u r * (m' ℓ r - m ℓ r)))) := by
  constructor
  · intro n d hn X y u c hc hSig α vStar
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hquad_cov : ∀ w : Fin d → ℝ,
        ∑ r : Fin d, w r * (∑ s : Fin d, covXX X r s * w s) =
        (∑ t : Fin n, (∑ r : Fin d, w r * X t r) ^ 2) / (n : ℝ) := by
      intro w
      calc ∑ r : Fin d, w r * ∑ s : Fin d, covXX X r s * w s
          = ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin n, (w r * X t r) * (w s * X t s) / (n : ℝ) :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                dsimp only [covXX]
                rw [show w r * ((∑ t : Fin n, X t r * X t s) / (n : ℝ) * w s) =
                    (∑ t : Fin n, (w r * X t r) * (w s * X t s)) / (n : ℝ) by
                  have hnum : w r * (∑ t : Fin n, X t r * X t s) * w s =
                      ∑ t : Fin n, (w r * X t r) * (w s * X t s) := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                  rw [← hnum]; ring]
                rw [Finset.sum_div]
        _ = (∑ t : Fin n, (∑ r : Fin d, w r * X t r) ^ 2) / (n : ℝ) := by
              rw [Finset.sum_div]
              have hswap :
                  ∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin n, (w r * X t r) * (w s * X t s) / (n : ℝ) =
                  ∑ t : Fin n, ∑ r : Fin d, ∑ s : Fin d, (w r * X t r) * (w s * X t s) / (n : ℝ) := by
                calc _ = ∑ r : Fin d, ∑ t : Fin n, ∑ s : Fin d,
                        (w r * X t r) * (w s * X t s) / (n : ℝ) :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
              rw [hswap]
              exact Finset.sum_congr rfl fun t _ => by
                rw [sq, Finset.sum_mul_sum, Finset.sum_div]
                exact Finset.sum_congr rfl fun _ _ => (Finset.sum_div ..).symm
    have hα_eq : α = (∑ t : Fin n, (∑ r : Fin d, u r * X t r) ^ 2) / (n : ℝ) := by
      have : α = ∑ r : Fin d, u r * ∑ s : Fin d, covXX X r s * u s :=
        Finset.sum_congr rfl fun r _ => by rw [hSig r]
      rw [this, hquad_cov]
    have hα_pos : 0 < α := by
      have hnn : 0 ≤ α := by
        rw [hα_eq]; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn_pos.le
      refine lt_of_le_of_ne hnn ?_
      intro h0
      have hsum0 : ∑ t : Fin n, (∑ r : Fin d, u r * X t r) ^ 2 = 0 := by
        have := (div_eq_zero_iff.mp (hα_eq.symm.trans h0.symm))
        rcases this with h | h
        · exact h
        · exact absurd h hn_pos.ne'
      have ht0 : ∀ t : Fin n, ∑ r : Fin d, u r * X t r = 0 := fun t =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 t (Finset.mem_univ t))
      apply hc; ext r
      rw [← hSig r]
      dsimp only [covXX]
      have : ∑ s : Fin d, (∑ t : Fin n, X t r * X t s) / (n : ℝ) * u s =
          (∑ t : Fin n, X t r * ∑ s : Fin d, u s * X t s) / (n : ℝ) := by
        calc _ = (∑ s : Fin d, ∑ t : Fin n, X t r * (u s * X t s)) / (n : ℝ) := by
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun s _ => by
                rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ t : Fin n, X t r * ∑ s : Fin d, u s * X t s) / (n : ℝ) := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      rw [this]; simp [ht0]
    have hc_sq_pos : 0 < ∑ r : Fin d, (c r) ^ 2 := by
      have hex : ∃ r : Fin d, c r ≠ 0 := by
        by_contra hall; push_neg at hall; exact hc (funext hall)
      rcases hex with ⟨r0, hr0⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hr0)
        (Finset.single_le_sum (fun r _ => sq_nonneg (c r)) (Finset.mem_univ r0))
    have hcov_erase : ∀ (v : Fin d → ℝ) (r : Fin d),
        covXy (fun t => rank1Erase c v (X t)) y r = c r * (1 - ∑ s : Fin d, v s * c s) := by
      intro v r
      dsimp only [covXy, rank1Erase, c]
      calc (∑ t : Fin n, y t * (X t r - (∑ s : Fin d, v s * X t s) * covXy X y r)) / (n : ℝ)
          = (∑ t : Fin n, y t * X t r) / (n : ℝ) -
            covXy X y r * ((∑ t : Fin n, y t * ∑ s : Fin d, v s * X t s) / (n : ℝ)) := by
              have : ∑ t : Fin n, y t * (X t r - (∑ s : Fin d, v s * X t s) * covXy X y r) =
                  (∑ t : Fin n, y t * X t r) -
                  covXy X y r * (∑ t : Fin n, y t * ∑ s : Fin d, v s * X t s) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun _ _ => by ring
              rw [this, sub_div, mul_div_assoc]
        _ = covXy X y r * (1 - ∑ s : Fin d, v s * covXy X y s) := by
              have hswap : (∑ t : Fin n, y t * ∑ s : Fin d, v s * X t s) / (n : ℝ) =
                  ∑ s : Fin d, v s * covXy X y s := by
                calc _ = (∑ t : Fin n, ∑ s : Fin d, v s * (y t * X t s)) / (n : ℝ) := by
                      congr 1; exact Finset.sum_congr rfl fun _ _ => by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = (∑ s : Fin d, v s * ∑ t : Fin n, y t * X t s) / (n : ℝ) := by
                      congr 1; rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
                  _ = ∑ s : Fin d, v s * ((∑ t : Fin n, y t * X t s) / (n : ℝ)) := by
                      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_assoc ..
              rw [hswap]; dsimp only [covXy]; ring
    have hdist_eq : ∀ v : Fin d → ℝ,
        avgDistSq X c v = (∑ r : Fin d, (c r) ^ 2) *
          ((∑ t : Fin n, (∑ s : Fin d, v s * X t s) ^ 2) / (n : ℝ)) := by
      intro v
      unfold avgDistSq rank1Erase
      calc (∑ t : Fin n, ∑ r : Fin d, (X t r - (∑ s : Fin d, v s * X t s) * c r - X t r) ^ 2) / (n : ℝ)
          = (∑ t : Fin n, (∑ s : Fin d, v s * X t s) ^ 2 * (∑ r : Fin d, (c r) ^ 2)) / (n : ℝ) := by
              congr 1; refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ r : Fin d, (c r) ^ 2) * ((∑ t : Fin n, (∑ s : Fin d, v s * X t s) ^ 2) / (n : ℝ)) := by
              rw [← Finset.sum_mul]; ring
    have hvStar_dot : ∑ r : Fin d, vStar r * c r = 1 := by
      dsimp only [vStar]
      rw [show ∑ r : Fin d, u r / α * c r = (∑ r : Fin d, u r * c r) / α by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring]
      exact div_self hα_pos.ne'
    have hSig_vStar : ∀ r : Fin d, ∑ s : Fin d, covXX X r s * vStar s = c r / α := fun r => by
      dsimp only [vStar]
      rw [show ∑ s : Fin d, covXX X r s * (u s / α) = (∑ s : Fin d, covXX X r s * u s) / α by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, hSig r]
    refine ⟨hα_pos, ?_, ?_, ?_, ?_⟩
    · intro v
      constructor
      · intro h0
        have hex : ∃ r : Fin d, c r ≠ 0 := by
          by_contra hall; push_neg at hall; exact hc (funext hall)
        rcases hex with ⟨r0, hr0⟩
        have := (hcov_erase v r0).symm.trans (h0 r0)
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hr0
        · linarith
      · intro hv r; rw [hcov_erase v r, hv, sub_self, mul_zero]
    · intro v hv x; ext r
      dsimp only [rank1Erase]
      have hdot : ∑ s : Fin d, v s * (x s - (∑ k : Fin d, v k * x k) * c s) = 0 := by
        have : ∑ s : Fin d, v s * (x s - (∑ k : Fin d, v k * x k) * c s) =
            (∑ s : Fin d, v s * x s) - (∑ k : Fin d, v k * x k) * (∑ s : Fin d, v s * c s) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hv]; ring
      rw [hdot, zero_mul, sub_zero]
    · intro v hv
      have hcross : ∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) *
          (∑ s : Fin d, vStar s * X t s) = 0 := by
        have h1 : (∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) *
            (∑ s : Fin d, vStar s * X t s)) / (n : ℝ) =
            ∑ r : Fin d, (v r - vStar r) * ∑ s : Fin d, covXX X r s * vStar s := by
          calc _ = (∑ t : Fin n, ∑ r : Fin d, ∑ s : Fin d,
                  (v r - vStar r) * (X t r * X t s) * vStar s) / (n : ℝ) := by
                congr 1; refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_mul_sum]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ = (∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin n,
                  (v r - vStar r) * (X t r * X t s) * vStar s) / (n : ℝ) := by
                congr 1
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin d, (v r - vStar r) * ∑ s : Fin d, covXX X r s * vStar s := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_div, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                dsimp only [covXX]
                have hnum : (v r - vStar r) * (∑ t : Fin n, X t r * X t s) * vStar s =
                    ∑ t : Fin n, (v r - vStar r) * (X t r * X t s) * vStar s := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                calc (∑ t : Fin n, (v r - vStar r) * (X t r * X t s) * vStar s) / (n : ℝ)
                    = ((v r - vStar r) * (∑ t : Fin n, X t r * X t s) * vStar s) / (n : ℝ) := by rw [← hnum]
                  _ = (v r - vStar r) * ((∑ t : Fin n, X t r * X t s) / (n : ℝ) * vStar s) := by ring
        have h2 : ∑ r : Fin d, (v r - vStar r) * ∑ s : Fin d, covXX X r s * vStar s = 0 := by
          simp only [hSig_vStar]
          rw [show ∑ r : Fin d, (v r - vStar r) * (c r / α) =
              ((∑ r : Fin d, v r * c r) - (∑ r : Fin d, vStar r * c r)) / α by
            rw [← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by ring]
          rw [hv, hvStar_dot, sub_self, zero_div]
        have := h1.trans h2
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h hn_pos.ne'
      have hpyth_t : ∑ t : Fin n, (∑ r : Fin d, v r * X t r) ^ 2 =
          ∑ t : Fin n, (∑ r : Fin d, vStar r * X t r) ^ 2 +
          ∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2 := by
        have hrew : ∀ t : Fin n,
            (∑ r : Fin d, v r * X t r) =
            (∑ r : Fin d, vStar r * X t r) + (∑ r : Fin d, (v r - vStar r) * X t r) := fun t => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        calc ∑ t : Fin n, (∑ r : Fin d, v r * X t r) ^ 2
            = ∑ t : Fin n, ((∑ r : Fin d, vStar r * X t r) ^ 2 +
                (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2 +
                2 * ((∑ r : Fin d, (v r - vStar r) * X t r) * (∑ s : Fin d, vStar s * X t s))) :=
              Finset.sum_congr rfl fun t _ => by rw [hrew t]; ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]; ring
      have hpyth : avgDistSq X c v = avgDistSq X c vStar +
          (∑ r : Fin d, (c r) ^ 2) *
            ((∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2) / (n : ℝ)) := by
        rw [hdist_eq v, hdist_eq vStar, hpyth_t, add_div, mul_add]
      have hgap_nn : 0 ≤ (∑ r : Fin d, (c r) ^ 2) *
          ((∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2) / (n : ℝ)) :=
        mul_nonneg hc_sq_pos.le (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn_pos.le)
      refine ⟨hpyth, by linarith, ?_⟩
      constructor
      · intro heq
        have hq0 : (∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2) / (n : ℝ) = 0 := by
          have : (∑ r : Fin d, (c r) ^ 2) *
              ((∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2) / (n : ℝ)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hc_sq_pos.ne'
        have hsum0 : ∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2 = 0 :=
          (div_eq_zero_iff.mp hq0).resolve_right hn_pos.ne'
        have ht0 : ∀ t : Fin n, ∑ s : Fin d, (v s - vStar s) * X t s = 0 := fun t =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 t (Finset.mem_univ t))
        intro r
        dsimp only [covXX]
        have : ∑ s : Fin d, (∑ t : Fin n, X t r * X t s) / (n : ℝ) * (v s - vStar s) =
            (∑ t : Fin n, X t r * ∑ s : Fin d, (v s - vStar s) * X t s) / (n : ℝ) := by
          calc _ = (∑ s : Fin d, ∑ t : Fin n, X t r * ((v s - vStar s) * X t s)) / (n : ℝ) := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun s _ => by
                  rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ => by ring
            _ = (∑ t : Fin n, X t r * ∑ s : Fin d, (v s - vStar s) * X t s) / (n : ℝ) := by
                congr 1; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
        rw [this]; simp [ht0]
      · intro h0
        have hq := hquad_cov (fun r => v r - vStar r)
        have : ∑ r : Fin d, (v r - vStar r) * ∑ s : Fin d, covXX X r s * (v s - vStar s) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [h0 r, mul_zero]
        rw [this] at hq
        rw [hpyth, ← hq, mul_zero, add_zero]
    · intro β
      have hcross_y : ∑ t : Fin n, y t * (∑ r : Fin d, β r * rank1Erase c vStar (X t) r) = 0 := by
        have h1 : (∑ t : Fin n, y t * ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) / (n : ℝ) =
            ∑ r : Fin d, β r * covXy (fun t => rank1Erase c vStar (X t)) y r := by
          calc _ = (∑ t : Fin n, ∑ r : Fin d, β r * (y t * rank1Erase c vStar (X t) r)) / (n : ℝ) := by
                congr 1; exact Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = (∑ r : Fin d, β r * ∑ t : Fin n, y t * rank1Erase c vStar (X t) r) / (n : ℝ) := by
                congr 1; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
            _ = ∑ r : Fin d, β r * ((∑ t : Fin n, y t * rank1Erase c vStar (X t) r) / (n : ℝ)) := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_assoc ..
        have h2 : ∑ r : Fin d, β r * covXy (fun t => rank1Erase c vStar (X t)) y r = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hcov_erase vStar r, hvStar_dot, sub_self, mul_zero, mul_zero]
        exact (div_eq_zero_iff.mp (h1.trans h2)).resolve_right hn_pos.ne'
      have hmse : (∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) =
          (∑ t : Fin n, (y t) ^ 2) / (n : ℝ) +
          (∑ t : Fin n, (∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) := by
        have hsum : ∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2 =
            (∑ t : Fin n, (y t) ^ 2) +
            (∑ t : Fin n, (∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) -
            2 * ∑ t : Fin n, y t * (∑ r : Fin d, β r * rank1Erase c vStar (X t) r) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum, hcross_y, mul_zero, sub_zero, add_div]
      exact ⟨hmse, by linarith [hmse, div_nonneg (Finset.sum_nonneg fun t _ => sq_nonneg (∑ r : Fin d, β r * rank1Erase c vStar (X t) r)) hn_pos.le]⟩
  · intro L d h0 h0' u a m a' m' S hClean hPatch
    dsimp only [hClean, hPatch]
    have hdiff_r : ∀ r : Fin d,
        (h0' r + ∑ ℓ : Fin L, ((if ℓ ∈ S then a' ℓ r else a ℓ r) + (if ℓ ∈ S then m' ℓ r else m ℓ r))) -
        (h0 r + ∑ ℓ : Fin L, (a ℓ r + m ℓ r)) =
        (h0' r - h0 r) + ∑ ℓ ∈ S, ((a' ℓ r - a ℓ r) + (m' ℓ r - m ℓ r)) := fun r => by
      have hsub : (∑ ℓ : Fin L, ((if ℓ ∈ S then a' ℓ r else a ℓ r) + (if ℓ ∈ S then m' ℓ r else m ℓ r))) -
          (∑ ℓ : Fin L, (a ℓ r + m ℓ r)) =
          ∑ ℓ ∈ S, ((a' ℓ r - a ℓ r) + (m' ℓ r - m ℓ r)) := by
        rw [← Finset.sum_sub_distrib,
          show (∑ ℓ ∈ S, ((a' ℓ r - a ℓ r) + (m' ℓ r - m ℓ r))) =
            ∑ ℓ : Fin L, if ℓ ∈ S then ((a' ℓ r - a ℓ r) + (m' ℓ r - m ℓ r)) else 0 by
            rw [← Finset.sum_filter]; congr 1; ext ℓ; simp]
        exact Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> ring
      linarith
    rw [Finset.sum_congr rfl fun r _ => by rw [hdiff_r r, mul_add], Finset.sum_add_distrib]
    congr 1
    calc ∑ r : Fin d, u r * ∑ ℓ ∈ S, ((a' ℓ r - a ℓ r) + (m' ℓ r - m ℓ r))
        = ∑ r : Fin d, ∑ ℓ ∈ S, (u r * (a' ℓ r - a ℓ r) + u r * (m' ℓ r - m ℓ r)) :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ ℓ ∈ S, ∑ r : Fin d, (u r * (a' ℓ r - a ℓ r) + u r * (m' ℓ r - m ℓ r)) :=
            Finset.sum_comm
      _ = ∑ ℓ ∈ S, ((∑ r : Fin d, u r * (a' ℓ r - a ℓ r)) + (∑ r : Fin d, u r * (m' ℓ r - m ℓ r))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib

/-! ### Part 4: Concrete Witnesses (`A44`) -/

/-- **Theorem 4 (`A-10` Witnesses)**:
- Mercedes-Benz `m = 3, d = 2`: exact tight frame `C = (3/2) I₂`, Welch equality `μ = 1/2`,
  `0` 1-sparse loss, and Bernoulli crossover `p = 1/4` (`15/128 < 1/4`) vs. `p = 1/2` (`9/16 > 1/2`).
- Basis Pursuit boundary on Mercedes-Benz (`μ = 1/2`): `s = 1` unique recovery vs. `s = 2` strict
  failure (`z = (1, 1, 0)` beaten by `z' = (0, 0, -1)`, `‖z'‖₁ = 1 < 2`).
- Correlated `2×2` LEACE witness: `P*` (`v* = (1, 0)`) and naive `P_⊥` (`v_⊥ = (1/2, 1/2)`) both
  erase `y`, yet LEACE strictly beats naive orthogonal erasure (`2 < 5/2`). -/
theorem mech_interp_a44_witness :
    -- (1) Mercedes-Benz ETF: exact Welch equality, 1-sparse zero loss, Bernoulli phase crossover
    ((∀ i j : Fin 3, i ≠ j → |gramEntry wMB i j| = 1 / 2) ∧
     (∀ r s : Fin 2, frameEntry wMB r s = if r = s then 3 / 2 else 0) ∧
     (∀ k : Fin 3, superposLoss wMB (fun i => if i = k then (1 : ℝ) else 0) = 0) ∧
     superposRiskMB (1 / 4) = 15 / 128 ∧ superposRiskMB (1 / 4) < orthRiskMB (1 / 4) ∧
     superposRiskMB (1 / 2) = 9 / 16 ∧ orthRiskMB (1 / 2) < superposRiskMB (1 / 2)) ∧
    -- (2) Basis Pursuit s = 1 exactness vs s = 2 strict failure on Mercedes-Benz
    ((∀ z' : Fin 3 → ℝ,
        (∀ r : Fin 2, dictMul wMB z' r = dictMul wMB ![1, 0, 0] r) →
        z' ≠ ![1, 0, 0] →
        (1 : ℝ) < ∑ i : Fin 3, |z' i|) ∧
     ((∀ r : Fin 2, dictMul wMB ![0, 0, -1] r = dictMul wMB ![1, 1, 0] r) ∧
      (∑ i : Fin 3, |(![0, 0, -1] : Fin 3 → ℝ) i|) = 1 ∧
      (∑ i : Fin 3, |(![1, 1, 0] : Fin 3 → ℝ) i|) = 2)) ∧
    -- (3) Correlated 2×2 LEACE strictly beats naive orthogonal erasure (2 < 5/2)
    (let X : Fin 4 → Fin 2 → ℝ := ![![1, 2], ![-1, -2], ![1, 0], ![-1, 0]]
     let y : Fin 4 → ℝ := ![1, -1, 1, -1]
     let c : Fin 2 → ℝ := ![1, 1]
     let vStar : Fin 2 → ℝ := ![1, 0]
     let vOrth : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     (∀ r : Fin 2, covXy X y r = c r) ∧
     (∀ r : Fin 2, covXy (fun t => rank1Erase c vStar (X t)) y r = 0) ∧
     (∀ r : Fin 2, covXy (fun t => rank1Erase c vOrth (X t)) y r = 0) ∧
     avgDistSq X c vStar = 2 ∧
     avgDistSq X c vOrth = 5 / 2) := by
  have h1 := welch_bound_and_superposition_phase
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i j hij => by rw [wMB_gram, if_neg hij]; norm_num, wMB_frame, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact h1.2.2.1 3 2 wMB k 1 (fun i => by rw [wMB_gram]; simp)
        (fun i j hij => by rw [wMB_gram, if_neg hij]; norm_num) (by norm_num)
    · rw [h1.2.2.2.2.1 (1 / 4)]; norm_num
    · rw [h1.2.2.2.2.1 (1 / 4), h1.2.2.2.2.2.1 (1 / 4)]; norm_num
    · rw [h1.2.2.2.2.1 (1 / 2)]; norm_num
    · rw [h1.2.2.2.2.1 (1 / 2), h1.2.2.2.2.2.1 (1 / 2)]; norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro z' hfeq hne
      have hbp := mutual_coherence_exact_l1_and_sae_recovery.2.1 3 2 wMB (1 / 2) ![1, 0, 0] z'
        (by norm_num) (fun i => by rw [wMB_gram]; simp)
        (fun i j hij => by rw [wMB_gram, if_neg hij]; norm_num)
        (by
          have hS : (Finset.univ.filter fun i : Fin 3 => (![1, 0, 0] : Fin 3 → ℝ) i ≠ 0) = {0} := by
            ext i; fin_cases i <;> simp
          rw [hS]; norm_num)
        hfeq hne
      have hz1 : ∑ i : Fin 3, |(![1, 0, 0] : Fin 3 → ℝ) i| = 1 := by
        simp [Fin.sum_univ_three]
      linarith
    · intro r; fin_cases r <;> simp [dictMul, wMB, Fin.sum_univ_three] <;> ring
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]; norm_num
  · dsimp only
    let X : Fin 4 → Fin 2 → ℝ := ![![1, 2], ![-1, -2], ![1, 0], ![-1, 0]]
    let y : Fin 4 → ℝ := ![1, -1, 1, -1]
    let c : Fin 2 → ℝ := ![1, 1]
    let vStar : Fin 2 → ℝ := ![1, 0]
    let vOrth : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [covXy, Fin.sum_univ_four] <;> norm_num
    · intro r; fin_cases r <;> simp [covXy, rank1Erase, Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
    · intro r; fin_cases r <;> simp [covXy, rank1Erase, Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
    · simp [avgDistSq, rank1Erase, Fin.sum_univ_four, Fin.sum_univ_two]; norm_num
    · simp [avgDistSq, rank1Erase, Fin.sum_univ_four, Fin.sum_univ_two]; norm_num

end

end TheoryLab.NNSubRiemannian.A44
