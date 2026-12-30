import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M08MultiEpochAndICLMetaGD
import TheoryLab.Support.RademacherMatrixConc

/-!
# M29 (`M-5` | `M06 × M08 × Support.RademacherMatrixConc`):
# Finite-Sample Meta-GD Discovery of In-Context Linear Regression

Advances `FRAMEWORK.md` **`M-5`** (*"open: proving gradient descent discovers the circuit from
finite samples"*) for 1-layer linear self-attention `f_P(X, y, x_q) = ⟨P (S_n(X) w), x_q⟩`
(`S_n(X) = (1/n) ∑_{i=1}^n x_i x_iᵀ = empQuadMat (fun _ => 1) X`) on uniform Rademacher
tasks and prompts `(w, X, x_q) ∈ {±1}^d × ({±1}^d)^n × {±1}^d`:

1. `icl_pop_risk_exact`:
   Exact population risk identity for ALL `d ≥ 1, n ≥ 1` and ANY matrix `P`:
   `iclPopRisk d n P = (1/2) * (α_n * ‖P - α_n⁻¹ I_d‖_F² + d (d - 1) / (n + d - 1))`,
   with `α_n = (n + d - 1) / n`, plus `iclPopRisk d n 0 = d / 2`.
2. `hasDerivAt_iclEmpMetaLoss_entry` & `icl_emp_gd_frob_contraction`:
   Exact entrywise gradient `∇_P L̂(P) = P Ĝ - B̂` of the finite-task empirical meta-loss
   `L̂(P) = (1/(2K)) ∑_k ‖P (S_n w_k) - w_k‖₂²`, and exact multi-step Frobenius contraction
   `‖P_T - P̂*‖_F² ≤ (1 - η μ)^{2T} ‖P₀ - P̂*‖_F²` for ANY symmetric `μ I_d ⪯ Ĝ ⪯ L I_d`
   (`0 < η ≤ 1 / L`) and `P̂* Ĝ = B̂` (reusing `M08.frobNormSq_mul_orth_right/diagonal`).
3. `emp_meta_spectral_and_inv_bound`:
   Whenever `‖S_n - I_d‖_op ≤ ε` and `‖Ŵ - I_d‖_op ≤ ε` (`0 ≤ ε < 1`), proves
   `(1 - ε)³ I_d ⪯ S_n Ŵ S_n ⪯ (1 + ε)³ I_d`, invertibility `S_n⁻¹ S_n = I_d`,
   `S_n⁻¹ (S_n Ŵ S_n) = Ŵ S_n`, and `‖S_n⁻¹ - I_d‖_op ≤ ε / (1 - ε)`.
4. `icl_finite_sample_meta_gd_pac` & `icl_meta_gd_strictly_beats_zero_pac`:
   Discharging `S_n` and `Ŵ` concentration from scratch via
   `RademacherMatrixConc.sample_quad_matrix_opNorm_tail` on the shared-prompt `K`-task
   Rademacher ensemble `(X, W_data)`, proves with failure probability at most
   `2 * 9^d * exp(-n ε² / 16384) + 2 * 9^d * exp(-K ε² / 16384)` that `T` steps of empirical
   meta-GD from `P₀ = 0` track `P* = α_n⁻¹ I_d` and strictly beat zero attention
   (`iclPopRisk d n P_T < d / 4 < d / 2 = iclPopRisk d n 0` at `ε = 1/8, n ≥ 10 d, T ≥ 6`).
5. `m29_icl_finite_sample_witness`:
   Exact `d = 2, n = 2` population optimum (`1/3 < 1/2 < 1`) and non-diagonal `2×2` empirical
   perturbation check (`S_n = [[1, 1/4], [1/4, 1]]`, `Ŵ = [[1, -1/8], [-1/8, 1]]`).

**Transparent scope note**: In `icl_finite_sample_meta_gd_pac`, the `K` training tasks share
one sampled prompt design `X` (`S_n = empQuadMat 1 X`) while drawing `K` i.i.d. tasks
`w_k ~ Unif{±1}^d`, so `P̂* = S_n⁻¹` (not `α_n⁻¹ I_d`), and the population bound accounts for
the exact `O(d / n)` gap `‖S_n⁻¹ - α_n⁻¹ I_d‖_F`. `icl_emp_gd_frob_contraction` itself holds
for arbitrary empirical `(Ĝ, B̂)` (including fresh-prompt-per-task ensembles).
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian.A51
open TheoryLab.Support

namespace TheoryLab.NNSubRiemannian.M29

/-! ### Part 1: Rademacher Orthogonality & Exact Population Risk -/

private lemma bExp_sgnB_mul_sgnB {d : ℕ} (a b : Fin d) :
    bExp (fun x : Fin d → Bool => sgnB (x a) * sgnB (x b)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp only [if_true, sgnB_mul_self]
    exact bExp_const 1
  · simp only [h, if_false]
    have hw : (fun x : Fin d → Bool => sgnB (x a) * sgnB (x b)) = walsh ({a, b} : Finset (Fin d)) := by
      funext x; rw [walsh, Finset.prod_pair h]
    rw [hw, bExp_walsh]
    exact if_neg (Finset.insert_ne_empty a {b})

private lemma bExp_dot_sq {d : ℕ} (v : Fin d → ℝ) :
    bExp (fun x : Fin d → Bool => (∑ j : Fin d, v j * sgnB (x j)) ^ 2) = ∑ j : Fin d, v j ^ 2 := by
  have hexp : (fun x : Fin d → Bool => (∑ j : Fin d, v j * sgnB (x j)) ^ 2) =
      fun x => ∑ a : Fin d, ∑ b : Fin d, (v a * v b) * (sgnB (x a) * sgnB (x b)) := by
    funext x; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hexp, bExp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bExp_sum]
  calc ∑ b : Fin d, bExp (fun x => (v a * v b) * (sgnB (x a) * sgnB (x b)))
      = ∑ b : Fin d, (v a * v b) * bExp (fun x => sgnB (x a) * sgnB (x b)) :=
          Finset.sum_congr rfl fun b _ => bExp_smul _ _
    _ = ∑ b : Fin d, (v a * v b) * (if a = b then 1 else 0) :=
          Finset.sum_congr rfl fun b _ => by rw [bExp_sgnB_mul_sgnB]
    _ = v a ^ 2 := by simp [sq]

private lemma bExp_mulVec_sq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    bExp (fun w : Fin d → Bool => ∑ j : Fin d, (A.mulVec (fun k => sgnB (w k)) j) ^ 2) =
      frobNormSq A := by
  rw [bExp_sum, frobNormSq_eq_sum]; simp_rw [← sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (fun w : Fin d → Bool => (A.mulVec (fun k => sgnB (w k)) j) ^ 2) =
      fun w => (∑ k : Fin d, A j k * sgnB (w k)) ^ 2 := by
    funext w; rfl
  rw [h, bExp_dot_sq]

/-- Exact uniform expectation of a single-index function over `Fin n → Fin d → Bool`. -/
private lemma avg_samples_single {d n : ℕ} (i : Fin n) (f : (Fin d → Bool) → ℝ) :
    (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool, f (X i) = bExp f := by
  let e := Equiv.piSplitAt i (fun _ : Fin n => Fin d → Bool)
  have hsum : ∑ X : Fin n → Fin d → Bool, f (X i) =
      (Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) : ℝ) * ∑ x : Fin d → Bool, f x := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [show ∀ (x : Fin d → Bool) (rest : ∀ l : {l : Fin n // l ≠ i}, Fin d → Bool),
        f (e.symm (x, rest) i) = f x from fun x rest => by simp [e]]
    calc ∑ x : Fin d → Bool, ∑ _rest : ∀ l : {l : Fin n // l ≠ i}, Fin d → Bool, f x
        = ∑ x : Fin d → Bool, (Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) : ℝ) * f x :=
            Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [← Finset.mul_sum]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by intro h; subst h; exact Fin.elim0 i)
  have hcard : (Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) : ℝ) = ((2 : ℝ) ^ d) ^ (n - 1) := by
    have hc : Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) = (2 ^ d) ^ (n - 1) := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]
      rw [Fintype.card_subtype_compl, Fintype.card_fin,
        show Fintype.card {l : Fin n // l = i} = 1 from
          Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩,
        Fintype.card_fin]
    exact_mod_cast hc
  rw [hsum, hcard, bExp]
  have hpow : ((2 : ℝ) ^ d) ^ n = ((2 : ℝ) ^ d) ^ (n - 1) * (2 : ℝ) ^ d := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [hpow]
  field_simp [hpos.ne', (pow_pos hpos (n - 1)).ne']

/-- Exact uniform expectation of a product of two distinct-index functions on `Fin n → Fin d → Bool`. -/
private lemma avg_samples_pair_ne {d n : ℕ} {i l : Fin n} (hil : i ≠ l)
    (f g : (Fin d → Bool) → ℝ) :
    (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool, f (X i) * g (X l) = bExp f * bExp g := by
  let e1 := Equiv.piSplitAt i (fun _ : Fin n => Fin d → Bool)
  let l' : {m : Fin n // m ≠ i} := ⟨l, hil.symm⟩
  let e2 := Equiv.piSplitAt l' (fun _ : {m : Fin n // m ≠ i} => Fin d → Bool)
  have hsum : ∑ X : Fin n → Fin d → Bool, f (X i) * g (X l) =
      (Fintype.card (∀ m : {m : {m : Fin n // m ≠ i} // m ≠ l'}, Fin d → Bool) : ℝ) *
        (∑ x : Fin d → Bool, f x) * (∑ y : Fin d → Bool, g y) := by
    rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type]
    have hstep1 : ∀ x : Fin d → Bool,
        ∑ rest : ∀ m : {m : Fin n // m ≠ i}, Fin d → Bool,
          f (e1.symm (x, rest) i) * g (e1.symm (x, rest) l) =
        f x * ((Fintype.card (∀ m : {m : {m : Fin n // m ≠ i} // m ≠ l'}, Fin d → Bool) : ℝ) *
          ∑ y : Fin d → Bool, g y) := fun x => by
      simp_rw [show ∀ rest, e1.symm (x, rest) i = x from fun rest => by simp [e1],
        show ∀ rest, e1.symm (x, rest) l = rest l' from fun rest => by
          simp [e1, Equiv.piSplitAt, hil.symm, l']]
      rw [← Finset.mul_sum]; congr 1
      rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
      simp_rw [show ∀ (y : Fin d → Bool) (r2), e2.symm (y, r2) l' = y from fun y r2 => by simp [e2]]
      calc ∑ y : Fin d → Bool, ∑ _r2 : ∀ m : {m : {m : Fin n // m ≠ i} // m ≠ l'}, Fin d → Bool, g y
          = ∑ y : Fin d → Bool,
              (Fintype.card (∀ m : {m : {m : Fin n // m ≠ i} // m ≠ l'}, Fin d → Bool) : ℝ) * g y :=
              Finset.sum_congr rfl fun y _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = _ := by rw [← Finset.mul_sum]
    simp_rw [hstep1, ← Finset.sum_mul]; ring
  have hn2 : 2 ≤ n := by
    have : (Finset.univ : Finset (Fin n)).card ≥ 2 := by
      have hsub : ({i, l} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      calc 2 = ({i, l} : Finset (Fin n)).card := (Finset.card_pair hil).symm
        _ ≤ _ := Finset.card_le_card hsub
    simpa using this
  have hcard : (Fintype.card (∀ m : {m : {m : Fin n // m ≠ i} // m ≠ l'}, Fin d → Bool) : ℝ) =
      ((2 : ℝ) ^ d) ^ (n - 2) := by
    have hsub1 : Fintype.card {m : Fin n // m ≠ i} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin,
        show Fintype.card {m : Fin n // m = i} = 1 from
          Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩]
    have hc : Fintype.card (∀ m : {m : {m : Fin n // m ≠ i} // m ≠ l'}, Fin d → Bool) =
        (2 ^ d) ^ (n - 2) := by
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
      rw [Fintype.card_subtype_compl,
        show Fintype.card {m : {m : Fin n // m ≠ i} // m = l'} = 1 from
          Fintype.card_eq_one_iff.mpr ⟨⟨l', rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩,
        hsub1, show n - 1 - 1 = n - 2 by omega]
    exact_mod_cast hc
  rw [hsum, hcard, bExp, bExp]
  have hpow : ((2 : ℝ) ^ d) ^ n = ((2 : ℝ) ^ d) ^ (n - 2) * (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [mul_assoc, ← sq, ← pow_add, show n - 2 + 2 = n by omega]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [hpow]
  field_simp [hpos.ne', (pow_pos hpos (n - 2)).ne']

/-- Exact first moment `𝔼_X[S_n(X)] = I_d` (`n ≥ 1`). -/
lemma avg_empQuadMat_one_eq_id {d n : ℕ} (hn : 1 ≤ n) (a b : Fin d) :
    (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool, empQuadMat (fun _ => 1) X a b =
      (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
  simp only [empQuadMat, one_mul]
  calc (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
          (n : ℝ)⁻¹ * ∑ i : Fin n, sgnB (X i a) * sgnB (X i b)
      = (n : ℝ)⁻¹ * ∑ i : Fin n,
          (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool, sgnB (X i a) * sgnB (X i b) := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum, mul_left_comm]
    _ = (n : ℝ)⁻¹ * ∑ _i : Fin n, (if a = b then (1 : ℝ) else 0) :=
          congrArg _ (Finset.sum_congr rfl fun i _ => by
            rw [avg_samples_single i (fun x => sgnB (x a) * sgnB (x b)), bExp_sgnB_mul_sgnB])
    _ = (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Matrix.one_apply, inv_mul_cancel_left₀ (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne')]

/-- Exact second moment `𝔼_X[S_n(X)²] = ((n + d - 1) / n) I_d` (`n ≥ 1`). -/
lemma avg_empQuadMat_sq_eq {d n : ℕ} (hn : 1 ≤ n) (a b : Fin d) :
    (((2 : ℝ) ^ d) ^ n)⁻¹ *
      ∑ X : Fin n → Fin d → Bool, (empQuadMat (fun _ => 1) X * empQuadMat (fun _ => 1) X) a b =
      (((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : ∀ X : Fin n → Fin d → Bool,
      (empQuadMat (fun _ => 1) X * empQuadMat (fun _ => 1) X) a b =
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ l : Fin n, ∑ c : Fin d,
          (sgnB (X i a) * sgnB (X i c)) * (sgnB (X l c) * sgnB (X l b)) := fun X => by
    simp only [Matrix.mul_apply, empQuadMat, one_mul]
    calc ∑ c : Fin d,
            ((n : ℝ)⁻¹ * ∑ i : Fin n, sgnB (X i a) * sgnB (X i c)) *
            ((n : ℝ)⁻¹ * ∑ l : Fin n, sgnB (X l c) * sgnB (X l b))
        = ∑ c : Fin d, ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ l : Fin n,
            (sgnB (X i a) * sgnB (X i c)) * (sgnB (X l c) * sgnB (X l b)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [show ((n : ℝ)⁻¹ * ∑ i, sgnB (X i a) * sgnB (X i c)) *
                ((n : ℝ)⁻¹ * ∑ l, sgnB (X l c) * sgnB (X l b)) =
              ((n : ℝ) ^ 2)⁻¹ * ((∑ i, sgnB (X i a) * sgnB (X i c)) *
                (∑ l, sgnB (X l c) * sgnB (X l b))) by rw [sq, mul_inv]; ring]
            congr 1; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ((n : ℝ) ^ 2)⁻¹ * ∑ c : Fin d, ∑ i : Fin n, ∑ l : Fin n,
            (sgnB (X i a) * sgnB (X i c)) * (sgnB (X l c) * sgnB (X l b)) := by
            rw [← Finset.mul_sum]
      _ = _ := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hexp]
  have hswap : (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ l : Fin n, ∑ c : Fin d,
          (sgnB (X i a) * sgnB (X i c)) * (sgnB (X l c) * sgnB (X l b)) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ l : Fin n, ∑ c : Fin d,
        (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
          (sgnB (X i a) * sgnB (X i c)) * (sgnB (X l c) * sgnB (X l b)) := by
    rw [← Finset.mul_sum, mul_left_comm]; congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ i l : Fin n,
      ∑ c : Fin d, (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
        (sgnB (X i a) * sgnB (X i c)) * (sgnB (X l c) * sgnB (X l b)) =
      (if i = l then (d : ℝ) else 1) * (if a = b then (1 : ℝ) else 0) := fun i l => by
    by_cases hil : i = l
    · subst hil; simp only [if_true]
      calc ∑ c : Fin d, (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
              (sgnB (X i a) * sgnB (X i c)) * (sgnB (X i c) * sgnB (X i b))
          = ∑ c : Fin d, (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
              sgnB (X i a) * sgnB (X i b) :=
              Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun X _ => by
                rw [mul_assoc, ← mul_assoc (sgnB (X i c)), sgnB_mul_self, one_mul])
        _ = ∑ _c : Fin d, (if a = b then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun c _ => by
                rw [avg_samples_single i (fun x => sgnB (x a) * sgnB (x b)), bExp_sgnB_mul_sgnB]
        _ = (d : ℝ) * (if a = b then 1 else 0) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · simp only [hil, if_false, one_mul]
      calc ∑ c : Fin d, (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
              (sgnB (X i a) * sgnB (X i c)) * (sgnB (X l c) * sgnB (X l b))
          = ∑ c : Fin d, (if a = c then (1 : ℝ) else 0) * (if c = b then 1 else 0) :=
              Finset.sum_congr rfl fun c _ => by
                rw [avg_samples_pair_ne hil (fun x => sgnB (x a) * sgnB (x c))
                  (fun y => sgnB (y c) * sgnB (y b)), bExp_sgnB_mul_sgnB, bExp_sgnB_mul_sgnB]
        _ = if a = b then 1 else 0 := by simp
  simp_rw [hterm, ← Finset.sum_mul]
  have hcount : ∑ i : Fin n, ∑ l : Fin n, (if i = l then (d : ℝ) else 1) =
      (n : ℝ) * ((n : ℝ) + (d : ℝ) - 1) := by
    have hin : ∀ i : Fin n, ∑ l : Fin n, (if i = l then (d : ℝ) else 1) = (d : ℝ) + ((n : ℝ) - 1) := by
      intro i
      rw [show (fun l : Fin n => if i = l then (d : ℝ) else 1) =
          fun l => 1 + (if i = l then (d : ℝ) - 1 else 0) by funext l; split_ifs <;> ring,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      simp; ring
    simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hcount, Matrix.one_apply]
  field_simp [hn_pos.ne']

/-- Exact population risk of 1-layer linear self-attention `f_P(X, y, x_q) = ⟨P (S_n(X) w), x_q⟩`
over uniform independent `(X, w, x_q) ∈ ({±1}^d)^n × {±1}^d × {±1}^d`. -/
noncomputable def iclPopRisk (d n : ℕ) (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ((((2 : ℝ) ^ d) ^ n)⁻¹ *
    ∑ X : Fin n → Fin d → Bool,
      bExp (fun w : Fin d → Bool =>
        bExp (fun xq : Fin d → Bool =>
          (dotProduct (P.mulVec ((empQuadMat (fun _ => 1) X).mulVec (fun j => sgnB (w j))))
              (fun j => sgnB (xq j)) -
            dotProduct (fun j => sgnB (w j)) (fun j => sgnB (xq j))) ^ 2)))

/-- **M29 Theorem 1 (`icl_pop_risk_exact`)**:
For ALL `d ≥ 1`, `n ≥ 1`, and ANY attention matrix `P`, the exact population risk is
`(1/2) * (α_n * ‖P - α_n⁻¹ I_d‖_F² + d (d - 1) / (n + d - 1))` where `α_n = (n + d - 1) / n`,
with exact unique minimizer `P* = α_n⁻¹ I_d` and zero-attention baseline `iclPopRisk d n 0 = d / 2`. -/
theorem icl_pop_risk_exact {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    iclPopRisk d n P =
      (2 : ℝ)⁻¹ * (α * frobNormSq (P - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) ∧
    iclPopRisk d n 0 = (d : ℝ) / 2 := by
  intro α
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) + (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hred : ∀ X : Fin n → Fin d → Bool,
      bExp (fun w : Fin d → Bool =>
        bExp (fun xq : Fin d → Bool =>
          (dotProduct (P.mulVec ((empQuadMat (fun _ => 1) X).mulVec (fun j => sgnB (w j))))
              (fun j => sgnB (xq j)) -
            dotProduct (fun j => sgnB (w j)) (fun j => sgnB (xq j))) ^ 2)) =
      frobNormSq (P * empQuadMat (fun _ => 1) X - 1) := fun X => by
    have hin : ∀ w : Fin d → Bool,
        bExp (fun xq : Fin d → Bool =>
          (dotProduct (P.mulVec ((empQuadMat (fun _ => 1) X).mulVec (fun j => sgnB (w j))))
              (fun j => sgnB (xq j)) -
            dotProduct (fun j => sgnB (w j)) (fun j => sgnB (xq j))) ^ 2) =
        ∑ j : Fin d, ((P * empQuadMat (fun _ => 1) X - 1).mulVec (fun k => sgnB (w k)) j) ^ 2 := fun w => by
      have hdot : (fun xq : Fin d → Bool =>
          (dotProduct (P.mulVec ((empQuadMat (fun _ => 1) X).mulVec (fun j => sgnB (w j))))
              (fun j => sgnB (xq j)) -
            dotProduct (fun j => sgnB (w j)) (fun j => sgnB (xq j))) ^ 2) =
          fun xq => (∑ j : Fin d,
            ((P * empQuadMat (fun _ => 1) X - 1).mulVec (fun k => sgnB (w k)) j) * sgnB (xq j)) ^ 2 := by
        funext xq; congr 1
        rw [show P.mulVec ((empQuadMat (fun _ => 1) X).mulVec (fun j => sgnB (w j))) =
            (P * empQuadMat (fun _ => 1) X).mulVec (fun j => sgnB (w j)) from
              Matrix.mulVec_mulVec _ _ _]
        simp only [dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib]
      rw [hdot, bExp_dot_sq]
    simp_rw [hin]
    exact bExp_mulVec_sq_sum _
  have hS_symm : ∀ X : Fin n → Fin d → Bool, (empQuadMat (fun _ => 1) X)ᵀ = empQuadMat (fun _ => 1) X := by
    intro X; ext i j; simp only [Matrix.transpose_apply, empQuadMat, one_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have havg_frob : (((2 : ℝ) ^ d) ^ n)⁻¹ *
      ∑ X : Fin n → Fin d → Bool, frobNormSq (P * empQuadMat (fun _ => 1) X - 1) =
      α * frobNormSq P - 2 * P.trace + (d : ℝ) := by
    have hexp : ∀ X : Fin n → Fin d → Bool,
        frobNormSq (P * empQuadMat (fun _ => 1) X - 1) =
          (∑ i : Fin d, ∑ j : Fin d, P i j *
            ∑ k : Fin d, P i k * (empQuadMat (fun _ => 1) X * empQuadMat (fun _ => 1) X) k j) -
          2 * (∑ i : Fin d, ∑ k : Fin d, P i k * empQuadMat (fun _ => 1) X k i) + (d : ℝ) := fun X => by
      set S := empQuadMat (fun _ => 1) X
      have hsymS : ∀ a b : Fin d, S a b = S b a := fun a b => by
        simpa [Matrix.transpose_apply, S] using congrFun (congrFun (hS_symm X) b) a
      have h1 : frobNormSq (P * S) =
          ∑ i : Fin d, ∑ j : Fin d, P i j * ∑ k : Fin d, P i k * (S * S) k j := by
        rw [frobNormSq_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ r : Fin d, (P * S) i r * (P * S) i r
            = ∑ r : Fin d, ∑ j : Fin d, ∑ k : Fin d, P i j * (P i k * (S k r * S r j)) :=
                Finset.sum_congr rfl fun r _ => by
                  simp only [Matrix.mul_apply]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by rw [hsymS j r]; ring
          _ = ∑ j : Fin d, ∑ r : Fin d, ∑ k : Fin d, P i j * (P i k * (S k r * S r j)) :=
                Finset.sum_comm
          _ = ∑ j : Fin d, ∑ k : Fin d, ∑ r : Fin d, P i j * (P i k * (S k r * S r j)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin d, P i j * ∑ k : Fin d, P i k * (S * S) k j :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      change frobNormSq (P * S - 1) = _
      rw [frobNormSq_eq_sum]; simp_rw [← sq]
      calc ∑ i : Fin d, ∑ j : Fin d, (P * S - (1 : Matrix (Fin d) (Fin d) ℝ)) i j ^ 2
          = (∑ i : Fin d, ∑ j : Fin d, (P * S) i j ^ 2) -
            2 * (∑ i : Fin d, ∑ j : Fin d, (P * S) i j * (1 : Matrix (Fin d) (Fin d) ℝ) i j) +
            (∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j ^ 2) := by
              simp_rw [Matrix.sub_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                mul_assoc, ← Finset.mul_sum]
        _ = frobNormSq (P * S) - 2 * (∑ i : Fin d, ∑ k : Fin d, P i k * S k i) + (d : ℝ) := by
              have hf : ∑ i : Fin d, ∑ j : Fin d, (P * S) i j ^ 2 = frobNormSq (P * S) := by
                rw [frobNormSq_eq_sum]; simp_rw [sq]
              have ht : ∑ i : Fin d, ∑ j : Fin d, (P * S) i j * (1 : Matrix (Fin d) (Fin d) ℝ) i j =
                  ∑ i : Fin d, ∑ k : Fin d, P i k * S k i :=
                Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply, Matrix.mul_apply]
              have hd1 : ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j ^ 2 = (d : ℝ) := by
                simp [Matrix.one_apply]
              rw [hf, ht, hd1]
        _ = (∑ i : Fin d, ∑ j : Fin d, P i j * ∑ k : Fin d, P i k * (S * S) k j) -
            2 * (∑ i : Fin d, ∑ k : Fin d, P i k * S k i) + (d : ℝ) := by rw [h1]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    have ht1 : (((2 : ℝ) ^ d) ^ n)⁻¹ *
        ∑ X : Fin n → Fin d → Bool, ∑ i : Fin d, ∑ j : Fin d, P i j *
          ∑ k : Fin d, P i k * (empQuadMat (fun _ => 1) X * empQuadMat (fun _ => 1) X) k j =
        α * frobNormSq P := by
      have hcomm : (((2 : ℝ) ^ d) ^ n)⁻¹ *
          ∑ X : Fin n → Fin d → Bool, ∑ i : Fin d, ∑ j : Fin d, P i j *
            ∑ k : Fin d, P i k * (empQuadMat (fun _ => 1) X * empQuadMat (fun _ => 1) X) k j =
          ∑ i : Fin d, ∑ j : Fin d, P i j * ∑ k : Fin d, P i k *
            ((((2 : ℝ) ^ d) ^ n)⁻¹ *
              ∑ X : Fin n → Fin d → Bool, (empQuadMat (fun _ => 1) X * empQuadMat (fun _ => 1) X) k j) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, mul_left_comm]; congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, mul_left_comm]
      rw [hcomm]; simp_rw [avg_empQuadMat_sq_eq hn]
      rw [frobNormSq_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        simp [Matrix.one_apply]; ring
    have ht2 : (((2 : ℝ) ^ d) ^ n)⁻¹ *
        ∑ X : Fin n → Fin d → Bool,
          2 * ∑ i : Fin d, ∑ k : Fin d, P i k * empQuadMat (fun _ => 1) X k i =
        2 * P.trace := by
      rw [← Finset.mul_sum, mul_left_comm]; congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ i : Fin d, (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool,
              ∑ k : Fin d, P i k * empQuadMat (fun _ => 1) X k i
          = ∑ i : Fin d, ∑ k : Fin d, P i k *
              ((((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ X : Fin n → Fin d → Bool, empQuadMat (fun _ => 1) X k i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, mul_left_comm]
        _ = ∑ i : Fin d, P i i := by
              simp_rw [avg_empQuadMat_one_eq_id hn]; simp [Matrix.one_apply]
        _ = P.trace := by simp [Matrix.trace]
    have ht3 : (((2 : ℝ) ^ d) ^ n)⁻¹ * ∑ _X : Fin n → Fin d → Bool, (d : ℝ) = (d : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : (Fintype.card (Fin n → Fin d → Bool) : ℝ) = ((2 : ℝ) ^ d) ^ n := by
        simp [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Fintype.card_bool]
      rw [hc, inv_mul_cancel_left₀ (by positivity)]
    rw [ht1, ht2, ht3]
  have hmain : iclPopRisk d n P =
      (2 : ℝ)⁻¹ * (α * frobNormSq (P - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) := by
    unfold iclPopRisk
    simp_rw [hred, havg_frob]
    congr 1
    have hcs : frobNormSq (P - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        frobNormSq P - 2 * α⁻¹ * P.trace + α⁻¹ ^ 2 * (d : ℝ) := by
      rw [frobNormSq_eq_sum]; simp_rw [← sq]
      calc ∑ i : Fin d, ∑ j : Fin d, (P - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j ^ 2
          = (∑ i : Fin d, ∑ j : Fin d, P i j ^ 2) -
            2 * α⁻¹ * (∑ i : Fin d, ∑ j : Fin d, P i j * (1 : Matrix (Fin d) (Fin d) ℝ) i j) +
            α⁻¹ ^ 2 * (∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j ^ 2) := by
              simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_sq,
                Finset.sum_add_distrib, Finset.sum_sub_distrib,
                show ∀ x y : ℝ, 2 * x * (α⁻¹ * y) = (2 * α⁻¹) * (x * y) by intro x y; ring,
                mul_pow, ← Finset.mul_sum]
        _ = frobNormSq P - 2 * α⁻¹ * P.trace + α⁻¹ ^ 2 * (d : ℝ) := by
              have hf : ∑ i : Fin d, ∑ j : Fin d, P i j ^ 2 = frobNormSq P := by
                rw [frobNormSq_eq_sum]; simp_rw [sq]
              have ht : ∑ i : Fin d, ∑ j : Fin d, P i j * (1 : Matrix (Fin d) (Fin d) ℝ) i j = P.trace := by
                simp [Matrix.trace, Matrix.one_apply]
              have hd1 : ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j ^ 2 = (d : ℝ) := by
                simp [Matrix.one_apply]
              rw [hf, ht, hd1]
    rw [hcs]; dsimp [α]
    field_simp [hn_pos.ne', hden_pos.ne']
    ring
  refine ⟨hmain, ?_⟩
  have hzero : iclPopRisk d n 0 = (d : ℝ) / 2 := by
    unfold iclPopRisk
    have h0_in : ∀ (X : Fin n → Fin d → Bool) (w : Fin d → Bool),
        bExp (fun xq : Fin d → Bool =>
          ((dotProduct ((0 : Matrix (Fin d) (Fin d) ℝ).mulVec
              ((empQuadMat (fun _ => 1) X).mulVec (fun j => sgnB (w j))))
              (fun j => sgnB (xq j)) -
            dotProduct (fun j => sgnB (w j)) (fun j => sgnB (xq j))) ^ 2)) = (d : ℝ) := fun X w => by
      simp only [Matrix.zero_mulVec, zero_dotProduct, zero_sub, neg_sq]
      change bExp (fun xq : Fin d → Bool => (∑ j : Fin d, sgnB (w j) * sgnB (xq j)) ^ 2) = (d : ℝ)
      rw [bExp_dot_sq]
      simp [sgnB_sq]
    simp_rw [h0_in, bExp_const]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Fin n → Fin d → Bool) : ℝ) = ((2 : ℝ) ^ d) ^ n := by
      simp [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Fintype.card_bool]
    rw [hc, inv_mul_cancel_left₀ (by positivity)]; ring
  exact hzero

/-! ### Part 2: Finite-Task Empirical Meta-Loss, Exact Gradient & GD Contraction -/

/-- Empirical meta-loss on shared prompt `X` and `K` finite training tasks `W_data`:
`L̂(P) = (1/(2K)) ∑_{k=1}^K ‖P (S_n(X) w_k) - w_k‖₂²`. -/
noncomputable def iclEmpMetaLoss {d n K : ℕ}
    (X : Fin n → Fin d → Bool) (W_data : Fin K → Fin d → Bool)
    (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let S := empQuadMat (fun _ => 1) X
  (2 * (K : ℝ))⁻¹ * ∑ k : Fin K, ∑ j : Fin d,
    ((P.mulVec (S.mulVec (fun r => sgnB (W_data k r)))) j - sgnB (W_data k j)) ^ 2

/-- Exact empirical meta-gradient `∇_P L̂(P) = P (S_n Ŵ S_n) - Ŵ S_n`. -/
noncomputable def iclEmpMetaGrad {d n K : ℕ}
    (X : Fin n → Fin d → Bool) (W_data : Fin K → Fin d → Bool)
    (P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let S := empQuadMat (fun _ => 1) X
  let Wh := empQuadMat (fun _ => 1) W_data
  P * (S * Wh * S) - Wh * S

/-- **M29 Theorem 2a (`hasDerivAt_iclEmpMetaLoss_entry`)**:
`iclEmpMetaGrad` is the exact entrywise partial derivative `∂_{P_{a,b}} iclEmpMetaLoss`. -/
theorem hasDerivAt_iclEmpMetaLoss_entry {d n K : ℕ}
    (X : Fin n → Fin d → Bool) (W_data : Fin K → Fin d → Bool)
    (P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclEmpMetaLoss X W_data (Matrix.updateRow P a (Function.update (P a) b t)))
      (iclEmpMetaGrad X W_data P a b) (P a b) := by
  set S := empQuadMat (fun _ => 1) X
  set Wh := empQuadMat (fun _ => 1) W_data
  have hS_symm : ∀ i j, S i j = S j i := fun i j => by
    simp only [S, empQuadMat, one_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  let s : Fin K → Fin d → ℝ := fun k => S.mulVec (fun r => sgnB (W_data k r))
  have hvec : ∀ (k : Fin K) (j : Fin d),
      HasDerivAt
        (fun t : ℝ =>
          (Matrix.updateRow P a (Function.update (P a) b t)).mulVec (s k) j - sgnB (W_data k j))
        (if j = a then s k b else 0) (P a b) := fun k j => by
    by_cases hj : j = a
    · subst hj; simp only [ite_true]
      have hs : HasDerivAt
          (fun t : ℝ => ∑ c : Fin d, Function.update (P j) b t c * s k c)
          (s k b) (P j b) := by
        have ht : ∀ c : Fin d, HasDerivAt
            (fun t : ℝ => Function.update (P j) b t c * s k c)
            (if c = b then s k b else 0) (P j b) := fun c => by
          by_cases hc : c = b
          · subst hc; simp only [Function.update_self, ite_true]
            simpa using (hasDerivAt_id (P j c)).mul_const (s k c)
          · simp only [Function.update_of_ne hc, hc, ite_false]; exact hasDerivAt_const _ _
        convert HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => ht c) using 1
        simp
      have heq : (fun t : ℝ => (Matrix.updateRow P j (Function.update (P j) b t)).mulVec (s k) j -
            sgnB (W_data k j)) =
          fun t => (∑ c : Fin d, Function.update (P j) b t c * s k c) - sgnB (W_data k j) := by
        funext t; simp [Matrix.mulVec, dotProduct, Matrix.updateRow_self]
      rw [heq]; exact hs.sub_const (sgnB (W_data k j))
    · simp only [hj, ite_false]
      have heq : (fun t : ℝ => (Matrix.updateRow P a (Function.update (P a) b t)).mulVec (s k) j -
            sgnB (W_data k j)) =
          fun _ => P.mulVec (s k) j - sgnB (W_data k j) := by
        funext t; simp [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hj]
      rw [heq]; exact hasDerivAt_const _ _
  have hsq : ∀ (k : Fin K) (j : Fin d),
      HasDerivAt
        (fun t : ℝ =>
          ((Matrix.updateRow P a (Function.update (P a) b t)).mulVec (s k) j - sgnB (W_data k j)) ^ 2)
        (if j = a then 2 * (P.mulVec (s k) a - sgnB (W_data k a)) * s k b else 0) (P a b) :=
    fun k j => by
      have h := (hvec k j).pow 2
      have hupd : Matrix.updateRow P a (Function.update (P a) b (P a b)) = P := by
        rw [Function.update_eq_self, Matrix.updateRow_eq_self]
      by_cases hj : j = a
      · subst hj; simpa [hupd, mul_assoc] using h
      · simpa [hj] using h
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hsq k j))).const_mul ((2 * (K : ℝ))⁻¹)
  have hgrad_eq : (2 * (K : ℝ))⁻¹ * ∑ k : Fin K, ∑ j : Fin d,
        (if j = a then 2 * (P.mulVec (s k) a - sgnB (W_data k a)) * s k b else 0) =
      iclEmpMetaGrad X W_data P a b := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hlhs : (2 * (K : ℝ))⁻¹ * ∑ k : Fin K, 2 * (P.mulVec (s k) a - sgnB (W_data k a)) * s k b =
        (K : ℝ)⁻¹ * ∑ k : Fin K, (P.mulVec (s k) a - sgnB (W_data k a)) * s k b := by
      rw [show (2 * (K : ℝ))⁻¹ = (K : ℝ)⁻¹ * (2 : ℝ)⁻¹ by rw [mul_inv, mul_comm], mul_assoc]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs]
    have hSWS : ∀ c : Fin d, (S * Wh * S) c b = (K : ℝ)⁻¹ * ∑ k : Fin K, s k c * s k b := fun c => by
      simp only [Matrix.mul_apply, Wh, empQuadMat, one_mul, s, Matrix.mulVec, dotProduct]
      calc ∑ t : Fin d, (∑ r : Fin d, S c r * ((K : ℝ)⁻¹ *
              ∑ k : Fin K, sgnB (W_data k r) * sgnB (W_data k t))) * S t b
          = (K : ℝ)⁻¹ * ∑ k : Fin K,
              (∑ r : Fin d, S c r * sgnB (W_data k r)) *
              (∑ t : Fin d, S b t * sgnB (W_data k t)) := by
              calc _ = ∑ t : Fin d, ∑ r : Fin d, ∑ k : Fin K,
                      (K : ℝ)⁻¹ * ((S c r * sgnB (W_data k r)) * (S b t * sgnB (W_data k t))) := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun k _ => by rw [hS_symm t b]; ring
                _ = ∑ k : Fin K, ∑ r : Fin d, ∑ t : Fin d,
                      (K : ℝ)⁻¹ * ((S c r * sgnB (W_data k r)) * (S b t * sgnB (W_data k t))) := by
                    rw [Finset.sum_comm]
                    trans ∑ r : Fin d, ∑ k : Fin K, ∑ t : Fin d,
                        (K : ℝ)⁻¹ * ((S c r * sgnB (W_data k r)) * (S b t * sgnB (W_data k t)))
                    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    · exact Finset.sum_comm
                _ = _ := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
        _ = _ := rfl
    have hWS : (Wh * S) a b = (K : ℝ)⁻¹ * ∑ k : Fin K, sgnB (W_data k a) * s k b := by
      simp only [Matrix.mul_apply, Wh, empQuadMat, one_mul, s, Matrix.mulVec, dotProduct]
      calc ∑ t : Fin d, ((K : ℝ)⁻¹ * ∑ k : Fin K, sgnB (W_data k a) * sgnB (W_data k t)) * S t b
          = ∑ t : Fin d, ∑ k : Fin K, (K : ℝ)⁻¹ * (sgnB (W_data k a) * (S b t * sgnB (W_data k t))) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by rw [hS_symm t b]; ring
        _ = ∑ k : Fin K, ∑ t : Fin d, (K : ℝ)⁻¹ * (sgnB (W_data k a) * (S b t * sgnB (W_data k t))) :=
            Finset.sum_comm
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hPSWS : (P * (S * Wh * S)) a b = (K : ℝ)⁻¹ * ∑ k : Fin K, P.mulVec (s k) a * s k b := by
      simp only [Matrix.mul_apply, hSWS, Matrix.mulVec, dotProduct]
      calc ∑ c : Fin d, P a c * ((K : ℝ)⁻¹ * ∑ k : Fin K, s k c * s k b)
          = ∑ c : Fin d, ∑ k : Fin K, (K : ℝ)⁻¹ * ((P a c * s k c) * s k b) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin K, ∑ c : Fin d, (K : ℝ)⁻¹ * ((P a c * s k c) * s k b) := Finset.sum_comm
        _ = _ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [iclEmpMetaGrad, Matrix.sub_apply]
    change (K : ℝ)⁻¹ * ∑ k : Fin K, (P.mulVec (s k) a - sgnB (W_data k a)) * s k b =
      (P * (S * Wh * S)) a b - (Wh * S) a b
    rw [hPSWS, hWS, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  rw [← hgrad_eq]
  exact hsum

/-- `T`-step empirical meta-GD trajectory `P_{t+1} = P_t - η (P_t Ĝ - B̂)`. -/
noncomputable def iclEmpGDTraj {d n K : ℕ}
    (X : Fin n → Fin d → Bool) (W_data : Fin K → Fin d → Bool)
    (η : ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => P₀
  | t + 1 => iclEmpGDTraj X W_data η P₀ t -
      η • iclEmpMetaGrad X W_data (iclEmpGDTraj X W_data η P₀ t)

/-- **M29 Theorem 2b (`icl_emp_gd_frob_contraction`)**:
For ANY symmetric `G : Matrix (Fin d) (Fin d) ℝ` with `μ ‖v‖² ≤ vᵀ G v ≤ L ‖v‖²`
(`0 < μ ≤ L`), ANY `B, P_star` satisfying `P_star * G = B`, ANY `0 < η ≤ 1 / L`, and ANY `t : ℕ`,
full-batch GD `P_{k+1} = P_k - η (P_k G - B)` contracts geometrically in Frobenius norm:
`frobNormSq (P_t - P_star) ≤ (1 - η * μ) ^ (2 * t) * frobNormSq (P₀ - P_star)`. -/
theorem icl_emp_gd_frob_contraction {d : ℕ}
    (G B P₀ P_star : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsHermitian)
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hquad : ∀ v : Fin d → ℝ,
      μ * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v (G.mulVec v) ∧
      dotProduct v (G.mulVec v) ≤ L * ∑ j : Fin d, v j ^ 2)
    (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (hPstar : P_star * G = B) :
    let P : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec P₀ fun _ Pk => Pk - η • (Pk * G - B)
    ∀ t : ℕ, frobNormSq (P t - P_star) ≤ (1 - η * μ) ^ (2 * t) * frobNormSq (P₀ - P_star) := by
  intro P
  set U : Matrix (Fin d) (Fin d) ℝ := hG.eigenvectorUnitary.val
  set lam : Fin d → ℝ := hG.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop
  have hU2 : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.prop
  have hspec : G = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change G = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  have heig : ∀ j : Fin d, μ ≤ lam j ∧ lam j ≤ L := fun j => by
    let v : Fin d → ℝ := fun i => U i j
    have hv_norm : ∑ i : Fin d, v i ^ 2 = 1 := by
      have h1 := congrFun (congrFun hU1 j) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq, v] using h1
    have hGv : G.mulVec v = fun i => lam j * v i := by
      have hv_eq : v = U.mulVec (Pi.single j 1) := by
        funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, v]
      rw [hspec, hv_eq, Matrix.mulVec_mulVec,
        show (U * Matrix.diagonal lam * Uᵀ) * U = U * Matrix.diagonal lam * (Uᵀ * U) by
          simp only [Matrix.mul_assoc],
        hU1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      have hd : (Matrix.diagonal lam).mulVec (Pi.single j (1 : ℝ)) = lam j • Pi.single j 1 := by
        funext k; by_cases h : k = j <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, h]
      rw [hd, Matrix.mulVec_smul]; funext i; simp [Pi.smul_apply, smul_eq_mul, v]
    have hq := hquad v
    rw [hv_norm, mul_one, mul_one, hGv] at hq
    have hdp : dotProduct v (fun i => lam j * v i) = lam j := by
      calc dotProduct v (fun i => lam j * v i)
          = lam j * ∑ i : Fin d, v i ^ 2 := by
            unfold dotProduct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = lam j := by rw [hv_norm, mul_one]
    rwa [hdp] at hq
  have h1_sub_eq : (1 : Matrix (Fin d) (Fin d) ℝ) - η • G =
      U * Matrix.diagonal (fun j => 1 - η * lam j) * Uᵀ := by
    have hd : Matrix.diagonal (fun j : Fin d => 1 - η * lam j) =
        (1 : Matrix (Fin d) (Fin d) ℝ) - η • Matrix.diagonal lam := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, Matrix.mul_smul, Matrix.smul_mul,
      hspec]
  have hstep : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      frobNormSq (A * ((1 : Matrix (Fin d) (Fin d) ℝ) - η • G)) ≤
        (1 - η * μ) ^ 2 * frobNormSq A := fun A => by
    have hAU_norm : frobNormSq A = ∑ i : Fin d, ∑ j : Fin d, ((A * U) i j) ^ 2 := by
      rw [← frobNormSq_mul_orth_right A U hU2, frobNormSq_eq_sum]; simp_rw [← sq]
    have hassoc : A * (U * Matrix.diagonal (fun j => 1 - η * lam j) * Uᵀ) =
        (A * U * Matrix.diagonal (fun j => 1 - η * lam j)) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h1_sub_eq, hassoc, frobNormSq_mul_orth_right _ Uᵀ (by simpa using hU1),
      frobNormSq_mul_diagonal, hAU_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
    have hlo : 0 ≤ 1 - η * lam j := by
      have h1 : η * lam j ≤ η * L := mul_le_mul_of_nonneg_left (heig j).2 hη0.le
      have h2 : η * L ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hηL hL_pos.le
        rwa [one_div_mul_cancel hL_pos.ne'] at this
      linarith
    have hhi : 1 - η * lam j ≤ 1 - η * μ := by
      linarith [mul_le_mul_of_nonneg_left (heig j).1 hη0.le]
    have hsq : (1 - η * lam j) ^ 2 ≤ (1 - η * μ) ^ 2 := pow_le_pow_left₀ hlo hhi 2
    nlinarith [sq_nonneg ((A * U) i j)]
  intro t; induction t with
  | zero => simp only [mul_zero, pow_zero, one_mul]; exact le_rfl
  | succ t ih =>
    have hrec : P (t + 1) - P_star = (P t - P_star) * ((1 : Matrix (Fin d) (Fin d) ℝ) - η • G) := by
      change (P t - η • (P t * G - B)) - P_star = _
      rw [← hPstar, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul]
      ext i j; simp; ring
    have hρ_nn : 0 ≤ (1 - η * μ) ^ 2 := sq_nonneg _
    calc frobNormSq (P (t + 1) - P_star)
        ≤ (1 - η * μ) ^ 2 * frobNormSq (P t - P_star) := by rw [hrec]; exact hstep _
      _ ≤ (1 - η * μ) ^ 2 * ((1 - η * μ) ^ (2 * t) * frobNormSq (P₀ - P_star)) :=
          mul_le_mul_of_nonneg_left ih hρ_nn
      _ = (1 - η * μ) ^ (2 * (t + 1)) * frobNormSq (P₀ - P_star) := by
          rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]; ring

/-! ### Part 3: Spectral Perturbation, Inverse Bound & End-to-End PAC Discovery -/

private lemma vec_cs_sq {d : ℕ} (u v : Fin d → ℝ) :
    (dotProduct u v) ^ 2 ≤ (∑ j : Fin d, u j ^ 2) * (∑ j : Fin d, v j ^ 2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- **M29 Theorem 3 (`emp_meta_spectral_and_inv_bound`)**:
If symmetric matrices `S` and `Wh` satisfy `‖S - I‖_op ≤ ε` and `‖Wh - I‖_op ≤ ε` (`0 ≤ ε < 1`),
then:
1. `S` is invertible (`IsUnit S.det`, `S⁻¹ * S = 1`, `S * S⁻¹ = 1`);
2. `G = S * Wh * S` is Hermitian and satisfies `(1 - ε)³ ‖v‖² ≤ vᵀ G v ≤ (1 + ε)³ ‖v‖²` for all `v`;
3. `P_star = S⁻¹` solves `S⁻¹ * (S * Wh * S) = Wh * S`;
4. `frobNormSq S⁻¹ ≤ d / (1 - ε)²` and `frobNormSq (S⁻¹ - 1) ≤ d * (ε / (1 - ε))²`. -/
theorem emp_meta_spectral_and_inv_bound {d : ℕ}
    (S Wh : Matrix (Fin d) (Fin d) ℝ)
    (hS_sym : S.IsHermitian) (hW_sym : Wh.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((S - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2)
    (hW_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((Wh - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2) :
    IsUnit S.det ∧
    S⁻¹ * S = 1 ∧
    (S * Wh * S).IsHermitian ∧
    (∀ v : Fin d → ℝ,
      (1 - ε) ^ 3 * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (1 + ε) ^ 3 * ∑ j : Fin d, v j ^ 2) ∧
    S⁻¹ * (S * Wh * S) = Wh * S ∧
    frobNormSq S⁻¹ ≤ (d : ℝ) / (1 - ε) ^ 2 ∧
    frobNormSq (S⁻¹ - 1) ≤ (d : ℝ) * (ε / (1 - ε)) ^ 2 := by
  have h1mε_pos : 0 < 1 - ε := by linarith
  have htri_lo_hi : ∀ (A : Matrix (Fin d) (Fin d) ℝ),
      (∀ u, ∑ j : Fin d, ((A - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2) →
      ∀ u : Fin d → ℝ,
        (1 - ε) ^ 2 * ∑ j : Fin d, u j ^ 2 ≤ ∑ j : Fin d, (A.mulVec u j) ^ 2 ∧
        ∑ j : Fin d, (A.mulVec u j) ^ 2 ≤ (1 + ε) ^ 2 * ∑ j : Fin d, u j ^ 2 ∧
        (1 - ε) * ∑ j : Fin d, u j ^ 2 ≤ dotProduct u (A.mulVec u) ∧
        dotProduct u (A.mulVec u) ≤ (1 + ε) * ∑ j : Fin d, u j ^ 2 := fun A hAb u => by
    set n2 := ∑ j : Fin d, u j ^ 2
    set e2 := ∑ j : Fin d, ((A - 1).mulVec u j) ^ 2
    have hn2_nn : 0 ≤ n2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he2_nn : 0 ≤ e2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs := vec_cs_sq u ((A - 1).mulVec u)
    have hdp_abs : |dotProduct u ((A - 1).mulVec u)| ≤ ε * n2 := by
      have : (dotProduct u ((A - 1).mulVec u)) ^ 2 ≤ (ε * n2) ^ 2 := by
        calc _ ≤ n2 * e2 := hcs
          _ ≤ n2 * (ε ^ 2 * n2) := mul_le_mul_of_nonneg_left (hAb u) hn2_nn
          _ = (ε * n2) ^ 2 := by ring
      nlinarith [sq_abs (dotProduct u ((A - 1).mulVec u)),
        abs_nonneg (dotProduct u ((A - 1).mulVec u)), mul_nonneg hε0 hn2_nn]
    have hdp_eq : dotProduct u (A.mulVec u) = n2 + dotProduct u ((A - 1).mulVec u) := by
      simp only [n2, dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, mul_sub,
        Finset.sum_sub_distrib, sq]; ring
    have hq_lo : (1 - ε) * n2 ≤ dotProduct u (A.mulVec u) := by
      have := (abs_le.mp hdp_abs).1; linarith
    have hq_hi : dotProduct u (A.mulVec u) ≤ (1 + ε) * n2 := by
      have := (abs_le.mp hdp_abs).2; linarith
    have hnorm_eq : ∑ j : Fin d, (A.mulVec u j) ^ 2 =
        n2 + 2 * dotProduct u ((A - 1).mulVec u) + e2 := by
      calc ∑ j : Fin d, (A.mulVec u j) ^ 2
          = ∑ j : Fin d, (u j + (A - 1).mulVec u j) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by simp [Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = _ := by
              simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; rfl
    have hA_lo : (1 - ε) ^ 2 * n2 ≤ ∑ j : Fin d, (A.mulVec u j) ^ 2 := by
      have : Real.sqrt e2 ≤ ε * Real.sqrt n2 := by
        calc Real.sqrt e2 ≤ Real.sqrt (ε ^ 2 * n2) := Real.sqrt_le_sqrt (hAb u)
          _ = ε * Real.sqrt n2 := by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
      have h1 : (dotProduct u ((A - 1).mulVec u)) ≥ -(Real.sqrt n2 * Real.sqrt e2) := by
        have hsq_le : (dotProduct u ((A - 1).mulVec u)) ^ 2 ≤ (Real.sqrt n2 * Real.sqrt e2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn2_nn, Real.sq_sqrt he2_nn]; exact hcs
        nlinarith [mul_nonneg (Real.sqrt_nonneg n2) (Real.sqrt_nonneg e2)]
      have h2 : (Real.sqrt n2 - Real.sqrt e2) ^ 2 ≤ ∑ j : Fin d, (A.mulVec u j) ^ 2 := by
        rw [hnorm_eq, sub_sq, Real.sq_sqrt hn2_nn, Real.sq_sqrt he2_nn]; linarith
      have h3 : (1 - ε) * Real.sqrt n2 ≤ Real.sqrt n2 - Real.sqrt e2 := by linarith
      have h4 : ((1 - ε) * Real.sqrt n2) ^ 2 ≤ (Real.sqrt n2 - Real.sqrt e2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1mε_pos.le (Real.sqrt_nonneg _)) h3 2
      rw [mul_pow, Real.sq_sqrt hn2_nn] at h4
      exact h4.trans h2
    have hA_hi : ∑ j : Fin d, (A.mulVec u j) ^ 2 ≤ (1 + ε) ^ 2 * n2 := by
      have := (abs_le.mp hdp_abs).2; linarith [hAb u]
    exact ⟨hA_lo, hA_hi, hq_lo, hq_hi⟩
  have hS_tri := htri_lo_hi S hS_bd
  have hW_tri := htri_lo_hi Wh hW_bd
  have hS_inj : Function.Injective S.mulVec := fun u v huv => by
    have h0 : S.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hlo := (hS_tri (u - v)).1
    rw [h0] at hlo; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hlo
    have hsum0 : ∑ j : Fin d, (u - v) j ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_pos_of_pos h1mε_pos]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ((u - v) k))).mp hsum0 j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hdet_unit : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hS_inj (by simpa using hMv))
  have hSinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet_unit
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet_unit
  have hS_t : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_sym.eq
  have hW_t : Whᵀ = Wh := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW_sym.eq
  have hG_herm : (S * Wh * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, hS_t, hW_t, Matrix.mul_assoc]
  have hG_quad : ∀ v : Fin d → ℝ,
      (1 - ε) ^ 3 * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (1 + ε) ^ 3 * ∑ j : Fin d, v j ^ 2 := fun v => by
    have hdp_eq : dotProduct v ((S * Wh * S).mulVec v) =
        dotProduct (S.mulVec v) (Wh.mulVec (S.mulVec v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_t]
    rw [hdp_eq]
    have h1 := (hW_tri (S.mulVec v)).2.2.1
    have h2 := (hW_tri (S.mulVec v)).2.2.2
    have hs1 := (hS_tri v).1
    have hs2 := (hS_tri v).2.1
    constructor
    · calc (1 - ε) ^ 3 * ∑ j : Fin d, v j ^ 2
          = (1 - ε) * ((1 - ε) ^ 2 * ∑ j : Fin d, v j ^ 2) := by ring
        _ ≤ (1 - ε) * ∑ j : Fin d, (S.mulVec v j) ^ 2 := mul_le_mul_of_nonneg_left hs1 h1mε_pos.le
        _ ≤ _ := h1
    · calc _ ≤ (1 + ε) * ∑ j : Fin d, (S.mulVec v j) ^ 2 := h2
        _ ≤ (1 + ε) * ((1 + ε) ^ 2 * ∑ j : Fin d, v j ^ 2) :=
            mul_le_mul_of_nonneg_left hs2 (by linarith)
        _ = (1 + ε) ^ 3 * ∑ j : Fin d, v j ^ 2 := by ring
  have hPstar_eq : S⁻¹ * (S * Wh * S) = Wh * S := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSinv_mul, Matrix.one_mul]
  have hinv_norm : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, (S⁻¹.mulVec u j) ^ 2 ≤ ((1 - ε) ^ 2)⁻¹ * ∑ j : Fin d, u j ^ 2 := fun u => by
    have h := (hS_tri (S⁻¹.mulVec u)).1
    rw [Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec] at h
    have hpos : 0 < (1 - ε) ^ 2 := sq_pos_of_pos h1mε_pos
    calc ∑ j : Fin d, (S⁻¹.mulVec u j) ^ 2
        = ((1 - ε) ^ 2)⁻¹ * ((1 - ε) ^ 2 * ∑ j : Fin d, (S⁻¹.mulVec u j) ^ 2) := by
            rw [inv_mul_cancel_left₀ hpos.ne']
      _ ≤ ((1 - ε) ^ 2)⁻¹ * ∑ j : Fin d, u j ^ 2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
  have hfrob_inv : frobNormSq S⁻¹ ≤ (d : ℝ) / (1 - ε) ^ 2 := by
    rw [frobNormSq_eq_sum]; simp_rw [← sq]; rw [Finset.sum_comm]
    calc ∑ k : Fin d, ∑ j : Fin d, (S⁻¹ j k) ^ 2
        = ∑ k : Fin d, ∑ j : Fin d, (S⁻¹.mulVec (Pi.single k 1) j) ^ 2 :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ ≤ ∑ k : Fin d, ((1 - ε) ^ 2)⁻¹ * ∑ j : Fin d, (Pi.single k (1 : ℝ) j) ^ 2 :=
            Finset.sum_le_sum fun k _ => hinv_norm _
      _ = ∑ _k : Fin d, ((1 - ε) ^ 2)⁻¹ :=
            Finset.sum_congr rfl fun k _ => by simp [Pi.single_apply]
      _ = (d : ℝ) / (1 - ε) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  have hfrob_diff : frobNormSq (S⁻¹ - 1) ≤ (d : ℝ) * (ε / (1 - ε)) ^ 2 := by
    have hdiff_eq : S⁻¹ - 1 = -(S - 1) * S⁻¹ := by
      rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, hS_mul_inv]; abel
    rw [frobNormSq_eq_sum]; simp_rw [← sq]; rw [Finset.sum_comm]
    calc ∑ k : Fin d, ∑ j : Fin d, ((S⁻¹ - 1) j k) ^ 2
        = ∑ k : Fin d, ∑ j : Fin d, ((S⁻¹ - 1).mulVec (Pi.single k 1) j) ^ 2 :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ ≤ ∑ k : Fin d, (ε / (1 - ε)) ^ 2 := Finset.sum_le_sum fun k _ => by
            have heq : (S⁻¹ - 1).mulVec (Pi.single k 1) =
                -((S - 1).mulVec (S⁻¹.mulVec (Pi.single k 1))) := by
              rw [hdiff_eq, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
            rw [heq]; simp_rw [Pi.neg_apply, neg_sq]
            calc ∑ j : Fin d, ((S - 1).mulVec (S⁻¹.mulVec (Pi.single k 1)) j) ^ 2
                ≤ ε ^ 2 * ∑ j : Fin d, (S⁻¹.mulVec (Pi.single k 1) j) ^ 2 := hS_bd _
              _ ≤ ε ^ 2 * (((1 - ε) ^ 2)⁻¹ * ∑ j : Fin d, (Pi.single k (1 : ℝ) j) ^ 2) :=
                  mul_le_mul_of_nonneg_left (hinv_norm _) (sq_nonneg ε)
              _ = (ε / (1 - ε)) ^ 2 := by
                  simp only [Pi.single_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
                    not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
                    mul_one]
                  rw [div_pow, div_eq_mul_inv]
      _ = (d : ℝ) * (ε / (1 - ε)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨hdet_unit, hSinv_mul, hG_herm, hG_quad, hPstar_eq, hfrob_inv, hfrob_diff⟩

private lemma frobNormSq_sub_le_two {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  simp only [frobNormSq_eq_sum, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (A i j + B i j)]

private lemma empQuadMat_one_isHerm {d m : ℕ} (Z : Fin m → Fin d → Bool) :
    (empQuadMat (fun _ => 1) Z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; simp only [Matrix.transpose_apply, empQuadMat, one_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

open Classical in
/-- **M29 Theorem 4a (`icl_finite_sample_meta_gd_pac`) — End-to-End PAC Meta-GD Discovery**:
For ALL `d ≥ 1`, `n ≥ 1`, `K ≥ 1`, `0 < ε ≤ 1/4`, and `T : ℕ`, running `T` steps of exact
full-batch empirical meta-GD from `P₀ = 0` with step size `η = (1 + ε)⁻³` on the uniform
product space `(X, W_data) ∈ ({±1}^d)^n × ({±1}^d)^K` achieves, with failure probability at most
`2 * 9^d * exp(-n ε² / 16384) + 2 * 9^d * exp(-K ε² / 16384)`:
- `‖P_T - P*‖_F² ≤ 2 ρ^{2T} d / (1 - ε)² + 4 d ((ε / (1 - ε))² + (d / n)²)` (`P* = α_n⁻¹ I_d`,
  `ρ = 1 - ((1 - ε)/(1 + ε))³`), and
- the corresponding upper bound on the exact population risk `iclPopRisk d n P_T` on fresh
  `(w, X', x_q)`. -/
theorem icl_finite_sample_meta_gd_pac {d n K : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (T : ℕ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    let η := ((1 + ε) ^ 3)⁻¹
    let ρ := 1 - η * (1 - ε) ^ 3
    let errB := 2 * ρ ^ (2 * T) * ((d : ℝ) / (1 - ε) ^ 2) +
      4 * (d : ℝ) * ((ε / (1 - ε)) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2)
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      let PT := iclEmpGDTraj p.1 p.2 η 0 T
      ¬(frobNormSq (PT - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB ∧
        iclPopRisk d n PT ≤
          (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1))))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) * ε ^ 2 / 16384) := by
  intro α η ρ errB Ω
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < (n : ℝ) + (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let badS : (Fin n → Fin d → Bool) → Prop := fun X =>
    ∃ u : Fin d → ℝ, ε ^ 2 * ∑ j : Fin d, u j ^ 2 <
      ∑ j : Fin d, ((empQuadMat (fun _ => 1) X - 1).mulVec u j) ^ 2
  let badW : (Fin K → Fin d → Bool) → Prop := fun W =>
    ∃ u : Fin d → ℝ, ε ^ 2 * ∑ j : Fin d, u j ^ 2 <
      ∑ j : Fin d, ((empQuadMat (fun _ => 1) W - 1).mulVec u j) ^ 2
  have hsub : Finset.univ.filter (fun p : Ω =>
        let PT := iclEmpGDTraj p.1 p.2 η 0 T
        ¬(frobNormSq (PT - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB ∧
          iclPopRisk d n PT ≤
            (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)))) ⊆
      Finset.univ.filter (fun p : Ω => badS p.1) ∪
      Finset.univ.filter (fun p : Ω => badW p.2) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot
    push_neg at hnot
    have hS_bd : ∀ u : Fin d → ℝ,
        ∑ j : Fin d, ((empQuadMat (fun _ => 1) p.1 - 1).mulVec u j) ^ 2 ≤
          ε ^ 2 * ∑ j : Fin d, u j ^ 2 := fun u => by
      by_contra hgt; push_neg at hgt; exact hnot.1 (Finset.mem_univ p) ⟨u, hgt⟩
    have hW_bd : ∀ u : Fin d → ℝ,
        ∑ j : Fin d, ((empQuadMat (fun _ => 1) p.2 - 1).mulVec u j) ^ 2 ≤
          ε ^ 2 * ∑ j : Fin d, u j ^ 2 := fun u => by
      by_contra hgt; push_neg at hgt; exact hnot.2 (Finset.mem_univ p) ⟨u, hgt⟩
    set S := empQuadMat (fun _ => 1) p.1
    set Wh := empQuadMat (fun _ => 1) p.2
    obtain ⟨_, _, hGh, hGq, hPeq, hfrob_inv, hfrob_diff⟩ :=
      emp_meta_spectral_and_inv_bound S Wh (empQuadMat_one_isHerm p.1) (empQuadMat_one_isHerm p.2)
        hε0.le (by linarith) hS_bd hW_bd
    have hgd := icl_emp_gd_frob_contraction (S * Wh * S) (Wh * S) 0 S⁻¹ hGh
      (μ := (1 - ε) ^ 3) (L := (1 + ε) ^ 3) (η := η)
      (pow_pos h1mε_pos 3) (pow_le_pow_left₀ h1mε_pos.le (by linarith) 3)
      hGq (inv_pos.mpr (pow_pos h1pε_pos 3)) (by simp [η]) hPeq T
    have htraj_eq : iclEmpGDTraj p.1 p.2 η 0 T =
        Nat.rec (0 : Matrix (Fin d) (Fin d) ℝ) (fun _ Pk => Pk - η • (Pk * (S * Wh * S) - Wh * S)) T := by
      induction T with
      | zero => rfl
      | succ k ih =>
        exact congrArg (fun M => M - η • (M * (S * Wh * S) - Wh * S)) ih
    dsimp only at hgd
    rw [← htraj_eq] at hgd
    have h0_sub : frobNormSq ((0 : Matrix (Fin d) (Fin d) ℝ) - S⁻¹) = frobNormSq S⁻¹ := by
      simp [frobNormSq_eq_sum]
    rw [h0_sub] at hgd
    have hfrob_1_Pstar : frobNormSq ((1 : Matrix (Fin d) (Fin d) ℝ) - α⁻¹ • 1) ≤
        (d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ 2 := by
      have hratio : 1 - α⁻¹ = ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1) := by
        dsimp [α]; field_simp [hn_pos.ne', hden_pos.ne']; ring
      have hle : ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1) ≤ (d : ℝ) / (n : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        rw [div_le_div_iff₀ hden_pos hn_pos]; nlinarith
      have hnn : 0 ≤ ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact div_nonneg (by linarith) hden_pos.le
      calc frobNormSq ((1 : Matrix (Fin d) (Fin d) ℝ) - α⁻¹ • 1)
          = (d : ℝ) * (1 - α⁻¹) ^ 2 := by
            rw [frobNormSq_eq_sum]
            simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
            have : ∀ i : Fin d, ∑ j : Fin d,
                ((if i = j then (1 : ℝ) else 0) - α⁻¹ * (if i = j then 1 else 0)) ^ 2 =
                (1 - α⁻¹) ^ 2 := fun i => by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
            simp_rw [← sq, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (d : ℝ) * (((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) ^ 2 := by rw [hratio]
        _ ≤ (d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) hd_pos.le
    have hPT_bd : frobNormSq (iclEmpGDTraj p.1 p.2 η 0 T - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB := by
      have ht1 := frobNormSq_sub_le_two
        (iclEmpGDTraj p.1 p.2 η 0 T - S⁻¹) (-(S⁻¹ - α⁻¹ • 1))
      rw [show (iclEmpGDTraj p.1 p.2 η 0 T - S⁻¹) - (-(S⁻¹ - α⁻¹ • 1)) =
          iclEmpGDTraj p.1 p.2 η 0 T - α⁻¹ • 1 by abel,
        show frobNormSq (-(S⁻¹ - α⁻¹ • 1)) = frobNormSq (S⁻¹ - α⁻¹ • 1) by
          simp only [frobNormSq_eq_sum, Matrix.neg_apply, neg_mul_neg]] at ht1
      have ht2 := frobNormSq_sub_le_two (S⁻¹ - 1) (-(1 - α⁻¹ • 1))
      rw [show (S⁻¹ - 1) - (-(1 - α⁻¹ • 1)) = S⁻¹ - α⁻¹ • 1 by abel,
        show frobNormSq (-(1 - α⁻¹ • 1)) = frobNormSq (1 - α⁻¹ • 1) by
          simp only [frobNormSq_eq_sum, Matrix.neg_apply, neg_mul_neg]] at ht2
      have hρ_pow_nn : 0 ≤ ρ ^ (2 * T) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) T
      have hA : frobNormSq (iclEmpGDTraj p.1 p.2 η 0 T - S⁻¹) ≤
          ρ ^ (2 * T) * ((d : ℝ) / (1 - ε) ^ 2) :=
        hgd.trans (mul_le_mul_of_nonneg_left hfrob_inv hρ_pow_nn)
      linarith only [ht1, ht2, hA, hfrob_diff, hfrob_1_Pstar]
    have hpop_eq := (icl_pop_risk_exact hd hn (iclEmpGDTraj p.1 p.2 η 0 T)).1
    have hpop_bd : iclPopRisk d n (iclEmpGDTraj p.1 p.2 η 0 T) ≤
        (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) := by
      rw [hpop_eq]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hPT_bd hα_pos.le) le_rfl) (by norm_num)
    exact hp.2 ⟨hPT_bd, hpop_bd⟩
  have hc_S : ((Finset.univ.filter (fun p : Ω => badS p.1)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) := by
    have hprod_card : (Finset.univ.filter (fun p : Ω => badS p.1)).card =
        (Finset.univ.filter badS).card * Fintype.card (Fin K → Fin d → Bool) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]; dsimp only
      simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.card_filter, mul_comm]
    have htot : (Fintype.card Ω : ℝ) = ((2 : ℝ) ^ d) ^ n * (Fintype.card (Fin K → Fin d → Bool) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]; congr 1
      simp [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Fintype.card_bool]
    rw [hprod_card, Nat.cast_mul, htot,
      mul_div_mul_right _ _ (by positivity : (Fintype.card (Fin K → Fin d → Bool) : ℝ) ≠ 0)]
    have htail := sample_quad_matrix_opNorm_tail (d := d) hn (fun _ => 1)
      (fun _ => by norm_num) hε0 (by linarith)
    have hid : expQuadMat (d := d) (fun _ => 1) = 1 := by
      ext i j; simp [expQuadMat, bExp_sgnB_mul_sgnB, Matrix.one_apply]
    rwa [hid] at htail
  have hc_W : ((Finset.univ.filter (fun p : Ω => badW p.2)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) * ε ^ 2 / 16384) := by
    have hprod_card : (Finset.univ.filter (fun p : Ω => badW p.2)).card =
        Fintype.card (Fin n → Fin d → Bool) * (Finset.univ.filter badW).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]; dsimp only
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.card_filter]
    have htot : (Fintype.card Ω : ℝ) = (Fintype.card (Fin n → Fin d → Bool) : ℝ) * ((2 : ℝ) ^ d) ^ K := by
      rw [Fintype.card_prod, Nat.cast_mul]; congr 1
      simp [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Fintype.card_bool]
    rw [hprod_card, Nat.cast_mul, htot,
      mul_div_mul_left _ _ (by positivity : (Fintype.card (Fin n → Fin d → Bool) : ℝ) ≠ 0)]
    have htail := sample_quad_matrix_opNorm_tail (d := d) hK (fun _ => 1)
      (fun _ => by norm_num) hε0 (by linarith)
    have hid : expQuadMat (d := d) (fun _ => 1) = 1 := by
      ext i j; simp [expQuadMat, bExp_sgnB_mul_sgnB, Matrix.one_apply]
    rwa [hid] at htail
  have hunion : ((Finset.univ.filter (fun p : Ω =>
        let PT := iclEmpGDTraj p.1 p.2 η 0 T
        ¬(frobNormSq (PT - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB ∧
          iclPopRisk d n PT ≤
            (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1))))).card : ℝ) ≤
      ((Finset.univ.filter (fun p : Ω => badS p.1)).card : ℝ) +
      ((Finset.univ.filter (fun p : Ω => badW p.2)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htot_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  calc _ ≤ (((Finset.univ.filter (fun p : Ω => badS p.1)).card : ℝ) +
            ((Finset.univ.filter (fun p : Ω => badW p.2)).card : ℝ)) / (Fintype.card Ω : ℝ) :=
          div_le_div_of_nonneg_right hunion htot_pos.le
    _ = ((Finset.univ.filter (fun p : Ω => badS p.1)).card : ℝ) / (Fintype.card Ω : ℝ) +
        ((Finset.univ.filter (fun p : Ω => badW p.2)).card : ℝ) / (Fintype.card Ω : ℝ) :=
          add_div _ _ _
    _ ≤ _ := add_le_add hc_S hc_W

open Classical in
/-- **M29 Theorem 4b (`icl_meta_gd_strictly_beats_zero_pac`)**:
Concrete separation at `ε = 1/8`, ANY `n ≥ 10 * d`, ANY `K ≥ 1`, and ANY `T ≥ 6` steps of
empirical meta-GD from `P₀ = 0`: with failure probability at most
`2 * 9^d * (exp(-n / 1048576) + exp(-K / 1048576))`, the trained linear-attention matrix
achieves `iclPopRisk d n P_T < d / 4 < d / 2 = iclPopRisk d n 0` (> 2× population risk drop!). -/
theorem icl_meta_gd_strictly_beats_zero_pac {d n K T : ℕ}
    (hd : 1 ≤ d) (hn : 10 * d ≤ n) (hK : 1 ≤ K) (hT : 6 ≤ T) :
    let η := ((1 + (1 / 8 : ℝ)) ^ 3)⁻¹
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      ¬(iclPopRisk d n (iclEmpGDTraj p.1 p.2 η 0 T) < (d : ℝ) / 4 ∧
        (d : ℝ) / 4 < iclPopRisk d n 0))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) / 1048576) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) / 1048576) := by
  intro η Ω
  have hn1 : 1 ≤ n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge : 10 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) + (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  have hpac := icl_finite_sample_meta_gd_pac (d := d) (n := n) (K := K) hd hn1 hK
    (ε := (1 / 8 : ℝ)) (by norm_num) (by norm_num) T
  have hzero : iclPopRisk d n 0 = (d : ℝ) / 2 := (icl_pop_risk_exact hd hn1 0).2
  have hbound_lt :
      (2 : ℝ)⁻¹ * ((((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)) *
        (2 * (1 - η * (1 - (1 / 8 : ℝ)) ^ 3) ^ (2 * T) * ((d : ℝ) / (1 - (1 / 8 : ℝ)) ^ 2) +
          4 * (d : ℝ) * (((1 / 8 : ℝ) / (1 - (1 / 8 : ℝ))) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2)) +
        (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) < (d : ℝ) / 4 := by
    have hρ_le : (1 - η * (1 - (1 / 8 : ℝ)) ^ 3) ^ (2 * T) ≤ (1 / 1024 : ℝ) := by
      have hρ : 1 - η * (1 - (1 / 8 : ℝ)) ^ 3 = 386 / 729 := by dsimp [η]; norm_num
      rw [hρ]
      calc (386 / 729 : ℝ) ^ (2 * T)
          ≤ (386 / 729 : ℝ) ^ 12 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ (1 / 1024 : ℝ) := by norm_num
    have hdn : (d : ℝ) / (n : ℝ) ≤ 1 / 10 := by rw [div_le_iff₀ hn_pos]; linarith
    have hα_le : ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ) ≤ 11 / 10 := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hα_nn : 0 ≤ ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ) := by positivity
    have hres : (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1) ≤ (d : ℝ) / 10 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 10)]; nlinarith
    have hdn_sq : ((d : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 100 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ (d : ℝ) / (n : ℝ)) hdn 2; norm_num at this; exact this
    have herr_le :
        2 * (1 - η * (1 - (1 / 8 : ℝ)) ^ 3) ^ (2 * T) * ((d : ℝ) / (1 - (1 / 8 : ℝ)) ^ 2) +
          4 * (d : ℝ) * (((1 / 8 : ℝ) / (1 - (1 / 8 : ℝ))) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2) ≤
        (13 / 100 : ℝ) * (d : ℝ) := by
      have h1 : 2 * (1 - η * (1 - (1 / 8 : ℝ)) ^ 3) ^ (2 * T) * ((d : ℝ) / (1 - (1 / 8 : ℝ)) ^ 2) ≤
          2 * (1 / 1024) * ((d : ℝ) / (1 - (1 / 8 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le (by norm_num)) (by positivity)
      have h2 : 4 * (d : ℝ) * ((d : ℝ) / (n : ℝ)) ^ 2 ≤ 4 * (d : ℝ) * (1 / 100) :=
        mul_le_mul_of_nonneg_left hdn_sq (by positivity)
      norm_num at h1 ⊢
      linarith
    have hmul : (((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)) *
        (2 * (1 - η * (1 - (1 / 8 : ℝ)) ^ 3) ^ (2 * T) * ((d : ℝ) / (1 - (1 / 8 : ℝ)) ^ 2) +
          4 * (d : ℝ) * (((1 / 8 : ℝ) / (1 - (1 / 8 : ℝ))) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2)) ≤
        (11 / 10 : ℝ) * ((13 / 100 : ℝ) * (d : ℝ)) :=
      mul_le_mul hα_le herr_le (by
        have hρ_nn : 0 ≤ 1 - η * (1 - (1 / 8 : ℝ)) ^ 3 := by dsimp [η]; norm_num
        positivity) (by norm_num)
    linarith
  have hsub : Finset.univ.filter (fun p : Ω =>
        ¬(iclPopRisk d n (iclEmpGDTraj p.1 p.2 η 0 T) < (d : ℝ) / 4 ∧
          (d : ℝ) / 4 < iclPopRisk d n 0)) ⊆
      Finset.univ.filter (fun p : Ω =>
        let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
        let ρ := 1 - η * (1 - (1 / 8 : ℝ)) ^ 3
        let errB := 2 * ρ ^ (2 * T) * ((d : ℝ) / (1 - (1 / 8 : ℝ)) ^ 2) +
          4 * (d : ℝ) * (((1 / 8 : ℝ) / (1 - (1 / 8 : ℝ))) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2)
        let PT := iclEmpGDTraj p.1 p.2 η 0 T
        ¬(frobNormSq (PT - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB ∧
          iclPopRisk d n PT ≤
            (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)))) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, fun hgood => hp.2 ⟨hgood.2.trans_lt hbound_lt, by rw [hzero]; linarith⟩⟩
  have hc : ((Finset.univ.filter (fun p : Ω =>
        ¬(iclPopRisk d n (iclEmpGDTraj p.1 p.2 η 0 T) < (d : ℝ) / 4 ∧
          (d : ℝ) / 4 < iclPopRisk d n 0))).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * (1 / 8 : ℝ) ^ 2 / 16384) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) * (1 / 8 : ℝ) ^ 2 / 16384) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)).trans hpac
  convert hc using 2 <;> ring_nf

/-! ### Part 4: Concrete `d = 2` Witnesses -/

/-- **M29 Witness (`m29_icl_finite_sample_witness`)**:
1. Exact `d = 2, n = 2` population risk separation: `P* = (2/3) I₂` gives `1/3`, `I₂` gives `1/2`,
   and zero attention `0` gives `1`;
2. Non-diagonal `2×2` perturbed empirical design `S = [[1, 1/4], [1/4, 1]]`,
   `Wh = [[1, -1/8], [-1/8, 1]]`: exact `P̂* = S⁻¹ = [[16/15, -4/15], [-4/15, 16/15]]`
   solves `P̂* * (S * Wh * S) = Wh * S` and satisfies `(27/64) ‖v‖² ≤ vᵀ G v ≤ (125/64) ‖v‖²`. -/
theorem m29_icl_finite_sample_witness :
    iclPopRisk 2 2 ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 / 3 ∧
    iclPopRisk 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 / 2 ∧
    iclPopRisk 2 2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
    let S : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 4], ![1 / 4, 1]]
    let Wh : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -(1 / 8)], ![-(1 / 8), 1]]
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := ![![16 / 15, -(4 / 15)], ![-(4 / 15), 16 / 15]]
    Pstar * S = 1 ∧
    Pstar * (S * Wh * S) = Wh * S ∧
    (∀ v : Fin 2 → ℝ,
      (27 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (125 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2) := by
  have h1 := (icl_pop_risk_exact (d := 2) (n := 2) (by norm_num) (by norm_num)
    ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).1
  have h2 := (icl_pop_risk_exact (d := 2) (n := 2) (by norm_num) (by norm_num)
    (1 : Matrix (Fin 2) (Fin 2) ℝ)).1
  have h3 := (icl_pop_risk_exact (d := 2) (n := 2) (by norm_num) (by norm_num)
    (0 : Matrix (Fin 2) (Fin 2) ℝ)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [frobNormSq_eq_sum, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply] at h1 ⊢; exact h1
  · norm_num [frobNormSq_eq_sum, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply] at h2 ⊢; exact h2
  · norm_num at h3 ⊢; exact h3
  · intro S Wh Pstar
    have hPS : Pstar * S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Pstar, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hPeq : Pstar * (S * Wh * S) = Wh * S := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPS, Matrix.one_mul]
    have hSh : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.transpose_apply]
    have hWh : Wh.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Wh, Matrix.transpose_apply]
    have hSbd : ∀ u : Fin 2 → ℝ,
        ∑ j : Fin 2, ((S - 1).mulVec u j) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * ∑ j : Fin 2, u j ^ 2 := fun u => by
      norm_num [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hWbd : ∀ u : Fin 2 → ℝ,
        ∑ j : Fin 2, ((Wh - 1).mulVec u j) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * ∑ j : Fin 2, u j ^ 2 := fun u => by
      norm_num [Wh, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hsp := (emp_meta_spectral_and_inv_bound S Wh hSh hWh (ε := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) hSbd hWbd).2.2.2.1
    refine ⟨hPS, hPeq, fun v => ?_⟩
    simpa only [show ((1 - (1 / 4 : ℝ)) ^ 3 : ℝ) = 27 / 64 by norm_num,
      show ((1 + (1 / 4 : ℝ)) ^ 3 : ℝ) = 125 / 64 by norm_num] using hsp v

end TheoryLab.NNSubRiemannian.M29
