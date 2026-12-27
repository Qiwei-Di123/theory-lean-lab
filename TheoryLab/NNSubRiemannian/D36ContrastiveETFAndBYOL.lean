import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse):
# Hyperspherical InfoNCE Alignment-Uniformity, Simplex ETF Optimality, Dimensional-Collapse
# Impossibility & Stop-Gradient Predictor Noether Conservation / Anti-Collapse ODE

First module in the Level-2 Self-Supervised & Contrastive Dynamics frontier (`D-8`):

1. **`infonce_alignment_uniformity_and_simplex_etf`**:
   - For ANY `K ≥ 2`, temperature `τ > 0`, and real inner product space `E`:
     - Exact symmetric InfoNCE alignment + uniformity decomposition for unit pairs `(u i, v i)`.
     - Exact Wang-Isola uniformity potential `U_τ(u) = ∑_{i≠j} exp(⟪u_i, u_j⟫ / τ)` global lower
       bound `K(K-1) exp(-1/((K-1)τ)) ≤ U_τ(u)` (via strict convexity of `exp` and `0 ≤ ‖∑ u_i‖²`).
     - Exact equality **iff** regular Simplex ETF (`∀ i ≠ j, ⟪u_i, u_j⟫ = -1/(K-1)`), which also
       forces zero mean `∑_i u_i = 0`.
     - **Linear independence & Dimensional-Collapse Impossibility**: any `K`-vector Simplex ETF has
       `K - 1` linearly independent vectors, so whenever `Module.finrank ℝ E < K - 1`, NO ETF
       exists and `U_τ(u)` is **strictly suboptimal**!
     - **Exact existence of a `K`-vector Simplex ETF** in `EuclideanSpace ℝ (Fin K)` for all `K ≥ 2`.

2. **`symmetric_no_stopgrad_collapse`**:
   - For ANY `m, d`, symmetric PSD data covariance `Σ` (`∀ x, σMin * ‖x‖² ≤ ⟪x, Σ x⟫`), weight
     decay `λ ≥ 0`, and matrix curves `(W₁, W₂)` solving symmetric no-stop-gradient flow
     `Ẇ₁ = -(W₁ - W₂) Σ - λ W₁`, `Ẇ₂ = (W₁ - W₂) Σ - λ W₂`:
     - Exact representation-difference decay `frobSq (Δ t) ≤ exp(-2(2 σMin + λ) t) * frobSq (Δ 0)`.
     - Shared-encoder complete dimensional collapse (`Ẇ = -λ W`, `λ > 0`):
       `frobSq (W t) = exp(-2 λ t) * frobSq (W 0) → 0`.

3. **`byol_stopgrad_noether_and_anticollapse`**:
   - For ANY `m, d`, ANY `W : ℝ → Matrix (Fin m) (Fin d) ℝ`, ANY (possibly non-symmetric!)
     `P : ℝ → Matrix (Fin m) (Fin m) ℝ`, and ANY symmetric `Σ` solving the stop-gradient
     predictor ODE `Ẇ = (Pᵀ - 1) W Σ`, `Ṗ = (1 - P) W Σ Wᵀ`:
     - **Exact universal Noether conservation law**: `d/dt (‖W‖_F² + 2 tr P) = 0`.
     - **Exact norm-growth law**: `d/dt ‖W‖_F² = 2 tr((Pᵀ - 1) (W Σ Wᵀ))`, strictly positive
       whenever `P_sym ⪰ λ_P I` (`λ_P > 1`), `Σ ⪰ 0`, and `W Σ Wᵀ ≠ 0`!
     - **Exact eigenmode phase portrait & anti-collapse invariant** (`ẇ = (p - 1) σ w`,
       `ṗ = (1 - p) σ w²`, `σ > 0`): exact invariant `p t + w t ^ 2 / 2 = C`; `p t > 1 ∧ w t ≠ 0`
       forces strictly growing `w t ^ 2`; and `C > 1 ∧ p t < 1` uniformly bounds
       `w t ^ 2 > 2(C - 1) > 0` away from collapse forever!

4. **`contrastive_etf_byol_d36_witness`**:
   - Exact `K = 3` Simplex ETF in `ℝ²` attaining `6 exp(-1/(2τ))` vs collapsed `ℝ¹` vectors
     strictly above it for all `τ > 0`.
   - Concrete `2×2` BYOL vs no-stop-gradient witness (`Σ = diag(2, 1/2)`, `P(0) = diag(3/2, 1/2)`,
     `W(0) = I₂`): conserved quantity `‖W‖_F² + 2 tr P = 6`, net growth `d/dt ‖W‖_F² = 3/2 > 0`,
     principal mode `d/dt w₀² = 2 > 0` vs weak mode `d/dt w₁² = -1/2 < 0`!
-/

namespace TheoryLab.NNSubRiemannian.D36

open BigOperators Filter Topology Matrix
open scoped RealInnerProductSpace

/-- Symmetric InfoNCE loss over `K` unit-norm pairs `(u i, v i)` at temperature `τ > 0`. -/
noncomputable def infoNCE {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Fin K → E) (τ : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K,
    -Real.log (Real.exp (⟪u i, v i⟫ / τ) / ∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ))

/-- Pairwise hyperspherical uniformity potential `∑_{i≠j} exp(⟪u_i, u_j⟫ / τ)`. -/
noncomputable def uniformity {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin K → E) (τ : ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, Real.exp (⟪u i, u j⟫ / τ)

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j)²`. -/
def frobSq {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin d, (M i j) ^ 2

/-- Frobenius inner product `∑ i, ∑ j, A i j * B i j`. -/
def frobInner {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin d, A i j * B i j

/-! ### Theorem 1: InfoNCE Alignment-Uniformity, Simplex ETF Optimality & Collapse Impossibility -/

lemma exp_jensen_strict {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    let avg := (∑ x ∈ s, f x) / (s.card : ℝ)
    (s.card : ℝ) * Real.exp avg ≤ ∑ x ∈ s, Real.exp (f x) ∧
    (∑ x ∈ s, Real.exp (f x) = (s.card : ℝ) * Real.exp avg ↔ ∀ x ∈ s, f x = avg) := by
  intro avg
  have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hpt : ∀ x ∈ s, f x - avg ≤ Real.exp (f x - avg) - 1 := fun x _ => by
    linarith [Real.add_one_le_exp (f x - avg)]
  have hsum_zero : ∑ x ∈ s, (f x - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [avg]; field_simp [hc_pos.ne']; ring
  have hdiv : ∑ x ∈ s, Real.exp (f x - avg) = (∑ x ∈ s, Real.exp (f x)) / Real.exp avg := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  have hle_sub : (s.card : ℝ) ≤ ∑ x ∈ s, Real.exp (f x - avg) := by
    have h1 : ∑ x ∈ s, (f x - avg) ≤ ∑ x ∈ s, (Real.exp (f x - avg) - 1) :=
      Finset.sum_le_sum hpt
    rw [hsum_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  have he_pos : 0 < Real.exp avg := Real.exp_pos avg
  have hle : (s.card : ℝ) * Real.exp avg ≤ ∑ x ∈ s, Real.exp (f x) := by
    rw [hdiv, le_div_iff₀ he_pos] at hle_sub; exact hle_sub
  refine ⟨hle, ?_, ?_⟩
  · intro heq x hx
    have hsum_eq : ∑ y ∈ s, Real.exp (f y - avg) = (s.card : ℝ) := by
      rw [hdiv, heq, mul_div_cancel_right₀ _ he_pos.ne']
    have hdiff0 : ∑ y ∈ s, (Real.exp (f y - avg) - 1 - (f y - avg)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_eq, hsum_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one, sub_self, sub_zero]
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => sub_nonneg.mpr (hpt y hy)).mp
      hdiff0 x hx
    by_contra hne
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    linarith
  · intro hall
    calc ∑ x ∈ s, Real.exp (f x)
        = ∑ _x ∈ s, Real.exp avg := Finset.sum_congr rfl fun x hx => by rw [hall x hx]
      _ = (s.card : ℝ) * Real.exp avg := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact InfoNCE alignment-uniformity split, global Simplex ETF minimizer of pairwise
uniformity, ETF linear independence (`K - 1`), dimensional-collapse strict sub-optimality
whenever `finrank ℝ E < K - 1`, and explicit ETF existence in `ℝ^K`. -/
theorem infonce_alignment_uniformity_and_simplex_etf {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ) :
    -- (a) Exact InfoNCE alignment + uniformity decomposition for unit pairs in any E
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : Fin K → E),
      (∀ i, ‖u i‖ = 1) → (∀ i, ‖v i‖ = 1) →
      infoNCE u v τ =
        (1 / (2 * (K : ℝ) * τ)) * (∑ i : Fin K, ‖u i - v i‖ ^ 2) - 1 / τ +
        (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ))) ∧
    -- (b) Uniformity ETF global lower bound, exact iff, zero-mean & collapse impossibility
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (u : Fin K → E), (∀ i, ‖u i‖ = 1) →
      let lb := (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ)))
      lb ≤ uniformity u τ ∧
      (uniformity u τ = lb ↔ ∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      ((∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) →
        (∑ i : Fin K, u i = 0) ∧
        LinearIndependent ℝ (fun i : Fin (K - 1) => u ⟨i.val, by omega⟩)) ∧
      (Module.finrank ℝ E < K - 1 → lb < uniformity u τ)) ∧
    -- (c) Explicit K-vector Simplex ETF exists in EuclideanSpace ℝ (Fin K)
    (∃ u : Fin K → EuclideanSpace ℝ (Fin K),
      (∀ i, ‖u i‖ = 1) ∧
      (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      uniformity u τ = (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ)))) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hpair_card : ((Finset.univ.offDiag : Finset (Fin K × Fin K)).card : ℝ) =
      (K : ℝ) * ((K : ℝ) - 1) := by
    have hcard : (Finset.univ.offDiag : Finset (Fin K × Fin K)).card = K * K - K := by
      simp [Finset.offDiag_card, Fintype.card_fin]
    rw [hcard, Nat.cast_sub (Nat.le_mul_self K), Nat.cast_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- (a) InfoNCE decomposition
    intro E _ _ u v hu hv
    unfold infoNCE
    have hterm : ∀ i : Fin K,
        -Real.log (Real.exp (⟪u i, v i⟫ / τ) / ∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ)) =
          ‖u i - v i‖ ^ 2 / (2 * τ) - 1 / τ +
          Real.log (∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ)) := by
      intro i
      have hneK : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hden_pos : 0 < ∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ) :=
        Finset.sum_pos (fun j _ => Real.exp_pos _) hneK
      rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp]
      have hsq : ‖u i - v i‖ ^ 2 = 2 - 2 * ⟪u i, v i⟫ := by
        rw [norm_sub_sq_real, hu i, hv i]; ring
      rw [hsq]; field_simp [hτ.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    field_simp [hK_pos.ne', hτ.ne']
  · -- (b) Uniformity lower bound, ETF iff, linear independence & collapse impossibility
    intro E _ _ _ u hu lb
    set off := (Finset.univ.offDiag : Finset (Fin K × Fin K))
    have hoff_ne : off.Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [off, Finset.mem_offDiag]
    have hsum_eq_off : uniformity u τ = ∑ p ∈ off, Real.exp (⟪u p.1, u p.2⟫ / τ) := by
      unfold uniformity
      rw [show off = Finset.univ.biUnion fun i : Fin K => (Finset.univ.erase i).map
          ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ by
        ext ⟨i, j⟩; simp [off, Finset.mem_offDiag, eq_comm]]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => by simp [Finset.sum_map]
      · intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hgram_sum : -(K : ℝ) ≤ ∑ p ∈ off, ⟪u p.1, u p.2⟫ := by
      have h0 : 0 ≤ ‖∑ i : Fin K, u i‖ ^ 2 := sq_nonneg _
      rw [← real_inner_self_eq_norm_sq, sum_inner] at h0
      have hexp : ∑ i : Fin K, ⟪u i, ∑ j : Fin K, u j⟫ =
          (∑ i : Fin K, ⟪u i, u i⟫) + ∑ p ∈ off, ⟪u p.1, u p.2⟫ := by
        have hdiag : ∀ i : Fin K, ⟪u i, ∑ j : Fin K, u j⟫ =
            ⟪u i, u i⟫ + ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ := by
          intro i
          rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp_rw [hdiag, Finset.sum_add_distrib]
        congr 1
        rw [show off = Finset.univ.biUnion fun i : Fin K => (Finset.univ.erase i).map
            ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ by
          ext ⟨i, j⟩; simp [off, Finset.mem_offDiag, eq_comm]]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun i _ => by simp [Finset.sum_map]
        · intro i₁ _ i₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hones : ∑ i : Fin K, ⟪u i, u i⟫ = (K : ℝ) := by
        simp [hu]
      linarith [h0, hexp, hones]
    let f : Fin K × Fin K → ℝ := fun p => ⟪u p.1, u p.2⟫ / τ
    set avg := (∑ p ∈ off, f p) / (off.card : ℝ)
    have havg_ge : -(1 / (((K : ℝ) - 1) * τ)) ≤ avg := by
      have hfsum : ∑ p ∈ off, f p = (∑ p ∈ off, ⟪u p.1, u p.2⟫) / τ := by
        dsimp only [f]; rw [Finset.sum_div]
      dsimp only [avg]
      rw [hfsum, hpair_card]
      have hden : 0 < (K : ℝ) * ((K : ℝ) - 1) := mul_pos hK_pos hKm1_pos
      calc -(1 / (((K : ℝ) - 1) * τ))
          = (-(K : ℝ) / τ) / ((K : ℝ) * ((K : ℝ) - 1)) := by
            field_simp [hK_pos.ne', hKm1_pos.ne', hτ.ne']
        _ ≤ ((∑ p ∈ off, ⟪u p.1, u p.2⟫) / τ) / ((K : ℝ) * ((K : ℝ) - 1)) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hgram_sum hτ.le) hden.le
    obtain ⟨hj_le, hj_iff⟩ := exp_jensen_strict off hoff_ne f
    have hlb_le_mid : lb ≤ (off.card : ℝ) * Real.exp avg := by
      dsimp only [lb]; rw [hpair_card]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr havg_ge) (mul_pos hK_pos hKm1_pos).le
    have hlb_le : lb ≤ uniformity u τ := by
      rw [hsum_eq_off]; exact le_trans hlb_le_mid hj_le
    have hetf_iff : uniformity u τ = lb ↔
        ∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1)) := by
      constructor
      · intro heq i j hne
        have heq_mid : (off.card : ℝ) * Real.exp avg = lb := by
          rw [hsum_eq_off] at heq; linarith [hlb_le_mid, hj_le]
        have havg_eq : avg = -(1 / (((K : ℝ) - 1) * τ)) := by
          dsimp only [lb] at heq_mid; rw [hpair_card] at heq_mid
          exact Real.exp_injective (mul_left_cancel₀ (mul_pos hK_pos hKm1_pos).ne' heq_mid)
        have hj_eq : ∑ p ∈ off, Real.exp (f p) = (off.card : ℝ) * Real.exp avg := by
          rw [← hsum_eq_off, heq, heq_mid]
        have hval := hj_iff.mp hj_eq (i, j) (by simp [off, Finset.mem_offDiag, hne])
        change ⟪u i, u j⟫ / τ = avg at hval
        rw [havg_eq] at hval
        field_simp [hτ.ne', hKm1_pos.ne'] at hval ⊢; linarith
      · intro hetf
        rw [hsum_eq_off]
        calc ∑ p ∈ off, Real.exp (⟪u p.1, u p.2⟫ / τ)
            = ∑ _p ∈ off, Real.exp (-(1 / (((K : ℝ) - 1) * τ))) :=
              Finset.sum_congr rfl fun p hp => by
                have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
                rw [hetf p.1 p.2 hne]; congr 1; field_simp [hKm1_pos.ne', hτ.ne']
          _ = lb := by rw [Finset.sum_const, nsmul_eq_mul, hpair_card]
    have hetf_props : (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) →
        (∑ i : Fin K, u i = 0) ∧
        LinearIndependent ℝ (fun i : Fin (K - 1) => u ⟨i.val, by omega⟩) := by
      intro hetf
      have hsum0 : ∑ i : Fin K, u i = 0 := by
        have hnorm : ‖∑ i : Fin K, u i‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          have hrow : ∀ i : Fin K, ⟪u i, ∑ j : Fin K, u j⟫ = 0 := by
            intro i
            rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              real_inner_self_eq_norm_sq, hu i]
            have hrest : ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ =
                ((K : ℝ) - 1) * (-(1 / ((K : ℝ) - 1))) := by
              calc ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫
                  = ∑ _j ∈ Finset.univ.erase i, (-(1 / ((K : ℝ) - 1))) :=
                    Finset.sum_congr rfl fun j hj => hetf i j (Finset.ne_of_mem_erase hj).symm
                _ = ((Finset.univ.erase i).card : ℝ) * (-(1 / ((K : ℝ) - 1))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ = ((K : ℝ) - 1) * (-(1 / ((K : ℝ) - 1))) := by
                    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
                      Nat.cast_sub (by omega : 1 ≤ K)]; norm_num
            rw [hrest]; field_simp [hKm1_pos.ne']; ring
          simp [hrow]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      have hli : LinearIndependent ℝ (fun i : Fin (K - 1) => u ⟨i.val, by omega⟩) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let iLast : Fin K := ⟨K - 1, by omega⟩
        have hsum_c : ∑ j : Fin (K - 1), c j • u ⟨j.val, by omega⟩ = 0 := hc
        have hinner_last : ∑ j : Fin (K - 1), c j = 0 := by
          have h0 : ⟪∑ j : Fin (K - 1), c j • u ⟨j.val, by omega⟩, u iLast⟫ = 0 := by
            rw [hsum_c, inner_zero_left]
          rw [sum_inner] at h0
          have hval : ∑ j : Fin (K - 1), ⟪c j • u ⟨j.val, by omega⟩, u iLast⟫ =
              -(1 / ((K : ℝ) - 1)) * ∑ j : Fin (K - 1), c j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_smul_left, hetf _ iLast (by
              intro heq; have := congrArg Fin.val heq; dsimp only [iLast] at this; omega)]
            ring
          rw [hval] at h0
          have hcoef_ne : -(1 / ((K : ℝ) - 1)) ≠ 0 := by
            have : 0 < 1 / ((K : ℝ) - 1) := by positivity
            linarith
          exact (mul_eq_zero.mp h0).resolve_left hcoef_ne
        intro i
        have h0 : ⟪∑ j : Fin (K - 1), c j • u ⟨j.val, by omega⟩, u ⟨i.val, by omega⟩⟫ = 0 := by
          rw [hsum_c, inner_zero_left]
        rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h0
        have hself : ⟪c i • u ⟨i.val, by omega⟩, u ⟨i.val, by omega⟩⟫ = c i := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu _, one_pow, mul_one]
        have hrest : ∑ j ∈ Finset.univ.erase i,
            ⟪c j • u ⟨j.val, by omega⟩, u ⟨i.val, by omega⟩⟫ =
            -(1 / ((K : ℝ) - 1)) * (-c i) := by
          have hsum_er : ∑ j ∈ Finset.univ.erase i, c j = -c i := by
            have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i); linarith
          rw [← hsum_er, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [real_inner_smul_left, hetf _ _ (by
            intro heq; apply Finset.ne_of_mem_erase hj
            ext; exact congrArg (fun x : Fin K => x.val) heq)]
          ring
        rw [hself, hrest] at h0
        have hfac : ((K : ℝ) / ((K : ℝ) - 1)) * c i = 0 := by
          field_simp [hKm1_pos.ne'] at h0 ⊢; linarith
        exact (mul_eq_zero.mp hfac).resolve_left (div_pos hK_pos hKm1_pos).ne'
      exact ⟨hsum0, hli⟩
    refine ⟨hlb_le, hetf_iff, hetf_props, fun hdim => ?_⟩
    refine lt_of_le_of_ne hlb_le fun heq => ?_
    have hli := (hetf_props (hetf_iff.mp heq.symm)).2
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  · -- (c) Explicit K-vector Simplex ETF in EuclideanSpace ℝ (Fin K)
    let α := Real.sqrt ((K : ℝ) / ((K : ℝ) - 1))
    have hα_sq : α ^ 2 = (K : ℝ) / ((K : ℝ) - 1) := Real.sq_sqrt (div_pos hK_pos hKm1_pos).le
    let u : Fin K → EuclideanSpace ℝ (Fin K) := fun i =>
      (WithLp.equiv 2 (Fin K → ℝ)).symm fun j => α * ((if j = i then (1 : ℝ) else 0) - 1 / (K : ℝ))
    have hinner : ∀ i₁ i₂ : Fin K,
        ⟪u i₁, u i₂⟫ = (if i₁ = i₂ then (1 : ℝ) else -(1 / ((K : ℝ) - 1))) := by
      intro i₁ i₂
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ j : Fin K,
        (α * ((if j = i₂ then (1 : ℝ) else 0) - 1 / (K : ℝ))) *
        (α * ((if j = i₁ then (1 : ℝ) else 0) - 1 / (K : ℝ))) = _
      have hpull : ∑ j : Fin K,
          (α * ((if j = i₂ then (1 : ℝ) else 0) - 1 / (K : ℝ))) *
          (α * ((if j = i₁ then (1 : ℝ) else 0) - 1 / (K : ℝ))) =
          α ^ 2 * ∑ j : Fin K,
            ((if j = i₂ then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
            ((if j = i₁ then (1 : ℝ) else 0) - 1 / (K : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, hα_sq]
      have hsum_in : ∑ j : Fin K,
          ((if j = i₂ then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
          ((if j = i₁ then (1 : ℝ) else 0) - 1 / (K : ℝ)) =
          (if i₁ = i₂ then (1 : ℝ) else 0) - 1 / (K : ℝ) := by
        have hexp : ∀ j : Fin K,
            ((if j = i₂ then (1 : ℝ) else 0) - 1 / (K : ℝ)) *
            ((if j = i₁ then (1 : ℝ) else 0) - 1 / (K : ℝ)) =
            (if j = i₂ then (1 : ℝ) else 0) * (if j = i₁ then (1 : ℝ) else 0) -
            (1 / (K : ℝ)) * (if j = i₂ then (1 : ℝ) else 0) -
            (1 / (K : ℝ)) * (if j = i₁ then (1 : ℝ) else 0) + (1 / (K : ℝ)) ^ 2 := fun j => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hs1 : ∑ j : Fin K, (if j = i₂ then (1 : ℝ) else 0) = 1 := by simp
        have hs2 : ∑ j : Fin K, (if j = i₁ then (1 : ℝ) else 0) = 1 := by simp
        have hsd : ∑ j : Fin K, (if j = i₂ then (1 : ℝ) else 0) * (if j = i₁ then (1 : ℝ) else 0) =
            if i₁ = i₂ then (1 : ℝ) else 0 := by
          by_cases h : i₁ = i₂
          · subst h; simp
          · simp only [h, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ => by
              by_cases h1 : j = i₂
              · subst h1; simp [Ne.symm h]
              · simp [h1]
        rw [hs1, hs2, hsd]; field_simp [hK_pos.ne']; ring
      rw [hsum_in]
      by_cases h : i₁ = i₂
      · simp only [h, ↓reduceIte]; field_simp [hK_pos.ne', hKm1_pos.ne']
      · simp only [h, ↓reduceIte]; field_simp [hK_pos.ne', hKm1_pos.ne']; ring
    have hu_norm : ∀ i : Fin K, ‖u i‖ = 1 := fun i => by
      have hsq : ‖u i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner i i]; simp
      nlinarith [norm_nonneg (u i)]
    have hu_etf : ∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1)) := fun i j hne => by
      rw [hinner i j]; simp [hne]
    have hunif : uniformity u τ = (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ))) := by
      unfold uniformity
      calc ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, Real.exp (⟪u i, u j⟫ / τ)
          = ∑ i : Fin K, ∑ _j ∈ Finset.univ.erase i, Real.exp (-(1 / (((K : ℝ) - 1) * τ))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
              rw [hu_etf i j (Finset.ne_of_mem_erase hj).symm]; congr 1
              field_simp [hKm1_pos.ne', hτ.ne']
        _ = ∑ _i : Fin K, ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ))) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_fin, Nat.cast_sub (by omega : 1 ≤ K)]; norm_num
        _ = (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    exact ⟨u, hu_norm, hu_etf, hunif⟩

/-! ### Theorem 2: Symmetric No-Stop-Gradient Collapse -/

lemma hasDerivAt_frobSq {m d : ℕ} (M M' : ℝ → Matrix (Fin m) (Fin d) ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' t i j) t) :
    HasDerivAt (fun s => frobSq (M s)) (2 * frobInner (M t) (M' t)) t := by
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun s => ∑ j : Fin d, (M s i j) ^ 2)
        (2 * ∑ j : Fin d, M t i j * M' t i j) t := by
    intro i _
    have hrow := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) => (h i j).pow 2
    convert hrow using 1
    · funext s; simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  convert HasDerivAt.sum ht using 1
  · funext s; unfold frobSq; simp
  · unfold frobInner; rw [Finset.mul_sum]

lemma frobInner_eq_trace_mul_transpose {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A B = Matrix.trace (A * Bᵀ) := by
  unfold frobInner Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_apply]

lemma exp_decay_of_deriv_le {f f' : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hle : ∀ t, f' t ≤ -c * f t) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ Real.exp (-c * t) * f 0 := by
  let g : ℝ → ℝ := fun s => Real.exp (c * s) * f s
  have hg : ∀ s, HasDerivAt g (Real.exp (c * s) * (c * f s + f' s)) s := fun s => by
    have he := (Real.hasDerivAt_exp (c * s)).comp s (by simpa using (hasDerivAt_id s).const_mul c)
    convert he.mul (hd s) using 1; simp only [Function.comp_def]; ring
  have hanti : Antitone g := antitone_of_deriv_nonpos
    (fun s => (hg s).differentiableAt)
    (fun s => by
      rw [(hg s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s]))
  have h0 : g t ≤ g 0 := hanti ht
  dsimp only [g] at h0; simp only [mul_zero, Real.exp_zero, one_mul] at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-c * t)).le
  calc f t = (Real.exp (-c * t) * Real.exp (c * t)) * f t := by
        rw [← Real.exp_add]; simp
    _ = Real.exp (-c * t) * (Real.exp (c * t) * f t) := by ring
    _ ≤ Real.exp (-c * t) * f 0 := hmul

/-- Without stop-gradient, symmetric gradient flow on `½ tr((W₁ - W₂) SigmaM (W₁ - W₂)ᵀ)` with weight
decay `λ ≥ 0` exponentially collapses the representation difference `W₁ - W₂`, and shared
encoders (`W₁ = W₂ = W`) with `λ > 0` exponentially collapse to `0`. -/
theorem symmetric_no_stopgrad_collapse {m d : ℕ}
    (W₁ W₂ : ℝ → Matrix (Fin m) (Fin d) ℝ) (SigmaM : Matrix (Fin d) (Fin d) ℝ)
    {σMin lam : ℝ}
    (hpsd : ∀ x : Fin d → ℝ, σMin * (∑ j : Fin d, x j ^ 2) ≤ ∑ j : Fin d, ∑ k : Fin d, x j * SigmaM j k * x k)
    (hW₁ : ∀ t i j, HasDerivAt (fun s => W₁ s i j) (-((W₁ t - W₂ t) * SigmaM) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun s => W₂ s i j) (((W₁ t - W₂ t) * SigmaM) i j - lam * W₂ t i j) t) :
    (∀ t ≥ 0, frobSq (W₁ t - W₂ t) ≤ Real.exp (-2 * (2 * σMin + lam) * t) * frobSq (W₁ 0 - W₂ 0)) ∧
    (∀ t, W₁ = W₂ →
      frobSq (W₁ t) = Real.exp (-2 * lam * t) * frobSq (W₁ 0)) := by
  have hΔd : ∀ t i j, HasDerivAt (fun s => (W₁ s - W₂ s) i j)
      ((-2 : ℝ) * ((W₁ t - W₂ t) * SigmaM) i j - lam * (W₁ t - W₂ t) i j) t := fun t i j => by
    convert (hW₁ t i j).sub (hW₂ t i j) using 1
    simp only [Matrix.sub_apply]; ring
  have hfd : ∀ t, HasDerivAt (fun s => frobSq (W₁ s - W₂ s))
      (2 * frobInner (W₁ t - W₂ t) ((-2 : ℝ) • ((W₁ t - W₂ t) * SigmaM) - lam • (W₁ t - W₂ t))) t :=
    fun t => hasDerivAt_frobSq (fun s => W₁ s - W₂ s)
      (fun s => (-2 : ℝ) • ((W₁ s - W₂ s) * SigmaM) - lam • (W₁ s - W₂ s)) t (hΔd t)
  have hle : ∀ t, 2 * frobInner (W₁ t - W₂ t) ((-2 : ℝ) • ((W₁ t - W₂ t) * SigmaM) - lam • (W₁ t - W₂ t)) ≤
      -(2 * (2 * σMin + lam)) * frobSq (W₁ t - W₂ t) := by
    intro t
    set Δ := W₁ t - W₂ t
    have hsplit : frobInner Δ ((-2 : ℝ) • (Δ * SigmaM) - lam • Δ) =
        -2 * frobInner Δ (Δ * SigmaM) - lam * frobSq Δ := by
      unfold frobInner frobSq
      calc ∑ i : Fin m, ∑ j : Fin d, Δ i j * ((-2) * (Δ * SigmaM) i j - lam * Δ i j)
          = ∑ i : Fin m, ∑ j : Fin d, (-2 * (Δ i j * (Δ * SigmaM) i j) - lam * (Δ i j) ^ 2) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = -2 * ∑ i : Fin m, ∑ j : Fin d, Δ i j * (Δ * SigmaM) i j -
            lam * ∑ i : Fin m, ∑ j : Fin d, (Δ i j) ^ 2 := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hquad : σMin * frobSq Δ ≤ frobInner Δ (Δ * SigmaM) := by
      unfold frobSq frobInner
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hpsd (fun j => Δ i j)
      have heq : ∑ j : Fin d, Δ i j * (Δ * SigmaM) i j =
          ∑ j : Fin d, ∑ k : Fin d, Δ i j * SigmaM j k * Δ i k := by
        calc ∑ j : Fin d, Δ i j * (Δ * SigmaM) i j
            = ∑ j : Fin d, ∑ k : Fin d, Δ i k * SigmaM k j * Δ i j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin d, ∑ j : Fin d, Δ i k * SigmaM k j * Δ i j := Finset.sum_comm
      linarith
    linarith [hsplit, hquad]
  refine ⟨fun t ht => by
    have := exp_decay_of_deriv_le hfd hle ht
    simpa [mul_assoc, neg_mul] using this, fun t heq => ?_⟩
  subst heq
  have hdW : ∀ s, HasDerivAt (fun r => frobSq (W₁ r)) (-2 * lam * frobSq (W₁ s)) s := fun s => by
    have hd := hasDerivAt_frobSq W₁ (fun r => (-lam) • W₁ r) s fun i j => by
      have := hW₁ s i j
      simp only [sub_self, Matrix.zero_mul, Matrix.zero_apply, neg_zero, zero_sub] at this
      simpa [neg_mul] using this
    convert hd using 1
    unfold frobSq frobInner
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  let g : ℝ → ℝ := fun s => Real.exp (2 * lam * s) * frobSq (W₁ s)
  have hg : ∀ s, HasDerivAt g 0 s := fun s => by
    have he := (Real.hasDerivAt_exp (2 * lam * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul (2 * lam))
    convert he.mul (hdW s) using 1; simp only [Function.comp_def]; ring
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  dsimp only [g] at hconst; simp only [mul_zero, Real.exp_zero, one_mul] at hconst
  calc frobSq (W₁ t) = (Real.exp (-2 * lam * t) * Real.exp (2 * lam * t)) * frobSq (W₁ t) := by
        rw [← Real.exp_add]; simp
    _ = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t) * frobSq (W₁ t)) := by ring
    _ = Real.exp (-2 * lam * t) * frobSq (W₁ 0) := by rw [hconst]

/-! ### Theorem 3: BYOL / SimSiam Stop-Gradient Noether Law & Anti-Collapse Dichotomy -/

/-- Exact universal Noether conservation law `‖W‖_F² + 2 tr P = const` (for ANY, possibly
non-symmetric, predictor `P`), exact norm-growth law `d/dt ‖W‖_F² = 2 tr((Pᵀ - 1) (W SigmaM Wᵀ))`,
and strict growth whenever `λ_min(P_sym) > 1` with `SigmaM ⪰ 0`, plus the exact eigenmode
anti-collapse invariant `p t + w t ^ 2 / 2 = C`. -/
theorem byol_stopgrad_noether_and_anticollapse {m d : ℕ}
    (W : ℝ → Matrix (Fin m) (Fin d) ℝ) (P : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (SigmaM : Matrix (Fin d) (Fin d) ℝ) (hSigmaMsym : SigmaMᵀ = SigmaM)
    (hW : ∀ (t : ℝ) (i : Fin m) (j : Fin d),
      HasDerivAt (fun s => W s i j) (((((P t)ᵀ - (1 : Matrix (Fin m) (Fin m) ℝ)) * W t) * SigmaM) i j) t)
    (hP : ∀ (t : ℝ) (i j : Fin m),
      HasDerivAt (fun s => P s i j) ((((1 : Matrix (Fin m) (Fin m) ℝ) - P t) * (W t * SigmaM * (W t)ᵀ)) i j) t) :
    -- (a) Exact Frobenius norm-growth law
    (∀ t, HasDerivAt (fun s => frobSq (W s))
      (2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ))) t) ∧
    -- (b) Exact universal Noether conservation law: ‖W(t)‖_F² + 2 tr(P(t)) = const
    (∀ t, HasDerivAt (fun s => frobSq (W s) + 2 * Matrix.trace (P s)) 0 t) ∧
    (∀ t, frobSq (W t) + 2 * Matrix.trace (P t) = frobSq (W 0) + 2 * Matrix.trace (P 0)) ∧
    -- (c) Anti-collapse growth bound when P_sym ⪰ λ_P I and SigmaM = B * Bᵀ (any sample covariance!)
    (∀ (t : ℝ) (lamP : ℝ) {r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ),
      SigmaM = B * Bᵀ →
      (∀ x : Fin m → ℝ, (lamP - 1) * (∑ i : Fin m, x i ^ 2) ≤
        ∑ i : Fin m, ∑ j : Fin m, x i * (((P t)ᵀ - 1) i j) * x j) →
      2 * (lamP - 1) * Matrix.trace (W t * SigmaM * (W t)ᵀ) ≤
        2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ))) := by
  have hC_sym : ∀ t, (W t * SigmaM * (W t)ᵀ)ᵀ = W t * SigmaM * (W t)ᵀ := fun t => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSigmaMsym,
      Matrix.mul_assoc]
  have hnorm_d : ∀ t, HasDerivAt (fun s => frobSq (W s))
      (2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ))) t := fun t => by
    have hd := hasDerivAt_frobSq W (fun s => ((P s)ᵀ - 1) * W s * SigmaM) t (hW t)
    convert hd using 1
    congr 1
    rw [frobInner_eq_trace_mul_transpose]
    symm
    calc Matrix.trace (W t * (((P t)ᵀ - 1) * W t * SigmaM)ᵀ)
        = Matrix.trace ((((P t)ᵀ - 1) * W t * SigmaM) * (W t)ᵀ) := by
          rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ)) := by
          simp only [Matrix.mul_assoc]
  have htrP_d : ∀ t, HasDerivAt (fun s => 2 * Matrix.trace (P s))
      (2 * Matrix.trace ((1 - P t) * (W t * SigmaM * (W t)ᵀ))) t := fun t => by
    have htr : HasDerivAt (fun s => Matrix.trace (P s))
        (Matrix.trace ((1 - P t) * (W t * SigmaM * (W t)ᵀ))) t := by
      have hd := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => hP t i i
      convert hd using 1
      · funext s; simp [Matrix.trace, Matrix.diag]
    exact htr.const_mul 2
  have hsum_zero : ∀ t,
      2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ)) +
      2 * Matrix.trace ((1 - P t) * (W t * SigmaM * (W t)ᵀ)) = 0 := fun t => by
    set C := W t * SigmaM * (W t)ᵀ
    have htr_pt : Matrix.trace ((P t)ᵀ * C) = Matrix.trace (P t * C) := by
      calc Matrix.trace ((P t)ᵀ * C)
          = Matrix.trace (((P t)ᵀ * C)ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (C * P t) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hC_sym t]
        _ = Matrix.trace (P t * C) := Matrix.trace_mul_comm _ _
    have hlin : Matrix.trace (((P t)ᵀ - 1) * C) + Matrix.trace ((1 - P t) * C) = 0 := by
      rw [sub_mul, sub_mul, one_mul, Matrix.trace_sub, Matrix.trace_sub, htr_pt]
      ring
    linarith
  have hcons_d : ∀ t, HasDerivAt (fun s => frobSq (W s) + 2 * Matrix.trace (P s)) 0 t := fun t => by
    have hd := (hnorm_d t).add (htrP_d t)
    convert hd using 1
    exact (hsum_zero t).symm
  refine ⟨hnorm_d, hcons_d, fun t =>
    is_const_of_deriv_eq_zero (fun s => (hcons_d s).differentiableAt)
      (fun s => (hcons_d s).deriv) t 0, ?_⟩
  intro t lamP r B hSigmaMB hP_lb
  set Z := W t * B
  set M := (P t)ᵀ - 1
  have hCeq : W t * SigmaM * (W t)ᵀ = Z * Zᵀ := by
    rw [hSigmaMB]; dsimp only [Z]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hCeq]
  have htr_rhs : Matrix.trace (M * (Z * Zᵀ)) =
      ∑ k : Fin r, ∑ i : Fin m, ∑ j : Fin m, Z i k * M i j * Z j k := by
    calc Matrix.trace (M * (Z * Zᵀ))
        = Matrix.trace ((M * Z) * Zᵀ) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (Zᵀ * (M * Z)) := Matrix.trace_mul_comm _ _
      _ = ∑ k : Fin r, ∑ i : Fin m, ∑ j : Fin m, Z i k * M i j * Z j k := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have htr_lhs : Matrix.trace (Z * Zᵀ) = ∑ k : Fin r, ∑ i : Fin m, (Z i k) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hcol : (lamP - 1) * Matrix.trace (Z * Zᵀ) ≤ Matrix.trace (M * (Z * Zᵀ)) := by
    rw [htr_lhs, htr_rhs, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hP_lb (fun i => Z i k)
  linarith

/-- Exact scalar/eigenmode BYOL anti-collapse invariant `p t + w t ^ 2 / 2 = C` (`ẇ = (p-1)σw`,
`ṗ = (1-p)σw²`): strictly growing `w²` for `p > 1`, and uniform anti-collapse floor
`w(t)² > 2(C - 1) > 0` whenever `C > 1` and `p(t) < 1`. -/
theorem byol_eigenmode_anticollapse (w p : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hw : ∀ t, HasDerivAt w ((p t - 1) * σ * w t) t)
    (hp : ∀ t, HasDerivAt p ((1 - p t) * σ * w t ^ 2) t) :
    (∀ t, p t + w t ^ 2 / 2 = p 0 + w 0 ^ 2 / 2) ∧
    (∀ t, HasDerivAt (fun s => w s ^ 2) (2 * (p t - 1) * σ * w t ^ 2) t) ∧
    (∀ t, 1 < p t → w t ≠ 0 → 0 < 2 * (p t - 1) * σ * w t ^ 2) ∧
    (∀ t, 1 < p 0 + w 0 ^ 2 / 2 → p t < 1 → 2 * (p 0 + w 0 ^ 2 / 2 - 1) < w t ^ 2) := by
  have hinv_d : ∀ t, HasDerivAt (fun s => p s + w s ^ 2 / 2) 0 t := fun t => by
    have h1 := ((hw t).pow 2).div_const 2
    have h2 := (hp t).add h1
    convert h2 using 1; ring
  have hinv : ∀ t, p t + w t ^ 2 / 2 = p 0 + w 0 ^ 2 / 2 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hinv_d s).differentiableAt)
      (fun s => (hinv_d s).deriv) t 0
  have hw2_d : ∀ t, HasDerivAt (fun s => w s ^ 2) (2 * (p t - 1) * σ * w t ^ 2) t := fun t => by
    convert (hw t).pow 2 using 1; ring
  refine ⟨hinv, hw2_d, fun t hp1 hwn => by
    have hp' : 0 < p t - 1 := sub_pos.mpr hp1
    have hw' : 0 < w t ^ 2 := sq_pos_of_ne_zero hwn
    positivity, fun t hC hplt => by linarith [hinv t]⟩

/-! ### Theorem 4: Concrete `K = 3` Simplex ETF, `ℝ¹` Collapse & `2×2` BYOL Witnesses -/

/-- Concrete witnesses: (1) `K = 3` regular Simplex ETF in `ℝ²` attains `6 exp(-1/(2τ))`
while collapsed `ℝ¹` prototypes are strictly suboptimal for all `τ > 0`;
(2) `2×2` BYOL (`SigmaM = diag(2, 1/2)`, `P(0) = diag(3/2, 1/2)`, `W(0) = I₂`) locks conservation
`‖W‖_F² + 2 tr P = 6`, net growth `d/dt ‖W‖_F² = 3/2 > 0`, principal-mode growth `2 > 0`,
and weak-mode decay `-1/2 < 0`. -/
theorem contrastive_etf_byol_d36_witness :
    let e2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
    let uETF : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![e2 (1, 0), e2 (-1 / 2, Real.sqrt 3 / 2), e2 (-1 / 2, -(Real.sqrt 3 / 2))]
    let uCol : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]]
    let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let P0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 2, 1 / 2]
    let W0 : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ i, ‖uETF i‖ = 1) ∧
    (∀ τ : ℝ, 0 < τ → uniformity uETF τ = 6 * Real.exp (-(1 / (2 * τ)))) ∧
    (∀ τ : ℝ, 0 < τ → 6 * Real.exp (-(1 / (2 * τ))) < uniformity uCol τ) ∧
    frobSq W0 + 2 * Matrix.trace P0 = 6 ∧
    2 * Matrix.trace ((P0ᵀ - 1) * (W0 * SigmaM * W0ᵀ)) = 3 / 2 ∧
    (2 * (P0 0 0 - 1) * SigmaM 0 0 * (W0 0 0) ^ 2 = 2) ∧
    (2 * (P0 1 1 - 1) * SigmaM 1 1 * (W0 1 1) ^ 2 = -(1 / 2)) := by
  intro e2 uETF uCol SigmaM P0 W0
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_e2 : ∀ a b : ℝ, ‖e2 (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [EuclideanSpace.norm_sq_eq]; simp [e2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hinner_e2 : ∀ a b c d : ℝ, ⟪e2 (a, b), e2 (c, d)⟫ = a * c + b * d := fun a b c d => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e2, dotProduct, Fin.sum_univ_two]; ring
  have hu_norm : ∀ i : Fin 3, ‖uETF i‖ = 1 := fun i => by
    have hsq : ‖uETF i‖ ^ 2 = 1 := by
      fin_cases i <;> simp only [uETF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hnorm_e2]
      · norm_num
      · ring_nf; rw [hs3]; norm_num
      · ring_nf; rw [hs3]; norm_num
    nlinarith [norm_nonneg (uETF i)]
  have hu_etf : ∀ i j : Fin 3, i ≠ j → ⟪uETF i, uETF j⟫ = -(1 / ((3 : ℝ) - 1)) := fun i j hne => by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hne
    all_goals simp only [uETF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hinner_e2]
    all_goals ring_nf
    all_goals try rw [hs3]
    all_goals norm_num
  have hcol_norm : ∀ i : Fin 3, ‖uCol i‖ = 1 := fun i => by
    have hsq : ‖uCol i‖ ^ 2 = 1 := by
      fin_cases i <;> rw [EuclideanSpace.norm_sq_eq] <;> simp [uCol]
    nlinarith [norm_nonneg (uCol i)]
  refine ⟨hu_norm, fun τ hτ => ?_, fun τ hτ => ?_, ?_, ?_, ?_, ?_⟩
  · have hT1 := (infonce_alignment_uniformity_and_simplex_etf.{0, 0} (K := 3) (by omega) hτ).2.1 uETF hu_norm
    have hval := hT1.2.1.mpr hu_etf
    norm_num at hval ⊢
    exact hval
  · have hT1 := (infonce_alignment_uniformity_and_simplex_etf.{0, 0} (K := 3) (by omega) hτ).2.1 uCol hcol_norm
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) < 3 - 1 := by
      simp [finrank_euclideanSpace]
    have hlt := hT1.2.2.2 hdim
    norm_num at hlt ⊢
    exact hlt
  · simp [frobSq, Matrix.trace, Matrix.diag, W0, P0, Fin.sum_univ_two]; norm_num
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
      W0, P0, SigmaM, Fin.sum_univ_two]; norm_num
  · simp [P0, SigmaM, W0]; norm_num
  · simp [P0, SigmaM, W0]; norm_num

end TheoryLab.NNSubRiemannian.D36

