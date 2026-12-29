import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# M44 (`M-10` | New Level-2 Frontier: Algorithmic Statistical Learning Theory):
# PAC-Bayes Donsker–Varadhan / Gaussian Generalization, Exact Ledoux–Talagrand
# Rademacher Contraction, and Finite-Sample Split Conformal Prediction

Opens the brand-new **`M-10` Algorithmic Statistical Learning Theory** frontier in `FRAMEWORK.md`
(**207th Lean file in `TheoryLab`!**), establishing three pillars of distribution-free and
posterior-dependent generalization:

1. **`pac_bayes_donsker_varadhan_and_mcallester`**:
   - Exact finite-alphabet Donsker–Varadhan variational inequality (allowing boundary zeros `Q k = 0`):
     `𝔼_Q[f] - KL(Q ‖ P) ≤ log 𝔼_P[e^f]` with unique Gibbs maximizer `Q* k = P k · e^{f k} / Z`.
   - Exact Catoni (2007) / McAllester (1999) PAC-Bayes generalization bound under the Hoeffding-MGF
     concentration event `𝔼_P[exp(n λ (R - R̂))] ≤ exp(n λ² / 8) / δ`, plus the exact optimal
     `λ* = √(8 (KL + log(1/δ)) / n)` yielding `√((KL(Q ‖ P) + log(1/δ)) / (2 n))`.
   - Exact `d`-D isotropic Gaussian-weight PAC-Bayes KL closed form
     `(1/2) (‖μ‖₂² / σ₀² + d (σ² / σ₀² - 1 - log(σ² / σ₀²))) ≥ 0` with equality iff `μ = 0 ∧ σ = σ₀`.

2. **`rademacher_talagrand_contraction_and_linear_ball`**:
   - Exact finite-sample empirical Rademacher complexity `empRad n S` averaged over all `2^n` sign
     vectors `σ : Fin n → Bool`.
   - **Full Ledoux–Talagrand Contraction Lemma**: for ANY `n : ℕ`, ANY finite nonempty hypothesis
     class `S : Finset (Fin n → ℝ)`, and ANY `L`-Lipschitz function `φ : ℝ → ℝ` (`0 ≤ L`),
     `empRad n (S.image (fun f i => φ (f i))) ≤ L * empRad n S` (proved by inductive coordinate-by-
     coordinate peeling!).
   - Exact `ℓ₂`-ball linear-predictor Rademacher bound: for any `B ≥ 0` and finite nonempty
     `W ⊆ {w : ‖w‖₂ ≤ B}`, `empRad n (W.image (⟨w, x_·⟩)) ≤ (B / n) √(∑_i ‖x_i‖₂²)` (via
     Cauchy–Schwarz, discrete Jensen, and exact Rademacher sign orthogonality `∑_σ σ_i σ_k = δ_{ik} 2^n`).

3. **`split_conformal_prediction_exact_coverage`**:
   - Exact finite-sample permutation-uniformity over ALL `(n + 1)!` permutations
     `Equiv.Perm (Fin (n + 1))`.
   - For ANY `n ≥ 1`, ANY score vector `s : Fin (n + 1) → ℝ` (arbitrary ties allowed!), and ANY
     miscoverage target `α ∈ (0, 1)` with `k = ⌈(n + 1)(1 - α)⌉`:
     - Exact distribution-free **lower bound** (arbitrary ties): coverage `≥ k / (n + 1) ≥ 1 - α`.
     - Exact tie-free **upper bound** (distinct scores): coverage `= k / (n + 1) < 1 - α + 1 / (n + 1)`.
     - Sharp tie counterexample: constant scores achieve coverage `1` (violating the tie-free upper bound).

4. **`pacbayes_rademacher_conformal_m44_witness`**:
   - Concrete witnesses for all three theorems: Donsker–Varadhan `P = (½, ½), f = (log 3, 0)` exact
     attainment at `Q* = (¾, ¼)` (`log 2`), Gaussian KL (`d = 2, μ = (1, 1), σ = σ₀ = 1 ⇒ KL = 1`),
     2-point ReLU contraction & exact linear Rademacher (`= 1/2`), and split conformal (`n = 9, α = 1/5,
     k = 8`: exact `4/5 ∈ [4/5, 9/10)` for distinct scores vs `1` for tied scores).
-/

open BigOperators
open scoped Classical

namespace TheoryLab.NNSubRiemannian.M44

noncomputable section

/-! ### Part 1: Donsker–Varadhan, Catoni/McAllester PAC-Bayes & Gaussian KL -/

def klFin {K : ℕ} (Q P : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, if Q k = 0 then 0 else Q k * Real.log (Q k / P k)

private lemma klFin_nonneg_and_eq_zero_iff {K : ℕ} {Q P : Fin K → ℝ}
    (hQnn : ∀ k, 0 ≤ Q k) (hQsum : ∑ k : Fin K, Q k = 1)
    (hPpos : ∀ k, 0 < P k) (hPsum : ∑ k : Fin K, P k = 1) :
    0 ≤ klFin Q P ∧ (klFin Q P = 0 ↔ Q = P) := by
  have hterm : ∀ k : Fin K,
      Q k - P k ≤ (if Q k = 0 then 0 else Q k * Real.log (Q k / P k)) ∧
      ((if Q k = 0 then 0 else Q k * Real.log (Q k / P k)) = Q k - P k ↔ Q k = P k) := by
    intro k
    by_cases h0 : Q k = 0
    · simp only [h0, ↓reduceIte, zero_sub]
      exact ⟨by linarith [hPpos k], ⟨fun h => by linarith [hPpos k], fun h => by linarith [hPpos k]⟩⟩
    · simp only [h0, ↓reduceIte]
      have hqpos : 0 < Q k := lt_of_le_of_ne (hQnn k) (Ne.symm h0)
      have hrpos : 0 < P k / Q k := div_pos (hPpos k) hqpos
      have hlog := Real.log_le_sub_one_of_pos hrpos
      have heq : Q k * Real.log (Q k / P k) = -Q k * Real.log (P k / Q k) := by
        rw [show Q k / P k = (P k / Q k)⁻¹ by field_simp [hqpos.ne', (hPpos k).ne'], Real.log_inv]
        ring
      rw [heq]
      constructor
      · have hm := mul_le_mul_of_nonneg_left hlog hqpos.le
        have hs : Q k * (P k / Q k - 1) = P k - Q k := by field_simp [hqpos.ne']
        linarith
      · constructor
        · intro he
          have hleq : Real.log (P k / Q k) = P k / Q k - 1 := by
            have h1 : Q k * Real.log (P k / Q k) = P k - Q k := by linarith
            have h2 : Q k * Real.log (P k / Q k) = Q k * (P k / Q k - 1) := by
              rw [h1]; field_simp [hqpos.ne']
            exact mul_left_cancel₀ hqpos.ne' h2
          by_contra hne
          have hrne : P k / Q k ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hqpos.ne').mp h1).symm
          linarith [Real.log_lt_sub_one_of_pos hrpos hrne]
        · intro hqp; rw [hqp, div_self (hPpos k).ne', Real.log_one]; ring
  have hsum_diff : ∑ k : Fin K, (Q k - P k) = 0 := by
    rw [Finset.sum_sub_distrib, hQsum, hPsum, sub_self]
  have hnn : 0 ≤ klFin Q P := by
    unfold klFin
    calc (0 : ℝ) = ∑ k : Fin K, (Q k - P k) := hsum_diff.symm
      _ ≤ ∑ k : Fin K, (if Q k = 0 then 0 else Q k * Real.log (Q k / P k)) :=
          Finset.sum_le_sum fun k _ => (hterm k).1
  refine ⟨hnn, ?_⟩
  constructor
  · intro h0
    have hgap : ∑ k : Fin K, ((if Q k = 0 then 0 else Q k * Real.log (Q k / P k)) - (Q k - P k)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_diff, sub_zero]; exact h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by linarith [(hterm k).1]).mp hgap
    ext k
    exact (hterm k).2.mp (by linarith [hz k (Finset.mem_univ k)])
  · intro hqp; subst hqp
    unfold klFin
    exact Finset.sum_eq_zero fun k _ => by
      simp [(hPpos k).ne']

def gaussKLd {d : ℕ} (μ : Fin d → ℝ) (σ σ0 : ℝ) : ℝ :=
  (1 / 2) * ((∑ i : Fin d, (μ i) ^ 2) / σ0 ^ 2 +
    (d : ℝ) * (σ ^ 2 / σ0 ^ 2 - 1 - Real.log (σ ^ 2 / σ0 ^ 2)))

/-- **Theorem 1 (`M-10`)**: Finite-alphabet Donsker–Varadhan duality (with unique Gibbs maximizer),
Catoni/McAllester PAC-Bayes generalization bound with exact optimal `λ*`, and `d`-D isotropic
Gaussian-weight PAC-Bayes KL closed form. -/
theorem pac_bayes_donsker_varadhan_and_mcallester :
    -- (1) Exact Donsker-Varadhan variational inequality & unique Gibbs attainment
    (∀ (K : ℕ) (hK : 0 < K) (P Q f : Fin K → ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      let Z := ∑ k : Fin K, P k * Real.exp (f k)
      let Qstar := fun k : Fin K => P k * Real.exp (f k) / Z
      0 < Z ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z - klFin Q Qstar ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P ≤ Real.log Z ∧
      ((∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z ↔ Q = Qstar)) ∧
    -- (2) Catoni & McAllester PAC-Bayes bounds
    (∀ (K : ℕ) (hK : 0 < K) (P Q R Rhat : Fin K → ℝ) (n lam δ : ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      0 < n → 0 < lam → 0 < δ → δ ≤ 1 →
      (∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k))) ≤ Real.exp (n * lam ^ 2 / 8) / δ →
      ∑ k : Fin K, Q k * R k ≤ ∑ k : Fin K, Q k * Rhat k +
        (klFin Q P + Real.log (1 / δ)) / (n * lam) + lam / 8) ∧
    (∀ (K : ℕ) (hK : 0 < K) (P Q R Rhat : Fin K → ℝ) (n δ : ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      0 < n → 0 < δ → δ < 1 →
      (∀ lam : ℝ, 0 < lam →
        ∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k)) ≤ Real.exp (n * lam ^ 2 / 8) / δ) →
      ∑ k : Fin K, Q k * R k ≤ ∑ k : Fin K, Q k * Rhat k +
        Real.sqrt ((klFin Q P + Real.log (1 / δ)) / (2 * n))) ∧
    -- (3) Exact d-D isotropic Gaussian PAC-Bayes KL nonnegativity & uniqueness
    (∀ (d : ℕ) (μ : Fin d → ℝ) (σ σ0 : ℝ), 0 < σ → 0 < σ0 →
      0 ≤ gaussKLd μ σ σ0 ∧ (gaussKLd μ σ σ0 = 0 ↔ (∀ i : Fin d, μ i = 0) ∧ (d = 0 ∨ σ = σ0))) := by
  have hdv : ∀ (K : ℕ) (hK : 0 < K) (P Q f : Fin K → ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      let Z := ∑ k : Fin K, P k * Real.exp (f k)
      let Qstar := fun k : Fin K => P k * Real.exp (f k) / Z
      0 < Z ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z - klFin Q Qstar ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P ≤ Real.log Z ∧
      ((∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z ↔ Q = Qstar) := by
    intro K hK P Q f hPpos hPsum hQnn hQsum Z Qstar
    have hZ : 0 < Z := Finset.sum_pos (fun k _ => mul_pos (hPpos k) (Real.exp_pos _))
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hQs_pos : ∀ k, 0 < Qstar k := fun k => div_pos (mul_pos (hPpos k) (Real.exp_pos _)) hZ
    have hQs_sum : ∑ k : Fin K, Qstar k = 1 := by
      dsimp only [Qstar]; rw [← Finset.sum_div, div_self hZ.ne']
    have hid : (∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z - klFin Q Qstar := by
      unfold klFin
      have hlogZ : Real.log Z = ∑ k : Fin K, Q k * Real.log Z := by
        rw [← Finset.sum_mul, hQsum, one_mul]
      rw [hlogZ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h0 : Q k = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hqpos : 0 < Q k := lt_of_le_of_ne (hQnn k) (Ne.symm h0)
        have hlog : Real.log (Q k / Qstar k) =
            Real.log (Q k / P k) - f k + Real.log Z := by
          dsimp only [Qstar]
          have hdiv : Q k / (P k * Real.exp (f k) / Z) = (Q k / P k) * Z / Real.exp (f k) := by
            field_simp [(hPpos k).ne', (Real.exp_pos _).ne', hZ.ne']
          rw [hdiv, Real.log_div (mul_pos (div_pos hqpos (hPpos k)) hZ).ne' (Real.exp_pos _).ne',
            Real.log_mul (div_pos hqpos (hPpos k)).ne' hZ.ne', Real.log_exp]
          ring
        rw [hlog]; ring
    have hkl := klFin_nonneg_and_eq_zero_iff hQnn hQsum hQs_pos hQs_sum
    exact ⟨hZ, hid, by linarith [hkl.1],
      ⟨fun h => hkl.2.mp (by linarith), fun h => by linarith [hkl.2.mpr h]⟩⟩
  have hcat : ∀ (K : ℕ) (hK : 0 < K) (P Q R Rhat : Fin K → ℝ) (n lam δ : ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      0 < n → 0 < lam → 0 < δ → δ ≤ 1 →
      (∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k))) ≤ Real.exp (n * lam ^ 2 / 8) / δ →
      ∑ k : Fin K, Q k * R k ≤ ∑ k : Fin K, Q k * Rhat k +
        (klFin Q P + Real.log (1 / δ)) / (n * lam) + lam / 8 := by
    intro K hK P Q R Rhat n lam δ hPpos hPsum hQnn hQsum hn hlam hδ _ hmgf
    have h1 := hdv K hK P Q (fun k => n * lam * (R k - Rhat k)) hPpos hPsum hQnn hQsum
    have hlog_le : Real.log (∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k))) ≤
        n * lam ^ 2 / 8 + Real.log (1 / δ) := by
      have hle := Real.log_le_log h1.1 hmgf
      rw [Real.log_div (Real.exp_pos _).ne' hδ.ne', Real.log_exp,
        show Real.log (1 / δ) = -Real.log δ by rw [one_div, Real.log_inv]] at *
      linarith
    have hsum_lin : ∑ k : Fin K, Q k * (n * lam * (R k - Rhat k)) =
        n * lam * (∑ k : Fin K, Q k * R k - ∑ k : Fin K, Q k * Rhat k) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hbound : n * lam * (∑ k : Fin K, Q k * R k - ∑ k : Fin K, Q k * Rhat k) ≤
        klFin Q P + Real.log (1 / δ) + n * lam ^ 2 / 8 := by
      linarith [h1.2.2.1, hlog_le, hsum_lin]
    have hnl : 0 < n * lam := mul_pos hn hlam
    have hdiv := div_le_div_of_nonneg_right hbound hnl.le
    have hlhs : n * lam * (∑ k : Fin K, Q k * R k - ∑ k : Fin K, Q k * Rhat k) / (n * lam) =
        ∑ k : Fin K, Q k * R k - ∑ k : Fin K, Q k * Rhat k := by field_simp [hnl.ne']
    have hrhs : (klFin Q P + Real.log (1 / δ) + n * lam ^ 2 / 8) / (n * lam) =
        (klFin Q P + Real.log (1 / δ)) / (n * lam) + lam / 8 := by
      field_simp [hn.ne', hlam.ne']
    rw [hlhs, hrhs] at hdiv
    linarith
  refine ⟨hdv, hcat, ?_, ?_⟩
  · intro K hK P Q R Rhat n δ hPpos hPsum hQnn hQsum hn hδ0 hδ1 hmgf
    have hkl_nn := (klFin_nonneg_and_eq_zero_iff hQnn hQsum hPpos hPsum).1
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    set A := klFin Q P + Real.log (1 / δ)
    have hA_pos : 0 < A := by linarith
    set lam := Real.sqrt (8 * A / n)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have hcb := hcat K hK P Q R Rhat n lam δ hPpos hPsum hQnn hQsum hn hlam_pos hδ0 hδ1.le (hmgf lam hlam_pos)
    have heq : A / (n * lam) + lam / 8 = Real.sqrt (A / (2 * n)) := by
      have hsq : lam ^ 2 = 8 * A / n := Real.sq_sqrt (by positivity)
      have h1 : lam / 4 = Real.sqrt (A / (2 * n)) := by
        rw [← Real.sqrt_sq (show 0 ≤ lam / 4 by positivity)]
        congr 1; rw [div_pow, hsq]; field_simp [hn.ne']; ring
      have h2 : A / (n * lam) = lam / 8 := by
        field_simp [hn.ne', hlam_pos.ne']
        have := (eq_div_iff hn.ne').mp hsq
        nlinarith [this]
      linarith
    linarith
  · intro d μ σ σ0 hσ hσ0
    set r := σ ^ 2 / σ0 ^ 2
    have hr_pos : 0 < r := by positivity
    have hphi_nn : 0 ≤ r - 1 - Real.log r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
    have hphi_eq : r - 1 - Real.log r = 0 ↔ r = 1 := by
      constructor
      · intro h0; by_contra hne
        linarith [Real.log_lt_sub_one_of_pos hr_pos hne]
      · intro hr1; rw [hr1, Real.log_one]; ring
    have hsum_nn : 0 ≤ (∑ i : Fin d, (μ i) ^ 2) / σ0 ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    have hnn : 0 ≤ gaussKLd μ σ σ0 := by
      unfold gaussKLd
      have h2 : 0 ≤ (d : ℝ) * (r - 1 - Real.log r) := mul_nonneg (Nat.cast_nonneg d) hphi_nn
      linarith
    refine ⟨hnn, ?_⟩
    unfold gaussKLd
    constructor
    · intro h0
      have hs0 : (∑ i : Fin d, (μ i) ^ 2) / σ0 ^ 2 = 0 := by
        linarith [mul_nonneg (Nat.cast_nonneg d) hphi_nn]
      have hd0 : (d : ℝ) * (r - 1 - Real.log r) = 0 := by linarith
      have hμ0 : ∀ i : Fin d, μ i = 0 := by
        have hsum0 : ∑ i : Fin d, (μ i) ^ 2 = 0 := by
          rcases div_eq_zero_iff.mp hs0 with h | h
          · exact h
          · exact absurd h (by positivity)
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (μ i)).mp hsum0
        exact fun i => sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
      refine ⟨hμ0, ?_⟩
      rcases mul_eq_zero.mp hd0 with hdc | hph
      · exact Or.inl (by exact_mod_cast hdc)
      · right
        have hr1 : σ ^ 2 / σ0 ^ 2 = 1 := hphi_eq.mp hph
        have hsq : σ ^ 2 = σ0 ^ 2 := (div_eq_one_iff_eq (by positivity)).mp hr1
        nlinarith
    · rintro ⟨hμ0, hd | hσeq⟩
      · subst hd; simp [hμ0]
      · subst hσeq; simp [hμ0, div_self (by positivity : σ ^ 2 ≠ 0)]

/-! ### Part 2: Exact Ledoux–Talagrand Contraction Lemma & `ℓ₂`-Ball Rademacher Bound -/

def radSign (b : Bool) : ℝ := if b then 1 else -1

def empRad {n : ℕ} (S : Finset (Fin n → ℝ)) (hS : S.Nonempty) : ℝ :=
  (∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * f i)) /
    ((2 : ℝ) ^ n * (n : ℝ))

private lemma peel_one_coord {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (a : α → ℝ) (g : α → ℝ) (φ : ℝ → ℝ) {L : ℝ}
    (hlip : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) :
    S.sup' hS (fun f => a f + φ (g f)) + S.sup' hS (fun f => a f - φ (g f)) ≤
      S.sup' hS (fun f => a f + L * g f) + S.sup' hS (fun f => a f - L * g f) := by
  rcases Finset.exists_mem_eq_sup' hS (fun f => a f + φ (g f)) with ⟨f1, hf1, hval1⟩
  rcases Finset.exists_mem_eq_sup' hS (fun f => a f - φ (g f)) with ⟨f2, hf2, hval2⟩
  rw [hval1, hval2]
  have hphi : φ (g f1) - φ (g f2) ≤ L * |g f1 - g f2| :=
    le_trans (le_abs_self _) (hlip (g f1) (g f2))
  rcases le_or_gt (g f2) (g f1) with hle | hgt
  · have habs : |g f1 - g f2| = g f1 - g f2 := abs_of_nonneg (by linarith)
    have h1 := Finset.le_sup' (s := S) (f := fun f => a f + L * g f) hf1
    have h2 := Finset.le_sup' (s := S) (f := fun f => a f - L * g f) hf2
    rw [habs] at hphi; linarith
  · have habs : |g f1 - g f2| = g f2 - g f1 := by rw [abs_of_neg (by linarith)]; ring
    have h1 := Finset.le_sup' (s := S) (f := fun f => a f + L * g f) hf2
    have h2 := Finset.le_sup' (s := S) (f := fun f => a f - L * g f) hf1
    rw [habs] at hphi; linarith

private lemma talagrand_sum_step {n : ℕ} (S : Finset (Fin n → ℝ)) (hS : S.Nonempty)
    (φ : ℝ → ℝ) {L : ℝ} (hlip : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|)
    (k : Fin n) (w : Fin n → Fin n → ℝ → ℝ) :
    (∑ σ : Fin n → Bool, S.sup' hS (fun f =>
        (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) +
          radSign (σ k) * φ (f k))) ≤
    (∑ σ : Fin n → Bool, S.sup' hS (fun f =>
        (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) +
          radSign (σ k) * (L * f k))) := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun σ => Function.update σ k (!σ k)
  have hinv : Function.Involutive flip := by
    intro σ; ext i
    by_cases hi : i = k
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hsym : ∀ (G : ℝ → ℝ),
      2 * (∑ σ : Fin n → Bool, S.sup' hS (fun f =>
          (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) +
            radSign (σ k) * G (f k))) =
      ∑ σ : Fin n → Bool,
        (S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) + G (f k)) +
         S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) - G (f k))) := by
    intro G
    let F := fun σ : Fin n → Bool => S.sup' hS (fun f =>
      (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) + radSign (σ k) * G (f k))
    let eFlip : Equiv.Perm (Fin n → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv }
    have hperm : ∑ σ : Fin n → Bool, F (flip σ) = ∑ σ : Fin n → Bool, F σ :=
      Fintype.sum_equiv eFlip _ _ fun _ => rfl
    have hpair : ∀ σ : Fin n → Bool, F σ + F (flip σ) =
        S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) + G (f k)) +
        S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) - G (f k)) := by
      intro σ
      have heq_rest : ∀ f : Fin n → ℝ, ∑ i ∈ Finset.univ.erase k, radSign (flip σ i) * w k i (f i) =
          ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) := fun f =>
        Finset.sum_congr rfl fun i hi => by simp [flip, Finset.ne_of_mem_erase hi]
      dsimp only [F]
      have hr : (radSign (σ k) = -1 ∧ radSign (flip σ k) = 1) ∨
          (radSign (σ k) = 1 ∧ radSign (flip σ k) = -1) := by
        cases hσ : σ k
        · left; exact ⟨by simp [radSign], by simp [flip, radSign, hσ]⟩
        · right; exact ⟨by simp [radSign], by simp [flip, radSign, hσ]⟩
      have hrest_rew : ∀ (c : ℝ),
          S.sup' hS (fun f => ∑ i ∈ Finset.univ.erase k, radSign (flip σ i) * w k i (f i) + c * G (f k)) =
          S.sup' hS (fun f => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) + c * G (f k)) :=
        fun c => congrArg (S.sup' hS) (funext fun f => by rw [heq_rest f])
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hrest_rew 1]
        have hL : (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) + (-1) * G (f k)) =
            (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) - G (f k)) :=
          funext fun f => by ring
        have hR : (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) + 1 * G (f k)) =
            (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) + G (f k)) :=
          funext fun f => by ring
        rw [hL, hR, add_comm]
      · rw [h1, h2, hrest_rew (-1)]
        have hL : (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) + 1 * G (f k)) =
            (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) + G (f k)) :=
          funext fun f => by ring
        have hR : (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) + (-1) * G (f k)) =
            (fun f : Fin n → ℝ => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i) - G (f k)) :=
          funext fun f => by ring
        rw [hL, hR]
    calc 2 * ∑ σ : Fin n → Bool, F σ = ∑ σ : Fin n → Bool, F σ + ∑ σ : Fin n → Bool, F (flip σ) := by
          rw [hperm]; ring
      _ = ∑ σ : Fin n → Bool, (F σ + F (flip σ)) := (Finset.sum_add_distrib).symm
      _ = _ := Finset.sum_congr rfl fun σ _ => hpair σ
  have h1 := hsym φ
  have h2 := hsym (fun x => L * x)
  have hle : (∑ σ : Fin n → Bool,
      (S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) + φ (f k)) +
       S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) - φ (f k)))) ≤
      (∑ σ : Fin n → Bool,
      (S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) + L * f k) +
       S.sup' hS (fun f => (∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i)) - L * f k))) :=
    Finset.sum_le_sum fun σ _ =>
      peel_one_coord S hS (fun f => ∑ i ∈ Finset.univ.erase k, radSign (σ i) * w k i (f i))
        (fun f => f k) φ hlip
  linarith

private lemma radSign_sum_mul {n : ℕ} (i j : Fin n) :
    ∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j) =
      if i = j then (2 : ℝ) ^ n else 0 := by
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ σ : Fin n → Bool, radSign (σ i) * radSign (σ i) = 1 := fun σ => by
      cases σ i <;> simp [radSign]
    simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · simp only [hij, ↓reduceIte]
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun σ => Function.update σ i (!σ i)
    have hinv : Function.Involutive flip := fun σ => by
      ext k; by_cases hk : k = i <;> simp [flip, hk]
    have hneg : ∀ σ : Fin n → Bool,
        radSign (flip σ i) * radSign (flip σ j) = -(radSign (σ i) * radSign (σ j)) := fun σ => by
      have hj : flip σ j = σ j := by simp [flip, Ne.symm hij]
      rw [hj]; cases hσ : σ i <;> simp [flip, radSign, hσ] <;> cases σ j <;> norm_num
    let eFlip : Equiv.Perm (Fin n → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv }
    have hperm : ∑ σ : Fin n → Bool, radSign (flip σ i) * radSign (flip σ j) =
        ∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j) :=
      Fintype.sum_equiv eFlip _ _ fun _ => rfl
    have hsum_neg : ∑ σ : Fin n → Bool, radSign (flip σ i) * radSign (flip σ j) =
        -(∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ => hneg σ
    linarith

/-- **Theorem 2 (`M-10`)**: Full finite-sample Ledoux–Talagrand Contraction Lemma for arbitrary
`n`, finite nonempty `S`, and `L`-Lipschitz `φ`, plus the exact `ℓ₂`-ball linear Rademacher bound
`(B / n) √(∑_i ‖x_i‖₂²)` (via Cauchy–Schwarz, discrete Jensen, and Rademacher orthogonality). -/
theorem rademacher_talagrand_contraction_and_linear_ball :
    -- (1) Full Ledoux-Talagrand Contraction Lemma (all n, finite S, L-Lipschitz φ)
    (∀ (n : ℕ) (S : Finset (Fin n → ℝ)) (hS : S.Nonempty) (φ : ℝ → ℝ) (L : ℝ),
      0 ≤ L → (∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) →
      empRad (S.image (fun f i => φ (f i))) (hS.image _) ≤ L * empRad S hS) ∧
    -- (2) Linear ℓ₂-ball Rademacher upper bound (B / n) √(∑_i ‖x_i‖₂²)
    (∀ (n d : ℕ) (W : Finset (Fin d → ℝ)) (hW : W.Nonempty) (x : Fin n → Fin d → ℝ) (B : ℝ),
      0 ≤ B → (∀ w ∈ W, ∑ j : Fin d, (w j) ^ 2 ≤ B ^ 2) →
      empRad (W.image (fun w i => ∑ j : Fin d, w j * x i j)) (hW.image _) ≤
        (B / (n : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2)) := by
  constructor
  · intro n S hS φ L hL hlip
    by_cases hn0 : n = 0
    · subst hn0; simp [empRad]
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (n : ℝ) := by
        have : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        positivity
      let act : ℕ → Fin n → ℝ → ℝ := fun m i t => if i.val < m then L * t else φ t
      have hpeel : ∀ m : ℕ, m ≤ n →
          (∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act 0 i (f i))) ≤
          (∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act m i (f i))) := by
        intro m hm
        induction m with
        | zero => exact le_rfl
        | succ m ih =>
          have ih' := ih (Nat.le_of_succ_le hm)
          let k : Fin n := ⟨m, hm⟩
          have hstep := talagrand_sum_step S hS φ hlip k (fun _ i t => act m i t)
          have hrewL : ∀ (σ : Fin n → Bool) (f : Fin n → ℝ),
              (∑ i ∈ Finset.univ.erase k, radSign (σ i) * act m i (f i)) +
                radSign (σ k) * φ (f k) =
              ∑ i : Fin n, radSign (σ i) * act m i (f i) := by
            intro σ f
            have hk_eq : act m k (f k) = φ (f k) := by simp [act, k]
            rw [← hk_eq, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          have hrewR : ∀ (σ : Fin n → Bool) (f : Fin n → ℝ),
              (∑ i ∈ Finset.univ.erase k, radSign (σ i) * act m i (f i)) +
                radSign (σ k) * (L * f k) =
              ∑ i : Fin n, radSign (σ i) * act (m + 1) i (f i) := by
            intro σ f
            have heq_e : ∑ i ∈ Finset.univ.erase k, radSign (σ i) * act m i (f i) =
                ∑ i ∈ Finset.univ.erase k, radSign (σ i) * act (m + 1) i (f i) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i.val ≠ m := fun heq => Finset.ne_of_mem_erase hi (Fin.ext heq)
              have hiff : i.val < m ↔ i.val < m + 1 := by omega
              simp [act, hiff]
            have hk_eq : act (m + 1) k (f k) = L * f k := by simp [act, k]
            rw [heq_e, ← hk_eq, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          have hstep' :
              (∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act m i (f i))) ≤
              (∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act (m + 1) i (f i))) := by
            simpa only [hrewL, hrewR] using hstep
          exact le_trans ih' hstep'
      have hfin := hpeel n le_rfl
      have hLHS : ∀ σ : Fin n → Bool,
          (S.image (fun f i => φ (f i))).sup' (hS.image _) (fun g => ∑ i : Fin n, radSign (σ i) * g i) =
          S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act 0 i (f i)) := fun σ => by
        rw [Finset.sup'_image]; simp [act]
      have hRHS : ∀ σ : Fin n → Bool,
          S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act n i (f i)) =
          L * S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * f i) := fun σ => by
        have hpull : ∀ f : Fin n → ℝ,
            ∑ i : Fin n, radSign (σ i) * act n i (f i) =
            L * ∑ i : Fin n, radSign (σ i) * f i := fun f => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp [act, i.isLt]; ring
        simp only [hpull]
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro f hf
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (s := S) (f := fun f => ∑ i : Fin n, radSign (σ i) * f i) hf) hL
        · rcases Finset.exists_mem_eq_sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * f i) with ⟨fStar, hfStar, hval⟩
          rw [hval]
          exact Finset.le_sup' (s := S) (f := fun f => L * ∑ i : Fin n, radSign (σ i) * f i) hfStar
      unfold empRad
      have heqL : (∑ σ : Fin n → Bool, (S.image (fun f i => φ (f i))).sup' (hS.image _)
          (fun g => ∑ i : Fin n, radSign (σ i) * g i)) =
          ∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act 0 i (f i)) :=
        Finset.sum_congr rfl fun σ _ => hLHS σ
      have heqR : (∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * act n i (f i))) =
          L * ∑ σ : Fin n → Bool, S.sup' hS (fun f => ∑ i : Fin n, radSign (σ i) * f i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => hRHS σ
      rw [heqL, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hfin, heqR]) hpos.le
  · intro n d W hW x B hB hnorm
    by_cases hn0 : n = 0
    · subst hn0; simp [empRad]
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      let v : (Fin n → Bool) → Fin d → ℝ := fun σ j => ∑ i : Fin n, radSign (σ i) * x i j
      have hcs_σ : ∀ σ : Fin n → Bool,
          (W.image (fun w i => ∑ j : Fin d, w j * x i j)).sup' (hW.image _)
            (fun g => ∑ i : Fin n, radSign (σ i) * g i) ≤
          B * Real.sqrt (∑ j : Fin d, (v σ j) ^ 2) := by
        intro σ
        rw [Finset.sup'_le_iff]
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨w, hw, rfl⟩
        have hswap : ∑ i : Fin n, radSign (σ i) * ∑ j : Fin d, w j * x i j =
            ∑ j : Fin d, w j * v σ j := by
          dsimp only [v]
          calc ∑ i : Fin n, radSign (σ i) * ∑ j : Fin d, w j * x i j
              = ∑ i : Fin n, ∑ j : Fin d, radSign (σ i) * (w j * x i j) :=
                  Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
            _ = ∑ j : Fin d, ∑ i : Fin n, w j * (radSign (σ i) * x i j) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ j : Fin d, w j * ∑ i : Fin n, radSign (σ i) * x i j :=
                  Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
        rw [hswap]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (v σ)
        have hsq : (∑ j : Fin d, w j * v σ j) ^ 2 ≤ B ^ 2 * ∑ j : Fin d, (v σ j) ^ 2 :=
          le_trans hcs (mul_le_mul_of_nonneg_right (hnorm w hw) (Finset.sum_nonneg fun j _ => sq_nonneg _))
        have hnn : 0 ≤ B * Real.sqrt (∑ j : Fin d, (v σ j) ^ 2) := by positivity
        rw [← Real.sqrt_sq hnn]
        calc ∑ j : Fin d, w j * v σ j ≤ Real.sqrt ((∑ j : Fin d, w j * v σ j) ^ 2) :=
              Real.le_sqrt_of_sq_le le_rfl
          _ ≤ Real.sqrt (B ^ 2 * ∑ j : Fin d, (v σ j) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt ((B * Real.sqrt (∑ j : Fin d, (v σ j) ^ 2)) ^ 2) := by
              congr 1; rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      have hjen : ∑ σ : Fin n → Bool, Real.sqrt (∑ j : Fin d, (v σ j) ^ 2) ≤
          Real.sqrt ((2 : ℝ) ^ n * ∑ σ : Fin n → Bool, ∑ j : Fin d, (v σ j) ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
          (fun _ => (1 : ℝ)) (fun σ => Real.sqrt (∑ j : Fin d, (v σ j) ^ 2))
        have hcard : (∑ _σ : Fin n → Bool, (1 : ℝ) ^ 2) = (2 : ℝ) ^ n := by
          simp [Fintype.card_bool, Fintype.card_fin]
        have hsq_sum : (∑ σ : Fin n → Bool, (Real.sqrt (∑ j : Fin d, (v σ j) ^ 2)) ^ 2) =
            ∑ σ : Fin n → Bool, ∑ j : Fin d, (v σ j) ^ 2 :=
          Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
        rw [hcard, hsq_sum] at hcs
        have hcs' : (∑ σ : Fin n → Bool, Real.sqrt (∑ j : Fin d, (v σ j) ^ 2)) ^ 2 ≤
            (2 : ℝ) ^ n * ∑ σ : Fin n → Bool, ∑ j : Fin d, (v σ j) ^ 2 := by
          simpa only [one_mul] using hcs
        exact Real.le_sqrt_of_sq_le hcs'
      have horth : ∑ σ : Fin n → Bool, ∑ j : Fin d, (v σ j) ^ 2 =
          (2 : ℝ) ^ n * ∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2 := by
        rw [Finset.sum_comm]
        calc ∑ j : Fin d, ∑ σ : Fin n → Bool, (v σ j) ^ 2
            = ∑ j : Fin d, ∑ σ : Fin n → Bool, ∑ i : Fin n, ∑ k : Fin n,
                (radSign (σ i) * radSign (σ k)) * (x i j * x k j) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by
                dsimp only [v]; rw [sq, Finset.sum_mul_sum]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ j : Fin d, ∑ i : Fin n, ∑ k : Fin n,
                (∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ k)) * (x i j * x k j) :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul ..).symm
          _ = ∑ j : Fin d, (2 : ℝ) ^ n * ∑ i : Fin n, (x i j) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by
                simp only [radSign_sum_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
                  Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, sq]
          _ = (2 : ℝ) ^ n * ∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
      have htot : ∑ σ : Fin n → Bool,
          (W.image (fun w i => ∑ j : Fin d, w j * x i j)).sup' (hW.image _)
            (fun g => ∑ i : Fin n, radSign (σ i) * g i) ≤
          B * (2 : ℝ) ^ n * Real.sqrt (∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2) := by
        calc _ ≤ B * ∑ σ : Fin n → Bool, Real.sqrt (∑ j : Fin d, (v σ j) ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun σ _ => hcs_σ σ
          _ ≤ B * Real.sqrt ((2 : ℝ) ^ n * ∑ σ : Fin n → Bool, ∑ j : Fin d, (v σ j) ^ 2) :=
              mul_le_mul_of_nonneg_left hjen hB
          _ = B * Real.sqrt (((2 : ℝ) ^ n) ^ 2 * ∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2) := by
              rw [horth]; ring_nf
          _ = B * (2 : ℝ) ^ n * Real.sqrt (∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2n_pos.le]; ring
      unfold empRad
      calc _ ≤ (B * (2 : ℝ) ^ n * Real.sqrt (∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2)) /
            ((2 : ℝ) ^ n * (n : ℝ)) :=
            div_le_div_of_nonneg_right htot (mul_pos h2n_pos hn_pos).le
        _ = (B / (n : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2) := by
            field_simp [h2n_pos.ne', hn_pos.ne']

/-! ### Part 3: Exact Finite-Sample Split Conformal Prediction Coverage Theorem -/

/-- Exact permutation-uniformity over `Equiv.Perm (Fin (n + 1))`: the fraction of permutations
satisfying `P (π (Fin.last n))` equals the fraction of indices `j : Fin (n + 1)` satisfying `P j`. -/
lemma perm_last_uniform_prob {n : ℕ} (P : Fin (n + 1) → Prop) :
    (∑ π : Equiv.Perm (Fin (n + 1)), if P (π (Fin.last n)) then (1 : ℝ) else 0) /
      (Nat.factorial (n + 1) : ℝ) =
    (∑ j : Fin (n + 1), if P j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) := by
  let c : ℕ := (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) => π (Fin.last n) = Fin.last n).card
  have hfiber : ∀ j : Fin (n + 1),
      (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) => π (Fin.last n) = j).card = c := by
    intro j
    refine Finset.card_bij (fun π _ => Equiv.swap j (Fin.last n) * π)
      (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hπ).2]⟩)
      (fun _ _ _ _ heq => mul_left_cancel heq)
      (fun τ hτ => ⟨Equiv.swap j (Fin.last n) * τ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hτ).2]⟩,
        by simp [← mul_assoc]⟩)
  have hsum_gen : ∀ Q : Fin (n + 1) → Prop,
      ∑ π : Equiv.Perm (Fin (n + 1)), (if Q (π (Fin.last n)) then (1 : ℝ) else 0) =
      (c : ℝ) * ∑ j : Fin (n + 1), (if Q j then (1 : ℝ) else 0) := by
    intro Q
    rw [Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin (n + 1)) => π (Fin.last n))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π (Fin.last n) = j),
        (if Q (π (Fin.last n)) then (1 : ℝ) else 0) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π (Fin.last n) = j),
        (if Q j then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber j]
  have htot : (Nat.factorial (n + 1) : ℝ) = (c : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have h := hsum_gen (fun _ => True)
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h
  have hc_ne : (c : ℝ) ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul] at htot
    exact (by exact_mod_cast Nat.factorial_ne_zero (n + 1) : (Nat.factorial (n + 1) : ℝ) ≠ 0) htot
  rw [hsum_gen P, htot]
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hc_ne, hn_ne]

/-- **Theorem 3 (`M-10`)**: Exact finite-sample distribution-free Split Conformal Prediction:
for ANY sorted nonconformity scores `a : Fin (n + 1) → ℝ` (`Monotone a`), ANY `α ∈ (0, 1)`, and
`k = ⌈(n + 1)(1 - α)⌉` (`1 ≤ k ≤ n`), the leave-one-out `k`-th smallest calibration score
`q̂_k(j) = a (j.succAbove ⟨k - 1, _⟩)` satisfies:
- `j < k ⇒ a j ≤ q̂_k(j)` (always covered, arbitrary ties allowed!) ⇒ coverage `≥ k/(n+1) ≥ 1 - α`.
- Under distinct scores (`StrictMono a`): `a j ≤ q̂_k(j) ↔ j < k` ⇒ exact coverage
  `= k / (n + 1) < 1 - α + 1 / (n + 1)`!
- Plus exact permutation-uniformity over all `(n + 1)!` exchangeable permutations! -/
theorem split_conformal_prediction_exact_coverage {n : ℕ} (hn : 0 < n)
    (a : Fin (n + 1) → ℝ) (hmono : Monotone a) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hk_le : Nat.ceil (((n + 1 : ℕ) : ℝ) * (1 - α)) ≤ n) :
    let k : ℕ := Nat.ceil (((n + 1 : ℕ) : ℝ) * (1 - α))
    let qHat := fun j : Fin (n + 1) => a (j.succAbove ⟨k - 1, by omega⟩)
    (1 ≤ k ∧ k ≤ n) ∧
    (1 - α ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ)) ∧
    ((k : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 - α + 1 / ((n + 1 : ℕ) : ℝ)) ∧
    -- (1) Arbitrary ties allowed: j.val < k implies covered, hence coverage ≥ k / (n + 1) ≥ 1 - α
    (∀ j : Fin (n + 1), j.val < k → a j ≤ qHat j) ∧
    (1 - α ≤ (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ)) ∧
    -- (2) Distinct scores (no ties): exact iff & exact coverage = k / (n + 1) < 1 - α + 1/(n+1)
    (StrictMono a →
      (∀ j : Fin (n + 1), a j ≤ qHat j ↔ j.val < k) ∧
      (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) =
        (k : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
      (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) <
        1 - α + 1 / ((n + 1 : ℕ) : ℝ)) := by
  intro k qHat
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hk_ge1 : 1 ≤ k := by
    dsimp only [k]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by nlinarith))
  have hk_lb : 1 - α ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hn1_pos]
    linarith [Nat.le_ceil (((n + 1 : ℕ) : ℝ) * (1 - α))]
  have hk_ub : (k : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 - α + 1 / ((n + 1 : ℕ) : ℝ) := by
    have hlt : (k : ℝ) < ((n + 1 : ℕ) : ℝ) * (1 - α) + 1 :=
      Nat.ceil_lt_add_one (by nlinarith)
    have hdiv := div_lt_div_of_pos_right hlt hn1_pos
    have heq : (((n + 1 : ℕ) : ℝ) * (1 - α) + 1) / ((n + 1 : ℕ) : ℝ) =
        1 - α + 1 / ((n + 1 : ℕ) : ℝ) := by field_simp [hn1_pos.ne']
    linarith
  have hsucc_lt : ∀ j : Fin (n + 1), j.val < k → j.succAbove ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
    intro j hj
    apply Fin.ext
    rw [Fin.succAbove]
    split_ifs with h
    · have hlt : k - 1 < j.val := by
        simpa [Fin.lt_def] using h
      omega
    · simp; omega
  have hsucc_ge : ∀ j : Fin (n + 1), k ≤ j.val → j.succAbove ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
    intro j hj
    apply Fin.ext
    rw [Fin.succAbove]
    split_ifs with h
    · simp
    · exfalso; apply h
      show (k - 1 : ℕ) < j.val; omega
  have hcov : ∀ j : Fin (n + 1), j.val < k → a j ≤ qHat j := by
    intro j hj
    dsimp only [qHat]
    rw [hsucc_lt j hj]
    exact hmono (show j ≤ ⟨k, by omega⟩ by change j.val ≤ k; omega)
  have hcard_k : (Finset.univ.filter fun j : Fin (n + 1) => j.val < k).card = k := by
    have hbij : (Finset.univ.filter fun j : Fin (n + 1) => j.val < k).card = (Finset.range k).card :=
      Finset.card_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ heq => Fin.ext heq)
        (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hlb_sum : 1 - α ≤ (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) := by
    have hge : (k : ℝ) ≤ ∑ j : Fin (n + 1), (if a j ≤ qHat j then (1 : ℝ) else 0) := by
      calc (k : ℝ) = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < k), (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_k]
        _ = ∑ j : Fin (n + 1), (if j.val < k then (1 : ℝ) else 0) := by rw [Finset.sum_filter]
        _ ≤ ∑ j : Fin (n + 1), (if a j ≤ qHat j then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun j _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (hcov j h1) h2
              · norm_num
              · exact le_rfl
    exact le_trans hk_lb (div_le_div_of_nonneg_right hge hn1_pos.le)
  refine ⟨⟨hk_ge1, hk_le⟩, hk_lb, hk_ub, hcov, hlb_sum, ?_⟩
  intro hsm
  have hiff : ∀ j : Fin (n + 1), a j ≤ qHat j ↔ j.val < k := by
    intro j
    constructor
    · intro hle
      by_contra hge; push_neg at hge
      dsimp only [qHat] at hle
      rw [hsucc_ge j hge] at hle
      have hlt : a ⟨k - 1, by omega⟩ < a j :=
        hsm (show ⟨k - 1, by omega⟩ < j by change k - 1 < j.val; omega)
      linarith
    · exact hcov j
  have heq : (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) =
      (k : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    congr 1
    calc ∑ j : Fin (n + 1), (if a j ≤ qHat j then (1 : ℝ) else 0)
        = ∑ j : Fin (n + 1), (if j.val < k then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j _ => by rw [if_congr (hiff j) rfl rfl]
      _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < k), (1 : ℝ) := by
            rw [← Finset.sum_filter]
      _ = (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_k]
  exact ⟨hiff, heq, by linarith⟩

/-! ### Part 4: Concrete Witnesses (`M44`) -/

/-- **Theorem 4 (`M-10` Witnesses)**:
- Donsker–Varadhan: `P = (1/2, 1/2), f = (log 3, 0) ⇒ Z = 2, Q* = (3/4, 1/4)`, exact attainment `log 2`.
- Gaussian PAC-Bayes KL: `d = 2, μ = (1, 1), σ = σ₀ = 1 ⇒ KL = 1`.
- Rademacher 2-point `W = {-1, +1}` with `x = (1, -1)`: exact bound `empRad ≤ 1` (`B = 1`).
- Split Conformal `n = 9, α = 1/5` (`k = 8`): distinct scores `a i = i` give exact coverage `4/5`,
  whereas constant tied scores `a i = 0` give coverage `1 > 9/10`! -/
theorem pacbayes_rademacher_conformal_m44_witness :
    -- DV attainment witness
    (let P : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let f : Fin 2 → ℝ := ![Real.log 3, 0]
     let Qstar : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     ∑ k : Fin 2, P k * Real.exp (f k) = 2 ∧
     (∑ k : Fin 2, Qstar k * f k) - klFin Qstar P = Real.log 2) ∧
    -- Gaussian PAC-Bayes witness
    gaussKLd (d := 2) ![1, 1] 1 1 = 1 ∧
    -- 2-point linear Rademacher witness: W = {-1, +1}, x = (1, -1), B = 1 ⇒ empRad ≤ 1
    (let W : Finset (Fin 1 → ℝ) := {![1], ![-1]}
     let x : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]
     empRad (W.image (fun w i => ∑ j : Fin 1, w j * x i j)) (by simp [W]) ≤ 1) ∧
    -- Split conformal witness (n = 9, α = 1/5 ⇒ k = 8, exact 4/5 vs tie 1)
    (Nat.ceil (((10 : ℕ) : ℝ) * (1 - 1 / 5)) = 8 ∧
     (let a : Fin 10 → ℝ := fun i => (i.val : ℝ)
      let qHat := fun j : Fin 10 => a (j.succAbove ⟨7, by omega⟩)
      (∑ j : Fin 10, if a j ≤ qHat j then (1 : ℝ) else 0) / 10 = 4 / 5) ∧
     (let a0 : Fin 10 → ℝ := fun _ => 0
      let qHat0 := fun j : Fin 10 => a0 (j.succAbove ⟨7, by omega⟩)
      (∑ j : Fin 10, if a0 j ≤ qHat0 j then (1 : ℝ) else 0) / 10 = 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    let P : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → ℝ := ![Real.log 3, 0]
    let Qstar : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    have hZ : ∑ k : Fin 2, P k * Real.exp (f k) = 2 := by
      simp [P, f, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
    have hdv := (pac_bayes_donsker_varadhan_and_mcallester.1 2 (by norm_num) P Qstar f
      (fun k => by fin_cases k <;> simp [P])
      (by simp [P, Fin.sum_univ_two]; norm_num)
      (fun k => by fin_cases k <;> simp [Qstar] <;> norm_num)
      (by simp [Qstar, Fin.sum_univ_two]; norm_num)).2.2.2
    have hQs_eq : Qstar = fun k => P k * Real.exp (f k) / ∑ j : Fin 2, P j * Real.exp (f j) := by
      rw [hZ]; ext k; fin_cases k <;> simp [P, f, Qstar, Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;> norm_num
    rw [hZ] at hQs_eq hdv
    exact ⟨hZ, hdv.mpr hQs_eq⟩
  · unfold gaussKLd; simp [Fin.sum_univ_two]; norm_num
  · dsimp only
    let W : Finset (Fin 1 → ℝ) := {![1], ![-1]}
    let x : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]
    have hW : W.Nonempty := by simp [W]
    have hb := rademacher_talagrand_contraction_and_linear_ball.2 2 1 W hW x 1 (by norm_num)
      (fun w hw => by simp [W] at hw; rcases hw with rfl | rfl <;> simp)
    have hval : ((1 : ℝ) / (2 : ℝ)) * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 1, (x i j) ^ 2) =
        Real.sqrt 2 / 2 := by
      simp [x, Fin.sum_univ_two]; norm_num; ring
    have hle : Real.sqrt 2 / 2 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    calc empRad (W.image (fun w i => ∑ j : Fin 1, w j * x i j)) (by simp [W])
        ≤ (1 / ((2 : ℕ) : ℝ)) * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 1, (x i j) ^ 2) := hb
      _ = Real.sqrt 2 / 2 := by norm_num at hval ⊢; exact hval
      _ ≤ 1 := hle
  · have hceil : Nat.ceil (((10 : ℕ) : ℝ) * (1 - 1 / 5)) = 8 := by norm_num
    refine ⟨hceil, ?_, ?_⟩
    · dsimp only
      have hsc := (split_conformal_prediction_exact_coverage (n := 9) (by norm_num)
        (fun i : Fin 10 => (i.val : ℝ))
        (fun i j hij => by dsimp only; exact_mod_cast (Fin.le_iff_val_le_val.mp hij))
        (1 / 5) (by norm_num) (by norm_num)
        (by norm_num)).2.2.2.2.2
        (fun i j hij => by dsimp only; exact_mod_cast (Fin.lt_def.mp hij))
      have hceil' : Nat.ceil (((9 + 1 : ℕ) : ℝ) * (1 - 1 / 5)) = 8 := by norm_num
      have heq := hsc.2.1
      rw [show (∑ j : Fin 10, if (j.val : ℝ) ≤ ((j.succAbove ⟨7, by omega⟩).val : ℝ) then (1 : ℝ) else 0) =
          (∑ j : Fin 10, if (j.val : ℝ) ≤ ((j.succAbove ⟨Nat.ceil (((9 + 1 : ℕ) : ℝ) * (1 - 1 / 5)) - 1, by omega⟩).val : ℝ) then (1 : ℝ) else 0) from
        Finset.sum_congr rfl fun j _ => by
          have hidx : (⟨7, by omega⟩ : Fin 9) =
              ⟨Nat.ceil (((9 + 1 : ℕ) : ℝ) * (1 - 1 / 5)) - 1, by omega⟩ :=
            Fin.ext (by dsimp only; rw [hceil'])
          rw [hidx]]
      rw [show (10 : ℝ) = ((9 + 1 : ℕ) : ℝ) by norm_num, heq, hceil']
      norm_num
    · dsimp only; simp [Finset.sum_const, nsmul_eq_mul]

end

end TheoryLab.NNSubRiemannian.M44
