import Mathlib
import TheoryLab.NNSubRiemannian.M51CodingBoundsBellTsirelsonAndQuantum

/-!
# M56 (`M-21` | NEW Level-2 Frontier — Opening Tier-21, 251st Lean File!)

Binary Linear Codes & Exact MacWilliams Identity (closing `M-16`'s gap),
Alon's Combinatorial Nullstellensatz + Chevalley–Warning + Cauchy–Davenport (closing `M-17`'s gap),
Le Cam Poisson Approximation + Poisson Stein Identity + Laurent–Massart `χ²_d` Sub-Gamma Tails,
and Efron–Stein Variance Inequality + Paley–Zygmund + Bhatia–Davis.

1. **`macwilliams_and_linear_code_duality`** (cross-module bridge `M56 × M51`):
   - Arbitrary binary linear code `C : Submodule (ZMod 2) (Fin n → ZMod 2)` and dual `dualCode C`.
   - Exact cardinality duality `|C| · |C⊥| = 2^n`, double-dual `dualCode (dualCode C) = C`.
   - Exact bivariate MacWilliams weight-enumerator identity:
     `W_{C⊥}(x, y) = (1 / |C|) * W_C(x + y, x - y)` (and division-free version) for all `x, y : ℝ`.
   - Self-dual invariance `C⊥ = C → |C|^2 = 2^n ∧ |C| * W_C(x, y) = W_C(x + y, x - y)`.
   - Parity-check minimum distance characterization (`M51.HasMinDist (codeFinset (codeOfParity H)) d`
     iff no nonempty subset of `< d` columns of `H` sums to `0`).

2. **`combinatorial_nullstellensatz_chevalley_warning_and_cauchy_davenport`**:
   - Alon's (1999) ideal-membership Nullstellensatz (Theorem 1.1) and Nonvanishing Lemma (Theorem 1.2)
     over ANY field `K` (`f.totalDegree ≤ ∑ t_i`, nonzero `∏ X_i^{t_i}` coeff, `t_i < |S_i|`).
   - Chevalley–Warning Theorem over ANY finite field `F` (`∑ deg f_j < n → ringChar F ∣ |Z|`),
     plus existence of a second/nontrivial zero when one zero exists.
   - Cauchy–Davenport Theorem `min p (|A| + |B| - 1) ≤ |A + B|` for prime `p` and nonempty
     `A, B : Finset (ZMod p)` proved directly as a corollary of Combinatorial Nullstellensatz.

3. **`lecam_poisson_stein_and_laurent_massart`**:
   - Exact Poisson Stein identity characterization: `p = poisPMF lam ↔` bounded Stein identity holds.
   - Le Cam's Poisson approximation `TV(∑ Ber(p_i), Poi(∑ p_i)) ≤ ∑ p_i^2` for all `n` and
     `p_i ∈ [0, 1]` (via exact 1-term coupling `p(1 - e^{-p}) ≤ p^2` + convolution subadditivity).
   - Laurent–Massart (2000) `χ²_d` sub-gamma CGF bounds (both upper and lower tails), exact 1D
     `χ²_1` MGF integral, and genuine `d`-dimensional `N(0, I_d)` `χ²_d` upper/lower tail bounds
     `P(‖X‖² - d ≥ 2√(dx) + 2x) ≤ e^{-x}` and `P(‖X‖² - d ≤ -2√(dx)) ≤ e^{-x}` for all `d, x ≥ 0`.

4. **`efron_stein_paley_zygmund_and_m56_witness`**:
   - Exact Efron–Stein identity `E[Var_i(f)] = ½ E[(f(X) - f(X^{(i)}))²]`, variance inequality
     `Var(f) ≤ ∑_i E[Var_i(f)]` on ANY finite product space `Fin n → α`, and exact additivity
     equality for separable sums `f(x) = ∑_i g_i(x_i)`.
   - Paley–Zygmund inequality and Bhatia–Davis variance inequality (with equality characterization).
   - Concrete witnesses: `[8, 4, 4]_2` extended Hamming self-dual code (`1 + 14 x⁴ y⁴ + y⁸`),
     `ZMod 5` Cauchy–Davenport, Le Cam `(n=10, p=1/100)`, Laurent–Massart `(d=4, x=1)`,
     `max(X₀, X₁)` Efron–Stein (`3/16 < 1/4`), and Bhatia–Davis / Paley–Zygmund `(0, 3)` witness.
-/

namespace TheoryLab.NNSubRiemannian.M56

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

/-! ## Section 1: Binary Linear Codes & Exact MacWilliams Identity -/

section MacWilliams

/-- Hamming weight of a binary vector `u : Fin n → ZMod 2`. -/
def binWt {n : ℕ} (u : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i ≠ 0).card

/-- Bridge between `binWt` and `M51.hammingDist` from `0`. -/
lemma binWt_eq_hammingDist_zero {n : ℕ} (u : Fin n → ZMod 2) :
    binWt u = M51.hammingDist u 0 := by
  simp [binWt, M51.hammingDist]

/-- Over `ZMod 2`, Hamming distance equals weight of the sum. -/
lemma hammingDist_eq_binWt_add {n : ℕ} (u v : Fin n → ZMod 2) :
    M51.hammingDist u v = binWt (u + v) := by
  simp only [M51.hammingDist, binWt]
  congr 1; ext i
  simp only [Pi.add_apply]
  have h : ∀ a b : ZMod 2, a ≠ b ↔ a + b ≠ 0 := by decide
  simpa using (h (u i) (v i))

/-- Additive character `χ : ZMod 2 → ℝ`, mapping `0 ↦ 1` and `1 ↦ -1`. -/
def binChar (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

lemma binChar_zero : binChar 0 = 1 := rfl

lemma binChar_one : binChar 1 = -1 := by
  unfold binChar; rw [if_neg]; decide

lemma binChar_add (a b : ZMod 2) : binChar (a + b) = binChar a * binChar b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  fin_cases a <;> fin_cases b <;> simp [binChar, h11, h10]

/-- Bilinear pairing character `(-1)^{⟪u, v⟫}` on `Fin n → ZMod 2`. -/
def binPair {n : ℕ} (u v : Fin n → ZMod 2) : ℝ :=
  ∏ i : Fin n, binChar (u i * v i)

lemma binPair_eq_binChar_sum {n : ℕ} (s : Finset (Fin n)) (u v : Fin n → ZMod 2) :
    ∏ i ∈ s, binChar (u i * v i) = binChar (∑ i ∈ s, u i * v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binChar_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, binChar_add, ih]

lemma binPair_eq_binChar_dot {n : ℕ} (u v : Fin n → ZMod 2) :
    binPair u v = binChar (dotProduct u v) :=
  binPair_eq_binChar_sum Finset.univ u v

lemma binPair_add_left {n : ℕ} (u₁ u₂ v : Fin n → ZMod 2) :
    binPair (u₁ + u₂) v = binPair u₁ v * binPair u₂ v := by
  simp only [binPair, Pi.add_apply, add_mul, binChar_add, Finset.prod_mul_distrib]

/-- The dual (orthogonal) binary linear code `C⊥`. -/
def dualCode {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∀ u ∈ C, dotProduct u v = 0}
  zero_mem' := fun _ _ => by simp [dotProduct]
  add_mem' := fun hv hw u hu => by
    rw [dotProduct_add, hv u hu, hw u hu, add_zero]
  smul_mem' := fun c _ hv u hu => by
    rw [dotProduct_smul, hv u hu, smul_zero]

/-- Underlying `Finset` of a binary linear code (via classical decidability). -/
noncomputable def codeFinset {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun u => u ∈ C

lemma mem_codeFinset {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → ZMod 2) :
    u ∈ codeFinset C ↔ u ∈ C := by
  classical
  simp [codeFinset]

/-- Exact cardinality of a binary linear code. -/
noncomputable def codeCard {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  (codeFinset C).card

lemma codeCard_pos {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : 0 < codeCard C :=
  Finset.card_pos.mpr ⟨0, (mem_codeFinset C 0).mpr C.zero_mem⟩

/-- Bivariate homogeneous Hamming weight enumerator `W_C(x, y) = ∑_{u ∈ C} x^{n - wt(u)} y^{wt(u)}`. -/
noncomputable def weightEnum {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (x y : ℝ) : ℝ :=
  ∑ u ∈ codeFinset C, x ^ (n - binWt u) * y ^ binWt u

/-- Parity-check linear code `ker(H)` over `ZMod 2`. -/
def codeOfParity {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker H.mulVecLin

/-- Dual character orthogonality over a binary linear code `C`. -/
lemma sum_binPair_code {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2)
    [Decidable (v ∈ dualCode C)] :
    ∑ u ∈ codeFinset C, binPair u v =
      if v ∈ dualCode C then (codeCard C : ℝ) else 0 := by
  classical
  by_cases hv : v ∈ dualCode C
  · rw [if_pos hv]
    have hterm : ∀ u ∈ codeFinset C, binPair u v = 1 := fun u hu => by
      rw [binPair_eq_binChar_dot, hv u ((mem_codeFinset C u).mp hu), binChar_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  · rw [if_neg hv]
    have hex : ∃ u₀ ∈ C, dotProduct u₀ v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv h
    rcases hex with ⟨u₀, hu₀, hne⟩
    have hdot1 : dotProduct u₀ v = 1 := by
      have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact h (dotProduct u₀ v) hne
    have hp1 : binPair u₀ v = -1 := by
      rw [binPair_eq_binChar_dot, hdot1, binChar_one]
    have hneg : ∑ u ∈ codeFinset C, binPair u v = -(∑ u ∈ codeFinset C, binPair u v) := by
      calc ∑ u ∈ codeFinset C, binPair u v
          = ∑ u ∈ codeFinset C, binPair (u + u₀) v := by
              refine Finset.sum_bij (fun u _ => u + u₀) ?_ ?_ ?_ ?_
              · intro u hu
                exact (mem_codeFinset C _).mpr (C.add_mem ((mem_codeFinset C u).mp hu) hu₀)
              · intro u₁ _ u₂ _ h; exact add_right_cancel h
              · intro u hu
                refine ⟨u + u₀, (mem_codeFinset C _).mpr
                  (C.add_mem ((mem_codeFinset C u).mp hu) hu₀), ?_⟩
                ext i; simp only [Pi.add_apply]
                have h : ∀ a b : ZMod 2, a + b + b = a := by decide
                exact h (u i) (u₀ i)
              · intro u _
                dsimp only
                have hu02 : u₀ + u₀ = 0 := by
                  ext i; change u₀ i + u₀ i = 0
                  exact (by decide : ∀ a : ZMod 2, a + a = 0) (u₀ i)
                rw [add_assoc, hu02, add_zero]
        _ = ∑ u ∈ codeFinset C, binPair u v * binPair u₀ v := by
              exact Finset.sum_congr rfl fun u _ => binPair_add_left u u₀ v
        _ = -(∑ u ∈ codeFinset C, binPair u v) := by
              simp_rw [hp1, mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith

/-- Single-vector Hadamard transform identity for the weight enumerator. -/
lemma sum_binPair_weight_term {n : ℕ} (u : Fin n → ZMod 2) (x y : ℝ) :
    ∑ v : Fin n → ZMod 2, binPair u v * (x ^ (n - binWt v) * y ^ binWt v) =
      (x + y) ^ (n - binWt u) * (x - y) ^ binWt u := by
  have hwt_prod : ∀ (w : Fin n → ZMod 2) (a b : ℝ),
      a ^ (n - binWt w) * b ^ binWt w = ∏ i : Fin n, (if w i = 0 then a else b) := by
    intro w a b
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 1
    · congr 1
      have htot := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => w i = 0)
      have h1 : (Finset.univ.filter fun i : Fin n => ¬ w i = 0).card = binWt w := rfl
      simp only [Finset.card_univ, Fintype.card_fin, h1] at htot
      omega
  have hlhs : ∀ v : Fin n → ZMod 2,
      binPair u v * (x ^ (n - binWt v) * y ^ binWt v) =
        ∏ i : Fin n, (binChar (u i * v i) * (if v i = 0 then x else y)) := by
    intro v
    rw [binPair, hwt_prod v x y, Finset.prod_mul_distrib]
  simp_rw [hlhs]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : ZMod 2) =>
    binChar (u i * b) * (if b = 0 then x else y))]
  rw [hwt_prod u (x + y) (x - y)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsum2 : ∀ g : ZMod 2 → ℝ, ∑ b : ZMod 2, g b = g 0 + g 1 := fun g => by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [hsum2]
  have hui := u i
  have hui01 : u i = 0 ∨ u i = 1 := by
    have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact h (u i)
  rcases hui01 with h | h
  · rw [h]; simp [binChar_zero, h10]
  · rw [h]; simp [binChar_zero, binChar_one, h10]; ring

/-- **Theorem 1 (`macwilliams_and_linear_code_duality`)**:
    Exact MacWilliams weight-enumerator identity, cardinality duality `|C| · |C⊥| = 2^n`,
    double-dual `(C⊥)⊥ = C`, self-dual invariance, and parity-check minimum distance `iff`
    (bridged directly to `M51.HasMinDist`). -/
theorem macwilliams_and_linear_code_duality {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∀ x y : ℝ,
      (codeCard C : ℝ) * weightEnum (dualCode C) x y = weightEnum C (x + y) (x - y)) ∧
    (∀ x y : ℝ,
      weightEnum (dualCode C) x y =
        (1 / (codeCard C : ℝ)) * weightEnum C (x + y) (x - y)) ∧
    codeCard C * codeCard (dualCode C) = 2 ^ n ∧
    dualCode (dualCode C) = C ∧
    (dualCode C = C →
      codeCard C ^ 2 = 2 ^ n ∧
      ∀ x y : ℝ, (codeCard C : ℝ) * weightEnum C x y = weightEnum C (x + y) (x - y)) ∧
    (∀ {r : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (d : ℕ),
      M51.HasMinDist (codeFinset (codeOfParity H)) d ↔
        ∀ S : Finset (Fin n), S.Nonempty → S.card < d →
          (∑ i ∈ S, fun k : Fin r => H k i) ≠ 0) := by
  classical
  have hmac : ∀ x y : ℝ,
      (codeCard C : ℝ) * weightEnum (dualCode C) x y = weightEnum C (x + y) (x - y) := by
    intro x y
    calc (codeCard C : ℝ) * weightEnum (dualCode C) x y
        = ∑ v : Fin n → ZMod 2,
            (if v ∈ dualCode C then (codeCard C : ℝ) else 0) *
              (x ^ (n - binWt v) * y ^ binWt v) := by
            simp only [weightEnum, Finset.mul_sum, ite_mul, zero_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext v; simp [mem_codeFinset]
      _ = ∑ v : Fin n → ZMod 2,
            (∑ u ∈ codeFinset C, binPair u v) * (x ^ (n - binWt v) * y ^ binWt v) := by
            refine Finset.sum_congr rfl fun v _ => by rw [sum_binPair_code]
      _ = ∑ v : Fin n → ZMod 2, ∑ u ∈ codeFinset C,
            binPair u v * (x ^ (n - binWt v) * y ^ binWt v) := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
      _ = ∑ u ∈ codeFinset C, ∑ v : Fin n → ZMod 2,
            binPair u v * (x ^ (n - binWt v) * y ^ binWt v) := Finset.sum_comm
      _ = weightEnum C (x + y) (x - y) := by
            simp only [weightEnum]
            exact Finset.sum_congr rfl fun u _ => sum_binPair_weight_term u x y
  have hcard_pos : (0 : ℝ) < (codeCard C : ℝ) := Nat.cast_pos.mpr (codeCard_pos C)
  have hmac_div : ∀ x y : ℝ,
      weightEnum (dualCode C) x y =
        (1 / (codeCard C : ℝ)) * weightEnum C (x + y) (x - y) := by
    intro x y
    rw [← hmac x y]
    field_simp [hcard_pos.ne']
  have hcard_dual : codeCard C * codeCard (dualCode C) = 2 ^ n := by
    have h1 := hmac 1 1
    have hlhs : weightEnum (dualCode C) 1 1 = (codeCard (dualCode C) : ℝ) := by
      simp [weightEnum, codeCard]
    have hrhs : weightEnum C (1 + 1) (1 - 1) = ((2 ^ n : ℕ) : ℝ) := by
      simp only [weightEnum, sub_self]
      have hterm : ∀ u ∈ codeFinset C, (1 + 1 : ℝ) ^ (n - binWt u) * (0 : ℝ) ^ binWt u =
          if u = 0 then (2 : ℝ) ^ n else 0 := by
        intro u _
        by_cases hu : u = 0
        · subst hu
          have hw0 : binWt (0 : Fin n → ZMod 2) = 0 := by simp [binWt]
          simp [hw0]; norm_num
        · have hwpos : 0 < binWt u := by
            rw [binWt_eq_hammingDist_zero]
            exact Nat.pos_of_ne_zero fun h => hu ((M51.hammingDist_eq_zero_iff u 0).mp h)
          rw [zero_pow hwpos.ne', mul_zero, if_neg hu]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        if_pos ((mem_codeFinset C 0).mpr C.zero_mem)]
      push_cast; rfl
    rw [hlhs, hrhs] at h1
    exact_mod_cast h1
  have hdouble : dualCode (dualCode C) = C := by
    have hle : C ≤ dualCode (dualCode C) := fun u hu v hv => by
      rw [dotProduct_comm]; exact hv u hu
    have hsub : codeFinset C ⊆ codeFinset (dualCode (dualCode C)) := fun u hu =>
      (mem_codeFinset _ u).mpr (hle ((mem_codeFinset C u).mp hu))
    have hcard_eq : codeCard C = codeCard (dualCode (dualCode C)) := by
      have h1 : codeCard C * codeCard (dualCode C) = 2 ^ n := hcard_dual
      have h2 : codeCard (dualCode C) * codeCard (dualCode (dualCode C)) = 2 ^ n := by
        calc codeCard (dualCode C) * codeCard (dualCode (dualCode C))
            = (codeCard (dualCode C) : ℕ) * (codeCard (dualCode (dualCode C)) : ℕ) := rfl
          _ = 2 ^ n := by
              -- apply the same cardinality identity to `dualCode C`
              have haux : ∀ (D : Submodule (ZMod 2) (Fin n → ZMod 2)),
                  codeCard D * codeCard (dualCode D) = 2 ^ n := by
                intro D
                have hm : (codeCard D : ℝ) * weightEnum (dualCode D) 1 1 =
                    weightEnum D (1 + 1) (1 - 1) := by
                  calc (codeCard D : ℝ) * weightEnum (dualCode D) 1 1
                      = ∑ v : Fin n → ZMod 2,
                          (if v ∈ dualCode D then (codeCard D : ℝ) else 0) *
                            ((1 : ℝ) ^ (n - binWt v) * (1 : ℝ) ^ binWt v) := by
                          simp only [weightEnum, Finset.mul_sum, ite_mul, zero_mul, ← Finset.sum_filter]
                          refine Finset.sum_congr ?_ (fun _ _ => rfl)
                          ext v; simp [mem_codeFinset]
                    _ = ∑ v : Fin n → ZMod 2,
                          (∑ u ∈ codeFinset D, binPair u v) *
                            ((1 : ℝ) ^ (n - binWt v) * (1 : ℝ) ^ binWt v) := by
                          refine Finset.sum_congr rfl fun v _ => by rw [sum_binPair_code]
                    _ = ∑ u ∈ codeFinset D, ∑ v : Fin n → ZMod 2,
                          binPair u v * ((1 : ℝ) ^ (n - binWt v) * (1 : ℝ) ^ binWt v) := by
                          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
                    _ = weightEnum D (1 + 1) (1 - 1) := by
                          simp only [weightEnum]
                          exact Finset.sum_congr rfl fun u _ => sum_binPair_weight_term u 1 1
                have hl : weightEnum (dualCode D) 1 1 = (codeCard (dualCode D) : ℝ) := by
                  simp [weightEnum, codeCard]
                have hr : weightEnum D (1 + 1) (1 - 1) = ((2 ^ n : ℕ) : ℝ) := by
                  simp only [weightEnum, sub_self]
                  have ht : ∀ u ∈ codeFinset D,
                      (1 + 1 : ℝ) ^ (n - binWt u) * (0 : ℝ) ^ binWt u =
                        if u = 0 then (2 : ℝ) ^ n else 0 := by
                    intro u _
                    by_cases hu : u = 0
                    · subst hu; simp [binWt]; norm_num
                    · have hpos : 0 < binWt u := by
                        rw [binWt_eq_hammingDist_zero]
                        exact Nat.pos_of_ne_zero fun h => hu ((M51.hammingDist_eq_zero_iff u 0).mp h)
                      rw [zero_pow hpos.ne', mul_zero, if_neg hu]
                  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq',
                    if_pos ((mem_codeFinset D 0).mpr D.zero_mem)]
                  push_cast; rfl
                rw [hl, hr] at hm
                exact_mod_cast hm
              exact haux (dualCode C)
      have hpos : 0 < codeCard (dualCode C) := codeCard_pos (dualCode C)
      exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    have hfeq : codeFinset C = codeFinset (dualCode (dualCode C)) :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    ext u
    have := Finset.ext_iff.mp hfeq u
    simpa [mem_codeFinset] using this.symm
  have hself : dualCode C = C →
      codeCard C ^ 2 = 2 ^ n ∧
      ∀ x y : ℝ, (codeCard C : ℝ) * weightEnum C x y = weightEnum C (x + y) (x - y) := by
    intro hsd
    refine ⟨?_, fun x y => by simpa [hsd] using hmac x y⟩
    have := hcard_dual
    rw [hsd, ← sq] at this
    exact this
  have hparity : ∀ {r : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (d : ℕ),
      M51.HasMinDist (codeFinset (codeOfParity H)) d ↔
        ∀ S : Finset (Fin n), S.Nonempty → S.card < d →
          (∑ i ∈ S, fun k : Fin r => H k i) ≠ 0 := by
    intro r H d
    have hmul_eq : ∀ u : Fin n → ZMod 2,
        H.mulVec u = ∑ i ∈ Finset.univ.filter (fun i : Fin n => u i ≠ 0),
          fun k : Fin r => H k i := by
      intro u
      ext k
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h01 : u i = 0 ∨ u i = 1 := by
        have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        exact h (u i)
      rcases h01 with h | h
      · rw [h]; simp
      · rw [h]; simp [h10]
    constructor
    · intro hmd S hSne hScard hsum0
      let u : Fin n → ZMod 2 := fun i => if i ∈ S then 1 else 0
      have hsupp : Finset.univ.filter (fun i : Fin n => u i ≠ 0) = S := by
        ext i; simp [u]
      have hu_mem : u ∈ codeOfParity H := by
        show H.mulVec u = 0
        rw [hmul_eq, hsupp, hsum0]
      have hu_ne : u ≠ 0 := by
        rcases hSne with ⟨i₀, hi₀⟩
        intro h0
        have := congrFun h0 i₀
        simp [u, hi₀] at this
      have hd_le := hmd u ((mem_codeFinset _ u).mpr hu_mem) 0
        ((mem_codeFinset _ 0).mpr (codeOfParity H).zero_mem) hu_ne
      rw [← binWt_eq_hammingDist_zero, binWt, hsupp] at hd_le
      omega
    · intro hcol x hx y hy hxy
      rw [hammingDist_eq_binWt_add]
      set u := x + y
      have hu_mem : u ∈ codeOfParity H :=
        (codeOfParity H).add_mem ((mem_codeFinset _ x).mp hx) ((mem_codeFinset _ y).mp hy)
      have hu_ne : u ≠ 0 := by
        intro h0
        apply hxy
        ext i
        have hi := congrFun h0 i
        simp only [u, Pi.add_apply, Pi.zero_apply] at hi
        have h : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact h (x i) (y i) hi
      set S := Finset.univ.filter (fun i : Fin n => u i ≠ 0)
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hu_ne; ext i
        by_contra hne
        have : i ∈ S := by simp [S]; exact hne
        rw [hemp] at this; simp at this
      by_contra hlt
      push_neg at hlt
      have hsum0 : (∑ i ∈ S, fun k : Fin r => H k i) = 0 := by
        rw [← hmul_eq u]; exact hu_mem
      exact hcol S hSne hlt hsum0
  exact ⟨hmac, hmac_div, hcard_dual, hdouble, hself, hparity⟩

end MacWilliams

/-! ## Section 2: Alon's Combinatorial Nullstellensatz, Chevalley–Warning & Cauchy–Davenport -/

section Nullstellensatz

/-- Self-contained variable-peeling homomorphism `K[X₀, ..., Xₙ] →+* (K[X₁, ..., Xₙ])[T]`. -/
private noncomputable def peelVar {K : Type*} [CommRing K] {n : ℕ} :
    MvPolynomial (Fin (n + 1)) K →+* Polynomial (MvPolynomial (Fin n) K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.cases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)))

/-- Inverse homomorphism `(K[X₁, ..., Xₙ])[T] →+* K[X₀, ..., Xₙ]`. -/
private noncomputable def unpeelVar {K : Type*} [CommRing K] {n : ℕ} :
    Polynomial (MvPolynomial (Fin n) K) →+* MvPolynomial (Fin (n + 1)) K :=
  Polynomial.eval₂RingHom (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)

private lemma unpeelVar_peelVar {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) K) : unpeelVar (peelVar p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [peelVar, unpeelVar]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    cases i using Fin.cases <;> simp [peelVar, unpeelVar]

private lemma eval_peelVar {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) K) (a : K) (y : Fin n → K) :
    MvPolynomial.eval (Fin.cons a y) p =
      Polynomial.eval a ((peelVar p).map (MvPolynomial.eval y)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [peelVar]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    cases i using Fin.cases <;> simp [peelVar]

private noncomputable def tailFinsupp {n : ℕ} (s : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => s j.succ)

private noncomputable def consFinsupp {n : ℕ} (e : ℕ) (t : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons e (fun j => t j))

private lemma peelVar_monomial {K : Type*} [CommRing K] {n : ℕ}
    (s : Fin (n + 1) →₀ ℕ) (c : K) :
    peelVar (MvPolynomial.monomial s c) =
      Polynomial.monomial (s 0) (MvPolynomial.monomial (tailFinsupp s) c) := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ]
  simp only [map_mul, map_pow, map_prod, peelVar, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.comp_apply, Fin.cases_zero, Fin.cases_succ, tailFinsupp,
    Finsupp.equivFunOnFinite_symm_apply_toFun]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp_rw [map_pow]
  ring

private lemma mv_coeff_sum {K σ ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (t : σ →₀ ℕ) :
    MvPolynomial.coeff t (∑ i ∈ s, f i) = ∑ i ∈ s, MvPolynomial.coeff t (f i) :=
  map_sum (MvPolynomial.coeffAddMonoidHom t) f s

private lemma poly_eq_sum_monomial {R : Type*} [CommRing R] (P : Polynomial R) :
    P = ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k) := by
  classical
  ext m
  rw [Polynomial.finset_sum_coeff]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp [Polynomial.coeff_monomial]
    · intro k _ hkm; simp [Polynomial.coeff_monomial, hkm]
    · intro h; exact absurd hm h
  · rw [Polynomial.not_mem_support_iff.mp hm]
    symm; refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≠ m := fun h => hm (h ▸ hk)
    simp [Polynomial.coeff_monomial, hkm]

private lemma coeff_monomial_mul_eq {R : Type*} [CommRing R]
    (m : ℕ) (c : R) (G : Polynomial R) (k : ℕ) :
    (Polynomial.monomial m c * G).coeff k = if m ≤ k then c * G.coeff (k - m) else 0 := by
  rw [Polynomial.coeff_mul]
  by_cases hmk : m ≤ k
  · rw [if_pos hmk, Finset.sum_eq_single (m, k - m)]
    · simp [Polynomial.coeff_monomial]
    · intro p hp hne
      have h1 : p.1 ≠ m := by
        intro heq; apply hne
        have hs := Finset.mem_antidiagonal.mp hp
        exact Prod.ext heq (by simp [heq] at hs; omega)
      simp [Polynomial.coeff_monomial, Ne.symm h1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  · rw [if_neg hmk]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : m ≠ p.1 := by
      have hs := Finset.mem_antidiagonal.mp hp; omega
    simp [Polynomial.coeff_monomial, h1]

private lemma coeff_peelVar_coeff {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) K) (e : ℕ) (t : Fin n →₀ ℕ) :
    MvPolynomial.coeff t ((peelVar p).coeff e) = MvPolynomial.coeff (consFinsupp e t) p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finset_sum_coeff, mv_coeff_sum]
  conv_rhs => rw [p.as_sum, mv_coeff_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [peelVar_monomial, Polynomial.coeff_monomial]
  by_cases hs0 : s 0 = e
  · rw [if_pos hs0, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : tailFinsupp s = t ↔ s = consFinsupp e t := by
      constructor
      · intro ht; ext i
        cases i using Fin.cases with
        | zero => simp [consFinsupp, hs0]
        | succ j =>
          have hj := Finsupp.ext_iff.mp ht j
          simpa [tailFinsupp, consFinsupp] using hj
      · intro hst; ext j
        have hj := Finsupp.ext_iff.mp hst j.succ
        simpa [tailFinsupp, consFinsupp] using hj
    simp [hiff]
  · rw [if_neg hs0, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial, if_neg]
    intro hst
    apply hs0
    have h0 := Finsupp.ext_iff.mp hst 0
    simpa [consFinsupp] using h0

/-- Weighted total degree of a univariate polynomial over `MvPolynomial (Fin n) K`. -/
private noncomputable def pDeg {K : Type*} [CommRing K] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) K)) : ℕ :=
  P.support.sup fun k => k + (P.coeff k).totalDegree

private lemma pDeg_peelVar_le {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) :
    pDeg (peelVar f) ≤ f.totalDegree := by
  apply Finset.sup_le
  intro k hk
  have hk_ne : (peelVar f).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have htd : ((peelVar f).coeff k).totalDegree ≤ f.totalDegree - k := by
    apply Finset.sup_le
    intro t ht
    have hcoeff_ne : MvPolynomial.coeff (consFinsupp k t) f ≠ 0 := by
      rw [← coeff_peelVar_coeff]
      exact MvPolynomial.mem_support_iff.mp ht
    have hmem : consFinsupp k t ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have hle : (consFinsupp k t).sum (fun _ e => e) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e) hmem
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hle
    simp only [consFinsupp, Finsupp.equivFunOnFinite_symm_apply_toFun, Fin.cases_zero,
      Fin.cases_succ] at hle
    have hsumt : t.sum (fun _ e => e) = ∑ j : Fin n, t j :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    rw [hsumt]
    change k + ∑ j : Fin n, t j ≤ f.totalDegree at hle
    omega
  have hk_le : k ≤ f.totalDegree := by
    have hne : ((peelVar f).coeff k).support.Nonempty := MvPolynomial.support_nonempty.mpr hk_ne
    rcases hne with ⟨t, ht⟩
    have hcoeff_ne : MvPolynomial.coeff (consFinsupp k t) f ≠ 0 := by
      rw [← coeff_peelVar_coeff]
      exact MvPolynomial.mem_support_iff.mp ht
    have hle : (consFinsupp k t).sum (fun _ e => e) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e)
        (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hle
    simp only [consFinsupp, Finsupp.equivFunOnFinite_symm_apply_toFun, Fin.cases_zero,
      Fin.cases_succ] at hle
    exact le_trans (Nat.le_add_right k _) hle
  omega

private lemma totalDegree_finset_sum_le {K : Type*} [CommRing K] {ι σ : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.totalDegree_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_finset_prod_le {K : Type*} [CommRing K] {ι σ : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.totalDegree_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_unpeelVar_le {K : Type*} [CommRing K] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) K)) :
    (unpeelVar P).totalDegree ≤ pDeg P := by
  conv_lhs => rw [poly_eq_sum_monomial P, map_sum]
  refine totalDegree_finset_sum_le P.support _ (pDeg P) fun k hk => ?_
  have hterm : unpeelVar (Polynomial.monomial k (P.coeff k)) =
      MvPolynomial.rename Fin.succ (P.coeff k) * MvPolynomial.X 0 ^ k := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp [unpeelVar]
  rw [hterm]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 : (MvPolynomial.rename Fin.succ (P.coeff k)).totalDegree ≤ (P.coeff k).totalDegree :=
    MvPolynomial.totalDegree_rename_le _ _
  have h2 : (MvPolynomial.X (0 : Fin (n + 1)) ^ k : MvPolynomial (Fin (n + 1)) K).totalDegree ≤ k := by
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hX : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]; exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
    exact le_trans (Nat.mul_le_mul_left k hX) (by simp)
  have h3 : k + (P.coeff k).totalDegree ≤ pDeg P :=
    Finset.le_sup (f := fun j => j + (P.coeff j).totalDegree) hk
  omega

private lemma pDeg_add_le {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Polynomial (MvPolynomial (Fin n) K)) :
    pDeg (P + Q) ≤ max (pDeg P) (pDeg Q) := by
  apply Finset.sup_le
  intro k hk
  have hmem : k ∈ P.support ∨ k ∈ Q.support := by
    by_contra h
    push_neg at h
    exact Polynomial.mem_support_iff.mp hk (by
      rw [Polynomial.coeff_add, Polynomial.not_mem_support_iff.mp h.1,
        Polynomial.not_mem_support_iff.mp h.2, add_zero])
  rw [Polynomial.coeff_add]
  have htd := MvPolynomial.totalDegree_add (P.coeff k) (Q.coeff k)
  rcases hmem with hP | hQ
  · by_cases hQ' : k ∈ Q.support
    · have h1 := Finset.le_sup (f := fun j => j + (P.coeff j).totalDegree) hP
      have h2 := Finset.le_sup (f := fun j => j + (Q.coeff j).totalDegree) hQ'
      exact le_trans (Nat.add_le_add_left htd k) (by
        rcases le_total (P.coeff k).totalDegree (Q.coeff k).totalDegree with hle | hle
        · rw [max_eq_right hle]; exact le_trans h2 (le_max_right _ _)
        · rw [max_eq_left hle]; exact le_trans h1 (le_max_left _ _))
    · have hQ0 : Q.coeff k = 0 := Polynomial.not_mem_support_iff.mp hQ'
      rw [hQ0, add_zero]
      exact le_trans (Finset.le_sup (f := fun j => j + (P.coeff j).totalDegree) hP) (le_max_left _ _)
  · by_cases hP' : k ∈ P.support
    · have h1 := Finset.le_sup (f := fun j => j + (P.coeff j).totalDegree) hP'
      have h2 := Finset.le_sup (f := fun j => j + (Q.coeff j).totalDegree) hQ
      exact le_trans (Nat.add_le_add_left htd k) (by
        rcases le_total (P.coeff k).totalDegree (Q.coeff k).totalDegree with hle | hle
        · rw [max_eq_right hle]; exact le_trans h2 (le_max_right _ _)
        · rw [max_eq_left hle]; exact le_trans h1 (le_max_left _ _))
    · have hP0 : P.coeff k = 0 := Polynomial.not_mem_support_iff.mp hP'
      rw [hP0, zero_add]
      exact le_trans (Finset.le_sup (f := fun j => j + (Q.coeff j).totalDegree) hQ) (le_max_right _ _)

private lemma pDeg_neg {K : Type*} [CommRing K] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) K)) : pDeg (-P) = pDeg P := by
  simp [pDeg, Polynomial.support_neg, Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]

private lemma pDeg_sub_le {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Polynomial (MvPolynomial (Fin n) K)) :
    pDeg (P - Q) ≤ max (pDeg P) (pDeg Q) := by
  rw [sub_eq_add_neg, ← pDeg_neg Q]
  exact pDeg_add_le P (-Q)

private lemma pDeg_monomial_mul_constCoeff_le {K : Type*} [CommRing K] {n : ℕ}
    (m : ℕ) (c : MvPolynomial (Fin n) K) (G : Polynomial (MvPolynomial (Fin n) K))
    (hG : ∀ j, (G.coeff j).totalDegree = 0) :
    pDeg (Polynomial.monomial m c * G) ≤ m + c.totalDegree + G.natDegree := by
  apply Finset.sup_le
  intro k hk
  have hne : (Polynomial.monomial m c * G).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have hcoeff : (Polynomial.monomial m c * G).coeff k =
      if m ≤ k then c * G.coeff (k - m) else 0 := by
    rw [coeff_monomial_mul_eq]
  rw [hcoeff] at hne ⊢
  by_cases hmk : m ≤ k
  · rw [if_pos hmk] at hne ⊢
    have hGj_ne : G.coeff (k - m) ≠ 0 := fun h => hne (by simp [h])
    have hk_le : k - m ≤ G.natDegree := Polynomial.le_natDegree_of_ne_zero hGj_ne
    have htd : (c * G.coeff (k - m)).totalDegree ≤ c.totalDegree := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [hG (k - m), add_zero]
    omega
  · simp [hmk] at hne

/-- Weighted Euclidean division by a monic polynomial with scalar coefficients. -/
private lemma weighted_div_monic_const {K : Type*} [Field K] {n : ℕ}
    (G : Polynomial (MvPolynomial (Fin n) K))
    (hG_monic : G.Monic)
    (hG_const : ∀ j, (G.coeff j).totalDegree = 0) :
    ∀ (P : Polynomial (MvPolynomial (Fin n) K)),
      ∃ Q R : Polynomial (MvPolynomial (Fin n) K),
        P = Q * G + R ∧
        (∀ k, G.natDegree ≤ k → R.coeff k = 0) ∧
        pDeg R ≤ pDeg P ∧
        (Q = 0 ∨ pDeg Q + G.natDegree ≤ pDeg P) := by
  intro P
  set d := G.natDegree with hd_def
  suffices h : ∀ (M : ℕ) (P : Polynomial (MvPolynomial (Fin n) K)),
      P.natDegree ≤ M →
      ∃ Q R : Polynomial (MvPolynomial (Fin n) K),
        P = Q * G + R ∧
        (∀ k, d ≤ k → R.coeff k = 0) ∧
        pDeg R ≤ pDeg P ∧
        (Q = 0 ∨ pDeg Q + d ≤ pDeg P) from h P.natDegree P le_rfl
  intro M
  induction M with
  | zero =>
    intro P hP
    by_cases hd0 : d = 0
    · have hG1 : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG_monic hd0
      refine ⟨P, 0, by simp [hG1], fun _ _ => rfl, by simp [pDeg], ?_⟩
      right; omega
    · refine ⟨0, P, by simp, fun k hk => ?_, le_rfl, Or.inl rfl⟩
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | succ M ih =>
    intro P hP
    by_cases hlt : P.natDegree < d
    · refine ⟨0, P, by simp, fun k hk =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), le_rfl, Or.inl rfl⟩
    · have hge : d ≤ P.natDegree := Nat.le_of_not_lt hlt
      by_cases hP0 : P = 0
      · subst hP0; exact ⟨0, 0, by simp, fun _ _ => rfl, le_rfl, Or.inl rfl⟩
      · set m := P.natDegree
        set c := P.leadingCoeff
        set T := Polynomial.monomial (m - d) c
        set P' := P - T * G
        have hP'_deg : P'.natDegree ≤ M := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro k hk
          have hkm : m < k ∨ k = m := by omega
          rcases hkm with hgt | rfl
          · have h1 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have h2 : (T * G).coeff k = 0 := by
              rw [coeff_monomial_mul_eq, if_pos (by omega)]
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
            simp [P', h1, h2]
          · have h2 : (T * G).coeff m = c := by
              rw [coeff_monomial_mul_eq, if_pos (Nat.sub_le m d)]
              have : m - (m - d) = d := by omega
              rw [this, hd_def, hG_monic.coeff_natDegree, mul_one]
            rw [Polynomial.coeff_sub, h2]; exact sub_self _
        have hm_mem : m ∈ P.support :=
          Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
        have hmc_le : m + c.totalDegree ≤ pDeg P :=
          Finset.le_sup (f := fun j => j + (P.coeff j).totalDegree) hm_mem
        have hTG_pdeg : pDeg (T * G) ≤ pDeg P := by
          have h1 := pDeg_monomial_mul_constCoeff_le (m - d) c G hG_const
          rw [← hd_def] at h1
          have h2 : (m - d) + c.totalDegree + d = m + c.totalDegree := by omega
          exact le_trans h1 (h2.le.trans hmc_le)
        have hP'_pdeg : pDeg P' ≤ pDeg P :=
          le_trans (pDeg_sub_le P (T * G)) (max_le le_rfl hTG_pdeg)
        have hT_pdeg : pDeg T + d ≤ pDeg P := by
          have hle : pDeg T ≤ (m - d) + c.totalDegree := by
            apply Finset.sup_le
            intro k hk
            have hk_eq : k = m - d := by
              by_contra hne
              have hne' : m - d ≠ k := Ne.symm hne
              have := Polynomial.mem_support_iff.mp hk
              simp [T, Polynomial.coeff_monomial, hne'] at this
            subst hk_eq
            simp [T, Polynomial.coeff_monomial]
          omega
        rcases ih P' hP'_deg with ⟨Q', R', hP'eq, hR'deg, hR'pdeg, hQ'pdeg⟩
        refine ⟨T + Q', R', ?_, hR'deg, le_trans hR'pdeg hP'_pdeg, ?_⟩
        · have : P = T * G + P' := by simp [P']
          rw [this, hP'eq]; ring
        · rcases hQ'pdeg with rfl | hQ'le
          · right; simpa using hT_pdeg
          · right
            have hadd := pDeg_add_le T Q'
            omega

/-- Cleaner wrapper for Theorem 1.1 that returns `q i = 0` cleanly when `|T i| > f.totalDegree`. -/
private lemma alon_ideal_membership' {K : Type*} [Field K] :
    ∀ (n : ℕ) (T : Fin n → Finset K) (f : MvPolynomial (Fin n) K),
      (∀ a : Fin n → K, (∀ i, a i ∈ T i) → MvPolynomial.eval a f = 0) →
      ∃ q : Fin n → MvPolynomial (Fin n) K,
        f = ∑ i : Fin n, q i * ∏ s ∈ T i, (MvPolynomial.X i - MvPolynomial.C s) ∧
        ∀ i : Fin n, q i = 0 ∨ (q i).totalDegree + (T i).card ≤ f.totalDegree
  | 0, _, f, hf => by
    have h0 : MvPolynomial.eval Fin.elim0 f = 0 := hf Fin.elim0 (fun i => Fin.elim0 i)
    have hf0 : f = 0 := by
      have : f = MvPolynomial.C (MvPolynomial.eval Fin.elim0 f) := by
        clear hf h0
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq =>
            calc p + q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) +
                    MvPolynomial.C (MvPolynomial.eval Fin.elim0 q) := by rw [← hp, ← hq]
              _ = MvPolynomial.C (MvPolynomial.eval Fin.elim0 (p + q)) := by
                    rw [← map_add, ← map_add]
        | mul_X _ i _ => exact Fin.elim0 i
      rw [this, h0, map_zero]
    exact ⟨Fin.elim0, by simp [hf0], fun i => Fin.elim0 i⟩
  | n + 1, T, f, hf => by
    classical
    let g0_poly : Polynomial K := ∏ s ∈ T 0, (Polynomial.X - Polynomial.C s)
    let G : Polynomial (MvPolynomial (Fin n) K) := g0_poly.map MvPolynomial.C
    have hg0_monic : g0_poly.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C s
    have hG_monic : G.Monic := hg0_monic.map MvPolynomial.C
    have hG_deg : G.natDegree = (T 0).card := by
      rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin n) K)]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C s]
      simp [Polynomial.natDegree_X_sub_C]
    have hG_const : ∀ j, (G.coeff j).totalDegree = 0 := fun j => by
      simp [G, Polynomial.coeff_map, MvPolynomial.totalDegree_C]
    rcases weighted_div_monic_const G hG_monic hG_const (peelVar f) with
      ⟨Q, R, hdiv, hRdeg, hRpdeg, hQpdeg⟩
    have hR_zero : ∀ (k : ℕ) (y : Fin n → K), (∀ j, y j ∈ T j.succ) →
        MvPolynomial.eval y (R.coeff k) = 0 := by
      intro k y hy
      let ry : Polynomial K := R.map (MvPolynomial.eval y)
      have hry_eq0 : ry = 0 := by
        by_contra hne
        have hsub : T 0 ⊆ ry.roots.toFinset := by
          intro a ha
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
          have hfeval := hf (Fin.cons a y) (Fin.cases ha hy)
          rw [eval_peelVar, hdiv, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.eval_add, Polynomial.eval_mul] at hfeval
          have hG0 : Polynomial.eval a (G.map (MvPolynomial.eval y)) = 0 := by
            have hcomp : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id K := by
              ext c; simp
            rw [show G.map (MvPolynomial.eval y) = g0_poly by
              simp [G, Polynomial.map_map, hcomp]]
            change Polynomial.evalRingHom a g0_poly = 0
            simp only [g0_poly, map_prod, map_sub, Polynomial.coe_evalRingHom,
              Polynomial.eval_X, Polynomial.eval_C]
            exact Finset.prod_eq_zero ha (sub_self a)
          rw [hG0, mul_zero, zero_add] at hfeval
          exact hfeval
        have hcard1 : (T 0).card ≤ ry.roots.card :=
          le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
        have hcard2 : ry.roots.card ≤ ry.natDegree := Polynomial.card_roots' ry
        have hdeg_lt : ry.natDegree < (T 0).card := by
          by_contra hge
          push_neg at hge
          have hcoeff0 : ry.coeff ry.natDegree = 0 := by
            simp only [ry, Polynomial.coeff_map]
            rw [hRdeg ry.natDegree (by omega), map_zero]
          exact Polynomial.leadingCoeff_ne_zero.mpr hne hcoeff0
        omega
      have := congrArg (fun p => p.coeff k) hry_eq0
      simpa [ry, Polynomial.coeff_map] using this
    have hIH : ∀ k ∈ R.support,
        ∃ qk : Fin n → MvPolynomial (Fin n) K,
          R.coeff k = ∑ j : Fin n, qk j * ∏ s ∈ T j.succ, (MvPolynomial.X j - MvPolynomial.C s) ∧
          ∀ j : Fin n, qk j = 0 ∨ (qk j).totalDegree + (T j.succ).card ≤ (R.coeff k).totalDegree :=
      fun k _ => alon_ideal_membership' n (fun j => T j.succ) (R.coeff k) (hR_zero k)
    choose qk hqk_eq hqk_deg using hIH
    let q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
      Fin.cases (unpeelVar Q) fun j =>
        ∑ k ∈ R.support.attach,
          MvPolynomial.rename Fin.succ (qk k.1 k.2 j) * MvPolynomial.X 0 ^ k.1
    have hf_pdeg : pDeg (peelVar f) ≤ f.totalDegree := pDeg_peelVar_le f
    have hunpeel_G : unpeelVar G = ∏ s ∈ T 0, (MvPolynomial.X 0 - MvPolynomial.C s) := by
      simp [unpeelVar, G, g0_poly, Polynomial.map_prod]
    have hunpeel_R : unpeelVar R =
        ∑ j : Fin n, q j.succ * ∏ s ∈ T j.succ, (MvPolynomial.X j.succ - MvPolynomial.C s) := by
      calc unpeelVar R
          = ∑ k ∈ R.support.attach, unpeelVar (Polynomial.monomial k.1 (R.coeff k.1)) := by
              conv_lhs => rw [poly_eq_sum_monomial R, map_sum, ← Finset.sum_attach R.support]
        _ = ∑ k ∈ R.support.attach,
              MvPolynomial.rename Fin.succ (R.coeff k.1) * MvPolynomial.X 0 ^ k.1 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
              simp [unpeelVar]
        _ = ∑ k ∈ R.support.attach, ∑ j : Fin n,
              (MvPolynomial.rename Fin.succ (qk k.1 k.2 j) * MvPolynomial.X 0 ^ k.1) *
                ∏ s ∈ T j.succ, (MvPolynomial.X j.succ - MvPolynomial.C s) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hqk_eq k.1 k.2, map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [map_mul, map_prod, map_sub, MvPolynomial.rename_X,
                MvPolynomial.rename_C]
              ring
        _ = ∑ j : Fin n, q j.succ *
              ∏ s ∈ T j.succ, (MvPolynomial.X j.succ - MvPolynomial.C s) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by simp [q, Finset.sum_mul]
    refine ⟨q, ?_, ?_⟩
    · calc f = unpeelVar (peelVar f) := (unpeelVar_peelVar f).symm
        _ = unpeelVar Q * unpeelVar G + unpeelVar R := by rw [hdiv, map_add, map_mul]
        _ = ∑ i : Fin (n + 1), q i * ∏ s ∈ T i, (MvPolynomial.X i - MvPolynomial.C s) := by
            rw [Fin.sum_univ_succ, hunpeel_G, hunpeel_R]
            simp [q]
    · intro i
      cases i using Fin.cases with
      | zero =>
        rcases hQpdeg with hQ0 | hQle
        · left; simp [q, hQ0]
        · right
          have := totalDegree_unpeelVar_le Q
          simp only [q, Fin.cases_zero]
          omega
      | succ j =>
        by_cases hball : (T j.succ).card ≤ f.totalDegree
        · right
          simp only [q, Fin.cases_succ]
          have hsum_le :
              (∑ k ∈ R.support.attach,
                MvPolynomial.rename Fin.succ (qk k.1 k.2 j) * MvPolynomial.X 0 ^ k.1).totalDegree ≤
              f.totalDegree - (T j.succ).card := by
            refine totalDegree_finset_sum_le _ _ _ fun k _ => ?_
            rcases hqk_deg k.1 k.2 j with hzero | hle
            · simp [hzero, MvPolynomial.totalDegree_zero]
            · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              have h1 : (MvPolynomial.rename Fin.succ (qk k.1 k.2 j)).totalDegree ≤
                  (qk k.1 k.2 j).totalDegree := MvPolynomial.totalDegree_rename_le _ _
              have h2 : (MvPolynomial.X (0 : Fin (n + 1)) ^ k.1 :
                  MvPolynomial (Fin (n + 1)) K).totalDegree ≤ k.1 := by
                refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
                simp [MvPolynomial.totalDegree_X]
              have h3 : k.1 + (R.coeff k.1).totalDegree ≤ pDeg R :=
                Finset.le_sup (f := fun r => r + (R.coeff r).totalDegree) k.2
              omega
          omega
        · left
          simp only [q, Fin.cases_succ]
          refine Finset.sum_eq_zero fun k _ => ?_
          rcases hqk_deg k.1 k.2 j with hzero | hle
          · simp [hzero]
          · have h3 : k.1 + (R.coeff k.1).totalDegree ≤ pDeg R :=
              Finset.le_sup (f := fun r => r + (R.coeff r).totalDegree) k.2
            omega

/-- Alon's (1999) Combinatorial Nullstellensatz Nonvanishing Lemma (Theorem 1.2). -/
lemma alon_nonvanishing {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (t : Fin n → ℕ) (S : Fin n → Finset K)
    (hdeg : f.totalDegree ≤ ∑ i : Fin n, t i)
    (hcoeff : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm t) f ≠ 0)
    (hcard : ∀ i : Fin n, t i < (S i).card) :
    ∃ a : Fin n → K, (∀ i : Fin n, a i ∈ S i) ∧ MvPolynomial.eval a f ≠ 0 := by
  classical
  have hexT : ∀ i : Fin n, ∃ T : Finset K, T ⊆ S i ∧ T.card = t i + 1 :=
    fun i => Finset.exists_subset_card_eq (Nat.succ_le_of_lt (hcard i))
  choose T hTsub hTcard using hexT
  by_contra hall
  push_neg at hall
  have hvan : ∀ a : Fin n → K, (∀ i, a i ∈ T i) → MvPolynomial.eval a f = 0 :=
    fun a ha => hall a (fun i => hTsub i (ha i))
  rcases alon_ideal_membership' n T f hvan with ⟨q, hfeq, hqdeg⟩
  set tf := Finsupp.equivFunOnFinite.symm t
  have hzero : MvPolynomial.coeff tf f = 0 := by
    rw [hfeq, mv_coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hqdeg i with hqi0 | hqile
    · simp [hqi0]
    · set gi : MvPolynomial (Fin n) K := ∏ s ∈ T i, (MvPolynomial.X i - MvPolynomial.C s)
      set ri : MvPolynomial (Fin n) K := gi - MvPolynomial.X i ^ (t i + 1)
      have hsplit : q i * gi = q i * MvPolynomial.X i ^ (t i + 1) + q i * ri := by
        simp [ri]; ring
      rw [hsplit, MvPolynomial.coeff_add]
      have hpart1 : MvPolynomial.coeff tf (q i * MvPolynomial.X i ^ (t i + 1)) = 0 := by
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hsum : p.1 + p.2 = tf := Finset.mem_antidiagonal.mp hp
        have hXne : p.2 ≠ Finsupp.single i (t i + 1) := by
          intro heq
          have hi := Finsupp.ext_iff.mp hsum i
          simp [heq, tf] at hi
          omega
        have hcoeff0 : MvPolynomial.coeff p.2 (MvPolynomial.X i ^ (t i + 1) :
            MvPolynomial (Fin n) K) = 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg hXne.symm]
        rw [hcoeff0, mul_zero]
      have hri_deg : ri.totalDegree ≤ t i := by
        have hmono : ∀ (U : Finset K),
            (∏ s ∈ U, (MvPolynomial.X i - MvPolynomial.C s : MvPolynomial (Fin n) K) -
              MvPolynomial.X i ^ U.card).totalDegree ≤ U.card - 1 := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp [MvPolynomial.totalDegree_zero]
          | @insert s U hs ih =>
            rw [Finset.prod_insert hs, Finset.card_insert_of_not_mem hs]
            set P := ∏ u ∈ U, (MvPolynomial.X i - MvPolynomial.C u : MvPolynomial (Fin n) K)
            set R := P - MvPolynomial.X i ^ U.card
            have hdecomp :
                (MvPolynomial.X i - MvPolynomial.C s) * P - MvPolynomial.X i ^ (U.card + 1) =
                  MvPolynomial.X i * R - MvPolynomial.C s * P := by
              simp [R]; ring
            rw [hdecomp]
            refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
            · by_cases hU0 : U.card = 0
              · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
                simp [R, P, hUempty, MvPolynomial.totalDegree_zero]
              · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
                have hX : (MvPolynomial.X i : MvPolynomial (Fin n) K).totalDegree ≤ 1 :=
                  le_of_eq (MvPolynomial.totalDegree_X i)
                omega
            · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              have hPdeg : P.totalDegree ≤ U.card := by
                refine le_trans (totalDegree_finset_prod_le _ _) ?_
                have : ∀ u ∈ U, (MvPolynomial.X i - MvPolynomial.C u :
                    MvPolynomial (Fin n) K).totalDegree ≤ 1 := fun u _ =>
                  le_trans (MvPolynomial.totalDegree_sub _ _)
                    (max_le (le_of_eq (MvPolynomial.totalDegree_X i)) (by simp [MvPolynomial.totalDegree_C]))
                exact le_trans (Finset.sum_le_sum this) (by simp)
              simp only [MvPolynomial.totalDegree_C, zero_add]
              omega
        have := hmono (T i)
        rw [hTcard i] at this
        simpa [ri, gi] using this
      have hpart2 : MvPolynomial.coeff tf (q i * ri) = 0 := by
        by_contra hne
        have hmem : tf ∈ (q i * ri).support := MvPolynomial.mem_support_iff.mpr hne
        have hsup : tf.sum (fun _ e => e) ≤ (q i * ri).totalDegree :=
          Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hmem
        have hmul_deg := MvPolynomial.totalDegree_mul (q i) ri
        have hsum_tf : tf.sum (fun _ e => e) = ∑ j : Fin n, t j := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp [tf]
        rw [hTcard i] at hqile
        omega
      rw [hpart1, hpart2, add_zero]
  exact hcoeff hzero

/-- Power-sum vanishing over a finite field: `∑_{x ∈ F} x^e = 0` for `0 ≤ e < |F| - 1`. -/
private lemma sum_pow_finite_field_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : ℕ} (he : e < Fintype.card F - 1) :
    ∑ x : F, x ^ e = 0 := by
  by_cases he0 : e = 0
  · subst he0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    obtain ⟨k, _, hk⟩ := FiniteField.card F (ringChar F)
    exact (CharP.cast_eq_zero_iff F (ringChar F) _).mpr (hk ▸ dvd_pow_self _ k.ne_zero)
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hge_ne : (g : F) ^ e ≠ 1 := by
      intro h1
      have h1u : g ^ e = 1 := Units.ext (by simpa using h1)
      have hdvd : orderOf g ∣ e := orderOf_dvd_of_pow_eq_one h1u
      have hle : orderOf g ≤ e := Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd
      omega
    have hmul : (g : F) ^ e * ∑ x : F, x ^ e = ∑ x : F, x ^ e := by
      rw [Finset.mul_sum]
      calc ∑ x : F, (g : F) ^ e * x ^ e
          = ∑ x : F, ((g : F) * x) ^ e := Finset.sum_congr rfl fun x _ => (mul_pow _ _ _).symm
        _ = ∑ x : F, x ^ e :=
            Equiv.sum_comp (Equiv.mulLeft₀ (g : F) g.ne_zero) (fun x => x ^ e)
    have hsub : ((g : F) ^ e - 1) * ∑ x : F, x ^ e = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hge_ne)

/-- Coefficient of `X₀^{t₀} X₁^{t₁}` in `∏_{c ∈ S} (X₀ + X₁ - c)` when `t₀ + t₁ = |S|`. -/
private lemma coeff_prod_add_sub_eq_choose {K : Type*} [CommRing K]
    (S : Finset K) :
    ∀ t0 t1 : ℕ, t0 + t1 = S.card →
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![t0, t1])
        (∏ c ∈ S, (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C c :
          MvPolynomial (Fin 2) K)) = (Nat.choose S.card t0 : K) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro t0 t1 h
    simp only [Finset.card_empty] at h
    have ht0 : t0 = 0 := by omega
    have ht1 : t1 = 0 := by omega
    subst ht0; subst ht1
    have h0 : Finsupp.equivFunOnFinite.symm ![0, 0] = (0 : Fin 2 →₀ ℕ) := by
      ext i; fin_cases i <;> simp
    rw [Finset.prod_empty, h0, MvPolynomial.coeff_one, if_pos rfl]
    simp
  | @insert c S hc ih =>
    intro t0 t1 h
    rw [Finset.card_insert_of_not_mem hc] at h
    set P : MvPolynomial (Fin 2) K :=
      ∏ a ∈ S, (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C a)
    have hPdeg : P.totalDegree ≤ S.card := by
      refine le_trans (totalDegree_finset_prod_le _ _) ?_
      have hXle : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
        fun i => by rw [MvPolynomial.X]; exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
      have h1 : ∀ a ∈ S, (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C a :
          MvPolynomial (Fin 2) K).totalDegree ≤ 1 := fun a _ =>
        le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans (MvPolynomial.totalDegree_add _ _)
            (max_le (hXle 0) (hXle 1)))
            (by simp [MvPolynomial.totalDegree_C]))
      exact le_trans (Finset.sum_le_sum h1) (by simp)
    rw [Finset.prod_insert hc, Finset.card_insert_of_not_mem hc]
    have hsplit : (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C c) * P =
        MvPolynomial.X 0 * P + MvPolynomial.X 1 * P - MvPolynomial.C c * P := by ring
    rw [hsplit, MvPolynomial.coeff_sub, MvPolynomial.coeff_add]
    have hC0 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![t0, t1])
        (MvPolynomial.C c * P) = 0 := by
      by_contra hne
      have hmem := MvPolynomial.mem_support_iff.mpr hne
      have hsup : (Finsupp.equivFunOnFinite.symm ![t0, t1]).sum (fun _ e => e) ≤
          (MvPolynomial.C c * P).totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C c) P
      rw [MvPolynomial.totalDegree_C, zero_add] at hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsup
      simp at hsup
      omega
    have hshift : ∀ (i : Fin 2) (tf : Fin 2 →₀ ℕ),
        MvPolynomial.coeff tf (MvPolynomial.X i * P) =
          if 1 ≤ tf i then MvPolynomial.coeff (tf - Finsupp.single i 1) P else 0 := by
      intro i tf
      rw [MvPolynomial.coeff_mul]
      by_cases hi : 1 ≤ tf i
      · rw [if_pos hi]
        have hmem : (Finsupp.single i 1, tf - Finsupp.single i 1) ∈
            Finset.antidiagonal tf := by
          rw [Finset.mem_antidiagonal]
          ext j
          by_cases hj : j = i
          · subst hj; simp; omega
          · simp [hj]
        rw [Finset.sum_eq_single (Finsupp.single i 1, tf - Finsupp.single i 1)]
        · rw [MvPolynomial.X, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
        · intro p hp hne
          have h1 : p.1 ≠ Finsupp.single i 1 := by
            intro heq
            apply hne
            ext1
            · exact heq
            · have := Finset.mem_antidiagonal.mp hp
              rw [heq] at this
              ext j
              have hj := Finsupp.ext_iff.mp this j
              by_cases hji : j = i
              · subst hji; simp at hj ⊢; omega
              · simp [hji] at hj ⊢; exact hj
          rw [MvPolynomial.X, MvPolynomial.coeff_monomial, if_neg h1.symm, zero_mul]
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun p hp => ?_
        have h1 : p.1 ≠ Finsupp.single i 1 := by
          intro heq
          have hj := Finsupp.ext_iff.mp (Finset.mem_antidiagonal.mp hp) i
          simp [heq] at hj
          omega
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial, if_neg h1.symm, zero_mul]
    rw [hC0, sub_zero, hshift 0, hshift 1]
    simp only [Finsupp.equivFunOnFinite_symm_apply_toFun, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    cases t0 with
    | zero =>
      cases t1 with
      | zero => omega
      | succ t1' =>
        have hsub1 : Finsupp.equivFunOnFinite.symm ![0, t1' + 1] - Finsupp.single (1 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![0, t1'] := by ext i; fin_cases i <;> simp
        rw [if_neg (by omega), if_pos (by omega), hsub1, zero_add, ih 0 t1' (by omega)]
        simp
    | succ t0' =>
      cases t1 with
      | zero =>
        have hsub0 : Finsupp.equivFunOnFinite.symm ![t0' + 1, 0] - Finsupp.single (0 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![t0', 0] := by ext i; fin_cases i <;> simp
        rw [if_pos (by omega), if_neg (by omega), hsub0, add_zero, ih t0' 0 (by omega)]
        have : t0' = S.card := by omega
        subst this; simp
      | succ t1' =>
        have hsub0 : Finsupp.equivFunOnFinite.symm ![t0' + 1, t1' + 1] - Finsupp.single (0 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![t0', t1' + 1] := by ext i; fin_cases i <;> simp
        have hsub1 : Finsupp.equivFunOnFinite.symm ![t0' + 1, t1' + 1] - Finsupp.single (1 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![t0' + 1, t1'] := by ext i; fin_cases i <;> simp
        rw [if_pos (by omega), if_pos (by omega), hsub0, hsub1,
          ih t0' (t1' + 1) (by omega), ih (t0' + 1) t1' (by omega), Nat.choose_succ_succ]
        push_cast; rfl

/-- **Theorem 2 (`combinatorial_nullstellensatz_chevalley_warning_and_cauchy_davenport`)**:
    Alon's (1999) Combinatorial Nullstellensatz (over any field `K`), Chevalley–Warning Theorem
    (over any finite field `F`, plus nontrivial zero corollary), and Cauchy–Davenport Theorem
    (for any prime `p` and nonempty `A, B ⊆ ZMod p`, directly from Combinatorial Nullstellensatz). -/
theorem combinatorial_nullstellensatz_chevalley_warning_and_cauchy_davenport.{u} :
    (∀ {K : Type u} [Field K] {n : ℕ}
      (f : MvPolynomial (Fin n) K) (t : Fin n → ℕ) (S : Fin n → Finset K),
        f.totalDegree ≤ ∑ i : Fin n, t i →
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm t) f ≠ 0 →
        (∀ i : Fin n, t i < (S i).card) →
        ∃ a : Fin n → K, (∀ i : Fin n, a i ∈ S i) ∧ MvPolynomial.eval a f ≠ 0) ∧
    (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
      (f : Fin m → MvPolynomial (Fin n) F),
        (∑ j : Fin m, (f j).totalDegree) < n →
        ringChar F ∣ (Finset.univ.filter fun a : Fin n → F =>
          ∀ j : Fin m, MvPolynomial.eval a (f j) = 0).card) ∧
    (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
      (f : Fin m → MvPolynomial (Fin n) F),
        (∑ j : Fin m, (f j).totalDegree) < n →
        (∃ a : Fin n → F, ∀ j : Fin m, MvPolynomial.eval a (f j) = 0) →
        ∃ a b : Fin n → F, a ≠ b ∧
          (∀ j : Fin m, MvPolynomial.eval a (f j) = 0) ∧
          (∀ j : Fin m, MvPolynomial.eval b (f j) = 0)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
      A.Nonempty → B.Nonempty →
      min p (A.card + B.card - 1) ≤ (A.image₂ (· + ·) B).card) := by
  have hCW : ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
      (f : Fin m → MvPolynomial (Fin n) F),
        (∑ j : Fin m, (f j).totalDegree) < n →
        ringChar F ∣ (Finset.univ.filter fun a : Fin n → F =>
          ∀ j : Fin m, MvPolynomial.eval a (f j) = 0).card := by
    intro F _ _ _ n m f hdeg
    set q := Fintype.card F
    have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
    let P : MvPolynomial (Fin n) F := ∏ j : Fin m, (1 - f j ^ (q - 1))
    have hP_eval : ∀ a : Fin n → F,
        MvPolynomial.eval a P =
          if ∀ j : Fin m, MvPolynomial.eval a (f j) = 0 then (1 : F) else 0 := by
      intro a
      simp only [P, map_prod, map_sub, map_one, map_pow]
      by_cases hall : ∀ j : Fin m, MvPolynomial.eval a (f j) = 0
      · rw [if_pos hall]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [hall j, zero_pow (by omega : q - 1 ≠ 0), sub_zero]
      · rw [if_neg hall]
        push_neg at hall
        rcases hall with ⟨j₀, hj₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [FiniteField.pow_card_sub_one_eq_one (MvPolynomial.eval a (f j₀)) hj₀, sub_self]
    have hP_deg : P.totalDegree < (q - 1) * n := by
      have h1 : P.totalDegree ≤ ∑ j : Fin m, (1 - f j ^ (q - 1)).totalDegree :=
        totalDegree_finset_prod_le _ _
      have h2 : ∀ j : Fin m, (1 - f j ^ (q - 1)).totalDegree ≤ (q - 1) * (f j).totalDegree :=
        fun j => le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (by simp [MvPolynomial.totalDegree_one]) (MvPolynomial.totalDegree_pow _ _))
      have h3 : ∑ j : Fin m, (1 - f j ^ (q - 1)).totalDegree ≤
          (q - 1) * ∑ j : Fin m, (f j).totalDegree := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => h2 j
      have h4 : (q - 1) * ∑ j : Fin m, (f j).totalDegree < (q - 1) * n :=
        Nat.mul_lt_mul_of_pos_left hdeg (by omega)
      omega
    have hsum_zero : ∑ a : Fin n → F, MvPolynomial.eval a P = 0 := by
      have hmono : ∀ s ∈ P.support,
          ∑ a : Fin n → F, MvPolynomial.eval a (MvPolynomial.monomial s (MvPolynomial.coeff s P)) = 0 := by
        intro s hs
        have hsd : s.sum (fun _ e => e) < (q - 1) * n :=
          lt_of_le_of_lt
            (Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hs) hP_deg
        have hex : ∃ i₀ : Fin n, s i₀ < q - 1 := by
          by_contra hall
          push_neg at hall
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsd
          have hge : ∑ _i : Fin n, (q - 1) ≤ ∑ i : Fin n, s i :=
            Finset.sum_le_sum fun i _ => hall i
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
          rw [mul_comm] at hge
          omega
        rcases hex with ⟨i₀, hi₀⟩
        calc ∑ a : Fin n → F,
              MvPolynomial.eval a (MvPolynomial.monomial s (MvPolynomial.coeff s P))
            = MvPolynomial.coeff s P *
                ∑ a : Fin n → F, ∏ i : Fin n, (a i) ^ (s i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          _ = MvPolynomial.coeff s P * ∏ i : Fin n, ∑ x : F, x ^ (s i) := by
              congr 1; rw [Fintype.prod_sum]
          _ = 0 := by
              rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (sum_pow_finite_field_eq_zero hi₀),
                mul_zero]
      calc ∑ a : Fin n → F, MvPolynomial.eval a P
          = ∑ a : Fin n → F, ∑ s ∈ P.support,
              MvPolynomial.eval a (MvPolynomial.monomial s (MvPolynomial.coeff s P)) := by
              refine Finset.sum_congr rfl fun a _ => by conv_lhs => rw [P.as_sum, map_sum]
        _ = ∑ s ∈ P.support, ∑ a : Fin n → F,
              MvPolynomial.eval a (MvPolynomial.monomial s (MvPolynomial.coeff s P)) :=
              Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero hmono
    have hcard_eq : ((Finset.univ.filter fun a : Fin n → F =>
        ∀ j : Fin m, MvPolynomial.eval a (f j) = 0).card : F) = 0 := by
      rw [← Finset.sum_boole]
      simp_rw [← hP_eval]
      exact hsum_zero
    exact (CharP.cast_eq_zero_iff F (ringChar F) _).mp hcard_eq
  refine ⟨fun f t S => alon_nonvanishing f t S, hCW, ?_, ?_⟩
  · intro F _ _ _ n m f hdeg ⟨a, ha⟩
    set Z := Finset.univ.filter fun x : Fin n → F => ∀ j : Fin m, MvPolynomial.eval x (f j) = 0
    have hdvd : ringChar F ∣ Z.card := hCW f hdeg
    have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    have hne0 : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩
    have hp_ge2 : 2 ≤ ringChar F := (CharP.char_is_prime_of_pos F (ringChar F)).out.two_le
    have hge2 : 2 ≤ Z.card := le_trans hp_ge2 (Nat.le_of_dvd hpos hdvd)
    obtain ⟨b, hb, hba⟩ := Finset.exists_ne_of_one_lt_card hge2 a
    exact ⟨a, b, hba.symm, ha, (Finset.mem_filter.mp hb).2⟩
  · intro p hp A B hA hB
    set S : Finset (ZMod p) := A.image₂ (· + ·) B
    by_contra hlt
    push_neg at hlt
    have hSp : S.card < p := lt_of_lt_of_le hlt (min_le_left _ _)
    have hSAB : S.card < A.card + B.card - 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    have hAS : A.card ≤ S.card := by
      rcases hB with ⟨b₀, hb₀⟩
      calc A.card = (A.image (· + b₀)).card :=
            (Finset.card_image_of_injective A (add_left_injective b₀)).symm
        _ ≤ S.card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            exact Finset.mem_image₂_of_mem ha hb₀
    set t0 := A.card - 1
    set t1 := S.card - t0
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
    have ht0_lt : t0 < A.card := by omega
    have ht1_lt : t1 < B.card := by omega
    have ht_sum : t0 + t1 = S.card := by omega
    let f : MvPolynomial (Fin 2) (ZMod p) :=
      ∏ c ∈ S, (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C c)
    have hf_deg : f.totalDegree ≤ ∑ i : Fin 2, (![t0, t1] : Fin 2 → ℕ) i := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ht_sum]
      refine le_trans (totalDegree_finset_prod_le _ _) ?_
      have hXle : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
        fun i => by rw [MvPolynomial.X]; exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
      have h1 : ∀ c ∈ S, (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C c :
          MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := fun c _ =>
        le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans (MvPolynomial.totalDegree_add _ _)
            (max_le (hXle 0) (hXle 1)))
            (by simp [MvPolynomial.totalDegree_C]))
      exact le_trans (Finset.sum_le_sum h1) (by simp)
    have hcoeff_ne :
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![t0, t1]) f ≠ 0 := by
      rw [coeff_prod_add_sub_eq_choose S t0 t1 ht_sum]
      intro h0
      have hdvd : p ∣ Nat.choose S.card t0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
      have hfact : Nat.choose S.card t0 * t0.factorial * (S.card - t0).factorial =
          S.card.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
      have hdvd_f : p ∣ S.card.factorial := by
        rw [← hfact]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hle : S.card < p := hSp
      have hndvd : ¬ p ∣ S.card.factorial := by
        rw [hp.out.dvd_factorial]; omega
      exact hndvd hdvd_f
    obtain ⟨a, ha, hne⟩ := alon_nonvanishing f ![t0, t1] ![A, B] hf_deg hcoeff_ne
      (fun i => by fin_cases i <;> simpa)
    have ha0 : a 0 ∈ A := by simpa using ha 0
    have ha1 : a 1 ∈ B := by simpa using ha 1
    have hmemS : a 0 + a 1 ∈ S := Finset.mem_image₂_of_mem ha0 ha1
    apply hne
    simp only [f, map_prod, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact Finset.prod_eq_zero hmemS (sub_self _)

end Nullstellensatz

/-! ## Section 3: Le Cam Poisson Approximation, Stein Identity & Laurent–Massart `χ²_d` Tails -/

section PoissonAndChiSq

/-- Poisson probability mass function `e^{-λ} λ^k / k!`. -/
noncomputable def poisPMF (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ))

/-- Bernoulli probability mass function on `ℕ`. -/
def berPMF (p : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 - p else if k = 1 then p else 0

/-- Discrete convolution of two sequences on `ℕ`. -/
def pmfConv (μ ν : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), μ j * ν (k - j)

/-- Total variation distance `½ ∑_{k ≥ 0} |μ(k) - ν(k)|` on `ℕ`. -/
noncomputable def tvDist (μ ν : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' k : ℕ, |μ k - ν k|

/-- Poisson–Binomial PMF for `∑_{i : Fin n} Ber(p_i)`. -/
def poisBinomPMF {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin n → Bool,
    if (Finset.univ.filter fun i : Fin n => x i = true).card = k then
      ∏ i : Fin n, if x i = true then p i else 1 - p i
    else 0

lemma poisPMF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poisPMF lam k :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hlam k) (Nat.cast_nonneg _))

lemma poisPMF_hasSum (lam : ℝ) : HasSum (poisPMF lam) 1 := by
  have h1 : HasSum (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ lam
  have h2 := h1.mul_left (Real.exp (-lam))
  simpa [poisPMF, ← Real.exp_add] using h2

lemma berPMF_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ berPMF p k := by
  unfold berPMF; split_ifs <;> linarith

lemma berPMF_hasSum (p : ℝ) : HasSum (berPMF p) 1 := by
  have hsum : ∑ k ∈ ({0, 1} : Finset ℕ), berPMF p k = 1 := by
    simp [berPMF]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [berPMF, hk.1, hk.2]

private lemma pmfConv_nonneg {μ ν : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (hν : ∀ k, 0 ≤ ν k) (k : ℕ) :
    0 ≤ pmfConv μ ν k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hμ j) (hν (k - j))

private lemma pmfConv_hasSum {μ ν : ℕ → ℝ}
    (hμ0 : ∀ k, 0 ≤ μ k) (hν0 : ∀ k, 0 ≤ ν k)
    (hμ1 : HasSum μ 1) (hν1 : HasSum ν 1) :
    HasSum (pmfConv μ ν) 1 := by
  have hle : ∀ N : ℕ, ∑ k ∈ Finset.range N, pmfConv μ ν k ≤ 1 := by
    intro N
    have htri : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), μ j * ν (k - j) =
        ∑ j ∈ Finset.range N, μ j * ∑ m ∈ Finset.range (N - j), ν m := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N)]
        have hstep : ∀ j ∈ Finset.range N,
            ∑ m ∈ Finset.range (N + 1 - j), ν m =
              ∑ m ∈ Finset.range (N - j), ν m + ν (N - j) := fun j hj => by
          rw [show N + 1 - j = (N - j) + 1 by have := Finset.mem_range.mp hj; omega,
            Finset.sum_range_succ]
        rw [Finset.sum_range_succ (n := N) (f := fun j => μ j * ∑ m ∈ Finset.range (N + 1 - j), ν m)]
        have hrhs : ∑ j ∈ Finset.range N, μ j * ∑ m ∈ Finset.range (N + 1 - j), ν m =
            ∑ j ∈ Finset.range N, μ j * ∑ m ∈ Finset.range (N - j), ν m +
              ∑ j ∈ Finset.range N, μ j * ν (N - j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j hj => by rw [hstep j hj, mul_add]
        rw [hrhs, show N + 1 - N = 1 by omega, show Finset.range 1 = {0} from rfl,
          Finset.sum_singleton, Nat.sub_self]
        ring
    calc ∑ k ∈ Finset.range N, pmfConv μ ν k
        = ∑ j ∈ Finset.range N, μ j * ∑ m ∈ Finset.range (N - j), ν m := htri
      _ ≤ ∑ j ∈ Finset.range N, μ j * 1 :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hν1.tsum_eq ▸ hν1.summable.sum_le_tsum (Finset.range (N - j)) fun m _ => hν0 m) (hμ0 j)
      _ ≤ 1 := by
          simp_rw [mul_one]
          exact hμ1.tsum_eq ▸ hμ1.summable.sum_le_tsum (Finset.range N) fun j _ => hμ0 j
  have hge : ∀ M : ℕ, (∑ j ∈ Finset.range M, μ j) * (∑ m ∈ Finset.range M, ν m) ≤
      ∑ k ∈ Finset.range (2 * M), pmfConv μ ν k := by
    intro M
    have htri : ∑ k ∈ Finset.range (2 * M), pmfConv μ ν k =
        ∑ j ∈ Finset.range (2 * M), μ j * ∑ m ∈ Finset.range (2 * M - j), ν m := by
      have : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), μ j * ν (k - j) =
          ∑ j ∈ Finset.range N, μ j * ∑ m ∈ Finset.range (N - j), ν m := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N)]
          have hstep : ∀ j ∈ Finset.range N,
              ∑ m ∈ Finset.range (N + 1 - j), ν m =
                ∑ m ∈ Finset.range (N - j), ν m + ν (N - j) := fun j hj => by
            rw [show N + 1 - j = (N - j) + 1 by have := Finset.mem_range.mp hj; omega,
              Finset.sum_range_succ]
          have : ∑ j ∈ Finset.range N, μ j * ∑ m ∈ Finset.range (N + 1 - j), ν m =
              ∑ j ∈ Finset.range N, μ j * ∑ m ∈ Finset.range (N - j), ν m +
                ∑ j ∈ Finset.range N, μ j * ν (N - j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j hj => by rw [hstep j hj, mul_add]
          rw [Finset.sum_range_succ (n := N) (f := fun j => μ j * ∑ m ∈ Finset.range (N + 1 - j), ν m),
            this, show N + 1 - N = 1 by omega, show Finset.range 1 = {0} from rfl,
            Finset.sum_singleton, Nat.sub_self]; ring
      exact this (2 * M)
    rw [htri, Finset.sum_mul]
    calc ∑ j ∈ Finset.range M, μ j * ∑ m ∈ Finset.range M, ν m
        ≤ ∑ j ∈ Finset.range M, μ j * ∑ m ∈ Finset.range (2 * M - j), ν m := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hμ0 j)
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun m _ _ => hν0 m
          have := Finset.mem_range.mp hj; omega
      _ ≤ ∑ j ∈ Finset.range (2 * M), μ j * ∑ m ∈ Finset.range (2 * M - j), ν m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ => mul_nonneg (hμ0 j) (Finset.sum_nonneg fun m _ => hν0 m)
  have hsum : Summable (pmfConv μ ν) :=
    summable_of_sum_range_le (fun k => pmfConv_nonneg hμ0 hν0 k) hle
  have htsum_le : ∑' k, pmfConv μ ν k ≤ 1 := hsum.tsum_le_of_sum_range_le hle
  have htsum_ge : 1 ≤ ∑' k, pmfConv μ ν k := by
    have htend : Filter.Tendsto
        (fun M => (∑ j ∈ Finset.range M, μ j) * (∑ m ∈ Finset.range M, ν m))
        Filter.atTop (nhds (1 * 1)) :=
      (hμ1.tendsto_sum_nat).mul (hν1.tendsto_sum_nat)
    rw [mul_one] at htend
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun M => ?_)
    exact le_trans (hge M) (hsum.sum_le_tsum (Finset.range (2 * M))
      fun k _ => pmfConv_nonneg hμ0 hν0 k)
  have heq : ∑' k, pmfConv μ ν k = 1 := le_antisymm htsum_le htsum_ge
  rw [← heq]
  exact hsum.hasSum

private lemma poisPMF_conv (lam1 lam2 : ℝ) :
    pmfConv (poisPMF lam1) (poisPMF lam2) = poisPMF (lam1 + lam2) := by
  ext k
  simp only [pmfConv, poisPMF]
  have hbinom : (lam1 + lam2) ^ k =
      ∑ j ∈ Finset.range (k + 1), lam1 ^ j * lam2 ^ (k - j) * (Nat.choose k j : ℝ) :=
    add_pow lam1 lam2 k
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc ∑ j ∈ Finset.range (k + 1),
        (Real.exp (-lam1) * (lam1 ^ j / j.factorial)) *
          (Real.exp (-lam2) * (lam2 ^ (k - j) / (k - j).factorial))
      = Real.exp (-(lam1 + lam2)) *
          ∑ j ∈ Finset.range (k + 1),
            lam1 ^ j * lam2 ^ (k - j) * ((Nat.choose k j : ℝ) / (k.factorial : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch : (Nat.choose k j : ℝ) * j.factorial * (k - j).factorial = k.factorial := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
          have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hfkj : ((k - j).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
          have hexp : Real.exp (-(lam1 + lam2)) = Real.exp (-lam1) * Real.exp (-lam2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          field_simp [hfj, hfkj, hkpos.ne']
          rw [← hch]; ring
    _ = Real.exp (-(lam1 + lam2)) * ((lam1 + lam2) ^ k / (k.factorial : ℝ)) := by
          rw [hbinom, Finset.sum_div]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring

private lemma tvDist_conv_left_le {μ1 μ2 ν : ℕ → ℝ}
    (hμ1 : Summable (fun k => |μ1 k|)) (hμ2 : Summable (fun k => |μ2 k|))
    (hν0 : ∀ k, 0 ≤ ν k) (hν1 : HasSum ν 1) :
    tvDist (pmfConv μ1 ν) (pmfConv μ2 ν) ≤ tvDist μ1 μ2 := by
  have hd : Summable (fun k => |μ1 k - μ2 k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_sub _ _) (hμ1.add hμ2)
  have hle : ∀ N : ℕ, ∑ k ∈ Finset.range N, |pmfConv μ1 ν k - pmfConv μ2 ν k| ≤
      ∑' j : ℕ, |μ1 j - μ2 j| := by
    intro N
    have htri : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), |μ1 j - μ2 j| * ν (k - j) =
        ∑ j ∈ Finset.range N, |μ1 j - μ2 j| * ∑ m ∈ Finset.range (N - j), ν m := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N)]
        have hstep : ∀ j ∈ Finset.range N,
            ∑ m ∈ Finset.range (N + 1 - j), ν m =
              ∑ m ∈ Finset.range (N - j), ν m + ν (N - j) := fun j hj => by
          rw [show N + 1 - j = (N - j) + 1 by have := Finset.mem_range.mp hj; omega,
            Finset.sum_range_succ]
        have : ∑ j ∈ Finset.range N, |μ1 j - μ2 j| * ∑ m ∈ Finset.range (N + 1 - j), ν m =
            ∑ j ∈ Finset.range N, |μ1 j - μ2 j| * ∑ m ∈ Finset.range (N - j), ν m +
              ∑ j ∈ Finset.range N, |μ1 j - μ2 j| * ν (N - j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j hj => by rw [hstep j hj, mul_add]
        rw [Finset.sum_range_succ (n := N)
            (f := fun j => |μ1 j - μ2 j| * ∑ m ∈ Finset.range (N + 1 - j), ν m),
          this, show N + 1 - N = 1 by omega, show Finset.range 1 = {0} from rfl,
          Finset.sum_singleton, Nat.sub_self]; ring
    calc ∑ k ∈ Finset.range N, |pmfConv μ1 ν k - pmfConv μ2 ν k|
        ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), |μ1 j - μ2 j| * ν (k - j) := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [pmfConv, ← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [← sub_mul, abs_mul, abs_of_nonneg (hν0 (k - j))]
      _ = ∑ j ∈ Finset.range N, |μ1 j - μ2 j| * ∑ m ∈ Finset.range (N - j), ν m := htri
      _ ≤ ∑ j ∈ Finset.range N, |μ1 j - μ2 j| * 1 :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hν1.tsum_eq ▸ hν1.summable.sum_le_tsum (Finset.range (N - j)) fun m _ => hν0 m)
              (abs_nonneg _)
      _ ≤ ∑' j : ℕ, |μ1 j - μ2 j| := by
          simp_rw [mul_one]
          exact hd.sum_le_tsum (Finset.range N) fun _ _ => abs_nonneg _
  have hs : Summable (fun k => |pmfConv μ1 ν k - pmfConv μ2 ν k|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) hle
  unfold tvDist
  exact mul_le_mul_of_nonneg_left (hs.tsum_le_of_sum_range_le hle) (by norm_num)

private lemma pmfConv_comm (μ ν : ℕ → ℝ) (k : ℕ) : pmfConv μ ν k = pmfConv ν μ k := by
  unfold pmfConv
  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j < k + 1 := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by dsimp only; omega)
  · intro j1 hj1 j2 hj2 h
    have h1 : j1 < k + 1 := Finset.mem_range.mp hj1
    have h2 : j2 < k + 1 := Finset.mem_range.mp hj2
    have h' : k - j1 = k - j2 := h
    omega
  · intro j hj
    have hj' : j < k + 1 := Finset.mem_range.mp hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro j hj
    have hj' : j < k + 1 := Finset.mem_range.mp hj
    rw [show k - (k - j) = j by omega, mul_comm]

private lemma tvDist_ber_pois_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tvDist (berPMF p) (poisPMF p) ≤ p ^ 2 := by
  have hb_sum : Summable (berPMF p) := (berPMF_hasSum p).summable
  have hp_sum : Summable (poisPMF p) := (poisPMF_hasSum p).summable
  have hdiff_sum : Summable (fun k => berPMF p k - poisPMF p k) := hb_sum.sub hp_sum
  have habs_sum : Summable (fun k => |berPMF p k - poisPMF p k|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (hb_sum.add hp_sum)
    calc |berPMF p k - poisPMF p k| ≤ |berPMF p k| + |poisPMF p k| := abs_sub _ _
      _ = berPMF p k + poisPMF p k := by
          rw [abs_of_nonneg (berPMF_nonneg hp0 hp1 k), abs_of_nonneg (poisPMF_nonneg hp0 k)]
  have hpos_eq : ∀ k : ℕ,
      |berPMF p k - poisPMF p k| = 2 * max (berPMF p k - poisPMF p k) 0 - (berPMF p k - poisPMF p k) := by
    intro k; by_cases h : 0 ≤ berPMF p k - poisPMF p k
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · push_neg at h; rw [abs_of_neg h, max_eq_right h.le]; ring
  have hmax_val : ∀ k : ℕ, max (berPMF p k - poisPMF p k) 0 =
      if k = 1 then p * (1 - Real.exp (-p)) else 0 := by
    intro k
    match k with
    | 0 =>
      simp only [berPMF, poisPMF, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        if_true, Nat.zero_ne_one, if_false]
      have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      exact max_eq_right (by linarith)
    | 1 =>
      simp only [berPMF, poisPMF, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        Nat.one_ne_zero, if_false, if_true]
      have he1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have heq : p - Real.exp (-p) * p = p * (1 - Real.exp (-p)) := by ring
      rw [heq]
      exact max_eq_left (mul_nonneg hp0 (by linarith))
    | k + 2 =>
      have hpos : 0 ≤ Real.exp (-p) * (p ^ (k + 2) / ((k + 2).factorial : ℝ)) :=
        poisPMF_nonneg hp0 (k + 2)
      simp only [berPMF, poisPMF, Nat.succ_ne_zero, if_false,
        show k + 2 ≠ 1 by omega]
      exact max_eq_right (by linarith)
  have htsum_max : ∑' k : ℕ, max (berPMF p k - poisPMF p k) 0 = p * (1 - Real.exp (-p)) := by
    simp_rw [hmax_val, tsum_ite_eq]
  have htsum_diff : ∑' k : ℕ, (berPMF p k - poisPMF p k) = 0 := by
    rw [hb_sum.tsum_sub hp_sum, (berPMF_hasSum p).tsum_eq, (poisPMF_hasSum p).tsum_eq, sub_self]
  have hmax_sum : Summable (fun k => max (berPMF p k - poisPMF p k) 0) :=
    summable_of_ne_finset_zero (s := {1}) fun k hk => by
      simp only [Finset.mem_singleton] at hk; simp [hmax_val, hk]
  have htv : tvDist (berPMF p) (poisPMF p) = p * (1 - Real.exp (-p)) := by
    unfold tvDist
    calc (1 / 2 : ℝ) * ∑' k, |berPMF p k - poisPMF p k|
        = (1 / 2 : ℝ) * ∑' k, (2 * max (berPMF p k - poisPMF p k) 0 - (berPMF p k - poisPMF p k)) := by
            congr 1; exact tsum_congr hpos_eq
      _ = (1 / 2 : ℝ) * (2 * ∑' k, max (berPMF p k - poisPMF p k) 0 - ∑' k, (berPMF p k - poisPMF p k)) := by
            rw [(hmax_sum.mul_left 2).tsum_sub hdiff_sum, tsum_mul_left]
      _ = p * (1 - Real.exp (-p)) := by rw [htsum_max, htsum_diff]; ring
  rw [htv]
  have h1mp : 1 - Real.exp (-p) ≤ p := by linarith [Real.add_one_le_exp (-p)]
  nlinarith

private lemma poisBinomPMF_zero (p : Fin 0 → ℝ) : poisBinomPMF p = poisPMF 0 := by
  ext k
  unfold poisBinomPMF poisPMF
  simp only [Finset.univ_unique, Finset.sum_singleton, neg_zero, Real.exp_zero, one_mul,
    Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Finset.prod_empty]
  cases k <;> simp

private lemma poisBinomPMF_cons {n : ℕ} (p0 : ℝ) (p' : Fin n → ℝ) :
    poisBinomPMF (Fin.cons p0 p') = pmfConv (berPMF p0) (poisBinomPMF p') := by
  ext k
  have hsplit : poisBinomPMF (Fin.cons p0 p') k =
      (1 - p0) * poisBinomPMF p' k +
        (if 1 ≤ k then p0 * poisBinomPMF p' (k - 1) else 0) := by
    unfold poisBinomPMF
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hcard : ∀ (b : Bool) (y : Fin n → Bool),
        (Finset.univ.filter fun i : Fin (n + 1) => Fin.cons (α := fun _ => Bool) b y i = true).card =
          (if b = true then 1 else 0) +
            (Finset.univ.filter fun j : Fin n => y j = true).card := by
      intro b y
      have : (Finset.univ.filter fun i : Fin (n + 1) => Fin.cons (α := fun _ => Bool) b y i = true) =
          (if b = true then {0} else ∅) ∪
            ((Finset.univ.filter fun j : Fin n => y j = true).image Fin.succ) := by
        ext i; cases i using Fin.cases with
        | zero => by_cases hb : b = true <;> simp [hb]
        | succ j => by_cases hb : b = true <;> simp [hb, Fin.succ_ne_zero]
      rw [this, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Fin.succ_injective n)]
      · by_cases hb : b = true <;> simp [hb]
      · by_cases hb : b = true <;> simp [hb, Finset.disjoint_left, Fin.succ_ne_zero]
    rw [Fintype.sum_bool]
    simp only [hcard, if_true, if_false, zero_add, Bool.false_eq_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    · by_cases hk : 1 ≤ k
      · rw [if_pos hk]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : 1 + (Finset.univ.filter fun j : Fin n => y j = true).card = k ↔
            (Finset.univ.filter fun j : Fin n => y j = true).card = k - 1 := by omega
        simp_rw [hiff]
        split_ifs <;> ring
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun y _ => by rw [if_neg (by omega)]
  rw [hsplit]
  unfold pmfConv
  cases k with
  | zero => simp [berPMF]
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [berPMF, if_true, Nat.sub_zero, Nat.succ_ne_zero, if_false,
      Nat.add_eq_right, zero_mul, Finset.sum_const_zero, add_zero,
      Nat.add_sub_cancel, show 1 ≤ k + 1 by omega]
    ring

private lemma tvDist_poisBinom_pois_le :
    ∀ {n : ℕ} (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      tvDist (poisBinomPMF p) (poisPMF (∑ i : Fin n, p i)) ≤ ∑ i : Fin n, (p i) ^ 2
  | 0, p, _ => by
    simp [poisBinomPMF_zero, tvDist]
  | n + 1, p, hp => by
    set p0 := p 0
    set p' : Fin n → ℝ := fun j => p j.succ
    have hpeq : Fin.cons p0 p' = p := by ext i; cases i using Fin.cases <;> rfl
    rw [← hpeq, Fin.sum_univ_succ, Fin.sum_univ_succ, poisBinomPMF_cons, ← poisPMF_conv]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hp0 : 0 ≤ p0 ∧ p0 ≤ 1 := hp 0
    have hp' : ∀ j, 0 ≤ p' j ∧ p' j ≤ 1 := fun j => hp j.succ
    have hlam' : 0 ≤ ∑ j : Fin n, p' j := Finset.sum_nonneg fun j _ => (hp' j).1
    have hpb_nonneg : ∀ k, 0 ≤ poisBinomPMF p' k := fun k =>
      Finset.sum_nonneg fun x _ => by
        split_ifs
        · exact Finset.prod_nonneg fun j _ => by split_ifs <;> linarith [(hp' j).1, (hp' j).2]
        · exact le_rfl
    have hpb_hasSum : HasSum (poisBinomPMF p') 1 := by
      have hsup : ∀ k > n, poisBinomPMF p' k = 0 := fun k hk =>
        Finset.sum_eq_zero fun x _ => by
          rw [if_neg]
          have : (Finset.univ.filter fun j : Fin n => x j = true).card ≤ n :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          omega
      have hsum_eq : ∑ k ∈ Finset.range (n + 1), poisBinomPMF p' k = 1 := by
        unfold poisBinomPMF
        rw [Finset.sum_comm]
        have h1 : ∀ x : Fin n → Bool,
            ∑ k ∈ Finset.range (n + 1),
              (if (Finset.univ.filter fun j : Fin n => x j = true).card = k then
                ∏ j : Fin n, if x j = true then p' j else 1 - p' j else 0) =
            ∏ j : Fin n, if x j = true then p' j else 1 - p' j := fun x => by
          have hmem : (Finset.univ.filter fun j : Fin n => x j = true).card ∈ Finset.range (n + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)))
          simp [hmem]
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => if b = true then p' j else 1 - p' j)]
        exact Finset.prod_eq_one fun j _ => by rw [Fintype.sum_bool]; simp
      rw [← hsum_eq]
      exact hasSum_sum_of_ne_finset_zero fun k hk =>
        hsup k (Nat.lt_of_not_ge fun hle => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    have htri : tvDist (pmfConv (berPMF p0) (poisBinomPMF p'))
          (pmfConv (poisPMF p0) (poisPMF (∑ j : Fin n, p' j))) ≤
        tvDist (pmfConv (berPMF p0) (poisBinomPMF p'))
          (pmfConv (poisPMF p0) (poisBinomPMF p')) +
        tvDist (pmfConv (poisPMF p0) (poisBinomPMF p'))
          (pmfConv (poisPMF p0) (poisPMF (∑ j : Fin n, p' j))) := by
      unfold tvDist
      have hconv_abs : ∀ (μ ν : ℕ → ℝ) (hμ0 : ∀ k, 0 ≤ μ k) (hν0 : ∀ k, 0 ≤ ν k)
          (hμ1 : HasSum μ 1) (hν1 : HasSum ν 1), Summable (fun k => |μ k - ν k|) := by
        intro μ ν hμ0 hν0 hμ1 hν1
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
          (hμ1.summable.add hν1.summable)
        calc |μ k - ν k| ≤ |μ k| + |ν k| := abs_sub _ _
          _ = μ k + ν k := by rw [abs_of_nonneg (hμ0 k), abs_of_nonneg (hν0 k)]
      have hs1 := hconv_abs _ _
        (pmfConv_nonneg (berPMF_nonneg hp0.1 hp0.2) hpb_nonneg)
        (pmfConv_nonneg (poisPMF_nonneg hp0.1) hpb_nonneg)
        (pmfConv_hasSum (berPMF_nonneg hp0.1 hp0.2) hpb_nonneg (berPMF_hasSum p0) hpb_hasSum)
        (pmfConv_hasSum (poisPMF_nonneg hp0.1) hpb_nonneg (poisPMF_hasSum p0) hpb_hasSum)
      have hs2 := hconv_abs _ _
        (pmfConv_nonneg (poisPMF_nonneg hp0.1) hpb_nonneg)
        (pmfConv_nonneg (poisPMF_nonneg hp0.1) (poisPMF_nonneg hlam'))
        (pmfConv_hasSum (poisPMF_nonneg hp0.1) hpb_nonneg (poisPMF_hasSum p0) hpb_hasSum)
        (pmfConv_hasSum (poisPMF_nonneg hp0.1) (poisPMF_nonneg hlam')
          (poisPMF_hasSum p0) (poisPMF_hasSum _))
      have hle : ∑' k, |pmfConv (berPMF p0) (poisBinomPMF p') k -
            pmfConv (poisPMF p0) (poisPMF (∑ j : Fin n, p' j)) k| ≤
          ∑' k, |pmfConv (berPMF p0) (poisBinomPMF p') k -
            pmfConv (poisPMF p0) (poisBinomPMF p') k| +
          ∑' k, |pmfConv (poisPMF p0) (poisBinomPMF p') k -
            pmfConv (poisPMF p0) (poisPMF (∑ j : Fin n, p' j)) k| := by
        rw [← hs1.tsum_add hs2]
        refine Summable.tsum_le_tsum (fun k => abs_sub_le _ _ _) ?_ (hs1.add hs2)
        exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_sub_le _ _ _)
          (hs1.add hs2)
      linarith
    have hstep1 : tvDist (pmfConv (berPMF p0) (poisBinomPMF p'))
          (pmfConv (poisPMF p0) (poisBinomPMF p')) ≤ tvDist (berPMF p0) (poisPMF p0) :=
      tvDist_conv_left_le
        (by simpa [abs_of_nonneg (berPMF_nonneg hp0.1 hp0.2 _)] using (berPMF_hasSum p0).summable)
        (by simpa [abs_of_nonneg (poisPMF_nonneg hp0.1 _)] using (poisPMF_hasSum p0).summable)
        hpb_nonneg hpb_hasSum
    have hstep2 : tvDist (pmfConv (poisPMF p0) (poisBinomPMF p'))
          (pmfConv (poisPMF p0) (poisPMF (∑ j : Fin n, p' j))) ≤
        tvDist (poisBinomPMF p') (poisPMF (∑ j : Fin n, p' j)) := by
      have hc1 : pmfConv (poisPMF p0) (poisBinomPMF p') = pmfConv (poisBinomPMF p') (poisPMF p0) :=
        funext (pmfConv_comm _ _)
      have hc2 : pmfConv (poisPMF p0) (poisPMF (∑ j : Fin n, p' j)) =
          pmfConv (poisPMF (∑ j : Fin n, p' j)) (poisPMF p0) := funext (pmfConv_comm _ _)
      rw [hc1, hc2]
      exact tvDist_conv_left_le
        (by simpa [abs_of_nonneg (hpb_nonneg _)] using hpb_hasSum.summable)
        (by simpa [abs_of_nonneg (poisPMF_nonneg hlam' _)] using (poisPMF_hasSum _).summable)
        (poisPMF_nonneg hp0.1) (poisPMF_hasSum p0)
    have h1 := tvDist_ber_pois_le hp0.1 hp0.2
    have h2 := tvDist_poisBinom_pois_le p' hp'
    have hconv_eq : pmfConv (poisPMF p0) (poisPMF (∑ j : Fin n, p' j)) =
        poisPMF (p0 + ∑ j : Fin n, p' j) := poisPMF_conv p0 _
    rw [hconv_eq] at htri hstep2 ⊢
    linarith

/-- Standard 1D Gaussian probability density function. -/
noncomputable def stdGaussPdf (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- Recursive `d`-dimensional Euclidean space `ℝ^d` for clean product-measure induction. -/
def GaussSpace : ℕ → Type
  | 0 => Unit
  | d + 1 => ℝ × GaussSpace d

instance instMeasurableSpaceGaussSpace : ∀ d : ℕ, MeasurableSpace (GaussSpace d)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | d + 1 => @Prod.instMeasurableSpace ℝ (GaussSpace d) inferInstance (instMeasurableSpaceGaussSpace d)

/-- Standard 1D Gaussian measure `N(0, 1)`. -/
noncomputable def stdGaussMeas : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (stdGaussPdf x)

/-- Product `N(0, I_d)` measure on `GaussSpace d`. -/
noncomputable def gaussProdMeas : ∀ d : ℕ, Measure (GaussSpace d)
  | 0 => Measure.dirac ()
  | d + 1 => stdGaussMeas.prod (gaussProdMeas d)

/-- Sum of squares `∑_{i=1}^d x_i²` on `GaussSpace d`. -/
def chiSqFun : ∀ d : ℕ, GaussSpace d → ℝ
  | 0, _ => 0
  | d + 1, (x, rest) => x ^ 2 + chiSqFun d rest

/-- Canonical measurable map `GaussSpace d → (Fin d → ℝ)`. -/
def gaussSpaceToFin : ∀ d : ℕ, GaussSpace d → (Fin d → ℝ)
  | 0, _ => Fin.elim0
  | d + 1, (x, rest) => Fin.cons x (gaussSpaceToFin d rest)

/-- Standard `d`-dimensional Gaussian measure `N(0, I_d)` on `Fin d → ℝ`. -/
noncomputable def stdGaussN (d : ℕ) : Measure (Fin d → ℝ) :=
  (gaussProdMeas d).map (gaussSpaceToFin d)

private lemma chiSq1_lintegral {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2)) ∂stdGaussMeas =
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * t))) := by
  have h1m : 0 < 1 - 2 * t := by linarith
  have hb : 0 < (1 - 2 * t) / 2 := by linarith
  have hpdf_meas : Measurable (fun x : ℝ => ENNReal.ofReal (stdGaussPdf x)) := by
    unfold stdGaussPdf; fun_prop
  rw [stdGaussMeas, lintegral_withDensity_eq_lintegral_mul _ hpdf_meas (by fun_prop)]
  have hmul : ∀ x : ℝ, ENNReal.ofReal (stdGaussPdf x) * ENNReal.ofReal (Real.exp (t * x ^ 2)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2)) := by
    intro x
    unfold stdGaussPdf
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hfun : ((fun x => ENNReal.ofReal (stdGaussPdf x)) * fun x => ENNReal.ofReal (Real.exp (t * x ^ 2))) =
    (fun x => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2))) :=
    funext hmul
  rw [hfun]
  have hint : Integrable (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_pos _).le)]
  congr 1
  rw [integral_const_mul, integral_gaussian ((1 - 2 * t) / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 - 2 * t) / 2)) =
      (Real.sqrt (1 - 2 * t))⁻¹ := by
    have hdiv : Real.pi / ((1 - 2 * t) / 2) = 2 * Real.pi / (1 - 2 * t) := by
      field_simp [h1m.ne']
    rw [hdiv, Real.sqrt_div (by linarith)]
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr h1m).ne']
  rw [hval, Real.sqrt_eq_rpow, ← Real.rpow_neg h1m.le, Real.rpow_def_of_pos h1m]
  congr 1; ring

private lemma isProb_stdGaussMeas : IsProbabilityMeasure stdGaussMeas := by
  constructor
  have h := chiSq1_lintegral (t := 0) (by norm_num)
  simpa using h

private lemma isProb_gaussProdMeas : ∀ d : ℕ, IsProbabilityMeasure (gaussProdMeas d)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | d + 1 =>
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ stdGaussMeas (gaussProdMeas d)
      isProb_stdGaussMeas (isProb_gaussProdMeas d)

private lemma measurable_chiSqFun : ∀ d : ℕ, Measurable (chiSqFun d)
  | 0 => measurable_const
  | d + 1 => (measurable_fst.pow_const 2).add ((measurable_chiSqFun d).comp measurable_snd)

private lemma measurable_gaussSpaceToFin : ∀ d : ℕ, Measurable (gaussSpaceToFin d)
  | 0 => measurable_pi_lambda _ fun i => Fin.elim0 i
  | d + 1 => measurable_pi_lambda _ fun i => by
    cases i using Fin.cases with
    | zero => exact measurable_fst
    | succ j =>
      exact (measurable_pi_apply j).comp ((measurable_gaussSpaceToFin d).comp measurable_snd)

private lemma sum_sq_gaussSpaceToFin :
    ∀ (d : ℕ) (z : GaussSpace d), ∑ i : Fin d, (gaussSpaceToFin d z i) ^ 2 = chiSqFun d z
  | 0, _ => by simp [chiSqFun]
  | d + 1, (x, rest) => by
    rw [Fin.sum_univ_succ, chiSqFun]
    simp [gaussSpaceToFin, sum_sq_gaussSpaceToFin d rest]

private lemma chiSqD_lintegral :
    ∀ (d : ℕ) {t : ℝ}, t < 1 / 2 →
      ∫⁻ z : GaussSpace d, ENNReal.ofReal (Real.exp (t * (chiSqFun d z - d)))
        ∂(gaussProdMeas d) =
      ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * Real.log (1 - 2 * t) - (d : ℝ) * t))
  | 0, _, _ => by
    simp [gaussProdMeas, chiSqFun]
  | d + 1, t, ht => by
    haveI : IsProbabilityMeasure stdGaussMeas := isProb_stdGaussMeas
    haveI : IsProbabilityMeasure (gaussProdMeas d) := isProb_gaussProdMeas d
    have hsplit : ∀ z : GaussSpace (d + 1),
        ENNReal.ofReal (Real.exp (t * (chiSqFun (d + 1) z - ↑(d + 1)))) =
          ENNReal.ofReal (Real.exp (t * z.1 ^ 2 - t)) *
            ENNReal.ofReal (Real.exp (t * (chiSqFun d z.2 - d))) := by
      rintro ⟨x, rest⟩
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; simp only [chiSqFun, Nat.cast_add, Nat.cast_one]; ring
    show ∫⁻ z : ℝ × GaussSpace d, _ ∂(stdGaussMeas.prod (gaussProdMeas d)) = _
    simp_rw [hsplit]
    rw [lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (Real.exp (t * x ^ 2 - t)))
      (g := fun y : GaussSpace d => ENNReal.ofReal (Real.exp (t * (chiSqFun d y - d))))
      (by fun_prop)
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp
          (measurable_const.mul ((measurable_chiSqFun d).sub measurable_const)))).aemeasurable]
    have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2 - t)) ∂stdGaussMeas =
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * t) - t)) := by
      have hm : ∀ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2 - t)) =
          ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (Real.exp (t * x ^ 2)) := fun x => by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      have hm_meas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t * x ^ 2))) := by fun_prop
      simp_rw [hm]
      rw [lintegral_const_mul _ hm_meas, chiSq1_lintegral ht]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    rw [h1, chiSqD_lintegral d ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring

/-- Scalar Laurent–Massart upper-tail CGF bound: `-(1/2) log(1 - 2t) - t ≤ t²/(1 - 2t)`. -/
private lemma lm_upper_cgf_scalar {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * t) - t ≤ t ^ 2 / (1 - 2 * t) := by
  let φ : ℝ → ℝ := fun s => s ^ 2 / (1 - 2 * s) + (1 / 2) * Real.log (1 - 2 * s) + s
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt φ (2 * s ^ 2 / (1 - 2 * s) ^ 2) s := by
    intro s hs
    have hne : 1 - 2 * s ≠ 0 := by linarith [hs.2]
    have h1 : HasDerivAt (fun r => r ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h2 : HasDerivAt (fun r => 1 - 2 * r) (-2) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)
    have hq : HasDerivAt (fun r => r ^ 2 / (1 - 2 * r))
        ((2 * s * (1 - 2 * s) - s ^ 2 * (-2)) / (1 - 2 * s) ^ 2) s := h1.div h2 hne
    have hl : HasDerivAt (fun r => (1 / 2 : ℝ) * Real.log (1 - 2 * r))
        ((1 / 2 : ℝ) * (-2 / (1 - 2 * s))) s := (h2.log hne).const_mul (1 / 2)
    have htot := (hq.add hl).add (hasDerivAt_id s)
    convert htot using 1
    field_simp [hne]; ring
  have hmono : MonotoneOn φ (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (hderiv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hderiv s (Set.Ioo_subset_Icc_self hs)).deriv]
        exact div_nonneg (by positivity) (sq_nonneg _))
  have hle : φ 0 ≤ φ t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [φ, zero_pow two_ne_zero, zero_div, mul_zero, sub_zero, Real.log_one, add_zero] at hle
  linarith

/-- Scalar Laurent–Massart lower-tail CGF bound: `-(1/2) log(1 + 2t) + t ≤ t²`. -/
private lemma lm_lower_cgf_scalar {t : ℝ} (ht0 : 0 ≤ t) :
    -(1 / 2 : ℝ) * Real.log (1 + 2 * t) + t ≤ t ^ 2 := by
  let ψ : ℝ → ℝ := fun s => s ^ 2 + (1 / 2) * Real.log (1 + 2 * s) - s
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt ψ (4 * s ^ 2 / (1 + 2 * s)) s := by
    intro s hs
    have hne : 1 + 2 * s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun r => r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h2 : HasDerivAt (fun r => 1 + 2 * r) 2 s := by
      have hc := (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul (2 : ℝ))
      convert hc using 1; simp
    have hl : HasDerivAt (fun r => (1 / 2 : ℝ) * Real.log (1 + 2 * r))
        ((1 / 2 : ℝ) * (2 / (1 + 2 * s))) s := (h2.log hne).const_mul (1 / 2)
    have htot := (h1.add hl).sub (hasDerivAt_id s)
    have heq_d : 2 * s + 1 / 2 * (2 / (1 + 2 * s)) - 1 = 4 * s ^ 2 / (1 + 2 * s) := by
      field_simp [hne]; ring
    rw [← heq_d]
    exact htot
  have hmono : MonotoneOn ψ (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (hderiv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hderiv s (Set.Ioo_subset_Icc_self hs)).deriv]
        exact div_nonneg (by positivity) (by linarith [hs.1]))
  have hle : ψ 0 ≤ ψ t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [ψ, zero_pow two_ne_zero, mul_zero, add_zero, Real.log_one, sub_zero] at hle
  linarith

/-- **Theorem 3 (`lecam_poisson_stein_and_laurent_massart`)**:
    (1) Exact Poisson Stein identity characterization (`p = poisPMF λ ↔` Stein identity);
    (2) Le Cam's Poisson approximation `TV(∑ Ber(p_i), Poi(∑ p_i)) ≤ ∑ p_i²` for all `n` and `p_i ∈ [0, 1]`;
    (3) Laurent–Massart (2000) `χ²_d` upper/lower CGF bounds and exact `d`-D Gaussian `N(0, I_d)`
        upper/lower tail inequalities for all `d : ℕ` and `x ≥ 0`. -/
theorem lecam_poisson_stein_and_laurent_massart :
    (∀ {lam : ℝ}, 0 ≤ lam →
      (∀ g : ℕ → ℝ, (∃ B : ℝ, ∀ k, |g k| ≤ B) →
        ∑' k : ℕ, poisPMF lam k * (lam * g (k + 1) - (k : ℝ) * g k) = 0)) ∧
    (∀ {lam : ℝ} {p : ℕ → ℝ}, 0 ≤ lam → (∀ k, 0 ≤ p k) → HasSum p 1 →
      (∀ m : ℕ,
        ∑' k : ℕ, p k * (lam * (if k + 1 = m + 1 then (1 : ℝ) else 0) -
          (k : ℝ) * (if k = m + 1 then (1 : ℝ) else 0)) = 0) →
      ∀ k : ℕ, p k = poisPMF lam k) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      tvDist (poisBinomPMF p) (poisPMF (∑ i : Fin n, p i)) ≤ ∑ i : Fin n, (p i) ^ 2) ∧
    (∀ {d t : ℝ}, 0 ≤ d → 0 ≤ t → t < 1 / 2 →
      -(d / 2) * Real.log (1 - 2 * t) - d * t ≤ d * t ^ 2 / (1 - 2 * t)) ∧
    (∀ {d t : ℝ}, 0 ≤ d → 0 ≤ t →
      -(d / 2) * Real.log (1 + 2 * t) + d * t ≤ d * t ^ 2) ∧
    (∀ (d : ℕ) {x : ℝ}, 0 ≤ x →
      stdGaussN d {v : Fin d → ℝ |
        2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ (∑ i : Fin d, (v i) ^ 2) - (d : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-x)) ∧
      (1 ≤ d → stdGaussN d {v : Fin d → ℝ |
        (∑ i : Fin d, (v i) ^ 2) - (d : ℝ) ≤ -2 * Real.sqrt ((d : ℝ) * x)} ≤
          ENNReal.ofReal (Real.exp (-x)))) := by
  refine ⟨?_, ?_, fun p hp => tvDist_poisBinom_pois_le p hp, ?_, ?_, ?_⟩
  · -- Poisson Stein identity (forward direction)
    intro lam hlam g ⟨B, hB⟩
    have hshift : ∀ k : ℕ, poisPMF lam k * (lam * g (k + 1)) =
        poisPMF lam (k + 1) * (((k + 1 : ℕ) : ℝ) * g (k + 1)) := by
      intro k
      simp only [poisPMF, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
    have hterm_sum : Summable (fun k : ℕ => poisPMF lam k * (lam * g (k + 1))) := by
      refine Summable.of_norm_bounded (g := fun k => (lam * max B 0) * poisPMF lam k)
        ((poisPMF_hasSum lam).summable.mul_left _) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisPMF_nonneg hlam k), abs_mul,
        abs_of_nonneg hlam]
      have hBg : |g (k + 1)| ≤ max B 0 := le_trans (hB (k + 1)) (le_max_left _ _)
      have hmul : lam * |g (k + 1)| ≤ lam * max B 0 := mul_le_mul_of_nonneg_left hBg hlam
      nlinarith [poisPMF_nonneg hlam k]
    have hterm2_sum : Summable (fun k : ℕ => poisPMF lam k * ((k : ℝ) * g k)) := by
      have hsh : Summable (fun k : ℕ => poisPMF lam (k + 1) * (((k + 1 : ℕ) : ℝ) * g (k + 1))) := by
        simpa [hshift] using hterm_sum
      exact (summable_nat_add_iff 1).mp hsh
    calc ∑' k : ℕ, poisPMF lam k * (lam * g (k + 1) - (k : ℝ) * g k)
        = ∑' k : ℕ, (poisPMF lam k * (lam * g (k + 1)) - poisPMF lam k * ((k : ℝ) * g k)) := by
            congr 1; ext k; ring
      _ = (∑' k : ℕ, poisPMF lam k * (lam * g (k + 1))) -
            (∑' k : ℕ, poisPMF lam k * ((k : ℝ) * g k)) := hterm_sum.tsum_sub hterm2_sum
      _ = (∑' k : ℕ, poisPMF lam (k + 1) * (((k + 1 : ℕ) : ℝ) * g (k + 1))) -
            (poisPMF lam 0 * ((0 : ℝ) * g 0) +
              ∑' k : ℕ, poisPMF lam (k + 1) * (((k + 1 : ℕ) : ℝ) * g (k + 1))) := by
            congr 1
            · exact tsum_congr hshift
            · simpa using hterm2_sum.tsum_eq_zero_add
      _ = 0 := by simp
  · -- Poisson Stein identity (converse direction)
    intro lam p hlam hp0 hp1 hstein
    have hrec : ∀ m : ℕ, p (m + 1) = lam / ((m + 1 : ℕ) : ℝ) * p m := by
      intro m
      have hm := hstein m
      have hfn : ∀ k : ℕ,
          p k * (lam * (if k + 1 = m + 1 then (1 : ℝ) else 0) -
            (k : ℝ) * (if k = m + 1 then (1 : ℝ) else 0)) =
          (if k = m then lam * p m else 0) -
          (if k = m + 1 then ((m + 1 : ℕ) : ℝ) * p (m + 1) else 0) := by
        intro k
        by_cases hk1 : k = m
        · subst hk1; simp [mul_comm]
        · by_cases hk2 : k = m + 1
          · subst hk2; simp [mul_comm]; push_cast; ring
          · simp [hk1, hk2, show k + 1 ≠ m + 1 by omega]
      simp_rw [hfn] at hm
      have hs1 : Summable (fun k : ℕ => if k = m then lam * p m else 0) :=
        summable_of_ne_finset_zero (s := {m}) fun k hk => by simp_all
      have hs2 : Summable (fun k : ℕ => if k = m + 1 then ((m + 1 : ℕ) : ℝ) * p (m + 1) else 0) :=
        summable_of_ne_finset_zero (s := {m + 1}) fun k hk => by simp_all
      rw [hs1.tsum_sub hs2, tsum_ite_eq, tsum_ite_eq] at hm
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hm1] at hm ⊢; linarith
    have hform : ∀ k : ℕ, p k = p 0 * (lam ^ k / (k.factorial : ℝ)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [hrec k, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
    have hexp_sum : HasSum (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ lam
    have hp0_eq : p 0 = Real.exp (-lam) := by
      have h1 : HasSum p (p 0 * Real.exp lam) := by
        have hp_eq : p = fun k => p 0 * (lam ^ k / (k.factorial : ℝ)) := funext hform
        rw [hp_eq]
        simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
          hexp_sum.mul_left (p 0)
      have heq : p 0 * Real.exp lam = 1 := h1.unique hp1
      rw [Real.exp_neg]
      exact eq_inv_of_mul_eq_one_left heq
    intro k; rw [hform k, hp0_eq]; rfl
  · -- Upper CGF
    intro d t hd ht0 ht1
    have h := mul_le_mul_of_nonneg_left (lm_upper_cgf_scalar ht0 ht1) hd
    have heq1 : d * (-(1 / 2 : ℝ) * Real.log (1 - 2 * t) - t) =
        -(d / 2) * Real.log (1 - 2 * t) - d * t := by ring
    have heq2 : d * (t ^ 2 / (1 - 2 * t)) = d * t ^ 2 / (1 - 2 * t) := by ring
    linarith
  · -- Lower CGF
    intro d t hd ht0
    have h := mul_le_mul_of_nonneg_left (lm_lower_cgf_scalar ht0) hd
    have heq1 : d * (-(1 / 2 : ℝ) * Real.log (1 + 2 * t) + t) =
        -(d / 2) * Real.log (1 + 2 * t) + d * t := by ring
    linarith
  · -- Exact d-D Gaussian Laurent–Massart upper & lower tails
    intro d x hx
    haveI : IsProbabilityMeasure (gaussProdMeas d) := isProb_gaussProdMeas d
    haveI : IsProbabilityMeasure (stdGaussN d) :=
      Measure.isProbabilityMeasure_map (measurable_gaussSpaceToFin d).aemeasurable
    by_cases hd0 : d = 0
    · subst hd0
      have hle : stdGaussN 0 {v : Fin 0 → ℝ |
          2 * Real.sqrt (((0 : ℕ) : ℝ) * x) + 2 * x ≤ (∑ i : Fin 0, (v i) ^ 2) - ((0 : ℕ) : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-x)) := by
        by_cases hx0 : x = 0
        · subst hx0; simpa using prob_le_one (μ := stdGaussN 0)
        · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
          have hemp : ({v : Fin 0 → ℝ |
              2 * Real.sqrt ((0 : ℝ) * x) + 2 * x ≤ (∑ i : Fin 0, (v i) ^ 2) - 0} : Set _) = ∅ := by
            ext v; simp; linarith
          simp only [Nat.cast_zero] at ⊢
          rw [hemp, measure_empty]; exact zero_le _
      exact ⟨hle, fun h => by omega⟩
    · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨by simpa using prob_le_one (μ := stdGaussN d),
          fun _ => by simpa using prob_le_one (μ := stdGaussN d)⟩
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
        have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
        have hms_up : MeasurableSet {v : Fin d → ℝ |
            2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ (∑ i : Fin d, (v i) ^ 2) - (d : ℝ)} :=
          measurableSet_le measurable_const
            ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).sub
              measurable_const)
        have hms_lo : MeasurableSet {v : Fin d → ℝ |
            (∑ i : Fin d, (v i) ^ 2) - (d : ℝ) ≤ -2 * Real.sqrt ((d : ℝ) * x)} :=
          measurableSet_le
            ((Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2).sub
              measurable_const)
            measurable_const
        constructor
        · -- Upper tail via Chernoff at `t = √x / (√d + 2√x) ∈ (0, 1/2)`
          set t := Real.sqrt x / (Real.sqrt d + 2 * Real.sqrt x)
          have hden : 0 < Real.sqrt d + 2 * Real.sqrt x := by linarith
          have ht0 : 0 < t := div_pos hsx hden
          have ht1 : t < 1 / 2 := by
            rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]; linarith
          set u := 2 * Real.sqrt ((d : ℝ) * x) + 2 * x
          rw [stdGaussN, Measure.map_apply (measurable_gaussSpaceToFin d) hms_up]
          have hpre : gaussSpaceToFin d ⁻¹' {v : Fin d → ℝ | u ≤ (∑ i : Fin d, (v i) ^ 2) - d} ⊆
              {z : GaussSpace d | ENNReal.ofReal (Real.exp (t * u)) ≤
                ENNReal.ofReal (Real.exp (t * (chiSqFun d z - d)))} := by
            intro z hz
            simp only [Set.mem_preimage, Set.mem_setOf_eq, sum_sq_gaussSpaceToFin] at hz ⊢
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht0.le))
          have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussProdMeas d)
            (f := fun z => ENNReal.ofReal (Real.exp (t * (chiSqFun d z - (d : ℝ)))))
            ((ENNReal.measurable_ofReal.comp
              (Real.measurable_exp.comp
                ((measurable_const (a := t)).mul ((measurable_chiSqFun d).sub (measurable_const (a := (d : ℝ))))))).aemeasurable)
            (ENNReal.ofReal (Real.exp (t * u)))
          have hbound : (gaussProdMeas d) {z : GaussSpace d |
              ENNReal.ofReal (Real.exp (t * u)) ≤
                ENNReal.ofReal (Real.exp (t * (chiSqFun d z - d)))} ≤
              ENNReal.ofReal (Real.exp (-(t * u) + (-((d : ℝ) / 2) * Real.log (1 - 2 * t) - d * t))) := by
            rw [chiSqD_lintegral d ht1] at hmarkov
            calc (gaussProdMeas d) _
                ≤ ENNReal.ofReal (Real.exp (-(t * u))) *
                    ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * Real.log (1 - 2 * t) - d * t)) := by
                    have hinv : ENNReal.ofReal (Real.exp (-(t * u))) *
                        ENNReal.ofReal (Real.exp (t * u)) = 1 := by
                      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
                    have := mul_le_mul_left' hmarkov (ENNReal.ofReal (Real.exp (-(t * u))))
                    rwa [← mul_assoc, hinv, one_mul] at this
              _ = ENNReal.ofReal (Real.exp (-(t * u) + (-((d : ℝ) / 2) * Real.log (1 - 2 * t) - d * t))) := by
                    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine le_trans (measure_mono hpre) (le_trans hbound (ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr ?_)))
          have hcgf := mul_le_mul_of_nonneg_left (lm_upper_cgf_scalar ht0.le ht1) hdpos.le
          have hopt : (d : ℝ) * t ^ 2 / (1 - 2 * t) - t * u = -x := by
            have h1mt : 1 - 2 * t = Real.sqrt d / (Real.sqrt d + 2 * Real.sqrt x) := by
              simp only [t]; field_simp [hden.ne']; ring
            have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
            have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
            have hsqdx : Real.sqrt ((d : ℝ) * x) = Real.sqrt d * Real.sqrt x :=
              Real.sqrt_mul hdpos.le x
            rw [h1mt]
            simp only [t, u, hsqdx]
            field_simp [hden.ne', hsd.ne']
            nlinarith [hsqd, hsqx]
          have heq1 : (d : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - 2 * t) - t) =
              -((d : ℝ) / 2) * Real.log (1 - 2 * t) - d * t := by ring
          have heq2 : (d : ℝ) * (t ^ 2 / (1 - 2 * t)) = (d : ℝ) * t ^ 2 / (1 - 2 * t) := by ring
          linarith
        · -- Lower tail via Chernoff at `t = √x / √d > 0`
          intro _
          set t := Real.sqrt x / Real.sqrt d
          have ht0 : 0 < t := div_pos hsx hsd
          have ht_lt : -t < 1 / 2 := by linarith
          set u := 2 * Real.sqrt ((d : ℝ) * x)
          rw [stdGaussN, Measure.map_apply (measurable_gaussSpaceToFin d) hms_lo]
          have hpre : gaussSpaceToFin d ⁻¹' {v : Fin d → ℝ | (∑ i : Fin d, (v i) ^ 2) - d ≤ -u} ⊆
              {z : GaussSpace d | ENNReal.ofReal (Real.exp (t * u)) ≤
                ENNReal.ofReal (Real.exp ((-t) * (chiSqFun d z - d)))} := by
            intro z hz
            simp only [Set.mem_preimage, Set.mem_setOf_eq, sum_sq_gaussSpaceToFin] at hz ⊢
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
          have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussProdMeas d)
            (f := fun z => ENNReal.ofReal (Real.exp ((-t) * (chiSqFun d z - (d : ℝ)))))
            ((ENNReal.measurable_ofReal.comp
              (Real.measurable_exp.comp
                ((measurable_const (a := -t)).mul ((measurable_chiSqFun d).sub (measurable_const (a := (d : ℝ))))))).aemeasurable)
            (ENNReal.ofReal (Real.exp (t * u)))
          rw [chiSqD_lintegral d ht_lt] at hmarkov
          have hbound : (gaussProdMeas d) {z : GaussSpace d |
              ENNReal.ofReal (Real.exp (t * u)) ≤
                ENNReal.ofReal (Real.exp ((-t) * (chiSqFun d z - d)))} ≤
              ENNReal.ofReal (Real.exp (-(t * u) + (-((d : ℝ) / 2) * Real.log (1 + 2 * t) + d * t))) := by
            have hinv : ENNReal.ofReal (Real.exp (-(t * u))) *
                ENNReal.ofReal (Real.exp (t * u)) = 1 := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
            have hstep := mul_le_mul_left' hmarkov (ENNReal.ofReal (Real.exp (-(t * u))))
            rw [← mul_assoc, hinv, one_mul] at hstep
            refine le_trans hstep ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
            have : 1 - 2 * (-t) = 1 + 2 * t := by ring
            rw [this]; linarith
          refine le_trans (measure_mono (by simpa only [u, neg_mul] using hpre))
            (le_trans hbound (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
          have hcgf := mul_le_mul_of_nonneg_left (lm_lower_cgf_scalar ht0.le) hdpos.le
          have hopt : (d : ℝ) * t ^ 2 - t * u = -x := by
            have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
            have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
            have hsqdx : Real.sqrt ((d : ℝ) * x) = Real.sqrt d * Real.sqrt x :=
              Real.sqrt_mul hdpos.le x
            simp only [t, u, hsqdx]
            field_simp [hsd.ne']
            nlinarith [hsqd, hsqx]
          have heq1 : (d : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 + 2 * t) + t) =
              -((d : ℝ) / 2) * Real.log (1 + 2 * t) + d * t := by ring
          linarith

end PoissonAndChiSq

/-! ## Section 4: Efron–Stein Variance Inequality, Paley–Zygmund, Bhatia–Davis & Witnesses -/

section EfronSteinAndWitness

/-- Product probability mass function on `Fin n → α`. -/
def prodPMF {n : ℕ} {α : Type*} (p : Fin n → α → ℝ) (x : Fin n → α) : ℝ :=
  ∏ i : Fin n, p i (x i)

/-- Expectation under `prodPMF p`. -/
def prodExp {n : ℕ} {α : Type*} [Fintype α] (p : Fin n → α → ℝ) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x : Fin n → α, prodPMF p x * f x

/-- Variance under `prodPMF p`. -/
def prodVar {n : ℕ} {α : Type*} [Fintype α] (p : Fin n → α → ℝ) (f : (Fin n → α) → ℝ) : ℝ :=
  prodExp p fun x => (f x - prodExp p f) ^ 2

/-- Coordinate conditional expectation `E_i[f](x)` resampling coordinate `i`. -/
def condExpCoord {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin n → α → ℝ) (i : Fin n) (f : (Fin n → α) → ℝ) (x : Fin n → α) : ℝ :=
  ∑ a : α, p i a * f (Function.update x i a)

/-- Coordinate conditional variance `Var_i(f)(x)` resampling coordinate `i`. -/
def condVarCoord {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin n → α → ℝ) (i : Fin n) (f : (Fin n → α) → ℝ) (x : Fin n → α) : ℝ :=
  ∑ a : α, p i a * (f (Function.update x i a) - condExpCoord p i f x) ^ 2

/-- Independent-copy swap difference `½ E[(f(X) - f(X^{(i)}))²]`. -/
noncomputable def efronSteinDiff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin n → α → ℝ) (i : Fin n) (f : (Fin n → α) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin n → α, ∑ a : α,
    prodPMF p x * p i a * (f x - f (Function.update x i a)) ^ 2

private lemma prodPMF_sum_one {n : ℕ} {α : Type*} [Fintype α]
    (p : Fin n → α → ℝ) (hsum : ∀ i, ∑ a : α, p i a = 1) :
    ∑ x : Fin n → α, prodPMF p x = 1 := by
  unfold prodPMF
  rw [← Fintype.prod_sum p]
  exact Finset.prod_eq_one fun i _ => hsum i

private lemma efron_stein_ineq :
    ∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
      (p : Fin n → α → ℝ) (hnn : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a : α, p i a = 1)
      (f : (Fin n → α) → ℝ),
      prodVar p f ≤ ∑ i : Fin n, prodExp p (condVarCoord p i f)
  | 0, α, _, _, p, _, _, f => by
    have hdef : (default : Fin 0 → α) = Fin.elim0 := Subsingleton.elim _ _
    simp [prodVar, prodExp, prodPMF, Finset.univ_unique, hdef]
  | n + 1, α, _, _, p, hnn, hsum, f => by
    let p' : Fin n → α → ℝ := fun j => p j.succ
    have hnn' : ∀ j a, 0 ≤ p' j a := fun j a => hnn j.succ a
    have hsum' : ∀ j, ∑ a : α, p' j a = 1 := fun j => hsum j.succ
    have hprob' : ∑ y : Fin n → α, prodPMF p' y = 1 := prodPMF_sum_one p' hsum'
    have hprob0 : ∑ a : α, p 0 a = 1 := hsum 0
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
    have hsplit_exp : ∀ g : (Fin (n + 1) → α) → ℝ,
        prodExp p g = ∑ a : α, p 0 a * prodExp p' (fun y => g (Fin.cons a y)) := by
      intro g
      unfold prodExp
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have he : e (a, y) = Fin.cons a y := rfl
      simp only [he, prodPMF, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, p', mul_assoc]
    let m : α → ℝ := fun a => prodExp p' (fun y => f (Fin.cons a y))
    set μ := prodExp p f
    have hμ : μ = ∑ a : α, p 0 a * m a := hsplit_exp f
    -- Law of total variance
    have hltv : prodVar p f =
        ∑ a : α, p 0 a * prodVar p' (fun y => f (Fin.cons a y)) +
        ∑ a : α, p 0 a * (m a - μ) ^ 2 := by
      rw [prodVar, hsplit_exp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add]; congr 1
      have hsub_zero : prodExp p' (fun y => f (Fin.cons a y) - m a) = 0 := by
        simp only [prodExp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob', one_mul, m,
          sub_self]
      calc prodExp p' (fun y => (f (Fin.cons a y) - μ) ^ 2)
          = ∑ y : Fin n → α, prodPMF p' y *
              ((f (Fin.cons a y) - m a) ^ 2 + (m a - μ) ^ 2 +
                2 * (m a - μ) * (f (Fin.cons a y) - m a)) :=
            Finset.sum_congr rfl fun y _ => by ring
        _ = prodVar p' (fun y => f (Fin.cons a y)) + (m a - μ) ^ 2 +
              2 * (m a - μ) * prodExp p' (fun y => f (Fin.cons a y) - m a) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob', one_mul,
              prodVar, prodExp]
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ = prodVar p' (fun y => f (Fin.cons a y)) + (m a - μ) ^ 2 := by
            rw [hsub_zero, mul_zero, add_zero]
    -- Bound first term by IH on `j.succ`
    have hterm1 : ∑ a : α, p 0 a * prodVar p' (fun y => f (Fin.cons a y)) ≤
        ∑ j : Fin n, prodExp p (condVarCoord p j.succ f) := by
      calc ∑ a : α, p 0 a * prodVar p' (fun y => f (Fin.cons a y))
          ≤ ∑ a : α, p 0 a *
              ∑ j : Fin n, prodExp p' (condVarCoord p' j (fun y => f (Fin.cons a y))) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (efron_stein_ineq p' hnn' hsum' _) (hnn 0 a)
        _ = ∑ j : Fin n, ∑ a : α, p 0 a *
              prodExp p' (condVarCoord p' j (fun y => f (Fin.cons a y))) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ j : Fin n, prodExp p (condVarCoord p j.succ f) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsplit_exp]
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1; refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            have hupd : ∀ b : α,
                Function.update (Fin.cons (α := fun _ => α) a y) j.succ b =
                  Fin.cons (α := fun _ => α) a (Function.update y j b) := by
              intro b; ext i; cases i using Fin.cases with
              | zero => simp [Function.update, (Fin.succ_ne_zero j).symm]
              | succ k => by_cases hk : k = j <;> simp [Function.update, hk, Fin.succ_inj]
            simp only [condVarCoord, condExpCoord, hupd, p', Fin.cons_succ]
    -- Bound second term by Jensen: `Var_0(E'[f]) ≤ E'[Var_0(f)]`
    have hterm2 : ∑ a : α, p 0 a * (m a - μ) ^ 2 ≤ prodExp p (condVarCoord p 0 f) := by
      have hupd0 : ∀ (a b : α) (y : Fin n → α),
          Function.update (Fin.cons (α := fun _ => α) a y) 0 b =
            Fin.cons (α := fun _ => α) b y := by
        intro a b y; ext i; cases i using Fin.cases <;> simp [Function.update]
      let e0 : (Fin n → α) → ℝ := fun y => ∑ a : α, p 0 a * f (Fin.cons a y)
      have hμ_swap : μ = ∑ y : Fin n → α, prodPMF p' y * e0 y := by
        rw [hμ]
        simp_rw [m, prodExp, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by
          rw [show (fun a => p 0 a * (prodPMF p' y * f (Fin.cons a y))) =
            fun a => prodPMF p' y * (p 0 a * f (Fin.cons a y)) by ext a; ring,
            ← Finset.mul_sum]
      have hdiff : ∀ a : α, m a - μ =
          ∑ y : Fin n → α, prodPMF p' y * (f (Fin.cons a y) - e0 y) := fun a => by
        rw [hμ_swap]
        simp only [m, prodExp, mul_sub, Finset.sum_sub_distrib]
      have hjensen : ∀ a : α, (m a - μ) ^ 2 ≤
          ∑ y : Fin n → α, prodPMF p' y * (f (Fin.cons a y) - e0 y) ^ 2 := by
        intro a
        rw [hdiff a]
        set g : (Fin n → α) → ℝ := fun y => f (Fin.cons a y) - e0 y
        set ν := ∑ y : Fin n → α, prodPMF p' y * g y
        have hnn_var : 0 ≤ ∑ y : Fin n → α, prodPMF p' y * (g y - ν) ^ 2 :=
          Finset.sum_nonneg fun y _ =>
            mul_nonneg (Finset.prod_nonneg fun j _ => hnn' j (y j)) (sq_nonneg _)
        have hexp : ∑ y : Fin n → α, prodPMF p' y * (g y - ν) ^ 2 =
            (∑ y : Fin n → α, prodPMF p' y * (g y) ^ 2) - ν ^ 2 := by
          have : ∀ y, prodPMF p' y * (g y - ν) ^ 2 =
              prodPMF p' y * (g y) ^ 2 - 2 * ν * (prodPMF p' y * g y) + prodPMF p' y * ν ^ 2 :=
            fun y => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hprob', one_mul]
          simp only [ν]; ring
        linarith
      calc ∑ a : α, p 0 a * (m a - μ) ^ 2
          ≤ ∑ a : α, p 0 a * ∑ y : Fin n → α, prodPMF p' y * (f (Fin.cons a y) - e0 y) ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hjensen a) (hnn 0 a)
        _ = ∑ y : Fin n → α, prodPMF p' y * ∑ a : α, p 0 a * (f (Fin.cons a y) - e0 y) ^ 2 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun a _ => by ring
        _ = prodExp p (condVarCoord p 0 f) := by
            rw [hsplit_exp]
            have hcv : ∀ (a : α) (y : Fin n → α),
                condVarCoord p 0 f (Fin.cons a y) =
                  ∑ b : α, p 0 b * (f (Fin.cons b y) - e0 y) ^ 2 := fun a y => by
              simp [condVarCoord, condExpCoord, hupd0, e0]
            simp_rw [hcv, prodExp, ← Finset.sum_mul, hprob0, one_mul]
    rw [Fin.sum_univ_succ, hltv]
    linarith

/-- Self-contained equivalence splitting coordinate `i` from `Fin (m + 1) → α`. -/
private def piSplitAt {m : ℕ} {α : Type*} (i : Fin (m + 1)) :
    (α × (Fin m → α)) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.insertNth i p.1 p.2
  invFun x := (x i, fun j => x (i.succAbove j))
  left_inv p := by
    ext
    · simp [Fin.insertNth_apply_same]
    · simp [Fin.insertNth_apply_succAbove]
  right_inv x := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.insertNth_apply_succAbove]

/-- Exact clean proof of `efronSteinDiff = prodExp condVarCoord` via `piSplitAt`. -/
private lemma efron_stein_diff_eq_exp_condVar_clean {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin n → α → ℝ) (hsum : ∀ i, ∑ a : α, p i a = 1)
    (i : Fin n) (f : (Fin n → α) → ℝ) :
    efronSteinDiff p i f = prodExp p (condVarCoord p i f) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := piSplitAt (α := α) i
    let restP (y : Fin m → α) : ℝ := ∏ j : Fin m, p (i.succAbove j) (y j)
    have hprod : ∀ (a : α) (y : Fin m → α),
        prodPMF p (e (a, y)) = p i a * restP y := by
      intro a y
      unfold prodPMF restP
      rw [Fin.prod_univ_succAbove _ i]
      simp [e, piSplitAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hupd : ∀ (a b : α) (y : Fin m → α),
        Function.update (e (a, y)) i b = e (b, y) := by
      intro a b y; ext j
      by_cases hji : j = i
      · subst hji; simp [e, piSplitAt, Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [e, piSplitAt, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have h1D : ∀ (q : α → ℝ) (hq : ∑ a : α, q a = 1) (g : α → ℝ),
        (1 / 2 : ℝ) * ∑ a : α, ∑ b : α, q a * q b * (g a - g b) ^ 2 =
          ∑ a : α, q a * (g a - ∑ b : α, q b * g b) ^ 2 := by
      intro q hq g
      set μ := ∑ b : α, q b * g b
      have hzero : ∑ a : α, q a * (g a - μ) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul, μ, sub_self]
      have hsq : ∀ a b : α, q a * q b * (g a - g b) ^ 2 =
          q b * (q a * (g a - μ) ^ 2) + q a * (q b * (g b - μ) ^ 2) -
            (2 * q a * (g a - μ)) * (q b * (g b - μ)) := fun a b => by ring
      have hsum_eq : ∑ a : α, ∑ b : α, q a * q b * (g a - g b) ^ 2 =
          2 * ∑ a : α, q a * (g a - μ) ^ 2 := by
        simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hs1 : ∑ a : α, ∑ b : α, q b * (q a * (g a - μ) ^ 2) =
            ∑ a : α, q a * (g a - μ) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hq, one_mul]
        have hs2 : ∑ a : α, ∑ b : α, q a * (q b * (g b - μ) ^ 2) =
            ∑ b : α, q b * (g b - μ) ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hq, one_mul]
        have hs3 : ∑ a : α, ∑ b : α, (2 * q a * (g a - μ)) * (q b * (g b - μ)) = 0 := by
          simp_rw [← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
        rw [hs1, hs2, hs3]; ring
      rw [hsum_eq]; ring
    unfold efronSteinDiff prodExp
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hL : (1 / 2 : ℝ) * ∑ a : α, ∑ b : α,
          prodPMF p (e (a, y)) * p i b *
            (f (e (a, y)) - f (Function.update (e (a, y)) i b)) ^ 2 =
        restP y * ((1 / 2 : ℝ) * ∑ a : α, ∑ b : α,
          p i a * p i b * (f (e (a, y)) - f (e (b, y))) ^ 2) := by
      simp_rw [hprod, hupd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hR : ∑ a : α, prodPMF p (e (a, y)) * condVarCoord p i f (e (a, y)) =
        restP y * ∑ a : α, p i a *
          (f (e (a, y)) - ∑ b : α, p i b * f (e (b, y))) ^ 2 := by
      have hcv : ∀ a : α, condVarCoord p i f (e (a, y)) =
          ∑ b : α, p i b * (f (e (b, y)) - ∑ c : α, p i c * f (e (c, y))) ^ 2 := by
        intro a; simp only [condVarCoord, condExpCoord, hupd]
      simp_rw [hprod, hcv]
      calc ∑ a : α, p i a * restP y * ∑ b : α, p i b * (f (e (b, y)) - ∑ c : α, p i c * f (e (c, y))) ^ 2
          = ∑ a : α, p i a * (restP y * ∑ b : α, p i b * (f (e (b, y)) - ∑ c : α, p i c * f (e (c, y))) ^ 2) :=
            Finset.sum_congr rfl fun a _ => by ring
        _ = restP y * ∑ b : α, p i b * (f (e (b, y)) - ∑ c : α, p i c * f (e (c, y))) ^ 2 := by
            rw [← Finset.sum_mul, hsum i, one_mul]
    rw [hL, hR, h1D (p i) (hsum i) (fun a => f (e (a, y)))]

/-- **Theorem 4 (`efron_stein_paley_zygmund_and_m56_witness`)**:
    Efron–Stein variance inequality (plus exact swap-diff identity & separable additivity equality)
    on ANY finite product space `Fin n → α`, Paley–Zygmund lower-tail bound, Bhatia–Davis variance
    bound (with equality `iff`), and concrete witnesses covering all 4 parts of `M56`. -/
theorem efron_stein_paley_zygmund_and_m56_witness :
    (∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
      (p : Fin n → α → ℝ) (_hnn : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a : α, p i a = 1)
      (f : (Fin n → α) → ℝ) (i : Fin n),
        efronSteinDiff p i f = prodExp p (condVarCoord p i f)) ∧
    (∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
      (p : Fin n → α → ℝ) (hnn : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a : α, p i a = 1)
      (f : (Fin n → α) → ℝ),
        prodVar p f ≤ ∑ i : Fin n, prodExp p (condVarCoord p i f) ∧
        prodVar p f ≤ ∑ i : Fin n, efronSteinDiff p i f) ∧
    (∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
      (p : Fin n → α → ℝ) (hsum : ∀ i, ∑ a : α, p i a = 1)
      (g : Fin n → α → ℝ),
        prodVar p (fun x => ∑ i : Fin n, g i (x i)) =
          ∑ i : Fin n, prodExp p (condVarCoord p i (fun x => ∑ j : Fin n, g j (x j)))) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (θ : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω : Ω, p ω = 1 → (∀ ω, 0 ≤ Z ω) → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) ^ 2 * (∑ ω : Ω, p ω * Z ω) ^ 2 ≤
        (∑ ω : Ω, if θ * (∑ ω' : Ω, p ω' * Z ω') ≤ Z ω then p ω else 0) *
          (∑ ω : Ω, p ω * (Z ω) ^ 2)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (m M : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω : Ω, p ω = 1 → (∀ ω, m ≤ Z ω ∧ Z ω ≤ M) →
      (∑ ω : Ω, p ω * (Z ω - ∑ ω' : Ω, p ω' * Z ω') ^ 2) ≤
        (M - ∑ ω : Ω, p ω * Z ω) * ((∑ ω : Ω, p ω * Z ω) - m)) ∧
    -- Witness 1: `[8, 4, 4]_2` Extended Hamming self-dual code
    (∃ (C : Submodule (ZMod 2) (Fin 8 → ZMod 2)),
      dualCode C = C ∧ codeCard C = 16 ∧
      (∀ x y : ℝ, weightEnum C x y = x ^ 8 + 14 * x ^ 4 * y ^ 4 + y ^ 8) ∧
      M51.HasMinDist (codeFinset C) 4) ∧
    -- Witness 2: `ZMod 5` Cauchy–Davenport (strict & tight)
    (let A : Finset (ZMod 5) := {0, 1}
     let B1 : Finset (ZMod 5) := {0, 2}
     let B2 : Finset (ZMod 5) := {0, 1}
     (A.image₂ (· + ·) B1).card = 4 ∧ (A.image₂ (· + ·) B2).card = 3) ∧
    -- Witness 3: Le Cam `n = 10, p = 1/100`
    (tvDist (poisBinomPMF (fun _ : Fin 10 => (1 / 100 : ℝ))) (poisPMF (1 / 10 : ℝ)) ≤
      (1 / 1000 : ℝ)) ∧
    -- Witness 4: Laurent–Massart `d = 4, x = 1, t* = 1/4`
    ((4 : ℝ) * (1 / 4 : ℝ) ^ 2 / (1 - 2 * (1 / 4 : ℝ)) - (1 / 4 : ℝ) * (2 * Real.sqrt (4 * 1) + 2 * 1) = -1) ∧
    -- Witness 5: Efron–Stein strict gap on `max(X₀, X₁)` under fair `Ber(1/2)²`
    (let p : Fin 2 → Bool → ℝ := fun _ _ => 1 / 2
     let f : (Fin 2 → Bool) → ℝ := fun x => if x 0 = true ∨ x 1 = true then 1 else 0
     prodVar p f = 3 / 16 ∧ ∑ i : Fin 2, efronSteinDiff p i f = 1 / 4) ∧
    -- Witness 6: Bhatia–Davis equality & Paley–Zygmund on `(0, 3)` with `(2/3, 1/3)`
    (let p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
     let Z : Fin 2 → ℝ := ![0, 3]
     let μ := ∑ i : Fin 2, p i * Z i
     μ = 1 ∧ (∑ i : Fin 2, p i * (Z i - μ) ^ 2) = 2 ∧
     (3 - μ) * (μ - 0) = 2 ∧
     (1 - (1 / 2 : ℝ)) ^ 2 * μ ^ 2 / (∑ i : Fin 2, p i * (Z i) ^ 2) = 1 / 12) := by
  refine ⟨fun p _ hsum f i => efron_stein_diff_eq_exp_condVar_clean p hsum i f,
    fun p hnn hsum f => ⟨efron_stein_ineq p hnn hsum f, by
      have := efron_stein_ineq p hnn hsum f
      convert this using 1
      exact Finset.sum_congr rfl fun i _ => efron_stein_diff_eq_exp_condVar_clean p hsum i f⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Separable sum additivity equality
    intro n α _ _ p hsum g
    set f : (Fin n → α) → ℝ := fun x => ∑ j : Fin n, g j (x j)
    set μ : Fin n → ℝ := fun j => ∑ a : α, p j a * g j a
    have hprob : ∑ x : Fin n → α, prodPMF p x = 1 := prodPMF_sum_one p hsum
    have hmarg : ∀ (j : Fin n) (h : α → ℝ),
        ∑ x : Fin n → α, prodPMF p x * h (x j) = ∑ a : α, p j a * h a := by
      intro j h
      cases n with
      | zero => exact Fin.elim0 j
      | succ m =>
        let e := piSplitAt (α := α) j
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hfac : ∀ y : Fin m → α,
            prodPMF p (e (a, y)) * h ((e (a, y)) j) =
              (∏ k : Fin m, p (j.succAbove k) (y k)) * (p j a * h a) := fun y => by
          unfold prodPMF; rw [Fin.prod_univ_succAbove _ j]
          simp [e, piSplitAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
        simp_rw [hfac, ← Finset.sum_mul]
        have h1 : ∑ y : Fin m → α, ∏ k : Fin m, p (j.succAbove k) (y k) = 1 :=
          prodPMF_sum_one (fun k => p (j.succAbove k)) (fun k => hsum _)
        rw [h1, one_mul]
    have hcross : ∀ (i j : Fin n), i ≠ j →
        ∑ x : Fin n → α, prodPMF p x * ((g i (x i) - μ i) * (g j (x j) - μ j)) = 0 := by
      intro i j hij
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
        let e := piSplitAt (α := α) i
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hfac : ∀ y : Fin m → α,
            prodPMF p (e (a, y)) * ((g i (e (a, y) i) - μ i) *
              (g j (e (a, y) j) - μ j)) =
            (p i a * (g i a - μ i)) *
              ((∏ r : Fin m, p (i.succAbove r) (y r)) * (g j (y k) - μ j)) := fun y => by
          unfold prodPMF; rw [Fin.prod_univ_succAbove _ i]
          simp [e, piSplitAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← hk]; ring
        simp_rw [hfac, ← Finset.mul_sum]
        have hy0 : ∑ y : Fin m → α, (∏ r : Fin m, p (i.succAbove r) (y r)) * (g j (y k) - μ j) = 0 := by
          cases m with
          | zero => exact Fin.elim0 k
          | succ m' =>
            let e2 := piSplitAt (α := α) k
            rw [← e2.sum_comp, Fintype.sum_prod_type]
            have hstep : ∀ b : α,
                ∑ z : Fin m' → α, (∏ r : Fin (m' + 1), p (i.succAbove r) (e2 (b, z) r)) *
                  (g j (e2 (b, z) k) - μ j) = p j b * (g j b - μ j) := fun b => by
              have hf2 : ∀ z : Fin m' → α,
                  (∏ r : Fin (m' + 1), p (i.succAbove r) (e2 (b, z) r)) *
                    (g j (e2 (b, z) k) - μ j) =
                  (∏ r : Fin m', p (i.succAbove (k.succAbove r)) (z r)) *
                    (p j b * (g j b - μ j)) := fun z => by
                rw [Fin.prod_univ_succAbove _ k]
                simp [e2, piSplitAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hk]; ring
              simp_rw [hf2, ← Finset.sum_mul]
              have h1 : ∑ z : Fin m' → α, ∏ r : Fin m', p (i.succAbove (k.succAbove r)) (z r) = 1 :=
                prodPMF_sum_one (fun r => p (i.succAbove (k.succAbove r))) (fun r => hsum _)
              rw [h1, one_mul]
            simp_rw [hstep, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum j, one_mul, μ,
              sub_self]
        rw [hy0, mul_zero]
    have hmean : prodExp p f = ∑ i : Fin n, μ i := by
      simp only [prodExp, f, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hmarg i (g i)
    have hvar : prodVar p f = ∑ i : Fin n, ∑ a : α, p i a * (g i a - μ i) ^ 2 := by
      rw [prodVar, hmean]
      have hdiff : ∀ x : Fin n → α, f x - ∑ i : Fin n, μ i = ∑ i : Fin n, (g i (x i) - μ i) :=
        fun x => by simp only [f, Finset.sum_sub_distrib]
      have hprod_eq : prodExp p (fun x => (f x - ∑ i : Fin n, μ i) ^ 2) =
          prodExp p (fun x => (∑ i : Fin n, (g i (x i) - μ i)) * (∑ j : Fin n, (g j (x j) - μ j))) := by
        congr 1; ext x; rw [hdiff x, sq]
      rw [hprod_eq]
      calc prodExp p (fun x => (∑ i : Fin n, (g i (x i) - μ i)) * (∑ j : Fin n, (g j (x j) - μ j)))
          = ∑ x : Fin n → α, ∑ i : Fin n, ∑ j : Fin n,
              prodPMF p x * ((g i (x i) - μ i) * (g j (x j) - μ j)) := by
            unfold prodExp
            exact Finset.sum_congr rfl fun x _ => by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → α,
              prodPMF p x * ((g i (x i) - μ i) * (g j (x j) - μ j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ x : Fin n → α, prodPMF p x * ((g i (x i) - μ i) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · exact Finset.sum_congr rfl fun x _ => by ring
            · intro j _ hji; exact hcross i j hji.symm
            · intro h; exact absurd (Finset.mem_univ i) h
        _ = ∑ i : Fin n, ∑ a : α, p i a * (g i a - μ i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => hmarg i (fun a => (g i a - μ i) ^ 2)
    have hrhs : ∑ i : Fin n, prodExp p (condVarCoord p i f) =
        ∑ i : Fin n, ∑ a : α, p i a * (g i a - μ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcv : ∀ x : Fin n → α, condVarCoord p i f x = ∑ a : α, p i a * (g i a - μ i) ^ 2 := by
        intro x
        have hupd : ∀ a : α, f (Function.update x i a) =
            g i a + ∑ j ∈ Finset.univ.erase i, g j (x j) := fun a => by
          simp only [f]
          rw [← Finset.add_sum_erase Finset.univ (fun j => g j (Function.update x i a j))
            (Finset.mem_univ i)]
          rw [Function.update_self]; congr 1
          exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        have he : condExpCoord p i f x = μ i + ∑ j ∈ Finset.univ.erase i, g j (x j) := by
          simp only [condExpCoord, hupd, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            hsum i, one_mul, μ]
        simp only [condVarCoord, hupd, he]
        exact Finset.sum_congr rfl fun a _ => by ring
      unfold prodExp; simp_rw [hcv]; rw [← Finset.sum_mul, hprob, one_mul]
    rw [hvar, hrhs]
  · -- Paley–Zygmund
    intro Ω _ p Z θ hp hsum hZ hθ0 hθ1
    classical
    set μ := ∑ ω : Ω, p ω * Z ω
    have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (hZ ω)
    set S := Finset.univ.filter fun ω : Ω => θ * μ ≤ Z ω
    have hsplit : μ = ∑ ω ∈ S, p ω * Z ω + ∑ ω ∈ Sᶜ, p ω * Z ω := by
      rw [Finset.sum_add_sum_compl]
    have hlo : ∑ ω ∈ Sᶜ, p ω * Z ω ≤ θ * μ := by
      calc ∑ ω ∈ Sᶜ, p ω * Z ω
          ≤ ∑ ω ∈ Sᶜ, p ω * (θ * μ) := Finset.sum_le_sum fun ω hω =>
            mul_le_mul_of_nonneg_left (le_of_not_ge (by simpa [S] using hω)) (hp ω)
        _ ≤ ∑ ω : Ω, p ω * (θ * μ) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hp ω) (mul_nonneg hθ0 hμ0)
        _ = θ * μ := by rw [← Finset.sum_mul, hsum, one_mul]
    have hge : (1 - θ) * μ ≤ ∑ ω ∈ S, p ω * Z ω := by linarith
    have hcs : (∑ ω ∈ S, p ω * Z ω) ^ 2 ≤
        (∑ ω ∈ S, p ω) * (∑ ω ∈ S, p ω * (Z ω) ^ 2) := by
      have h1 : ∑ ω ∈ S, p ω * Z ω = ∑ ω ∈ S, Real.sqrt (p ω) * (Real.sqrt (p ω) * Z ω) :=
        Finset.sum_congr rfl fun ω _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hp ω)]
      rw [h1]
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun ω => Real.sqrt (p ω))
        (fun ω => Real.sqrt (p ω) * Z ω)
      refine le_trans h (le_of_eq ?_)
      congr 1
      · exact Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (hp ω)
      · exact Finset.sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (hp ω)]
    have hsq_ge : (1 - θ) ^ 2 * μ ^ 2 ≤ (∑ ω ∈ S, p ω * Z ω) ^ 2 := by
      have hl0 : 0 ≤ (1 - θ) * μ := mul_nonneg (by linarith) hμ0
      nlinarith
    have hsub : ∑ ω ∈ S, p ω * (Z ω) ^ 2 ≤ ∑ ω : Ω, p ω * (Z ω) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hp ω) (sq_nonneg _)
    have hprobS : ∑ ω ∈ S, p ω = ∑ ω : Ω, if θ * μ ≤ Z ω then p ω else 0 := by
      rw [Finset.sum_filter]
    rw [← hprobS]
    exact le_trans hsq_ge (le_trans hcs
      (mul_le_mul_of_nonneg_left hsub (Finset.sum_nonneg fun ω _ => hp ω)))
  · -- Bhatia–Davis
    intro Ω _ p Z m M hp hsum hbnd
    set μ := ∑ ω : Ω, p ω * Z ω
    have hnn : 0 ≤ ∑ ω : Ω, p ω * ((M - Z ω) * (Z ω - m)) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω)
        (mul_nonneg (by linarith [(hbnd ω).2]) (by linarith [(hbnd ω).1]))
    have hid : ∑ ω : Ω, p ω * ((M - Z ω) * (Z ω - m)) =
        (M - μ) * (μ - m) - ∑ ω : Ω, p ω * (Z ω - μ) ^ 2 := by
      have hterm : ∀ ω : Ω, p ω * ((M - Z ω) * (Z ω - m)) + p ω * (Z ω - μ) ^ 2 =
          (M - μ) * (μ - m) * p ω + (M + m - 2 * μ) * (p ω * (Z ω - μ)) := fun ω => by ring
      have hzero : ∑ ω : Ω, p ω * (Z ω - μ) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, μ, sub_self]
      have htot := Finset.sum_congr rfl fun ω (_ : ω ∈ Finset.univ) => hterm ω
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hsum, hzero] at htot
      linarith
    linarith
  · -- Witness 1: `[8, 4, 4]_2` Extended Hamming self-dual code
    let H : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
      ![![1, 1, 1, 1, 1, 1, 1, 1],
        ![0, 0, 0, 0, 1, 1, 1, 1],
        ![0, 0, 1, 1, 0, 0, 1, 1],
        ![0, 1, 0, 1, 0, 1, 0, 1]]
    let enc : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
      H.transpose.mulVecLin
    let encF : (Fin 4 → ZMod 2) → (Fin 8 → ZMod 2) := fun m =>
      ![m 0, m 0 + m 3, m 0 + m 2, m 0 + m 2 + m 3,
        m 0 + m 1, m 0 + m 1 + m 3, m 0 + m 1 + m 2, m 0 + m 1 + m 2 + m 3]
    have henc_eq : ∀ m : Fin 4 → ZMod 2, enc m = encF m := by
      intro m; ext j
      simp only [enc, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_four]
      fin_cases j <;> simp [H, encF] <;> ring
    let C : Submodule (ZMod 2) (Fin 8 → ZMod 2) := LinearMap.range enc
    have hinj : Function.Injective enc := by
      intro m1 m2 h
      rw [henc_eq, henc_eq] at h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h4 := congrFun h 4
      simp only [encF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val] at h0 h1 h2 h4
      ext j
      fin_cases j
      · exact h0
      · rw [h0] at h4; exact add_left_cancel h4
      · rw [h0] at h2; exact add_left_cancel h2
      · rw [h0] at h1; exact add_left_cancel h1
    have hcardC : codeCard C = 16 := by
      have hfeq : codeFinset C = Finset.univ.image enc := by
        ext u; simp [mem_codeFinset, C, LinearMap.mem_range]
      rw [codeCard, hfeq, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
      norm_num
    have hself_le : C ≤ dualCode C := by
      rintro _ ⟨m1, rfl⟩ _ ⟨m2, rfl⟩
      rw [dotProduct_comm]
      have hdot : dotProduct (enc m1) (enc m2) =
          ∑ i : Fin 4, ∑ j : Fin 4, m1 i * m2 j *
            dotProduct (fun c : Fin 8 => H i c) (fun c : Fin 8 => H j c) := by
        simp only [enc, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        calc ∑ c : Fin 8, (∑ i : Fin 4, H i c * m1 i) * (∑ j : Fin 4, H j c * m2 j)
            = ∑ c : Fin 8, ∑ i : Fin 4, ∑ j : Fin 4, m1 i * m2 j * (H i c * H j c) :=
              Finset.sum_congr rfl fun c _ => by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin 4, ∑ c : Fin 8, ∑ j : Fin 4, m1 i * m2 j * (H i c * H j c) :=
              Finset.sum_comm
          _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ c : Fin 8, m1 i * m2 j * (H i c * H j c) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ i : Fin 4, ∑ j : Fin 4, m1 i * m2 j * ∑ c : Fin 8, H i c * H j c :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hdot]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have h0 : dotProduct (fun c : Fin 8 => H i c) (fun c : Fin 8 => H j c) = 0 := by
        fin_cases i <;> fin_cases j <;>
          simp only [dotProduct, Fin.sum_univ_eight, H, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val, Matrix.head_cons] <;> decide
      rw [h0, mul_zero]
    have hdual_eq : dualCode C = C := by
      have hmul := (macwilliams_and_linear_code_duality C).2.2.1
      rw [hcardC] at hmul
      have hcardD : codeCard (dualCode C) = 16 := by omega
      have hsub : codeFinset C ⊆ codeFinset (dualCode C) := fun u hu =>
        (mem_codeFinset _ u).mpr (hself_le ((mem_codeFinset C u).mp hu))
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        change codeCard (dualCode C) ≤ codeCard C; rw [hcardC, hcardD])
      ext u; have := Finset.ext_iff.mp heq u; simpa [mem_codeFinset] using this.symm
    have hwt_enum : ∀ x y : ℝ, weightEnum C x y = x ^ 8 + 14 * x ^ 4 * y ^ 4 + y ^ 8 := by
      intro x y
      have hfeq : codeFinset C = Finset.univ.image enc := by
        ext u; simp [mem_codeFinset, C, LinearMap.mem_range]
      rw [weightEnum, hfeq, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp_rw [henc_eq]
      let wtF : (Fin 4 → ZMod 2) → ℕ := fun m => binWt (encF m)
      have hcount0 : (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 0).card = 1 := by
        have : ∀ m : Fin 4 → ZMod 2, wtF m = 0 ↔ m = 0 := by decide
        have hf : (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 0) = {0} := by
          ext m; simp [this]
        rw [hf, Finset.card_singleton]
      have hcount8 : (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 8).card = 1 := by
        have : ∀ m : Fin 4 → ZMod 2, wtF m = 8 ↔ m = ![1, 0, 0, 0] := by decide
        have hf : (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 8) = {![1, 0, 0, 0]} := by
          ext m; simp [this]
        rw [hf, Finset.card_singleton]
      have hcases : ∀ m : Fin 4 → ZMod 2, wtF m = 0 ∨ wtF m = 4 ∨ wtF m = 8 := by decide
      have hcount4 : (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 4).card = 14 := by
        have htot : (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 0).card +
            (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 4).card +
            (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 8).card = 16 := by
          have hd04 : Disjoint (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 0)
              (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 4) := by
            rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
          have hd048 : Disjoint ((Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 0) ∪
              (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 4))
              (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 8) := by
            rw [Finset.disjoint_left]; intro m hm1 hm2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
            omega
          have hunion : (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 0) ∪
              (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 4) ∪
              (Finset.univ.filter fun m : Fin 4 → ZMod 2 => wtF m = 8) = Finset.univ := by
            ext m; simp [hcases m]
          rw [← Finset.card_union_of_disjoint hd04, ← Finset.card_union_of_disjoint hd048, hunion,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
          norm_num
        omega
      have hterm : ∀ m : Fin 4 → ZMod 2,
          x ^ (8 - wtF m) * y ^ wtF m =
            (if wtF m = 0 then x ^ 8 else 0) +
            (if wtF m = 4 then x ^ 4 * y ^ 4 else 0) +
            (if wtF m = 8 then y ^ 8 else 0) := fun m => by
        rcases hcases m with h0 | h4 | h8
        · simp [h0]
        · simp [h4]
        · simp [h8]
      change ∑ m : Fin 4 → ZMod 2, x ^ (8 - wtF m) * y ^ wtF m = _
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
        nsmul_eq_mul, hcount0, hcount4, hcount8]
      push_cast; ring
    have hmd : M51.HasMinDist (codeFinset C) 4 := by
      intro u hu v hv huv
      rw [hammingDist_eq_binWt_add]
      have hmem : u + v ∈ C := C.add_mem ((mem_codeFinset C u).mp hu) ((mem_codeFinset C v).mp hv)
      rcases hmem with ⟨m, hm⟩
      rw [← hm, henc_eq]
      have hne : m ≠ 0 := by
        intro h0; subst h0; rw [map_zero] at hm
        apply huv; ext i
        have hi := congrFun hm.symm i; simp only [Pi.add_apply, Pi.zero_apply] at hi
        have heq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact heq (u i) (v i) hi
      have hge4 : ∀ m : Fin 4 → ZMod 2, m ≠ 0 → 4 ≤ binWt (encF m) := by decide
      exact hge4 m hne
    exact ⟨C, hdual_eq, hcardC, hwt_enum, hmd⟩
  · -- Witness 2: `ZMod 5` Cauchy–Davenport
    decide
  · -- Witness 3: Le Cam `n = 10, p = 1/100`
    have h := tvDist_poisBinom_pois_le (fun _ : Fin 10 => (1 / 100 : ℝ))
      (fun _ => by norm_num)
    norm_num at h ⊢
    exact h
  · -- Witness 4: Laurent–Massart `d = 4, x = 1, t* = 1/4`
    have hs4 : Real.sqrt (4 * 1) = 2 := by
      rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4]; norm_num
  · -- Witness 5: Efron–Stein on `max(X₀, X₁)` under fair `Ber(1/2)²`
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
    have hE : prodExp (fun (_ : Fin 2) (_ : Bool) => (1 / 2 : ℝ))
        (fun x => if x 0 = true ∨ x 1 = true then 1 else 0) = 3 / 4 := by
      unfold prodExp prodPMF
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.prod_univ_two]
      norm_num
    have hV : prodVar (fun (_ : Fin 2) (_ : Bool) => (1 / 2 : ℝ))
        (fun x => if x 0 = true ∨ x 1 = true then 1 else 0) = 3 / 16 := by
      rw [prodVar, hE]; unfold prodExp prodPMF
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.prod_univ_two]
      norm_num
    have hES : ∑ i : Fin 2, efronSteinDiff (fun (_ : Fin 2) (_ : Bool) => (1 / 2 : ℝ)) i
        (fun x => if x 0 = true ∨ x 1 = true then 1 else 0) = 1 / 4 := by
      rw [Fin.sum_univ_two]
      unfold efronSteinDiff prodPMF
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.prod_univ_two, Fintype.sum_bool, Function.update]
      norm_num
    exact ⟨hV, hES⟩
  · -- Witness 6: Bhatia–Davis equality & Paley–Zygmund
    norm_num [Fin.sum_univ_two]

end EfronSteinAndWitness

end TheoryLab.NNSubRiemannian.M56
