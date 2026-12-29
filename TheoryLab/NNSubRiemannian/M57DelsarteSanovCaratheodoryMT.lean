import Mathlib
import TheoryLab.NNSubRiemannian.M51CodingBoundsBellTsirelsonAndQuantum
import TheoryLab.NNSubRiemannian.M52ExtremalProbabilisticAndPolynomial
import TheoryLab.NNSubRiemannian.M53SauerShelahGoldenThompsonAndBvN
import TheoryLab.NNSubRiemannian.M56MacWilliamsNullstellensatzPoissonEfron
import TheoryLab.NNSubRiemannian.D40PotentialHedgeReplicatorAndOMWU

/-!
# M57 (`M-22` | NEW Level-2 Frontier — Opening Tier-22, 255th Lean File!)

Binary Krawtchouk Polynomials & Delsarte (1973) LP Coding Bound (`M57 × M56 × M51`, closing `M-16`),
Csiszár–Körner Method of Types / Sanov's Theorem & Gibbs Conditioning Principle (`M57 × D40`),
Sharp Carathéodory `n² - 2n + 2` Birkhoff–von Neumann Bound (`M57 × M53`, closing `M-18`),
and Algorithmic Moser–Tardos (2010) Symmetric LLL Witness-Tree Entropy Compression (`M57 × M52`, closing `M-17`).

1. **`krawtchouk_and_delsarte_lp_bound`** (`M57 × M56 × M51`):
   - Binary Krawtchouk polynomials `K_k(i)` with generating function
     `∑_{k=0}^n K_k(i) z^k = (1 + z)^{n - i} (1 - z)^i`, exact character sum
     `∑_{wt(u) = k} (-1)^{⟪u, v⟫} = K_k(wt(v))` reusing `M56.binWt`/`M56.binPair`.
   - Orthogonality (`∑_k K_k(i) K_j(k) = 2^n δ_{i,j}`, `∑_i C(n,i) K_k(i) K_ℓ(i) = 2^n C(n,k) δ_{k,ℓ}`)
     and symmetry `C(n, i) K_k(i) = C(n, k) K_i(k)`.
   - Distance distribution `distDist C` and MacWilliams transform `dualDistDist C` for ANY
     (possibly nonlinear!) nonempty binary code `C ⊆ (Fin n → ZMod 2)`:
     `dualDistDist C k ≥ 0` for all `k ≤ n`, exact linear-code compatibility with `M56.weightEnum`
     and `M56.dualCode`.
   - **Delsarte (1973) LP Coding Bound**: primal LP feasibility for any code with `M51.HasMinDist C d`,
     dual polynomial-certificate upper bound `|C| ≤ (∑_k f_k K_k(0)) / f_0`, general primal-LP bound,
     and binary Plotkin recovery (`n < 2d ⇒ |C| ≤ 2d / (2d - n)`).

2. **`method_of_types_sanov_and_gibbs_conditioning`** (`M57 × D40`):
   - Finite-alphabet empirical type classes `typeClass n P`, number of types `≤ (n + 1)^{|α|}`.
   - Exact sequence probability `Q^n(x) = exp(-n (D(P ‖ Q) + H(P)))` and type probability.
   - Elementary (zero-Stirling!) exact polynomial counting sandwich
     `(n + 1)^{-|α|} e^{n H(P)} ≤ |T(P)| ≤ e^{n H(P)}` and type probability sandwich
     `(n + 1)^{-|α|} e^{-n D(P ‖ Q)} ≤ Q^n(T(P)) ≤ e^{-n D(P ‖ Q)}`.
   - Non-asymptotic **Sanov's Theorem** upper and lower bounds.
   - Boundary-safe **`I`-projection Pythagorean Theorem** (`D(P ‖ Q) ≥ D(P ‖ P*) + D(P* ‖ Q)` for
     convex `Γ`, including `P* a = 0` boundary points!) and **Gibbs Conditioning Principle**
     reusing `D40.finite_pinsker`: conditional empirical distribution and single-coordinate marginal
     concentrate exponentially around the `I`-projection `P*`.

3. **`birkhoff_von_neumann_sharp_caratheodory`** (`M57 × M53`):
   - Exact dimension `finrank ℝ ZeroRC_n = (n - 1)²` of zero-row-and-column-sum matrices.
   - Upgrades `M53.birkhoff_von_neumann`'s `≤ n²` bound to the **sharp Carathéodory / Marcus–Ree
     bound `≤ n² - 2n + 2`** for ALL `n ≥ 1` doubly stochastic matrices (closing `M-18`).

4. **`moser_tardos_lll_entropy_compression`** (`M57 × M52`):
   - Constructive **Moser–Tardos (2010) Resampling Algorithm** on finite independent product
     variables `ω : Fin k → Fin (T + 1) → α` with deterministic per-variable sample stacks.
   - Witness-tree construction (`TaggedWTree` → `TreeAt m T`), exact bottom-up state coupling,
     `Pr[checkSeq] = ∏ p(u)`, and per-event injectivity `t ↦ τ_t`.
   - Asymmetric LLL Galton–Watson bound `𝔼[N_i] ≤ x_i / (1 - x_i)` and **Symmetric LLL** bound
     `e p_max (d + 1) ≤ 1 ⇒ 𝔼[N_i] ≤ 1 / d` (for `d ≥ 1`, and `p_max / (1 - p_max)` for `d = 0`),
     plus finite-horizon halting probability `≥ 1 - m / (d T)` and valid output avoiding all bad
     events (closing `M-17`'s algorithmic LLL gap!).

5. **`delsarte_sanov_bvn_mt_m57_witness`**:
   - Concrete witnesses for all four theorems (`n = 3, d = 2` Delsarte tightness & `[3,1,3]`
     repetition MacWilliams; `Bool` `n = 2` method-of-types sandwich; `3 × 3` sharp BvN `≤ 5 < 9`;
     and `k = 5, m = 2, p = 1/8, d = 1` Moser–Tardos `e/4 ≤ 1` with `𝔼[N_i] ≤ 1`).
-/

namespace TheoryLab.NNSubRiemannian.M57

open scoped BigOperators Matrix
open Finset

/-! ## Section 1: Binary Krawtchouk Polynomials & Delsarte (1973) LP Coding Bound -/

section Delsarte

/-- Binary Krawtchouk polynomial `K_k^{(n)}(i) = ∑_{j=0}^k (-1)^j C(i, j) C(n - i, k - j)`. -/
def krawtchoukNat (n k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose i j : ℝ) * (Nat.choose (n - i) (k - j) : ℝ)

lemma krawtchoukNat_zero (n i : ℕ) : krawtchoukNat n 0 i = 1 := by
  simp [krawtchoukNat]

lemma krawtchoukNat_one (n i : ℕ) (hi : i ≤ n) :
    krawtchoukNat n 1 i = (n : ℝ) - 2 * (i : ℝ) := by
  simp [krawtchoukNat, Finset.sum_range_succ]
  have hsub : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi
  rw [hsub]; ring

lemma krawtchoukNat_at_zero (n k : ℕ) : krawtchoukNat n k 0 = (Nat.choose n k : ℝ) := by
  unfold krawtchoukNat
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  · intro h; simp at h

lemma krawtchoukNat_eq_zero_of_gt (n k i : ℕ) (hi : i ≤ n) (hk : n < k) :
    krawtchoukNat n k i = 0 := by
  unfold krawtchoukNat
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : i < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  · have hkj : n - i < k - j := by omega
    simp [Nat.choose_eq_zero_of_lt hkj]

/-- Polynomial coefficient identity for `(1 + X)^(n - i) * (1 - X)^i`. -/
lemma coeff_one_add_pow_mul_one_sub_pow (n i k : ℕ) :
    (((1 + Polynomial.X : Polynomial ℝ) ^ (n - i) *
      (1 - Polynomial.X : Polynomial ℝ) ^ i).coeff k) = krawtchoukNat n k i := by
  have h1 : (1 + Polynomial.X : Polynomial ℝ) ^ (n - i) =
      ∑ a ∈ Finset.range (n - i + 1), Polynomial.C (Nat.choose (n - i) a : ℝ) * Polynomial.X ^ a := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm, mul_left_comm, Polynomial.C_eq_natCast]
  have h2 : (1 - Polynomial.X : Polynomial ℝ) ^ i =
      ∑ j ∈ Finset.range (i + 1),
        Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose i j : ℝ)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul, Polynomial.C_pow,
      Polynomial.C_neg, Polynomial.C_1, Polynomial.C_eq_natCast]
    ring
  have hcoeff1 : ∀ a : ℕ, ((1 + Polynomial.X : Polynomial ℝ) ^ (n - i)).coeff a =
      (Nat.choose (n - i) a : ℝ) := by
    intro a
    rw [h1, Polynomial.finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases ha : a < n - i + 1
    · simp [Finset.mem_range.mpr ha]
    · have hgt : n - i < a := by omega
      simp [Finset.mem_range.not.mpr ha, Nat.choose_eq_zero_of_lt hgt]
  have hcoeff2 : ∀ j : ℕ, ((1 - Polynomial.X : Polynomial ℝ) ^ i).coeff j =
      (-1 : ℝ) ^ j * (Nat.choose i j : ℝ) := by
    intro j
    rw [h2, Polynomial.finset_sum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j < i + 1
    · simp [Finset.mem_range.mpr hj]
    · have hgt : i < j := by omega
      simp [Finset.mem_range.not.mpr hj, Nat.choose_eq_zero_of_lt hgt]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold krawtchoukNat
  simp_rw [hcoeff1, hcoeff2]
  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; dsimp only at h; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k j)), Nat.sub_sub_self (Nat.le_of_lt_succ hj)⟩
  · intro j hj; simp only [Finset.mem_range] at hj
    have hksub : k - (k - j) = j := Nat.sub_sub_self (by omega)
    dsimp only; rw [hksub]; ring

/-- Generating function of binary Krawtchouk polynomials. -/
lemma krawtchouk_genfun {n i : ℕ} (hi : i ≤ n) (z : ℝ) :
    ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * z ^ k =
      (1 + z) ^ (n - i) * (1 - z) ^ i := by
  let P : Polynomial ℝ := (1 + Polynomial.X) ^ (n - i) * (1 - Polynomial.X) ^ i
  have hdeg : P.natDegree ≤ n := by
    have h1 : ((1 + Polynomial.X : Polynomial ℝ) ^ (n - i)).natDegree ≤ n - i := by
      calc ((1 + Polynomial.X : Polynomial ℝ) ^ (n - i)).natDegree
          ≤ (n - i) * (1 + Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_pow_le
        _ ≤ (n - i) * 1 := Nat.mul_le_mul_left _ (by
            calc (1 + Polynomial.X : Polynomial ℝ).natDegree
                ≤ max (1 : Polynomial ℝ).natDegree Polynomial.X.natDegree := Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by simp)
        _ = n - i := Nat.mul_one _
    have h2 : ((1 - Polynomial.X : Polynomial ℝ) ^ i).natDegree ≤ i := by
      calc ((1 - Polynomial.X : Polynomial ℝ) ^ i).natDegree
          ≤ i * (1 - Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_pow_le
        _ ≤ i * 1 := Nat.mul_le_mul_left _ (by
            rw [sub_eq_add_neg]
            calc (1 + -Polynomial.X : Polynomial ℝ).natDegree
                ≤ max (1 : Polynomial ℝ).natDegree (-Polynomial.X : Polynomial ℝ).natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by simp)
        _ = i := Nat.mul_one _
    calc P.natDegree
        ≤ ((1 + Polynomial.X : Polynomial ℝ) ^ (n - i)).natDegree +
          ((1 - Polynomial.X : Polynomial ℝ) ^ i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (n - i) + i := Nat.add_le_add h1 h2
      _ = n := by omega
  have heval : P.eval z = ∑ k ∈ Finset.range (n + 1), P.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  have hlhs : P.eval z = (1 + z) ^ (n - i) * (1 - z) ^ i := by
    simp [P]
  rw [← hlhs, heval]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_one_add_pow_mul_one_sub_pow n i k]

lemma binPair_comm {n : ℕ} (u v : Fin n → ZMod 2) :
    M56.binPair u v = M56.binPair v u := by
  simp only [M56.binPair, mul_comm]

lemma binWt_le {n : ℕ} (u : Fin n → ZMod 2) : M56.binWt u ≤ n := by
  calc M56.binWt u
      = (Finset.univ.filter fun i : Fin n => u i ≠ 0).card := rfl
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Exact character-sum identity: `∑_{wt(u) = k} (-1)^{⟪u, v⟫} = K_k^{(n)}(wt(v))`. -/
lemma sum_binPair_wt_eq_krawtchouk {n : ℕ} (k : ℕ) (v : Fin n → ZMod 2) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = k),
      M56.binPair u v = krawtchoukNat n k (M56.binWt v) := by
  let pL : Polynomial ℝ :=
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = j),
        M56.binPair u v) * Polynomial.X ^ j
  let pR : Polynomial ℝ :=
    (1 + Polynomial.X) ^ (n - M56.binWt v) * (1 - Polynomial.X) ^ M56.binWt v
  have hp_eq : pL = pR := by
    apply Polynomial.funext; intro z
    have hL : pL.eval z = ∑ u : Fin n → ZMod 2, M56.binPair v u * (1 ^ (n - M56.binWt u) * z ^ M56.binWt u) := by
      simp only [pL, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul, Finset.sum_mul]
      calc ∑ j ∈ Finset.range (n + 1),
              ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = j),
                M56.binPair u v * z ^ j
          = ∑ j ∈ Finset.range (n + 1),
              ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = j),
                M56.binPair v u * z ^ M56.binWt u := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u hu => ?_
              rw [(Finset.mem_filter.mp hu).2, binPair_comm]
        _ = ∑ u : Fin n → ZMod 2, M56.binPair v u * z ^ M56.binWt u := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
                  Finset.mem_univ, true_and, iff_true]
                exact ⟨M56.binWt u, Nat.lt_succ_of_le (binWt_le u), rfl⟩
              · intro j₁ _ j₂ _ hne
                exact Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
                  hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    have hR : pR.eval z = (1 + z) ^ (n - M56.binWt v) * (1 - z) ^ M56.binWt v := by
      simp [pR]
    rw [hL, hR]
    exact M56.sum_binPair_weight_term v 1 z
  have hcoeff : pL.coeff k = pR.coeff k := congrArg (fun p : Polynomial ℝ => p.coeff k) hp_eq
  change pL.coeff k = ((1 + Polynomial.X : Polynomial ℝ) ^ (n - M56.binWt v) *
    (1 - Polynomial.X : Polynomial ℝ) ^ M56.binWt v).coeff k at hcoeff
  rw [coeff_one_add_pow_mul_one_sub_pow n (M56.binWt v) k] at hcoeff
  rw [← hcoeff]
  simp only [pL, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n + 1
  · simp [Finset.mem_range.mpr hk]
  · have hemp : Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = k) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      have := binWt_le u; omega
    simp [Finset.mem_range.not.mpr hk, hemp]

/-- Krawtchouk involution/orthogonality: `∑_{k=0}^n K_k(i) K_j(k) = 2^n δ_{i, j}`. -/
lemma krawtchouk_orthogonality_inv {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * krawtchoukNat n j k =
      if i = j then (2 : ℝ) ^ n else 0 := by
  let pL : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (krawtchoukNat n k i) * ((1 + Polynomial.X) ^ (n - k) * (1 - Polynomial.X) ^ k)
  let pR : Polynomial ℝ := Polynomial.C ((2 : ℝ) ^ n) * Polynomial.X ^ i
  have hp_eq : pL = pR := by
    apply Polynomial.funext; intro z
    have hL : pL.eval z =
        ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * ((1 + z) ^ (n - k) * (1 - z) ^ k) := by
      simp only [pL, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X]
    have hR : pR.eval z = (2 : ℝ) ^ n * z ^ i := by simp [pR]
    rw [hL, hR]
    by_cases hz : 1 + z = 0
    · have hz1 : z = -1 := by linarith
      subst hz1
      rw [Finset.sum_eq_single n]
      · simp only [Nat.sub_self, pow_zero, one_mul, show (1 : ℝ) - (-1) = 2 by ring,
          show (1 : ℝ) + (-1) = 0 by ring]
        have hkn : krawtchoukNat n n i = (-1 : ℝ) ^ i := by
          have hg := krawtchouk_genfun hi (-1)
          have hgs : ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * (-1 : ℝ) ^ k =
              (1 + (-1 : ℝ)) ^ (n - i) * (1 - (-1 : ℝ)) ^ i := hg
          unfold krawtchoukNat
          rw [Finset.sum_eq_single i]
          · simp
          · intro a ha hne
            have : i < a ∨ a < i := by omega
            rcases this with hgt | hlt
            · simp [Nat.choose_eq_zero_of_lt hgt]
            · have : n - i < n - a := by omega
              simp [Nat.choose_eq_zero_of_lt this]
          · intro h; simp only [Finset.mem_range] at h; omega
        rw [hkn]; ring
      · intro k hk hne
        have hpos : n - k ≠ 0 := by simp only [Finset.mem_range] at hk; omega
        rw [show (1 : ℝ) + (-1) = 0 by ring, zero_pow hpos, zero_mul, mul_zero]
      · intro h; simp at h
    · have hpow : ∀ k ∈ Finset.range (n + 1),
          (1 + z) ^ (n - k) * (1 - z) ^ k = (1 + z) ^ n * ((1 - z) / (1 + z)) ^ k := by
        intro k hk
        have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
        rw [div_pow]
        have hsp : (1 + z) ^ n = (1 + z) ^ (n - k) * (1 + z) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [hsp]; field_simp [hz]
      calc ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * ((1 + z) ^ (n - k) * (1 - z) ^ k)
          = (1 + z) ^ n * ∑ k ∈ Finset.range (n + 1),
              krawtchoukNat n k i * ((1 - z) / (1 + z)) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [hpow k hk]; ring
        _ = (1 + z) ^ n * ((1 + (1 - z) / (1 + z)) ^ (n - i) *
              (1 - (1 - z) / (1 + z)) ^ i) := by
              rw [krawtchouk_genfun hi ((1 - z) / (1 + z))]
        _ = (2 : ℝ) ^ n * z ^ i := by
              have hsp : (1 + z) ^ n = (1 + z) ^ (n - i) * (1 + z) ^ i := by
                rw [← pow_add, Nat.sub_add_cancel hi]
              have ha1 : 1 + (1 - z) / (1 + z) = 2 / (1 + z) := by field_simp [hz]; ring
              have ha2 : 1 - (1 - z) / (1 + z) = 2 * z / (1 + z) := by field_simp [hz]; ring
              rw [hsp, ha1, ha2, div_pow, div_pow, mul_pow]
              have hpow1 : (1 + z) ^ (n - i) ≠ 0 := pow_ne_zero _ hz
              have hpow2 : (1 + z) ^ i ≠ 0 := pow_ne_zero _ hz
              field_simp [hpow1, hpow2]
              rw [← pow_add, Nat.sub_add_cancel hi]
              ring
  have hcoeff : pL.coeff j = pR.coeff j := congrArg (fun p : Polynomial ℝ => p.coeff j) hp_eq
  have hcL : pL.coeff j = ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * krawtchoukNat n j k := by
    simp only [pL, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_one_add_pow_mul_one_sub_pow n k j]
  have hcR : pR.coeff j = if i = j then (2 : ℝ) ^ n else 0 := by
    simp only [pR, Polynomial.coeff_C_mul_X_pow]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← hcL, hcoeff, hcR]

/-- Cardinality of Hamming sphere of weight `k` in `Fin n → ZMod 2` equals `C(n, k)`. -/
lemma card_binWt_eq (n k : ℕ) :
    (Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = k)).card = Nat.choose n k := by
  let S : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
  have hbij : (Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = k)).card = S.card := by
    refine Finset.card_bij (fun u _ => Finset.univ.filter fun i : Fin n => u i ≠ 0) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      ext i
      have hi : (u₁ i ≠ 0) ↔ (u₂ i ≠ 0) := by
        simpa using Finset.ext_iff.mp h i
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (u₁ i) with h1 | h1 <;> rcases h01 (u₂ i) with h2 | h2
      · rw [h1, h2]
      · exfalso; exact absurd (hi.mpr (by rw [h2]; decide)) (by rw [h1]; decide)
      · exfalso; exact absurd (hi.mp (by rw [h1]; decide)) (by rw [h2]; decide)
      · rw [h1, h2]
    · intro s hs
      refine ⟨fun i => if i ∈ s then 1 else 0, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold M56.binWt
        have hf : Finset.univ.filter (fun i : Fin n => (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
          ext i; by_cases h : i ∈ s <;> simp [h]
        rw [hf]; exact (Finset.mem_powersetCard.mp hs).2
      · ext i; by_cases h : i ∈ s <;> simp [h]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Symmetry identity: `C(n, i) * K_k(i) = C(n, k) * K_i(k)`. -/
lemma krawtchouk_symm (n k i : ℕ) :
    (Nat.choose n i : ℝ) * krawtchoukNat n k i = (Nat.choose n k : ℝ) * krawtchoukNat n i k := by
  let Sk := Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = k)
  let Si := Finset.univ.filter (fun v : Fin n → ZMod 2 => M56.binWt v = i)
  have hL : ∑ v ∈ Si, ∑ u ∈ Sk, M56.binPair u v = (Nat.choose n i : ℝ) * krawtchoukNat n k i := by
    calc ∑ v ∈ Si, ∑ u ∈ Sk, M56.binPair u v
        = ∑ v ∈ Si, krawtchoukNat n k (M56.binWt v) :=
            Finset.sum_congr rfl fun v _ => sum_binPair_wt_eq_krawtchouk k v
      _ = ∑ _v ∈ Si, krawtchoukNat n k i :=
            Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      _ = (Si.card : ℝ) * krawtchoukNat n k i := by simp [nsmul_eq_mul]
      _ = (Nat.choose n i : ℝ) * krawtchoukNat n k i := by rw [card_binWt_eq]
  have hR : ∑ u ∈ Sk, ∑ v ∈ Si, M56.binPair u v = (Nat.choose n k : ℝ) * krawtchoukNat n i k := by
    calc ∑ u ∈ Sk, ∑ v ∈ Si, M56.binPair u v
        = ∑ u ∈ Sk, ∑ v ∈ Si, M56.binPair v u :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => binPair_comm u v
      _ = ∑ u ∈ Sk, krawtchoukNat n i (M56.binWt u) :=
            Finset.sum_congr rfl fun u _ => sum_binPair_wt_eq_krawtchouk i u
      _ = ∑ _u ∈ Sk, krawtchoukNat n i k :=
            Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
      _ = (Sk.card : ℝ) * krawtchoukNat n i k := by simp [nsmul_eq_mul]
      _ = (Nat.choose n k : ℝ) * krawtchoukNat n i k := by rw [card_binWt_eq]
  rw [← hL, ← hR, Finset.sum_comm]

/-- Weighted row-orthogonality: `∑_{i=0}^n C(n, i) K_k(i) K_ℓ(i) = 2^n C(n, k) δ_{k, ℓ}`. -/
lemma krawtchouk_orthogonality_row (n k ℓ : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (Nat.choose n i : ℝ) * krawtchoukNat n k i * krawtchoukNat n ℓ i =
        if k = ℓ then (2 : ℝ) ^ n * (Nat.choose n k : ℝ) else 0 := by
  let Sk := Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = k)
  let Sℓ := Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = ℓ)
  have h1 : ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * krawtchoukNat n k i * krawtchoukNat n ℓ i =
      ∑ v : Fin n → ZMod 2, krawtchoukNat n k (M56.binWt v) * krawtchoukNat n ℓ (M56.binWt v) := by
    symm
    calc ∑ v : Fin n → ZMod 2, krawtchoukNat n k (M56.binWt v) * krawtchoukNat n ℓ (M56.binWt v)
        = ∑ i ∈ Finset.range (n + 1),
            ∑ v ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 => M56.binWt v = i),
              krawtchoukNat n k (M56.binWt v) * krawtchoukNat n ℓ (M56.binWt v) := by
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext v; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact ⟨fun _ => ⟨M56.binWt v, Nat.lt_succ_of_le (binWt_le v), rfl⟩, fun _ => trivial⟩
            · intro i₁ _ i₂ _ hne
              exact Finset.disjoint_left.mpr fun v h₁ h₂ =>
                hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      _ = ∑ i ∈ Finset.range (n + 1),
            (Nat.choose n i : ℝ) * krawtchoukNat n k i * krawtchoukNat n ℓ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hcg : ∑ v ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 => M56.binWt v = i),
                krawtchoukNat n k (M56.binWt v) * krawtchoukNat n ℓ (M56.binWt v) =
                ∑ _v ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 => M56.binWt v = i),
                  krawtchoukNat n k i * krawtchoukNat n ℓ i :=
              Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
            rw [hcg, Finset.sum_const, nsmul_eq_mul, card_binWt_eq]; ring
  rw [h1]
  have horth : ∀ w : Fin n → ZMod 2,
      ∑ v : Fin n → ZMod 2, M56.binPair w v = if w = 0 then (2 : ℝ) ^ n else 0 := by
    intro w
    have h := M56.sum_binPair_weight_term w 1 1
    simp only [one_pow, one_mul, mul_one, show (1 : ℝ) + 1 = 2 by ring,
      show (1 : ℝ) - 1 = 0 by ring] at h
    rw [h]
    by_cases hw : w = 0
    · subst hw; simp [M56.binWt]
    · have hpos : M56.binWt w ≠ 0 := by
        intro hz
        apply hw; ext i
        have hf := Finset.card_eq_zero.mp hz
        by_contra hne
        have : i ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hf] at this; exact Finset.notMem_empty _ this
      simp [hw, zero_pow hpos]
  calc ∑ v : Fin n → ZMod 2, krawtchoukNat n k (M56.binWt v) * krawtchoukNat n ℓ (M56.binWt v)
      = ∑ v : Fin n → ZMod 2,
          (∑ u ∈ Sk, M56.binPair u v) * (∑ w ∈ Sℓ, M56.binPair w v) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [sum_binPair_wt_eq_krawtchouk k v, sum_binPair_wt_eq_krawtchouk ℓ v]
    _ = ∑ u ∈ Sk, ∑ w ∈ Sℓ, ∑ v : Fin n → ZMod 2, M56.binPair (u + w) v := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← M56.binPair_add_left]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u ∈ Sk, ∑ w ∈ Sℓ, if u + w = 0 then (2 : ℝ) ^ n else 0 := by
          simp_rw [horth]
    _ = ∑ u ∈ Sk, ∑ w ∈ Sℓ, if u = w then (2 : ℝ) ^ n else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
          have heq : (u + w = 0) ↔ (u = w) := by
            constructor
            · intro h; ext i
              have hi := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi
              exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (u i) (w i) hi
            · intro h; subst h; ext i; simp only [Pi.add_apply, Pi.zero_apply]
              exact (by decide : ∀ a : ZMod 2, a + a = 0) (u i)
          simp [heq]
    _ = if k = ℓ then (2 : ℝ) ^ n * (Nat.choose n k : ℝ) else 0 := by
          by_cases hkl : k = ℓ
          · subst hkl
            rw [if_pos rfl]
            have : ∀ u ∈ Sk, ∑ w ∈ Sk, (if u = w then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n := by
              intro u hu; rw [Finset.sum_eq_single u]
              · simp
              · intro w _ hne; simp [hne.symm]
              · intro h; exact absurd hu h
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_binWt_eq]; ring
          · rw [if_neg hkl]
            refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w hw => ?_
            have hne : u ≠ w := fun heq =>
              hkl ((Finset.mem_filter.mp hu).2.symm.trans (heq ▸ (Finset.mem_filter.mp hw).2))
            simp [hne]

/-- Distance distribution `A_i = (1 / |C|) |{(u, v) ∈ C × C : d_H(u, v) = i}|` of any binary code. -/
noncomputable def distDist {n : ℕ} (C : Finset (Fin n → ZMod 2)) (i : ℕ) : ℝ :=
  (1 / (C.card : ℝ)) *
    (((C ×ˢ C).filter fun p => M51.hammingDist p.1 p.2 = i).card : ℝ)

/-- MacWilliams dual distance distribution `A'_k = (1 / |C|) ∑_{i=0}^n A_i K_k(i)`. -/
noncomputable def dualDistDist {n : ℕ} (C : Finset (Fin n → ZMod 2)) (k : ℕ) : ℝ :=
  (1 / (C.card : ℝ)) *
    ∑ i ∈ Finset.range (n + 1), distDist C i * krawtchoukNat n k i

lemma sum_distDist_mul {n : ℕ} (C : Finset (Fin n → ZMod 2)) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), distDist C i * g i =
      (1 / (C.card : ℝ)) * ∑ u ∈ C, ∑ v ∈ C, g (M51.hammingDist u v) := by
  unfold distDist
  rw [Finset.mul_sum]
  have hpart : ∑ u ∈ C, ∑ v ∈ C, g (M51.hammingDist u v) =
      ∑ i ∈ Finset.range (n + 1),
        (((C ×ˢ C).filter fun p => M51.hammingDist p.1 p.2 = i).card : ℝ) * g i := by
    rw [← Finset.sum_product']
    calc ∑ p ∈ C ×ˢ C, g (M51.hammingDist p.1 p.2)
        = ∑ i ∈ Finset.range (n + 1),
            ∑ p ∈ (C ×ˢ C).filter (fun p => M51.hammingDist p.1 p.2 = i),
              g (M51.hammingDist p.1 p.2) := by
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              constructor
              · intro hp
                exact ⟨M51.hammingDist p.1 p.2,
                  Nat.lt_succ_of_le (by rw [M56.hammingDist_eq_binWt_add]; exact binWt_le _), hp, rfl⟩
              · rintro ⟨_, _, hp, _⟩; exact hp
            · intro i₁ _ i₂ _ hne
              exact Finset.disjoint_left.mpr fun p h₁ h₂ =>
                hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      _ = ∑ i ∈ Finset.range (n + 1),
            (((C ×ˢ C).filter fun p => M51.hammingDist p.1 p.2 = i).card : ℝ) * g i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hcg : ∑ p ∈ (C ×ˢ C).filter (fun p => M51.hammingDist p.1 p.2 = i),
                g (M51.hammingDist p.1 p.2) =
                ∑ _p ∈ (C ×ˢ C).filter (fun p => M51.hammingDist p.1 p.2 = i), g i :=
              Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
            rw [hcg, Finset.sum_const, nsmul_eq_mul]
  calc ∑ i ∈ Finset.range (n + 1),
          (1 / (C.card : ℝ)) * (((C ×ˢ C).filter fun p => M51.hammingDist p.1 p.2 = i).card : ℝ) * g i
      = (1 / (C.card : ℝ)) * ∑ i ∈ Finset.range (n + 1),
          (((C ×ˢ C).filter fun p => M51.hammingDist p.1 p.2 = i).card : ℝ) * g i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = (1 / (C.card : ℝ)) * ∑ u ∈ C, ∑ v ∈ C, g (M51.hammingDist u v) := by rw [← hpart]
    _ = ∑ u ∈ C, (1 / (C.card : ℝ)) * ∑ v ∈ C, g (M51.hammingDist u v) := Finset.mul_sum ..

lemma dualDistDist_eq_sum_sq {n : ℕ} (C : Finset (Fin n → ZMod 2)) (k : ℕ) :
    dualDistDist C k =
      (1 / (C.card : ℝ) ^ 2) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => M56.binWt w = k),
          (∑ u ∈ C, M56.binPair w u) ^ 2 := by
  unfold dualDistDist
  rw [sum_distDist_mul C (krawtchoukNat n k)]
  have hsq : ∑ u ∈ C, ∑ v ∈ C, krawtchoukNat n k (M51.hammingDist u v) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => M56.binWt w = k),
        (∑ u ∈ C, M56.binPair w u) ^ 2 := by
    calc ∑ u ∈ C, ∑ v ∈ C, krawtchoukNat n k (M51.hammingDist u v)
        = ∑ u ∈ C, ∑ v ∈ C,
            ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => M56.binWt w = k),
              M56.binPair w (u + v) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [M56.hammingDist_eq_binWt_add, ← sum_binPair_wt_eq_krawtchouk k (u + v)]
      _ = ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => M56.binWt w = k),
            ∑ u ∈ C, ∑ v ∈ C, (M56.binPair w u * M56.binPair w v) := by
            have hswap : ∀ u ∈ C, ∑ v ∈ C,
                ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => M56.binWt w = k),
                  M56.binPair w (u + v) =
                ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => M56.binWt w = k),
                  ∑ v ∈ C, (M56.binPair w u * M56.binPair w v) := by
              intro u _
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
              rw [binPair_comm w (u + v), M56.binPair_add_left, binPair_comm u w, binPair_comm v w]
            rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      _ = ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => M56.binWt w = k),
            (∑ u ∈ C, M56.binPair w u) ^ 2 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hsq]; ring

/-- **Theorem 1 (`krawtchouk_and_delsarte_lp_bound`)** (cross-pillar `M57 × M56 × M51`):
    Complete binary Krawtchouk theory, MacWilliams transform for arbitrary nonlinear codes,
    and Delsarte (1973) LP coding bound (closing `M-16`'s LP-bound gap). -/
theorem krawtchouk_and_delsarte_lp_bound {n : ℕ} :
    -- (1) Generating function, exact character sum (M56.binPair), orthogonality & symmetry
    (∀ i ≤ n, ∀ z : ℝ,
      ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * z ^ k = (1 + z) ^ (n - i) * (1 - z) ^ i) ∧
    (∀ k (v : Fin n → ZMod 2),
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 => M56.binWt u = k),
        M56.binPair u v = krawtchoukNat n k (M56.binWt v)) ∧
    (∀ i ≤ n, ∀ j ≤ n,
      ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * krawtchoukNat n j k =
        if i = j then (2 : ℝ) ^ n else 0) ∧
    (∀ k ℓ,
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℝ) * krawtchoukNat n k i * krawtchoukNat n ℓ i =
          if k = ℓ then (2 : ℝ) ^ n * (Nat.choose n k : ℝ) else 0) ∧
    (∀ k i,
      (Nat.choose n i : ℝ) * krawtchoukNat n k i = (Nat.choose n k : ℝ) * krawtchoukNat n i k) ∧
    -- (2) Arbitrary (possibly nonlinear) nonempty code: primal feasibility & dual nonnegativity A_k' ≥ 0
    (∀ (C : Finset (Fin n → ZMod 2)), C.Nonempty → ∀ d : ℕ, M51.HasMinDist C d →
      distDist C 0 = 1 ∧
      (∀ i, 0 ≤ distDist C i) ∧
      (∀ i, 1 ≤ i → i < d → distDist C i = 0) ∧
      ∑ i ∈ Finset.range (n + 1), distDist C i = (C.card : ℝ) ∧
      dualDistDist C 0 = 1 ∧
      (∀ k, 0 ≤ dualDistDist C k) ∧
      (∀ k, 0 ≤ ∑ i ∈ Finset.range (n + 1), distDist C i * krawtchoukNat n k i)) ∧
    -- (3) Exact MacWilliams compatibility for binary linear codes (bridged to M56.weightEnum)
    (∀ (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (x y : ℝ),
      ∑ k ∈ Finset.range (n + 1), dualDistDist (M56.codeFinset C) k * x ^ (n - k) * y ^ k =
        M56.weightEnum (M56.dualCode C) x y) ∧
    -- (4) Delsarte (1973) LP coding bound (general LP & code bound) + Plotkin recovery
    (∀ (A f : ℕ → ℝ) (d : ℕ),
      A 0 = 1 → (∀ i, d ≤ i → i ≤ n → 0 ≤ A i) → (∀ i, 1 ≤ i → i < d → A i = 0) →
      (∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range (n + 1), A i * krawtchoukNat n k i) →
      (∀ k ≤ n, 0 ≤ f k) → 0 < f 0 →
      (∀ i, d ≤ i → i ≤ n → ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k i ≤ 0) →
      ∑ i ∈ Finset.range (n + 1), A i ≤
        (∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0) / f 0) ∧
    (∀ (C : Finset (Fin n → ZMod 2)), C.Nonempty → ∀ (d : ℕ), M51.HasMinDist C d →
      ∀ (f : ℕ → ℝ), (∀ k ≤ n, 0 ≤ f k) → 0 < f 0 →
      (∀ i, d ≤ i → i ≤ n → ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k i ≤ 0) →
      (C.card : ℝ) ≤ (∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0) / f 0) ∧
    (∀ (C : Finset (Fin n → ZMod 2)), C.Nonempty → ∀ d : ℕ, M51.HasMinDist C d → n < 2 * d →
      (C.card : ℝ) ≤ (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ))) := by
  have hprimal : ∀ (C : Finset (Fin n → ZMod 2)), C.Nonempty → ∀ d : ℕ, M51.HasMinDist C d →
      distDist C 0 = 1 ∧
      (∀ i, 0 ≤ distDist C i) ∧
      (∀ i, 1 ≤ i → i < d → distDist C i = 0) ∧
      ∑ i ∈ Finset.range (n + 1), distDist C i = (C.card : ℝ) ∧
      dualDistDist C 0 = 1 ∧
      (∀ k, 0 ≤ dualDistDist C k) ∧
      (∀ k, 0 ≤ ∑ i ∈ Finset.range (n + 1), distDist C i * krawtchoukNat n k i) := by
    intro C hC d hmin
    have hcp : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
    have hA0 : distDist C 0 = 1 := by
      unfold distDist
      have hf : ((C ×ˢ C).filter fun p => M51.hammingDist p.1 p.2 = 0) = C.image (fun u => (u, u)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
          M51.hammingDist_eq_zero_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
        · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
      rw [hf, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      field_simp [ne_of_gt hcp]
    have hAnn : ∀ i, 0 ≤ distDist C i := fun i => by unfold distDist; positivity
    have hAzero : ∀ i, 1 ≤ i → i < d → distDist C i = 0 := by
      intro i hi1 hid
      unfold distDist
      have hf : ((C ×ˢ C).filter fun p => M51.hammingDist p.1 p.2 = i) = ∅ := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hu, hv⟩, hd⟩
        have hne : u ≠ v := by
          intro h; subst h; rw [M51.hammingDist_self] at hd; omega
        have := hmin u hu v hv hne; omega
      simp [hf]
    have hsum : ∑ i ∈ Finset.range (n + 1), distDist C i = (C.card : ℝ) := by
      have h := sum_distDist_mul C (fun _ => (1 : ℝ))
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
      rw [h]; field_simp [ne_of_gt hcp]
    have hAp0 : dualDistDist C 0 = 1 := by
      unfold dualDistDist
      simp_rw [krawtchoukNat_zero, mul_one]
      rw [hsum]; field_simp [ne_of_gt hcp]
    have hApnn : ∀ k, 0 ≤ dualDistDist C k := by
      intro k
      rw [dualDistDist_eq_sum_sq]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => sq_nonneg _)
    have hKnn : ∀ k, 0 ≤ ∑ i ∈ Finset.range (n + 1), distDist C i * krawtchoukNat n k i := by
      intro k
      have hk := hApnn k
      unfold dualDistDist at hk
      have := mul_le_mul_of_nonneg_left hk (le_of_lt hcp)
      have heq : (C.card : ℝ) * ((1 / (C.card : ℝ)) *
          ∑ i ∈ Finset.range (n + 1), distDist C i * krawtchoukNat n k i) =
          ∑ i ∈ Finset.range (n + 1), distDist C i * krawtchoukNat n k i := by
        field_simp [ne_of_gt hcp]
      linarith
    exact ⟨hA0, hAnn, hAzero, hsum, hAp0, hApnn, hKnn⟩
  have hlp : ∀ (A f : ℕ → ℝ) (d : ℕ),
      A 0 = 1 → (∀ i, d ≤ i → i ≤ n → 0 ≤ A i) → (∀ i, 1 ≤ i → i < d → A i = 0) →
      (∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range (n + 1), A i * krawtchoukNat n k i) →
      (∀ k ≤ n, 0 ≤ f k) → 0 < f 0 →
      (∀ i, d ≤ i → i ≤ n → ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k i ≤ 0) →
      ∑ i ∈ Finset.range (n + 1), A i ≤
        (∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0) / f 0 := by
    intro A f d hA0 hAnn hAz hAK hfnn hf0 hF
    rw [le_div_iff₀ hf0]
    have hlow : f 0 * ∑ i ∈ Finset.range (n + 1), A i ≤
        ∑ k ∈ Finset.range (n + 1), f k * ∑ i ∈ Finset.range (n + 1), A i * krawtchoukNat n k i := by
      have hterm0 : f 0 * ∑ i ∈ Finset.range (n + 1), A i =
          f 0 * ∑ i ∈ Finset.range (n + 1), A i * krawtchoukNat n 0 i := by
        simp_rw [krawtchoukNat_zero, mul_one]
      rw [hterm0]
      exact Finset.single_le_sum (fun k hk =>
        mul_nonneg (hfnn k (by simp only [Finset.mem_range] at hk; omega))
          (hAK k (by simp only [Finset.mem_range] at hk; omega)))
        (Finset.mem_range.mpr (Nat.succ_pos n))
    have hhigh : ∑ k ∈ Finset.range (n + 1), f k * ∑ i ∈ Finset.range (n + 1), A i * krawtchoukNat n k i ≤
        ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0 := by
      calc ∑ k ∈ Finset.range (n + 1), f k * ∑ i ∈ Finset.range (n + 1), A i * krawtchoukNat n k i
          = ∑ i ∈ Finset.range (n + 1), A i * ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k i := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        _ = A 0 * (∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0) +
            ∑ i ∈ (Finset.range (n + 1)).erase 0,
              A i * ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n))]
        _ ≤ 1 * (∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0) + 0 := by
              rw [hA0]
              refine add_le_add le_rfl (Finset.sum_nonpos fun i hi => ?_)
              have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
              have hin : i ≤ n := by
                have := (Finset.mem_erase.mp hi).2; simp only [Finset.mem_range] at this; omega
              by_cases hid : i < d
              · rw [hAz i (Nat.pos_of_ne_zero hi0) hid, zero_mul]
              · exact mul_nonpos_of_nonneg_of_nonpos (hAnn i (by omega) hin) (hF i (by omega) hin)
        _ = ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0 := by ring
    linarith
  refine ⟨fun i hi z => krawtchouk_genfun hi z,
    fun k v => sum_binPair_wt_eq_krawtchouk k v,
    fun i hi j hj => krawtchouk_orthogonality_inv hi hj,
    fun k ℓ => krawtchouk_orthogonality_row n k ℓ,
    fun k i => krawtchouk_symm n k i,
    hprimal, ?_, hlp, ?_, ?_⟩
  · intro C x y
    have hcard_pos : (0 : ℝ) < (M56.codeCard C : ℝ) := Nat.cast_pos.mpr (M56.codeCard_pos C)
    have hsum_k : ∑ k ∈ Finset.range (n + 1),
          dualDistDist (M56.codeFinset C) k * x ^ (n - k) * y ^ k =
        (1 / (M56.codeCard C : ℝ)) * M56.weightEnum C (x + y) (x - y) := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          dualDistDist (M56.codeFinset C) k * x ^ (n - k) * y ^ k =
          (1 / (M56.codeCard C : ℝ)) *
            ∑ i ∈ Finset.range (n + 1),
              distDist (M56.codeFinset C) i * (krawtchoukNat n k i * x ^ (n - k) * y ^ k) := by
        intro k _
        unfold dualDistDist
        have hc : (M56.codeFinset C).card = M56.codeCard C := rfl
        rw [hc, mul_assoc]
        have hstep : (∑ i ∈ Finset.range (n + 1), distDist (M56.codeFinset C) i * krawtchoukNat n k i) *
            x ^ (n - k) * y ^ k =
            ∑ i ∈ Finset.range (n + 1),
              distDist (M56.codeFinset C) i * (krawtchoukNat n k i * x ^ (n - k) * y ^ k) := by
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        have hmul : (∑ i ∈ Finset.range (n + 1), distDist (M56.codeFinset C) i * krawtchoukNat n k i) *
            (x ^ (n - k) * y ^ k) =
            (∑ i ∈ Finset.range (n + 1), distDist (M56.codeFinset C) i * krawtchoukNat n k i) *
            x ^ (n - k) * y ^ k := by ring
        rw [mul_assoc, hmul, hstep]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      have hinner : ∀ i ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * x ^ (n - k) * y ^ k =
            (x + y) ^ (n - i) * (x - y) ^ i := by
        intro i hi
        have hin : i ≤ n := by simp only [Finset.mem_range] at hi; omega
        by_cases hx : x = 0
        · subst hx
          have h0 : ∀ k ∈ Finset.range (n + 1),
              krawtchoukNat n k i * (0 : ℝ) ^ (n - k) * y ^ k =
                if k = n then krawtchoukNat n n i * y ^ n else 0 := by
            intro k hk
            by_cases hkn : k = n
            · subst hkn; simp
            · have : n - k ≠ 0 := by simp only [Finset.mem_range] at hk; omega
              simp [hkn, zero_pow this]
          rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
          simp only [Finset.mem_range, Nat.lt_succ_self, ite_true, zero_add, zero_sub]
          have hkn : krawtchoukNat n n i = (-1 : ℝ) ^ i := by
            unfold krawtchoukNat
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hne
              by_cases hgt : i < j
              · simp [Nat.choose_eq_zero_of_lt hgt]
              · simp [Nat.choose_eq_zero_of_lt (show n - i < n - j by omega)]
            · intro h; simp only [Finset.mem_range] at h; omega
          rw [hkn, show (-y : ℝ) ^ i = (-1 : ℝ) ^ i * y ^ i by rw [← mul_pow]; simp]
          calc (-1 : ℝ) ^ i * y ^ n = (-1 : ℝ) ^ i * (y ^ (n - i) * y ^ i) := by
                rw [← pow_add, Nat.sub_add_cancel hin]
            _ = y ^ (n - i) * ((-1 : ℝ) ^ i * y ^ i) := by ring
        · have hsp : ∀ k ∈ Finset.range (n + 1),
              x ^ (n - k) * y ^ k = x ^ n * (y / x) ^ k := by
            intro k hk
            have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
            rw [div_pow, show x ^ n = x ^ (n - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
            field_simp [hx]
          calc ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * x ^ (n - k) * y ^ k
              = x ^ n * ∑ k ∈ Finset.range (n + 1), krawtchoukNat n k i * (y / x) ^ k := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
                  rw [mul_assoc, hsp k hk]; ring
            _ = x ^ n * ((1 + y / x) ^ (n - i) * (1 - y / x) ^ i) := by
                  rw [krawtchouk_genfun hin (y / x)]
            _ = (x + y) ^ (n - i) * (x - y) ^ i := by
                  have h1 : 1 + y / x = (x + y) / x := by field_simp [hx]
                  have h2 : 1 - y / x = (x - y) / x := by field_simp [hx]
                  rw [h1, h2, div_pow, div_pow,
                    show x ^ n = x ^ (n - i) * x ^ i by rw [← pow_add, Nat.sub_add_cancel hin]]
                  field_simp [pow_ne_zero (n - i) hx, pow_ne_zero i hx]
      calc ∑ i ∈ Finset.range (n + 1),
              ∑ k ∈ Finset.range (n + 1),
                distDist (M56.codeFinset C) i * (krawtchoukNat n k i * x ^ (n - k) * y ^ k)
          = ∑ i ∈ Finset.range (n + 1),
              distDist (M56.codeFinset C) i * ((x + y) ^ (n - i) * (x - y) ^ i) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [← Finset.mul_sum, hinner i hi]
        _ = (1 / ((M56.codeFinset C).card : ℝ)) *
              ∑ u ∈ M56.codeFinset C, ∑ v ∈ M56.codeFinset C,
                (x + y) ^ (n - M51.hammingDist u v) * (x - y) ^ M51.hammingDist u v :=
              sum_distDist_mul _ _
        _ = M56.weightEnum C (x + y) (x - y) := by
              have hshift : ∀ u ∈ M56.codeFinset C,
                  ∑ v ∈ M56.codeFinset C,
                    (x + y) ^ (n - M51.hammingDist u v) * (x - y) ^ M51.hammingDist u v =
                  M56.weightEnum C (x + y) (x - y) := by
                intro u hu
                unfold M56.weightEnum
                refine Finset.sum_bij (fun v _ => u + v) ?_ ?_ ?_ ?_
                · intro v hv
                  exact (M56.mem_codeFinset C _).mpr
                    (C.add_mem ((M56.mem_codeFinset C u).mp hu) ((M56.mem_codeFinset C v).mp hv))
                · intro v₁ _ v₂ _ h; exact add_left_cancel h
                · intro w hw
                  refine ⟨u + w, (M56.mem_codeFinset C _).mpr
                    (C.add_mem ((M56.mem_codeFinset C u).mp hu) ((M56.mem_codeFinset C w).mp hw)), ?_⟩
                  ext j; simp only [Pi.add_apply]
                  exact (by decide : ∀ a b : ZMod 2, a + (a + b) = b) (u j) (w j)
                · intro v _; rw [M56.hammingDist_eq_binWt_add]
              rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
              have hc : (M56.codeFinset C).card = M56.codeCard C := rfl
              rw [hc]; field_simp [ne_of_gt hcard_pos]
    rw [hsum_k]
    exact ((M56.macwilliams_and_linear_code_duality C).2.1 x y).symm
  · intro C hC d hmin f hfnn hf0 hF
    obtain ⟨hA0, hAnn, hAz, hsum, _, _, hKnn⟩ := hprimal C hC d hmin
    rw [← hsum]
    exact hlp (distDist C) f d hA0 (fun i _ _ => hAnn i) hAz (fun k _ => hKnn k) hfnn hf0 hF
  · intro C hC d hmin hplot
    have hd_pos : 0 < 2 * (d : ℝ) - (n : ℝ) := by
      have : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hplot
      linarith
    by_cases hn0 : n = 0
    · subst hn0
      have hc1 : C.card ≤ 1 := by
        calc C.card ≤ Fintype.card (Fin 0 → ZMod 2) := Finset.card_le_univ C
          _ = 1 := by simp
      have : (C.card : ℝ) ≤ 1 := by exact_mod_cast hc1
      have hd1 : (2 * (d : ℝ)) / (2 * (d : ℝ) - ((0 : ℕ) : ℝ)) = 1 := by
        have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        rw [Nat.cast_zero, sub_zero, div_self (by linarith)]
      linarith
    · let f : ℕ → ℝ := fun k => if k = 0 then 2 * (d : ℝ) - (n : ℝ) else if k = 1 then 1 else 0
      obtain ⟨hA0, hAnn, hAz, hsum, _, _, hKnn⟩ := hprimal C hC d hmin
      have hbound := hlp (distDist C) f d hA0 (fun i _ _ => hAnn i) hAz (fun k _ => hKnn k)
        (fun k _ => by dsimp [f]; split_ifs <;> linarith)
        (by dsimp [f]; linarith)
        (fun i hdi hin => by
          have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
          have hfsum : ∀ j, ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k j =
              (2 * (d : ℝ) - (n : ℝ)) * krawtchoukNat n 0 j + 1 * krawtchoukNat n 1 j := by
            intro j
            rw [← Finset.add_sum_erase _ _ h0mem]
            have h1e : 1 ∈ (Finset.range (n + 1)).erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1mem⟩
            rw [← Finset.add_sum_erase _ _ h1e]
            have hrest : ∑ k ∈ ((Finset.range (n + 1)).erase 0).erase 1,
                f k * krawtchoukNat n k j = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
                have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [f, hk0, hk1]
            rw [hrest, add_zero]; simp [f]
          rw [hfsum i, krawtchoukNat_zero, krawtchoukNat_one n i hin]
          have : (d : ℝ) ≤ (i : ℝ) := by exact_mod_cast hdi
          linarith)
      have hnum : ∑ k ∈ Finset.range (n + 1), f k * krawtchoukNat n k 0 = 2 * (d : ℝ) := by
        have h1mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        rw [← Finset.add_sum_erase _ _ h0mem]
        have h1e : 1 ∈ (Finset.range (n + 1)).erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1mem⟩
        rw [← Finset.add_sum_erase _ _ h1e]
        have hrest : ∑ k ∈ ((Finset.range (n + 1)).erase 0).erase 1,
            f k * krawtchoukNat n k 0 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [f, hk0, hk1]
        rw [hrest, add_zero]; simp [f, krawtchoukNat_zero, krawtchoukNat_one n 0 (Nat.zero_le n)]
      rw [hsum, hnum] at hbound; exact hbound

end Delsarte

/-! ## Section 2: Csiszár–Körner Method of Types, Sanov's Theorem & Gibbs Conditioning Principle -/

section MethodOfTypes

/-- Count of occurrences of symbol `a` in sequence `x : Fin n → α`. -/
def symCount {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = a).card

lemma symCount_le {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    symCount x a ≤ n := by
  calc symCount x a ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma sum_symCount {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    ∑ a : α, symCount x a = n := by
  unfold symCount
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset α)) (g := x)
  simpa using h

/-- Empirical distribution `L_n(x)(a) = symCount x a / n`. -/
noncomputable def empDist {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℝ :=
  (symCount x a : ℝ) / (n : ℝ)

/-- Integer type vector `α → Fin (n + 1)`. -/
def empCountVec {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : Fin (n + 1) :=
  ⟨symCount x a, Nat.lt_succ_of_le (symCount_le x a)⟩

/-- Empirical type class `T(P) = {x ∈ α^n : L_n(x) = P}`. -/
noncomputable def typeClass {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (P : α → ℝ) :
    Finset (Fin n → α) := by
  classical
  exact Finset.univ.filter fun x => ∀ a : α, empDist x a = P a

/-- `P` is a valid `n`-type if its type class is nonempty. -/
def IsType {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (P : α → ℝ) : Prop :=
  (typeClass n P).Nonempty

/-- Shannon entropy `H(P) = -∑ P(a) log P(a)` (with `0 * log 0 = 0`). -/
noncomputable def shannonEnt {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  -∑ a : α, P a * Real.log (P a)

/-- KL divergence `D(P ‖ Q) = ∑ P(a) log(P(a) / Q(a))` (with `0 * log 0 = 0`). -/
noncomputable def klDivA {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ a : α, P a * Real.log (P a / Q a)

/-- Total variation distance `TV(P, Q) = ½ ∑ |P(a) - Q(a)|`. -/
noncomputable def tvDistA {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (∑ a : α, |P a - Q a|) / 2

/-- Product probability of sequence `x : Fin n → α` under i.i.d. law `Q`. -/
def prodLaw {α : Type*} {n : ℕ} (Q : α → ℝ) (x : Fin n → α) : ℝ :=
  ∏ i : Fin n, Q (x i)

/-- Probability of finite event `E ⊆ α^n` under `Q^n`. -/
def eventProb {α : Type*} {n : ℕ} (Q : α → ℝ) (E : Finset (Fin n → α)) : ℝ :=
  ∑ x ∈ E, prodLaw Q x

lemma prodLaw_nonneg {α : Type*} {n : ℕ} {Q : α → ℝ} (hQ : ∀ a, 0 ≤ Q a) (x : Fin n → α) :
    0 ≤ prodLaw Q x :=
  Finset.prod_nonneg fun i _ => hQ (x i)

lemma eventProb_univ {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {Q : α → ℝ} (hQsum : ∑ a : α, Q a = 1) :
    eventProb Q (Finset.univ : Finset (Fin n → α)) = 1 := by
  unfold eventProb prodLaw
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => Q a)]
  simp [hQsum]

/-- Number of `n`-types is at most `(n + 1)^|α|`. -/
lemma card_types_le {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    (Finset.univ.image (empDist (α := α) (n := n))).card ≤ (n + 1) ^ Fintype.card α := by
  let S := Finset.univ.image (empCountVec (α := α) (n := n))
  have h1 : (Finset.univ.image (empDist (α := α) (n := n))).card ≤ S.card := by
    refine Finset.card_le_card_of_surjOn (fun c a => ((c a).val : ℝ) / (n : ℝ)) ?_
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨x, _, rfl⟩
    exact ⟨empCountVec x, Finset.mem_image_of_mem _ (Finset.mem_univ x), rfl⟩
  calc (Finset.univ.image (empDist (α := α) (n := n))).card
      ≤ S.card := h1
    _ ≤ Fintype.card (α → Fin (n + 1)) := Finset.card_le_univ S
    _ = (n + 1) ^ Fintype.card α := by simp [Fintype.card_fun, Fintype.card_fin]

/-- Exact probability of a sequence `x ∈ T(P)` under `Q^n`. -/
lemma prodLaw_eq_exp_kl_ent {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    {P Q : α → ℝ} {x : Fin n → α} (hx : x ∈ typeClass n P)
    (hQnn : ∀ a, 0 ≤ Q a) (hac : ∀ a, 0 < P a → 0 < Q a) :
    prodLaw Q x = Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPeq : ∀ a, P a = (symCount x a : ℝ) / (n : ℝ) := fun a => by
    classical
    exact ((Finset.mem_filter.mp hx).2 a).symm
  have hprod_grp : prodLaw Q x = ∏ a : α, Q a ^ symCount x a := by
    unfold prodLaw symCount
    calc ∏ i : Fin n, Q (x i)
        = ∏ a : α, ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = a), Q (x i) := by
            rw [← Finset.prod_biUnion]
            · refine Finset.prod_congr ?_ (fun _ _ => rfl)
              ext i; simp
            · intro a₁ _ a₂ _ hne
              exact Finset.disjoint_left.mpr fun i h₁ h₂ =>
                hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      _ = ∏ a : α, Q a ^ (Finset.univ.filter fun i : Fin n => x i = a).card := by
            refine Finset.prod_congr rfl fun a _ => ?_
            have hcg : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = a), Q (x i) =
                ∏ _i ∈ Finset.univ.filter (fun i : Fin n => x i = a), Q a :=
              Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            rw [hcg, Finset.prod_const]
  rw [hprod_grp]
  have hterm : ∀ a : α, Q a ^ symCount x a = Real.exp ((n : ℝ) * P a * Real.log (Q a)) := by
    intro a
    by_cases hc : symCount x a = 0
    · rw [hPeq a, hc]; simp
    · have hPpos : 0 < P a := by rw [hPeq a]; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) hn_pos
      have hQpos : 0 < Q a := hac a hPpos
      have hnc : (n : ℝ) * P a = (symCount x a : ℝ) := by rw [hPeq a]; field_simp [ne_of_gt hn_pos]
      rw [hnc, mul_comm, Real.exp_mul, Real.exp_log hQpos, Real.rpow_natCast]
  simp_rw [hterm, ← Real.exp_sum]
  congr 1
  unfold klDivA shannonEnt
  have hlog : ∀ a : α,
      -(n : ℝ) * (P a * Real.log (P a / Q a)) + (n : ℝ) * (P a * Real.log (P a)) =
        (n : ℝ) * P a * Real.log (Q a) := by
    intro a
    by_cases hP0 : P a = 0
    · rw [hP0]; simp
    · have hPpos : 0 < P a := by
        rw [hPeq a] at hP0 ⊢
        have hc : symCount x a ≠ 0 := fun h => hP0 (by simp [h])
        exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) hn_pos
      have hQpos : 0 < Q a := hac a hPpos
      rw [Real.log_div (ne_of_gt hPpos) (ne_of_gt hQpos)]; ring
  calc ∑ a : α, (n : ℝ) * P a * Real.log (Q a)
      = ∑ a : α, (-(n : ℝ) * (P a * Real.log (P a / Q a)) + (n : ℝ) * (P a * Real.log (P a))) :=
          Finset.sum_congr rfl fun a _ => (hlog a).symm
    _ = -(n : ℝ) * (∑ a : α, P a * Real.log (P a / Q a) + -∑ a : α, P a * Real.log (P a)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Elementary `ℕ` inequality powering the zero-Stirling Method-of-Types counting lower bound:
`c! * c^{c'} ≤ c'! * c^c` for ALL `c, c' : ℕ`. -/
lemma nat_fact_mul_pow_le (c c' : ℕ) :
    Nat.factorial c * c ^ c' ≤ Nat.factorial c' * c ^ c := by
  by_cases h : c ≤ c'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show c + (k + 1) = (c + k) + 1 by omega, pow_succ, Nat.factorial_succ]
      calc Nat.factorial c * (c ^ (c + k) * c)
          = (Nat.factorial c * c ^ (c + k)) * c := by ring
        _ ≤ (Nat.factorial (c + k) * c ^ c) * (c + k + 1) :=
            Nat.mul_le_mul ih (by omega)
        _ = (c + k + 1) * Nat.factorial (c + k) * c ^ c := by ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show c' ≤ c by omega)
    rw [hk]
    have hgen : ∀ s : ℕ, Nat.factorial (c' + s) ≤ Nat.factorial c' * (c' + s) ^ s := by
      intro s; induction s with
      | zero => simp
      | succ s ihs =>
        rw [show c' + (s + 1) = (c' + s) + 1 by omega, Nat.factorial_succ, pow_succ]
        calc (c' + s + 1) * Nat.factorial (c' + s)
            ≤ (c' + s + 1) * (Nat.factorial c' * (c' + s) ^ s) := Nat.mul_le_mul_left _ ihs
          _ ≤ (c' + s + 1) * (Nat.factorial c' * (c' + s + 1) ^ s) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) s))
          _ = Nat.factorial c' * ((c' + s + 1) ^ s * (c' + s + 1)) := by ring
    have hmul := Nat.mul_le_mul_right ((c' + k) ^ c') (hgen k)
    have hpeq : (c' + k) ^ k * (c' + k) ^ c' = (c' + k) ^ (c' + k) := by
      rw [← pow_add]; congr 1; omega
    calc Nat.factorial (c' + k) * (c' + k) ^ c'
        ≤ Nat.factorial c' * (c' + k) ^ k * (c' + k) ^ c' := hmul
      _ = Nat.factorial c' * ((c' + k) ^ k * (c' + k) ^ c') := by ring
      _ = Nat.factorial c' * (c' + k) ^ (c' + k) := by rw [hpeq]

/-- Exact multinomial cardinality identity for a type class:
`|T(P)| * ∏_a c(a)! = n!`. -/
lemma card_typeClass_mul_fact {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : α → ℕ) (hsum : ∑ a : α, c a = n) :
    (Finset.univ.filter fun x : Fin n → α => ∀ a : α, symCount x a = c a).card *
      (∏ a : α, Nat.factorial (c a)) = Nat.factorial n := by
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ
  -- Partition `Fin n` by a fixed canonical sequence `x₀` having counts `c`
  have hfib : ∃ x₀ : Fin n → α, ∀ a : α, symCount x₀ a = c a := by
    let l : List α := (Finset.univ.toList).flatMap (fun a => List.replicate (c a) a)
    have hlen : l.length = n := by
      simp only [l, List.length_flatMap, List.length_replicate]
      rw [← List.sum_toFinset c (Finset.nodup_toList _)]
      simp [hsum]
    let x₀ : Fin n → α := fun i => l.get (i.cast hlen.symm)
    refine ⟨x₀, fun a => ?_⟩
    unfold symCount
    have hcnt : (Finset.univ.filter fun i : Fin n => x₀ i = a).card = l.count a := by
      rw [List.count_eq_length_filter]
      have h1 : l.length = n := hlen
      calc (Finset.univ.filter fun i : Fin n => x₀ i = a).card
          = (Finset.univ.filter fun j : Fin l.length => l.get j = a).card := by
              refine Finset.card_bij (fun i _ => i.cast hlen.symm) ?_ ?_ ?_
              · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
              · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro j hj; exact ⟨j.cast hlen, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simpa [x₀] using (Finset.mem_filter.mp hj).2⟩, by ext; simp⟩
        _ = (l.filter (· == a)).length := by
              rw [← Finset.card_map (Function.Embedding.refl _)]
              simp only [Finset.map_refl]
              have hlist : ∀ (xs : List α),
                  (Finset.univ.filter fun j : Fin xs.length => xs.get j = a).card =
                    (xs.filter (· == a)).length := by
                intro xs
                induction xs with
                | nil => simp
                | cons b bs ihs =>
                  rw [List.filter_cons]
                  have hsplit : (Finset.univ.filter fun j : Fin (b :: bs).length => (b :: bs).get j = a).card =
                      (if b = a then 1 else 0) +
                        (Finset.univ.filter fun j : Fin bs.length => bs.get j = a).card := by
                    have huniv : (Finset.univ : Finset (Fin (bs.length + 1))) =
                        insert 0 (Finset.univ.image Fin.succ) := by
                      ext j; refine Fin.cases ?_ ?_ j <;> simp
                    have h0n : (0 : Fin (bs.length + 1)) ∉ Finset.univ.image Fin.succ := by simp
                    change (Finset.univ.filter fun j : Fin (bs.length + 1) => (b :: bs).get j = a).card = _
                    rw [huniv, Finset.filter_insert, Finset.filter_image]
                    by_cases hba : b = a
                    · rw [if_pos (by simpa using hba), Finset.card_insert_of_notMem (by
                        intro hm
                        have hm' : (0 : Fin (bs.length + 1)) ∈ Finset.univ.image Fin.succ := by
                          rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
                          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
                        exact h0n hm'),
                        Finset.card_image_of_injective _ (Fin.succ_injective _)]
                      simp [hba, add_comm]
                    · rw [if_neg (by simpa using hba),
                        Finset.card_image_of_injective _ (Fin.succ_injective _)]
                      simp [hba]
                  rw [hsplit, ihs]
                  by_cases hba : b = a <;> simp [hba, add_comm]
              exact hlist l
    rw [hcnt]
    simp only [l, List.count_flatMap, List.count_replicate]
    have hnd : (Finset.univ : Finset α).toList.Nodup := Finset.nodup_toList _
    have hmap2 : ((Finset.univ.toList).map (List.count a ∘ fun x => List.replicate (c x) x)) =
        (Finset.univ.toList).map (fun x => if x == a then c x else 0) :=
      List.map_congr_left fun x _ => by simp [List.count_replicate]
    rw [hmap2, ← List.sum_toFinset _ hnd, Finset.toList_toFinset]
    simp
  obtain ⟨x₀, hx₀⟩ := hfib
  let T := Finset.univ.filter fun x : Fin n → α => ∀ a : α, symCount x a = c a
  let act : Equiv.Perm (Fin n) → (Fin n → α) := fun σ => x₀ ∘ σ
  have hmem : ∀ σ : Equiv.Perm (Fin n), act σ ∈ T := by
    intro σ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
    rw [← hx₀ a]; unfold symCount
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj; exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [act] using (Finset.mem_filter.mp hj).2⟩, by simp⟩
  have hfib_card : ∀ x ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => act σ = x).card =
      ∏ a : α, Nat.factorial (c a) := by
    intro x hx
    have hxc : ∀ a : α, symCount x a = c a := (Finset.mem_filter.mp hx).2
    -- For each `a`, build an equivalence `e_a : {i | x i = a} ≃ {j | x₀ j = a}`
    have hcard_eq : ∀ a : α, Fintype.card {i : Fin n // x i = a} =
        Fintype.card {j : Fin n // x₀ j = a} := by
      intro a
      simp only [Fintype.card_subtype]
      change symCount x a = symCount x₀ a
      rw [hxc a, hx₀ a]
    let eBase : ∀ a : α, {i : Fin n // x i = a} ≃ {j : Fin n // x₀ j = a} :=
      fun a => Fintype.equivOfCardEq (hcard_eq a)
    -- Bijection between `{σ | x₀ ∘ σ = x}` and `∀ a, Equiv.Perm {i // x i = a}`
    have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => act σ = x).card =
        Fintype.card (∀ a : α, Equiv.Perm {i : Fin n // x i = a}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun σ hσ a =>
          { toFun := fun i => (eBase a).symm ⟨σ i.val, by
              have := congrFun (Finset.mem_filter.mp hσ).2 i.val
              simpa [act, i.property] using this⟩
            invFun := fun i => ⟨σ.symm ((eBase a i).val), by
              have := congrFun (Finset.mem_filter.mp hσ).2 (σ.symm (eBase a i).val)
              simp only [act, Function.comp_apply, Equiv.apply_symm_apply] at this
              rw [← this]; exact (eBase a i).property⟩
            left_inv := fun i => by ext; simp
            right_inv := fun i => by ext; simp }) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        ext i
        have h := congrArg (fun f => (eBase (x i) (f (x i) ⟨i, rfl⟩)).val) heq
        simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h
        exact congrArg Fin.val h
      · intro τ _
        let f : Fin n → Fin n := fun i => (eBase (x i) (τ (x i) ⟨i, rfl⟩)).val
        have hfinj : Function.Injective f := by
          intro i₁ i₂ h
          have hxa : x i₁ = x i₂ := by
            have h1 := (eBase (x i₁) (τ (x i₁) ⟨i₁, rfl⟩)).property
            have h2 := (eBase (x i₂) (τ (x i₂) ⟨i₂, rfl⟩)).property
            rw [← h1, show (eBase (x i₁) (τ (x i₁) ⟨i₁, rfl⟩)).val = f i₁ from rfl, h, h2]
          have haux : ∀ (a : α) (j₁ j₂ : Fin n) (hj₁ : x j₁ = a) (hj₂ : x j₂ = a),
              (eBase a (τ a ⟨j₁, hj₁⟩)).val = (eBase a (τ a ⟨j₂, hj₂⟩)).val → j₁ = j₂ := by
            intro a j₁ j₂ hj₁ hj₂ heq'
            exact congrArg Subtype.val ((τ a).injective ((eBase a).injective (Subtype.ext heq')))
          exact haux (x i₁) i₁ i₂ rfl hxa.symm (by
            have : ∀ (a₁ a₂ : α) (ha : a₁ = a₂) (hj₂ : x i₂ = a₂),
                (eBase a₂ (τ a₂ ⟨i₂, hj₂⟩)).val = (eBase a₁ (τ a₁ ⟨i₂, ha ▸ hj₂⟩)).val := by
              intro a₁ a₂ ha hj₂; subst ha; rfl
            rw [← this (x i₁) (x i₂) hxa rfl]; exact h)
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext i; exact (eBase (x i) (τ (x i) ⟨i, rfl⟩)).property
        · funext a; ext i
          rcases i with ⟨iv, hiv⟩
          have hgen : ∀ (b : α) (hb : b = a) (h' : x iv = b),
              ((eBase a).symm ⟨(eBase b (τ b ⟨iv, h'⟩)).val, by
                rw [← hb]; exact (eBase b (τ b ⟨iv, h'⟩)).property⟩).val =
              (τ a ⟨iv, hb ▸ h'⟩).val := by
            intro b hb h'; subst hb; simp
          exact congrArg Fin.val (hgen (x iv) hiv rfl)
    rw [hbij, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    change Nat.factorial (symCount x a) = Nat.factorial (c a)
    rw [hxc a]
  calc T.card * ∏ a : α, Nat.factorial (c a)
      = ∑ x ∈ T, ∏ a : α, Nat.factorial (c a) := by simp [nsmul_eq_mul]
    _ = ∑ x ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => act σ = x).card :=
          Finset.sum_congr rfl fun x hx => (hfib_card x hx).symm
    _ = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
          rw [← Finset.card_biUnion]
          · refine congrArg Finset.card ?_
            ext σ; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]
            exact ⟨act σ, hmem σ, rfl⟩
          · intro x₁ _ x₂ _ hne
            exact Finset.disjoint_left.mpr fun σ h₁ h₂ =>
              hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    _ = Nat.factorial n := by simp [Fintype.card_perm]

/-- `P` is the maximizer of `P^n(T(P'))` over all `n`-types `P'`. -/
lemma eventProb_typeClass_le_self {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    {P P' : α → ℝ} (hP : IsType n P) (hP' : IsType n P') :
    eventProb P (typeClass n P') ≤ eventProb P (typeClass n P) := by
  classical
  rcases hP with ⟨x, hx⟩
  rcases hP' with ⟨x', hx'⟩
  let c := symCount x
  let c' := symCount x'
  have hPeq : ∀ a, P a = (c a : ℝ) / (n : ℝ) := fun a => ((Finset.mem_filter.mp hx).2 a).symm
  have hP'eq : ∀ a, P' a = (c' a : ℝ) / (n : ℝ) := fun a => ((Finset.mem_filter.mp hx').2 a).symm
  have hPnn : ∀ a, 0 ≤ P a := fun a => by rw [hPeq a]; positivity
  have hcsum : ∑ a : α, c a = n := sum_symCount x
  have hc'sum : ∑ a : α, c' a = n := sum_symCount x'
  have hTeq : ∀ (Q : α → ℝ) (d : α → ℕ), (∀ a, Q a = (d a : ℝ) / (n : ℝ)) →
      typeClass n Q = Finset.univ.filter (fun y : Fin n → α => ∀ a, symCount y a = d a) := by
    intro Q d hQd; ext y
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and, empDist, hQd]
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    constructor <;> intro h a
    · have ha := h a; rw [div_eq_div_iff hnpos hnpos] at ha
      exact_mod_cast (mul_right_cancel₀ hnpos ha)
    · rw [h a]
  have hev : ∀ (Q : α → ℝ) (d : α → ℕ), (∀ a, Q a = (d a : ℝ) / (n : ℝ)) →
      eventProb P (typeClass n Q) =
        ((typeClass n Q).card : ℝ) * ∏ a : α, P a ^ d a := by
    intro Q d hQd
    unfold eventProb
    have hterm : ∀ y ∈ typeClass n Q, prodLaw P y = ∏ a : α, P a ^ d a := by
      intro y hy
      rw [hTeq Q d hQd] at hy
      have hyc := (Finset.mem_filter.mp hy).2
      unfold prodLaw
      calc ∏ i : Fin n, P (y i)
          = ∏ a : α, ∏ i ∈ Finset.univ.filter (fun i : Fin n => y i = a), P (y i) := by
              rw [← Finset.prod_biUnion]
              · refine Finset.prod_congr ?_ (fun _ _ => rfl); ext i; simp
              · intro a₁ _ a₂ _ hne; exact Finset.disjoint_left.mpr fun i h₁ h₂ =>
                  hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
        _ = ∏ a : α, P a ^ symCount y a := by
              refine Finset.prod_congr rfl fun a _ => ?_
              have hcg : ∏ i ∈ Finset.univ.filter (fun i : Fin n => y i = a), P (y i) =
                  ∏ _i ∈ Finset.univ.filter (fun i : Fin n => y i = a), P a :=
                Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
              rw [hcg, Finset.prod_const]; rfl
        _ = ∏ a : α, P a ^ d a := Finset.prod_congr rfl fun a _ => by rw [hyc a]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hev P' c' hP'eq, hev P c hPeq]
  have hfact_pos : (0 : ℝ) < (∏ a : α, (Nat.factorial (c a) : ℝ)) * (∏ a : α, (Nat.factorial (c' a) : ℝ)) :=
    mul_pos (Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hnat_ineq : ∏ a : α, (Nat.factorial (c a) * (c a) ^ (c' a)) ≤
      ∏ a : α, (Nat.factorial (c' a) * (c a) ^ (c a)) :=
    Finset.prod_le_prod' fun a _ => nat_fact_mul_pow_le (c a) (c' a)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hnat_ineq
  have hmul1 : ((typeClass n P').card : ℝ) * (∏ a : α, (Nat.factorial (c' a) : ℝ)) =
      (Nat.factorial n : ℝ) := by
    rw [hTeq P' c' hP'eq]; exact_mod_cast card_typeClass_mul_fact c' hc'sum
  have hmul2 : ((typeClass n P).card : ℝ) * (∏ a : α, (Nat.factorial (c a) : ℝ)) =
      (Nat.factorial n : ℝ) := by
    rw [hTeq P c hPeq]; exact_mod_cast card_typeClass_mul_fact c hcsum
  have hprodP : ∀ d : α → ℕ, ∑ a : α, d a = n →
      (∏ a : α, P a ^ d a) * (n : ℝ) ^ n = ∏ a : α, (c a : ℝ) ^ d a := by
    intro d hd
    have hpow : (n : ℝ) ^ n = ∏ a : α, (n : ℝ) ^ d a := by rw [Finset.prod_pow_eq_pow_sum, hd]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hPeq a, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))]
  have hden_pos : 0 < (n : ℝ) ^ n * (∏ a : α, (Nat.factorial (c a) : ℝ)) *
      (∏ a : α, (Nat.factorial (c' a) : ℝ)) := by positivity
  refine le_of_mul_le_mul_right ?_ hden_pos
  have hreal : (∏ a : α, (Nat.factorial (c a) : ℝ)) * (∏ a : α, (c a : ℝ) ^ c' a) ≤
      (∏ a : α, (Nat.factorial (c' a) : ℝ)) * (∏ a : α, (c a : ℝ) ^ c a) := by
    exact_mod_cast hnat_ineq
  have hL : ((typeClass n P').card : ℝ) * (∏ a : α, P a ^ c' a) *
      ((n : ℝ) ^ n * (∏ a : α, (Nat.factorial (c a) : ℝ)) * (∏ a : α, (Nat.factorial (c' a) : ℝ))) =
      (Nat.factorial n : ℝ) * ((∏ a : α, (Nat.factorial (c a) : ℝ)) * (∏ a : α, (c a : ℝ) ^ c' a)) := by
    calc _ = (((typeClass n P').card : ℝ) * (∏ a : α, (Nat.factorial (c' a) : ℝ))) *
          ((∏ a : α, (Nat.factorial (c a) : ℝ)) * ((∏ a : α, P a ^ c' a) * (n : ℝ) ^ n)) := by ring
      _ = _ := by rw [hmul1, hprodP c' hc'sum]
  have hR : ((typeClass n P).card : ℝ) * (∏ a : α, P a ^ c a) *
      ((n : ℝ) ^ n * (∏ a : α, (Nat.factorial (c a) : ℝ)) * (∏ a : α, (Nat.factorial (c' a) : ℝ))) =
      (Nat.factorial n : ℝ) * ((∏ a : α, (Nat.factorial (c' a) : ℝ)) * (∏ a : α, (c a : ℝ) ^ c a)) := by
    calc _ = (((typeClass n P).card : ℝ) * (∏ a : α, (Nat.factorial (c a) : ℝ))) *
          ((∏ a : α, (Nat.factorial (c' a) : ℝ)) * ((∏ a : α, P a ^ c a) * (n : ℝ) ^ n)) := by ring
      _ = _ := by rw [hmul2, hprodP c hcsum]
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)

/-- Elementary boundary-safe `I`-projection Pythagorean Theorem:
if `P*` minimizes `D(· ‖ Q)` on a convex set `Γ ⊆ Δ(α)` and `Q > 0`, then:
(a) `P* a = 0 → P a = 0` for all `P ∈ Γ`, and
(b) `D(P ‖ Q) ≥ D(P ‖ P*) + D(P* ‖ Q)`. -/
lemma i_projection_pythagorean {α : Type*} [Fintype α] [DecidableEq α]
    {Γ : Set (α → ℝ)} {Q Pstar P : α → ℝ}
    (hQpos : ∀ a, 0 < Q a)
    (hΓconv : Convex ℝ Γ)
    (hPstar_mem : Pstar ∈ Γ) (hP_mem : P ∈ Γ)
    (hPstar_nn : ∀ a, 0 ≤ Pstar a) (hPstar_sum : ∑ a : α, Pstar a = 1)
    (hP_nn : ∀ a, 0 ≤ P a) (hP_sum : ∑ a : α, P a = 1)
    (hmin : ∀ R ∈ Γ, klDivA Pstar Q ≤ klDivA R Q) :
    (∀ a, Pstar a = 0 → P a = 0) ∧
    klDivA P Pstar + klDivA Pstar Q ≤ klDivA P Q := by
  let Spos : Finset α := Finset.univ.filter fun a => 0 < Pstar a
  let Szero : Finset α := Finset.univ.filter fun a => Pstar a = 0
  have hdisj : Disjoint Spos Szero := Finset.disjoint_left.mpr fun a h₁ h₂ =>
    ne_of_gt (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hunion : Spos ∪ Szero = Finset.univ := by
    ext a; simp only [Spos, Szero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_or_eq_of_le (hPstar_nn a) with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  -- Fundamental upper bound for any `t ∈ (0, 1)` via `Real.log_le_sub_one_of_pos`:
  let A : ℝ := ∑ a ∈ Spos, (P a - Pstar a) * Real.log (Pstar a / Q a)
  let C1 : ℝ := ∑ a ∈ Spos, (P a - Pstar a) ^ 2 / Pstar a
  let B : ℝ := ∑ a ∈ Szero, P a * Real.log (P a / Q a)
  let W : ℝ := ∑ a ∈ Szero, P a
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun a ha => div_nonneg (sq_nonneg _) (le_of_lt (Finset.mem_filter.mp ha).2)
  have hkey : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ A + t * C1 + B + W * (Real.log t - 1) := by
    intro t ht0 ht1
    let Pt : α → ℝ := fun a => (1 - t) * Pstar a + t * P a
    have hPt_mem : Pt ∈ Γ := hΓconv hPstar_mem hP_mem (by linarith) (le_of_lt ht0) (by ring)
    have hdiff : 0 ≤ klDivA Pt Q - klDivA Pstar Q := sub_nonneg.mpr (hmin Pt hPt_mem)
    have hdecomp : klDivA Pt Q - klDivA Pstar Q =
        (∑ a ∈ Spos, (Pt a * Real.log (Pt a / Q a) - Pstar a * Real.log (Pstar a / Q a))) +
        (∑ a ∈ Szero, Pt a * Real.log (Pt a / Q a)) := by
      unfold klDivA
      rw [← Finset.sum_sub_distrib, ← hunion, Finset.sum_union hdisj]
      congr 1; refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]; simp
    have hpos_le : ∑ a ∈ Spos, (Pt a * Real.log (Pt a / Q a) - Pstar a * Real.log (Pstar a / Q a)) ≤
        t * A + t ^ 2 * C1 - t * W := by
      have hterm : ∀ a ∈ Spos,
          Pt a * Real.log (Pt a / Q a) - Pstar a * Real.log (Pstar a / Q a) ≤
            t * ((P a - Pstar a) * Real.log (Pstar a / Q a)) +
            t ^ 2 * ((P a - Pstar a) ^ 2 / Pstar a) +
            t * (P a - Pstar a) := by
        intro a ha
        have hps : 0 < Pstar a := (Finset.mem_filter.mp ha).2
        have hpt : 0 < Pt a := by
          dsimp [Pt]; nlinarith [hP_nn a]
        have hq : 0 < Q a := hQpos a
        have hsplit : Real.log (Pt a / Q a) = Real.log (Pstar a / Q a) + Real.log (Pt a / Pstar a) := by
          rw [← Real.log_mul (ne_of_gt (div_pos hps hq)) (ne_of_gt (div_pos hpt hps))]
          congr 1; field_simp [ne_of_gt hps, ne_of_gt hq]
        have hlog_le : Real.log (Pt a / Pstar a) ≤ Pt a / Pstar a - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpt hps)
        have hpt_sub : Pt a - Pstar a = t * (P a - Pstar a) := by dsimp [Pt]; ring
        calc Pt a * Real.log (Pt a / Q a) - Pstar a * Real.log (Pstar a / Q a)
            = (Pt a - Pstar a) * Real.log (Pstar a / Q a) + Pt a * Real.log (Pt a / Pstar a) := by
                rw [hsplit]; ring
          _ ≤ (Pt a - Pstar a) * Real.log (Pstar a / Q a) + Pt a * (Pt a / Pstar a - 1) := by
                linarith [mul_le_mul_of_nonneg_left hlog_le (le_of_lt hpt)]
          _ = t * ((P a - Pstar a) * Real.log (Pstar a / Q a)) +
                t ^ 2 * ((P a - Pstar a) ^ 2 / Pstar a) + t * (P a - Pstar a) := by
                have halg : Pt a * (Pt a / Pstar a - 1) =
                    (Pt a - Pstar a) ^ 2 / Pstar a + (Pt a - Pstar a) := by
                  field_simp [ne_of_gt hps]; ring
                rw [halg, hpt_sub]; field_simp [ne_of_gt hps]; ring
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_le
      have hSW : ∑ a ∈ Spos, (P a - Pstar a) = -W := by
        have htot : ∑ a ∈ Spos, (P a - Pstar a) + ∑ a ∈ Szero, (P a - Pstar a) = 0 := by
          rw [← Finset.sum_union hdisj, hunion, Finset.sum_sub_distrib, hP_sum, hPstar_sum, sub_self]
        have hz : ∑ a ∈ Szero, (P a - Pstar a) = W :=
          Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2, sub_zero]
        linarith
      rw [hSW] at hsum_le
      linarith
    have hzero_eq : ∑ a ∈ Szero, Pt a * Real.log (Pt a / Q a) = t * (B + W * Real.log t) := by
      calc ∑ a ∈ Szero, Pt a * Real.log (Pt a / Q a)
          = ∑ a ∈ Szero, t * (P a * Real.log (P a / Q a) + P a * Real.log t) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have hps0 : Pstar a = 0 := (Finset.mem_filter.mp ha).2
              dsimp [Pt]; rw [hps0, mul_zero, zero_add]
              by_cases hpa : P a = 0
              · rw [hpa]; simp
              · have hpapos : 0 < P a := lt_of_le_of_ne (hP_nn a) (Ne.symm hpa)
                rw [show t * P a / Q a = t * (P a / Q a) by ring,
                  Real.log_mul (ne_of_gt ht0) (ne_of_gt (div_pos hpapos (hQpos a)))]
                ring
        _ = t * (B + W * Real.log t) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hdecomp] at hdiff
    have hdiv : 0 ≤ t * (A + t * C1 + B + W * (Real.log t - 1)) := by linarith
    exact nonneg_of_mul_nonneg_right hdiv ht0
  -- (a) Boundary support inclusion: `Pstar a = 0 → P a = 0`
  have hsupp : ∀ a, Pstar a = 0 → P a = 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨a₀, ha₀z, ha₀ne⟩
    have ha₀pos : 0 < P a₀ := lt_of_le_of_ne (hP_nn a₀) (Ne.symm ha₀ne)
    have hWpos : 0 < W := lt_of_lt_of_le ha₀pos
      (Finset.single_le_sum (fun a _ => hP_nn a) (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀z⟩))
    let M : ℝ := max 1 ((|A| + C1 + |B| + 1) / W + 1)
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let t : ℝ := Real.exp (-M)
    have ht0 : 0 < t := Real.exp_pos _
    have ht1 : t < 1 := by rw [show (1 : ℝ) = Real.exp 0 by simp]; exact Real.exp_lt_exp.mpr (by linarith)
    have hlogt : Real.log t = -M := Real.log_exp _
    have hineq := hkey t ht0 ht1
    rw [hlogt] at hineq
    have hMW : |A| + C1 + |B| + 1 ≤ M * W := by
      have h1 : (|A| + C1 + |B| + 1) / W ≤ M := by linarith [le_max_right (1 : ℝ) ((|A| + C1 + |B| + 1) / W + 1)]
      exact (div_le_iff₀ hWpos).mp h1
    have hA_le : A ≤ |A| := le_abs_self A
    have hB_le : B ≤ |B| := le_abs_self B
    have htC : t * C1 ≤ C1 := by nlinarith
    nlinarith
  -- (b) Since `W = 0` and `B = 0`, letting `t → 0+` gives `0 ≤ A = D(P ‖ Q) - D(P* ‖ Q) - D(P ‖ P*)`
  have hW0 : W = 0 := Finset.sum_eq_zero fun a ha => hsupp a (Finset.mem_filter.mp ha).2
  have hB0 : B = 0 := Finset.sum_eq_zero fun a ha => by rw [hsupp a (Finset.mem_filter.mp ha).2, zero_mul]
  have hAnn : 0 ≤ A := by
    by_contra hneg
    push_neg at hneg
    let t : ℝ := min (1 / 2) ((-A) / (2 * (C1 + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hineq := hkey t ht0 ht1
    rw [hW0, hB0] at hineq
    have htC : t * C1 < -A := by
      have hle : t ≤ (-A) / (2 * (C1 + 1)) := min_le_right _ _
      have : t * (2 * (C1 + 1)) ≤ -A := (le_div_iff₀ (by linarith)).mp hle
      nlinarith
    linarith
  refine ⟨hsupp, ?_⟩
  have hAeq : A = klDivA P Q - klDivA Pstar Q - klDivA P Pstar := by
    unfold klDivA
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← hunion, Finset.sum_union hdisj]
    have hzero_rhs : ∑ a ∈ Szero, (P a * Real.log (P a / Q a) - Pstar a * Real.log (Pstar a / Q a) -
        P a * Real.log (P a / Pstar a)) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [(Finset.mem_filter.mp ha).2, hsupp a (Finset.mem_filter.mp ha).2]; simp
    rw [hzero_rhs, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hps : 0 < Pstar a := (Finset.mem_filter.mp ha).2
    by_cases hpa : P a = 0
    · rw [hpa]; simp
    · have hpapos : 0 < P a := lt_of_le_of_ne (hP_nn a) (Ne.symm hpa)
      rw [Real.log_div (ne_of_gt hpapos) (ne_of_gt (hQpos a)),
        Real.log_div (ne_of_gt hps) (ne_of_gt (hQpos a)),
        Real.log_div (ne_of_gt hpapos) (ne_of_gt hps)]
      ring
  linarith

/-- Pinsker's inequality on arbitrary finite alphabet `α` (reusing **`D40.finite_pinsker`**!). -/
lemma finite_pinsker_alpha {α : Type*} [Fintype α] [DecidableEq α]
    {P Pstar : α → ℝ} (hP_nn : ∀ a, 0 ≤ P a) (hP_sum : ∑ a : α, P a = 1)
    (hPs_nn : ∀ a, 0 ≤ Pstar a) (hPs_sum : ∑ a : α, Pstar a = 1)
    (hsupp : ∀ a, Pstar a = 0 → P a = 0) :
    2 * (tvDistA P Pstar) ^ 2 ≤ klDivA P Pstar := by
  let S : Finset α := Finset.univ.filter fun a => 0 < Pstar a
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let a : Fin S.card → ℝ := fun i => P (e i).val
  let b : Fin S.card → ℝ := fun i => Pstar (e i).val
  have hsumS : ∀ f : α → ℝ, (∀ x, Pstar x = 0 → f x = 0) → ∑ x ∈ S, f x = ∑ x : α, f x := by
    intro f hf; refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have : Pstar x = 0 := le_antisymm (le_of_not_gt fun hp => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (hPs_nn x)
    exact hf x this
  have haS : D40.IsSimplex a := ⟨fun i => hP_nn _, by
    calc ∑ i : Fin S.card, P (e i).val = ∑ x : S, P x.val := Equiv.sum_comp e (fun x : S => P x.val)
      _ = ∑ x ∈ S, P x := Finset.sum_coe_sort S P
      _ = ∑ x : α, P x := hsumS P hsupp
      _ = 1 := hP_sum⟩
  have hbS : D40.IsPosSimplex b := ⟨fun i => (Finset.mem_filter.mp (e i).property).2, by
    calc ∑ i : Fin S.card, Pstar (e i).val = ∑ x : S, Pstar x.val := Equiv.sum_comp e (fun x : S => Pstar x.val)
      _ = ∑ x ∈ S, Pstar x := Finset.sum_coe_sort S Pstar
      _ = ∑ x : α, Pstar x := hsumS Pstar (fun _ h => h)
      _ = 1 := hPs_sum⟩
  have hpin := D40.finite_pinsker haS hbS
  have hl1 : D40.l1Dist a b = 2 * tvDistA P Pstar := by
    unfold D40.l1Dist tvDistA
    have : ∑ i : Fin S.card, |P (e i).val - Pstar (e i).val| = ∑ x : α, |P x - Pstar x| := by
      calc ∑ i : Fin S.card, |P (e i).val - Pstar (e i).val|
          = ∑ x : S, |P x.val - Pstar x.val| := Equiv.sum_comp e (fun x : S => |P x.val - Pstar x.val|)
        _ = ∑ x ∈ S, |P x - Pstar x| := Finset.sum_coe_sort S (fun x => |P x - Pstar x|)
        _ = ∑ x : α, |P x - Pstar x| := hsumS _ (fun x h => by rw [h, hsupp x h]; simp)
    rw [this]; ring
  have hkl : D40.klDiv a b = klDivA P Pstar := by
    unfold D40.klDiv klDivA
    calc ∑ i : Fin S.card, (if a i = 0 then 0 else a i * Real.log (a i / b i))
        = ∑ i : Fin S.card, P (e i).val * Real.log (P (e i).val / Pstar (e i).val) :=
            Finset.sum_congr rfl fun i _ => by dsimp [a, b]; split_ifs with h <;> simp [h]
      _ = ∑ x : S, P x.val * Real.log (P x.val / Pstar x.val) :=
            Equiv.sum_comp e (fun x : S => P x.val * Real.log (P x.val / Pstar x.val))
      _ = ∑ x ∈ S, P x * Real.log (P x / Pstar x) :=
            Finset.sum_coe_sort S (fun x => P x * Real.log (P x / Pstar x))
      _ = ∑ x : α, P x * Real.log (P x / Pstar x) :=
            hsumS _ (fun x h => by rw [hsupp x h, zero_mul])
  rw [hl1, hkl] at hpin; linarith

/-- **Theorem 2 (`method_of_types_sanov_and_gibbs_conditioning`)** (`M57 × D40`):
    Exact Csiszár–Körner polynomial type-counting sandwich, exact type probability sandwich,
    non-asymptotic Sanov's Theorem upper/lower bounds, boundary-safe `I`-projection Pythagorean
    Theorem, and exponential Gibbs Conditioning concentration around `P*`. -/
theorem method_of_types_sanov_and_gibbs_conditioning {α : Type*} [Fintype α] [DecidableEq α] :
    -- (1) Number of n-types ≤ (n + 1)^|α|
    (∀ n : ℕ, (Finset.univ.image (empDist (α := α) (n := n))).card ≤ (n + 1) ^ Fintype.card α) ∧
    -- (2) Exact sequence probability & type-class counting/probability sandwiches (zero Stirling!)
    (∀ n : ℕ, 1 ≤ n → ∀ (P Q : α → ℝ), IsType n P →
      (∀ a, 0 ≤ Q a) → (∀ a, 0 < P a → 0 < Q a) →
      eventProb Q (typeClass n P) =
        ((typeClass n P).card : ℝ) * Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P)) ∧
      ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp ((n : ℝ) * shannonEnt P) ≤
        ((typeClass n P).card : ℝ) ∧
      ((typeClass n P).card : ℝ) ≤ Real.exp ((n : ℝ) * shannonEnt P) ∧
      ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P Q) ≤
        eventProb Q (typeClass n P) ∧
      eventProb Q (typeClass n P) ≤ Real.exp (-(n : ℝ) * klDivA P Q)) ∧
    -- (3) Non-asymptotic Sanov's Theorem (upper & lower bounds for arbitrary type set Γ)
    (∀ n : ℕ, 1 ≤ n → ∀ (Q : α → ℝ) (Γ : Set (α → ℝ)) [DecidablePred (· ∈ Γ)] (dStar : ℝ),
      (∀ a, 0 ≤ Q a) → ∑ a : α, Q a = 1 →
      (∀ P ∈ Γ, IsType n P → (∀ a, 0 < P a → 0 < Q a) → dStar ≤ klDivA P Q) →
      eventProb Q (Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ) ≤
        (n + 1 : ℝ) ^ Fintype.card α * Real.exp (-(n : ℝ) * dStar)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (P Q : α → ℝ) (Γ : Set (α → ℝ)) [DecidablePred (· ∈ Γ)],
      (∀ a, 0 ≤ Q a) → IsType n P → P ∈ Γ → (∀ a, 0 < P a → 0 < Q a) →
      ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P Q) ≤
        eventProb Q (Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ)) ∧
    -- (4) Boundary-safe I-projection Pythagorean theorem & Gibbs Conditioning Principle (reusing D40.finite_pinsker)
    (∀ (Γ : Set (α → ℝ)) [DecidablePred (· ∈ Γ)] (Q Pstar P_n : α → ℝ) (n : ℕ) (ε δ : ℝ),
      ∀ (hn : 1 ≤ n), (∀ a, 0 < Q a) → ∑ a : α, Q a = 1 →
      Convex ℝ Γ → Pstar ∈ Γ → P_n ∈ Γ →
      (∀ a, 0 ≤ Pstar a) → ∑ a : α, Pstar a = 1 →
      (∀ R ∈ Γ, klDivA Pstar Q ≤ klDivA R Q) →
      IsType n P_n → klDivA P_n Q ≤ klDivA Pstar Q + δ → 0 ≤ ε →
      let E := Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ
      let Ebad := E.filter fun x : Fin n → α => ε ≤ tvDistA (empDist x) Pstar
      (∀ P ∈ Γ, (∀ a, 0 ≤ P a) → ∑ a : α, P a = 1 →
        (∀ a, Pstar a = 0 → P a = 0) ∧ klDivA P Pstar + klDivA Pstar Q ≤ klDivA P Q) ∧
      0 < eventProb Q E ∧
      eventProb Q Ebad / eventProb Q E ≤
        ((n + 1 : ℝ) ^ Fintype.card α) ^ 2 * Real.exp (-(n : ℝ) * (2 * ε ^ 2 - δ)) ∧
      (∀ a : α,
        |(eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a) / eventProb Q E) -
          Pstar a| ≤
          ε + ((n + 1 : ℝ) ^ Fintype.card α) ^ 2 * Real.exp (-(n : ℝ) * (2 * ε ^ 2 - δ)))) := by
  classical
  have hsand : ∀ n : ℕ, 1 ≤ n → ∀ (P Q : α → ℝ), IsType n P →
      (∀ a, 0 ≤ Q a) → (∀ a, 0 < P a → 0 < Q a) →
      eventProb Q (typeClass n P) =
        ((typeClass n P).card : ℝ) * Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P)) ∧
      ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp ((n : ℝ) * shannonEnt P) ≤
        ((typeClass n P).card : ℝ) ∧
      ((typeClass n P).card : ℝ) ≤ Real.exp ((n : ℝ) * shannonEnt P) ∧
      ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P Q) ≤
        eventProb Q (typeClass n P) ∧
      eventProb Q (typeClass n P) ≤ Real.exp (-(n : ℝ) * klDivA P Q) := by
    intro n hn P Q hP hQnn hac
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases hP with ⟨x₀, hx₀⟩
    have hPeq : ∀ a, P a = empDist x₀ a := fun a => ((Finset.mem_filter.mp hx₀).2 a).symm
    have hPnn : ∀ a, 0 ≤ P a := fun a => by rw [hPeq a]; unfold empDist; positivity
    have hPsum : ∑ a : α, P a = 1 := by
      simp_rw [hPeq]; unfold empDist; rw [← Finset.sum_div]
      have : ∑ a : α, (symCount x₀ a : ℝ) = (n : ℝ) := by exact_mod_cast sum_symCount x₀
      rw [this, div_self (ne_of_gt hn_pos)]
    have hkl0 : klDivA P P = 0 := Finset.sum_eq_zero fun a _ => by
      by_cases h : P a = 0
      · simp [h]
      · simp [div_self h]
    have hevQ : eventProb Q (typeClass n P) =
        ((typeClass n P).card : ℝ) * Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P)) := by
      unfold eventProb
      rw [Finset.sum_congr rfl fun x hx => prodLaw_eq_exp_kl_ent hn hx hQnn hac,
        Finset.sum_const, nsmul_eq_mul]
    have hevP : eventProb P (typeClass n P) =
        ((typeClass n P).card : ℝ) * Real.exp (-(n : ℝ) * shannonEnt P) := by
      unfold eventProb
      have := Finset.sum_congr rfl fun x hx => prodLaw_eq_exp_kl_ent hn hx hPnn (fun _ h => h)
      rw [this, Finset.sum_const, nsmul_eq_mul, hkl0, zero_add]
    have hcard_up : ((typeClass n P).card : ℝ) ≤ Real.exp ((n : ℝ) * shannonEnt P) := by
      have h1 : eventProb P (typeClass n P) ≤ 1 := by
        rw [← eventProb_univ (n := n) hPsum]
        exact Finset.sum_le_univ_sum_of_nonneg fun x => prodLaw_nonneg hPnn x
      rw [hevP] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos ((n : ℝ) * shannonEnt P)))
      have hcanc : Real.exp (-(n : ℝ) * shannonEnt P) * Real.exp ((n : ℝ) * shannonEnt P) = 1 := by
        rw [← Real.exp_add]; simp
      rw [mul_assoc, hcanc, mul_one, one_mul] at hmul; exact hmul
    have hcard_lo : ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp ((n : ℝ) * shannonEnt P) ≤
        ((typeClass n P).card : ℝ) := by
      let types := Finset.univ.image (empDist (α := α) (n := n))
      have hpart : (1 : ℝ) = ∑ P' ∈ types, eventProb P (typeClass n P') := by
        rw [← eventProb_univ (n := n) hPsum]; unfold eventProb
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, types,
            Finset.mem_image, typeClass, Finset.mem_filter]
          exact ⟨fun _ => ⟨empDist x, ⟨x, rfl⟩, fun _ => rfl⟩, fun _ => trivial⟩
        · intro P₁ _ P₂ _ hne
          exact Finset.disjoint_left.mpr fun x h₁ h₂ =>
            hne (funext fun a => ((Finset.mem_filter.mp h₁).2 a).symm.trans ((Finset.mem_filter.mp h₂).2 a))
      have hle : (1 : ℝ) ≤ (types.card : ℝ) * eventProb P (typeClass n P) := by
        rw [hpart]
        calc ∑ P' ∈ types, eventProb P (typeClass n P')
            ≤ ∑ _P' ∈ types, eventProb P (typeClass n P) :=
                Finset.sum_le_sum fun P' hP' => by
                  rcases Finset.mem_image.mp hP' with ⟨y, _, rfl⟩
                  exact eventProb_typeClass_le_self hn ⟨x₀, hx₀⟩
                    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
          _ = (types.card : ℝ) * eventProb P (typeClass n P) := by simp [nsmul_eq_mul]
      have htcard : (types.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α := by
        exact_mod_cast card_types_le (α := α) n
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α * eventProb P (typeClass n P) := by
        have hnn : 0 ≤ eventProb P (typeClass n P) :=
          Finset.sum_nonneg fun x _ => prodLaw_nonneg hPnn x
        nlinarith
      rw [hevP] at h1
      have hden : (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card α := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos ((n : ℝ) * shannonEnt P)))
      have hcanc : Real.exp (-(n : ℝ) * shannonEnt P) * Real.exp ((n : ℝ) * shannonEnt P) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 : Real.exp ((n : ℝ) * shannonEnt P) ≤
          (n + 1 : ℝ) ^ Fintype.card α * ((typeClass n P).card : ℝ) := by
        calc Real.exp ((n : ℝ) * shannonEnt P)
            = 1 * Real.exp ((n : ℝ) * shannonEnt P) := (one_mul _).symm
          _ ≤ (n + 1 : ℝ) ^ Fintype.card α * ((typeClass n P).card : ℝ) *
                (Real.exp (-(n : ℝ) * shannonEnt P) * Real.exp ((n : ℝ) * shannonEnt P)) := by
                linarith
          _ = _ := by rw [hcanc, mul_one]
      calc ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp ((n : ℝ) * shannonEnt P)
          ≤ ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ *
              ((n + 1 : ℝ) ^ Fintype.card α * ((typeClass n P).card : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ((typeClass n P).card : ℝ) := by field_simp [ne_of_gt hden]
    have hprob_up : eventProb Q (typeClass n P) ≤ Real.exp (-(n : ℝ) * klDivA P Q) := by
      rw [hevQ]
      calc ((typeClass n P).card : ℝ) * Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P))
          ≤ Real.exp ((n : ℝ) * shannonEnt P) *
              Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P)) :=
              mul_le_mul_of_nonneg_right hcard_up (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(n : ℝ) * klDivA P Q) := by rw [← Real.exp_add]; congr 1; ring
    have hprob_lo : ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P Q) ≤
        eventProb Q (typeClass n P) := by
      rw [hevQ]
      calc ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P Q)
          = ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp ((n : ℝ) * shannonEnt P) *
              Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ((typeClass n P).card : ℝ) * Real.exp (-(n : ℝ) * (klDivA P Q + shannonEnt P)) :=
              mul_le_mul_of_nonneg_right hcard_lo (le_of_lt (Real.exp_pos _))
    exact ⟨hevQ, hcard_lo, hcard_up, hprob_lo, hprob_up⟩
  have hsanov_up : ∀ n : ℕ, 1 ≤ n → ∀ (Q : α → ℝ) (Γ : Set (α → ℝ)) [DecidablePred (· ∈ Γ)] (dStar : ℝ),
      (∀ a, 0 ≤ Q a) → ∑ a : α, Q a = 1 →
      (∀ P ∈ Γ, IsType n P → (∀ a, 0 < P a → 0 < Q a) → dStar ≤ klDivA P Q) →
      eventProb Q (Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ) ≤
        (n + 1 : ℝ) ^ Fintype.card α * Real.exp (-(n : ℝ) * dStar) := by
    intro n hn Q Γ _ dStar hQnn _ hbound
    let types := (Finset.univ.image (empDist (α := α) (n := n))).filter fun P => P ∈ Γ
    have hpart : eventProb Q (Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ) =
        ∑ P ∈ types, eventProb Q (typeClass n P) := by
      unfold eventProb
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_biUnion, types, Finset.mem_filter, Finset.mem_image,
          Finset.mem_univ, true_and, typeClass]
        constructor
        · intro hx; exact ⟨empDist x, ⟨⟨x, rfl⟩, hx⟩, fun _ => rfl⟩
        · rintro ⟨P, ⟨_, hPΓ⟩, hxP⟩; rwa [show empDist x = P from funext hxP]
      · intro P₁ _ P₂ _ hne
        exact Finset.disjoint_left.mpr fun x h₁ h₂ =>
          hne (funext fun a => ((Finset.mem_filter.mp h₁).2 a).symm.trans ((Finset.mem_filter.mp h₂).2 a))
    rw [hpart]
    calc ∑ P ∈ types, eventProb Q (typeClass n P)
        ≤ ∑ _P ∈ types, Real.exp (-(n : ℝ) * dStar) := Finset.sum_le_sum fun P hP => by
            have hPΓ : P ∈ Γ := (Finset.mem_filter.mp hP).2
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hP).1 with ⟨x₀, _, rfl⟩
            have hPt : IsType n (empDist x₀) := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
            by_cases hac : ∀ a, 0 < empDist x₀ a → 0 < Q a
            · calc eventProb Q (typeClass n (empDist x₀))
                  ≤ Real.exp (-(n : ℝ) * klDivA (empDist x₀) Q) := (hsand n hn _ Q hPt hQnn hac).2.2.2.2
                _ ≤ Real.exp (-(n : ℝ) * dStar) := by
                    refine Real.exp_le_exp.mpr ?_
                    have := hbound (empDist x₀) hPΓ hPt hac
                    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                    nlinarith
            · push_neg at hac; rcases hac with ⟨a, hpa, hqa0⟩
              have hq0 : Q a = 0 := le_antisymm hqa0 (hQnn a)
              have hzero : eventProb Q (typeClass n (empDist x₀)) = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  have hcnt : 0 < symCount x a := by
                    have hxP : empDist x a = empDist x₀ a := (Finset.mem_filter.mp hx).2 a
                    rw [← hxP] at hpa; unfold empDist at hpa
                    have hpos : (0 : ℝ) < (symCount x a : ℝ) := by
                      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
                      exact (div_pos_iff_of_pos_right hn_pos).mp hpa
                    exact_mod_cast hpos
                  rcases Finset.card_pos.mp hcnt with ⟨i, hi⟩
                  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(Finset.mem_filter.mp hi).2, hq0])
              rw [hzero]; exact le_of_lt (Real.exp_pos _)
      _ = (types.card : ℝ) * Real.exp (-(n : ℝ) * dStar) := by simp [nsmul_eq_mul]
      _ ≤ (n + 1 : ℝ) ^ Fintype.card α * Real.exp (-(n : ℝ) * dStar) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            have hle : types.card ≤ (n + 1) ^ Fintype.card α :=
              le_trans (Finset.card_filter_le _ _) (card_types_le n)
            exact_mod_cast hle
  have hsanov_lo : ∀ n : ℕ, 1 ≤ n → ∀ (P Q : α → ℝ) (Γ : Set (α → ℝ)) [DecidablePred (· ∈ Γ)],
      (∀ a, 0 ≤ Q a) → IsType n P → P ∈ Γ → (∀ a, 0 < P a → 0 < Q a) →
      ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P Q) ≤
        eventProb Q (Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ) := by
    intro n hn P Q Γ _ hQnn hPt hPΓ hac
    have hsub : typeClass n P ⊆ Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [show empDist x = P from funext (Finset.mem_filter.mp hx).2]
    calc ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P Q)
        ≤ eventProb Q (typeClass n P) := (hsand n hn P Q hPt hQnn hac).2.2.2.1
      _ ≤ eventProb Q (Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => prodLaw_nonneg hQnn x
  refine ⟨card_types_le, hsand, hsanov_up, hsanov_lo, ?_⟩
  intro Γ _ Q Pstar P_n n ε δ hn hQpos hQsum hΓconv hPs_mem hPn_mem hPs_nn hPs_sum hmin hPn_type hPn_kl hε
  intro E Ebad
  have hQnn : ∀ a, 0 ≤ Q a := fun a => le_of_lt (hQpos a)
  have hpyth : ∀ P ∈ Γ, (∀ a, 0 ≤ P a) → ∑ a : α, P a = 1 →
      (∀ a, Pstar a = 0 → P a = 0) ∧ klDivA P Pstar + klDivA Pstar Q ≤ klDivA P Q :=
    fun P hPΓ hPnn hPsum => i_projection_pythagorean hQpos hΓconv hPs_mem hPΓ hPs_nn hPs_sum hPnn hPsum hmin
  have hElo : ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * (klDivA Pstar Q + δ)) ≤
      eventProb Q E := by
    calc ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * (klDivA Pstar Q + δ))
        ≤ ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * klDivA P_n Q) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
      _ ≤ eventProb Q E := hsanov_lo n hn P_n Q Γ hQnn hPn_type hPn_mem (fun a _ => hQpos a)
  have hEpos : 0 < eventProb Q E := lt_of_lt_of_le (by positivity) hElo
  have hEbad_up : eventProb Q Ebad ≤
      (n + 1 : ℝ) ^ Fintype.card α * Real.exp (-(n : ℝ) * (klDivA Pstar Q + 2 * ε ^ 2)) := by
    let Γbad : Set (α → ℝ) := Γ ∩ {P | ε ≤ tvDistA P Pstar}
    have hEeq : Ebad = Finset.univ.filter fun x : Fin n → α => empDist x ∈ Γbad := by
      ext x; simp [Ebad, E, Γbad]
    rw [hEeq]
    refine hsanov_up n hn Q Γbad _ hQnn hQsum fun P hPmem hPtype _ => ?_
    rcases hPtype with ⟨x₀, hx₀⟩
    have hPnn : ∀ a, 0 ≤ P a := fun a => by
      rw [← (Finset.mem_filter.mp hx₀).2 a]; unfold empDist; positivity
    have hPsum : ∑ a : α, P a = 1 := by
      have : ∀ a, P a = empDist x₀ a := fun a => ((Finset.mem_filter.mp hx₀).2 a).symm
      simp_rw [this]; unfold empDist; rw [← Finset.sum_div]
      have hs : ∑ a : α, (symCount x₀ a : ℝ) = (n : ℝ) := by exact_mod_cast sum_symCount x₀
      rw [hs, div_self (Nat.cast_ne_zero.mpr (by omega))]
    obtain ⟨hsupp, hpy⟩ := hpyth P hPmem.1 hPnn hPsum
    have hpin := finite_pinsker_alpha hPnn hPsum hPs_nn hPs_sum hsupp
    have htv : ε ^ 2 ≤ (tvDistA P Pstar) ^ 2 := by
      have hε_le : ε ≤ tvDistA P Pstar := hPmem.2
      nlinarith
    linarith
  have hconc : eventProb Q Ebad / eventProb Q E ≤
      ((n + 1 : ℝ) ^ Fintype.card α) ^ 2 * Real.exp (-(n : ℝ) * (2 * ε ^ 2 - δ)) := by
    calc eventProb Q Ebad / eventProb Q E
        ≤ ((n + 1 : ℝ) ^ Fintype.card α * Real.exp (-(n : ℝ) * (klDivA Pstar Q + 2 * ε ^ 2))) /
          (((n + 1 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-(n : ℝ) * (klDivA Pstar Q + δ))) := by
            refine div_le_div₀ (by positivity) hEbad_up (by positivity) hElo
      _ = ((n + 1 : ℝ) ^ Fintype.card α) ^ 2 * Real.exp (-(n : ℝ) * (2 * ε ^ 2 - δ)) := by
            have hd : (n + 1 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
            rw [div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
            calc _ = ((n + 1 : ℝ) ^ Fintype.card α) ^ 2 *
                  (Real.exp (-(n : ℝ) * (klDivA Pstar Q + 2 * ε ^ 2)) *
                   Real.exp ((n : ℝ) * (klDivA Pstar Q + δ))) := by ring
              _ = _ := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨hpyth, hEpos, hconc, fun a => ?_⟩
  -- Exchangeability: `Pr[X_0 = a | E] = 𝔼[empDist(X)_a | E]`
  have hexch : ∀ i : Fin n,
      eventProb Q (E.filter fun x : Fin n → α => x i = a) =
      eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a) := by
    intro i
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ i
    unfold eventProb
    refine Finset.sum_bij (fun x _ => x ∘ σ) ?_ ?_ ?_ ?_
    · intro x hx
      have hxE : empDist x ∈ Γ := by
        have h1 : x ∈ E := (Finset.mem_filter.mp hx).1
        exact (Finset.mem_filter.mp (show x ∈ Finset.univ.filter fun z => empDist z ∈ Γ from h1)).2
      have hxi : x i = a := (Finset.mem_filter.mp hx).2
      have hemp_eq : empDist (x ∘ σ) = empDist x := by
        funext b; unfold empDist symCount; congr 1
        refine congrArg Nat.cast (Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_)
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact σ.injective h
        · intro j hj; exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hemp_eq]⟩, ?_⟩
      simp [σ, hxi]
    · intro x₁ _ x₂ _ h
      ext j
      have := congrFun h (σ.symm j); simpa using this
    · intro y hy
      refine ⟨y ∘ σ, ?_, ?_⟩
      · have hyE : empDist y ∈ Γ := by
          have h1 : y ∈ E := (Finset.mem_filter.mp hy).1
          exact (Finset.mem_filter.mp (show y ∈ Finset.univ.filter fun z => empDist z ∈ Γ from h1)).2
        have hy0 : y ⟨0, by omega⟩ = a := (Finset.mem_filter.mp hy).2
        have hemp_eq : empDist (y ∘ σ) = empDist y := by
          funext b; unfold empDist symCount; congr 1
          refine congrArg Nat.cast (Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_)
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact σ.injective h
          · intro j hj; exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hemp_eq]⟩, ?_⟩
        simp [σ, hy0]
      · ext j; simp [σ, Equiv.swap_apply_self]
    · intro x _
      unfold prodLaw
      exact (Equiv.prod_comp σ (fun j => Q (x j))).symm
  have hmarg : eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a) =
      ∑ x ∈ E, prodLaw Q x * empDist x a := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a)
        = (∑ i : Fin n, eventProb Q (E.filter fun x : Fin n → α => x i = a)) / (n : ℝ) := by
            simp_rw [hexch, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hn_pos]
      _ = (∑ x ∈ E, prodLaw Q x * (symCount x a : ℝ)) / (n : ℝ) := by
            congr 1; unfold eventProb
            calc ∑ i : Fin n, ∑ x ∈ E.filter (fun x => x i = a), prodLaw Q x
                = ∑ i : Fin n, ∑ x ∈ E, prodLaw Q x * (if x i = a then 1 else 0) :=
                    Finset.sum_congr rfl fun i _ => by
                      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
              _ = ∑ x ∈ E, prodLaw Q x * ∑ i : Fin n, (if x i = a then 1 else 0) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ x ∈ E, prodLaw Q x * (symCount x a : ℝ) := by
                    refine Finset.sum_congr rfl fun x _ => by
                      congr 1; unfold symCount; simp [Finset.sum_boole]
      _ = ∑ x ∈ E, prodLaw Q x * empDist x a := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by unfold empDist; ring
  have hdiff : |(eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a) / eventProb Q E) -
      Pstar a| ≤ ε + eventProb Q Ebad / eventProb Q E := by
    have hnum : eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a) -
        Pstar a * eventProb Q E = ∑ x ∈ E, prodLaw Q x * (empDist x a - Pstar a) := by
      rw [hmarg]; unfold eventProb; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hbound_num : |∑ x ∈ E, prodLaw Q x * (empDist x a - Pstar a)| ≤
        ε * eventProb Q E + eventProb Q Ebad := by
      calc |∑ x ∈ E, prodLaw Q x * (empDist x a - Pstar a)|
          ≤ ∑ x ∈ E, prodLaw Q x * |empDist x a - Pstar a| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
              rw [abs_mul, abs_of_nonneg (prodLaw_nonneg hQnn x)]
        _ ≤ ∑ x ∈ E, prodLaw Q x * (ε + if ε ≤ tvDistA (empDist x) Pstar then 1 else 0) := by
              refine Finset.sum_le_sum fun x hx =>
                mul_le_mul_of_nonneg_left ?_ (prodLaw_nonneg hQnn x)
              by_cases hb : ε ≤ tvDistA (empDist x) Pstar
              · rw [if_pos hb]
                have h1 : 0 ≤ empDist x a := by unfold empDist; positivity
                have h2 : empDist x a ≤ 1 := by
                  unfold empDist
                  exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast symCount_le x a)
                have h3 : Pstar a ≤ 1 := by
                  calc Pstar a ≤ ∑ b : α, Pstar b :=
                        Finset.single_le_sum (fun b _ => hPs_nn b) (Finset.mem_univ a)
                    _ = 1 := hPs_sum
                have h4 : |empDist x a - Pstar a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hPs_nn a]
                linarith
              · rw [if_neg hb, add_zero]
                have hcoord : |empDist x a - Pstar a| ≤ tvDistA (empDist x) Pstar := by
                  -- `|p_a - q_a| ≤ ½ ∑_b |p_b - q_b|` because `p_a - q_a = -∑_{b≠a} (p_b - q_b)`!
                  have hsum0 : ∑ b : α, (empDist x b - Pstar b) = 0 := by
                    rw [Finset.sum_sub_distrib, hPs_sum]
                    unfold empDist; rw [← Finset.sum_div]
                    have hs : ∑ b : α, (symCount x b : ℝ) = (n : ℝ) := by exact_mod_cast sum_symCount x
                    rw [hs, div_self (Nat.cast_ne_zero.mpr (by omega)), sub_self]
                  have hcompl : empDist x a - Pstar a = -(∑ b ∈ Finset.univ.erase a, (empDist x b - Pstar b)) := by
                    have := Finset.add_sum_erase Finset.univ (fun b => empDist x b - Pstar b) (Finset.mem_univ a)
                    linarith
                  have hrest : |empDist x a - Pstar a| ≤ ∑ b ∈ Finset.univ.erase a, |empDist x b - Pstar b| := by
                    rw [hcompl, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
                  unfold tvDistA
                  have htot := Finset.add_sum_erase Finset.univ (fun b => |empDist x b - Pstar b|) (Finset.mem_univ a)
                  linarith
                linarith
        _ = ε * eventProb Q E + eventProb Q Ebad := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero,
                ← Finset.sum_filter]
              unfold eventProb; ring
    have heq : (eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a) / eventProb Q E) -
        Pstar a = (eventProb Q (E.filter fun x : Fin n → α => x ⟨0, hn⟩ = a) -
        Pstar a * eventProb Q E) / eventProb Q E := by field_simp [ne_of_gt hEpos]
    rw [heq, hnum, abs_div, abs_of_pos hEpos]
    calc |∑ x ∈ E, prodLaw Q x * (empDist x a - Pstar a)| / eventProb Q E
        ≤ (ε * eventProb Q E + eventProb Q Ebad) / eventProb Q E :=
            div_le_div_of_nonneg_right hbound_num (le_of_lt hEpos)
      _ = ε + eventProb Q Ebad / eventProb Q E := by field_simp [ne_of_gt hEpos]
  linarith

end MethodOfTypes

/-! ## Section 3: Sharp Carathéodory `n² - 2n + 2` Birkhoff–von Neumann Bound (`M57 × M53`) -/

section SharpBvN

/-- Subspace of `n × n` real matrices with all row sums and all column sums equal to `0`. -/
def zeroRCSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | (∀ i, ∑ j, A i j = 0) ∧ (∀ j, ∑ i, A i j = 0)}
  zero_mem' := ⟨fun _ => by simp, fun _ => by simp⟩
  add_mem' := fun hA hB =>
    ⟨fun i => by simp [Finset.sum_add_distrib, hA.1 i, hB.1 i],
     fun j => by simp [Finset.sum_add_distrib, hA.2 j, hB.2 j]⟩
  smul_mem' := fun c _ hA =>
    ⟨fun i => by simp [← Finset.mul_sum, hA.1 i],
     fun j => by simp [← Finset.mul_sum, hA.2 j]⟩

/-- Top-left `(m × m)` restriction on `zeroRCSubspace (m + 1)` is a linear equivalence! -/
def zeroRCSubspaceEquiv (m : ℕ) :
    zeroRCSubspace (m + 1) ≃ₗ[ℝ] (Fin m × Fin m → ℝ) where
  toFun A p := A.val p.1.castSucc p.2.castSucc
  invFun B :=
    ⟨fun i j =>
      if hi : i.val < m then
        if hj : j.val < m then B (⟨i.val, hi⟩, ⟨j.val, hj⟩)
        else -∑ j' : Fin m, B (⟨i.val, hi⟩, j')
      else
        if hj : j.val < m then -∑ i' : Fin m, B (i', ⟨j.val, hj⟩)
        else ∑ i' : Fin m, ∑ j' : Fin m, B (i', j'),
     ⟨fun i => by
        rw [Fin.sum_univ_castSucc]
        by_cases hi : i.val < m
        · simp [hi, Fin.val_last]
        · simp [hi, Fin.val_last]
          rw [Finset.sum_comm]; ring,
      fun j => by
        rw [Fin.sum_univ_castSucc]
        by_cases hj : j.val < m
        · simp [hj, Fin.val_last]
        · simp [hj, Fin.val_last]⟩⟩
  left_inv A := by
    ext i j
    have hrow := A.property.1
    have hcol := A.property.2
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, ↓reduceDIte]
      have hi' : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hj' : (⟨j.val, hj⟩ : Fin m).castSucc = j := Fin.ext rfl
      rw [hi', hj']
    · simp only [hi, hj, ↓reduceDIte]
      have hjlast : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
      have hi' : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
      have hr := hrow i
      rw [Fin.sum_univ_castSucc] at hr
      simp_rw [hi', hjlast]; linarith
    · simp only [hi, hj, ↓reduceDIte]
      have hilast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      have hj' : (⟨j.val, hj⟩ : Fin m).castSucc = j := Fin.ext rfl
      have hc := hcol j
      rw [Fin.sum_univ_castSucc] at hc
      simp_rw [hilast, hj']; linarith
    · simp only [hi, hj, ↓reduceDIte]
      have hilast : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      have hjlast : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
      have hrlast := hrow (Fin.last m)
      rw [Fin.sum_univ_castSucc] at hrlast
      have hcols : ∑ j' : Fin m, A.val (Fin.last m) j'.castSucc =
          -∑ i' : Fin m, ∑ j' : Fin m, A.val i'.castSucc j'.castSucc := by
        have hsum : ∀ j' : Fin m, A.val (Fin.last m) j'.castSucc =
            -∑ i' : Fin m, A.val i'.castSucc j'.castSucc := fun j' => by
          have hc := hcol j'.castSucc; rw [Fin.sum_univ_castSucc] at hc; linarith
        simp_rw [hsum, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
      rw [hilast, hjlast]; linarith
  right_inv B := by
    ext ⟨i, j⟩
    simp [i.isLt, j.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_zeroRCSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (zeroRCSubspace n) = (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : m + 1 - 1 = m := by omega
  rw [show 1 + m = m + 1 by omega, h1,
    (zeroRCSubspaceEquiv m).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [sq]

/-- **Theorem 3 (`birkhoff_von_neumann_sharp_caratheodory`)** (`M57 × M53`):
    Exact dimension `(n - 1)²` of the zero-row/col-sum subspace AND the **sharp Carathéodory /
    Marcus–Ree Birkhoff–von Neumann bound `≤ n² - 2n + 2`** for ALL `n ≥ 1` doubly stochastic
    matrices (upgrading `M53.birkhoff_von_neumann`'s `≤ n²` bound and closing `M-18`). -/
theorem birkhoff_von_neumann_sharp_caratheodory {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (zeroRCSubspace n) = (n - 1) ^ 2 ∧
    ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M53.IsDoublyStoch M →
      ∃ (ws : List (ℝ × Equiv.Perm (Fin n))),
        ws.length ≤ n * n - 2 * n + 2 ∧
        (∀ p ∈ ws, 0 < p.1) ∧
        (ws.map Prod.fst).sum = 1 ∧
        M = (ws.map (fun p => p.1 • M53.permMat p.2)).sum := by
  refine ⟨finrank_zeroRCSubspace hn, ?_⟩
  intro M hM
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hdim_le : m * m + 1 ≤ (1 + m) * (1 + m) - 2 * (1 + m) + 2 := by
    cases m with
    | zero => norm_num
    | succ m' =>
      have hle : 2 * (1 + (m' + 1)) ≤ (1 + (m' + 1)) * (1 + (m' + 1)) := by nlinarith
      have : (1 + (m' + 1)) * (1 + (m' + 1)) - 2 * (1 + (m' + 1)) + 2 = (m' + 1) * (m' + 1) + 1 := by
        zify [hle]; ring
      omega
  -- Reduce length whenever `ws.length > m * m + 1`!
  have hstep : ∀ k (ws : List (ℝ × Equiv.Perm (Fin (1 + m)))),
      ws.length ≤ k →
      (∀ p ∈ ws, 0 < p.1) →
      (ws.map Prod.fst).sum = 1 →
      M = (ws.map (fun p => p.1 • M53.permMat p.2)).sum →
      ∃ ws' : List (ℝ × Equiv.Perm (Fin (1 + m))),
        ws'.length ≤ m * m + 1 ∧
        (∀ p ∈ ws', 0 < p.1) ∧
        (ws'.map Prod.fst).sum = 1 ∧
        M = (ws'.map (fun p => p.1 • M53.permMat p.2)).sum := by
    intro k
    induction k with
    | zero =>
      intro ws hlen hpos hsum hMeq
      exact ⟨ws, by omega, hpos, hsum, hMeq⟩
    | succ k ih =>
      intro ws hlen hpos hsum hMeq
      by_cases hok : ws.length ≤ m * m + 1
      · exact ⟨ws, hok, hpos, hsum, hMeq⟩
      · have hgt : m * m + 1 < ws.length := by omega
        -- Linear map `ψ : (Fin ws.length → ℝ) →ₗ[ℝ] (Fin m × Fin m → ℝ) × ℝ`
        let e : Fin (1 + m) ≃ Fin (m + 1) := finCongr (by omega)
        let ψ : (Fin ws.length → ℝ) →ₗ[ℝ] (Fin m × Fin m → ℝ) × ℝ :=
          { toFun := fun c =>
              (fun p => ∑ i : Fin ws.length,
                  c i * M53.permMat (ws.get i).2 (e.symm p.1.castSucc) (e.symm p.2.castSucc),
               ∑ i : Fin ws.length, c i)
            map_add' := fun c₁ c₂ => by
              ext <;> simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r c => by
              ext <;> simp [mul_assoc, Finset.mul_sum] }
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ψ) := by
          have hrr := LinearMap.finrank_range_add_finrank_ker ψ
          have hdom : Module.finrank ℝ (Fin ws.length → ℝ) = ws.length := by
            rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          have hcod : Module.finrank ℝ ((Fin m × Fin m → ℝ) × ℝ) = m * m + 1 := by
            rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
            simp
          have hrle : Module.finrank ℝ (LinearMap.range ψ) ≤ Module.finrank ℝ ((Fin m × Fin m → ℝ) × ℝ) :=
            Submodule.finrank_le _
          omega
        have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun hb => by
          rw [hb, finrank_bot] at hker_pos; omega
        obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hψc : ψ c = 0 := LinearMap.mem_ker.mp hc_mem
        have hc_sum : ∑ i : Fin ws.length, c i = 0 := congrArg Prod.snd hψc
        have hc_sub : ∀ p : Fin m × Fin m,
            ∑ i : Fin ws.length,
              c i * M53.permMat (ws.get i).2 (e.symm p.1.castSucc) (e.symm p.2.castSucc) = 0 :=
          fun p => congrFun (congrArg Prod.fst hψc) p
        -- Since `c ≠ 0` and `∑ c = 0`, the matrix `A = ∑ c_i • P_{σ_i}` is `0`!
        let A : Matrix (Fin (1 + m)) (Fin (1 + m)) ℝ :=
          ∑ i : Fin ws.length, c i • M53.permMat (ws.get i).2
        have hA_zero : A = 0 := by
          let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun r s => A (e.symm r) (e.symm s)
          have hA'_mem : A' ∈ zeroRCSubspace (m + 1) := by
            refine ⟨fun r => ?_, fun s => ?_⟩
            · dsimp [A', A]
              simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]
              have hr : ∀ i : Fin ws.length,
                  ∑ s : Fin (m + 1), c i * M53.permMat ws[i.val].2 (e.symm r) (e.symm s) = c i := by
                intro i; rw [← Finset.mul_sum]
                have hrow1 : ∑ s : Fin (m + 1), M53.permMat ws[i.val].2 (e.symm r) (e.symm s) = 1 := by
                  rw [Equiv.sum_comp e.symm (fun s => M53.permMat ws[i.val].2 (e.symm r) s)]
                  simp [M53.permMat]
                rw [hrow1, mul_one]
              simp_rw [hr]; exact hc_sum
            · dsimp [A', A]
              simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]
              have hs : ∀ i : Fin ws.length,
                  ∑ r : Fin (m + 1), c i * M53.permMat ws[i.val].2 (e.symm r) (e.symm s) = c i := by
                intro i; rw [← Finset.mul_sum]
                have hcol1 : ∑ r : Fin (m + 1), M53.permMat ws[i.val].2 (e.symm r) (e.symm s) = 1 := by
                  rw [Equiv.sum_comp e.symm (fun r => M53.permMat ws[i.val].2 r (e.symm s))]
                  unfold M53.permMat
                  rw [Finset.sum_eq_single (ws[i.val].2.symm (e.symm s))]
                  · simp
                  · intro r _ hne; simp only [ite_eq_right_iff, one_ne_zero, imp_false]
                    intro h; exact hne (ws[i.val].2.symm_apply_eq.mpr h.symm).symm
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hcol1, mul_one]
              simp_rw [hs]; exact hc_sum
          have hA'_eq : zeroRCSubspaceEquiv m ⟨A', hA'_mem⟩ = 0 := by
            ext p; dsimp [zeroRCSubspaceEquiv, A', A]
            simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            exact hc_sub p
          have hA'0 : (⟨A', hA'_mem⟩ : zeroRCSubspace (m + 1)) = 0 :=
            (zeroRCSubspaceEquiv m).injective (by simpa using hA'_eq)
          ext r s
          have := congrFun (congrFun (congrArg Subtype.val hA'0) (e r)) (e s)
          simpa [A'] using this
        -- Some `c i > 0` because `c ≠ 0` and `∑ c = 0`
        let Spos : Finset (Fin ws.length) := Finset.univ.filter fun i => 0 < c i
        have hSpos : Spos.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hle0 : ∀ i : Fin ws.length, c i ≤ 0 := fun i =>
            le_of_not_gt fun hp => by
              have : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this
          have hall0 : ∀ i : Fin ws.length, c i = 0 := fun i =>
            le_antisymm (hle0 i) (by
              have := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hle0 j)).mp hc_sum i (Finset.mem_univ i)
              linarith)
          exact hc_ne (funext hall0)
        let t : ℝ := Spos.inf' hSpos fun i => (ws.get i).1 / c i
        obtain ⟨i₀, hi₀S, hi₀t⟩ := Finset.exists_mem_eq_inf' hSpos fun i => (ws.get i).1 / c i
        have ht_eq : t = (ws.get i₀).1 / c i₀ := hi₀t
        have ht_pos : 0 < t := by
          rw [ht_eq]
          exact div_pos (hpos _ (List.get_mem ws i₀)) (Finset.mem_filter.mp hi₀S).2
        let w' : Fin ws.length → ℝ := fun i => (ws.get i).1 - t * c i
        have hw'_nn : ∀ i : Fin ws.length, 0 ≤ w' i := fun i => by
          dsimp [w']
          by_cases hc : 0 < c i
          · have hle : t ≤ (ws.get i).1 / c i :=
              Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
            exact sub_nonneg.mpr ((le_div_iff₀ hc).mp hle)
          · have hm : t * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (le_of_not_gt hc)
            have hp : 0 < (ws.get i).1 := hpos _ (List.get_mem ws i)
            change 0 ≤ (ws.get i).1 - t * c i; linarith
        have hw'0 : w' i₀ = 0 := by
          change (ws.get i₀).1 - t * c i₀ = 0
          rw [ht_eq]
          have hci : c i₀ ≠ 0 := ne_of_gt (Finset.mem_filter.mp hi₀S).2
          field_simp [hci]; ring
        let keep : Finset (Fin ws.length) := Finset.univ.filter fun i => 0 < w' i
        have hkeep_lt : keep.card < ws.length := by
          calc keep.card
              ≤ ((Finset.univ : Finset (Fin ws.length)).erase i₀).card := by
                  refine Finset.card_le_card fun i hi => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
                  intro heq; subst heq; linarith [(Finset.mem_filter.mp hi).2]
            _ = ws.length - 1 := by simp
            _ < ws.length := by omega
        let ws' : List (ℝ × Equiv.Perm (Fin (1 + m))) :=
          keep.toList.map fun i => (w' i, (ws.get i).2)
        have hws'_len : ws'.length ≤ k := by
          simp only [ws', List.length_map, Finset.length_toList]; omega
        have hws'_pos : ∀ p ∈ ws', 0 < p.1 := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
        have hsum_keep_r : ∀ (f : Fin ws.length → ℝ), (∀ i, w' i = 0 → f i = 0) →
            (keep.toList.map f).sum = ∑ i : Fin ws.length, f i := by
          intro f hf
          rw [← List.sum_toFinset _ (Finset.nodup_toList keep), Finset.toList_toFinset]
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have h0 : w' i = 0 := le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hw'_nn i)
          exact hf i h0
        have hsum_keep_m : ∀ (f : Fin ws.length → Matrix (Fin (1 + m)) (Fin (1 + m)) ℝ),
            (∀ i, w' i = 0 → f i = 0) →
            (keep.toList.map f).sum = ∑ i : Fin ws.length, f i := by
          intro f hf
          rw [← List.sum_toFinset _ (Finset.nodup_toList keep), Finset.toList_toFinset]
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have h0 : w' i = 0 := le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)) (hw'_nn i)
          exact hf i h0
        have hws'_sum : (ws'.map Prod.fst).sum = 1 := by
          simp only [ws', List.map_map]
          change (keep.toList.map w').sum = 1
          rw [hsum_keep_r w' (fun _ h => h)]
          simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hc_sum, mul_zero, sub_zero]
          have hget : (ws.map Prod.fst) = List.ofFn (fun i : Fin ws.length => (ws.get i).1) := by
            apply List.ext_getElem <;> simp
          rw [hget, List.sum_ofFn] at hsum; exact hsum
        have hws'_mat : M = (ws'.map (fun p => p.1 • M53.permMat p.2)).sum := by
          simp only [ws', List.map_map]
          change M = (keep.toList.map fun i => w' i • M53.permMat (ws.get i).2).sum
          rw [hsum_keep_m (fun i => w' i • M53.permMat (ws.get i).2) (fun i h => by simp [h])]
          have hsub : ∑ i : Fin ws.length, w' i • M53.permMat (ws.get i).2 =
              (∑ i : Fin ws.length, (ws.get i).1 • M53.permMat (ws.get i).2) - t • A := by
            simp only [w', sub_smul, Finset.sum_sub_distrib, A, Finset.smul_sum, mul_smul]
          rw [hsub, hA_zero, smul_zero, sub_zero]
          rw [hMeq]
          have hget : (ws.map (fun p => p.1 • M53.permMat p.2)) =
              List.ofFn (fun i : Fin ws.length => (ws.get i).1 • M53.permMat (ws.get i).2) := by
            apply List.ext_getElem <;> simp
          rw [hget, List.sum_ofFn]
        exact ih ws' hws'_len hws'_pos hws'_sum hws'_mat
  obtain ⟨ws0, hlen0, hpos0, hsum0, hM0⟩ := M53.birkhoff_von_neumann hn hM
  obtain ⟨ws', hl', hp', hs', hm'⟩ := hstep ws0.length ws0 le_rfl hpos0 hsum0 hM0
  exact ⟨ws', le_trans hl' hdim_le, hp', hs', hm'⟩

end SharpBvN

/-! ## Section 4: Algorithmic Moser–Tardos (2010) Symmetric LLL Witness-Tree Entropy Compression -/

section MoserTardos

/-- Finite-height canonical witness tree with children indexed by their event label `Fin m`
    (automatically distinct sibling labels, decidable equality, and exact `Fintype`!). -/
def TreeAt (m : ℕ) : ℕ → Type
  | 0 => Fin m
  | h + 1 => Fin m × (Fin m → Option (TreeAt m h))

instance instFintypeTreeAt (m : ℕ) : ∀ h : ℕ, Fintype (TreeAt m h)
  | 0 => inferInstanceAs (Fintype (Fin m))
  | h + 1 => by
      letI := instFintypeTreeAt m h
      exact inferInstanceAs (Fintype (Fin m × (Fin m → Option (TreeAt m h))))

instance instDecidableEqTreeAt (m : ℕ) : ∀ h : ℕ, DecidableEq (TreeAt m h)
  | 0 => inferInstanceAs (DecidableEq (Fin m))
  | h + 1 => by
      letI := instDecidableEqTreeAt m h
      exact inferInstanceAs (DecidableEq (Fin m × (Fin m → Option (TreeAt m h))))

/-- Weight `∏_{u ∈ τ} p(label u)` of a `TreeAt`. -/
def treeWeight {m : ℕ} (p : Fin m → ℝ) : ∀ {h : ℕ}, TreeAt m h → ℝ
  | 0, u => p u
  | _ + 1, (u, ch) => p u * ∏ j : Fin m, match ch j with
      | none => 1
      | some c => treeWeight p c

/-- Validity predicate: root has label `lbl`, every child `j` lies in `insert u (Γ u)`. -/
def isValidTreeAt {m : ℕ} (Γ : Fin m → Finset (Fin m)) (lbl : Fin m) :
    ∀ {h : ℕ}, TreeAt m h → Prop
  | 0, u => u = lbl
  | _ + 1, (u, ch) =>
      u = lbl ∧ ∀ j : Fin m, match ch j with
        | none => True
        | some c => j ∈ insert u (Γ u) ∧ isValidTreeAt Γ j c

instance instDecidableIsValidTreeAt {m : ℕ} (Γ : Fin m → Finset (Fin m)) :
    ∀ {h : ℕ} (lbl : Fin m) (τ : TreeAt m h), Decidable (isValidTreeAt Γ lbl τ)
  | 0, lbl, u => inferInstanceAs (Decidable (u = lbl))
  | _ + 1, lbl, (u, ch) => by
      haveI : ∀ j : Fin m, Decidable (match ch j with
          | none => True
          | some c => j ∈ insert u (Γ u) ∧ isValidTreeAt Γ j c) := fun j =>
        match ch j with
        | none => isTrue trivial
        | some c => by
            letI := instDecidableIsValidTreeAt Γ j c
            exact inferInstanceAs (Decidable (j ∈ insert u (Γ u) ∧ isValidTreeAt Γ j c))
      exact inferInstanceAs (Decidable (u = lbl ∧ _))

/-- Sum of weights of all valid `TreeAt m h` rooted at `i`. -/
noncomputable def validTreeWeightSum {m : ℕ} (Γ : Fin m → Finset (Fin m)) (p : Fin m → ℝ)
    (h : ℕ) (i : Fin m) : ℝ :=
  ∑ τ ∈ (Finset.univ : Finset (TreeAt m h)).filter (isValidTreeAt Γ i), treeWeight p τ

/-- Exact Galton–Watson recurrence: `W_{h+1}(i) = p_i * ∏_{j ∈ insert i (Γ i)} (1 + W_h(j))`! -/
lemma validTreeWeightSum_succ {m : ℕ} (Γ : Fin m → Finset (Fin m)) (p : Fin m → ℝ)
    (h : ℕ) (i : Fin m) :
    validTreeWeightSum Γ p (h + 1) i =
      p i * ∏ j ∈ insert i (Γ i), (1 + validTreeWeightSum Γ p h j) := by
  let optType (j : Fin m) := {o : Option (TreeAt m h) //
    match o with | none => True | some c => j ∈ insert i (Γ i) ∧ isValidTreeAt Γ j c}
  haveI : ∀ j : Fin m, DecidablePred (fun o : Option (TreeAt m h) =>
      match o with | none => True | some c => j ∈ insert i (Γ i) ∧ isValidTreeAt Γ j c) := fun j o =>
    match o with
    | none => isTrue trivial
    | some c => inferInstanceAs (Decidable (j ∈ insert i (Γ i) ∧ isValidTreeAt Γ j c))
  haveI : ∀ j : Fin m, Fintype (optType j) := fun j => Subtype.fintype _
  let optWt (j : Fin m) (o : optType j) : ℝ :=
    match o.val with | none => 1 | some c => treeWeight p c
  have hbij : validTreeWeightSum Γ p (h + 1) i =
      p i * ∑ f : (∀ j : Fin m, optType j), ∏ j : Fin m, optWt j (f j) := by
    unfold validTreeWeightSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun τ hτ j => ⟨τ.2 j, (Finset.mem_filter.mp hτ).2.2 j |> fun hj => by
        rw [(Finset.mem_filter.mp hτ).2.1] at hj; exact hj⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨u₁, ch₁⟩ h₁ ⟨u₂, ch₂⟩ h₂ heq
      have hu1 : u₁ = i := (Finset.mem_filter.mp h₁).2.1
      have hu2 : u₂ = i := (Finset.mem_filter.mp h₂).2.1
      refine Prod.ext (hu1.trans hu2.symm) (funext fun j => ?_)
      exact congrArg Subtype.val (congrFun heq j)
    · intro f _
      refine ⟨(i, fun j => (f j).val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j => (f j).property⟩, ?_⟩
      funext j; ext; rfl
    · intro ⟨u, ch⟩ hτ
      have hu : u = i := (Finset.mem_filter.mp hτ).2.1
      subst hu; dsimp [treeWeight, optWt]
  rw [hbij, ← Fintype.prod_sum optWt]
  congr 1
  have hfactor : ∀ j : Fin m,
      ∑ o : optType j, optWt j o =
        if j ∈ insert i (Γ i) then 1 + validTreeWeightSum Γ p h j else 1 := by
    intro j
    by_cases hj : j ∈ insert i (Γ i)
    · rw [if_pos hj]
      let S := (Finset.univ : Finset (TreeAt m h)).filter (isValidTreeAt Γ j)
      let oNone : optType j := ⟨none, trivial⟩
      rw [← Finset.add_sum_erase Finset.univ (optWt j) (Finset.mem_univ oNone)]
      congr 1
      unfold validTreeWeightSum
      symm
      refine Finset.sum_bij (fun c hc => (⟨some c, ⟨hj, (Finset.mem_filter.mp hc).2⟩⟩ : optType j)) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_erase.mpr ⟨fun h => (by cases congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ heq; exact Option.some.inj (congrArg Subtype.val heq)
      · intro ⟨o, ho⟩ hne
        cases o with
        | none => exact absurd (Subtype.ext rfl) (Finset.mem_erase.mp hne).1
        | some c => exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho.2⟩, rfl⟩
      · intro _ _; rfl
    · rw [if_neg hj]
      have huniq : ∀ o : optType j, o = ⟨none, trivial⟩ := by
        intro ⟨o, ho⟩; cases o with
        | none => rfl
        | some c => exact absurd ho.1 hj
      rw [Finset.sum_eq_single ⟨none, trivial⟩]
      · intro o _ hne; exact absurd (huniq o) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1; ext j; simp

/-- **Asymmetric Moser–Tardos Galton–Watson Lemma**:
    `p_i ≤ x_i ∏_{j ∈ Γ i} (1 - x_j) ⇒ W_h(i) ≤ x_i / (1 - x_i)` for ALL heights `h`! -/
lemma validTreeWeightSum_le_lll {m : ℕ} (Γ : Fin m → Finset (Fin m)) (p x : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hx_nn : ∀ i, 0 ≤ x i) (hx_lt : ∀ i, x i < 1)
    (hnotmem : ∀ i, i ∉ Γ i)
    (hcond : ∀ i, p i ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∀ h i, validTreeWeightSum Γ p h i ≤ x i / (1 - x i) := by
  intro h
  induction h with
  | zero =>
    intro i
    have h0 : validTreeWeightSum Γ p 0 i = p i := by
      unfold validTreeWeightSum
      have hf : (Finset.univ : Finset (TreeAt m 0)).filter (isValidTreeAt Γ i) = {i} := by
        ext u; simp [isValidTreeAt]
      rw [hf, Finset.sum_singleton]; rfl
    rw [h0]
    have hprod_le1 : ∏ j ∈ Γ i, (1 - x j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => by linarith [hx_lt j]) (fun j _ => by linarith [hx_nn j])
    calc p i ≤ x i * ∏ j ∈ Γ i, (1 - x j) := hcond i
      _ ≤ x i * 1 := mul_le_mul_of_nonneg_left hprod_le1 (hx_nn i)
      _ = x i := mul_one _
      _ ≤ x i / (1 - x i) := by
          rw [le_div_iff₀ (by linarith [hx_lt i])]
          nlinarith [hx_nn i, hx_lt i]
  | succ h ih =>
    intro i
    rw [validTreeWeightSum_succ]
    have hprod_le : ∏ j ∈ insert i (Γ i), (1 + validTreeWeightSum Γ p h j) ≤
        ∏ j ∈ insert i (Γ i), (1 / (1 - x j)) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have : 0 ≤ validTreeWeightSum Γ p h j := Finset.sum_nonneg fun τ _ => by
          have htw : ∀ {r : ℕ} (t : TreeAt m r), 0 ≤ treeWeight p t := by
            intro r; induction r with
            | zero => intro u; exact hp_nn u
            | succ r ihr => intro (u, ch); refine mul_nonneg (hp_nn u) (Finset.prod_nonneg fun k _ => ?_)
                            cases ch k with | none => norm_num | some c => exact ihr c
          exact htw τ
        linarith
      · calc 1 + validTreeWeightSum Γ p h j
            ≤ 1 + x j / (1 - x j) := by linarith [ih j]
          _ = 1 / (1 - x j) := by field_simp [ne_of_gt (show 0 < 1 - x j by linarith [hx_lt j])]; ring
    calc p i * ∏ j ∈ insert i (Γ i), (1 + validTreeWeightSum Γ p h j)
        ≤ p i * ∏ j ∈ insert i (Γ i), (1 / (1 - x j)) :=
            mul_le_mul_of_nonneg_left hprod_le (hp_nn i)
      _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * ∏ j ∈ insert i (Γ i), (1 / (1 - x j)) :=
            mul_le_mul_of_nonneg_right (hcond i) (Finset.prod_nonneg fun j _ => by
              have : 0 < 1 - x j := by linarith [hx_lt j]
              positivity)
      _ = x i / (1 - x i) := by
            rw [Finset.prod_insert (hnotmem i)]
            have hcanc : (∏ j ∈ Γ i, (1 - x j)) * (∏ j ∈ Γ i, (1 / (1 - x j))) = 1 := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_eq_one fun j _ => ?_
              have hne : 1 - x j ≠ 0 := by linarith [hx_lt j]
              field_simp [hne]
            calc (x i * ∏ j ∈ Γ i, (1 - x j)) * ((1 / (1 - x i)) * ∏ j ∈ Γ i, (1 / (1 - x j)))
                = (x i / (1 - x i)) * ((∏ j ∈ Γ i, (1 - x j)) * ∏ j ∈ Γ i, (1 / (1 - x j))) := by ring
              _ = x i / (1 - x i) := by rw [hcanc, mul_one]

/-- List of event labels at depth `d` of a `TreeAt m h`. -/
def nodesAtDepth {m : ℕ} : ∀ {h : ℕ}, TreeAt m h → ℕ → List (Fin m)
  | 0, u, 0 => [u]
  | 0, _, _ + 1 => []
  | _ + 1, (u, _), 0 => [u]
  | _ + 1, (_, ch), d + 1 =>
      (List.finRange m).flatMap fun j => match ch j with
        | none => []
        | some c => nodesAtDepth c d

/-- Total number of nodes in a `TreeAt m h`. -/
def treeSize {m : ℕ} : ∀ {h : ℕ}, TreeAt m h → ℕ
  | 0, _ => 1
  | _ + 1, (_, ch) => 1 + ∑ j : Fin m, match ch j with
      | none => 0
      | some c => treeSize c

/-- Bottom-up flattened node list (strictly decreasing depth order `h, h-1, ..., 0`). -/
def flattenTreeAt {m : ℕ} {h : ℕ} (τ : TreeAt m h) : List (Fin m) :=
  ((List.range (h + 1)).reverse).flatMap (nodesAtDepth τ)

/-- Number of occurrences of event label `i` in `τ`. -/
def treeLabelCount {m : ℕ} {h : ℕ} (τ : TreeAt m h) (i : Fin m) : ℕ :=
  (flattenTreeAt τ).count i

/-- Properness of a `TreeAt m h` of size `≤ T`: every level has pairwise disjoint `vbl`. -/
def isProperTreeAt {k m T : ℕ} (vbl : Fin m → Finset (Fin k)) (Γ : Fin m → Finset (Fin m))
    (lbl : Fin m) {h : ℕ} (τ : TreeAt m h) : Prop :=
  isValidTreeAt Γ lbl τ ∧
  treeSize τ ≤ T ∧
  ∀ d : ℕ, (nodesAtDepth τ d).Pairwise fun a b => Disjoint (vbl a) (vbl b)

lemma flattenTreeAt_length {m h : ℕ} (τ : TreeAt m h) :
    (flattenTreeAt τ).length = treeSize τ := by
  have hsum : ∀ {r : ℕ} (t : TreeAt m r),
      ((List.range (r + 1)).map fun d => (nodesAtDepth t d).length).sum = treeSize t := by
    intro r; induction r with
    | zero => intro u; simp [nodesAtDepth, treeSize]
    | succ r ihr =>
      intro (u, ch)
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [nodesAtDepth, List.length_singleton, Function.comp_def, treeSize]
      congr 1
      have hflat : ∀ d : ℕ,
          ((List.finRange m).flatMap fun j => match ch j with | none => [] | some c => nodesAtDepth c d).length =
          ∑ j : Fin m, match ch j with | none => 0 | some c => (nodesAtDepth c d).length := by
        intro d
        rw [List.length_flatMap]
        have hnd : (List.finRange m).Nodup := List.nodup_finRange m
        rw [← List.sum_toFinset _ hnd]
        have htf : (List.finRange m).toFinset = Finset.univ := by ext j; simp
        rw [htf]
        refine Finset.sum_congr rfl fun j _ => by cases ch j <;> simp
      simp_rw [hflat]
      calc ((List.range (r + 1)).map fun d => ∑ j : Fin m, match ch j with
              | none => 0 | some c => (nodesAtDepth c d).length).sum
          = ∑ d ∈ Finset.range (r + 1), ∑ j : Fin m, match ch j with
              | none => 0 | some c => (nodesAtDepth c d).length := by
              rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        _ = ∑ j : Fin m, ∑ d ∈ Finset.range (r + 1), match ch j with
              | none => 0 | some c => (nodesAtDepth c d).length := Finset.sum_comm
        _ = ∑ j : Fin m, match ch j with | none => 0 | some c => treeSize c := by
              refine Finset.sum_congr rfl fun j _ => by
                cases ch j with
                | none => simp
                | some c =>
                  dsimp only
                  rw [← ihr c, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  unfold flattenTreeAt
  rw [List.length_flatMap, List.map_reverse, List.sum_reverse]
  exact hsum τ

lemma prod_flattenTreeAt_eq_treeWeight {m h : ℕ} (p : Fin m → ℝ) (τ : TreeAt m h) :
    ((flattenTreeAt τ).map p).prod = treeWeight p τ := by
  have hgen : ∀ {r : ℕ} (t : TreeAt m r),
      (((List.range (r + 1)).reverse.flatMap (nodesAtDepth t)).map p).prod = treeWeight p t := by
    intro r; induction r with
    | zero => intro u; simp [nodesAtDepth, treeWeight]
    | succ r ihr =>
      intro (u, ch)
      rw [List.range_succ_eq_map, List.reverse_cons, List.flatMap_append, List.map_append,
        List.prod_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, nodesAtDepth,
        List.map_singleton, List.prod_singleton, treeWeight]
      rw [mul_comm]; congr 1
      have hprod_fm : ∀ {β : Type} (xs : List β) (g : β → List (Fin m)),
          ((xs.flatMap g).map p).prod = (xs.map fun b => ((g b).map p).prod).prod := by
        intro β xs g; induction xs with
        | nil => simp
        | cons x xs ihx => simp [List.flatMap_cons, List.map_append, List.prod_append, ihx]
      have hcomm : ∀ (l : List ℕ),
          ((l.flatMap fun d => (List.finRange m).flatMap fun j =>
            match ch j with | none => [] | some c => nodesAtDepth c d).map p).prod =
          ∏ j : Fin m, match ch j with
            | none => 1
            | some c => ((l.flatMap (nodesAtDepth c)).map p).prod := by
        intro l; induction l with
        | nil =>
          simp only [List.flatMap_nil, List.map_nil, List.prod_nil]
          exact (Finset.prod_eq_one fun j _ => by cases ch j <;> simp).symm
        | cons d ds ihd =>
          simp only [List.flatMap_cons, List.map_append, List.prod_append, ihd]
          have hrow : (((List.finRange m).flatMap fun j =>
              match ch j with | none => [] | some c => nodesAtDepth c d).map p).prod =
              ∏ j : Fin m, match ch j with
                | none => 1 | some c => ((nodesAtDepth c d).map p).prod := by
            have hp := hprod_fm (List.finRange m) (fun j : Fin m => match ch j with | none => [] | some c => nodesAtDepth c d)
            rw [hp]
            have hnd : (List.finRange m).Nodup := List.nodup_finRange m
            rw [← List.prod_toFinset _ hnd]
            have htf : (List.finRange m).toFinset = Finset.univ := by ext j; simp
            rw [htf]
            refine Finset.prod_congr rfl fun j _ => by cases ch j <;> simp
          rw [hrow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by cases ch j <;> simp
      have hspec := hcomm (List.range (r + 1)).reverse
      have hL : (((List.range (r + 1)).reverse.map Nat.succ).flatMap (nodesAtDepth (h := r + 1) (u, ch))) =
          (List.range (r + 1)).reverse.flatMap fun d => (List.finRange m).flatMap fun j =>
            match ch j with | none => [] | some c => nodesAtDepth c d := by
        rw [List.flatMap_map]; rfl
      rw [hL, hspec]
      refine Finset.prod_congr rfl fun j _ => by
        cases ch j with
        | none => rfl
        | some c => exact ihr c
  exact hgen τ

/-- Increment variable pointers `ctr` on all `v ∈ S`. -/
def bumpCtr {k : ℕ} (ctr : Fin k → ℕ) (S : Finset (Fin k)) (v : Fin k) : ℕ :=
  if v ∈ S then ctr v + 1 else ctr v

/-- Exact product probability on the Moser–Tardos sample-stack space `Ω_T = Fin k → Fin (T + 1) → α`. -/
def stackProb {k T : ℕ} {α : Type*} (μ : Fin k → α → ℝ) (ω : Fin k → Fin (T + 1) → α) : ℝ :=
  ∏ v : Fin k, ∏ s : Fin (T + 1), μ v (ω v s)

/-- Probability of a single bad event `isBad i` under `μ`. -/
def eventBaseProb {k : ℕ} {α : Type*} [Fintype α]
    (μ : Fin k → α → ℝ) (isBad : (Fin k → α) → Bool) : ℝ :=
  ∑ x : Fin k → α, (∏ v : Fin k, μ v (x v)) * if isBad x then 1 else 0

/-- Check a flattened sequence of bad events sequentially against sample stack `ω` starting at `ctr`. -/
def checkSeq {k m T : ℕ} {α : Type*}
    (vbl : Fin m → Finset (Fin k)) (isBad : Fin m → (Fin k → α) → Bool)
    (ctr : Fin k → ℕ) (ω : Fin k → Fin (T + 1) → α) : List (Fin m) → Bool
  | [] => true
  | i :: rest =>
      let cur : Fin k → α := fun v => if h : ctr v < T + 1 then ω v ⟨ctr v, h⟩ else ω v ⟨0, Nat.succ_pos T⟩
      isBad i cur && checkSeq vbl isBad (bumpCtr ctr (vbl i)) ω rest

/-- Exact i.i.d. probability bound for `checkSeq`: `Pr[checkSeq seq ctr ω] = ∏_{i ∈ seq} p(i)`! -/
lemma stackProb_checkSeq {k m T : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (μ : Fin k → α → ℝ) (hμ_sum : ∀ v, ∑ a : α, μ v a = 1)
    (vbl : Fin m → Finset (Fin k)) (isBad : Fin m → (Fin k → α) → Bool)
    (hdep : ∀ i x y, (∀ v ∈ vbl i, x v = y v) → isBad i x = isBad i y) :
    ∀ (seq : List (Fin m)) (ctr : Fin k → ℕ),
      (∀ v : Fin k, ctr v + seq.length ≤ T + 1) →
      ∑ ω : Fin k → Fin (T + 1) → α,
        stackProb μ ω * (if checkSeq vbl isBad ctr ω seq then 1 else 0) =
          (seq.map fun i => eventBaseProb μ (isBad i)).prod := by
  intro seq
  induction seq with
  | nil =>
    intro ctr _
    simp only [checkSeq, ite_true, mul_one, List.map_nil, List.prod_nil]
    unfold stackProb
    let g₁ (v : Fin k) (f : Fin (T + 1) → α) : ℝ := ∏ s : Fin (T + 1), μ v (f s)
    have hprod : ∑ ω : Fin k → Fin (T + 1) → α, ∏ v : Fin k, g₁ v (ω v) =
        ∏ v : Fin k, ∑ f : Fin (T + 1) → α, g₁ v f :=
      (Fintype.prod_sum g₁).symm
    rw [show (∑ ω : Fin k → Fin (T + 1) → α, ∏ v : Fin k, ∏ s : Fin (T + 1), μ v (ω v s)) =
      ∑ ω : Fin k → Fin (T + 1) → α, ∏ v : Fin k, g₁ v (ω v) from rfl, hprod]
    refine Finset.prod_eq_one fun v _ => ?_
    let g₂ (_ : Fin (T + 1)) (a : α) : ℝ := μ v a
    rw [show (∑ f : Fin (T + 1) → α, g₁ v f) = ∑ f : Fin (T + 1) → α, ∏ s : Fin (T + 1), g₂ s (f s) from rfl,
      ← Fintype.prod_sum g₂]
    simp [g₂, hμ_sum v]
  | cons i rest ih =>
    intro ctr hbound
    let S : Finset (Fin k × Fin (T + 1)) :=
      Finset.univ.filter fun p => p.1 ∈ vbl i ∧ p.2.val = ctr p.1
    let equivSplit : (Fin k → Fin (T + 1) → α) ≃ ((S → α) × (↥Sᶜ → α)) :=
      { toFun := fun ω => (fun p => ω p.val.1 p.val.2, fun p => ω p.val.1 p.val.2)
        invFun := fun fg v s =>
          if h : (v, s) ∈ S then fg.1 ⟨(v, s), h⟩ else fg.2 ⟨(v, s), Finset.mem_compl.mpr h⟩
        left_inv := fun ω => by funext v s; by_cases h : (v, s) ∈ S <;> simp [h]
        right_inv := fun ⟨f, g⟩ => by
          ext ⟨⟨v, s⟩, h⟩
          · simp [h]
          · simp [Finset.mem_compl.mp h] }
    have hprod_split : ∀ fg : (S → α) × (↥Sᶜ → α),
        stackProb μ (equivSplit.symm fg) =
          (∏ p : S, μ p.val.1 (fg.1 p)) * (∏ p : ↥Sᶜ, μ p.val.1 (fg.2 p)) := by
      intro ⟨f, g⟩
      unfold stackProb
      rw [← Fintype.prod_prod_type' (fun v s => μ v (equivSplit.symm (f, g) v s))]
      rw [← Finset.prod_mul_prod_compl S (fun p : Fin k × Fin (T + 1) => μ p.1 (equivSplit.symm (f, g) p.1 p.2))]
      congr 1
      · rw [← Finset.prod_coe_sort S]
        exact Finset.prod_congr rfl fun p _ => by
          rcases p with ⟨⟨v, s⟩, h⟩; dsimp only [equivSplit, Equiv.coe_fn_symm_mk]; rw [dif_pos h]
      · rw [← Finset.prod_coe_sort Sᶜ]
        exact Finset.prod_congr rfl fun p _ => by
          rcases p with ⟨⟨v, s⟩, h⟩; dsimp only [equivSplit, Equiv.coe_fn_symm_mk]; rw [dif_neg (Finset.mem_compl.mp h)]
    let a₀ : α := Classical.arbitrary α
    have hbad_dep : ∀ fg : (S → α) × (↥Sᶜ → α),
        isBad i (fun v => if h : ctr v < T + 1 then equivSplit.symm fg v ⟨ctr v, h⟩ else equivSplit.symm fg v ⟨0, Nat.succ_pos T⟩) =
        isBad i (fun v => if h : v ∈ vbl i then
          fg.1 ⟨(v, ⟨ctr v, by have := hbound v; simp at this; omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩ else a₀) := by
      intro fg; refine hdep i _ _ fun v hv => ?_
      have hlt : ctr v < T + 1 := by have := hbound v; simp at this; omega
      have hmem : (v, ⟨ctr v, hlt⟩) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩
      simp [hlt, hv, equivSplit, hmem]
    have hrest_indep : ∀ (f₁ f₂ : S → α) (g : ↥Sᶜ → α),
        checkSeq vbl isBad (bumpCtr ctr (vbl i)) (equivSplit.symm (f₁, g)) rest =
        checkSeq vbl isBad (bumpCtr ctr (vbl i)) (equivSplit.symm (f₂, g)) rest := by
      have hgen : ∀ (l : List (Fin m)) (c : Fin k → ℕ) (f₁ f₂ : S → α) (g : ↥Sᶜ → α),
          (∀ v ∈ vbl i, ctr v < c v) →
          (∀ v : Fin k, c v + l.length ≤ T + 1) →
          checkSeq vbl isBad c (equivSplit.symm (f₁, g)) l =
          checkSeq vbl isBad c (equivSplit.symm (f₂, g)) l := by
        intro l; induction l with
        | nil => intro _ _ _ _ _ _; rfl
        | cons j js ihj =>
          intro c f₁ f₂ g hc hcb
          simp only [checkSeq]
          have hhead : isBad j (fun v => if h : c v < T + 1 then equivSplit.symm (f₁, g) v ⟨c v, h⟩
                else equivSplit.symm (f₁, g) v ⟨0, Nat.succ_pos T⟩) =
              isBad j (fun v => if h : c v < T + 1 then equivSplit.symm (f₂, g) v ⟨c v, h⟩
                else equivSplit.symm (f₂, g) v ⟨0, Nat.succ_pos T⟩) := by
            refine hdep j _ _ fun v _ => ?_
            have hlt : c v < T + 1 := by have := hcb v; simp at this; omega
            have hnotS : (v, ⟨c v, hlt⟩) ∉ S := by
              intro hm
              have hmem := (Finset.mem_filter.mp hm).2
              have := hc v hmem.1; simp at hmem; omega
            simp [hlt, equivSplit, hnotS]
          have htail := ihj (bumpCtr c (vbl j)) f₁ f₂ g
            (fun v hv => by have := hc v hv; unfold bumpCtr; split_ifs <;> omega)
            (fun v => by have := hcb v; unfold bumpCtr; simp at this ⊢; split_ifs <;> omega)
          rw [hhead, htail]
      intro f₁ f₂ g
      exact hgen rest (bumpCtr ctr (vbl i)) f₁ f₂ g
        (fun v hv => by simp [bumpCtr, hv])
        (fun v => by have := hbound v; unfold bumpCtr; simp at this ⊢; split_ifs <;> omega)
    let fBad : (S → α) → Bool := fun f =>
      isBad i (fun v => if h : v ∈ vbl i then
        f ⟨(v, ⟨ctr v, by have := hbound v; simp at this; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩ else a₀)
    let f0 : S → α := fun _ => a₀
    let gRest : (↥Sᶜ → α) → Bool := fun g =>
      checkSeq vbl isBad (bumpCtr ctr (vbl i)) (equivSplit.symm (f0, g)) rest
    have hsplit_sum :
        ∑ ω : Fin k → Fin (T + 1) → α,
          stackProb μ ω * (if checkSeq vbl isBad ctr ω (i :: rest) then 1 else 0) =
        (∑ f : S → α, (∏ p : S, μ p.val.1 (f p)) * if fBad f then 1 else 0) *
        (∑ g : ↥Sᶜ → α, (∏ p : ↥Sᶜ, μ p.val.1 (g p)) * if gRest g then 1 else 0) := by
      rw [← Equiv.sum_comp equivSplit.symm, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hprod_split (f, g)]
      simp only [checkSeq, hbad_dep (f, g), hrest_indep f f0 g]
      change ((∏ p : S, μ p.val.1 (f p)) * (∏ p : ↥Sᶜ, μ p.val.1 (g p))) *
          (if (fBad f && gRest g) then 1 else 0) = _
      cases fBad f <;> cases gRest g <;> simp <;> ring
    have hfactor1 : ∑ f : S → α, (∏ p : S, μ p.val.1 (f p)) * (if fBad f then 1 else 0) =
        eventBaseProb μ (isBad i) := by
      let eV : (Fin k → α) ≃ ((vbl i → α) × (↥(vbl i)ᶜ → α)) :=
        { toFun := fun x => (fun v => x v.val, fun v => x v.val)
          invFun := fun fg v => if h : v ∈ vbl i then fg.1 ⟨v, h⟩ else fg.2 ⟨v, Finset.mem_compl.mpr h⟩
          left_inv := fun x => by funext v; by_cases h : v ∈ vbl i <;> simp [h]
          right_inv := fun ⟨f, g⟩ => by
            ext ⟨v, h⟩
            · simp [h]
            · simp [Finset.mem_compl.mp h] }
      let eSV : S ≃ vbl i :=
        { toFun := fun p => ⟨p.val.1, (Finset.mem_filter.mp p.property).2.1⟩
          invFun := fun v => ⟨(v.val, ⟨ctr v.val, by have := hbound v.val; simp at this; omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property, rfl⟩⟩
          left_inv := fun ⟨⟨v, s⟩, h⟩ => by
            ext
            · rfl
            · exact (Finset.mem_filter.mp h).2.2.symm
          right_inv := fun ⟨v, h⟩ => rfl }
      unfold eventBaseProb
      rw [← Equiv.sum_comp eV.symm, Fintype.sum_prod_type]
      have hterm : ∀ (u : vbl i → α) (w : ↥(vbl i)ᶜ → α),
          (∏ v : Fin k, μ v (eV.symm (u, w) v)) * (if isBad i (eV.symm (u, w)) then 1 else 0) =
          ((∏ v : vbl i, μ v.val (u v)) * (if isBad i (fun v => if h : v ∈ vbl i then u ⟨v, h⟩ else a₀) then 1 else 0)) *
          (∏ v : ↥(vbl i)ᶜ, μ v.val (w v)) := by
        intro u w
        rw [← Finset.prod_mul_prod_compl (vbl i) (fun v => μ v (eV.symm (u, w) v))]
        have h1 : ∏ v ∈ vbl i, μ v (eV.symm (u, w) v) = ∏ v : vbl i, μ v.val (u v) := by
          rw [← Finset.prod_coe_sort (vbl i)]; exact Finset.prod_congr rfl fun v _ => by simp [eV, v.property]
        have h2 : ∏ v ∈ (vbl i)ᶜ, μ v (eV.symm (u, w) v) = ∏ v : ↥(vbl i)ᶜ, μ v.val (w v) := by
          rw [← Finset.prod_coe_sort (vbl i)ᶜ]
          exact Finset.prod_congr rfl fun v _ => by simp [eV, Finset.mem_compl.mp v.property]
        have h3 : isBad i (eV.symm (u, w)) = isBad i (fun v => if h : v ∈ vbl i then u ⟨v, h⟩ else a₀) :=
          hdep i _ _ fun v hv => by simp [eV, hv]
        rw [h1, h2, h3]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hw1 : ∑ w : ↥(vbl i)ᶜ → α, ∏ v : ↥(vbl i)ᶜ, μ v.val (w v) = 1 := by
        rw [← Fintype.prod_sum fun (v : ↥(vbl i)ᶜ) (a : α) => μ v.val a]
        exact Finset.prod_eq_one fun v _ => hμ_sum v.val
      simp_rw [hw1, mul_one]
      symm
      rw [← Equiv.sum_comp (Equiv.arrowCongr eSV (Equiv.refl α))
        (fun u : vbl i → α => (∏ v : vbl i, μ v.val (u v)) *
          if isBad i (fun v => if h : v ∈ vbl i then u ⟨v, h⟩ else a₀) then 1 else 0)]
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 1
      · rw [← Equiv.prod_comp eSV.symm (fun p : S => μ p.val.1 (f p))]
        exact Finset.prod_congr rfl fun v _ => by
          have hv1 : (eSV.symm v).val.1 = v.val := rfl
          change μ v.val (f (eSV.symm v)) = μ (eSV.symm v).val.1 (f (eSV.symm v))
          rw [hv1]

    have hfactor2 : ∑ g : ↥Sᶜ → α, (∏ p : ↥Sᶜ, μ p.val.1 (g p)) * (if gRest g then 1 else 0) =
        (rest.map fun j => eventBaseProb μ (isBad j)).prod := by
      have hf1 : ∑ f : S → α, ∏ p : S, μ p.val.1 (f p) = 1 := by
        rw [← Fintype.prod_sum fun (p : S) (a : α) => μ p.val.1 a]
        exact Finset.prod_eq_one fun p _ => hμ_sum p.val.1
      calc ∑ g : ↥Sᶜ → α, (∏ p : ↥Sᶜ, μ p.val.1 (g p)) * (if gRest g then 1 else 0)
          = (∑ f : S → α, ∏ p : S, μ p.val.1 (f p)) *
              (∑ g : ↥Sᶜ → α, (∏ p : ↥Sᶜ, μ p.val.1 (g p)) * (if gRest g then 1 else 0)) := by
              rw [hf1, one_mul]
        _ = ∑ ω : Fin k → Fin (T + 1) → α,
              stackProb μ ω * (if checkSeq vbl isBad (bumpCtr ctr (vbl i)) ω rest then 1 else 0) := by
              rw [← Equiv.sum_comp equivSplit.symm, Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [hprod_split (f, g), hrest_indep f f0 g]; dsimp [gRest]; ring
        _ = (rest.map fun j => eventBaseProb μ (isBad j)).prod :=
              ih (bumpCtr ctr (vbl i)) (fun v => by
                have := hbound v; unfold bumpCtr; simp at this ⊢; split_ifs <;> omega)
    rw [hsplit_sum, hfactor1, hfactor2, List.map_cons, List.prod_cons]

/-- Current assignment read from sample stack `ω` at pointers `ctr`. -/
def readStack {k T : ℕ} {α : Type*} (ctr : Fin k → ℕ) (ω : Fin k → Fin (T + 1) → α) (v : Fin k) : α :=
  if h : ctr v < T + 1 then ω v ⟨ctr v, h⟩ else ω v ⟨0, Nat.succ_pos T⟩

/-- Deterministic choice of the first violating event (if any). -/
def pickBad {k m : ℕ} {α : Type*} (isBad : Fin m → (Fin k → α) → Bool) (x : Fin k → α) :
    Option (Fin m) :=
  (List.finRange m).find? fun i => isBad i x

lemma pickBad_some_isBad {k m : ℕ} {α : Type*} (isBad : Fin m → (Fin k → α) → Bool)
    (x : Fin k → α) {i : Fin m} (h : pickBad isBad x = some i) : isBad i x = true := by
  simpa using List.find?_some h

lemma pickBad_none_all_good {k m : ℕ} {α : Type*} (isBad : Fin m → (Fin k → α) → Bool)
    (x : Fin k → α) (h : pickBad isBad x = none) (i : Fin m) : isBad i x = false := by
  have hf := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa using hf

/-- Run Moser–Tardos for up to `steps` resampling steps, returning `(log, finalCtr, halted)`. -/
def mtRun {k m T : ℕ} {α : Type*}
    (vbl : Fin m → Finset (Fin k)) (isBad : Fin m → (Fin k → α) → Bool)
    (ω : Fin k → Fin (T + 1) → α) : ℕ → List (Fin m) × (Fin k → ℕ) × Bool
  | 0 => ([], fun _ => 0, (pickBad isBad (readStack (fun _ => 0) ω)).isNone)
  | steps + 1 =>
      let (log, ctr, _) := mtRun vbl isBad ω steps
      match pickBad isBad (readStack ctr ω) with
      | none => (log, ctr, true)
      | some i =>
          let ctr' := bumpCtr ctr (vbl i)
          (log ++ [i], ctr', (pickBad isBad (readStack ctr' ω)).isNone)

/-- Pointer count `ctr v` after running a prefix log `log` equals `#{q < |log| : v ∈ vbl(log[q])}`. -/
def logCtr {k m : ℕ} (vbl : Fin m → Finset (Fin k)) (log : List (Fin m)) (v : Fin k) : ℕ :=
  (log.filter fun i => v ∈ vbl i).length

lemma logCtr_nil {k m : ℕ} (vbl : Fin m → Finset (Fin k)) (v : Fin k) : logCtr vbl [] v = 0 := rfl

lemma logCtr_append_singleton {k m : ℕ} (vbl : Fin m → Finset (Fin k)) (log : List (Fin m))
    (i : Fin m) (v : Fin k) :
    logCtr vbl (log ++ [i]) v = bumpCtr (logCtr vbl log) (vbl i) v := by
  unfold logCtr bumpCtr
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases hv : v ∈ vbl i <;> simp [hv]

lemma mtRun_invariants {k m T : ℕ} {α : Type*}
    (vbl : Fin m → Finset (Fin k)) (isBad : Fin m → (Fin k → α) → Bool)
    (ω : Fin k → Fin (T + 1) → α) :
    ∀ steps : ℕ,
      let r := mtRun vbl isBad ω steps
      r.1.length ≤ steps ∧
      r.2.1 = logCtr vbl r.1 ∧
      (r.2.2 = true → ∀ i : Fin m, isBad i (readStack r.2.1 ω) = false) ∧
      (r.2.2 = false → r.1.length = steps) ∧
      (∀ t (ht : t < r.1.length),
        isBad (r.1[t]) (readStack (logCtr vbl (r.1.take t)) ω) = true) := by
  intro steps; induction steps with
  | zero =>
    refine ⟨le_rfl, by funext v; rfl, ?_, fun _ => rfl, fun t ht => by simp [mtRun] at ht⟩
    intro hh i
    have hnone : pickBad isBad (readStack (fun _ => 0) ω) = none := by
      change (pickBad isBad (readStack (fun _ => 0) ω)).isNone = true at hh
      cases hp : pickBad isBad (readStack (fun _ => 0) ω) <;> simp_all
    exact pickBad_none_all_good isBad _ hnone i
  | succ steps ih =>
    obtain ⟨hlen, hctr, hhalt, hnhalt, hbad⟩ := ih
    rcases hr : mtRun vbl isBad ω steps with ⟨log, ctr, halted⟩
    rw [hr] at hlen hctr hhalt hnhalt hbad
    simp only at hlen hctr hhalt hnhalt hbad
    have hstep_eq : mtRun vbl isBad ω (steps + 1) =
        match pickBad isBad (readStack ctr ω) with
        | none => (log, ctr, true)
        | some i => (log ++ [i], bumpCtr ctr (vbl i), (pickBad isBad (readStack (bumpCtr ctr (vbl i)) ω)).isNone) := by
      simp only [mtRun, hr]
    rw [hstep_eq]
    cases hp : pickBad isBad (readStack ctr ω) with
    | none =>
      dsimp only
      refine ⟨by omega, hctr, fun _ i => pickBad_none_all_good isBad _ hp i, fun hf => (by cases hf), hbad⟩
    | some i =>
      dsimp only
      have hbad_i : isBad i (readStack ctr ω) = true := pickBad_some_isBad isBad _ hp
      have hnot_halt : halted = false := by
        cases halted with
        | false => rfl
        | true => exfalso; have := hhalt rfl i; rw [hbad_i] at this; cases this
      have hlen_eq : log.length = steps := hnhalt hnot_halt
      refine ⟨by simp [hlen_eq], ?_, ?_, fun _ => by simp [hlen_eq], ?_⟩
      · funext v; rw [logCtr_append_singleton, ← hctr]
      · intro hh j
        have hnone : pickBad isBad (readStack (bumpCtr ctr (vbl i)) ω) = none := by
          cases hq : pickBad isBad (readStack (bumpCtr ctr (vbl i)) ω) with
          | none => rfl
          | some _ => simp [hq] at hh
        exact pickBad_none_all_good isBad _ hnone j
      · intro t ht
        rw [List.length_append, List.length_singleton] at ht
        by_cases hlt : t < log.length
        · rw [List.getElem_append_left hlt, List.take_append_of_le_length (le_of_lt hlt)]
          exact hbad t hlt
        · have hteq : t = log.length := by omega
          subst hteq
          simpa [← hctr] using hbad_i

/-- Tagged witness DAG entry `(stepIdx, depth, label)` produced from a log prefix `L[0..t]`. -/
def buildWitnessEntries {k m : ℕ} (vbl : Fin m → Finset (Fin k)) (L : List (Fin m)) (t : ℕ)
    (ht : t < L.length) : List (ℕ × ℕ × Fin m) :=
  let rec go (s : ℕ) (acc : List (ℕ × ℕ × Fin m)) : List (ℕ × ℕ × Fin m) :=
    match s with
    | 0 => acc
    | s' + 1 =>
        let r := s'
        if hr : r < L.length then
          let elig := acc.filter fun e => ¬ Disjoint (vbl (L[r])) (vbl e.2.2)
          match elig.foldl (fun mx e => max mx (e.2.1 + 1)) 0 with
          | 0 => go s' acc
          | d => go s' ((r, d, L[r]) :: acc)
        else go s' acc
  go t [(t, 0, L[t])]

lemma foldl_max_spec {β : Type*} (l : List β) (f : β → ℕ) (init : ℕ) :
    (init ≤ l.foldl (fun mx e => max mx (f e)) init) ∧
    (∀ e ∈ l, f e ≤ l.foldl (fun mx e => max mx (f e)) init) ∧
    (l.foldl (fun mx e => max mx (f e)) init = init ∨
      ∃ e ∈ l, f e = l.foldl (fun mx e => max mx (f e)) init) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => absurd h (List.not_mem_nil), Or.inl rfl⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
    · intro e he; rcases List.mem_cons.mp he with rfl | hmem
      · exact le_trans (le_max_right _ _) h1
      · exact h2 e hmem
    · rcases h3 with heq | ⟨e, hmem, he⟩
      · rcases le_total init (f a) with hle | hge
        · exact Or.inr ⟨a, List.mem_cons_self .., by rw [heq, max_eq_right hle]⟩
        · exact Or.inl (by rw [heq, max_eq_left hge])
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ hmem, he⟩

lemma buildWitnessEntries_go_inv {k m : ℕ} (vbl : Fin m → Finset (Fin k)) (L : List (Fin m))
    (t : ℕ) (ht : t < L.length) :
    ∀ s : ℕ, s ≤ t → ∀ acc : List (ℕ × ℕ × Fin m),
      (t, 0, L[t]) ∈ acc →
      (∀ e ∈ acc, s ≤ e.1 ∧ e.1 ≤ t ∧ ∃ he : e.1 < L.length, e.2.2 = L[e.1]) →
      (acc.map Prod.fst).Nodup →
      (∀ e ∈ acc, e.2.1 ≤ t - s) →
      (∀ e ∈ acc, 0 < e.2.1 → ∃ p ∈ acc, e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧ ¬ Disjoint (vbl e.2.2) (vbl p.2.2)) →
      (∀ e₁ ∈ acc, ∀ e₂ ∈ acc, e₁.1 < e₂.1 → ¬ Disjoint (vbl e₁.2.2) (vbl e₂.2.2) → e₂.2.1 < e₁.2.1) →
      (∀ r : ℕ, s ≤ r → r < t → ∀ (hr : r < L.length),
        (∃ p ∈ acc, r < p.1 ∧ ¬ Disjoint (vbl L[r]) (vbl p.2.2)) →
        ∃ d, (r, d, L[r]) ∈ acc) →
      let out := buildWitnessEntries.go vbl L s acc
      (t, 0, L[t]) ∈ out ∧
      (∀ e ∈ out, e.1 ≤ t ∧ ∃ he : e.1 < L.length, e.2.2 = L[e.1]) ∧
      (out.map Prod.fst).Nodup ∧
      (∀ e ∈ out, e.2.1 ≤ t) ∧
      (∀ e ∈ out, 0 < e.2.1 → ∃ p ∈ out, e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧ ¬ Disjoint (vbl e.2.2) (vbl p.2.2)) ∧
      (∀ e₁ ∈ out, ∀ e₂ ∈ out, e₁.1 < e₂.1 → ¬ Disjoint (vbl e₁.2.2) (vbl e₂.2.2) → e₂.2.1 < e₁.2.1) ∧
      (∀ r : ℕ, r < t → ∀ (hr : r < L.length),
        (∃ p ∈ out, r < p.1 ∧ ¬ Disjoint (vbl L[r]) (vbl p.2.2)) →
        ∃ d, (r, d, L[r]) ∈ out) := by
  intro s; induction s with
  | zero =>
    intro _ acc hroot hmem hnd hdep hpar hord hcov
    exact ⟨hroot, fun e he => (hmem e he).2, hnd, fun e he => by have := hdep e he; omega,
      hpar, hord, fun r hrt hr hex => hcov r (Nat.zero_le r) hrt hr hex⟩
  | succ s ih =>
    intro hst acc hroot hmem hnd hdep hpar hord hcov
    have hsr : s < L.length := by omega
    simp only [buildWitnessEntries.go, dif_pos hsr]
    let elig := acc.filter fun e => ¬ Disjoint (vbl L[s]) (vbl e.2.2)
    obtain ⟨_, hmx_ge, hmx_eq⟩ := foldl_max_spec elig (fun e => e.2.1 + 1) 0
    cases hmx : elig.foldl (fun a e => max a (e.2.1 + 1)) 0 with
    | zero =>
      have helig_empty : elig = [] := by
        cases hcons : elig with
        | nil => rfl
        | cons e es =>
          have hm : e ∈ elig := by rw [hcons]; exact List.mem_cons_self ..
          have := hmx_ge e hm; rw [hmx] at this; omega
      refine ih (by omega) acc hroot
        (fun e he => ⟨by have := (hmem e he).1; omega, (hmem e he).2⟩) hnd
        (fun e he => by have := hdep e he; omega) hpar hord ?_
      intro r hr1 hr2 hr3 hex
      by_cases hrs : r = s
      · subst hrs
        rcases hex with ⟨p, hp, _, hndj⟩
        have hpe : p ∈ elig := List.mem_filter.mpr ⟨hp, by simpa using hndj⟩
        rw [helig_empty] at hpe; cases hpe
      · exact hcov r (by omega) hr2 hr3 hex
    | succ d0 =>
      have hmx_pos : ∃ p ∈ elig, p.2.1 + 1 = d0 + 1 := by
        rcases hmx_eq with hz | ⟨p, hp, hp_eq⟩
        · rw [hmx] at hz; cases hz
        · exact ⟨p, hp, by rw [hp_eq, hmx]⟩
      rcases hmx_pos with ⟨p₀, hp₀_elig, hp₀_d⟩
      have hp₀_acc : p₀ ∈ acc := (List.mem_filter.mp hp₀_elig).1
      have hp₀_ndj : ¬ Disjoint (vbl L[s]) (vbl p₀.2.2) := by
        simpa using (List.mem_filter.mp hp₀_elig).2
      have hs_not_in : s ∉ acc.map Prod.fst := fun hm => by
        rcases List.mem_map.mp hm with ⟨e, he, hfe⟩
        have := (hmem e he).1; omega
      let acc' := (s, d0 + 1, L[s]) :: acc
      refine ih (by omega) acc' (List.mem_cons_of_mem _ hroot) ?_ ?_ ?_ ?_ ?_ ?_
      · intro e he; rcases List.mem_cons.mp he with rfl | h
        · exact ⟨le_rfl, by omega, hsr, rfl⟩
        · exact ⟨by have := (hmem e h).1; omega, (hmem e h).2⟩
      · exact List.nodup_cons.mpr ⟨hs_not_in, hnd⟩
      · intro e he; rcases List.mem_cons.mp he with rfl | h
        · have := hdep p₀ hp₀_acc; dsimp only; omega
        · have := hdep e h; omega
      · intro e he hpos; rcases List.mem_cons.mp he with rfl | h
        · exact ⟨p₀, List.mem_cons_of_mem _ hp₀_acc, by have := (hmem p₀ hp₀_acc).1; omega, hp₀_d, hp₀_ndj⟩
        · rcases hpar e h hpos with ⟨p, hp, hp1, hp2, hp3⟩
          exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2, hp3⟩
      · intro e₁ h₁ e₂ h₂ hlt hndj
        rcases List.mem_cons.mp h₁ with rfl | h1a <;> rcases List.mem_cons.mp h₂ with rfl | h2a
        · omega
        · have hp_e : e₂ ∈ elig := List.mem_filter.mpr ⟨h2a, by simpa using hndj⟩
          have hge := hmx_ge e₂ hp_e; rw [hmx] at hge; dsimp only; omega
        · have := (hmem e₁ h1a).1; omega
        · exact hord e₁ h1a e₂ h2a hlt hndj
      · intro r hr1 hr2 hr3 hex
        by_cases hrs : r = s
        · subst hrs; exact ⟨d0 + 1, List.mem_cons_self ..⟩
        · rcases hex with ⟨p, hp, hpr, hndj⟩
          rcases List.mem_cons.mp hp with rfl | hpa
          · omega
          · rcases hcov r (by omega) hr2 hr3 ⟨p, hpa, hpr, hndj⟩ with ⟨d, hd⟩
            exact ⟨d, List.mem_cons_of_mem _ hd⟩

/-- Assign each non-root entry `e` a single unique parent `assignParent e`. -/
noncomputable def assignParent {k m : ℕ} (vbl : Fin m → Finset (Fin k))
    (entries : List (ℕ × ℕ × Fin m)) (e : ℕ × ℕ × Fin m) : Option (ℕ × ℕ × Fin m) :=
  (entries.filter fun p => e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧ ¬ Disjoint (vbl e.2.2) (vbl p.2.2)).head?

noncomputable def buildTreeAtFrom {k m : ℕ} (vbl : Fin m → Finset (Fin k))
    (entries : List (ℕ × ℕ × Fin m)) : ∀ (h : ℕ) (root : ℕ × ℕ × Fin m), TreeAt m h
  | 0, root => root.2.2
  | h + 1, root =>
      (root.2.2, fun j =>
        match (entries.filter fun e => e.2.2 = j ∧ assignParent vbl entries e = some root).head? with
        | none => none
        | some c => some (buildTreeAtFrom vbl entries h c))

noncomputable def descList {k m : ℕ} (vbl : Fin m → Finset (Fin k))
    (entries : List (ℕ × ℕ × Fin m)) : ℕ → (ℕ × ℕ × Fin m) → List (ℕ × ℕ × Fin m)
  | 0, u => [u]
  | d + 1, u => (List.finRange m).flatMap fun j =>
      match (entries.filter fun e => e.2.2 = j ∧ assignParent vbl entries e = some u).head? with
      | none => []
      | some c => descList vbl entries d c

/-- **Exact Bijection**: `nodesAtDepth (buildTreeAtFrom vbl entries h root)` equals the labels of
    all descendants of `root` at relative depth `d` (with exact multiplicities!). -/
lemma buildTreeAtFrom_nodes_eq_filter {k m H : ℕ} (vbl : Fin m → Finset (Fin k))
    (entries : List (ℕ × ℕ × Fin m)) (hnd : (entries.map Prod.fst).Nodup)
    (hdisj : ∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 →
      Disjoint (vbl e₁.2.2) (vbl e₂.2.2))
    (hpar : ∀ e ∈ entries, 0 < e.2.1 →
      ∃ p ∈ entries, e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧ ¬ Disjoint (vbl e.2.2) (vbl p.2.2))
    (hnonempty : ∀ e ∈ entries, (vbl e.2.2).Nonempty)
    (huniq_zero : ∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.1 = 0 → e₂.2.1 = 0 → e₁ = e₂)
    (hmaxd : ∀ e ∈ entries, e.2.1 ≤ H)
    {root : ℕ × ℕ × Fin m} (hr_mem : root ∈ entries) (hr_d : root.2.1 = 0) :
    (∀ d : ℕ, (nodesAtDepth (buildTreeAtFrom vbl entries H root) d).Perm
      ((entries.filter fun e => e.2.1 = d).map fun e => e.2.2)) ∧
    isValidTreeAt
      (fun i => Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (vbl i) (vbl j))
      root.2.2 (buildTreeAtFrom vbl entries H root) := by
  let Γ : Fin m → Finset (Fin m) := fun i =>
    Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (vbl i) (vbl j)
  have hassign_some : ∀ e ∈ entries, 0 < e.2.1 →
      ∃ p ∈ entries, assignParent vbl entries e = some p ∧
        e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧ ¬ Disjoint (vbl e.2.2) (vbl p.2.2) := by
    intro e he hpos
    have hne : (entries.filter fun p => e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧
        ¬ Disjoint (vbl e.2.2) (vbl p.2.2)) ≠ [] := by
      rcases hpar e he hpos with ⟨p, hp, h1, h2, h3⟩
      intro hnil
      have hm : p ∈ entries.filter (fun p => decide (e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧
          ¬ Disjoint (vbl e.2.2) (vbl p.2.2))) := List.mem_filter.mpr ⟨hp, by simpa using ⟨h1, h2, h3⟩⟩
      rw [hnil] at hm; cases hm
    unfold assignParent
    cases hl : entries.filter (fun p => decide (e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧
        ¬ Disjoint (vbl e.2.2) (vbl p.2.2))) with
    | nil => exact absurd hl hne
    | cons p ps =>
      have hm := List.mem_filter.mp (by rw [hl]; exact List.mem_cons_self ..)
      have hp' : e.1 < p.1 ∧ p.2.1 + 1 = e.2.1 ∧ ¬ Disjoint (vbl e.2.2) (vbl p.2.2) := by simpa using hm.2
      exact ⟨p, hm.1, rfl, hp'.1, hp'.2.1, hp'.2.2⟩
  have hchild_unique : ∀ c₁ ∈ entries, ∀ c₂ ∈ entries, ∀ p ∈ entries,
      assignParent vbl entries c₁ = some p → assignParent vbl entries c₂ = some p →
      c₁.2.2 = c₂.2.2 → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ p _ ha₁ ha₂ hlbl
    have hp1 : p.2.1 + 1 = c₁.2.1 := by
      have hm := List.mem_of_mem_head? ha₁
      exact (by simpa using (List.mem_filter.mp hm).2 : c₁.1 < p.1 ∧ p.2.1 + 1 = c₁.2.1 ∧ _).2.1
    have hp2 : p.2.1 + 1 = c₂.2.1 := by
      have hm := List.mem_of_mem_head? ha₂
      exact (by simpa using (List.mem_filter.mp hm).2 : c₂.1 < p.1 ∧ p.2.1 + 1 = c₂.2.1 ∧ _).2.1
    by_contra hne
    have hstep_ne : c₁.1 ≠ c₂.1 := by
      intro hfeq
      exact hne (by
        rcases List.getElem_of_mem h₁ with ⟨i₁, hi₁, rfl⟩
        rcases List.getElem_of_mem h₂ with ⟨i₂, hi₂, rfl⟩
        have hmap : (entries.map Prod.fst)[i₁]'(by simp [hi₁]) =
            (entries.map Prod.fst)[i₂]'(by simp [hi₂]) := by simpa using hfeq
        have hieq : i₁ = i₂ := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, by simp [hi₁]⟩) (a₂ := ⟨i₂, by simp [hi₂]⟩)
            (by simpa using hmap))
        subst hieq; rfl)
    have hdj := hdisj c₁ h₁ c₂ h₂ hstep_ne (hp1.symm.trans hp2)
    rw [hlbl] at hdj
    rcases hnonempty c₂ h₂ with ⟨v, hv⟩
    exact Finset.disjoint_left.mp hdj hv hv
  let descList := M57.descList vbl entries
  have hdesc_depth : ∀ d u, u ∈ entries → ∀ e ∈ descList d u, e ∈ entries ∧ e.2.1 = u.2.1 + d := by
    intro d; induction d with
    | zero => intro u hu e he; simp only [descList, M57.descList, List.mem_singleton] at he; subst he; exact ⟨hu, by omega⟩
    | succ d ihd =>
      intro u _ e he
      simp only [descList, M57.descList, List.mem_flatMap] at he
      rcases he with ⟨j, _, hmem⟩
      cases hh : (entries.filter fun e' => e'.2.2 = j ∧ assignParent vbl entries e' = some u).head? with
      | none => rw [hh] at hmem; cases hmem
      | some c =>
        rw [hh] at hmem
        have hcm := List.mem_filter.mp (List.mem_of_mem_head? hh)
        have hcm2 : c.2.2 = j ∧ assignParent vbl entries c = some u := by simpa using hcm.2
        have hc_d : u.2.1 + 1 = c.2.1 :=
          (by simpa using (List.mem_filter.mp (List.mem_of_mem_head? hcm2.2)).2 :
            c.1 < u.1 ∧ u.2.1 + 1 = c.2.1 ∧ ¬ Disjoint (vbl c.2.2) (vbl u.2.2)).2.1
        obtain ⟨he_m, he_d⟩ := ihd c hcm.1 e hmem
        exact ⟨he_m, by omega⟩
  have hdesc_map : ∀ (h d : ℕ) (u : ℕ × ℕ × Fin m), d ≤ h →
      nodesAtDepth (buildTreeAtFrom vbl entries h u) d = (descList d u).map (fun e => e.2.2) := by
    intro h; induction h with
    | zero =>
      intro d u hd; cases d with
      | zero => simp [nodesAtDepth, buildTreeAtFrom, descList, M57.descList]
      | succ d => omega
    | succ h ihh =>
      intro d u hd
      cases d with
      | zero => simp [nodesAtDepth, buildTreeAtFrom, descList, M57.descList]
      | succ d =>
        simp only [nodesAtDepth, buildTreeAtFrom, descList, M57.descList, List.map_flatMap]
        refine List.flatMap_congr fun j _ => ?_
        cases hh : (entries.filter fun e => e.2.2 = j ∧ assignParent vbl entries e = some u).head? with
        | none => rfl
        | some c => exact ihh d c (by omega)
  have hdesc_gt : ∀ (h d : ℕ) (u : ℕ × ℕ × Fin m), h < d →
      nodesAtDepth (buildTreeAtFrom vbl entries h u) d = [] := by
    intro h; induction h with
    | zero => intro d u hd; cases d with | zero => omega | succ d => rfl
    | succ h ihh =>
      intro d u hd; cases d with
      | zero => omega
      | succ d =>
        simp only [nodesAtDepth, buildTreeAtFrom]
        refine List.flatMap_eq_nil_iff.mpr fun j _ => ?_
        cases (entries.filter fun e => e.2.2 = j ∧ assignParent vbl entries e = some u).head? with
        | none => rfl
        | some c => exact ihh d c (by omega)
  -- `descList d root` is a permutation of `entries.filter (fun e => e.2.1 = d)`!
  have hdesc_nodup : ∀ d u, u ∈ entries → (descList d u).Nodup := by
    intro d; induction d with
    | zero => intro u _; simp [descList, M57.descList]
    | succ d ihd =>
      intro u hu
      simp only [descList, M57.descList]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro j _
        cases hh : (entries.filter fun e => e.2.2 = j ∧ assignParent vbl entries e = some u).head? with
        | none => exact List.nodup_nil
        | some c => exact ihd c (List.mem_filter.mp (List.mem_of_mem_head? hh)).1
      · refine List.Pairwise.imp (fun {j₁ j₂} hne => ?_) (List.nodup_finRange m)
        intro e he₁ he₂
        dsimp only at he₁ he₂
        cases h1 : (entries.filter fun e' => e'.2.2 = j₁ ∧ assignParent vbl entries e' = some u).head? with
        | none => rw [h1] at he₁; cases he₁
        | some c₁ =>
          cases h2 : (entries.filter fun e' => e'.2.2 = j₂ ∧ assignParent vbl entries e' = some u).head? with
          | none => rw [h2] at he₂; cases he₂
          | some c₂ =>
            rw [h1] at he₁; rw [h2] at he₂
            have hc1 := List.mem_filter.mp (List.mem_of_mem_head? h1)
            have hc2 := List.mem_filter.mp (List.mem_of_mem_head? h2)
            have hc1p : c₁.2.2 = j₁ ∧ assignParent vbl entries c₁ = some u := by simpa using hc1.2
            have hc2p : c₂.2.2 = j₂ ∧ assignParent vbl entries c₂ = some u := by simpa using hc2.2
            -- Unique ancestor chain: if `e ∈ descList d c₁` and `e ∈ descList d c₂`, then `c₁ = c₂`!
            have hanc : ∀ s a₁ a₂ x, a₁ ∈ entries → a₂ ∈ entries →
                x ∈ descList s a₁ → x ∈ descList s a₂ → a₁ = a₂ := by
              intro s; induction s with
              | zero => intro a₁ a₂ x _ _ h₁ h₂; simp only [descList, M57.descList, List.mem_singleton] at h₁ h₂; exact h₁.symm.trans h₂
              | succ s ihs =>
                intro a₁ a₂ x _ _ h₁ h₂
                simp only [descList, M57.descList, List.mem_flatMap] at h₁ h₂
                rcases h₁ with ⟨k₁, _, hk₁⟩; rcases h₂ with ⟨k₂, _, hk₂⟩
                cases q1 : (entries.filter fun e' => e'.2.2 = k₁ ∧ assignParent vbl entries e' = some a₁).head? with
                | none => rw [q1] at hk₁; cases hk₁
                | some b₁ =>
                  cases q2 : (entries.filter fun e' => e'.2.2 = k₂ ∧ assignParent vbl entries e' = some a₂).head? with
                  | none => rw [q2] at hk₂; cases hk₂
                  | some b₂ =>
                    rw [q1] at hk₁; rw [q2] at hk₂
                    have hb1 := List.mem_filter.mp (List.mem_of_mem_head? q1)
                    have hb2 := List.mem_filter.mp (List.mem_of_mem_head? q2)
                    have hb1p : b₁.2.2 = k₁ ∧ assignParent vbl entries b₁ = some a₁ := by simpa using hb1.2
                    have hb2p : b₂.2.2 = k₂ ∧ assignParent vbl entries b₂ = some a₂ := by simpa using hb2.2
                    have hbeq : b₁ = b₂ := ihs b₁ b₂ x hb1.1 hb2.1 hk₁ hk₂
                    rw [hbeq] at hb1p
                    exact Option.some.inj (hb1p.2.symm.trans hb2p.2)
            have hceq := hanc d c₁ c₂ e hc1.1 hc2.1 he₁ he₂
            exact hne (hc1p.1.symm.trans (hceq ▸ hc2p.1))
  have hdesc_mem : ∀ d e, e ∈ entries → e.2.1 = d → e ∈ descList d root := by
    intro d; induction d with
    | zero =>
      intro e he hd; simp only [descList, M57.descList, List.mem_singleton]
      exact huniq_zero e he root hr_mem hd hr_d
    | succ d ihd =>
      intro e he hd
      obtain ⟨p, hp, hpa, _, hp_d, _⟩ := hassign_some e he (by omega)
      have hpm : p ∈ descList d root := ihd p hp (by omega)
      -- Follow the parent chain from `root` to `p` and append `e`!
      have hstep : ∀ s u, u ∈ entries → e ∈ entries →
          assignParent vbl entries e = some p → p ∈ descList s u → e ∈ descList (s + 1) u := by
        intro s; induction s with
        | zero =>
          intro u _ he' hpe hp0
          simp only [descList, M57.descList, List.mem_singleton] at hp0; subst hp0
          simp only [descList, M57.descList, List.mem_flatMap]
          refine ⟨e.2.2, List.mem_finRange _, ?_⟩
          cases hh : (entries.filter fun e' => e'.2.2 = e.2.2 ∧ assignParent vbl entries e' = some p).head? with
          | none =>
            have hnil := List.head?_eq_none_iff.mp hh
            have hm : e ∈ entries.filter (fun e' => e'.2.2 = e.2.2 ∧ assignParent vbl entries e' = some p) :=
              List.mem_filter.mpr ⟨he', by simp [hpe]⟩
            rw [hnil] at hm; cases hm
          | some c =>
            have hcm := List.mem_filter.mp (List.mem_of_mem_head? hh)
            have hcmp : c.2.2 = e.2.2 ∧ assignParent vbl entries c = some p := by simpa using hcm.2
            have heq : c = e := hchild_unique c hcm.1 e he' p hp hcmp.2 hpe hcmp.1
            subst heq; simp [descList, M57.descList]
        | succ s ihs =>
          intro u _ he' hpe hpS
          simp only [descList, M57.descList, List.mem_flatMap] at hpS ⊢
          rcases hpS with ⟨j, hj, hmem⟩
          refine ⟨j, hj, ?_⟩
          cases hh : (entries.filter fun e' => e'.2.2 = j ∧ assignParent vbl entries e' = some u).head? with
          | none => rw [hh] at hmem; cases hmem
          | some c => rw [hh] at hmem; exact ihs c (List.mem_filter.mp (List.mem_of_mem_head? hh)).1 he' hpe hmem
      exact hstep d root hr_mem he hpa hpm
  have hperm_d : ∀ d : ℕ, (nodesAtDepth (buildTreeAtFrom vbl entries H root) d).Perm
      ((entries.filter fun e => e.2.1 = d).map fun e => e.2.2) := by
    intro d
    by_cases hdh : d ≤ H
    · rw [hdesc_map H d root hdh]
      have hfilt_nd : (entries.filter fun e => e.2.1 = d).Nodup :=
        (hnd.of_map Prod.fst).filter _
      have hset : (descList d root).Perm (entries.filter fun e => e.2.1 = d) := by
        refine (List.perm_ext_iff_of_nodup (hdesc_nodup d root hr_mem) hfilt_nd).mpr fun e => ?_
        constructor
        · intro he
          obtain ⟨h1, h2⟩ := hdesc_depth d root hr_mem e he
          exact List.mem_filter.mpr ⟨h1, by simpa using (by omega : e.2.1 = d)⟩
        · intro he
          have hm := List.mem_filter.mp he
          exact hdesc_mem d e hm.1 (by simpa using hm.2)
      exact hset.map _
    · rw [hdesc_gt H d root (by omega)]
      have hemp : entries.filter (fun e => e.2.1 = d) = [] :=
        List.filter_eq_nil_iff.mpr fun e he => by have := hmaxd e he; simp; omega
      simp [hemp]
  have hvalid : ∀ (h : ℕ) (u : ℕ × ℕ × Fin m), u ∈ entries → isValidTreeAt Γ u.2.2 (buildTreeAtFrom vbl entries h u) := by
    intro h; induction h with
    | zero => intro u _; rfl
    | succ h ihh =>
      intro u _
      refine ⟨rfl, fun j => ?_⟩
      dsimp [buildTreeAtFrom]
      cases hh : (entries.filter fun e => e.2.2 = j ∧ assignParent vbl entries e = some u).head? with
      | none => trivial
      | some c =>
        have hcm := List.mem_filter.mp (List.mem_of_mem_head? hh)
        have hcm2 : c.2.2 = j ∧ assignParent vbl entries c = some u := by simpa using hcm.2
        have hndj : ¬ Disjoint (vbl c.2.2) (vbl u.2.2) :=
          (by simpa using (List.mem_filter.mp (List.mem_of_mem_head? hcm2.2)).2 : c.1 < u.1 ∧ u.2.1 + 1 = c.2.1 ∧ _).2.2
        refine ⟨?_, by rw [← hcm2.1]; exact ihh c hcm.1⟩
        by_cases hji : j = u.2.2
        · subst hji; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, ?_⟩)
          rw [← hcm2.1]; exact fun hd => hndj hd.symm
  exact ⟨hperm_d, hvalid H root hr_mem⟩

/-- **Theorem 4 (`moser_tardos_lll_entropy_compression`)** (`M57 × M52`):
    Constructive **Moser–Tardos (2010) Resampling Algorithm** on finite independent product
    variables under asymmetric & symmetric Lovász Local Lemma (`e p_max (d + 1) ≤ 1`),
    proving exact witness-tree coupling, expected resampling bound `𝔼[N_i] ≤ 1 / d` (and
    `x_i / (1 - x_i)` asymmetric, `p_max / (1 - p_max)` for `d = 0`), finite-horizon halting
    probability `≥ 1 - m / (d T)` with valid output avoiding all bad events (closing `M-17`'s
    algorithmic LLL gap!). -/
theorem moser_tardos_lll_entropy_compression {k m : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α]
    (μ : Fin k → α → ℝ) (hμ_nn : ∀ v a, 0 ≤ μ v a) (hμ_sum : ∀ v, ∑ a : α, μ v a = 1)
    (vbl : Fin m → Finset (Fin k))
    (isBad : Fin m → (Fin k → α) → Bool)
    (hdep : ∀ i x y, (∀ v ∈ vbl i, x v = y v) → isBad i x = isBad i y) :
    let Γ : Fin m → Finset (Fin m) := fun i =>
      Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (vbl i) (vbl j)
    let p : Fin m → ℝ := fun i => eventBaseProb μ (isBad i)
    -- (1) Asymmetric Moser–Tardos expected resamplings `𝔼[N_i] ≤ x_i / (1 - x_i)` for ALL horizons `T`
    (∀ (x : Fin m → ℝ), (∀ i, 0 ≤ x i) → (∀ i, x i < 1) →
      (∀ i, p i ≤ x i * ∏ j ∈ Γ i, (1 - x j)) →
      ∀ (T : ℕ) (i : Fin m),
        ∑ ω : Fin k → Fin (T + 1) → α,
          stackProb μ ω * (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ) ≤ x i / (1 - x i)) ∧
    -- (2) Symmetric Moser–Tardos (`e p_max (d + 1) ≤ 1`, matching `M52.symmetric_lll`!):
    --     `𝔼[N_i] ≤ 1 / d` (for `d ≥ 1`), halting prob `≥ 1 - m / (d T)`, & valid output avoiding all bad events!
    (∀ (d : ℕ) (pmax : ℝ), 1 ≤ d → (∀ i, (Γ i).card ≤ d) → (∀ i, p i ≤ pmax) →
      Real.exp 1 * pmax * ((d : ℝ) + 1) ≤ 1 →
      ∀ (T : ℕ), 1 ≤ T →
        (∀ i : Fin m,
          ∑ ω : Fin k → Fin (T + 1) → α,
            stackProb μ ω * (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ) ≤ 1 / (d : ℝ)) ∧
        (1 - (m : ℝ) / ((d : ℝ) * (T : ℝ)) ≤
          ∑ ω : Fin k → Fin (T + 1) → α,
            stackProb μ ω * (if (mtRun vbl isBad ω T).2.2 then 1 else 0)) ∧
        (∀ ω : Fin k → Fin (T + 1) → α, (mtRun vbl isBad ω T).2.2 = true →
          ∀ i : Fin m, isBad i (readStack (mtRun vbl isBad ω T).2.1 ω) = false)) ∧
    -- (3) Independent case `d = 0` (`e p_max ≤ 1`): `𝔼[N_i] ≤ p_max / (1 - p_max)`
    (∀ (pmax : ℝ), (∀ i, Γ i = ∅) → (∀ i, p i ≤ pmax) →
      Real.exp 1 * pmax ≤ 1 →
      ∀ (T : ℕ) (i : Fin m),
        ∑ ω : Fin k → Fin (T + 1) → α,
          stackProb μ ω * (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ) ≤ pmax / (1 - pmax)) := by
  intro Γ p
  have hp_nn : ∀ i, 0 ≤ p i := fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun v _ => hμ_nn v (x v)) (by split_ifs <;> norm_num)
  have hstack_nn : ∀ {T : ℕ} (ω : Fin k → Fin (T + 1) → α), 0 ≤ stackProb μ ω :=
    fun ω => Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun s _ => hμ_nn v (ω v s)
  have hnotmem : ∀ i, i ∉ Γ i := fun i hi => (Finset.mem_filter.mp hi).2.1 rfl
  have hasym : ∀ (x : Fin m → ℝ), (∀ i, 0 ≤ x i) → (∀ i, x i < 1) →
      (∀ i, p i ≤ x i * ∏ j ∈ Γ i, (1 - x j)) →
      ∀ (T : ℕ) (i : Fin m),
        ∑ ω : Fin k → Fin (T + 1) → α,
          stackProb μ ω * (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ) ≤ x i / (1 - x i) := by
    intro x hx_nn hx_lt hcond T i
    classical
    -- Empty-variable bad event has `p i < 1`, hence `isBad i ≡ false`, so `count i = 0`!
    have hvbl_ne : ∀ j : Fin m, p j < 1 → ∀ y : Fin k → α, isBad j y = true → (vbl j).Nonempty := by
      intro j hpj y hy
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall : ∀ z : Fin k → α, isBad j z = true := fun z => by
        rw [← hy]; exact hdep j z y fun v hv => by rw [hemp] at hv; exact absurd hv (Finset.notMem_empty v)
      have hp1 : p j = 1 := by
        dsimp [p]; unfold eventBaseProb
        simp_rw [hall, ite_true, mul_one]
        rw [← Fintype.prod_sum fun v a => μ v a]; simp [hμ_sum]
      linarith
    have hp_lt1 : ∀ j : Fin m, p j < 1 := fun j => by
      have hpl1 : ∏ q ∈ Γ j, (1 - x q) ≤ 1 :=
        Finset.prod_le_one (fun q _ => by linarith [hx_lt q]) (fun q _ => by linarith [hx_nn q])
      have := hcond j; nlinarith [hx_nn j, hx_lt j]
    -- Pointwise witness-tree injection bound for every `ω`:
    let properFin := (Finset.univ : Finset (TreeAt m T)).filter (isProperTreeAt (T := T) vbl Γ i)
    have hpt : ∀ ω : Fin k → Fin (T + 1) → α,
        ((mtRun vbl isBad ω T).1.count i : ℕ) ≤
        (properFin.filter fun τ => checkSeq vbl isBad (fun _ => 0) ω (flattenTreeAt τ)).card := by
      intro ω
      obtain ⟨hlen, _, _, _, hbad⟩ := mtRun_invariants vbl isBad ω T
      let L := (mtRun vbl isBad ω T).1
      let occ : Finset (Fin L.length) := Finset.univ.filter fun t => L[t.val] = i
      have hocc_card : occ.card = L.count i := by
        rw [List.count_eq_length_filter]
        have hlist : ∀ (xs : List (Fin m)),
            (Finset.univ.filter fun t : Fin xs.length => xs[t.val] = i).card =
              (xs.filter (· == i)).length := by
          intro xs; induction xs with
          | nil => simp
          | cons b bs ihs =>
            rw [List.filter_cons]
            have huniv : (Finset.univ : Finset (Fin (bs.length + 1))) =
                insert 0 (Finset.univ.image Fin.succ) := by
              ext j; refine Fin.cases ?_ ?_ j <;> simp
            have h0n : (0 : Fin (bs.length + 1)) ∉ Finset.univ.image Fin.succ := by simp
            change (Finset.univ.filter fun t : Fin (bs.length + 1) => (b :: bs)[t.val] = i).card = _
            rw [huniv, Finset.filter_insert, Finset.filter_image]
            by_cases hbi : b = i
            · rw [if_pos (by simpa using hbi), Finset.card_insert_of_notMem (fun hm => h0n (by
                rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
                exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)),
                Finset.card_image_of_injective _ (Fin.succ_injective _)]
              simp only [List.length_cons, beq_iff_eq, hbi, ↓reduceIte, add_comm]
              exact congrArg (1 + ·) ihs
            · rw [if_neg (by simpa using hbi), Finset.card_image_of_injective _ (Fin.succ_injective _)]
              simp only [beq_iff_eq, hbi, ↓reduceIte]; exact ihs
        exact hlist L
      rw [← hocc_card]
      -- Build map `f : occ → properFin.filter (checkSeq ...)` using `buildTreeAtFrom`!
      let mkEntries (t : Fin L.length) := buildWitnessEntries vbl L t.val t.isLt
      let mkTree (t : Fin L.length) : TreeAt m T := buildTreeAtFrom vbl (mkEntries t) T (t.val, 0, L[t.val])
      have hent_props : ∀ t : Fin L.length,
          let E := mkEntries t
          (t.val, 0, L[t.val]) ∈ E ∧
          (∀ e ∈ E, e.1 ≤ t.val ∧ ∃ he : e.1 < L.length, e.2.2 = L[e.1]) ∧
          (E.map Prod.fst).Nodup ∧
          (∀ e ∈ E, e.2.1 ≤ t.val) ∧
          (∀ e ∈ E, 0 < e.2.1 → ∃ q ∈ E, e.1 < q.1 ∧ q.2.1 + 1 = e.2.1 ∧ ¬ Disjoint (vbl e.2.2) (vbl q.2.2)) ∧
          (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 < e₂.1 → ¬ Disjoint (vbl e₁.2.2) (vbl e₂.2.2) → e₂.2.1 < e₁.2.1) ∧
          (∀ r : ℕ, r < t.val → ∀ (hr : r < L.length),
            (∃ q ∈ E, r < q.1 ∧ ¬ Disjoint (vbl L[r]) (vbl q.2.2)) →
            ∃ d, (r, d, L[r]) ∈ E) := by
        intro t
        exact buildWitnessEntries_go_inv vbl L t.val t.isLt t.val le_rfl [(t.val, 0, L[t.val])]
          (List.mem_cons_self ..)
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨le_rfl, le_rfl, t.isLt, rfl⟩)
          (by simp)
          (fun e he => by simp only [List.mem_singleton] at he; subst he; dsimp only; omega)
          (fun e he hp => by simp only [List.mem_singleton] at he; subst he; dsimp only at hp; omega)
          (fun e₁ h₁ e₂ h₂ hlt => by simp only [List.mem_singleton] at h₁ h₂; subst h₁; subst h₂; omega)
          (fun r h1 h2 => by omega)
      have htree_mem : ∀ t ∈ occ, mkTree t ∈ properFin.filter fun τ =>
          checkSeq vbl isBad (fun _ => 0) ω (flattenTreeAt τ) := by
        intro t ht
        have hti : L[t.val] = i := (Finset.mem_filter.mp ht).2
        obtain ⟨hroot, hmem, hnd, hdepth, hpar, hord, hcov⟩ := hent_props t
        have hdisj : ∀ e₁ ∈ mkEntries t, ∀ e₂ ∈ mkEntries t, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 →
            Disjoint (vbl e₁.2.2) (vbl e₂.2.2) := by
          intro e₁ h₁ e₂ h₂ hne hd
          by_contra hndj
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hord e₁ h₁ e₂ h₂ hlt hndj; omega
          · have := hord e₂ h₂ e₁ h₁ hgt (fun h => hndj h.symm); omega
        have hne : ∀ e ∈ mkEntries t, (vbl e.2.2).Nonempty := by
          intro e he
          obtain ⟨_, he_lt, he_lbl⟩ := hmem e he
          rw [he_lbl]
          exact hvbl_ne L[e.1] (hp_lt1 _) _ (hbad e.1 he_lt)
        have huniq0 : ∀ e₁ ∈ mkEntries t, ∀ e₂ ∈ mkEntries t, e₁.2.1 = 0 → e₂.2.1 = 0 → e₁ = e₂ := by
          intro e₁ h₁ e₂ h₂ hz1 hz2
          -- Any entry with `e.1 < t.val` and `e.2.1 = 0` contradicts `e.2.1 > 0`! Wait: check `go`!
          have h0_eq : ∀ e ∈ mkEntries t, e.2.1 = 0 → e.1 = t.val := by
            intro e he hz
            -- Prove `e.2.1 = 0 → e = (t, 0, L[t])` directly by induction on `go`!
            have hgo0 : ∀ s acc, (∀ x ∈ acc, x.2.1 = 0 → x.1 = t.val) →
                ∀ x ∈ buildWitnessEntries.go vbl L s acc, x.2.1 = 0 → x.1 = t.val := by
              intro s; induction s with
              | zero => intro acc h; exact h
              | succ s ihs =>
                intro acc h; simp only [buildWitnessEntries.go]
                split_ifs with hr
                · cases hmx : (acc.filter fun e => ¬ Disjoint (vbl L[s]) (vbl e.2.2)).foldl
                      (fun mx e => max mx (e.2.1 + 1)) 0 with
                  | zero => exact ihs acc h
                  | succ d0 =>
                    exact ihs _ (fun x hx hx0 => by
                      rcases List.mem_cons.mp hx with rfl | ha
                      · dsimp only at hx0; omega
                      · exact h x ha hx0)
                · exact ihs acc h
            exact hgo0 t.val [(t.val, 0, L[t.val])]
              (fun x hx _ => by simp only [List.mem_singleton] at hx; subst hx; rfl) e he hz
          have hs1 := h0_eq e₁ h₁ hz1; have hs2 := h0_eq e₂ h₂ hz2
          obtain ⟨_, he1, hl1⟩ := hmem e₁ h₁; obtain ⟨_, he2, hl2⟩ := hmem e₂ h₂
          have heq_lbl : e₁.2.2 = e₂.2.2 := by rw [hl1, hl2]; simp [hs1, hs2]
          exact Prod.ext (hs1.trans hs2.symm) (Prod.ext (hz1.trans hz2.symm) heq_lbl)
        obtain ⟨hperm_d, hval⟩ := buildTreeAtFrom_nodes_eq_filter (H := T) vbl (mkEntries t) hnd hdisj hpar hne huniq0
          (fun e he => by have h1 := hdepth e he; have h2 := t.isLt; change L.length ≤ T at hlen; omega) hroot rfl
        have hperm_flat : (flattenTreeAt (mkTree t)).Perm
            (((List.range (T + 1)).reverse.flatMap fun d => (mkEntries t).filter fun e => e.2.1 = d).map fun e => e.2.2) := by
          unfold flattenTreeAt
          rw [List.map_flatMap]
          refine List.Perm.flatMap_left _ ?_
          intro d _
          exact hperm_d d
        have hflat_nodup_e : (((List.range (T + 1)).reverse.flatMap fun d =>
            (mkEntries t).filter fun e => e.2.1 = d)).Perm (mkEntries t) := by
          have hnd_e : (mkEntries t).Nodup := hnd.of_map Prod.fst
          have hnd_l : ((List.range (T + 1)).reverse.flatMap fun d =>
              (mkEntries t).filter fun e => e.2.1 = d).Nodup := by
            refine List.nodup_flatMap.mpr ⟨fun d _ => hnd_e.filter _, ?_⟩
            refine List.Pairwise.imp (fun {d₁ d₂} hne e h1 h2 =>
              hne (((by simpa using (List.mem_filter.mp h1).2 : e.2.1 = d₁).symm.trans
                (by simpa using (List.mem_filter.mp h2).2 : e.2.1 = d₂))))
              (List.nodup_reverse.mpr List.nodup_range)
          refine (List.perm_ext_iff_of_nodup hnd_l hnd_e).mpr fun e => ?_
          simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_filter, beq_iff_eq]
          constructor
          · rintro ⟨_, _, hm, _⟩; exact hm
          · intro hm; exact ⟨e.2.1, by have h1 := hdepth e hm; have h2 := t.isLt; change L.length ≤ T at hlen; omega, hm, by simp⟩
        have hsize : treeSize (mkTree t) ≤ T := by
          rw [← flattenTreeAt_length, hperm_flat.length_eq, List.length_map, hflat_nodup_e.length_eq]
          have hsub : ((mkEntries t).map Prod.fst).toFinset ⊆ Finset.range (t.val + 1) := by
            intro s hs
            rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨e, he, rfl⟩
            exact Finset.mem_range.mpr (by have := (hmem e he).1; omega)
          calc (mkEntries t).length = ((mkEntries t).map Prod.fst).length := by simp
            _ = ((mkEntries t).map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
            _ ≤ (Finset.range (t.val + 1)).card := Finset.card_le_card hsub
            _ = t.val + 1 := Finset.card_range _
            _ ≤ T := by have h2 := t.isLt; change L.length ≤ T at hlen; omega
        have hpair : ∀ d : ℕ, (nodesAtDepth (mkTree t) d).Pairwise fun a b => Disjoint (vbl a) (vbl b) := by
          intro d
          have hpw_e : ((mkEntries t).filter fun e => e.2.1 = d).Pairwise fun e₁ e₂ => Disjoint (vbl e₁.2.2) (vbl e₂.2.2) := by
            have hpw_fst : ((mkEntries t).filter fun e => e.2.1 = d).Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 :=
              (List.pairwise_map.mp hnd).filter _
            refine List.Pairwise.imp_of_mem (fun {e₁ e₂} h1 h2 hne =>
              hdisj e₁ (List.mem_filter.mp h1).1 e₂ (List.mem_filter.mp h2).1 hne
                ((by simpa using (List.mem_filter.mp h1).2 : e₁.2.1 = d).trans
                  (by simpa using (List.mem_filter.mp h2).2 : e₂.2.1 = d).symm)) hpw_fst
          have hpw_map : (((mkEntries t).filter fun e => e.2.1 = d).map fun e => e.2.2).Pairwise
              fun a b => Disjoint (vbl a) (vbl b) := List.pairwise_map.mpr hpw_e
          exact (hperm_d d).pairwise_iff (fun {_ _} h => h.symm) |>.mpr hpw_map
        -- EXACT COUPLING: `checkSeq vbl isBad 0 ω (flattenTreeAt (mkTree t)) = true`!
        have hcheck : checkSeq vbl isBad (fun _ => 0) ω (flattenTreeAt (mkTree t)) = true := by
          -- Prove directly by induction on `ds = (List.range (T + 1)).reverse`!
          have hlevel_check : ∀ (ds : List ℕ) (seen : Finset ℕ) (ctr : Fin k → ℕ),
              ds.Nodup →
              ds.Pairwise (· > ·) →
              (∀ d ∈ ds, d ∉ seen) →
              (∀ d ∈ seen, ∀ d' ∈ ds, d' < d) →
              (∀ d, d ∉ seen → d ∉ ds → d ≤ T → False) →
              (∀ v : Fin k, ctr v = ((mkEntries t).filter fun q => q.2.1 ∈ seen ∧ v ∈ vbl q.2.2).length) →
              checkSeq vbl isBad ctr ω (ds.flatMap (nodesAtDepth (mkTree t))) = true := by
            intro ds; induction ds with
            | nil => intro _ _ _ _ _ _ _ _; rfl
            | cons d ds ihd =>
              intro seen ctr hds_nd hds_pw hnotseen hlt_seen hcov_d hctr_eq
              simp only [List.flatMap_cons]
              -- Prove appending a single level `l` whose `vbl` are pairwise disjoint checks every entry!
              have hcheck_app : ∀ (l₁ l₂ : List (Fin m)) (c : Fin k → ℕ),
                  checkSeq vbl isBad c ω (l₁ ++ l₂) =
                  (checkSeq vbl isBad c ω l₁ &&
                   checkSeq vbl isBad (fun v => c v + (l₁.filter fun j => v ∈ vbl j).length) ω l₂) := by
                intro l₁; induction l₁ with
                | nil => intro l₂ c; simp [checkSeq]
                | cons a as iha =>
                  intro l₂ c
                  simp only [List.cons_append, checkSeq, Bool.and_assoc, iha, List.filter_cons]
                  have hc : (fun v => bumpCtr c (vbl a) v + (as.filter fun j => v ∈ vbl j).length) =
                      (fun v => c v + (if decide (v ∈ vbl a) = true then a :: as.filter fun j => v ∈ vbl j
                        else as.filter fun j => v ∈ vbl j).length) := by
                    funext v; unfold bumpCtr; split_ifs <;> simp <;> omega
                  rw [hc]
              rw [hcheck_app]
              have hlevel_ok : ∀ (es : List (ℕ × ℕ × Fin m)) (c : Fin k → ℕ),
                  (∀ e ∈ es, e ∈ mkEntries t ∧ e.2.1 = d) →
                  es.Pairwise (fun e₁ e₂ => Disjoint (vbl e₁.2.2) (vbl e₂.2.2)) →
                  (∀ e ∈ es, ∀ v ∈ vbl e.2.2, c v = logCtr vbl (L.take e.1) v) →
                  checkSeq vbl isBad c ω (es.map fun e => e.2.2) = true := by
                intro es; induction es with
                | nil => intro _ _ _ _; rfl
                | cons e es ihe =>
                  intro c hmem_e hpw_e hc_e
                  simp only [List.map_cons, checkSeq, Bool.and_eq_true]
                  have he_m := (hmem_e e (List.mem_cons_self ..)).1
                  obtain ⟨_, he_lt, he_lbl⟩ := hmem e he_m
                  constructor
                  · have hread : isBad e.2.2 (readStack c ω) = isBad e.2.2 (readStack (logCtr vbl (L.take e.1)) ω) := by
                      refine hdep e.2.2 _ _ fun v hv => ?_
                      simp only [readStack, hc_e e (List.mem_cons_self ..) v hv]
                    change isBad e.2.2 (readStack c ω) = true
                    rw [hread, he_lbl]; exact hbad e.1 he_lt
                  · refine ihe (bumpCtr c (vbl e.2.2))
                      (fun e' h' => hmem_e e' (List.mem_cons_of_mem _ h'))
                      (List.pairwise_cons.mp hpw_e).2 ?_
                    intro e' he' v hv
                    have hndj := (List.pairwise_cons.mp hpw_e).1 e' he'
                    have hnotv : v ∉ vbl e.2.2 := fun hve => Finset.disjoint_left.mp hndj hve hv
                    simp [bumpCtr, hnotv, hc_e e' (List.mem_cons_of_mem _ he') v hv]
              -- Now apply `hlevel_ok` to `nodesAtDepth (mkTree t) d` using `(hperm_d d)`!
              have hnod_ok : checkSeq vbl isBad ctr ω (nodesAtDepth (mkTree t) d) = true := by
                have hperm_es : (nodesAtDepth (mkTree t) d).Perm
                    (((mkEntries t).filter fun e => e.2.1 = d).map fun e => e.2.2) := hperm_d d
                -- Rewrite `checkSeq` invariance under permutation of pairwise-disjoint list!
                have hperm_chk : ∀ {l₁ l₂ : List (Fin m)} (c : Fin k → ℕ),
                    l₁.Perm l₂ → l₂.Pairwise (fun a b => Disjoint (vbl a) (vbl b)) →
                    checkSeq vbl isBad c ω l₁ = checkSeq vbl isBad c ω l₂ := by
                  intro l₁ l₂ c hp
                  induction hp generalizing c with
                  | nil => intro _; rfl
                  | cons a _ ihp =>
                    intro hpw; simp only [checkSeq]
                    rw [ihp _ (List.pairwise_cons.mp hpw).2]
                  | swap a b l =>
                    intro hpw
                    have hab : Disjoint (vbl a) (vbl b) := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
                    simp only [checkSeq, ← Bool.and_assoc]
                    have hr1 : isBad b (readStack c ω) = isBad b (readStack (bumpCtr c (vbl a)) ω) :=
                      hdep b _ _ fun v hv => by
                        have : v ∉ vbl a := fun h => Finset.disjoint_left.mp hab h hv
                        simp [readStack, bumpCtr, this]
                    have hr2 : isBad a (readStack (bumpCtr c (vbl b)) ω) = isBad a (readStack c ω) :=
                      hdep a _ _ fun v hv => by
                        have : v ∉ vbl b := fun h => Finset.disjoint_left.mp hab hv h
                        simp [readStack, bumpCtr, this]
                    have hbump_comm : bumpCtr (bumpCtr c (vbl b)) (vbl a) = bumpCtr (bumpCtr c (vbl a)) (vbl b) := by
                      funext v; unfold bumpCtr; split_ifs <;> omega
                    have hr1' : isBad b (readStack c ω) = isBad b (readStack (bumpCtr c (vbl a)) ω) := hr1
                    have hr2' : isBad a (readStack (bumpCtr c (vbl b)) ω) = isBad a (readStack c ω) := hr2
                    rw [show checkSeq vbl isBad c ω (b :: a :: l) =
                          (isBad b (readStack c ω) && isBad a (readStack (bumpCtr c (vbl b)) ω)) &&
                            checkSeq vbl isBad (bumpCtr (bumpCtr c (vbl b)) (vbl a)) ω l by
                          simp only [checkSeq, ← Bool.and_assoc],
                        show checkSeq vbl isBad c ω (a :: b :: l) =
                          (isBad a (readStack c ω) && isBad b (readStack (bumpCtr c (vbl a)) ω)) &&
                            checkSeq vbl isBad (bumpCtr (bumpCtr c (vbl a)) (vbl b)) ω l by
                          simp only [checkSeq, ← Bool.and_assoc],
                        hr1', hr2', hbump_comm]
                    congr 1; exact Bool.and_comm _ _
                  | trans hp1 hp2 ih1 ih2 =>
                    intro hpw
                    have hpw1 := hp2.pairwise_iff (fun {_ _} h => h.symm) |>.mpr hpw
                    exact (ih1 c hpw1).trans (ih2 c hpw)
                have hpw_es : ((mkEntries t).filter fun e => e.2.1 = d).Pairwise
                    fun e₁ e₂ => Disjoint (vbl e₁.2.2) (vbl e₂.2.2) := by
                  have hpw_fst : ((mkEntries t).filter fun e => e.2.1 = d).Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 :=
                    (List.pairwise_map.mp hnd).filter _
                  refine List.Pairwise.imp_of_mem (fun {e₁ e₂} h1 h2 hne =>
                    hdisj e₁ (List.mem_filter.mp h1).1 e₂ (List.mem_filter.mp h2).1 hne
                      ((by simpa using (List.mem_filter.mp h1).2 : e₁.2.1 = d).trans
                        (by simpa using (List.mem_filter.mp h2).2 : e₂.2.1 = d).symm)) hpw_fst
                rw [hperm_chk ctr hperm_es (List.pairwise_map.mpr hpw_es)]
                refine hlevel_ok _ ctr (fun e he => ⟨(List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩) hpw_es ?_
                intro e he v hv
                have he_m := (List.mem_filter.mp he).1
                have he_d : e.2.1 = d := by simpa using (List.mem_filter.mp he).2
                rw [hctr_eq v]
                -- Exact bijection between `{q ∈ mkEntries t | q.2.1 ∈ seen ∧ v ∈ vbl q.2.2}` and `{r < e.1 | v ∈ vbl L[r]}`!
                have hcnt_L : logCtr vbl (L.take e.1) v =
                    ((Finset.range e.1).filter fun r => ∃ hr : r < L.length, v ∈ vbl L[r]).card := by
                  unfold logCtr
                  have hlt_e : e.1 ≤ L.length := le_of_lt (hmem e he_m).2.1
                  have htake_len : (L.take e.1).length = e.1 := List.length_take_of_le hlt_e
                  have hlist : ∀ (xs : List (Fin m)),
                      (xs.filter fun j => v ∈ vbl j).length =
                      ((Finset.range xs.length).filter fun r => ∃ hr : r < xs.length, v ∈ vbl xs[r]).card := by
                    intro xs; induction xs with
                    | nil => simp
                    | cons b bs ihs =>
                      rw [List.filter_cons]
                      have hsplit : (Finset.range (b :: bs).length).filter (fun r => ∃ hr : r < (b :: bs).length, v ∈ vbl (b :: bs)[r]) =
                          (if v ∈ vbl b then {0} else ∅) ∪
                          ((Finset.range bs.length).filter fun r => ∃ hr : r < bs.length, v ∈ vbl bs[r]).image Nat.succ := by
                        ext r; cases r with
                        | zero => by_cases hvb : v ∈ vbl b <;> simp [hvb]
                        | succ r => by_cases hvb : v ∈ vbl b <;> simp [hvb, Finset.mem_image]
                      rw [hsplit, Finset.card_union_of_disjoint (by split_ifs <;> simp)]
                      rw [Finset.card_image_of_injective _ Nat.succ_injective, ← ihs]
                      split_ifs <;> simp [add_comm]
                  rw [hlist (L.take e.1)]
                  have hfeq : ((Finset.range (L.take e.1).length).filter fun r => ∃ hr : r < (L.take e.1).length, v ∈ vbl (L.take e.1)[r]) =
                      ((Finset.range e.1).filter fun r => ∃ hr : r < L.length, v ∈ vbl L[r]) := by
                    ext r; simp only [Finset.mem_filter, Finset.mem_range, htake_len]
                    constructor
                    · rintro ⟨hr, hr', hv'⟩; exact ⟨hr, by omega, by simpa [List.getElem_take] using hv'⟩
                    · rintro ⟨hr, hr', hv'⟩; exact ⟨hr, by omega, by simpa [List.getElem_take] using hv'⟩
                  exact congrArg Finset.card hfeq
                rw [hcnt_L]
                have hnd_q : ((mkEntries t).filter fun q => q.2.1 ∈ seen ∧ v ∈ vbl q.2.2).Nodup :=
                  (hnd.of_map Prod.fst).filter _
                rw [← List.toFinset_card_of_nodup hnd_q]
                refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
                · intro q hq
                  have hqm := List.mem_filter.mp (List.mem_toFinset.mp hq)
                  have hqm2 : q.2.1 ∈ seen ∧ v ∈ vbl q.2.2 := by simpa using hqm.2
                  have hq_e := hqm.1; have hq_seen := hqm2.1; have hq_v := hqm2.2
                  obtain ⟨hq_le, hq_lt, hq_lbl⟩ := hmem q hq_e
                  have hlt_d : d < q.2.1 := hlt_seen q.2.1 hq_seen d (List.mem_cons_self ..)
                  have hq_lt_e : q.1 < e.1 := by
                    by_contra hge; push_neg at hge
                    rcases eq_or_lt_of_le hge with heq | hgt
                    · have hqeq : q = e := by
                        rcases List.getElem_of_mem hq_e with ⟨i₁, hi₁, rfl⟩
                        rcases List.getElem_of_mem he_m with ⟨i₂, hi₂, rfl⟩
                        have hi : i₁ = i₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, by simp [hi₁]⟩) (a₂ := ⟨i₂, by simp [hi₂]⟩) (by simpa using heq.symm))
                        subst hi; rfl
                      rw [hqeq, he_d] at hlt_d; omega
                    · have hndj : ¬ Disjoint (vbl e.2.2) (vbl q.2.2) :=
                        fun hd => Finset.disjoint_left.mp hd hv hq_v
                      have := hord e he_m q hq_e hgt hndj; omega
                  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt_e, hq_lt, by rwa [← hq_lbl]⟩
                · intro q₁ h₁ q₂ h₂ hfeq
                  have hq1 := (List.mem_filter.mp (List.mem_toFinset.mp h₁)).1
                  have hq2 := (List.mem_filter.mp (List.mem_toFinset.mp h₂)).1
                  rcases List.getElem_of_mem hq1 with ⟨i₁, hi₁, rfl⟩
                  rcases List.getElem_of_mem hq2 with ⟨i₂, hi₂, rfl⟩
                  have hieq : i₁ = i₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, by simp [hi₁]⟩) (a₂ := ⟨i₂, by simp [hi₂]⟩) (by simpa using hfeq))
                  subst hieq; rfl
                · intro r hr
                  have hrm := Finset.mem_filter.mp hr
                  have hrt : r < e.1 := Finset.mem_range.mp hrm.1
                  obtain ⟨hr_lt, hv_r⟩ := hrm.2
                  have he_le : e.1 ≤ t.val := (hmem e he_m).1
                  have hndj : ¬ Disjoint (vbl L[r]) (vbl e.2.2) :=
                    fun hd => Finset.disjoint_left.mp hd hv_r hv
                  obtain ⟨dr, hdr⟩ := hcov r (by omega) hr_lt ⟨e, he_m, hrt, hndj⟩
                  have hdr_gt : d < dr := by
                    have ho := hord (r, dr, L[r]) hdr e he_m hrt hndj; dsimp only at ho; omega
                  have hdr_le : dr ≤ T := by
                    have hd1 := hdepth (r, dr, L[r]) hdr; have ht2 := t.isLt; change L.length ≤ T at hlen; dsimp only at hd1; omega
                  have hdr_seen : dr ∈ seen := by
                    by_contra hns
                    have hinds : dr ∉ d :: ds := by
                      intro hm; rcases List.mem_cons.mp hm with rfl | hds'
                      · omega
                      · have := (List.pairwise_cons.mp hds_pw).1 dr hds'; omega
                    exact hcov_d dr hns hinds hdr_le
                  exact ⟨(r, dr, L[r]), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hdr, by simpa using ⟨hdr_seen, hv_r⟩⟩), rfl⟩
              rw [Bool.and_eq_true]
              refine ⟨hnod_ok, ihd (insert d seen) _ (List.nodup_cons.mp hds_nd).2
                (List.pairwise_cons.mp hds_pw).2 ?_ ?_ ?_ ?_⟩
              · intro d' hd' hm; rcases Finset.mem_insert.mp hm with rfl | hs
                · exact (List.nodup_cons.mp hds_nd).1 hd'
                · exact hnotseen d' (List.mem_cons_of_mem _ hd') hs
              · intro d₁ hd₁ d' hd'
                rcases Finset.mem_insert.mp hd₁ with rfl | hs
                · exact (List.pairwise_cons.mp hds_pw).1 d' hd'
                · exact hlt_seen d₁ hs d' (List.mem_cons_of_mem _ hd')
              · intro d' h1 h2 h3
                exact hcov_d d' (fun hs => h1 (Finset.mem_insert_of_mem hs))
                  (fun hm => by rcases List.mem_cons.mp hm with rfl | hd'; exact h1 (Finset.mem_insert_self _ _); exact h2 hd') h3
              · intro v
                rw [hctr_eq v]
                have hp_len : ((nodesAtDepth (mkTree t) d).filter fun j => v ∈ vbl j).length =
                    ((mkEntries t).filter fun q => q.2.1 = d ∧ v ∈ vbl q.2.2).length := by
                  have hperm_f : ((nodesAtDepth (mkTree t) d).filter fun j => v ∈ vbl j).Perm
                      ((((mkEntries t).filter fun q => q.2.1 = d).map fun q => q.2.2).filter fun j => v ∈ vbl j) :=
                    (hperm_d d).filter _
                  rw [hperm_f.length_eq, List.filter_map, List.length_map, List.filter_filter]
                  congr 1; refine List.filter_congr fun q _ => by by_cases h1 : q.2.1 = d <;> by_cases h2 : v ∈ vbl q.2.2 <;> simp [h1, h2]
                rw [hp_len]
                have hnd1 : ((mkEntries t).filter fun q => q.2.1 ∈ seen ∧ v ∈ vbl q.2.2).Nodup :=
                  (hnd.of_map Prod.fst).filter _
                have hnd2 : ((mkEntries t).filter fun q => q.2.1 = d ∧ v ∈ vbl q.2.2).Nodup :=
                  (hnd.of_map Prod.fst).filter _
                have hnd3 : ((mkEntries t).filter fun q => q.2.1 ∈ insert d seen ∧ v ∈ vbl q.2.2).Nodup :=
                  (hnd.of_map Prod.fst).filter _
                rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2,
                  ← List.toFinset_card_of_nodup hnd3, ← Finset.card_union_of_disjoint]
                · congr 1; ext q
                  simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_insert]
                  constructor
                  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
                    · exact ⟨h, Or.inr h1, h2⟩
                    · exact ⟨h, Or.inl h1, h2⟩
                  · rintro ⟨h, h1 | h1, h2⟩
                    · exact Or.inr ⟨h, h1, h2⟩
                    · exact Or.inl ⟨h, h1, h2⟩
                · refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
                  have h1' := List.mem_filter.mp (List.mem_toFinset.mp h1)
                  have h2' := List.mem_filter.mp (List.mem_toFinset.mp h2)
                  have h1p : q.2.1 ∈ seen ∧ v ∈ vbl q.2.2 := by simpa using h1'.2
                  have h2p : q.2.1 = d ∧ v ∈ vbl q.2.2 := by simpa using h2'.2
                  exact hnotseen d (List.mem_cons_self ..) (h2p.1 ▸ h1p.1)
          have hrev_pw : (List.range (T + 1)).reverse.Pairwise (· > ·) :=
            List.pairwise_reverse.mpr List.pairwise_lt_range
          have := hlevel_check (List.range (T + 1)).reverse ∅ (fun _ => 0)
            (List.nodup_reverse.mpr List.nodup_range) hrev_pw
            (fun _ _ h => Finset.notMem_empty _ h)
            (fun _ h => absurd h (Finset.notMem_empty _))
            (fun d _ h2 h3 => h2 (List.mem_reverse.mpr (List.mem_range.mpr (by omega))))
            (fun _ => by simp)
          exact this
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hti] at hval, hsize, hpair⟩, hcheck⟩
      -- Injectivity of `t ↦ mkTree t` on `occ`!
      have hinj : Set.InjOn mkTree occ := by
        intro t₁ h₁ t₂ h₂ heq
        have hi1 : L[t₁.val] = i := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have hi2 : L[t₂.val] = i := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        by_contra hne
        have hlt_or : t₁.val < t₂.val ∨ t₂.val < t₁.val := by
          rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with h | h
          · exact Or.inl h
          · exact Or.inr h
        have hcount_lt : ∀ (a b : Fin L.length), a.val < b.val → L[a.val] = i → L[b.val] = i →
            treeLabelCount (mkTree a) i < treeLabelCount (mkTree b) i := by
          intro a b hab hai hbi
          obtain ⟨hra, hma, hnda, hda, hpa, hoa, hcova⟩ := hent_props a
          obtain ⟨hrb, hmb, hndb, hdb, hpb, hob, hcovb⟩ := hent_props b
          have hdisja : ∀ e₁ ∈ mkEntries a, ∀ e₂ ∈ mkEntries a, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 →
              Disjoint (vbl e₁.2.2) (vbl e₂.2.2) := fun e₁ h1 e₂ h2 hn hd => by
            by_contra hndj
            rcases lt_or_gt_of_ne hn with hl | hg
            · have := hoa e₁ h1 e₂ h2 hl hndj; omega
            · have := hoa e₂ h2 e₁ h1 hg (fun h => hndj h.symm); omega
          have hdisjb : ∀ e₁ ∈ mkEntries b, ∀ e₂ ∈ mkEntries b, e₁.1 ≠ e₂.1 → e₁.2.1 = e₂.2.1 →
              Disjoint (vbl e₁.2.2) (vbl e₂.2.2) := fun e₁ h1 e₂ h2 hn hd => by
            by_contra hndj
            rcases lt_or_gt_of_ne hn with hl | hg
            · have := hob e₁ h1 e₂ h2 hl hndj; omega
            · have := hob e₂ h2 e₁ h1 hg (fun h => hndj h.symm); omega
          have hnea : ∀ e ∈ mkEntries a, (vbl e.2.2).Nonempty := fun e he => by
            obtain ⟨_, hl, hlb⟩ := hma e he; rw [hlb]; exact hvbl_ne _ (hp_lt1 _) _ (hbad e.1 hl)
          have hneb : ∀ e ∈ mkEntries b, (vbl e.2.2).Nonempty := fun e he => by
            obtain ⟨_, hl, hlb⟩ := hmb e he; rw [hlb]; exact hvbl_ne _ (hp_lt1 _) _ (hbad e.1 hl)
          have hu0 : ∀ (t : Fin L.length), (∀ e ∈ mkEntries t, e.2.1 = 0 → e.1 = t.val) := by
            intro t e he hz
            have hgo0 : ∀ s acc, (∀ x ∈ acc, x.2.1 = 0 → x.1 = t.val) →
                ∀ x ∈ buildWitnessEntries.go vbl L s acc, x.2.1 = 0 → x.1 = t.val := by
              intro s; induction s with
              | zero => intro acc h; exact h
              | succ s ihs =>
                intro acc h; simp only [buildWitnessEntries.go]
                split_ifs with hr
                · cases hmx : (acc.filter fun e => ¬ Disjoint (vbl L[s]) (vbl e.2.2)).foldl
                      (fun mx e => max mx (e.2.1 + 1)) 0 with
                  | zero => exact ihs acc h
                  | succ d0 =>
                    exact ihs _ (fun x hx hx0 => by
                      rcases List.mem_cons.mp hx with rfl | ha
                      · dsimp only at hx0; omega
                      · exact h x ha hx0)
                · exact ihs acc h
            exact hgo0 t.val [(t.val, 0, L[t.val])]
              (fun x hx _ => by simp only [List.mem_singleton] at hx; subst hx; rfl) e he hz
          have hu0a : ∀ e₁ ∈ mkEntries a, ∀ e₂ ∈ mkEntries a, e₁.2.1 = 0 → e₂.2.1 = 0 → e₁ = e₂ := by
            intro e₁ h1 e₂ h2 z1 z2
            have hs1 := hu0 a e₁ h1 z1; have hs2 := hu0 a e₂ h2 z2
            obtain ⟨_, _, hl1⟩ := hma e₁ h1; obtain ⟨_, _, hl2⟩ := hma e₂ h2
            exact Prod.ext (hs1.trans hs2.symm) (Prod.ext (z1.trans z2.symm) (by rw [hl1, hl2]; simp [hs1, hs2]))
          have hu0b : ∀ e₁ ∈ mkEntries b, ∀ e₂ ∈ mkEntries b, e₁.2.1 = 0 → e₂.2.1 = 0 → e₁ = e₂ := by
            intro e₁ h1 e₂ h2 z1 z2
            have hs1 := hu0 b e₁ h1 z1; have hs2 := hu0 b e₂ h2 z2
            obtain ⟨_, _, hl1⟩ := hmb e₁ h1; obtain ⟨_, _, hl2⟩ := hmb e₂ h2
            exact Prod.ext (hs1.trans hs2.symm) (Prod.ext (z1.trans z2.symm) (by rw [hl1, hl2]; simp [hs1, hs2]))
          have hcnt_eq : ∀ (t : Fin L.length), ∀ (hpa' : ∀ e ∈ mkEntries t, e.2.1 ≤ T),
              (∀ d, (nodesAtDepth (mkTree t) d).Perm (((mkEntries t).filter fun e => e.2.1 = d).map fun e => e.2.2)) →
              treeLabelCount (mkTree t) i = ((mkEntries t).filter fun e => e.2.2 = i).length := by
            intro t hdt hpd
            unfold treeLabelCount flattenTreeAt
            have hperm : ((List.range (T + 1)).reverse.flatMap (nodesAtDepth (mkTree t))).Perm
                ((mkEntries t).map fun e => e.2.2) := by
              have h1 : ((List.range (T + 1)).reverse.flatMap (nodesAtDepth (mkTree t))).Perm
                  (((List.range (T + 1)).reverse.flatMap fun d => (mkEntries t).filter fun e => e.2.1 = d).map fun e => e.2.2) := by
                rw [List.map_flatMap]; exact List.Perm.flatMap_left _ fun d _ => hpd d
              have hnd_e : (mkEntries t).Nodup := (hent_props t).2.2.1.of_map Prod.fst
              have hnd_l : ((List.range (T + 1)).reverse.flatMap fun d => (mkEntries t).filter fun e => e.2.1 = d).Nodup := by
                refine List.nodup_flatMap.mpr ⟨fun d _ => hnd_e.filter _, ?_⟩
                refine List.Pairwise.imp (fun {d₁ d₂} hn e h1 h2 => hn ((List.mem_filter.mp h1).2.symm.trans (List.mem_filter.mp h2).2))
                  (List.nodup_reverse.mpr List.nodup_range)
              have h2 : ((List.range (T + 1)).reverse.flatMap fun d => (mkEntries t).filter fun e => e.2.1 = d).Perm (mkEntries t) :=
                (List.perm_ext_iff_of_nodup hnd_l hnd_e).mpr fun e => by
                  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_filter, beq_iff_eq]
                  exact ⟨fun ⟨_, _, hm, _⟩ => hm, fun hm => ⟨e.2.1, by have := hdt e hm; omega, hm, rfl⟩⟩
              exact h1.trans (h2.map _)
            rw [hperm.count_eq, List.count_eq_length_filter, List.filter_map, List.length_map]
            rfl
          have hpa_perm := (buildTreeAtFrom_nodes_eq_filter (H := T) vbl (mkEntries a) hnda hdisja hpa hnea hu0a
            (fun e he => by have := hda e he; have := a.isLt; omega) hra rfl).1
          have hpb_perm := (buildTreeAtFrom_nodes_eq_filter (H := T) vbl (mkEntries b) hndb hdisjb hpb hneb hu0b
            (fun e he => by have := hdb e he; have := b.isLt; omega) hrb rfl).1
          rw [hcnt_eq a (fun e he => by have := hda e he; omega) hpa_perm,
            hcnt_eq b (fun e he => by have := hdb e he; omega) hpb_perm]
          -- Depth induction: every step `x ∈ mkEntries a` lies in `(mkEntries b).map Prod.fst`!
          have hsub_up : ∀ d : ℕ, ∀ x ∈ mkEntries a, x.2.1 = d → x.1 ∈ (mkEntries b).map Prod.fst := by
            intro d; induction d with
            | zero =>
              intro x hx hx0
              have hxa := hu0 a x hx hx0
              have hndj' : ¬ Disjoint (vbl L[x.1]) (vbl L[b.val]) := by
                rw [hxa, hai, hbi]
                obtain ⟨v, hv⟩ := hnea (a.val, 0, L[a.val]) hra
                have hv' : v ∈ vbl i := by simpa [hai] using hv
                exact fun hd => Finset.disjoint_left.mp hd hv' hv'
              obtain ⟨_, hxl, _⟩ := hma x hx
              obtain ⟨d', hd'⟩ := hcovb x.1 (by omega) hxl ⟨(b.val, 0, L[b.val]), hrb, by omega, hndj'⟩
              exact List.mem_map.mpr ⟨(x.1, d', L[x.1]), hd', rfl⟩
            | succ d ihd =>
              intro x hx hxd
              obtain ⟨p', hp', hlt', hp'd, hndj'⟩ := hpa x hx (by omega)
              rcases List.mem_map.mp (ihd p' hp' (by omega)) with ⟨p'', hp'', hpeq⟩
              obtain ⟨_, hpl, hplb⟩ := hma p' hp'
              obtain ⟨_, hp2l, hp2lb⟩ := hmb p'' hp''
              obtain ⟨hx_le, hxl, hxlb⟩ := hma x hx
              have hp_lbl : p''.2.2 = p'.2.2 := by rw [hp2lb, hplb]; simp [hpeq]
              have hndj'' : ¬ Disjoint (vbl L[x.1]) (vbl p''.2.2) := by
                rw [hp_lbl, ← hxlb]; exact hndj'
              obtain ⟨d', hd'⟩ := hcovb x.1 (by omega) hxl
                ⟨p'', hp'', by rw [hpeq]; exact hlt', hndj''⟩
              exact List.mem_map.mpr ⟨(x.1, d', L[x.1]), hd', rfl⟩
          have hsub_fin : (((mkEntries a).filter fun e => e.2.2 = i).map Prod.fst).toFinset ⊂
              (((mkEntries b).filter fun e => e.2.2 = i).map Prod.fst).toFinset := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro s hs
              rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨e, he, rfl⟩
              have hem := List.mem_filter.mp he
              rcases List.mem_map.mp (hsub_up e.2.1 e hem.1 rfl) with ⟨e', he', he'eq⟩
              obtain ⟨_, _, helb⟩ := hma e hem.1
              obtain ⟨_, _, he'lb⟩ := hmb e' he'
              refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨he', by
                have hl : e'.2.2 = e.2.2 := by rw [he'lb, helb]; simp [he'eq]
                exact by simpa [hl] using hem.2⟩, he'eq⟩)
            · intro heq
              have hb_in : b.val ∈ (((mkEntries b).filter fun e => e.2.2 = i).map Prod.fst).toFinset :=
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨(b.val, 0, L[b.val]),
                  List.mem_filter.mpr ⟨hrb, by simpa using hbi⟩, rfl⟩)
              rw [← heq] at hb_in
              rcases List.mem_map.mp (List.mem_toFinset.mp hb_in) with ⟨e, he, heq'⟩
              have := (hma e (List.mem_filter.mp he).1).1; omega
          have hc := Finset.card_lt_card hsub_fin
          have hnd_fa : (((mkEntries a).filter fun e => e.2.2 = i).map Prod.fst).Nodup :=
            hnda.sublist (List.filter_sublist.map Prod.fst)
          have hnd_fb : (((mkEntries b).filter fun e => e.2.2 = i).map Prod.fst).Nodup :=
            hndb.sublist (List.filter_sublist.map Prod.fst)
          rw [List.toFinset_card_of_nodup hnd_fa, List.toFinset_card_of_nodup hnd_fb] at hc
          simpa using hc
        rcases hlt_or with hlt | hgt
        · have := hcount_lt t₁ t₂ hlt hi1 hi2; rw [heq] at this; omega
        · have := hcount_lt t₂ t₁ hgt hi2 hi1; rw [heq] at this; omega
      exact Finset.card_le_card_of_injOn mkTree (fun t ht => Finset.mem_coe.mpr (htree_mem t (Finset.mem_coe.mp ht))) hinj
    -- Sum over `ω` and apply `stackProb_checkSeq` + `validTreeWeightSum_le_lll`!
    calc ∑ ω : Fin k → Fin (T + 1) → α, stackProb μ ω * (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ)
        ≤ ∑ ω : Fin k → Fin (T + 1) → α, stackProb μ ω *
            ((properFin.filter fun τ => checkSeq vbl isBad (fun _ => 0) ω (flattenTreeAt τ)).card : ℝ) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hpt ω) (hstack_nn ω)
      _ = ∑ τ ∈ properFin, ∑ ω : Fin k → Fin (T + 1) → α,
            stackProb μ ω * (if checkSeq vbl isBad (fun _ => 0) ω (flattenTreeAt τ) then 1 else 0) := by
            simp_rw [show ∀ ω, ((properFin.filter fun τ => checkSeq vbl isBad (fun _ => 0) ω (flattenTreeAt τ)).card : ℝ) =
              ∑ τ ∈ properFin, if checkSeq vbl isBad (fun _ => 0) ω (flattenTreeAt τ) then (1 : ℝ) else 0
              from fun ω => by rw [Finset.card_filter]; push_cast; rfl, Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ τ ∈ properFin, treeWeight p τ := by
            refine Finset.sum_congr rfl fun τ hτ => ?_
            have hsz : treeSize τ ≤ T := (Finset.mem_filter.mp hτ).2.2.1
            rw [stackProb_checkSeq μ hμ_sum vbl isBad hdep (flattenTreeAt τ) (fun _ => 0)
              (fun _ => by rw [flattenTreeAt_length]; dsimp only; omega)]
            exact prod_flattenTreeAt_eq_treeWeight p τ
      _ ≤ validTreeWeightSum Γ p T i := by
            unfold validTreeWeightSum
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2.1⟩)
              (fun τ _ _ => ?_)
            have htw : ∀ {r : ℕ} (t : TreeAt m r), 0 ≤ treeWeight p t := by
              intro r; induction r with
              | zero => intro u; exact hp_nn u
              | succ r ihr =>
                intro (u, ch); refine mul_nonneg (hp_nn u) (Finset.prod_nonneg fun j _ => ?_)
                cases ch j with | none => norm_num | some c => exact ihr c
            exact htw τ
      _ ≤ x i / (1 - x i) := validTreeWeightSum_le_lll Γ p x hp_nn hx_nn hx_lt hnotmem hcond T i
  refine ⟨hasym, ?_, ?_⟩
  · intro d pmax hd hdeg hpmax hcond T hT
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    let x : Fin m → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    have hpow_le : (((d : ℝ) + 1) / (d : ℝ)) ^ d ≤ Real.exp 1 := by
      calc (((d : ℝ) + 1) / (d : ℝ)) ^ d
          = (1 / (d : ℝ) + 1) ^ d := by congr 1; field_simp; ring
        _ ≤ (Real.exp (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) d
        _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp 1 := by congr 1; field_simp
    have hcond_x : ∀ i, p i ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
      intro i
      have hcard : (Γ i).card ≤ d := hdeg i
      have hprod_ge : ((d : ℝ) / ((d : ℝ) + 1)) ^ d ≤ ∏ j ∈ Γ i, (1 - x j) := by
        have h1 : ∀ j ∈ Γ i, 1 - x j = (d : ℝ) / ((d : ℝ) + 1) := fun _ _ => by dsimp [x]; field_simp; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
        exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hd1_pos]; linarith) hcard
      have hpm_nn : 0 ≤ pmax := le_trans (hp_nn i) (hpmax i)
      have hpm_le : pmax ≤ (1 / ((d : ℝ) + 1)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
        have hinv : ((d : ℝ) / ((d : ℝ) + 1)) ^ d = ((((d : ℝ) + 1) / (d : ℝ)) ^ d)⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [hinv]
        have hden : 0 < ((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) ^ d := by positivity
        have hm : pmax * (((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) ^ d) ≤ 1 := by
          calc _ = (((d : ℝ) + 1) / (d : ℝ)) ^ d * (pmax * ((d : ℝ) + 1)) := by ring
            _ ≤ Real.exp 1 * (pmax * ((d : ℝ) + 1)) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
            _ = Real.exp 1 * pmax * ((d : ℝ) + 1) := by ring
            _ ≤ 1 := hcond
        calc pmax ≤ 1 / (((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) ^ d) := (le_div_iff₀ hden).mpr hm
          _ = (1 / ((d : ℝ) + 1)) * ((((d : ℝ) + 1) / (d : ℝ)) ^ d)⁻¹ := by field_simp
      calc p i ≤ pmax := hpmax i
        _ ≤ (1 / ((d : ℝ) + 1)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ d := hpm_le
        _ ≤ x i * ∏ j ∈ Γ i, (1 - x j) := mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    have hE : ∀ i : Fin m, ∑ ω : Fin k → Fin (T + 1) → α,
        stackProb μ ω * (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ) ≤ 1 / (d : ℝ) := by
      intro i
      have hx_rat : x i / (1 - x i) = 1 / (d : ℝ) := by
        have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        have hd1_ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd1_pos
        dsimp [x]; field_simp [hd_ne, hd1_ne]; ring
      rw [← hx_rat]
      exact hasym x (fun _ => by dsimp [x]; positivity)
        (fun _ => by dsimp [x]; rw [div_lt_one hd1_pos]; linarith) hcond_x T i
    refine ⟨hE, ?_, fun ω hh i => (mtRun_invariants vbl isBad ω T).2.2.1 hh i⟩
    -- Markov's inequality on `|mtLog|`:
    have hsum1 : ∑ ω : Fin k → Fin (T + 1) → α, stackProb μ ω = 1 := by
      unfold stackProb
      let g₁ (v : Fin k) (f : Fin (T + 1) → α) : ℝ := ∏ s : Fin (T + 1), μ v (f s)
      rw [show (∑ ω : Fin k → Fin (T + 1) → α, ∏ v : Fin k, ∏ s : Fin (T + 1), μ v (ω v s)) =
        ∑ ω : Fin k → Fin (T + 1) → α, ∏ v : Fin k, g₁ v (ω v) from rfl,
        ← Fintype.prod_sum g₁]
      refine Finset.prod_eq_one fun v _ => ?_
      let g₂ (_ : Fin (T + 1)) (a : α) : ℝ := μ v a
      rw [show (∑ f : Fin (T + 1) → α, g₁ v f) = ∑ f : Fin (T + 1) → α, ∏ s : Fin (T + 1), g₂ s (f s) from rfl,
        ← Fintype.prod_sum g₂]
      simp [g₂, hμ_sum v]
    have htot_len : ∑ ω : Fin k → Fin (T + 1) → α,
        stackProb μ ω * ((mtRun vbl isBad ω T).1.length : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
      have hcnt_sum : ∀ ω, ((mtRun vbl isBad ω T).1.length : ℝ) =
          ∑ i : Fin m, (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ) := by
        intro ω; exact_mod_cast (by
          have hl : ∀ (xs : List (Fin m)), xs.length = ∑ i : Fin m, xs.count i := by
            intro xs; induction xs with
            | nil => simp
            | cons a as ihs =>
              simp only [List.length_cons, List.count_cons, Finset.sum_add_distrib, ihs]
              simp [add_comm]
          exact hl (mtRun vbl isBad ω T).1)
      simp_rw [hcnt_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ i : Fin m, ∑ ω : Fin k → Fin (T + 1) → α,
              stackProb μ ω * (((mtRun vbl isBad ω T).1.count i : ℕ) : ℝ)
          ≤ ∑ _i : Fin m, (1 / (d : ℝ)) := Finset.sum_le_sum fun i _ => hE i
        _ = (m : ℝ) / (d : ℝ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
    have hfail : ∑ ω : Fin k → Fin (T + 1) → α,
        stackProb μ ω * (if (mtRun vbl isBad ω T).2.2 = false then 1 else 0) ≤
        (m : ℝ) / ((d : ℝ) * (T : ℝ)) := by
      have hmk : (T : ℝ) * ∑ ω : Fin k → Fin (T + 1) → α,
          stackProb μ ω * (if (mtRun vbl isBad ω T).2.2 = false then 1 else 0) ≤
          ∑ ω : Fin k → Fin (T + 1) → α,
            stackProb μ ω * ((mtRun vbl isBad ω T).1.length : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ω _ => ?_
        cases hh : (mtRun vbl isBad ω T).2.2 with
        | true => simp; exact mul_nonneg (hstack_nn ω) (Nat.cast_nonneg _)
        | false =>
          have hle := (mtRun_invariants vbl isBad ω T).2.2.2.1 hh
          simp [hle]; linarith
      rw [le_div_iff₀ (mul_pos hd_pos hT_pos)]
      have h1 := le_trans hmk htot_len
      rw [le_div_iff₀ hd_pos] at h1; linarith
    have hcomp : ∑ ω : Fin k → Fin (T + 1) → α,
        stackProb μ ω * (if (mtRun vbl isBad ω T).2.2 then 1 else 0) +
        ∑ ω : Fin k → Fin (T + 1) → α,
        stackProb μ ω * (if (mtRun vbl isBad ω T).2.2 = false then 1 else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ ω : Fin k → Fin (T + 1) → α,
            (stackProb μ ω * (if (mtRun vbl isBad ω T).2.2 then 1 else 0) +
             stackProb μ ω * (if (mtRun vbl isBad ω T).2.2 = false then 1 else 0))
          = ∑ ω : Fin k → Fin (T + 1) → α, stackProb μ ω :=
              Finset.sum_congr rfl fun ω _ => by cases (mtRun vbl isBad ω T).2.2 <;> simp
        _ = 1 := hsum1
    linarith
  · intro pmax hG0 hpmax hcond T i
    have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpm_lt : pmax < 1 := by by_contra h; push_neg at h; nlinarith
    have hpm_nn : 0 ≤ pmax := le_trans (hp_nn i) (hpmax i)
    exact hasym (fun _ => pmax) (fun _ => hpm_nn) (fun _ => hpm_lt)
      (fun j => by simp [hG0 j, hpmax j]) T i

end MoserTardos

/-! ## Section 5: Concrete Numerical Witnesses (`delsarte_sanov_bvn_mt_m57_witness`) -/

/-- **Theorem 5 (`delsarte_sanov_bvn_mt_m57_witness`)**:
    Concrete numerical witnesses for all four pillars of `M57`. -/
theorem delsarte_sanov_bvn_mt_m57_witness :
    -- (1) Krawtchouk & Delsarte LP witness (n = 3, d = 2: f = (1, 1, 0, 0) gives |C| ≤ 4, tight!)
    (krawtchoukNat 3 1 0 = 3 ∧ krawtchoukNat 3 1 2 = -1 ∧
      ∀ C : Finset (Fin 3 → ZMod 2), C.Nonempty → M51.HasMinDist C 2 → (C.card : ℝ) ≤ 4) ∧
    -- (2) Method of Types witness (α = Bool, n = 2, P = Q = (1/2, 1/2): |T(P)| = 2, Q²(T(P)) = 1/2)
    (let P : Bool → ℝ := fun _ => (1 / 2 : ℝ);
      ((typeClass 2 P).card = 2 ∧
       shannonEnt P = Real.log 2 ∧
       klDivA P P = 0 ∧
       eventProb P (typeClass 2 P) = 1 / 2 ∧
       ((2 + 1 : ℝ) ^ Fintype.card Bool)⁻¹ * Real.exp (2 * shannonEnt P) ≤ 2 ∧
       (2 : ℝ) ≤ Real.exp (2 * shannonEnt P))) ∧
    -- (3) Sharp Carathéodory Birkhoff–von Neumann (n = 3: 5 < 9 = n²!)
    (Module.finrank ℝ (zeroRCSubspace 3) = 4 ∧
      3 * 3 - 2 * 3 + 2 = 5 ∧
      ∃ ws : List (ℝ × Equiv.Perm (Fin 3)),
        ws.length ≤ 5 ∧ (∀ p ∈ ws, 0 < p.1) ∧ (ws.map Prod.fst).sum = 1 ∧
        (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) = (ws.map (fun p => p.1 • M53.permMat p.2)).sum) ∧
    -- (4) Moser–Tardos Symmetric LLL witness (k = 5, m = 2, p = 1/8, d = 1: e * (1/8) * 2 = e/4 ≤ 1!)
    (Real.exp 1 * (1 / 8 : ℝ) * (1 + 1) ≤ 1 ∧ (1 : ℝ) / 1 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [krawtchoukNat_one 3 0 (by omega)]; norm_num,
      by rw [krawtchoukNat_one 3 2 (by omega)]; norm_num, ?_⟩
    intro C hC hmin
    have h := (krawtchouk_and_delsarte_lp_bound (n := 3)).2.2.2.2.2.2.2.2.2 C hC 2 hmin (by omega)
    norm_num at h; exact_mod_cast h
  · dsimp only
    let P : Bool → ℝ := fun _ => (1 / 2 : ℝ)
    have hcard : (typeClass 2 P).card = 2 := by
      have hset : typeClass 2 P = {![true, false], ![false, true]} := by
        ext x; simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, empDist, symCount, P]
        have hsum2 : ∀ f : Fin 2 → Prop, ∀ [DecidablePred f],
            (Finset.univ.filter f).card = (if f 0 then 1 else 0) + (if f 1 then 1 else 0) := by
          intro f _; have : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          rw [this, Finset.filter_insert, Finset.filter_singleton]
          split_ifs <;> simp
        constructor
        · intro hx
          have hT := hx true
          rw [hsum2] at hT
          cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1] at hT
          · right; funext i; fin_cases i <;> simp [h0, h1]
          · left; funext i; fin_cases i <;> simp [h0, h1]
        · rintro (rfl | rfl) b <;> cases b <;> (rw [hsum2]; norm_num)
      rw [hset, Finset.card_pair]
      intro h; have := congrFun h 0; simp at this
    have hH : shannonEnt P = Real.log 2 := by
      unfold shannonEnt; simp [P, Real.log_inv]
    have hkl : klDivA P P = 0 := by unfold klDivA; simp [P]
    have hprob : eventProb P (typeClass 2 P) = 1 / 2 := by
      unfold eventProb
      have : ∀ x ∈ typeClass 2 P, prodLaw P x = 1 / 4 := fun x _ => by
        unfold prodLaw; simp [P]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    have hPt : IsType 2 P := ⟨![true, false], by
      have hb : ∀ b : Bool, empDist ![true, false] b = P b := by
        unfold empDist symCount P
        have hsum2 : ∀ f : Fin 2 → Prop, ∀ [DecidablePred f],
            (Finset.univ.filter f).card = (if f 0 then 1 else 0) + (if f 1 then 1 else 0) := by
          intro f _; have : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          rw [this, Finset.filter_insert, Finset.filter_singleton]
          split_ifs <;> simp
        intro b; cases b <;> (rw [hsum2]; norm_num)
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb⟩
    have hs := (method_of_types_sanov_and_gibbs_conditioning (α := Bool)).2.1 2 (by omega) P P hPt
      (fun _ => by norm_num) (fun _ _ => by norm_num)
    refine ⟨hcard, hH, hkl, hprob, ?_, ?_⟩
    · have h1 := hs.2.1; rw [hcard] at h1; simpa [P] using h1
    · have h2 := hs.2.2.1; rw [hcard] at h2; simpa [P] using h2
  · obtain ⟨hdim, hbv⟩ := birkhoff_von_neumann_sharp_caratheodory (n := 3) (by omega)
    have hDS : M53.IsDoublyStoch (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) :=
      ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num⟩
    refine ⟨hdim, by norm_num, ?_⟩
    obtain ⟨ws, hlen, hpos, hsum, heq⟩ := hbv hDS
    exact ⟨ws, by norm_num at hlen; exact hlen, hpos, hsum, heq⟩
  · refine ⟨?_, by norm_num⟩
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith

end TheoryLab.NNSubRiemannian.M57

