import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro
import TheoryLab.NNSubRiemannian.D19KLConvJSDAndMurphy
import TheoryLab.NNSubRiemannian.M20TP3DPrefixAndMI
import TheoryLab.NNSubRiemannian.O21ProxComplexityAndRoPEGauge

/-!
# D20 (`D15 × D16 × D17 × D18 × D19 × M17 × M20 × O21` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **20th `D` Milestone**):
# Shannon `Entropy Chain Rule` & Conditional Entropy, `JSD ≤ Jeffreys/4` & Zero Characterization, and Hilbert `Proximal-Point` Global Exponential Rate

Brings all four active pillars (`A20`, `O21`, `D20`, `M20`) to `≥ 20` verified modules with three
tightly cross-coupled theorems:

1. **Shannon `Entropy Chain Rule` & Conditioning-Reduces-Entropy (`entropy_chain_rule_and_cond`)**:
   - Reuses `M20.finEnt`, `M20.margX`, `M20.margY`, `M20.prodDist`,
     `M20.mutual_info_kl_and_subadditivity`, and `D15.klDiv`.
   - Defines `condEnt p = ∑ i, margX p i * finEnt (fun j => p (i, j) / margX p i)`.
   - For ANY `m, n ≥ 1` and strictly positive joint `p : Fin m × Fin n → ℝ` (`∑ p = 1`):
     - Exact chain rule: **`finEnt p = finEnt (margX p) + condEnt p`**;
     - Mutual info as entropy drop: **`klDiv p (prodDist p) = finEnt (margY p) - condEnt p`**;
     - Conditioning reduces entropy: **`0 ≤ condEnt p ∧ condEnt p ≤ finEnt (margY p)`**;
     - Exact independence iff: **`condEnt p = finEnt (margY p) ↔ ∀ i j, p (i, j) = margX p i * margY p j`**!

2. **`JSD ≤ Jeffreys / 4` Domination & Exact Zero Characterization (`jsd_kl_upper_and_pinning`)**:
   - Reuses `D19.jsd`, `D19.mixDist`, `D19.kl_jointly_convex`, `D15.klDiv`, and `D15.log_sum_ineq`.
   - For ANY `K ≥ 1` and strictly positive `p, q : Fin K → ℝ` (`∑ p = ∑ q = 1`):
     - **`jsd p q ≤ (klDiv p q + klDiv q p) / 4`** (4-line corollary of `D19.kl_jointly_convex`!);
     - **`jsd p q = 0 ↔ p = q`** (strict pinning via `D15.log_sum_ineq`)!

3. **Hilbert-Space `Proximal-Point` Multi-Step Unconditional Exponential Decay (`hilbert_prox_iter_descent`)**:
   - Reuses `O21.hilbert_proximal_firm_nonexp`.
   - Over ANY real inner-product space `E`, `η > 0`, `μ > 0`, `μ`-strongly monotone `T` with `T xStar = 0`,
     and trajectory `x (t + 1) + η • T (x (t + 1)) = x t`:
     **`‖x T - xStar‖ ≤ (1 / (1 + η * μ)) ^ T * ‖x 0 - xStar‖ ≤ exp (-T * (η * μ / (1 + η * μ))) * ‖x 0 - xStar‖`**!

4. **Concrete Quantitative Witnesses (`chain_jsd_prox_d20_witness`)**:
   - `2×2` correlated `p_corr`: exact chain rule & strict `condEnt < finEnt margY`;
   - `JSD` vs. Jeffreys on `(1/4, 3/4)` vs. `(3/4, 1/4)`: `0 < jsd p q ≤ (klDiv p q + klDiv q p) / 4`;
   - `ℝ²` 2-step resolvent `T x = 2 • x, η = 1, x₀ = (9, 18) → x₂ = (1, 2)`: exact `5 = (1/3)^4 * 405`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Shannon `Entropy Chain Rule` & Conditional Entropy (`M20 × D15 × M17`) -/

section EntropyChainRule

/-- Conditional Shannon entropy `H(Y | X) = ∑_i pX(i) * H(Y | X = i)`. -/
noncomputable def condEnt {m n : ℕ} (p : Fin m × Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, margX p i * finEnt (fun j : Fin n => p (i, j) / margX p i)

/-- **D20 Theorem 1 (Shannon `Entropy Chain Rule` & Conditioning-Reduces-Entropy)**:
Reusing `M20.finEnt`, `M20.margX`, `M20.margY`, `M20.prodDist`,
`M20.mutual_info_kl_and_subadditivity`, and `D15.klDiv`:
For ANY `m, n ≥ 1` and strictly positive joint distribution `p : Fin m × Fin n → ℝ` (`∑ p = 1`):
1. Exact chain rule: **`finEnt p = finEnt (margX p) + condEnt p`**;
2. Mutual information as entropy reduction: **`klDiv p (prodDist p) = finEnt (margY p) - condEnt p`**;
3. Bounds: **`0 ≤ condEnt p ∧ condEnt p ≤ finEnt (margY p)`**;
4. Exact independence iff:
   **`condEnt p = finEnt (margY p) ↔ ∀ i j, p (i, j) = margX p i * margY p j`**! -/
theorem entropy_chain_rule_and_cond {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m × Fin n → ℝ) (hp : ∀ ij, 0 < p ij) (hsp : ∑ ij : Fin m × Fin n, p ij = 1) :
    finEnt p = finEnt (margX p) + condEnt p ∧
    klDiv p (prodDist p) = finEnt (margY p) - condEnt p ∧
    (0 ≤ condEnt p ∧ condEnt p ≤ finEnt (margY p)) ∧
    (condEnt p = finEnt (margY p) ↔ ∀ i j, p (i, j) = margX p i * margY p j) := by
  have hne_n : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpx_pos : ∀ i : Fin m, 0 < margX p i := fun i =>
    Finset.sum_pos (fun j _ => hp (i, j)) Finset.univ_nonempty
  have hchain : finEnt p = finEnt (margX p) + condEnt p := by
    unfold finEnt condEnt
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m,
        margX p i * (-∑ j : Fin n, (p (i, j) / margX p i) *
            Real.log (p (i, j) / margX p i)) =
          (-∑ j : Fin n, p (i, j) * Real.log (p (i, j))) +
            margX p i * Real.log (margX p i) := by
      intro i
      have hxi : 0 < margX p i := hpx_pos i
      have hterm : ∀ j : Fin n,
          (p (i, j) / margX p i) * Real.log (p (i, j) / margX p i) =
            (p (i, j) / margX p i) * Real.log (p (i, j)) -
              (p (i, j) / margX p i) * Real.log (margX p i) := by
        intro j
        rw [Real.log_div (hp (i, j)).ne' hxi.ne']; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsum_ratio : ∑ j : Fin n, p (i, j) / margX p i = 1 := by
        rw [← Finset.sum_div]; exact div_self hxi.ne'
      rw [hsum_ratio, one_mul, mul_neg, mul_sub, Finset.mul_sum]
      have hcancel : ∑ j : Fin n, margX p i * ((p (i, j) / margX p i) * Real.log (p (i, j))) =
          ∑ j : Fin n, p (i, j) * Real.log (p (i, j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hxi.ne']
      rw [hcancel]; ring
    have hsum_eq : ∑ i : Fin m,
        margX p i * (-∑ j : Fin n, (p (i, j) / margX p i) *
            Real.log (p (i, j) / margX p i)) =
        ∑ i : Fin m, ((-∑ j : Fin n, p (i, j) * Real.log (p (i, j))) +
            margX p i * Real.log (margX p i)) :=
      Finset.sum_congr rfl fun i _ => hinner i
    dsimp only [finEnt]
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hcond_nn : 0 ≤ condEnt p := by
    unfold condEnt finEnt
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hpx_pos i).le ?_
    rw [neg_nonneg]
    refine Finset.sum_nonpos fun j _ => ?_
    have hle1 : p (i, j) / margX p i ≤ 1 :=
      (div_le_one (hpx_pos i)).mpr <|
        Finset.single_le_sum (f := fun k : Fin n => p (i, k))
          (fun k _ => (hp (i, k)).le) (Finset.mem_univ j)
    have hlog_np : Real.log (p (i, j) / margX p i) ≤ 0 :=
      Real.log_nonpos (div_pos (hp (i, j)) (hpx_pos i)).le hle1
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos (hp (i, j)) (hpx_pos i)).le hlog_np
  have hmi := mutual_info_kl_and_subadditivity.2 hm hn p hp hsp
  refine ⟨hchain, by linarith [hmi.1], ⟨hcond_nn, by linarith [hmi.2.2.1]⟩, ?_⟩
  constructor
  · intro heq; exact hmi.2.2.2.mp (by linarith)
  · intro hind; have := hmi.2.2.2.mpr hind; linarith

end EntropyChainRule

/-! ### 2. `JSD ≤ Jeffreys / 4` Domination & Exact Zero Characterization (`D15 × D19`) -/

section JSDJeffreys

/-- **D20 Theorem 2 (`JSD ≤ Jeffreys / 4` & Exact Zero Characterization)**:
Reusing `D19.jsd`, `D19.mixDist`, `D19.kl_jointly_convex`, `D15.klDiv`, and `D15.log_sum_ineq`:
For ANY `K ≥ 1` and strictly positive distributions `p, q : Fin K → ℝ` (`∑ p = ∑ q = 1`):
1. Exact Jeffreys domination: **`jsd p q ≤ (klDiv p q + klDiv q p) / 4`**;
2. Exact zero characterization: **`jsd p q = 0 ↔ p = q`**! -/
theorem jsd_kl_upper_and_pinning {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    jsd p q ≤ (klDiv p q + klDiv q p) / 4 ∧
    (jsd p q = 0 ↔ p = q) := by
  have hkl_self : ∀ r : Fin K → ℝ, (∀ i, 0 < r i) → klDiv r r = 0 := by
    intro r hr; unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [div_self (hr i).ne', Real.log_one, mul_zero]
  have hkl_pm : klDiv p (mixDist p q) ≤ (1 / 2) * klDiv p q := by
    have hjc := kl_jointly_convex p p p q (lam := 1 / 2) hp hp hp hq (by norm_num) (by norm_num)
    have harg1 : (fun i => (1 / 2 : ℝ) * p i + (1 - 1 / 2) * p i) = p := by funext i; ring
    have harg2 : (fun i => (1 / 2 : ℝ) * p i + (1 - 1 / 2) * q i) = mixDist p q := by
      funext i; unfold mixDist; ring
    rw [harg1, harg2, hkl_self p hp] at hjc
    linarith
  have hkl_qm : klDiv q (mixDist p q) ≤ (1 / 2) * klDiv q p := by
    have hjc := kl_jointly_convex q q q p (lam := 1 / 2) hq hq hq hp (by norm_num) (by norm_num)
    have harg1 : (fun i => (1 / 2 : ℝ) * q i + (1 - 1 / 2) * q i) = q := by funext i; ring
    have harg2 : (fun i => (1 / 2 : ℝ) * q i + (1 - 1 / 2) * p i) = mixDist p q := by
      funext i; unfold mixDist; ring
    rw [harg1, harg2, hkl_self q hq] at hjc
    linarith
  have hupper : jsd p q ≤ (klDiv p q + klDiv q p) / 4 := by
    unfold jsd; linarith
  have hm_pos : ∀ i : Fin K, 0 < mixDist p q i := fun i => by unfold mixDist; linarith [hp i, hq i]
  have hsm : ∑ i : Fin K, mixDist p q i = 1 := by
    unfold mixDist; rw [← Finset.sum_div, Finset.sum_add_distrib, hsp, hsq]; norm_num
  have hls_pm := log_sum_ineq Finset.univ p (mixDist p q)
    (fun i _ => (hp i).le) (fun i _ => hm_pos i)
    (by rw [hsp]; norm_num) (by rw [hsm]; norm_num)
  have hls_qm := log_sum_ineq Finset.univ q (mixDist p q)
    (fun i _ => (hq i).le) (fun i _ => hm_pos i)
    (by rw [hsq]; norm_num) (by rw [hsm]; norm_num)
  have hnn_pm : 0 ≤ klDiv p (mixDist p q) := by
    have h := hls_pm.1; rw [hsp, hsm, div_one, Real.log_one, mul_zero] at h; exact h
  have hnn_qm : 0 ≤ klDiv q (mixDist p q) := by
    have h := hls_qm.1; rw [hsq, hsm, div_one, Real.log_one, mul_zero] at h; exact h
  refine ⟨hupper, ?_⟩
  constructor
  · intro hz
    have hpm0 : klDiv p (mixDist p q) = 0 := by unfold jsd at hz; linarith
    funext i
    by_contra hne_i
    have hne_m : p i ≠ mixDist p q i := by unfold mixDist; intro h; apply hne_i; linarith
    have hstrict := hls_pm.2 ⟨i, Finset.mem_univ i, hp i, by
      rw [hsp, hsm, div_one]
      intro hr; exact hne_m ((div_eq_one_iff_eq (hm_pos i).ne').mp hr)⟩
    rw [hsp, hsm, div_one, Real.log_one, mul_zero] at hstrict
    unfold klDiv at hpm0; linarith
  · intro hpq
    subst hpq
    have hm_eq : mixDist p p = p := by funext i; unfold mixDist; ring
    unfold jsd; rw [hm_eq, hkl_self p hp]; norm_num

end JSDJeffreys

/-! ### 3. Hilbert `Proximal-Point` Multi-Step Unconditional Exponential Decay (`O21`) -/

section ProxIter

/-- **D20 Theorem 3 (Hilbert-Space `Proximal-Point` Multi-Step Unconditional Exponential Decay)**:
Reusing `O21.hilbert_proximal_firm_nonexp`, over ANY real inner-product space `E`, for ANY
step size `η > 0`, `μ > 0`, zero point `T xStar = 0`, `μ`-strongly monotone `T` along the
implicit trajectory `x (t + 1) + η • T (x (t + 1)) = x t`:
1. Exact geometric decay: **`‖x T_step - xStar‖ ≤ (1 / (1 + η * μ)) ^ T_step * ‖x 0 - xStar‖`**;
2. Unconditional exponential envelope:
   **`‖x T_step - xStar‖ ≤ exp (-(T_step : ℝ) * (η * μ / (1 + η * μ))) * ‖x 0 - xStar‖`**! -/
theorem hilbert_prox_iter_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) (x : ℕ → E) (xStar : E) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hzero : T xStar = 0) (steps : ℕ)
    (hstep : ∀ t < steps, x (t + 1) + η • T (x (t + 1)) = x t)
    (hsm : ∀ u : E, μ * ‖u - xStar‖ ^ 2 ≤ inner ℝ (T u - T xStar) (u - xStar)) :
    ‖x steps - xStar‖ ≤ (1 / (1 + η * μ)) ^ steps * ‖x 0 - xStar‖ ∧
    ‖x steps - xStar‖ ≤
      Real.exp (-(steps : ℝ) * (η * μ / (1 + η * μ))) * ‖x 0 - xStar‖ := by
  have hden : 0 < 1 + η * μ := by linarith [mul_pos hη hμ]
  have hq_nn : 0 ≤ 1 / (1 + η * μ) := div_nonneg zero_le_one hden.le
  have hgeom : ∀ n : ℕ, n ≤ steps →
      ‖x n - xStar‖ ≤ (1 / (1 + η * μ)) ^ n * ‖x 0 - xStar‖ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hv : xStar + η • T xStar = xStar := by rw [hzero, smul_zero, add_zero]
      have hone := (hilbert_proximal_firm_nonexp T hη (hstep k hk) hv).2 hμ (hsm (x (k + 1)))
      calc ‖x (k + 1) - xStar‖
          ≤ (1 / (1 + η * μ)) * ‖x k - xStar‖ := hone
        _ ≤ (1 / (1 + η * μ)) * ((1 / (1 + η * μ)) ^ k * ‖x 0 - xStar‖) :=
            mul_le_mul_of_nonneg_left hprev hq_nn
        _ = (1 / (1 + η * μ)) ^ (k + 1) * ‖x 0 - xStar‖ := by rw [pow_succ']; ring
  have hbase_exp : 1 / (1 + η * μ) ≤ Real.exp (-(η * μ / (1 + η * μ))) := by
    have heq : 1 / (1 + η * μ) = 1 + (-(η * μ / (1 + η * μ))) := by
      field_simp [hden.ne']; ring
    rw [heq]
    linarith [Real.add_one_le_exp (-(η * μ / (1 + η * μ)))]
  have hpow_exp : (1 / (1 + η * μ)) ^ steps ≤
      Real.exp (-(steps : ℝ) * (η * μ / (1 + η * μ))) := by
    calc (1 / (1 + η * μ)) ^ steps
        ≤ (Real.exp (-(η * μ / (1 + η * μ)))) ^ steps :=
            pow_le_pow_left₀ hq_nn hbase_exp steps
      _ = Real.exp ((steps : ℝ) * (-(η * μ / (1 + η * μ)))) := (Real.exp_nat_mul _ steps).symm
      _ = Real.exp (-(steps : ℝ) * (η * μ / (1 + η * μ))) := by congr 1; ring
  have hg := hgeom steps le_rfl
  exact ⟨hg, le_trans hg (mul_le_mul_of_nonneg_right hpow_exp (norm_nonneg _))⟩

end ProxIter

/-! ### 4. Concrete Quantitative Witnesses (`chain_jsd_prox_d20_witness`) -/

section Witnesses

/-- **D20 Theorem 4 (Concrete Quantitative Witnesses — 20th `D` Milestone!)**:
1. `2×2` correlated `p_corr`: exact chain rule `H(X, Y) = H(X) + H(Y | X)` and strict
   `H(Y | X) < H(Y)`;
2. `JSD` vs. Jeffreys on `p = (1/4, 3/4), q = (3/4, 1/4)`: `0 < jsd p q ≤ (klDiv p q + klDiv q p) / 4`;
3. `ℝ²` 2-step resolvent `T x = 2 • x, η = 1, x₀ = (9, 18) → x₂ = (1, 2)`:
   exact **`‖x₂‖² = 5 = (1/3)^4 * 405`**! -/
theorem chain_jsd_prox_d20_witness :
    (let p_corr : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 3 / 8 else 1 / 8
     finEnt p_corr = finEnt (margX p_corr) + condEnt p_corr ∧
     condEnt p_corr < finEnt (margY p_corr)) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     0 < jsd p q ∧ jsd p q ≤ (klDiv p q + klDiv q p) / 4) ∧
    (let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t =>
       if t = 0 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![9, 18]
       else if t = 1 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 6]
       else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     ‖x 2‖ ≤ (1 / (1 + (1 : ℝ) * 2)) ^ 2 * ‖x 0‖ ∧
     ‖x 2‖ ^ 2 = (1 / 3 : ℝ) ^ 4 * ‖x 0‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p_corr
    have hc := entropy_chain_rule_and_cond (m := 2) (n := 2) (by norm_num) (by norm_num) p_corr
      (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> norm_num [p_corr])
      (by rw [Fintype.sum_prod_type]; simp [p_corr, Fin.sum_univ_two]; norm_num)
    have hnot : ¬ ∀ i j : Fin 2, p_corr (i, j) = margX p_corr i * margY p_corr j := by
      intro h; have h00 := h 0 0
      simp [p_corr, margX, margY, Fin.sum_univ_two] at h00; norm_num at h00
    have hne : condEnt p_corr ≠ finEnt (margY p_corr) := fun h => hnot (hc.2.2.2.mp h)
    exact ⟨hc.1, lt_of_le_of_ne hc.2.2.1.2 hne⟩
  · intro p q
    have hj := jsd_kl_upper_and_pinning (K := 2) (by norm_num) p q
      (fun i => by fin_cases i <;> norm_num [p])
      (fun i => by fin_cases i <;> norm_num [q])
      (by simp [p, Fin.sum_univ_two]; norm_num)
      (by simp [q, Fin.sum_univ_two]; norm_num)
    have hne_pq : p ≠ q := by
      intro h; have := congr_fun h 0; simp [p, q] at this; norm_num at this
    have hnn := (jsd_identity_and_bounds (K := 2) (by norm_num) p q
      (fun i => by fin_cases i <;> norm_num [p])
      (fun i => by fin_cases i <;> norm_num [q])
      (by simp [p, Fin.sum_univ_two]; norm_num)
      (by simp [q, Fin.sum_univ_two]; norm_num)).2.2.1.1
    exact ⟨lt_of_le_of_ne hnn (fun hz => hne_pq (hj.2.mp hz.symm)), hj.1⟩
  · intro x
    have hres := (hilbert_prox_iter_descent (E := EuclideanSpace ℝ (Fin 2))
      (fun z => (2 : ℝ) • z) x 0 (η := 1) (μ := 2)
      (by norm_num) (by norm_num) (by simp) 2
      (fun t ht => by
        interval_cases t
        · ext i; fin_cases i <;> simp [x] <;> norm_num
        · ext i; fin_cases i <;> simp [x] <;> norm_num)
      (fun u => by
        simp only [sub_zero, smul_zero, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        linarith)).1
    simp only [sub_zero] at hres
    have h2 : ‖x 2‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
    have h0 : ‖x 0‖ ^ 2 = 405 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
    exact ⟨hres, by rw [h2, h0]; norm_num⟩

end Witnesses

end TheoryLab.NNSubRiemannian
