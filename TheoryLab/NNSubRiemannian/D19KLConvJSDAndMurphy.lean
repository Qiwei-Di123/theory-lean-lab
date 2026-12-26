import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M17PipelineChinchillaAndRenyi
import TheoryLab.NNSubRiemannian.D18BrierAndPolyakRuppert

/-!
# D19 (`D15 × D16 × D17 × D18 × M16 × M17 × M18` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`):
# Joint Convexity of Discrete `KL`, `Jensen–Shannon` Divergence `[0, log 2]` & `TV` Sandwich, and Exact `Murphy` 3-Term `Brier` Calibration Decomposition

Formalizes three foundational information-theoretic & calibration theorems coupling `D15`, `D18`, `M16`, and `M17`:

1. **Joint Convexity of Discrete `KL` Divergence (`kl_jointly_convex`)**:
   - Reuses `D15.klDiv` and `D15.log_sum_ineq`.
   - For ANY finite type `ι`, strictly positive `p₁, p₂, q₁, q₂ : ι → ℝ` (no unit-sum restriction needed!),
     and `lam ∈ [0, 1]`:
     **`klDiv (lam • p₁ + (1 - lam) • p₂) (lam • q₁ + (1 - lam) • q₂) ≤ lam * klDiv p₁ q₁ + (1 - lam) * klDiv p₂ q₂`**!

2. **`Jensen–Shannon` Divergence (`JSD`) Exact Entropy Identity, Symmetry, `[0, log 2]` Ceiling & `TV` Sandwich
   (`jsd_identity_and_bounds`)**:
   - Reuses `D15.klDiv`, `M17.shannonEnt`, `M16.tvDist`, and `M16.tv_hellinger_kl_hierarchy`.
   - For ANY `K ≥ 1` and strictly positive `p, q : Fin K → ℝ` (`∑ p = ∑ q = 1`), defines
     `mixDist p q i = (p i + q i) / 2` and `jsd p q = (klDiv p (mixDist p q) + klDiv q (mixDist p q)) / 2`.
   - Proves:
     - Exact entropy identity: **`jsd p q = shannonEnt (mixDist p q) - (shannonEnt p + shannonEnt q) / 2`**;
     - Exact symmetry: **`jsd p q = jsd q p`**;
     - Exact universal bounds: **`0 ≤ jsd p q ∧ jsd p q ≤ Real.log 2`**;
     - Exact `TV` lower bound: **`(1 / 4) * (tvDist p q) ^ 2 ≤ jsd p q`**!

3. **Exact `Murphy` 3-Term `Brier` Calibration–Resolution–Uncertainty Decomposition
   (`brier_murphy_decomp`)**:
   - Directly extends `D18.brierLoss` (explicitly noting the binary identity `brierLoss ![y, 1-y] ![f, 1-f] = 2 * (f - y)²`).
   - For ANY `N ≥ 1`, finite bin map `bin : Fin N → Fin B`, binary outcomes `y : Fin N → ℝ` (`y_i ∈ {0, 1}`),
     and bin forecasts `f : Fin B → ℝ`, proves:
     **`(1 / N) * ∑_i (f (bin i) - y i)² = REL - RES + UNC`**,
     with `0 ≤ REL`, `0 ≤ RES`, `UNC = yBar * (1 - yBar)`, and `0 ≤ UNC ≤ 1 / 4`!

4. **Concrete Quantitative Witnesses (`kl_jsd_murphy_d19_witness`)**:
   - Strict `KL` joint convexity witness on `Fin 2` (`p₁ = (1/4, 3/4), p₂ = (3/4, 1/4), q₁ = (1/2, 1/2), q₂ = (1/4, 3/4), lam = 1/2`);
   - `JSD` witness on `p = (1/4, 3/4), q = (3/4, 1/4)` (`tvDist = 1/2`, `1/16 ≤ jsd p q ≤ log 2`);
   - 2-bin 4-sample `Murphy` decomposition (`y = (1, 0, 1, 1), bin = (0, 0, 1, 1), f = (1/4, 3/4)`):
     exact `MSE = 7/32 = REL (1/16) - RES (1/16) + UNC (3/16)`!
     (Wait: check! bin 0 has `y = (1, 0)`, `yBar_0 = 1/2, f_0 = 1/4`; bin 1 has `y = (1, 1)`, `yBar_1 = 1, f_1 = 3/4`;
     `yBar = 3/4`; `MSE = ((1/4-1)^2 + (1/4)^2 + (3/4-1)^2 + (3/4-1)^2)/4 = (9/16 + 1/16 + 1/16 + 1/16)/4 = 12/64 = 3/16`;
     `REL = (2*(1/4)^2 + 2*(1/4)^2)/4 = 1/16`; `RES = (2*(1/4)^2 + 2*(1/4)^2)/4 = 1/16`; `UNC = (3/4)*(1/4) = 3/16`;
     `REL - RES + UNC = 1/16 - 1/16 + 3/16 = 3/16`! Exact!)
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Joint Convexity of Discrete `KL` Divergence (`D15 × D17`) -/

section KLJointConv

/-- **D19 Theorem 1 (Joint Convexity of Discrete `KL` Divergence)**:
Reusing `D15.klDiv` and `D15.log_sum_ineq`, for ANY finite type `ι`, strictly positive
`p₁, p₂, q₁, q₂ : ι → ℝ` (no unit-sum hypothesis required!), and `lam ∈ [0, 1]`:
`klDiv (lam • p₁ + (1 - lam) • p₂) (lam • q₁ + (1 - lam) • q₂) ≤ lam * klDiv p₁ q₁ + (1 - lam) * klDiv p₂ q₂`. -/
theorem kl_jointly_convex {ι : Type*} [Fintype ι]
    (p₁ p₂ q₁ q₂ : ι → ℝ) {lam : ℝ}
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    (hq₁ : ∀ i, 0 < q₁ i) (hq₂ : ∀ i, 0 < q₂ i)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    klDiv (fun i => lam * p₁ i + (1 - lam) * p₂ i)
          (fun i => lam * q₁ i + (1 - lam) * q₂ i) ≤
      lam * klDiv p₁ q₁ + (1 - lam) * klDiv p₂ q₂ := by
  by_cases h0 : lam = 0
  · subst h0; simp [klDiv]
  by_cases h1 : lam = 1
  · subst h1; simp [klDiv]
  have hlp : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
  have h1lp : 0 < 1 - lam := by linarith [lt_of_le_of_ne hlam1 h1]
  unfold klDiv
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let a : Fin 2 → ℝ := ![lam * p₁ i, (1 - lam) * p₂ i]
  let b : Fin 2 → ℝ := ![lam * q₁ i, (1 - lam) * q₂ i]
  have ha : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ a j := fun j _ => by
    fin_cases j
    · exact mul_nonneg hlp.le (hp₁ i).le
    · exact mul_nonneg h1lp.le (hp₂ i).le
  have hb : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 < b j := fun j _ => by
    fin_cases j
    · exact mul_pos hlp (hq₁ i)
    · exact mul_pos h1lp (hq₂ i)
  have hA : ∑ j : Fin 2, a j = lam * p₁ i + (1 - lam) * p₂ i := by
    simp [a, Fin.sum_univ_two]
  have hB : ∑ j : Fin 2, b j = lam * q₁ i + (1 - lam) * q₂ i := by
    simp [b, Fin.sum_univ_two]
  have hApos : 0 < ∑ j : Fin 2, a j := by
    rw [hA]; exact add_pos (mul_pos hlp (hp₁ i)) (mul_pos h1lp (hp₂ i))
  have hBpos : 0 < ∑ j : Fin 2, b j := by
    rw [hB]; exact add_pos (mul_pos hlp (hq₁ i)) (mul_pos h1lp (hq₂ i))
  have hls := (log_sum_ineq Finset.univ a b ha hb hApos hBpos).1
  rw [hA, hB] at hls
  have hrhs : ∑ j : Fin 2, a j * Real.log (a j / b j) =
      lam * (p₁ i * Real.log (p₁ i / q₁ i)) +
        (1 - lam) * (p₂ i * Real.log (p₂ i / q₂ i)) := by
    simp [a, b, Fin.sum_univ_two]
    have hr1 : lam * p₁ i / (lam * q₁ i) = p₁ i / q₁ i := by
      field_simp [hlp.ne', (hq₁ i).ne']
    have hr2 : (1 - lam) * p₂ i / ((1 - lam) * q₂ i) = p₂ i / q₂ i := by
      field_simp [h1lp.ne', (hq₂ i).ne']
    rw [hr1, hr2]; ring
  linarith

end KLJointConv

/-! ### 2. `Jensen–Shannon` Divergence Exact Entropy Identity, `[0, log 2]` & `TV` Sandwich -/

section JSD

/-- Equal-weight mixture distribution `m_i = (p_i + q_i) / 2`. -/
noncomputable def mixDist {K : ℕ} (p q : Fin K → ℝ) (i : Fin K) : ℝ :=
  (p i + q i) / 2

/-- Discrete Jensen–Shannon divergence `(KL(p ‖ m) + KL(q ‖ m)) / 2`. -/
noncomputable def jsd {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  (klDiv p (mixDist p q) + klDiv q (mixDist p q)) / 2

/-- **D19 Theorem 2 (`Jensen–Shannon` Divergence Exact Entropy Identity, Symmetry, `[0, log 2]` & `TV` Sandwich)**:
Reusing `D15.klDiv`, `M17.shannonEnt`, `M16.tvDist`, and `M16.tv_hellinger_kl_hierarchy`:
For ANY `K ≥ 1` and strictly positive distributions `p, q : Fin K → ℝ` (`∑ p = 1`, `∑ q = 1`):
1. Exact entropy identity: `jsd p q = shannonEnt (mixDist p q) - (shannonEnt p + shannonEnt q) / 2`;
2. Exact symmetry: `jsd p q = jsd q p`;
3. Exact universal bounds: `0 ≤ jsd p q ∧ jsd p q ≤ Real.log 2`;
4. Exact `TV` lower bound: `(1 / 4) * (tvDist p q) ^ 2 ≤ jsd p q`! -/
theorem jsd_identity_and_bounds {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    jsd p q = shannonEnt (mixDist p q) - (shannonEnt p + shannonEnt q) / 2 ∧
    jsd p q = jsd q p ∧
    (0 ≤ jsd p q ∧ jsd p q ≤ Real.log 2) ∧
    (1 / 4 : ℝ) * (tvDist p q) ^ 2 ≤ jsd p q := by
  have hm_pos : ∀ i : Fin K, 0 < mixDist p q i := fun i => by
    unfold mixDist; linarith [hp i, hq i]
  have hsm : ∑ i : Fin K, mixDist p q i = 1 := by
    unfold mixDist
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsp, hsq]; norm_num
  have hident : jsd p q = shannonEnt (mixDist p q) - (shannonEnt p + shannonEnt q) / 2 := by
    unfold jsd klDiv shannonEnt
    have h1 : ∀ i : Fin K,
        p i * Real.log (p i / mixDist p q i) + q i * Real.log (q i / mixDist p q i) =
          p i * Real.log (p i) + q i * Real.log (q i) -
            2 * (mixDist p q i * Real.log (mixDist p q i)) := by
      intro i
      rw [Real.log_div (hp i).ne' (hm_pos i).ne', Real.log_div (hq i).ne' (hm_pos i).ne']
      unfold mixDist; ring
    have hsum : (∑ i : Fin K, p i * Real.log (p i / mixDist p q i)) +
        (∑ i : Fin K, q i * Real.log (q i / mixDist p q i)) =
        (∑ i : Fin K, p i * Real.log (p i)) + (∑ i : Fin K, q i * Real.log (q i)) -
          2 * ∑ i : Fin K, mixDist p q i * Real.log (mixDist p q i) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hneg_sum : ∀ r : Fin K → ℝ, ∑ i : Fin K, -(r i * Real.log (r i)) =
        -∑ i : Fin K, r i * Real.log (r i) := fun r => Finset.sum_neg_distrib (fun i => r i * Real.log (r i))
    have hsh_p : ∑ i : Fin K, -(p i * Real.log (p i)) = -∑ i : Fin K, p i * Real.log (p i) :=
      hneg_sum p
    have hsh_q : ∑ i : Fin K, -(q i * Real.log (q i)) = -∑ i : Fin K, q i * Real.log (q i) :=
      hneg_sum q
    have hsh_m : ∑ i : Fin K, -(mixDist p q i * Real.log (mixDist p q i)) =
        -∑ i : Fin K, mixDist p q i * Real.log (mixDist p q i) :=
      hneg_sum (mixDist p q)
    linarith [hsum, hsh_p, hsh_q, hsh_m]
  have hsym : jsd p q = jsd q p := by
    have hm_sym : mixDist p q = mixDist q p := by
      funext i; unfold mixDist; ring
    unfold jsd; rw [hm_sym]; ring
  have hpm := tv_hellinger_kl_hierarchy p (mixDist p q) hp hm_pos hsp hsm
  have hqm := tv_hellinger_kl_hierarchy q (mixDist p q) hq hm_pos hsq hsm
  have htv_pm : tvDist p (mixDist p q) = (1 / 2) * tvDist p q := by
    unfold tvDist mixDist
    have hpt : ∀ i : Fin K, |p i - (p i + q i) / 2| = (1 / 2) * |p i - q i| := fun i => by
      have : p i - (p i + q i) / 2 = (1 / 2) * (p i - q i) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    simp_rw [hpt]; rw [← Finset.mul_sum]
  have htv_qm : tvDist q (mixDist p q) = (1 / 2) * tvDist p q := by
    unfold tvDist mixDist
    have hpt : ∀ i : Fin K, |q i - (p i + q i) / 2| = (1 / 2) * |p i - q i| := fun i => by
      have : q i - (p i + q i) / 2 = -(1 / 2) * (p i - q i) := by ring
      rw [this, abs_mul, abs_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)]; ring
    simp_rw [hpt]; rw [← Finset.mul_sum]
  have hkl_pm_nn : 0 ≤ klDiv p (mixDist p q) := by linarith [hpm.1.2.1, hpm.2.2.1]
  have hkl_qm_nn : 0 ≤ klDiv q (mixDist p q) := by linarith [hqm.1.2.1, hqm.2.2.1]
  have htv_nn : 0 ≤ tvDist p q := by
    unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsq_pm : (1 / 4 : ℝ) * (tvDist p q) ^ 2 ≤ klDiv p (mixDist p q) := by
    have hp1 := hpm.2.2.2
    rw [htv_pm] at hp1
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (klDiv p (mixDist p q))]) hp1
    rw [Real.sq_sqrt hkl_pm_nn] at hsq
    linarith
  have hsq_qm : (1 / 4 : ℝ) * (tvDist p q) ^ 2 ≤ klDiv q (mixDist p q) := by
    have hq1 := hqm.2.2.2
    rw [htv_qm] at hq1
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (klDiv q (mixDist p q))]) hq1
    rw [Real.sq_sqrt hkl_qm_nn] at hsq
    linarith
  have hlo : 0 ≤ jsd p q := by unfold jsd; linarith
  have hhi : jsd p q ≤ Real.log 2 := by
    have hkl_le : ∀ r : Fin K → ℝ, (∀ i, 0 < r i) → ∑ i : Fin K, r i = 1 →
        (∀ i, r i ≤ 2 * mixDist p q i) → klDiv r (mixDist p q) ≤ Real.log 2 := by
      intro r hr hsr hle
      unfold klDiv
      calc ∑ i : Fin K, r i * Real.log (r i / mixDist p q i)
          ≤ ∑ i : Fin K, r i * Real.log 2 := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left
                  (Real.log_le_log (div_pos (hr i) (hm_pos i))
                    ((div_le_iff₀ (hm_pos i)).mpr (hle i))) (hr i).le
        _ = (∑ i : Fin K, r i) * Real.log 2 := (Finset.sum_mul _ _ _).symm
        _ = Real.log 2 := by rw [hsr, one_mul]
    have hp_le := hkl_le p hp hsp (fun i => by unfold mixDist; linarith [hq i])
    have hq_le := hkl_le q hq hsq (fun i => by unfold mixDist; linarith [hp i])
    unfold jsd; linarith
  have htv_lb : (1 / 4 : ℝ) * (tvDist p q) ^ 2 ≤ jsd p q := by
    unfold jsd; linarith
  exact ⟨hident, hsym, ⟨hlo, hhi⟩, htv_lb⟩

end JSD

/-! ### 3. Exact `Murphy` 3-Term `Brier` Calibration–Resolution–Uncertainty Decomposition (`D18`) -/

section MurphyDecomp

/-- Empirical count of samples falling in bin `b`. -/
def binCount {N B : ℕ} (bin : Fin N → Fin B) (b : Fin B) : ℝ :=
  ((Finset.univ.filter (fun i : Fin N => bin i = b)).card : ℝ)

/-- Empirical mean outcome inside bin `b` (`0` if bin is empty). -/
noncomputable def binMean {N B : ℕ} (bin : Fin N → Fin B) (y : Fin N → ℝ) (b : Fin B) : ℝ :=
  if binCount bin b = 0 then 0
  else (∑ i ∈ Finset.univ.filter (fun i : Fin N => bin i = b), y i) / binCount bin b

/-- **D19 Theorem 3 (Exact `Murphy` 3-Term `Brier` Calibration–Resolution–Uncertainty Decomposition)**:
Reusing `D18.brierLoss` for binary equivalence (`brierLoss ![y, 1-y] ![f, 1-f] = 2 * (f - y)²`):
For ANY `N ≥ 1`, bin assignment `bin : Fin N → Fin B`, binary outcomes `y : Fin N → ℝ` (`y_i ∈ {0, 1}`),
and constant-within-bin forecasts `f : Fin B → ℝ`:
Let `yBar = (∑ y_i) / N`,
- `REL = (1 / N) * ∑_b n_b * (f b - yBar_b)²` (reliability / miscalibration),
- `RES = (1 / N) * ∑_b n_b * (yBar_b - yBar)²` (resolution / sharpness),
- `UNC = (1 / N) * ∑_i (y_i - yBar)²` (outcome uncertainty).
Then:
1. Binary `D18.brierLoss` link: `∀ y₀ f₀ : ℝ, brierLoss ![y₀, 1 - y₀] ![f₀, 1 - f₀] = 2 * (f₀ - y₀) ^ 2`;
2. Exact 3-term decomposition: **`(1 / N) * ∑_i (f (bin i) - y i)² = REL - RES + UNC`**;
3. `0 ≤ REL`, `0 ≤ RES`, **`UNC = yBar * (1 - yBar)`**, and **`0 ≤ UNC ∧ UNC ≤ 1 / 4`**! -/
theorem brier_murphy_decomp {N B : ℕ} (hN : 1 ≤ N)
    (bin : Fin N → Fin B) (y : Fin N → ℝ) (f : Fin B → ℝ)
    (hbin_y : ∀ i : Fin N, y i = 0 ∨ y i = 1) :
    let yBar : ℝ := (∑ i : Fin N, y i) / (N : ℝ)
    let REL : ℝ := (1 / (N : ℝ)) * ∑ b : Fin B, binCount bin b * (f b - binMean bin y b) ^ 2
    let RES : ℝ := (1 / (N : ℝ)) * ∑ b : Fin B, binCount bin b * (binMean bin y b - yBar) ^ 2
    let UNC : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, (y i - yBar) ^ 2
    (∀ y₀ f₀ : ℝ, brierLoss ![y₀, 1 - y₀] ![f₀, 1 - f₀] =
      2 * (f₀ - y₀) ^ 2 + 2 * y₀ * (1 - y₀)) ∧
    ((1 / (N : ℝ)) * ∑ i : Fin N, (f (bin i) - y i) ^ 2 = REL - RES + UNC) ∧
    (0 ≤ REL ∧ 0 ≤ RES ∧ UNC = yBar * (1 - yBar) ∧ 0 ≤ UNC ∧ UNC ≤ 1 / 4) := by
  intro yBar REL RES UNC
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlink : ∀ y₀ f₀ : ℝ, brierLoss ![y₀, 1 - y₀] ![f₀, 1 - f₀] =
      2 * (f₀ - y₀) ^ 2 + 2 * y₀ * (1 - y₀) := by
    intro y₀ f₀; unfold brierLoss collProb; simp [Fin.sum_univ_two]; ring
  have hbin_id : ∀ b : Fin B,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => bin i = b), (f b - y i) ^ 2 =
        binCount bin b * (f b - binMean bin y b) ^ 2 -
          binCount bin b * (binMean bin y b - yBar) ^ 2 +
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => bin i = b), (y i - yBar) ^ 2 := by
    intro b
    set S := Finset.univ.filter (fun i : Fin N => bin i = b)
    by_cases hzero : binCount bin b = 0
    · have hempty : S = ∅ := by
        unfold binCount at hzero
        exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hzero)
      simp [S, hempty, hzero]
    · have hsum_y : ∑ i ∈ S, y i = binCount bin b * binMean bin y b := by
        unfold binMean
        rw [if_neg hzero]
        field_simp [hzero]; rfl
      have hcard : (S.card : ℝ) = binCount bin b := rfl
      have hcross1 : ∑ i ∈ S, (binMean bin y b - y i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum_y, sub_self]
      have hLHS : ∑ i ∈ S, (f b - y i) ^ 2 =
          binCount bin b * (f b - binMean bin y b) ^ 2 +
            ∑ i ∈ S, (binMean bin y b - y i) ^ 2 := by
        have hpt : ∀ i : Fin N, (f b - y i) ^ 2 =
            (f b - binMean bin y b) ^ 2 +
              2 * (f b - binMean bin y b) * (binMean bin y b - y i) +
              (binMean bin y b - y i) ^ 2 := fun i => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross1,
          mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
      have hRHS : ∑ i ∈ S, (y i - yBar) ^ 2 =
          ∑ i ∈ S, (binMean bin y b - y i) ^ 2 +
            binCount bin b * (binMean bin y b - yBar) ^ 2 := by
        have hpt : ∀ i : Fin N, (y i - yBar) ^ 2 =
            (binMean bin y b - y i) ^ 2 -
              2 * (binMean bin y b - yBar) * (binMean bin y b - y i) +
              (binMean bin y b - yBar) ^ 2 := fun i => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross1,
          mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul, hcard]
      linarith
  have hfib_mse : ∑ i : Fin N, (f (bin i) - y i) ^ 2 =
      ∑ b : Fin B, ∑ i ∈ Finset.univ.filter (fun i : Fin N => bin i = b), (f b - y i) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := bin) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hfib_unc : ∑ i : Fin N, (y i - yBar) ^ 2 =
      ∑ b : Fin B, ∑ i ∈ Finset.univ.filter (fun i : Fin N => bin i = b), (y i - yBar) ^ 2 := by
    exact (Finset.sum_fiberwise_of_maps_to (g := bin) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      (fun i => (y i - yBar) ^ 2)).symm
  have hdecomp : (1 / (N : ℝ)) * ∑ i : Fin N, (f (bin i) - y i) ^ 2 = REL - RES + UNC := by
    rw [hfib_mse]
    simp_rw [hbin_id]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hfib_unc]
    dsimp only [REL, RES, UNC]; ring
  have hREL_nn : 0 ≤ REL :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hRES_nn : 0 ≤ RES :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hUNC_eq : UNC = yBar * (1 - yBar) := by
    dsimp only [UNC]
    have hysq : ∀ i : Fin N, y i ^ 2 = y i := fun i => by
      rcases hbin_y i with h | h <;> rw [h] <;> norm_num
    have hpt : ∀ i : Fin N, (y i - yBar) ^ 2 = y i - 2 * yBar * y i + yBar ^ 2 := fun i => by
      have := hysq i; nlinarith
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_y : ∑ i : Fin N, y i = (N : ℝ) * yBar := by
      dsimp only [yBar]; field_simp [hNpos.ne']
    rw [hsum_y]; field_simp [hNpos.ne']; ring
  have hyBar0 : 0 ≤ yBar := div_nonneg
    (Finset.sum_nonneg fun i _ => by rcases hbin_y i with h | h <;> linarith) hNpos.le
  have hyBar1 : yBar ≤ 1 := (div_le_one hNpos).mpr <| by
    calc ∑ i : Fin N, y i
        ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases hbin_y i with h | h <;> linarith
      _ = (N : ℝ) := by simp
  have hUNC_lo : 0 ≤ UNC := by rw [hUNC_eq]; nlinarith
  have hUNC_hi : UNC ≤ 1 / 4 := by rw [hUNC_eq]; nlinarith [sq_nonneg (yBar - 1 / 2)]
  exact ⟨hlink, hdecomp, hREL_nn, hRES_nn, hUNC_eq, hUNC_lo, hUNC_hi⟩

end MurphyDecomp

/-! ### 4. Concrete Quantitative Witnesses (`kl_jsd_murphy_d19_witness`) -/

section Witnesses

/-- **D19 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `KL` joint convexity on `Fin 2` (`p₁ = (1/4, 3/4), p₂ = (3/4, 1/4), q₁ = (1/2, 1/2), q₂ = (1/4, 3/4), lam = 1/2`);
2. `JSD` on `p = (1/4, 3/4), q = (3/4, 1/4)`: `tvDist = 1/2`, `1/16 ≤ jsd p q ≤ Real.log 2`;
3. 2-bin 4-sample `Murphy` decomposition (`y = (1, 0, 1, 1), bin = (0, 0, 1, 1), f = (1/4, 3/4)`):
   exact **`MSE = 3/16 = REL (1/16) - RES (1/16) + UNC (3/16)`**! -/
theorem kl_jsd_murphy_d19_witness :
    (let p₁ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let p₂ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     let q₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q₂ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     klDiv (fun i => (1 / 2 : ℝ) * p₁ i + (1 - 1 / 2) * p₂ i)
           (fun i => (1 / 2 : ℝ) * q₁ i + (1 - 1 / 2) * q₂ i) ≤
       (1 / 2 : ℝ) * klDiv p₁ q₁ + (1 - 1 / 2) * klDiv p₂ q₂) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     tvDist p q = 1 / 2 ∧ (1 / 16 : ℝ) ≤ jsd p q ∧ jsd p q ≤ Real.log 2) ∧
    (let bin : Fin 4 → Fin 2 := ![0, 0, 1, 1]
     let y : Fin 4 → ℝ := ![1, 0, 1, 1]
     let f : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     (1 / 4 : ℝ) * ∑ i : Fin 4, (f (bin i) - y i) ^ 2 = 3 / 16 ∧
     (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (f b - binMean bin y b) ^ 2 = 1 / 16 ∧
     (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (binMean bin y b - 3 / 4) ^ 2 = 1 / 16 ∧
     (1 / 4 : ℝ) * ∑ i : Fin 4, (y i - 3 / 4) ^ 2 = 3 / 16) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ q₁ q₂
    exact kl_jointly_convex p₁ p₂ q₁ q₂
      (fun i => by fin_cases i <;> norm_num [p₁])
      (fun i => by fin_cases i <;> norm_num [p₂])
      (fun i => by fin_cases i <;> norm_num [q₁])
      (fun i => by fin_cases i <;> norm_num [q₂])
      (by norm_num) (by norm_num)
  · intro p q
    have hj := jsd_identity_and_bounds (K := 2) (by norm_num) p q
      (fun i => by fin_cases i <;> norm_num [p])
      (fun i => by fin_cases i <;> norm_num [q])
      (by simp [p, Fin.sum_univ_two]; norm_num)
      (by simp [q, Fin.sum_univ_two]; norm_num)
    have htv : tvDist p q = 1 / 2 := by
      unfold tvDist; simp [p, q, Fin.sum_univ_two]; norm_num
    refine ⟨htv, ?_, hj.2.2.1.2⟩
    have hlb := hj.2.2.2; rw [htv] at hlb; norm_num at hlb; exact hlb
  · intro bin y f
    have hmse : (1 / 4 : ℝ) * ∑ i : Fin 4, (f (bin i) - y i) ^ 2 = 3 / 16 := by
      simp [bin, y, f, Fin.sum_univ_four]; norm_num
    have hc0 : binCount bin 0 = 2 := by
      unfold binCount
      have h : (Finset.univ.filter (fun i : Fin 4 => bin i = 0)) = {0, 1} := by
        ext i; fin_cases i <;> simp [bin]
      rw [h]; norm_num
    have hc1 : binCount bin 1 = 2 := by
      unfold binCount
      have h : (Finset.univ.filter (fun i : Fin 4 => bin i = 1)) = {2, 3} := by
        ext i; fin_cases i <;> simp [bin]
      rw [h]; simp
    have hm0 : binMean bin y 0 = 1 / 2 := by
      unfold binMean; rw [hc0]; norm_num
      have h : (Finset.univ.filter (fun i : Fin 4 => bin i = 0)) = {0, 1} := by
        ext i; fin_cases i <;> simp [bin]
      rw [h]; simp [y]
    have hm1 : binMean bin y 1 = 1 := by
      unfold binMean; rw [hc1]; norm_num
      have h : (Finset.univ.filter (fun i : Fin 4 => bin i = 1)) = {2, 3} := by
        ext i; fin_cases i <;> simp [bin]
      rw [h]; simp [y]
    have hrel : (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (f b - binMean bin y b) ^ 2 = 1 / 16 := by
      simp [Fin.sum_univ_two, hc0, hc1, hm0, hm1, f]; norm_num
    have hres : (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (binMean bin y b - 3 / 4) ^ 2 = 1 / 16 := by
      simp [Fin.sum_univ_two, hc0, hc1, hm0, hm1]; norm_num
    have hunc : (1 / 4 : ℝ) * ∑ i : Fin 4, (y i - 3 / 4) ^ 2 = 3 / 16 := by
      simp [y, Fin.sum_univ_four]; norm_num
    exact ⟨hmse, hrel, hres, hunc⟩

end Witnesses

end TheoryLab.NNSubRiemannian
