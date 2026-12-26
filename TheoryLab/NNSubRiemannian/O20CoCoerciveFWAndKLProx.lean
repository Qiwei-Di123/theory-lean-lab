import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O19ProjSubgradNS3IterAndCond
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro

/-!
# O20 (`O01 × O02 × O15 × O17 × O18 × O19 × D15 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# Hilbert Co-Coercive `(μ, L)`-GD Contraction (Grounding `O19.gdCondRate`), Projection-Free `Frank–Wolfe` `O(1/T)` Rate & Exact Simplex `KL`-Proximal Softmax

Formalizes three core optimization theorems tying `O17`, `O19`, `D15`, and `D16` together:

1. **Hilbert-Space Co-Coercive `(μ, L)`-Strongly Convex GD Optimal Contraction
   (`hilbert_sc_smooth_gd_contraction`)**:
   - Directly grounds `O19.gdCondRate κ = (κ - 1) / (κ + 1)` from first principles in ANY real
     inner-product space `E`!
   - Given `0 < μ ≤ L`, fixed point `g xStar = 0`, and `(μ, L)` co-coercivity:
     `∀ x, (μ * L / (μ + L)) * ‖x - xStar‖² + (1 / (μ + L)) * ‖g x - g xStar‖² ≤ ⟪g x - g xStar, x - xStar⟫_ℝ`:
     - For ANY `0 < η ≤ 2 / (L + μ)`:
       `‖(x - η • g x) - xStar‖² ≤ (1 - 2 * η * μ * L / (μ + L)) * ‖x - xStar‖²`;
     - At optimal step `η* = 2 / (L + μ)`:
       **`‖(x - η* • g x) - xStar‖ ≤ gdCondRate (L / μ) * ‖x - xStar‖`**;
     - Multi-step trajectory `x (t + 1) = x t - η* • g (x t)` satisfies
       **`‖x T - xStar‖ ≤ (gdCondRate (L / μ)) ^ T * ‖x 0 - xStar‖`** for ALL `T : ℕ`!

2. **Hilbert-Space Projection-Free `Frank–Wolfe` (Conditional Gradient) `O(2 L D² / (T + 2))` Rate
   (`hilbert_frank_wolfe_rate`)**:
   - Over ANY real inner-product space `E`, for `L`-smooth convex `f` (`L > 0, D ≥ 0`),
     linear-minimization oracle `⟪g (x t), s t - x t⟫_ℝ ≤ ⟪g (x t), xStar - x t⟫_ℝ`,
     diameter bound `‖s t - x t‖ ≤ D`, and classic schedule `γ t = 2 / (t + 2)`:
     **`f (x T) - f xStar ≤ 2 * L * D² / (T + 2)`** for ALL `T ≥ 1`!

3. **Exact Simplex `KL`-Proximal (`Exponentiated Gradient` / `Mirror Descent`) Softmax Closed Form
   (`kl_prox_exact_softmax`)**:
   - Reuses `D15.klDiv` and `D15.log_sum_ineq`.
   - For ANY `K ≥ 1`, positive prior `q : Fin K → ℝ` (`∑ q = 1`), gradient `g : Fin K → ℝ`,
     and step `η > 0`, defines `klProxZ q g η = ∑ j, q j * exp (-η * g j)` and
     `klProxDist q g η i = q i * exp (-η * g i) / klProxZ q g η`.
   - Proves `0 < klProxZ`, positivity & simplex sum `= 1`, AND for ALL strictly positive
     `p : Fin K → ℝ` with `∑ p = 1`:
     - Exact Bregman three-point identity:
       **`(η * ∑ p_i g_i + klDiv p q) - (η * ∑ p*_i g_i + klDiv p* q) = klDiv p p*`**;
     - Global optimality (`0 ≤ klDiv p p*`) and strict uniqueness (`klDiv p p* = 0 ↔ p = p*`)!

4. **Concrete Quantitative Witnesses (`coco_fw_klprox_o20_witness`)**:
   - `ℝ²` anisotropic quadratic `g (u, v) = (u, 3 v)` (`μ = 1, L = 3, η* = 1/2`):
     `gdCondRate 3 = 1/2` and exact sharpness `‖x_1‖ = (1/2) * ‖x_0‖` at `x_0 = (1, 1)`;
   - `Frank–Wolfe` rate `L = 2, D = 1, T = 8 → 2 * L * D² / (T + 2) = 2 / 5` plus concrete
     1D quadratic trajectory `f u = u²` with `x_0 = 1, s_0 = -1/2, D = 3/2 → f (x_1) = 1/4 ≤ 3`;
   - `K = 2` exact `KL`-prox (`q = (1/2, 1/2), g = (0, 1), η = log 2`): `Z = 3/4, p* = (2/3, 1/3)`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert Co-Coercive `(μ, L)`-Strongly Convex GD Contraction (Grounding `O19.gdCondRate`) -/

section CoCoerciveGD

/-- **O20 Theorem 1 (Hilbert-Space Co-Coercive `(μ, L)`-GD Optimal Contraction)**:
Reusing `O19.gdCondRate`, over ANY real inner-product space `E`, for `0 < μ ≤ L`, `g : E → E`,
fixed point `g xStar = 0`, and `(μ, L)` co-coercivity at `xStar`:
1. For ANY step `0 < η ≤ 2 / (L + μ)` and ANY `x : E`:
   `‖(x - η • g x) - xStar‖² ≤ (1 - 2 * η * μ * L / (μ + L)) * ‖x - xStar‖²`;
2. At optimal step `η* = 2 / (L + μ)`, derives `O19.gdCondRate (L / μ)` directly:
   **`‖(x - η* • g x) - xStar‖ ≤ gdCondRate (L / μ) * ‖x - xStar‖`**;
3. Multi-step trajectory `x (t + 1) = x t - η* • g (x t)` satisfies
   **`‖x T - xStar‖ ≤ (gdCondRate (L / μ)) ^ T * ‖x 0 - xStar‖`** for ALL `T : ℕ`! -/
theorem hilbert_sc_smooth_gd_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (g : E → E) (xStar : E) (hgStar : g xStar = 0)
    (hcoco : ∀ x : E,
      (μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 + (1 / (μ + L)) * ‖g x - g xStar‖ ^ 2 ≤
        inner ℝ (g x - g xStar) (x - xStar)) :
    (∀ (η : ℝ) (x : E), 0 < η → η ≤ 2 / (L + μ) →
      ‖(x - η • g x) - xStar‖ ^ 2 ≤ (1 - 2 * η * μ * L / (μ + L)) * ‖x - xStar‖ ^ 2) ∧
    (∀ x : E,
      let ηStar := 2 / (L + μ)
      ‖(x - ηStar • g x) - xStar‖ ≤ gdCondRate (L / μ) * ‖x - xStar‖) ∧
    (∀ (x : ℕ → E) (T : ℕ),
      (∀ t < T, x (t + 1) = x t - (2 / (L + μ)) • g (x t)) →
      ‖x T - xStar‖ ≤ gdCondRate (L / μ) ^ T * ‖x 0 - xStar‖) := by
  have hsum_pos : 0 < μ + L := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hstep_sq : ∀ (η : ℝ) (x : E), 0 < η → η ≤ 2 / (L + μ) →
      ‖(x - η • g x) - xStar‖ ^ 2 ≤ (1 - 2 * η * μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 := by
    intro η x hη hη_hi
    have hc := hcoco x
    simp only [hgStar, sub_zero] at hc
    have hrew : (x - η • g x) - xStar = (x - xStar) - η • g x := by abel
    have hexp : ‖(x - η • g x) - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * η * inner ℝ (g x) (x - xStar) + η ^ 2 * ‖g x‖ ^ 2 := by
      rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
        inner_smul_right, real_inner_comm (x - xStar) (g x)]
      ring
    have hg_coeff : η ^ 2 - 2 * η * (1 / (μ + L)) ≤ 0 := by
      have h1 : η ≤ 2 / (μ + L) := by rwa [add_comm] at hη_hi
      have h2 : η - 2 / (μ + L) ≤ 0 := by linarith
      have heq : η ^ 2 - 2 * η * (1 / (μ + L)) = η * (η - 2 / (μ + L)) := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos hη.le h2
    have hmul_c : 2 * η * ((μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 + (1 / (μ + L)) * ‖g x‖ ^ 2) ≤
        2 * η * inner ℝ (g x) (x - xStar) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    have hdrop : (η ^ 2 - 2 * η * (1 / (μ + L))) * ‖g x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hg_coeff (sq_nonneg _)
    have hrhs_eq : ‖x - xStar‖ ^ 2 - 2 * η * (μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 =
        (1 - 2 * η * μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 := by ring
    linarith
  have hrate_nn : 0 ≤ gdCondRate (L / μ) := by
    unfold gdCondRate
    have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
    exact div_nonneg (by linarith) (by linarith)
  have hopt_one : ∀ x : E,
      ‖(x - (2 / (L + μ)) • g x) - xStar‖ ≤ gdCondRate (L / μ) * ‖x - xStar‖ := by
    intro x
    have hsq := hstep_sq (2 / (L + μ)) x (div_pos (by norm_num) (by linarith)) le_rfl
    have hcoeff : 1 - 2 * (2 / (L + μ)) * μ * L / (μ + L) = gdCondRate (L / μ) ^ 2 := by
      unfold gdCondRate
      field_simp [hμ.ne', hsum_pos.ne', (show L + μ ≠ 0 by linarith)]
      ring
    rw [hcoeff] at hsq
    have hrhs_nn : 0 ≤ gdCondRate (L / μ) * ‖x - xStar‖ :=
      mul_nonneg hrate_nn (norm_nonneg _)
    nlinarith [norm_nonneg ((x - (2 / (L + μ)) • g x) - xStar)]
  refine ⟨hstep_sq, hopt_one, ?_⟩
  intro x T hstep
  induction T with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    rw [hstep k (Nat.lt_succ_self k)]
    calc ‖(x k - (2 / (L + μ)) • g (x k)) - xStar‖
        ≤ gdCondRate (L / μ) * ‖x k - xStar‖ := hopt_one (x k)
      _ ≤ gdCondRate (L / μ) * (gdCondRate (L / μ) ^ k * ‖x 0 - xStar‖) :=
          mul_le_mul_of_nonneg_left hprev hrate_nn
      _ = gdCondRate (L / μ) ^ (k + 1) * ‖x 0 - xStar‖ := by rw [pow_succ']; ring

end CoCoerciveGD

/-! ### 2. Hilbert-Space Projection-Free `Frank–Wolfe` `O(2 L D² / (T + 2))` Rate -/

section FrankWolfe

/-- **O20 Theorem 2 (Hilbert-Space `Frank–Wolfe` / Conditional Gradient `O(2 L D² / (T + 2))` Rate)**:
Over ANY real inner-product space `E`, with `L > 0`, `D ≥ 0`, `L`-smooth objective `f`
(`f v ≤ f u + ⟪g u, v - u⟫_ℝ + (L / 2) * ‖v - u‖²`), convexity lower bound at `xStar`
(`f u + ⟪g u, xStar - u⟫_ℝ ≤ f xStar`), linear-minimization oracle
`⟪g (x t), s t - x t⟫_ℝ ≤ ⟪g (x t), xStar - x t⟫_ℝ`, diameter bound `‖s t - x t‖ ≤ D`,
and classic step schedule `γ t = 2 / (t + 2)`:
1. For every `1 ≤ t ≤ T`: `f (x t) - f xStar ≤ 2 * L * D² / (t + 2)`;
2. In particular for `1 ≤ T`: **`f (x T) - f xStar ≤ 2 * L * D² / (T + 2)`**! -/
theorem hilbert_frank_wolfe_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (x s : ℕ → E) (xStar : E) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (T : ℕ)
    (hsmooth : ∀ u v : E, f v ≤ f u + inner ℝ (g u) (v - u) + (L / 2) * ‖v - u‖ ^ 2)
    (hconv : ∀ u : E, f u + inner ℝ (g u) (xStar - u) ≤ f xStar)
    (hstep : ∀ t < T,
      let γ := (2 : ℝ) / ((t : ℝ) + 2)
      x (t + 1) = (1 - γ) • x t + γ • s t)
    (hdiam : ∀ t < T, ‖s t - x t‖ ≤ D)
    (hlmo : ∀ t < T, inner ℝ (g (x t)) (s t - x t) ≤ inner ℝ (g (x t)) (xStar - x t)) :
    (∀ t : ℕ, 1 ≤ t → t ≤ T →
      f (x t) - f xStar ≤ 2 * L * D ^ 2 / ((t : ℝ) + 2)) ∧
    (1 ≤ T → f (x T) - f xStar ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) := by
  have hone : ∀ t < T,
      let γ := (2 : ℝ) / ((t : ℝ) + 2)
      f (x (t + 1)) - f xStar ≤ (1 - γ) * (f (x t) - f xStar) + (L / 2) * γ ^ 2 * D ^ 2 := by
    intro t ht γ
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    have hdiff : x (t + 1) - x t = γ • (s t - x t) := by
      have hs := hstep t ht
      dsimp only at hs
      rw [hs, sub_smul, one_smul, smul_sub]
      abel
    have hsm := hsmooth (x t) (x (t + 1))
    rw [hdiff, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos, mul_pow] at hsm
    have hnorm_sq : ‖s t - x t‖ ^ 2 ≤ D ^ 2 := by
      nlinarith [hdiam t ht, norm_nonneg (s t - x t)]
    have hgap : inner ℝ (g (x t)) (s t - x t) ≤ f xStar - f (x t) := by
      linarith [hlmo t ht, hconv (x t)]
    have h1 : γ * inner ℝ (g (x t)) (s t - x t) ≤ γ * (f xStar - f (x t)) :=
      mul_le_mul_of_nonneg_left hgap hγ_pos.le
    have h2 : (L / 2) * (γ ^ 2 * ‖s t - x t‖ ^ 2) ≤ (L / 2) * (γ ^ 2 * D ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg γ)) (by linarith)
    linarith
  have hall : ∀ t : ℕ, 1 ≤ t → t ≤ T →
      f (x t) - f xStar ≤ 2 * L * D ^ 2 / ((t : ℝ) + 2) := by
    intro t
    induction t with
    | zero => intro h1; omega
    | succ k ih =>
      intro _ hkT
      by_cases hk0 : k = 0
      · subst hk0
        have h0 := hone 0 (by omega)
        simp only [Nat.cast_zero, zero_add] at h0
        have hLD_nn : 0 ≤ L * D ^ 2 := mul_nonneg hL.le (sq_nonneg D)
        norm_num at h0 ⊢
        linarith
      · have hk1 : 1 ≤ k := by omega
        have hprev := ih hk1 (Nat.le_of_succ_le hkT)
        have hrec := hone k (by omega)
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        have h1mγ_nn : 0 ≤ 1 - (2 : ℝ) / ((k : ℝ) + 2) := by
          have : (2 : ℝ) / ((k : ℝ) + 2) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hprev h1mγ_nn
        have hstep_alg : (1 - (2 : ℝ) / ((k : ℝ) + 2)) * (2 * L * D ^ 2 / ((k : ℝ) + 2)) +
            (L / 2) * ((2 : ℝ) / ((k : ℝ) + 2)) ^ 2 * D ^ 2 ≤
            2 * L * D ^ 2 / (((k + 1 : ℕ) : ℝ) + 2) := by
          rw [Nat.cast_add, Nat.cast_one]
          have hrew : (1 - (2 : ℝ) / ((k : ℝ) + 2)) * (2 * L * D ^ 2 / ((k : ℝ) + 2)) +
              (L / 2) * ((2 : ℝ) / ((k : ℝ) + 2)) ^ 2 * D ^ 2 =
              2 * L * D ^ 2 * ((k : ℝ) + 1) / ((k : ℝ) + 2) ^ 2 := by
            field_simp [hk_pos.ne']; ring
          rw [hrew]
          have hadd_eq : ((k : ℝ) + 1 + 2) = (k : ℝ) + 3 := by ring
          rw [hadd_eq, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk1_pos]
          have hLD_nn : 0 ≤ 2 * L * D ^ 2 := by positivity
          have hineq : ((k : ℝ) + 1) * ((k : ℝ) + 3) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hineq hLD_nn
        linarith
  exact ⟨hall, fun hT => hall T hT le_rfl⟩

end FrankWolfe

/-! ### 3. Exact Simplex `KL`-Proximal (`Exponentiated Gradient`) Softmax Closed Form -/

section KLProx

/-- Partition function `Z = ∑_j q_j * exp (-η * g_j)` of the simplex `KL`-proximal step. -/
noncomputable def klProxZ {K : ℕ} (q g : Fin K → ℝ) (η : ℝ) : ℝ :=
  ∑ j : Fin K, q j * Real.exp (-η * g j)

/-- Exact closed-form `KL`-proximal (`Exponentiated Gradient` / `Mirror Descent`) update
`p*_i = q_i * exp (-η * g_i) / Z`. -/
noncomputable def klProxDist {K : ℕ} (q g : Fin K → ℝ) (η : ℝ) (i : Fin K) : ℝ :=
  q i * Real.exp (-η * g i) / klProxZ q g η

/-- **O20 Theorem 3 (Exact Simplex `KL`-Proximal Softmax Closed Form & Unique Global Minimizer)**:
Reusing `D15.klDiv` and `D15.log_sum_ineq`, for ANY `K ≥ 1`, strictly positive prior
`q : Fin K → ℝ` (`∑ q = 1`), loss gradient `g : Fin K → ℝ`, and step size `η : ℝ`:
1. `0 < klProxZ q g η`, `∀ i, 0 < klProxDist q g η i`, and `∑ i, klProxDist q g η i = 1`;
2. For ALL strictly positive distributions `p : Fin K → ℝ` (`∑ p = 1`):
   - Exact Bregman three-point identity:
     **`(η * ∑ p_i g_i + klDiv p q) - (η * ∑ p*_i g_i + klDiv p* q) = klDiv p p*`**;
   - Non-negativity (`0 ≤ klDiv p p*`) via `D15.log_sum_ineq`, hence global optimality;
   - Strict uniqueness: **`klDiv p p* = 0 ↔ p = p*`** (and objective equality `↔ p = p*`)! -/
theorem kl_prox_exact_softmax {K : ℕ} (hK : 1 ≤ K) (q g : Fin K → ℝ) (η : ℝ)
    (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1) :
    let pStar := klProxDist q g η
    (0 < klProxZ q g η ∧ (∀ i, 0 < pStar i) ∧ ∑ i : Fin K, pStar i = 1) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      ((η * ∑ i : Fin K, p i * g i + klDiv p q) -
        (η * ∑ i : Fin K, pStar i * g i + klDiv pStar q) = klDiv p pStar) ∧
      0 ≤ klDiv p pStar ∧
      (klDiv p pStar = 0 ↔ p = pStar)) := by
  intro pStar
  have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hZ_pos : 0 < klProxZ q g η := by
    unfold klProxZ
    exact Finset.sum_pos (fun j _ => mul_pos (hq j) (Real.exp_pos _)) Finset.univ_nonempty
  have hpS_pos : ∀ i : Fin K, 0 < pStar i := fun i =>
    div_pos (mul_pos (hq i) (Real.exp_pos _)) hZ_pos
  have hspS : ∑ i : Fin K, pStar i = 1 := by
    dsimp only [pStar]; unfold klProxDist
    rw [← Finset.sum_div]
    exact div_self hZ_pos.ne'
  refine ⟨⟨hZ_pos, hpS_pos, hspS⟩, ?_⟩
  intro p hp hsp
  have hobj_eq : ∀ r : Fin K → ℝ, (∀ i, 0 < r i) → ∑ i : Fin K, r i = 1 →
      η * ∑ i : Fin K, r i * g i + klDiv r q = klDiv r pStar - Real.log (klProxZ q g η) := by
    intro r hr hsr
    unfold klDiv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hconst : Real.log (klProxZ q g η) = ∑ i : Fin K, r i * Real.log (klProxZ q g η) := by
      rw [← Finset.sum_mul, hsr, one_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlog_pS : Real.log (r i / pStar i) =
        Real.log (r i / q i) + η * g i + Real.log (klProxZ q g η) := by
      have hrat : r i / pStar i = (r i / q i) * Real.exp (η * g i) * klProxZ q g η := by
        dsimp only [pStar]; unfold klProxDist
        rw [neg_mul, Real.exp_neg]
        field_simp [(hq i).ne', (Real.exp_pos (η * g i)).ne', hZ_pos.ne']
      rw [hrat, Real.log_mul (mul_pos (div_pos (hr i) (hq i)) (Real.exp_pos _)).ne' hZ_pos.ne',
        Real.log_mul (div_pos (hr i) (hq i)).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlog_pS]; ring
  have hkl_self : klDiv pStar pStar = 0 := by
    unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [div_self (hpS_pos i).ne', Real.log_one, mul_zero]
  have h3pt : (η * ∑ i : Fin K, p i * g i + klDiv p q) -
      (η * ∑ i : Fin K, pStar i * g i + klDiv pStar q) = klDiv p pStar := by
    rw [hobj_eq p hp hsp, hobj_eq pStar hpS_pos hspS, hkl_self]; ring
  have hls := log_sum_ineq Finset.univ p pStar (fun i _ => (hp i).le) (fun i _ => hpS_pos i)
    (by rw [hsp]; norm_num) (by rw [hspS]; norm_num)
  have hnn : 0 ≤ klDiv p pStar := by
    have h1 := hls.1
    rw [hsp, hspS, div_one, Real.log_one, mul_zero] at h1
    exact h1
  have huniq : klDiv p pStar = 0 ↔ p = pStar := by
    constructor
    · intro hz
      by_contra hne_p
      have hex : ∃ i₀ : Fin K, p i₀ ≠ pStar i₀ := by
        by_contra hall; push_neg at hall; exact hne_p (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hstrict := hls.2 ⟨i₀, Finset.mem_univ i₀, hp i₀, by
        rw [hsp, hspS, div_one]
        intro hrat; exact hi₀ ((div_eq_one_iff_eq (hpS_pos i₀).ne').mp hrat)⟩
      rw [hsp, hspS, div_one, Real.log_one, mul_zero] at hstrict
      unfold klDiv at hz
      linarith
    · intro heq
      rw [heq]; exact hkl_self
  exact ⟨h3pt, hnn, huniq⟩

end KLProx

/-! ### 4. Concrete Quantitative Witnesses (`coco_fw_klprox_o20_witness`) -/

section Witnesses

/-- **O20 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `ℝ²` anisotropic quadratic `g (u, v) = (u, 3 v)` (`μ = 1, L = 3, η* = 1/2`):
   `gdCondRate 3 = 1/2`, and from `x_0 = (1, 1)` reaches `x_1 = (1/2, -1/2)` with **exact**
   `‖x_1‖ = (1/2) * ‖x_0‖`;
2. `Frank–Wolfe`: `L = 2, D = 1, T = 8 → 2 * L * D² / (T + 2) = 2 / 5`, plus a concrete
   1D quadratic trajectory `f u = u²`, `x_0 = 1, s_0 = -1/2, D = 3/2` with strictly positive
   `f (x_1) = 1/4 ≤ 3`;
3. `K = 2` exact `KL`-prox (`q = (1/2, 1/2), g = (0, 1), η = log 2`):
   `klProxZ = 3 / 4` and `klProxDist = (2/3, 1/3)`. -/
theorem coco_fw_klprox_o20_witness :
    (gdCondRate 3 = 1 / 2 ∧
     let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun v => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, 3 * v 1]
     let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
     let x₁ : EuclideanSpace ℝ (Fin 2) := x₀ - ((2 : ℝ) / (3 + 1)) • g x₀
     ‖x₁‖ ≤ gdCondRate (3 / 1) * ‖x₀‖ ∧
     ‖x₁‖ ^ 2 = (1 / 4 : ℝ) * ‖x₀‖ ^ 2) ∧
    (2 * (2 : ℝ) * 1 ^ 2 / ((8 : ℝ) + 2) = 2 / 5 ∧
     let f : ℝ → ℝ := fun u => u ^ 2
     let g : ℝ → ℝ := fun u => 2 * u
     let x : ℕ → ℝ := fun t => if t = 0 then 1 else -1 / 2
     let s : ℕ → ℝ := fun _ => -1 / 2
     f (x 1) = 1 / 4 ∧ f (x 1) - f 0 ≤ 2 * 2 * (3 / 2 : ℝ) ^ 2 / ((1 : ℝ) + 2) ∧
     ‖s 0 - x 0‖ ≤ 3 / 2 ∧ inner ℝ (g (x 0)) (s 0 - x 0) ≤ inner ℝ (g (x 0)) (0 - x 0)) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 1]
     klProxZ q g (Real.log 2) = 3 / 4 ∧
     klProxDist q g (Real.log 2) 0 = 2 / 3 ∧
     klProxDist q g (Real.log 2) 1 = 1 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by unfold gdCondRate; norm_num, ?_⟩
    intro g x₀ x₁
    have hcoco : ∀ x : EuclideanSpace ℝ (Fin 2),
        ((1 : ℝ) * 3 / (1 + 3)) * ‖x - 0‖ ^ 2 + (1 / (1 + 3)) * ‖g x - g 0‖ ^ 2 ≤
          inner ℝ (g x - g 0) (x - 0) := by
      intro x
      have hg0 : g 0 = 0 := by
        ext i; fin_cases i <;> simp [g]
      rw [hg0, sub_zero, sub_zero, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [g, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g]
    have hopt := (hilbert_sc_smooth_gd_contraction (E := EuclideanSpace ℝ (Fin 2))
      (μ := 1) (L := 3) (by norm_num) (by norm_num) g 0 hg0 hcoco).2.1 x₀
    simp only [sub_zero] at hopt
    have hsq1 : ‖x₁‖ ^ 2 = 1 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x₁, x₀, g, Fin.sum_univ_two]; norm_num
    have hsq0 : ‖x₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
    exact ⟨hopt, by rw [hsq1, hsq0]; norm_num⟩
  · refine ⟨by norm_num, ?_⟩
    intro f g x s
    have hfw := (hilbert_frank_wolfe_rate (E := ℝ) f g x s 0 (L := 2) (D := 3 / 2)
      (by norm_num) (by norm_num) 1
      (fun u v => by simp [f, g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]; nlinarith)
      (fun u => by simp [f, g, RCLike.inner_apply, conj_trivial]; nlinarith)
      (fun t ht => by
        have : t = 0 := by omega
        subst this; simp [x, s])
      (fun t ht => by
        have : t = 0 := by omega
        subst this; simp [x, s, Real.norm_eq_abs]; norm_num)
      (fun t ht => by
        have : t = 0 := by omega
        subst this; simp [x, s, g, RCLike.inner_apply, conj_trivial]; norm_num)).2 (by norm_num)
    refine ⟨by simp [f, x]; norm_num, by simpa [f] using hfw,
      by simp [x, s, Real.norm_eq_abs]; norm_num,
      by simp [x, s, g, RCLike.inner_apply, conj_trivial]; norm_num⟩
  · intro q g
    have hexp_nlog : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hZ : klProxZ q g (Real.log 2) = 3 / 4 := by
      unfold klProxZ; simp [q, g, Fin.sum_univ_two, hexp_nlog]; norm_num
    have h0 : klProxDist q g (Real.log 2) 0 = 2 / 3 := by
      unfold klProxDist; rw [hZ]; simp [q, g]; norm_num
    have h1 : klProxDist q g (Real.log 2) 1 = 1 / 3 := by
      unfold klProxDist; rw [hZ]; simp [q, g, hexp_nlog]; norm_num
    exact ⟨hZ, h0, h1⟩

end Witnesses

end TheoryLab.NNSubRiemannian
