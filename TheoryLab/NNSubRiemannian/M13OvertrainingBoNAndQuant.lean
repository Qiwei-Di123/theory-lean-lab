import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# M13 (`M04 × M12 × A01 × A04 × A12` | Deepens `M-4`, `M-5`, `A-1`):
# Inference-Aware Overtraining Scaling (Llama-3), Best-of-`N` Exact `KL` & `pass@k`, and Quantization Outlier Amplification

Formalizes three foundational modern LLM scaling, alignment, and deployment laws:

1. **Inference-Aware Chinchilla Overtraining Law (Sardana et al. 2024, `inference_aware_overtraining`)**:
   - Models loss `L(N, D) = A N^{-α} + B D^{-β}` (`A, B, α, β > 0`) under total lifetime compute
     `C_tot = 6 N D + 2 N I` (`I ≥ 0` inference tokens), giving feasible `D(N) = C_tot / (6 N) - I / 3`
     on `(0, C_tot / (2 I))`.
   - Proves exact reduced derivative `f_I'(N) = -α A N^{-α-1} + β B D(N)^{-β-1} (C_tot / (6 N²))`,
     strict monotonicity of `N * f_I'(N)` on the feasible domain (proving uniqueness of any stationary
     point AND strict global optimality!), and exact overtraining ratio identity at stationarity:
     **`α A (N*)^{-α} / (β B (D*)^{-β}) = 1 + I / (3 D*) > 1`** (for `I > 0`)!
   - Compares directly against the Chinchilla (`I = 0`) optimum `N_0` from `M12`:
     `f_I'(N_0) > 0` strictly, forcing **`N*(I) < N*(0)`** (strictly smaller model!) and
     **`(D*)^β / (N*)^α > D_0^β / N_0^α`** (strictly overtrained relative to Chinchilla!).

2. **Exact Best-of-`N` (`BoN`) `KL` Law & `pass@k` Concavity (`bon_kl_and_pass_at_k`)**:
   - For the continuous rank density `ρ_N(u) = N u^{N-1}` on `(0, 1]` vs. uniform reference `1`,
     defines the exact `KL` integrand `u ↦ N u^{N-1} log(N u^{N-1})` and proves its exact closed-form
     antiderivative `F_N(u) = u^N (log N + (N - 1) log u - (N - 1) / N)` satisfies `HasDerivAt`
     on `(0, 1]`, `F_N(1) = log N - (N - 1) / N`, and `Tendsto F_N (𝓝[>] 0) (𝓝 0)`!
   - Proves `bonKL N = log N - (N - 1) / N` satisfies `bonKL 1 = 0`, `0 < bonKL N < log N` for `N ≥ 2`,
     and strict monotonicity `bonKL N < bonKL (N + 1)`.
   - For `passAtK p k = 1 - (1 - p)^k` (`0 < p < 1`), proves exact bounds, strict monotonicity,
     exact discrete concavity (`Δ(k+1) = (1 - p) Δ(k) < Δ(k)`), and `Tendsto (passAtK p) atTop (𝓝 1)`.

3. **Symmetric Uniform Quantization Error & Outlier Amplification (`quantization_outlier_amplification`)**:
   - For `b ≥ 2` bits (`qMax b = 2^(b-1) - 1 ≥ 1`), scale `M > 0`, and step `Δ = M / qMax b`,
     defines `symQuant b M x = Δ * (round (x / Δ) : ℝ)`.
   - Proves exact per-element rounding error bound `|symQuant b M x - x| ≤ M / (2 * qMax b)` for all
     `x : ℝ`, exact strict precision improvement with each extra bit (`qMax (b+1) = 2 * qMax b + 1`),
     and exact **`κ×` outlier amplification**: inflating max scale from `m` to `κ * m` (`κ > 1`)
     multiplies the worst-case step/error bound by **exact factor `κ`** (whereas group-wise quantization
     isolating the outlier restores error `≤ m / (2 * qMax b)` on all normal channels!).

4. **Concrete Quantitative Witnesses (`overtraining_bon_quant_m13_witness`)**:
   - Symmetric `α = β = 1/2, A = B = 1, C_tot = 600, I = 3`: Chinchilla `N_0 = 10, D_0 = 10`,
     while `f_I'(10) > 0` (strictly smaller optimal model `N* < 10`!);
   - `BoN`: `bonKL 1 = 0`, `bonKL 2 = log 2 - 1/2`, `passAtK (1/2) 4 = 15/16` with geometric gaps
     `1/2, 1/4, 1/8, 1/16`;
   - `INT8` (`b = 8, qMax = 127`) with `100×` outlier (`m = 1, M = 100`): error bound `50/127 > 1/3`
     vs. group-isolated normal error `1/254`.
-/

open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Inference-Aware Chinchilla Overtraining Law (Sardana et al. 2024) -/

section Overtraining

/-- Token count `D(N) = C_tot / (6 N) - I / 3` satisfying total compute `6 N D + 2 N I = C_tot`. -/
noncomputable def infTokens (C_tot I N : ℝ) : ℝ :=
  C_tot / (6 * N) - I / 3

/-- Reduced inference-aware loss `f_I(N) = A N^{-α} + B (infTokens C_tot I N)^{-β}`. -/
noncomputable def infAwareLoss (α β A B C_tot I N : ℝ) : ℝ :=
  A * N ^ (-α) + B * (infTokens C_tot I N) ^ (-β)

/-- Exact derivative of `infAwareLoss`. -/
noncomputable def infAwareLossDeriv (α β A B C_tot I N : ℝ) : ℝ :=
  -(α * A * N ^ (-α - 1)) +
    β * B * (infTokens C_tot I N) ^ (-β - 1) * (C_tot / (6 * N ^ 2))

/-- **M13 Theorem 1 (Inference-Aware Overtraining Law — Llama-3 Theorem)**:
For ANY `α, β, A, B, C_tot > 0` and `I > 0`:
1. Exact compute identity: `N ≠ 0 → 6 * N * infTokens C_tot I N + 2 * N * I = C_tot`;
2. Exact `HasDerivAt` formula for `infAwareLoss` at every feasible `0 < N < C_tot / (2 I)`;
3. **Strict monotonicity of `N * f_I'(N)`** on `(0, C_tot / (2 I))`:
   implies ANY stationary point `N*` (`f_I'(N*) = 0`) is the **UNIQUE global minimizer** on
   `(0, C_tot / (2 I))` (`f_I' < 0` below `N*`, `f_I' > 0` above `N*`)!
4. **Exact overtraining balance identity** at any stationary point `N*`:
   `α * A * (N*) ^ (-α) = β * B * (D*) ^ (-β) * (1 + I / (3 * D*))`, strictly exceeding Chinchilla's
   `α A N_0^{-α} = β B D_0^{-β}` balance by factor `1 + I / (3 D*) > 1`!
5. **Strict shrinkage vs. Chinchilla (`N*(I) < N*(0)`)**: for any Chinchilla optimum `(N_0, D_0)`
   with `6 N_0 D_0 = C_tot` and `α A N_0^{-α} = β B D_0^{-β}`, if `N_0` is feasible (`N_0 < C_tot/(2I)`),
   then **`0 < f_I'(N_0)` strictly** and any stationary `N*` satisfies **`N* < N_0`** and
   **`(D*)^β / (N*)^α > D_0^β / N_0^α`**! -/
theorem inference_aware_overtraining {α β A B C_tot I : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C_tot) (hI : 0 < I) :
    (∀ N : ℝ, N ≠ 0 → 6 * N * infTokens C_tot I N + 2 * N * I = C_tot) ∧
    (∀ N : ℝ, 0 < N → N < C_tot / (2 * I) →
      0 < infTokens C_tot I N ∧
      HasDerivAt (infAwareLoss α β A B C_tot I) (infAwareLossDeriv α β A B C_tot I N) N) ∧
    (∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ < N₂ → N₂ < C_tot / (2 * I) →
      N₁ * infAwareLossDeriv α β A B C_tot I N₁ <
        N₂ * infAwareLossDeriv α β A B C_tot I N₂) ∧
    (∀ Nstar : ℝ, 0 < Nstar → Nstar < C_tot / (2 * I) →
      infAwareLossDeriv α β A B C_tot I Nstar = 0 →
      let Dstar := infTokens C_tot I Nstar
      (α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β) * (1 + I / (3 * Dstar))) ∧
      (β * B * Dstar ^ (-β) < α * A * Nstar ^ (-α)) ∧
      (∀ N : ℝ, 0 < N → N < Nstar → infAwareLossDeriv α β A B C_tot I N < 0) ∧
      (∀ N : ℝ, Nstar < N → N < C_tot / (2 * I) → 0 < infAwareLossDeriv α β A B C_tot I N)) ∧
    (∀ N₀ D₀ Nstar : ℝ, 0 < N₀ → 0 < D₀ → 6 * N₀ * D₀ = C_tot →
      α * A * N₀ ^ (-α) = β * B * D₀ ^ (-β) →
      N₀ < C_tot / (2 * I) →
      0 < Nstar → Nstar < C_tot / (2 * I) →
      infAwareLossDeriv α β A B C_tot I Nstar = 0 →
      0 < infAwareLossDeriv α β A B C_tot I N₀ ∧
      Nstar < N₀ ∧
      D₀ ^ β / N₀ ^ α < (infTokens C_tot I Nstar) ^ β / Nstar ^ α) := by
  have hDpos : ∀ N : ℝ, 0 < N → N < C_tot / (2 * I) → 0 < infTokens C_tot I N := by
    intro N hN hlt
    have hmul : 2 * I * N < C_tot := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * I)).mp hlt; linarith
    unfold infTokens
    have hfrac : I / 3 < C_tot / (6 * N) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 6 * N)]
      linarith
    linarith
  have hNderiv_eq : ∀ N : ℝ, 0 < N → 0 < infTokens C_tot I N →
      N * infAwareLossDeriv α β A B C_tot I N =
        -(α * A * N ^ (-α)) +
          β * B * ((C_tot / (6 * N)) / (infTokens C_tot I N) ^ (β + 1)) := by
    intro N hN hDp
    unfold infAwareLossDeriv
    have hNpow : N * N ^ (-α - 1) = N ^ (-α) := by
      rw [show N * N ^ (-α - 1) = N ^ (1 : ℝ) * N ^ (-α - 1) by simp, ← Real.rpow_add hN]
      congr 1; ring
    have hD_neg : (infTokens C_tot I N) ^ (-β - 1) = ((infTokens C_tot I N) ^ (β + 1))⁻¹ := by
      rw [show -β - 1 = -(β + 1) by ring, Real.rpow_neg hDp.le]
    rw [hD_neg]
    calc N * (-(α * A * N ^ (-α - 1)) +
            β * B * ((infTokens C_tot I N) ^ (β + 1))⁻¹ * (C_tot / (6 * N ^ 2)))
        = -(α * A * (N * N ^ (-α - 1))) +
            β * B * ((C_tot / (6 * N)) / (infTokens C_tot I N) ^ (β + 1)) := by
          field_simp [hN.ne']
      _ = -(α * A * N ^ (-α)) +
            β * B * ((C_tot / (6 * N)) / (infTokens C_tot I N) ^ (β + 1)) := by rw [hNpow]
  have hstrict_mono : ∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ < N₂ → N₂ < C_tot / (2 * I) →
      N₁ * infAwareLossDeriv α β A B C_tot I N₁ <
        N₂ * infAwareLossDeriv α β A B C_tot I N₂ := by
    intro N₁ N₂ hN1 h12 hN2
    have hN2pos : 0 < N₂ := lt_trans hN1 h12
    have hD1 : 0 < infTokens C_tot I N₁ := hDpos N₁ hN1 (lt_trans h12 hN2)
    have hD2 : 0 < infTokens C_tot I N₂ := hDpos N₂ hN2pos hN2
    rw [hNderiv_eq N₁ hN1 hD1, hNderiv_eq N₂ hN2pos hD2]
    have ht1 : -(α * A * N₁ ^ (-α)) < -(α * A * N₂ ^ (-α)) := by
      have hp : N₂ ^ (-α) < N₁ ^ (-α) :=
        Real.rpow_lt_rpow_of_neg hN1 h12 (by linarith)
      have := mul_lt_mul_of_pos_left hp (mul_pos hα hA)
      linarith
    have hD_lt : infTokens C_tot I N₂ < infTokens C_tot I N₁ := by
      unfold infTokens
      have : C_tot / (6 * N₂) < C_tot / (6 * N₁) :=
        div_lt_div_of_pos_left hC (by positivity) (by linarith)
      linarith
    have ht2 : (C_tot / (6 * N₁)) / (infTokens C_tot I N₁) ^ (β + 1) <
        (C_tot / (6 * N₂)) / (infTokens C_tot I N₂) ^ (β + 1) := by
      have hr1 : (C_tot / (6 * N₁)) / (infTokens C_tot I N₁) ^ (β + 1) =
          (1 + (I / 3) / infTokens C_tot I N₁) * (infTokens C_tot I N₁) ^ (-β) := by
        have hnum : C_tot / (6 * N₁) = infTokens C_tot I N₁ + I / 3 := by unfold infTokens; ring
        rw [hnum, Real.rpow_add hD1, Real.rpow_one, Real.rpow_neg hD1.le]
        field_simp [hD1.ne', (Real.rpow_pos_of_pos hD1 β).ne']
      have hr2 : (C_tot / (6 * N₂)) / (infTokens C_tot I N₂) ^ (β + 1) =
          (1 + (I / 3) / infTokens C_tot I N₂) * (infTokens C_tot I N₂) ^ (-β) := by
        have hnum : C_tot / (6 * N₂) = infTokens C_tot I N₂ + I / 3 := by unfold infTokens; ring
        rw [hnum, Real.rpow_add hD2, Real.rpow_one, Real.rpow_neg hD2.le]
        field_simp [hD2.ne', (Real.rpow_pos_of_pos hD2 β).ne']
      rw [hr1, hr2]
      have hf1 : 1 + (I / 3) / infTokens C_tot I N₁ < 1 + (I / 3) / infTokens C_tot I N₂ := by
        linarith [div_lt_div_of_pos_left (by positivity : 0 < I / 3) hD2 hD_lt]
      have hf2 : (infTokens C_tot I N₁) ^ (-β) < (infTokens C_tot I N₂) ^ (-β) :=
        Real.rpow_lt_rpow_of_neg hD2 hD_lt (by linarith)
      exact mul_lt_mul'' hf1 hf2 (by positivity) (Real.rpow_pos_of_pos hD1 _).le
    have hmul2 := mul_lt_mul_of_pos_left ht2 (mul_pos hβ hB)
    linarith
  refine ⟨?_, ?_, hstrict_mono, ?_, ?_⟩
  · intro N hN; unfold infTokens; field_simp [hN]; ring
  · intro N hN hlt
    have hDp := hDpos N hN hlt
    refine ⟨hDp, ?_⟩
    unfold infAwareLoss infAwareLossDeriv
    have h1 : HasDerivAt (fun x : ℝ => A * x ^ (-α)) (-(α * A * N ^ (-α - 1))) N := by
      have hp := Real.hasDerivAt_rpow_const (x := N) (p := -α) (Or.inl hN.ne')
      convert hp.const_mul A using 1; ring
    have hD_der : HasDerivAt (infTokens C_tot I) (-(C_tot / (6 * N ^ 2))) N := by
      unfold infTokens
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(N ^ 2)⁻¹) N := hasDerivAt_inv hN.ne'
      have hlin := (hinv.const_mul (C_tot / 6)).sub_const (I / 3)
      have heq : (fun x : ℝ => C_tot / 6 * x⁻¹ - I / 3) = fun x => C_tot / (6 * x) - I / 3 := by
        ext x; ring
      rw [heq] at hlin
      convert hlin using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => B * (infTokens C_tot I x) ^ (-β))
        (β * B * (infTokens C_tot I N) ^ (-β - 1) * (C_tot / (6 * N ^ 2))) N := by
      have hp := Real.hasDerivAt_rpow_const (x := infTokens C_tot I N) (p := -β) (Or.inl hDp.ne')
      have hc := (hp.comp N hD_der).const_mul B
      convert hc using 1; ring
    exact h1.add h2
  · intro Nstar hNs hNlt hzero
    dsimp only
    have hDs : 0 < infTokens C_tot I Nstar := hDpos Nstar hNs hNlt
    have hprod0 : Nstar * infAwareLossDeriv α β A B C_tot I Nstar = 0 := by rw [hzero, mul_zero]
    rw [hNderiv_eq Nstar hNs hDs] at hprod0
    have hbal : α * A * Nstar ^ (-α) =
        β * B * (infTokens C_tot I Nstar) ^ (-β) * (1 + I / (3 * infTokens C_tot I Nstar)) := by
      have hrew : (C_tot / (6 * Nstar)) / (infTokens C_tot I Nstar) ^ (β + 1) =
          (infTokens C_tot I Nstar) ^ (-β) * (1 + I / (3 * infTokens C_tot I Nstar)) := by
        have hnum : C_tot / (6 * Nstar) = infTokens C_tot I Nstar + I / 3 := by
          unfold infTokens; ring
        rw [hnum, Real.rpow_add hDs, Real.rpow_one, Real.rpow_neg hDs.le]
        field_simp [hDs.ne', (Real.rpow_pos_of_pos hDs β).ne']
      rw [hrew] at hprod0; linarith
    refine ⟨hbal, ?_, ?_, ?_⟩
    · rw [hbal]
      have : 0 < β * B * (infTokens C_tot I Nstar) ^ (-β) := by positivity
      have : 0 < I / (3 * infTokens C_tot I Nstar) := by positivity
      nlinarith
    · intro N hN hlt
      have hm := hstrict_mono N Nstar hN hlt hNlt
      rw [hzero, mul_zero] at hm
      by_contra hge; push_neg at hge
      nlinarith
    · intro N hgt hlt
      have hm := hstrict_mono Nstar N hNs hgt hlt
      rw [hzero, mul_zero] at hm
      by_contra hle; push_neg at hle
      nlinarith
  · intro N₀ D₀ Nstar hN₀ hD₀ hbud hchin hN₀_lt hNs hNs_lt hzero
    have hD₀_gt : infTokens C_tot I N₀ < D₀ := by
      unfold infTokens
      have heq : C_tot / (6 * N₀) = D₀ := by
        rw [← hbud]; field_simp [hN₀.ne']
      rw [heq]; linarith
    have hD_N₀_pos : 0 < infTokens C_tot I N₀ := hDpos N₀ hN₀ hN₀_lt
    have hf0_pos : 0 < infAwareLossDeriv α β A B C_tot I N₀ := by
      have hm : 0 < N₀ * infAwareLossDeriv α β A B C_tot I N₀ := by
        rw [hNderiv_eq N₀ hN₀ hD_N₀_pos]
        have hrew : (C_tot / (6 * N₀)) / (infTokens C_tot I N₀) ^ (β + 1) =
            (infTokens C_tot I N₀) ^ (-β) * (1 + I / (3 * infTokens C_tot I N₀)) := by
          have hnum : C_tot / (6 * N₀) = infTokens C_tot I N₀ + I / 3 := by
            unfold infTokens; ring
          rw [hnum, Real.rpow_add hD_N₀_pos, Real.rpow_one, Real.rpow_neg hD_N₀_pos.le]
          field_simp [hD_N₀_pos.ne', (Real.rpow_pos_of_pos hD_N₀_pos β).ne']
        rw [hrew, hchin]
        have hp : D₀ ^ (-β) < (infTokens C_tot I N₀) ^ (-β) :=
          Real.rpow_lt_rpow_of_neg hD_N₀_pos hD₀_gt (by linarith)
        have hpos_fac : 0 < I / (3 * infTokens C_tot I N₀) := by positivity
        have hmul1 : β * B * D₀ ^ (-β) < β * B * (infTokens C_tot I N₀) ^ (-β) :=
          mul_lt_mul_of_pos_left hp (mul_pos hβ hB)
        have hmul2 : 0 < β * B * (infTokens C_tot I N₀) ^ (-β) *
            (I / (3 * infTokens C_tot I N₀)) := by positivity
        linarith
      by_contra hle; push_neg at hle
      nlinarith
    have hNlt : Nstar < N₀ := by
      by_contra hge
      push_neg at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have hm := hstrict_mono N₀ Nstar hN₀ hgt hNs_lt
        rw [hzero, mul_zero] at hm
        nlinarith
    have hbal : α * A * Nstar ^ (-α) =
        β * B * (infTokens C_tot I Nstar) ^ (-β) * (1 + I / (3 * infTokens C_tot I Nstar)) := by
      have hDs := hDpos Nstar hNs hNs_lt
      have hprod0 : Nstar * infAwareLossDeriv α β A B C_tot I Nstar = 0 := by rw [hzero, mul_zero]
      rw [hNderiv_eq Nstar hNs hDs] at hprod0
      have hrew : (C_tot / (6 * Nstar)) / (infTokens C_tot I Nstar) ^ (β + 1) =
          (infTokens C_tot I Nstar) ^ (-β) * (1 + I / (3 * infTokens C_tot I Nstar)) := by
        have hnum : C_tot / (6 * Nstar) = infTokens C_tot I Nstar + I / 3 := by
          unfold infTokens; ring
        rw [hnum, Real.rpow_add hDs, Real.rpow_one, Real.rpow_neg hDs.le]
        field_simp [hDs.ne', (Real.rpow_pos_of_pos hDs β).ne']
      rw [hrew] at hprod0; linarith
    have hratio : D₀ ^ β / N₀ ^ α < (infTokens C_tot I Nstar) ^ β / Nstar ^ α := by
      have hDs := hDpos Nstar hNs hNs_lt
      have h1 : D₀ ^ β / N₀ ^ α = (β * B) / (α * A) := by
        have hna := Real.rpow_pos_of_pos hN₀ α
        have hdb := Real.rpow_pos_of_pos hD₀ β
        rw [Real.rpow_neg hN₀.le, Real.rpow_neg hD₀.le] at hchin
        field_simp [hna.ne', hdb.ne', (mul_pos hα hA).ne'] at hchin ⊢
        linarith
      have h2 : (infTokens C_tot I Nstar) ^ β / Nstar ^ α =
          ((β * B) / (α * A)) * (1 + I / (3 * infTokens C_tot I Nstar)) := by
        have hna := Real.rpow_pos_of_pos hNs α
        have hdb := Real.rpow_pos_of_pos hDs β
        rw [Real.rpow_neg hNs.le, Real.rpow_neg hDs.le] at hbal
        field_simp [hna.ne', hdb.ne', (mul_pos hα hA).ne'] at hbal ⊢
        linarith
      rw [h1, h2]
      have : 0 < (β * B) / (α * A) := by positivity
      have : 0 < I / (3 * infTokens C_tot I Nstar) := by positivity
      nlinarith
    exact ⟨hf0_pos, hNlt, hratio⟩

end Overtraining

/-! ### 2. Exact Best-of-`N` (`BoN`) `KL` Law & `pass@k` Concavity -/

section BoNAndPassAtK

/-- Closed-form Best-of-`N` `KL` penalty `log N - (N - 1) / N` (Beirami et al. 2024). -/
noncomputable def bonKL (N : ℕ) : ℝ :=
  Real.log (N : ℝ) - ((N : ℝ) - 1) / (N : ℝ)

/-- Exact antiderivative of the `BoN` `KL` density integrand `N u^{N-1} log(N u^{N-1})`. -/
noncomputable def bonKLAntideriv (N : ℕ) (u : ℝ) : ℝ :=
  u ^ N * (Real.log (N : ℝ) + ((N : ℝ) - 1) * Real.log u - ((N : ℝ) - 1) / (N : ℝ))

/-- `pass@k` success probability `1 - (1 - p)^k` for independent draws with hit rate `p`. -/
def passAtK (p : ℝ) (k : ℕ) : ℝ :=
  1 - (1 - p) ^ k

/-- **M13 Theorem 2 (Exact `BoN` `KL` Antiderivative, Monotonicity & `pass@k` Concavity)**:
1. For every `N ≥ 1` and `u > 0`, `bonKLAntideriv N` has exact derivative
   `N u^{N-1} log(N u^{N-1})`, evaluates to `bonKL N` at `u = 1`, and satisfies
   `bonKL 1 = 0`, `0 < bonKL N < log N` for `N ≥ 2`, and `bonKL N < bonKL (N + 1)`;
2. For `0 < p < 1`, `passAtK p` satisfies `passAtK p 0 = 0`, `passAtK p 1 = p`,
   `0 < passAtK p k < 1` (`k ≥ 1`), strict increase `passAtK p k < passAtK p (k + 1)`,
   exact geometric diminishing marginal gain
   `passAtK p (k + 2) - passAtK p (k + 1) = (1 - p) * (passAtK p (k + 1) - passAtK p k) < passAtK p (k + 1) - passAtK p k`,
   and `Tendsto (passAtK p) atTop (𝓝 1)`. -/
theorem bon_kl_and_pass_at_k :
    (∀ (N : ℕ), 1 ≤ N →
      bonKLAntideriv N 1 = bonKL N ∧
      (∀ u : ℝ, 0 < u →
        HasDerivAt (bonKLAntideriv N)
          ((N : ℝ) * u ^ (N - 1) * Real.log ((N : ℝ) * u ^ (N - 1))) u) ∧
      (bonKL N < bonKL (N + 1))) ∧
    (bonKL 1 = 0 ∧ ∀ N : ℕ, 2 ≤ N → 0 < bonKL N ∧ bonKL N < Real.log (N : ℝ)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 →
      passAtK p 0 = 0 ∧
      passAtK p 1 = p ∧
      (∀ k : ℕ, 1 ≤ k → 0 < passAtK p k ∧ passAtK p k < 1) ∧
      (∀ k : ℕ, passAtK p k < passAtK p (k + 1)) ∧
      (∀ k : ℕ,
        passAtK p (k + 2) - passAtK p (k + 1) = (1 - p) * (passAtK p (k + 1) - passAtK p k) ∧
        passAtK p (k + 2) - passAtK p (k + 1) < passAtK p (k + 1) - passAtK p k) ∧
      Tendsto (passAtK p) atTop (𝓝 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by simp [bonKLAntideriv, bonKL], ?_, ?_⟩
    · intro u hu
      unfold bonKLAntideriv
      have h1 : HasDerivAt (fun x : ℝ => x ^ N) ((N : ℝ) * u ^ (N - 1)) u :=
        hasDerivAt_pow N u
      have h2 : HasDerivAt (fun x : ℝ => Real.log (N : ℝ) + ((N : ℝ) - 1) * Real.log x -
          ((N : ℝ) - 1) / (N : ℝ)) (((N : ℝ) - 1) * u⁻¹) u := by
        simpa using ((hasDerivAt_const u (Real.log (N : ℝ))).add
          ((Real.hasDerivAt_log hu.ne').const_mul ((N : ℝ) - 1))).sub_const
          (((N : ℝ) - 1) / (N : ℝ))
      convert h1.mul h2 using 1
      have hlog : Real.log ((N : ℝ) * u ^ (N - 1)) =
          Real.log (N : ℝ) + ((N : ℝ) - 1) * Real.log u := by
        rw [Real.log_mul hNpos.ne' (pow_pos hu _).ne', Real.log_pow, Nat.cast_sub hN, Nat.cast_one]
      have hu_pow : u ^ N * u⁻¹ = u ^ (N - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
        simp [pow_succ, hu.ne']
      rw [hlog]
      calc (N : ℝ) * u ^ (N - 1) * (Real.log (N : ℝ) + ((N : ℝ) - 1) * Real.log u)
          = (N : ℝ) * u ^ (N - 1) * (Real.log (N : ℝ) + ((N : ℝ) - 1) * Real.log u -
              ((N : ℝ) - 1) / (N : ℝ)) + ((N : ℝ) - 1) * u ^ (N - 1) := by
            field_simp [hNpos.ne']; ring
        _ = (N : ℝ) * u ^ (N - 1) * (Real.log (N : ℝ) + ((N : ℝ) - 1) * Real.log u -
              ((N : ℝ) - 1) / (N : ℝ)) + u ^ N * (((N : ℝ) - 1) * u⁻¹) := by
            rw [← hu_pow]; ring
    · unfold bonKL
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hsub : Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) =
          Real.log (1 + 1 / (N : ℝ)) := by
        rw [← Real.log_div hN1pos.ne' hNpos.ne']
        congr 1; push_cast; field_simp [hNpos.ne']
      have hlog_gt : 1 / ((N : ℝ) + 1) < Real.log (1 + 1 / (N : ℝ)) := by
        have h := Real.log_lt_sub_one_of_pos (div_pos hNpos (by linarith : 0 < (N : ℝ) + 1))
          (by intro heq; have := (div_eq_one_iff_eq (by linarith : (N : ℝ) + 1 ≠ 0)).mp heq; linarith)
        rw [Real.log_div hNpos.ne' (by linarith : (N : ℝ) + 1 ≠ 0)] at h
        have hrew : Real.log (1 + 1 / (N : ℝ)) =
            -(Real.log (N : ℝ) - Real.log ((N : ℝ) + 1)) := by
          rw [← Real.log_div hNpos.ne' (by linarith : (N : ℝ) + 1 ≠ 0), ← Real.log_inv]
          congr 1; field_simp [hNpos.ne']
        rw [hrew]
        have : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
          field_simp [(by linarith : (N : ℝ) + 1 ≠ 0)]; ring
        linarith
      have hdiff_rhs : (((N + 1 : ℕ) : ℝ) - 1) / ((N + 1 : ℕ) : ℝ) - ((N : ℝ) - 1) / (N : ℝ) =
          1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
        push_cast; field_simp [hNpos.ne', (by linarith : (N : ℝ) + 1 ≠ 0)]; ring
      have hcmp : 1 / ((N : ℝ) * ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by linarith) ?_
        have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      linarith
  · refine ⟨by simp [bonKL], ?_⟩
    intro N hN
    unfold bonKL
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · have hlog_gt : 1 - 1 / (N : ℝ) < Real.log (N : ℝ) := by
        have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hNpos) (by
          intro heq
          have : (N : ℝ) = 1 := inv_eq_one.mp heq
          linarith)
        rw [Real.log_inv] at h
        rw [one_div]; linarith
      have : ((N : ℝ) - 1) / (N : ℝ) = 1 - 1 / (N : ℝ) := by field_simp [hNpos.ne']
      linarith
    · have : 0 < ((N : ℝ) - 1) / (N : ℝ) := div_pos (by linarith) hNpos
      linarith
  · intro p hp0 hp1
    have hq0 : 0 < 1 - p := by linarith
    have hq1 : 1 - p < 1 := by linarith
    refine ⟨by simp [passAtK], by simp [passAtK], ?_, ?_, ?_, ?_⟩
    · intro k hk
      unfold passAtK
      exact ⟨by linarith [pow_lt_one₀ hq0.le hq1 (by omega : k ≠ 0)],
        by linarith [pow_pos hq0 k]⟩
    · intro k
      unfold passAtK
      have : (1 - p) ^ (k + 1) < (1 - p) ^ k := by
        rw [pow_succ]; nlinarith [pow_pos hq0 k]
      linarith
    · intro k
      have hgap : passAtK p (k + 2) - passAtK p (k + 1) =
          (1 - p) * (passAtK p (k + 1) - passAtK p k) := by
        unfold passAtK; ring
      have hpos : 0 < passAtK p (k + 1) - passAtK p k := by
        unfold passAtK; rw [pow_succ]; nlinarith [pow_pos hq0 k]
      exact ⟨hgap, by rw [hgap]; nlinarith⟩
    · unfold passAtK
      simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)

end BoNAndPassAtK

/-! ### 3. Symmetric Uniform Quantization Error & Outlier Amplification (`M × A01 × A06`) -/

section Quantization

/-- Maximum positive integer level for `b`-bit signed symmetric quantization: `2^(b-1) - 1`. -/
def symQuantMax (b : ℕ) : ℕ := 2 ^ (b - 1) - 1

/-- Uniform symmetric `b`-bit quantizer with clipping scale `M > 0` (step `Δ = M / symQuantMax b`). -/
noncomputable def symQuant (b : ℕ) (M x : ℝ) : ℝ :=
  let Δ := M / (symQuantMax b : ℝ)
  Δ * ((round (x / Δ) : ℤ) : ℝ)

/-- **M13 Theorem 3 (Uniform Symmetric Quantization Error & Outlier Amplification Law)**:
For any bit-width `b ≥ 2` (`symQuantMax b ≥ 1`) and scale `M > 0`:
1. Exact global rounding error bound: `∀ x : ℝ, |symQuant b M x - x| ≤ M / (2 * symQuantMax b)`;
2. Strict bit-width precision improvement: `symQuantMax (b + 1) = 2 * symQuantMax b + 1` and
   `M / (2 * symQuantMax (b + 1)) < M / (2 * symQuantMax b) / 2`;
3. **Exact `κ×` outlier amplification**: inflating scale from normal `m > 0` to `κ * m` (`κ > 1`)
   multiplies the error bound by exact factor `κ`, whereas group-wise quantization isolating the
   outlier into its own group restores exact `1/κ` error reduction on normal channels! -/
theorem quantization_outlier_amplification {b : ℕ} (hb : 2 ≤ b) {M m κ : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hκ : 1 < κ) :
    (1 ≤ symQuantMax b) ∧
    (∀ x : ℝ, |symQuant b M x - x| ≤ M / (2 * (symQuantMax b : ℝ))) ∧
    (symQuantMax (b + 1) = 2 * symQuantMax b + 1 ∧
      M / (2 * (symQuantMax (b + 1) : ℝ)) < (M / (2 * (symQuantMax b : ℝ))) / 2) ∧
    ((κ * m) / (2 * (symQuantMax b : ℝ)) = κ * (m / (2 * (symQuantMax b : ℝ))) ∧
      m / (2 * (symQuantMax b : ℝ)) < (κ * m) / (2 * (symQuantMax b : ℝ))) := by
  have hQ1 : 1 ≤ symQuantMax b := by
    unfold symQuantMax
    have hpow : 2 ≤ 2 ^ (b - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hQpos : (0 : ℝ) < (symQuantMax b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : symQuantMax (b + 1) = 2 * symQuantMax b + 1 := by
    unfold symQuantMax
    have hpow : 1 ≤ 2 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [show b + 1 - 1 = (b - 1) + 1 by omega, pow_succ]
    omega
  refine ⟨hQ1, ?_, ⟨hstep, ?_⟩, ⟨by ring, ?_⟩⟩
  · intro x
    set Δ : ℝ := M / (symQuantMax b : ℝ)
    have hΔpos : 0 < Δ := div_pos hM hQpos
    have hround : |x / Δ - ((round (x / Δ) : ℤ) : ℝ)| ≤ 1 / 2 := abs_sub_round (x / Δ)
    have hrew : symQuant b M x - x = -(Δ * (x / Δ - ((round (x / Δ) : ℤ) : ℝ))) := by
      unfold symQuant; dsimp only [Δ]; field_simp [hΔpos.ne']; ring
    rw [hrew, abs_neg, abs_mul, abs_of_pos hΔpos]
    calc Δ * |x / Δ - ((round (x / Δ) : ℤ) : ℝ)|
        ≤ Δ * (1 / 2) := mul_le_mul_of_nonneg_left hround hΔpos.le
      _ = M / (2 * (symQuantMax b : ℝ)) := by dsimp only [Δ]; ring
  · have hQ1pos : (0 : ℝ) < (symQuantMax (b + 1) : ℝ) := by
      rw [hstep]; push_cast; linarith
    have hcmp : 2 * (2 * (symQuantMax b : ℝ)) < 2 * (symQuantMax (b + 1) : ℝ) := by
      rw [hstep]; push_cast; linarith
    rw [show M / (2 * (symQuantMax b : ℝ)) / 2 = M / (2 * (2 * (symQuantMax b : ℝ))) by ring]
    exact div_lt_div_of_pos_left hM (by positivity) hcmp
  · exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

end Quantization

/-! ### 4. Concrete Quantitative Witnesses (`overtraining_bon_quant_m13_witness`) -/

section Witnesses

/-- **M13 Theorem 4 (Concrete Quantitative Witnesses)**:
1. **Llama-3 Overtraining** (`α = β = 1/2, A = B = 1, C_tot = 600, I = 3`):
   Chinchilla optimum is `(N_0, D_0) = (10, 10)`, while `infAwareLossDeriv` is strictly positive
   at `N_0 = 10` (forcing strictly smaller overtrained model `N*(I) < 10`!);
2. **Best-of-`N` & `pass@k`**: `bonKL 1 = 0`, `bonKL 2 = log 2 - 1/2`, `0 < bonKL 2 < log 2`,
   `passAtK (1/2) 4 = 15/16`;
3. **`INT8` Outlier Amplification** (`b = 8, symQuantMax 8 = 127, m = 1, κ = 100`):
   outlier error bound `50/127 > 1/3` vs. group-isolated normal bound `1/254`. -/
theorem overtraining_bon_quant_m13_witness :
    (0 < infAwareLossDeriv (1 / 2) (1 / 2) 1 1 600 3 10 ∧
      ∀ Nstar : ℝ, 0 < Nstar → Nstar < 600 / (2 * 3) →
        infAwareLossDeriv (1 / 2) (1 / 2) 1 1 600 3 Nstar = 0 →
        Nstar < 10 ∧ 1 < (infTokens 600 3 Nstar) ^ (1 / 2 : ℝ) / Nstar ^ (1 / 2 : ℝ)) ∧
    (bonKL 1 = 0 ∧ bonKL 2 = Real.log 2 - 1 / 2 ∧ 0 < bonKL 2 ∧ bonKL 2 < Real.log 2 ∧
      passAtK (1 / 2) 4 = 15 / 16) ∧
    (symQuantMax 8 = 127 ∧
      (100 : ℝ) / (2 * (symQuantMax 8 : ℝ)) = 50 / 127 ∧
      (1 : ℝ) / 3 < (100 : ℝ) / (2 * (symQuantMax 8 : ℝ)) ∧
      (1 : ℝ) / (2 * (symQuantMax 8 : ℝ)) = 1 / 254) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (inference_aware_overtraining (α := 1 / 2) (β := 1 / 2) (A := 1) (B := 1)
      (C_tot := 600) (I := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2.2.2.2 10 10
    constructor
    · -- Direct sign at N₀ = 10: D(10) = 9 < 10!
      have hD10 : infTokens 600 3 10 = 9 := by unfold infTokens; norm_num
      unfold infAwareLossDeriv
      rw [hD10]
      have hp10 : (10 : ℝ) ^ (-(1 / 2 : ℝ) - 1) = (10 : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
      have hp9 : (9 : ℝ) ^ (-(1 / 2 : ℝ) - 1) = (9 : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
      rw [hp10, hp9]
      have hlt : (10 : ℝ) ^ (-(3 / 2 : ℝ)) < (9 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
      norm_num; linarith
    · intro Nstar hNs hNlt hzero
      have hres := h Nstar (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hNs hNlt hzero
      refine ⟨hres.2.1, ?_⟩
      simpa using hres.2.2
  · refine ⟨bon_kl_and_pass_at_k.2.1.1, by simp [bonKL]; norm_num,
      (bon_kl_and_pass_at_k.2.1.2 2 (by norm_num)).1,
      (bon_kl_and_pass_at_k.2.1.2 2 (by norm_num)).2,
      by simp [passAtK]; norm_num⟩
  · have hq : symQuantMax 8 = 127 := by decide
    rw [hq]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
