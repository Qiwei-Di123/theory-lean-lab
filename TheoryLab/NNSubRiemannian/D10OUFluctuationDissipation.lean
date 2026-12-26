import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D09SWARidgeDoubleDescent

/-!
# D10 (`D04 × D09 × O03 × O06` | Deepens `D-1`, `D-3`, `D-5`):
# Discrete Ornstein–Uhlenbeck (`OU`) Fluctuation–Dissipation Law, Finite-Step Sharpness Repulsion & Basin-Stability Dichotomy

Reuses `D09.uncorrelated_linear_var` and `D09.ensVar` across the **FULL** discrete stability
window `0 < η λ < 2` (including the oscillatory Edge-of-Stability region `1 < η λ < 2` where
`D09.ar1Iter`'s `α ≤ 1` does not cover!):

1. **Exact Discrete `OU` / Noisy-GD MSE, Stationary Energy & Gibbs Equipartition
   (`ou_mse_and_stationary_energy`, `ou_gibbs_equipartition_limit`)**:
   - Exact finite-`k` MSE for `x_{k+1} = (1 - η λ) x_k + η ξ_k` over any finite weighted ensemble:
     `E[x_k²] = (1 - η λ)^{2k} x₀² + (η σ² / (λ (2 - η λ))) * (1 - (1 - η λ)^{2k})`.
   - Exact stationary quadratic loss energy `ouStatEnergy η λ σ² = η σ² / (2 (2 - η λ))`,
     converging as `k → ∞` from any initialization `x₀`.
   - Exact continuous-time **fluctuation–dissipation / equipartition law**:
     `lim_{η → 0⁺} ouStatEnergy η λ σ² / η = σ² / 4` (completely independent of curvature `λ`!).

2. **Finite-Step Sharpness Repulsion, EoS Blow-Up & High-LR Basin-Selection Dichotomy
   (`ou_sharpness_repulsion_and_basin_dichotomy`)**:
   - For ANY `0 < λ₁ < λ₂ < 2 / η` (`η > 0, σ² > 0`), sharper modes strictly run hotter:
     `ouStatEnergy η λ₁ σ² < ouStatEnergy η λ₂ σ²` (diverging as `(2 - η λ)⁻¹ → +∞` at `λ → (2/η)⁻`!).
   - Under `η λ_flat < 2 ≤ η λ_sharp`, the flat basin contracts strictly geometrically (`|1 - η λ_flat| < 1`),
     whereas the sharp basin cannot contract (`|1 - η λ_sharp| ≥ 1`, exploding as `|1 - η λ_sharp|^k → ∞`
     when `2 < η λ_sharp`!).
   - Spectral mixing ordering: for `0 < λ_min < λ_max ≤ 1/η`, `(1 - η λ_max)^{2k} < (1 - η λ_min)^{2k}`.

3. **Concrete Quantitative Witnesses (`ou_sharpness_d10_witness`)**:
   - `η = 1/10, σ² = 2, λ_flat = 1, λ_sharp = 15`: exact stationary energies `1/19` vs. `1/5`
     (exact ratio `19/5 = 3.8×` hotter near EoS `η λ = 3/2`!);
   - `η_high = 1/5`: flat mode contracts (`(4/5)^{2k} → 0`) while sharp mode blows up (`|-2|^k = 2^k → ∞`).
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Discrete Ornstein–Uhlenbeck (`OU`) Dynamics (`0 < η λ < 2`) -/

section DiscreteOU

/-- Discrete noisy-GD / Ornstein–Uhlenbeck recursion `x_{k+1} = (1 - η λ) x_k + η ξ_k`. -/
def ouIter (η lam : ℝ) (ξ : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => (1 - η * lam) * ouIter η lam ξ x₀ k + η * ξ k

/-- Exact stationary expected quadratic loss `(1/2) λ E[x_∞²] = η σ² / (2 (2 - η λ))`. -/
noncomputable def ouStatEnergy (η lam σsq : ℝ) : ℝ :=
  η * σsq / (2 * (2 - η * lam))

/-- Exact closed-form unrolling of `ouIter`. -/
lemma ouIter_eq_sum (η lam : ℝ) (ξ : ℕ → ℝ) (x₀ : ℝ) :
    ∀ k : ℕ, ouIter η lam ξ x₀ k =
      (1 - η * lam) ^ k * x₀ + ∑ j ∈ Finset.range k, (η * (1 - η * lam) ^ (k - 1 - j)) * ξ j
  | 0 => by simp [ouIter]
  | k + 1 => by
      rw [ouIter, ouIter_eq_sum η lam ξ x₀ k, Finset.sum_range_succ]
      have hsub : k + 1 - 1 - k = 0 := by omega
      have hsum : ∑ j ∈ Finset.range k,
          (1 - η * lam) * (η * (1 - η * lam) ^ (k - 1 - j) * ξ j) =
          ∑ j ∈ Finset.range k, η * (1 - η * lam) ^ (k - j) * ξ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hexp : (k - 1 - j) + 1 = k - j := by omega
        calc (1 - η * lam) * (η * (1 - η * lam) ^ (k - 1 - j) * ξ j)
            = η * ((1 - η * lam) * (1 - η * lam) ^ (k - 1 - j)) * ξ j := by ring
          _ = η * (1 - η * lam) ^ (k - j) * ξ j := by rw [← pow_succ', hexp]
      have hsub2 : ∑ j ∈ Finset.range k, η * (1 - η * lam) ^ (k + 1 - 1 - j) * ξ j =
          ∑ j ∈ Finset.range k, η * (1 - η * lam) ^ (k - j) * ξ j :=
        Finset.sum_congr rfl fun j _ => by simp
      rw [hsub, pow_zero, mul_one, mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum,
        hsum, hsub2, add_assoc]

/-- **D10 Theorem 1a (Exact Discrete `OU` MSE, Stationary Energy & Mixing Across Full `0 < η λ < 2`)**:
Reusing `D09.uncorrelated_linear_var` for ANY `η > 0, lam > 0, η * lam < 2`:
1. Exact finite-`k` MSE:
   `ensVar p (ouIter η lam ξ x₀ k) = (1 - η λ)^{2k} x₀² + (η σ² / (λ (2 - η λ))) (1 - (1 - η λ)^{2k})`;
2. Exact expected quadratic loss `(1/2) λ E[x_k²]` converges to `ouStatEnergy η λ σ²` as `k → ∞`! -/
theorem ou_mse_and_stationary_energy {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {η lam σsq : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (heos : η * lam < 2) (x₀ : ℝ)
    (hpsum : ∑ ω : S, p ω = 1)
    (hmean : ∀ j, ∑ ω : S, p ω * ξ j ω = 0)
    (hvar : ∀ j, ensVar p (ξ j) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    (∀ k : ℕ,
      ensVar p (fun ω => ouIter η lam (fun j => ξ j ω) x₀ k) =
        (1 - η * lam) ^ (2 * k) * x₀ ^ 2 +
          (η * σsq / (lam * (2 - η * lam))) * (1 - (1 - η * lam) ^ (2 * k))) ∧
    Tendsto (fun k : ℕ => (1 / 2 : ℝ) * lam *
      ensVar p (fun ω => ouIter η lam (fun j => ξ j ω) x₀ k))
      atTop (𝓝 (ouStatEnergy η lam σsq)) := by
  set r : ℝ := 1 - η * lam
  have hr_sq_lt : r ^ 2 < 1 := by
    have h1 : -1 < r := by dsimp only [r]; linarith
    have h2 : r < 1 := by dsimp only [r]; nlinarith
    nlinarith
  have hden_pos : 0 < 2 - η * lam := by linarith
  have hw_sq_sum : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) ^ 2 =
        (η / (lam * (2 - η * lam))) * (1 - r ^ (2 * k)) := by
    intro k
    have hterm : ∀ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) ^ 2 = η ^ 2 * (r ^ 2) ^ (k - 1 - j) :=
      fun j _ => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k - 1 - j)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrev : ∑ j ∈ Finset.range k, (r ^ 2) ^ (k - 1 - j) = ∑ m ∈ Finset.range k, (r ^ 2) ^ m := by
      refine Finset.sum_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        exact ⟨k - 1 - m, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j _; rfl
    rw [hrev, geom_sum_eq (ne_of_lt hr_sq_lt), ← pow_mul]
    have hr_ne : r ^ 2 - 1 ≠ 0 := by linarith
    have h1m_ne : 1 - r ^ 2 ≠ 0 := by linarith
    have h1m_eq : 1 - r ^ 2 = η * lam * (2 - η * lam) := by dsimp only [r]; ring
    have hflip : (r ^ (2 * k) - 1) / (r ^ 2 - 1) = (1 - r ^ (2 * k)) / (1 - r ^ 2) := by
      field_simp [hr_ne, h1m_ne]; ring
    rw [hflip, h1m_eq]
    field_simp [hη.ne', hlam.ne', hden_pos.ne']
  have hmse : ∀ k : ℕ,
      ensVar p (fun ω => ouIter η lam (fun j => ξ j ω) x₀ k) =
        r ^ (2 * k) * x₀ ^ 2 +
          (η * σsq / (lam * (2 - η * lam))) * (1 - r ^ (2 * k)) := by
    intro k
    have hnoise_var : ensVar p (fun ω => ∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) * ξ j ω) =
        (η * σsq / (lam * (2 - η * lam))) * (1 - r ^ (2 * k)) := by
      rw [uncorrelated_linear_var p ξ σsq k (fun j => η * r ^ (k - 1 - j))
        (fun j _ => hvar j) (fun i j _ _ hij => hcov i j hij), hw_sq_sum k]
      ring
    have hcross : ∑ ω : S, p ω * (∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) * ξ j ω) = 0 := by
      have hrew : ∀ ω : S, p ω * (∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) * ξ j ω) =
          ∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) * (p ω * ξ j ω) := fun ω => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hrew]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hmean j, mul_zero]
    unfold ensVar at hnoise_var ⊢
    have hsq : ∀ ω : S,
        p ω * (ouIter η lam (fun j => ξ j ω) x₀ k) ^ 2 =
        (r ^ (2 * k) * x₀ ^ 2) * p ω +
        (2 * (r ^ k * x₀)) * (p ω * ∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) * ξ j ω) +
        p ω * (∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) * ξ j ω) ^ 2 := fun ω => by
      rw [ouIter_eq_sum η lam (fun j => ξ j ω) x₀ k]
      change p ω * (r ^ k * x₀ + ∑ j ∈ Finset.range k, (η * r ^ (k - 1 - j)) * ξ j ω) ^ 2 = _
      rw [mul_comm 2 k, pow_mul]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hpsum, hcross, hnoise_var]; ring
  refine ⟨hmse, ?_⟩
  have hpow : Tendsto (fun k : ℕ => r ^ (2 * k)) atTop (𝓝 0) := by
    have hfn : (fun k : ℕ => r ^ (2 * k)) = fun k : ℕ => (r ^ 2) ^ k := by
      ext k; rw [pow_mul]
    rw [hfn]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr_sq_lt
  have hlim_mse : Tendsto (fun k : ℕ =>
      r ^ (2 * k) * x₀ ^ 2 + (η * σsq / (lam * (2 - η * lam))) * (1 - r ^ (2 * k)))
      atTop (𝓝 (0 * x₀ ^ 2 + (η * σsq / (lam * (2 - η * lam))) * (1 - 0))) :=
    (hpow.mul_const _).add ((tendsto_const_nhds.sub hpow).const_mul _)
  simp only [zero_mul, sub_zero, zero_add, mul_one] at hlim_mse
  have hlim := hlim_mse.const_mul ((1 / 2 : ℝ) * lam)
  have hval : (1 / 2 : ℝ) * lam * (η * σsq / (lam * (2 - η * lam))) = ouStatEnergy η lam σsq := by
    unfold ouStatEnergy; field_simp [hlam.ne', hden_pos.ne']
  rw [hval] at hlim
  exact hlim.congr fun k => by rw [← hmse k]

/-- **D10 Theorem 1b (Continuous-Time Fluctuation–Dissipation / Gibbs Equipartition Limit)**:
For ANY curvature `lam > 0` and noise variance `σsq ≥ 0`, as `η → 0⁺`,
`ouStatEnergy η lam σsq / η → σsq / 4` (strictly independent of `lam`!). -/
theorem ou_gibbs_equipartition_limit (lam σsq : ℝ) :
    Tendsto (fun η : ℝ => ouStatEnergy η lam σsq / η) (𝓝[>] 0) (𝓝 (σsq / 4)) := by
  have hev : (fun η : ℝ => ouStatEnergy η lam σsq / η) =ᶠ[𝓝[>] 0]
      fun η : ℝ => σsq / (2 * (2 - η * lam)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη_ne : η ≠ 0 := ne_of_gt hη
    unfold ouStatEnergy
    field_simp [hη_ne]
  have hcont : Tendsto (fun η : ℝ => σsq / (2 * (2 - η * lam))) (𝓝 0) (𝓝 (σsq / (2 * (2 - 0 * lam)))) :=
    tendsto_const_nhds.div
      ((tendsto_const_nhds.sub (tendsto_id.mul_const lam)).const_mul 2) (by norm_num)
  norm_num at hcont
  exact (hcont.mono_left nhdsWithin_le_nhds).congr' hev.symm

end DiscreteOU

/-! ### 2. Finite-Step Sharpness Repulsion, EoS Blow-Up & Basin-Selection Dichotomy -/

section SharpnessRepulsion

/-- **D10 Theorem 2 (Sharpness Repulsion, EoS Energy Blow-Up, Basin Dichotomy & Spectral Mixing)**:
1. **Strict Sharpness Repulsion**: for `0 < η`, `0 < σsq`, and `0 < lam₁ < lam₂ < 2 / η`,
   `ouStatEnergy η lam₁ σsq < ouStatEnergy η lam₂ σsq` (sharp eigenmodes run strictly hotter!);
2. **EoS Energy Blow-Up**: as `lam → (2 / η)⁻`, `ouStatEnergy η lam σsq → +∞`;
3. **High-LR Basin-Selection Dichotomy**: if `0 < η, 0 < lam_flat, η * lam_flat < 2 ≤ η * lam_sharp`,
   then `|1 - η * lam_flat| < 1` (contractive/ergodic flat basin), while `1 ≤ |1 - η * lam_sharp|`
   (and for `2 < η * lam_sharp`, `|1 - η * lam_sharp|^k → +∞` exponentially!);
4. **Spectral Mixing Ordering**: for `0 < η, 0 < lam_min < lam_max ≤ 1 / η` and `1 ≤ k`,
   `(1 - η * lam_max)^{2k} < (1 - η * lam_min)^{2k}`! -/
theorem ou_sharpness_repulsion_and_basin_dichotomy {η σsq : ℝ} (hη : 0 < η) (hσ : 0 < σsq) :
    (∀ lam₁ lam₂ : ℝ, lam₁ < lam₂ → η * lam₂ < 2 →
      ouStatEnergy η lam₁ σsq < ouStatEnergy η lam₂ σsq) ∧
    Tendsto (fun lam : ℝ => ouStatEnergy η lam σsq) (𝓝[<] (2 / η)) atTop ∧
    (∀ lam_flat lam_sharp : ℝ, 0 < lam_flat → η * lam_flat < 2 → 2 ≤ η * lam_sharp →
      |1 - η * lam_flat| < 1 ∧ 1 ≤ |1 - η * lam_sharp| ∧
      (2 < η * lam_sharp → Tendsto (fun k : ℕ => |1 - η * lam_sharp| ^ k) atTop atTop)) ∧
    (∀ lam_min lam_max : ℝ, 0 < lam_min → lam_min < lam_max → η * lam_max ≤ 1 →
      ∀ k : ℕ, 1 ≤ k → (1 - η * lam_max) ^ (2 * k) < (1 - η * lam_min) ^ (2 * k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam₁ lam₂ h12 h2
    unfold ouStatEnergy
    have hden2 : 0 < 2 * (2 - η * lam₂) := by linarith
    have hden_lt : 2 * (2 - η * lam₂) < 2 * (2 - η * lam₁) := by nlinarith
    exact div_lt_div_of_pos_left (mul_pos hη hσ) hden2 hden_lt
  · have hpos : 0 < η * σsq / 2 := by positivity
    have hsub : Tendsto (fun lam : ℝ => 2 - η * lam) (𝓝[<] (2 / η)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun lam : ℝ => 2 - η * lam) (𝓝 (2 / η)) (𝓝 (2 - η * (2 / η))) :=
          tendsto_const_nhds.sub (tendsto_id.const_mul η)
        have hlim : 2 - η * (2 / η) = 0 := by field_simp [hη.ne']; ring
        rw [hlim] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with lam hlam
        have : lam * η < 2 := (lt_div_iff₀ hη).mp hlam
        show 0 < 2 - η * lam
        linarith
    have hinv : Tendsto (fun lam : ℝ => (2 - η * lam)⁻¹) (𝓝[<] (2 / η)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    have hmul := hinv.const_mul_atTop hpos
    refine hmul.congr fun lam => ?_
    unfold ouStatEnergy
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · intro lf ls hlf hflat hsharp
    refine ⟨abs_lt.mpr ⟨by linarith, by nlinarith⟩, ?_, ?_⟩
    · have : 1 - η * ls ≤ -1 := by linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    · intro hgt
      have hbase : 1 < |1 - η * ls| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      exact tendsto_pow_atTop_atTop_of_one_lt hbase
  · intro lmin lmax hlmin hlt hmax k hk
    have hnn : 0 ≤ 1 - η * lmax := by linarith
    have hlt_base : 1 - η * lmax < 1 - η * lmin := by nlinarith
    exact pow_lt_pow_left₀ hlt_base hnn (by omega)

end SharpnessRepulsion

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **D10 Concrete Witnesses**:
1. **`η = 1/10, σ² = 2, λ_flat = 1, λ_sharp = 15`**:
   - `ouStatEnergy (1/10) 1 2 = 1/19` (flat basin);
   - `ouStatEnergy (1/10) 15 2 = 1/5` (sharp basin near EoS `η λ = 3/2`);
   - Exact heating ratio **`(1/5) / (1/19) = 19/5 = 3.8×`**!
2. **`η_high = 1/5` basin-selection dichotomy**:
   - Flat basin (`λ = 1`) contracts geometrically: `|1 - 1/5| = 4/5 < 1`;
   - Sharp basin (`λ = 15`) destabilizes exponentially: `|1 - 3| = 2 > 1` (`2^k → +∞`)! -/
theorem ou_sharpness_d10_witness :
    (ouStatEnergy (1 / 10) 1 2 = 1 / 19 ∧
     ouStatEnergy (1 / 10) 15 2 = 1 / 5 ∧
     ouStatEnergy (1 / 10) 15 2 / ouStatEnergy (1 / 10) 1 2 = 19 / 5) ∧
    (|(1 - (1 / 5 : ℝ) * 1)| = 4 / 5 ∧
     |(1 - (1 / 5 : ℝ) * 15)| = 2 ∧
     Tendsto (fun k : ℕ => |(1 - (1 / 5 : ℝ) * 15)| ^ k) atTop atTop) := by
  refine ⟨?_, ?_⟩
  · unfold ouStatEnergy; norm_num
  · refine ⟨by norm_num, by norm_num, ?_⟩
    exact (ou_sharpness_repulsion_and_basin_dichotomy (η := 1 / 5) (σsq := 2)
      (by norm_num) (by norm_num)).2.2.1 1 15 (by norm_num) (by norm_num) (by norm_num)
      |>.2.2 (by norm_num)

end TheoryLab.NNSubRiemannian
