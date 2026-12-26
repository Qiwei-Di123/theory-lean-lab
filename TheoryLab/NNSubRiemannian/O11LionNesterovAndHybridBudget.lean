import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O10AdamBiasL2AndSAM

/-!
# O11 (`O01 × O02 × O06 × O10` | Deepens `O-1`, `O-2`, `O-4`):
# `Lion` Sign-Momentum Absorbing Box, `Nesterov` (`NAG`) Sharp EoS Limit `2(1+β)/(1+2β)` & Hybrid `Muon+AdamW` Modular Budget

Formalizes three real-world optimization stability & architecture-coupling results:

1. **`Lion` (Chen et al. 2023) Sign-Momentum `ℓ_∞` Trust Region & Decoupled-WD Absorbing Box
   (`lion_trust_region_and_absorbing_box`)**:
   - Proves exact coordinatewise step magnitude `|η * lionSign u_i| = η`, exact `ℓ₂` norm `η √d`
     (reusing `O10.vecL2`), and exact `ℓ_∞ ↔ ℓ₁` steepest-descent alignment (reusing
     `O10.sam_linf_dual_perturbation`).
   - Proves exact decoupled-WD **absorbing box** `|w| ≤ 1 / lam` whenever `0 < η lam ≤ 1` and
     `|s| ≤ 1`, strict inward contraction when `|w| > 1 / lam`, and geometric distance decay
     `max 0 (|w_k| - 1/lam) ≤ (1 - η lam)^k max 0 (|w_0| - 1/lam)`.
   - Proves momentum invariance `|g_k| ≤ G, |m_0| ≤ G → |m_k| ≤ G` for `0 ≤ β₂ ≤ 1`.

2. **`Nesterov` Accelerated Gradient (`NAG`) vs. Heavy-Ball (`O06`) Sharp Jury/Schur EoS Separation
   (`nag_eos_jury_exact`, `nag_eos_vs_heavyball_and_instability`)**:
   - On 1D quadratic `L(x) = (1/2) λ x²` (`s = η λ > 0, 0 < β < 1`), analyzes
     `x_{k+2} = (1 - s)(1 + β) x_{k+1} - β (1 - s) x_k` with characteristic polynomial
     `nagCharPoly β s z = z² - (1 - s)(1 + β) z + β (1 - s)`.
   - Proves the exact Schur stability criterion **`0 < s ∧ s < 2(1 + β)/(1 + 2β) = 1 + 1/(1 + 2β)`**,
     rigorously bounding EVERY complex root `‖z‖ < 1`!
   - **Catches & refines the asymptotic limit**: as `β → 1⁻`, `NAG`'s EoS limit decreases strictly
     from `2` down to **`4/3`** (NOT `1`!), proving `4/3 < 2(1+β)/(1+2β) < 2 < 2(1+β)` — `NAG` has
     a *strictly tighter* EoS limit than both plain GD (`2`) and Heavy-Ball `O06` (`2(1+β)`)!
   - Exhibits the exact period-2 orbit `x_k = (-1)^k` at `s = 2(1+β)/(1+2β)` AND proves existence
     of an unstable real root `r < -1` for every `s > 2(1+β)/(1+2β)`.

3. **Hybrid `Muon + AdamW` Heterogeneous Layerwise Modular Budget (`hybrid_modular_lipschitz_budget`)**:
   - For ANY `L` heterogeneous layers with step budgets `η_ℓ ≥ 0` summing to `≤ η_tot`, proves
     `∏ (1 + η_ℓ) ≤ exp(η_tot)` and relative perturbation `∏ (1 + η_ℓ) - 1 ≤ exp(η_tot) - 1`,
     strictly independent of layer count `L`!

4. **Concrete Quantitative Witnesses (`lion_nag_hybrid_o11_witness`)**:
   - `Lion` (`η = 1/10, lam = 1/10, d = 100`): `‖Δw‖₂ = 1`, absorbing box `|w| ≤ 10`, strict
     contraction `w = 20 → |w'| ≤ 18.1 < 20`.
   - `NAG` vs. Heavy-Ball at `β = 9/10`: `4/3 < 19/14 < 2 < 19/5`, exact period-2 orbit at `s = 19/14`,
     and unstable real root `r < -1` at `s = 3/2` (even though `3/2 < 2` is stable for GD and Heavy-Ball!).
   - Hybrid `Muon + AdamW` (`η = (1/2, 1/4, 1/4)`): `∏ (1 + η_ℓ) = 75/32 ≤ exp(1)`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Lion` (Chen et al. 2023) Sign-Momentum Trust Region & Absorbing Box -/

section LionOptimizer

/-- Sign map for `Lion` / SignSGD taking values in `{-1, +1}`. -/
noncomputable def lionSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma abs_lionSign (x : ℝ) : |lionSign x| = 1 := by
  unfold lionSign; split_ifs <;> norm_num

lemma lionSign_sq (x : ℝ) : (lionSign x) ^ 2 = 1 := by
  unfold lionSign; split_ifs <;> norm_num

/-- **O11 Theorem 1 (`Lion` `ℓ_∞` Trust Region, Dual Alignment, Absorbing Box & Momentum Bound)**:
1. Exact coordinate step magnitude `|η * lionSign (u i)| = η` and `ℓ₂` norm `η * √d` (for `η ≥ 0`);
2. Exact `ℓ_∞ ↔ ℓ₁` steepest-descent alignment (via `O10.sam_linf_dual_perturbation`):
   `∀ δ, (∀ i, |δ i| ≤ η) → vecDot g δ ≤ vecDot g (fun i => η * lionSign (g i)) = η * vecL1 g`;
3. Decoupled-WD **absorbing box** (`0 < η, 0 < lam, η * lam ≤ 1, |s| ≤ 1`):
   - Invariance: `|w| ≤ 1 / lam → |(1 - η * lam) * w - η * s| ≤ 1 / lam`;
   - Strict inward contraction: `1 / lam < |w| → |(1 - η * lam) * w - η * s| < |w|`;
   - Geometric excess-distance decay for any sequence `w_{k+1} = (1 - η * lam) * w_k - η * s_k`;
4. Momentum invariance: `0 ≤ β₂ ≤ 1, |m₀| ≤ G, ∀ k, |g k| ≤ G → |m_k| ≤ G`! -/
theorem lion_trust_region_and_absorbing_box {d : ℕ} {η lam β₂ G : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hβ0 : 0 ≤ β₂) (hβ1 : β₂ ≤ 1) :
    (∀ u : Fin d → ℝ,
      (∀ i, |η * lionSign (u i)| = η) ∧
      vecL2 (fun i => η * lionSign (u i)) = η * Real.sqrt (d : ℝ)) ∧
    (∀ (g δ : Fin d → ℝ), (∀ i, |δ i| ≤ η) →
      vecDot g δ ≤ vecDot g (fun i => η * lionSign (g i)) ∧
      vecDot g (fun i => η * lionSign (g i)) = η * vecL1 g) ∧
    (∀ (w s : ℝ), |s| ≤ 1 →
      (|w| ≤ 1 / lam → |(1 - η * lam) * w - η * s| ≤ 1 / lam) ∧
      (1 / lam < |w| → |(1 - η * lam) * w - η * s| < |w|)) ∧
    (∀ (w₀ : ℝ) (s : ℕ → ℝ), (∀ k, |s k| ≤ 1) →
      let wseq : ℕ → ℝ := fun k => Nat.rec w₀ (fun n wn => (1 - η * lam) * wn - η * s n) k
      ∀ k : ℕ, max 0 (|wseq k| - 1 / lam) ≤ (1 - η * lam) ^ k * max 0 (|w₀| - 1 / lam)) ∧
    (∀ (m₀ : ℝ) (g : ℕ → ℝ), |m₀| ≤ G → (∀ k, |g k| ≤ G) →
      let mseq : ℕ → ℝ := fun k => Nat.rec m₀ (fun n mn => β₂ * mn + (1 - β₂) * g n) k
      ∀ k : ℕ, |mseq k| ≤ G) := by
  have h1m_nn : 0 ≤ 1 - η * lam := by linarith
  have hstep_bd : ∀ w s : ℝ, |s| ≤ 1 → |(1 - η * lam) * w - η * s| ≤ (1 - η * lam) * |w| + η := by
    intro w s hs
    calc |(1 - η * lam) * w - η * s|
        ≤ |(1 - η * lam) * w| + |η * s| := abs_sub _ _
      _ = (1 - η * lam) * |w| + η * |s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1m_nn, abs_of_pos hη]
      _ ≤ (1 - η * lam) * |w| + η * 1 := by nlinarith
      _ = (1 - η * lam) * |w| + η := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨fun i => by rw [abs_mul, abs_of_pos hη, abs_lionSign, mul_one], ?_⟩
    unfold vecL2 vecL2Sq
    have hsq : ∑ i : Fin d, (η * lionSign (u i)) ^ 2 = η ^ 2 * (d : ℝ) := by
      simp_rw [mul_pow, lionSign_sq, mul_one]
      simp [mul_comm]
    rw [hsq, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le]
  · intro g δ hδ
    have hsam := sam_linf_dual_perturbation hη.le g
    have heq : (fun i => η * lionSign (g i)) = fun i => if 0 ≤ g i then η else -η := by
      ext i; unfold lionSign; split_ifs <;> ring
    rw [heq]
    have hatt := hsam.2.2
    exact ⟨by rw [hatt]; exact hsam.1 δ hδ, hatt⟩
  · intro w s hs
    have hbd := hstep_bd w s hs
    have hinv_eq : (1 - η * lam) * (1 / lam) + η = 1 / lam := by
      field_simp [hlam.ne']; ring
    constructor
    · intro hw
      have := mul_le_mul_of_nonneg_left hw h1m_nn
      linarith
    · intro hw
      have h1 : 1 < lam * |w| := by
        have := (div_lt_iff₀ hlam).mp hw; linarith
      have hdiff : |(1 - η * lam) * w - η * s| ≤ |w| - η * (lam * |w| - 1) := by linarith
      nlinarith
  · intro w₀ s hs wseq k
    induction k with
    | zero => simp [wseq]
    | succ k ih =>
        have hbd := hstep_bd (wseq k) (s k) (hs k)
        have hinv_eq : (1 - η * lam) * (1 / lam) + η = 1 / lam := by
          field_simp [hlam.ne']; ring
        have hrec : |wseq (k + 1)| - 1 / lam ≤ (1 - η * lam) * (|wseq k| - 1 / lam) := by
          change |(1 - η * lam) * wseq k - η * s k| - 1 / lam ≤ _
          linarith
        have hmax : max 0 (|wseq (k + 1)| - 1 / lam) ≤
            (1 - η * lam) * max 0 (|wseq k| - 1 / lam) := by
          refine max_le (mul_nonneg h1m_nn (le_max_left _ _)) ?_
          exact le_trans hrec (mul_le_mul_of_nonneg_left (le_max_right _ _) h1m_nn)
        calc max 0 (|wseq (k + 1)| - 1 / lam)
            ≤ (1 - η * lam) * max 0 (|wseq k| - 1 / lam) := hmax
          _ ≤ (1 - η * lam) * ((1 - η * lam) ^ k * max 0 (|w₀| - 1 / lam)) :=
                mul_le_mul_of_nonneg_left ih h1m_nn
          _ = (1 - η * lam) ^ (k + 1) * max 0 (|w₀| - 1 / lam) := by rw [pow_succ']; ring
  · intro m₀ g hm₀ hg mseq k
    induction k with
    | zero => exact hm₀
    | succ k ih =>
        change |β₂ * mseq k + (1 - β₂) * g k| ≤ G
        calc |β₂ * mseq k + (1 - β₂) * g k|
            ≤ |β₂ * mseq k| + |(1 - β₂) * g k| := abs_add_le _ _
          _ = β₂ * |mseq k| + (1 - β₂) * |g k| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hβ0,
                  abs_of_nonneg (show 0 ≤ 1 - β₂ by linarith)]
          _ ≤ β₂ * G + (1 - β₂) * G := by nlinarith [hg k]
          _ = G := by ring

end LionOptimizer

/-! ### 2. `Nesterov` (`NAG`) vs. Heavy-Ball (`O06`) Sharp Jury/Schur EoS Separation -/

section NesterovEoS

/-- Characteristic polynomial of discrete Nesterov Accelerated Gradient (`NAG`) on a 1D quadratic
with effective step `s = η λ` and momentum `β`:
`x_{k+2} = (1 - s)(1 + β) x_{k+1} - β(1 - s) x_k`. -/
def nagCharPoly (β s z : ℝ) : ℝ :=
  z ^ 2 - (1 - s) * (1 + β) * z + β * (1 - s)

/-- Exact complex-root Schur stability bound for `NAG`: `‖z‖ < 1` for every complex root `z`! -/
theorem nag_eos_jury_exact {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s)
    (hs_hi : s < 2 * (1 + β) / (1 + 2 * β)) :
    (0 < nagCharPoly β s 1) ∧
    (0 < nagCharPoly β s (-1)) ∧
    (|β * (1 - s)| < 1) ∧
    (∀ z : ℂ, z ^ 2 - ((1 - s) * (1 + β) : ℝ) * z + (β * (1 - s) : ℝ) = 0 → ‖z‖ < 1) := by
  have hp1 : 0 < nagCharPoly β s 1 := by unfold nagCharPoly; linarith
  have h12β : 0 < 1 + 2 * β := by linarith
  have hlin : s * (1 + 2 * β) < 2 * (1 + β) := (lt_div_iff₀ h12β).mp hs_hi
  have hp_neg1 : 0 < nagCharPoly β s (-1) := by unfold nagCharPoly; linarith
  have hs_lt2 : s < 2 := by
    have : 2 * (1 + β) / (1 + 2 * β) < 2 := by rw [div_lt_iff₀ h12β]; linarith
    linarith
  have habs_a0 : |β * (1 - s)| < 1 := by
    rw [abs_mul, abs_of_pos hβ0]
    have h1s : |1 - s| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    nlinarith
  refine ⟨hp1, hp_neg1, habs_a0, ?_⟩
  intro z hz
  set a₁ : ℝ := -((1 - s) * (1 + β))
  set a₀ : ℝ := β * (1 - s)
  have hquad : z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
    push_cast [a₁, a₀] at *; linear_combination hz
  by_cases him : z.im = 0
  · -- Real root: `z = (r : ℂ)` with `p(1) > 0, p(-1) > 0`, and vertex `-a₁/2 ∈ (-1, 1)`.
    have hzr : z = (z.re : ℂ) := Complex.ext rfl him
    set r : ℝ := z.re
    have hr : nagCharPoly β s r = 0 := by
      have hre := congrArg Complex.re hquad
      rw [hzr] at hre
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.zero_re] at hre
      unfold nagCharPoly; dsimp only [a₁, a₀] at hre; linarith
    have hlt1 : r < 1 := by
      by_contra hge; push_neg at hge
      have ha1_lo : -(1 + a₀) < a₁ := by unfold nagCharPoly at hp_neg1; dsimp only [a₁, a₀]; linarith
      have ha0_lt1 : a₀ < 1 := (abs_lt.mp habs_a0).2
      have hderiv_pos : 0 < 2 * r + a₁ := by linarith
      have hdiff : nagCharPoly β s r - nagCharPoly β s 1 = (r - 1) * (r + 1 + a₁) := by
        unfold nagCharPoly; dsimp only [a₁, a₀]; ring
      have : 0 ≤ (r - 1) * (r + 1 + a₁) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hgt_neg1 : -1 < r := by
      by_contra hle; push_neg at hle
      have ha1_hi : a₁ < 1 + a₀ := by unfold nagCharPoly at hp1; dsimp only [a₁, a₀]; linarith
      have ha0_lt1 : a₀ < 1 := (abs_lt.mp habs_a0).2
      have hdiff : nagCharPoly β s r - nagCharPoly β s (-1) = (r + 1) * (r - 1 + a₁) := by
        unfold nagCharPoly; dsimp only [a₁, a₀]; ring
      have : 0 ≤ (r + 1) * (r - 1 + a₁) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    rw [hzr, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨hgt_neg1, hlt1⟩
  · -- Non-real root: conjugate pair gives `‖z‖² = a₀ = β(1 - s) < 1`.
    have him_eq : 2 * z.re + a₁ = 0 := by
      have hi := congrArg Complex.im hquad
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at hi
      have hmul : z.im * (2 * z.re + a₁) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left him
    have hre_eq : z.re ^ 2 - z.im ^ 2 + a₁ * z.re + a₀ = 0 := by
      have hr := congrArg Complex.re hquad
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero, zero_mul, Complex.zero_re] at hr
      linarith
    have hnorm_sq : ‖z‖ ^ 2 = a₀ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    have ha0_lt1 : a₀ < 1 := (abs_lt.mp habs_a0).2
    nlinarith [norm_nonneg z]

/-- **O11 Theorem 2b (`NAG` vs. Heavy-Ball `O06` Counterintuitive EoS Ordering, Period-2 Orbit & Instability)**:
For ALL `0 < β < 1`:
1. Exact identity `2 * (1 + β) / (1 + 2 * β) = 1 + 1 / (1 + 2 * β)`;
2. Sharp counterintuitive ordering: **`4 / 3 < 2(1 + β)/(1 + 2β) < 2 < 2(1 + β)`** (`NAG` decreases
   monotonically from `2` down to `4/3`, strictly tighter than both GD and Heavy-Ball `O06`!);
3. Exact limit `Tendsto (fun β => 2 * (1 + β) / (1 + 2 * β)) (nhds 1) (𝓝 (4 / 3))`;
4. Exact period-2 orbit `x_k = (-1)^k` at the boundary `s = 2(1 + β)/(1 + 2β)`;
5. Guaranteed real unstable root `r < -1` for every `s > 2(1 + β)/(1 + 2β)`! -/
theorem nag_eos_vs_heavyball_and_instability :
    (∀ β : ℝ, 0 < β → β < 1 →
      2 * (1 + β) / (1 + 2 * β) = 1 + 1 / (1 + 2 * β) ∧
      (4 / 3 : ℝ) < 2 * (1 + β) / (1 + 2 * β) ∧
      2 * (1 + β) / (1 + 2 * β) < 2 ∧
      (2 : ℝ) < 2 * (1 + β)) ∧
    Tendsto (fun β : ℝ => 2 * (1 + β) / (1 + 2 * β)) (𝓝 1) (𝓝 (4 / 3)) ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      let s_b := 2 * (1 + β) / (1 + 2 * β)
      let x : ℕ → ℝ := fun k => (-1 : ℝ) ^ k
      ∀ k : ℕ, x (k + 2) = (1 - s_b) * (1 + β) * x (k + 1) - β * (1 - s_b) * x k) ∧
    (∀ β s : ℝ, 0 < β → β < 1 → 2 * (1 + β) / (1 + 2 * β) < s →
      ∃ r : ℝ, r < -1 ∧ nagCharPoly β s r = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β hβ0 hβ1
    have h12β : 0 < 1 + 2 * β := by linarith
    refine ⟨by field_simp [h12β.ne']; ring, ?_, ?_, by linarith⟩
    · rw [lt_div_iff₀ h12β]; linarith
    · rw [div_lt_iff₀ h12β]; linarith
  · have hnum : Tendsto (fun β : ℝ => 2 * (1 + β)) (𝓝 1) (𝓝 (2 * (1 + 1))) :=
      (tendsto_const_nhds.add tendsto_id).const_mul 2
    have hden : Tendsto (fun β : ℝ => 1 + 2 * β) (𝓝 1) (𝓝 (1 + 2 * 1)) :=
      tendsto_const_nhds.add (tendsto_id.const_mul 2)
    have hdiv := hnum.div hden (by norm_num)
    norm_num at hdiv
    exact hdiv
  · intro β hβ0 hβ1 s_b x k
    have h12β : 0 < 1 + 2 * β := by linarith
    have hp_neg1 : nagCharPoly β s_b (-1) = 0 := by
      unfold nagCharPoly; dsimp only [s_b]; field_simp [h12β.ne']; ring
    have hrec : (-1 : ℝ) ^ 2 = (1 - s_b) * (1 + β) * (-1) - β * (1 - s_b) := by
      unfold nagCharPoly at hp_neg1; linarith
    dsimp only [x]
    calc (-1 : ℝ) ^ (k + 2)
        = (-1 : ℝ) ^ 2 * (-1 : ℝ) ^ k := by rw [pow_add]; ring
      _ = ((1 - s_b) * (1 + β) * (-1) - β * (1 - s_b)) * (-1 : ℝ) ^ k := by rw [hrec]
      _ = (1 - s_b) * (1 + β) * (-1 : ℝ) ^ (k + 1) - β * (1 - s_b) * (-1 : ℝ) ^ k := by
            rw [pow_succ]; ring
  · intro β s hβ0 hβ1 hs_gt
    have h12β : 0 < 1 + 2 * β := by linarith
    have hp_neg1 : nagCharPoly β s (-1) < 0 := by
      have hlin : 2 * (1 + β) < s * (1 + 2 * β) := (div_lt_iff₀ h12β).mp hs_gt
      unfold nagCharPoly; linarith
    set M : ℝ := -(2 + |(1 - s) * (1 + β)| + |β * (1 - s)|)
    have hM_lt : M < -1 := by
      dsimp only [M]
      linarith [abs_nonneg ((1 - s) * (1 + β)), abs_nonneg (β * (1 - s))]
    have hp_M : 0 < nagCharPoly β s M := by
      unfold nagCharPoly
      have hM_neg : M < 0 := by linarith
      have habs1 : (1 - s) * (1 + β) * M ≤ |(1 - s) * (1 + β)| * (-M) := by
        calc (1 - s) * (1 + β) * M
            ≤ |(1 - s) * (1 + β) * M| := le_abs_self _
          _ = |(1 - s) * (1 + β)| * |M| := abs_mul _ _
          _ = |(1 - s) * (1 + β)| * (-M) := by rw [abs_of_neg hM_neg]
      have habs2 : β * (1 - s) ≥ -|β * (1 - s)| := neg_abs_le _
      have h1_le : 1 ≤ -M := by linarith
      have hterm1 : -M - |(1 - s) * (1 + β)| ≥ 2 + |β * (1 - s)| := by
        dsimp only [M]; linarith
      have hM_sq : M ^ 2 - |(1 - s) * (1 + β)| * (-M) = (-M) * (-M - |(1 - s) * (1 + β)|) := by ring
      nlinarith [abs_nonneg (β * (1 - s))]
    have hcont : ContinuousOn (nagCharPoly β s) (Set.Icc M (-1)) := by
      unfold nagCharPoly; fun_prop
    rcases intermediate_value_Icc' hM_lt.le hcont ⟨hp_neg1.le, hp_M.le⟩ with ⟨r, hrmem, hr0⟩
    have hne : r ≠ -1 := fun heq => by rw [heq] at hr0; linarith
    exact ⟨r, lt_of_le_of_ne hrmem.2 hne, hr0⟩

end NesterovEoS

/-! ### 3. Hybrid `Muon + AdamW` Heterogeneous Layerwise Modular Budget (`O07 × M01`) -/

section HybridBudget

/-- **O11 Theorem 3 (Hybrid `Muon + AdamW` Depth-Independent Modular Lipschitz Budget)**:
For ANY `L` heterogeneous layers (e.g., `Muon` hidden blocks + `AdamW` embeddings/readouts) with
nonnegative effective step sizes `η : Fin L → ℝ` satisfying `∑ ℓ, η ℓ ≤ η_tot`:
1. `∏ ℓ, (1 + η ℓ) ≤ exp(∑ ℓ, η ℓ) ≤ exp(η_tot)`;
2. Relative compound output perturbation satisfies `∏ ℓ, (1 + η ℓ) - 1 ≤ exp(η_tot) - 1`,
   strictly independent of layer count `L`! -/
theorem hybrid_modular_lipschitz_budget {L : ℕ} (η : Fin L → ℝ) {η_tot : ℝ}
    (hnn : ∀ ℓ, 0 ≤ η ℓ) (hsum : ∑ ℓ : Fin L, η ℓ ≤ η_tot) :
    (∏ ℓ : Fin L, (1 + η ℓ)) ≤ Real.exp (∑ ℓ : Fin L, η ℓ) ∧
    (∏ ℓ : Fin L, (1 + η ℓ)) ≤ Real.exp η_tot ∧
    (∏ ℓ : Fin L, (1 + η ℓ)) - 1 ≤ Real.exp η_tot - 1 := by
  have h1 : (∏ ℓ : Fin L, (1 + η ℓ)) ≤ Real.exp (∑ ℓ : Fin L, η ℓ) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun ℓ _ => by linarith [hnn ℓ]) fun ℓ _ => ?_
    linarith [Real.add_one_le_exp (η ℓ)]
  have h2 : Real.exp (∑ ℓ : Fin L, η ℓ) ≤ Real.exp η_tot := Real.exp_le_exp.mpr hsum
  exact ⟨h1, le_trans h1 h2, by linarith⟩

end HybridBudget

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **O11 Concrete Witnesses**:
1. **`Lion` (`η = 1/10, lam = 1/10, d = 100`)**: `‖Δw‖₂ = 1`, absorbing box `|w| ≤ 10`, strict
   contraction from `w = 20` (`|(1 - 1/100) * 20 - 1/10 * s| < 20` for any `|s| ≤ 1`);
2. **`NAG` vs. Heavy-Ball at `β = 9/10`**: sharp `NAG` EoS limit `19/14` satisfying
   `4/3 < 19/14 < 2 < 19/5`, exact period-2 orbit at `s = 19/14`, AND unstable real root `r < -1`
   at `s = 3/2` (even though `3/2 < 2` is stable for both GD and Heavy-Ball `O06`!);
3. **Hybrid `Muon + AdamW` (`η = (1/2, 1/4, 1/4)`, sum `= 1`)**: `∏ (1 + η_ℓ) = 75/32 ≤ exp 1`! -/
theorem lion_nag_hybrid_o11_witness :
    (∀ u : Fin 100 → ℝ, vecL2 (fun i => (1 / 10 : ℝ) * lionSign (u i)) = 1) ∧
    (∀ s : ℝ, |s| ≤ 1 → |((1 - (1 / 10 : ℝ) * (1 / 10)) * 20 - (1 / 10) * s)| < 20) ∧
    ((4 / 3 : ℝ) < 2 * (1 + 9 / 10) / (1 + 2 * (9 / 10)) ∧
     (2 * (1 + 9 / 10) / (1 + 2 * (9 / 10)) : ℝ) = 19 / 14 ∧
     (19 / 14 : ℝ) < 2 ∧ (2 : ℝ) < 2 * (1 + 9 / 10) ∧
     (∃ r : ℝ, r < -1 ∧ nagCharPoly (9 / 10) (3 / 2) r = 0)) ∧
    (let η : Fin 3 → ℝ := fun i => match i with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4
     (∏ ℓ : Fin 3, (1 + η ℓ)) = 75 / 32 ∧ (75 / 32 : ℝ) ≤ Real.exp 1) := by
  have hlion := lion_trust_region_and_absorbing_box (d := 100) (η := 1 / 10) (lam := 1 / 10)
    (β₂ := 99 / 100) (G := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnag := nag_eos_vs_heavyball_and_instability
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    have h := (hlion.1 u).2
    rw [Nat.cast_ofNat, show Real.sqrt (100 : ℝ) = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    norm_num at h ⊢; exact h
  · intro s hs
    have h := (hlion.2.2.1 20 s hs).2 (by norm_num)
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 20)] using h
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exact hnag.2.2.2 (9 / 10) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
  · dsimp only
    let η : Fin 3 → ℝ := fun i => match i with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4
    have hprod : (∏ ℓ : Fin 3, (1 + η ℓ)) = 75 / 32 := by
      rw [Fin.prod_univ_three]; norm_num [η]
    have hsum : ∑ ℓ : Fin 3, η ℓ ≤ 1 := by
      rw [Fin.sum_univ_three]; norm_num [η]
    have hbd := (hybrid_modular_lipschitz_budget η (fun ℓ => by fin_cases ℓ <;> norm_num [η]) hsum).2.1
    rw [hprod] at hbd
    exact ⟨hprod, hbd⟩

end TheoryLab.NNSubRiemannian
