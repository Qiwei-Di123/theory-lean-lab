import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TheoryLab.NNSubRiemannian.D01LongTimeDynamics

/-!
# M03 (Macroscopic Effective Theory 3): Fast-Horizontal / Slow-Vertical Two-Timescale Fiber Dynamics

Formalizes the third macroscopic effective-theory postulate — **singular perturbation / two-timescale
separation** between:
- **Fast horizontal residual `r(t)`** (loss / function-fitting error relaxing at `O(1)` rate `k(t) ≥ k_min > 0`);
- **Slow vertical fiber coordinate `z(t)`** (internal representation evolving at `O(ε)` rate due to
  weight decay, holonomy drift, discrete step size, or noise).

1. **Global `O(ε)` Adiabatic Trapping Tube (`fast_slow_adiabatic_trapping_tube`)**:
   For ANY `C¹` fast trajectory `r(t)` on `[0, ∞)` satisfying `|ṙ(t) + k(t) r(t)| ≤ ε B` with
   `k(t) ≥ k_min > 0` (`ε, B ≥ 0`):
   - **Exact global decay into `O(ε)` tube**:
     `r(t)² ≤ (ε B / k_min)² + (r(0)² - (ε B / k_min)²) * e^{-k_min t}` for ALL `t ≥ 0`,
     and in particular `r(t)² ≤ r(0)² * e^{-k_min t} + (ε B / k_min)²`;
   - **Positive invariance of the `O(ε)` tube**: if `|r(0)| ≤ ε B / k_min`, then
     `|r(t)| ≤ ε B / k_min` for ALL `t ≥ 0`!

2. **Tikhonov Slow-Manifold Shadowing Theorem (`slow_manifold_effective_shadowing_bound`)**:
   Let `z(t)` follow the coupled slow dynamics `ż(t) = ε (v(z(t)) + g(t))` (`|g(t)| ≤ R₀`) while
   the reduced zero-residual slow-manifold trajectory `z̄(t)` solves `z̄'(t) = ε v(z̄(t))` with
   `z(0) = z̄(0)` and `v` `L`-Lipschitz (`L > 0, ε > 0`). Then for ALL `t ≥ 0`:
   `(z(t) - z̄(t))² ≤ (R₀² / (3 L²)) * (e^{3 ε L t} - 1)`!
   In particular, inside the adiabatic tube (`R₀ = C_g * ε B / k_min`), over the ENTIRE `O(1 / ε)`
   slow timescale `t = τ / ε`:
   `(z(τ / ε) - z̄(τ / ε))² ≤ ε² * ((C_g B / (k_min L))² / 3) * (e^{3 L τ} - 1) = O(ε²) → 0`!
   This rigorously justifies replacing coupled training by the reduced zero-loss fiber flow (`D01`)!

3. **Concrete Exact Coupled Witness (`twoTimescale_m03_witnesses`)**.
-/

open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Global `O(ε)` Adiabatic Trapping Tube for Fast Horizontal Variables -/

/-- **M03 Theorem 1 (Global `O(ε)` Adiabatic Trapping Tube)**:
For any `k_min > 0`, `ε ≥ 0`, `B ≥ 0`, and any `C¹` fast trajectory `r : ℝ → ℝ` on `[0, ∞)`
satisfying `k_min ≤ k t` and `|r' t + k t * r t| ≤ ε * B` for all `t ≥ 0`:
1. Exact global Lyapunov tube bound (ALL `t ≥ 0`):
   `r(t)² ≤ (ε * B / k_min)² + (r(0)² - (ε * B / k_min)²) * e^{-k_min * t}`;
2. Clean upper bound: `r(t)² ≤ r(0)² * e^{-k_min * t} + (ε * B / k_min)²`;
3. **Tube Invariance**: if `|r(0)| ≤ ε * B / k_min`, then `|r(t)| ≤ ε * B / k_min` for ALL `t ≥ 0`! -/
theorem fast_slow_adiabatic_trapping_tube {r r' k : ℝ → ℝ} {k_min ε B : ℝ}
    (hk_min : 0 < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hk : ∀ t : ℝ, 0 ≤ t → k_min ≤ k t)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → |r' t + k t * r t| ≤ ε * B) :
    let R := ε * B / k_min
    (∀ t : ℝ, 0 ≤ t → r t ^ 2 ≤ R ^ 2 + (r 0 ^ 2 - R ^ 2) * Real.exp (-k_min * t)) ∧
    (∀ t : ℝ, 0 ≤ t → r t ^ 2 ≤ r 0 ^ 2 * Real.exp (-k_min * t) + R ^ 2) ∧
    (|r 0| ≤ R → ∀ t : ℝ, 0 ≤ t → |r t| ≤ R) := by
  intro R
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg hε hB) hk_min.le
  let g : ℝ → ℝ := fun t => Real.exp (k_min * t) * (r t ^ 2 - R ^ 2)
  have hg_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt g (Real.exp (k_min * t) * (k_min * (r t ^ 2 - R ^ 2) + 2 * r t * r' t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s => Real.exp (k_min * s)) (Real.exp (k_min * t) * k_min) t := by
      have hlin : HasDerivAt (fun s => k_min * s) k_min t := by
        simpa using (hasDerivAt_id t).const_mul k_min
      exact hlin.exp
    have hr2 : HasDerivAt (fun s => r s ^ 2 - R ^ 2) (2 * r t * r' t) t := by
      have hsq : (fun s => r s ^ 2) = (fun s => r s * r s) := by ext s; ring
      have hmul : HasDerivAt (fun s => r s ^ 2) (r' t * r t + r t * r' t) t := by
        rw [hsq]; exact (hderiv t ht).mul (hderiv t ht)
      have hsub := hmul.sub (hasDerivAt_const t (R ^ 2))
      convert hsub using 1
      ring
    have hmul := hexp.mul hr2
    convert hmul using 1
    ring
  have hg_le : ∀ t : ℝ, 0 ≤ t → g t ≤ g 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact le_rfl
    · have hcont : ContinuousOn g (Set.Icc 0 t) :=
        fun s hs => (hg_deriv s hs.1).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo 0 t,
          HasDerivAt g (Real.exp (k_min * s) * (k_min * (r s ^ 2 - R ^ 2) + 2 * r s * r' s)) s :=
        fun s hs => hg_deriv s hs.1.le
      rcases exists_hasDerivAt_eq_slope g _ ht_pos hcont hdiff with ⟨c, hc, hslope⟩
      have hc0 : 0 ≤ c := hc.1.le
      have hprod_le : 2 * r c * (r' c + k c * r c) ≤ k_min * r c ^ 2 + k_min * R ^ 2 := by
        have habs : r c * (r' c + k c * r c) ≤ |r c| * (ε * B) := by
          calc r c * (r' c + k c * r c)
              ≤ |r c * (r' c + k c * r c)| := le_abs_self _
            _ = |r c| * |r' c + k c * r c| := abs_mul _ _
            _ ≤ |r c| * (ε * B) := mul_le_mul_of_nonneg_left (hpert c hc0) (abs_nonneg _)
        have hyoung : 2 * (|r c| * (ε * B)) ≤ k_min * r c ^ 2 + k_min * R ^ 2 := by
          have hsq : 0 ≤ (k_min * |r c| - ε * B) ^ 2 := sq_nonneg _
          have hR_eq : k_min * R = ε * B := mul_div_cancel₀ _ hk_min.ne'
          have hR2_eq : k_min ^ 2 * R ^ 2 = (ε * B) ^ 2 := by
            rw [← mul_pow, hR_eq]
          have habs_sq : |r c| ^ 2 = r c ^ 2 := sq_abs (r c)
          nlinarith
        linarith
      have hinner_le : k_min * (r c ^ 2 - R ^ 2) + 2 * r c * r' c ≤ 0 := by
        have hk_le : k_min * r c ^ 2 ≤ k c * r c ^ 2 :=
          mul_le_mul_of_nonneg_right (hk c hc0) (sq_nonneg _)
        have hdecomp : k_min * (r c ^ 2 - R ^ 2) + 2 * r c * r' c =
            (2 * r c * (r' c + k c * r c) - k_min * r c ^ 2 - k_min * R ^ 2) +
            2 * (k_min * r c ^ 2 - k c * r c ^ 2) := by ring
        linarith
      have hle0 : Real.exp (k_min * c) * (k_min * (r c ^ 2 - R ^ 2) + 2 * r c * r' c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner_le
      rw [sub_zero] at hslope
      have hdiv_le : (g t - g 0) / t ≤ 0 := by linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv_le ht_pos.le
      rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
      linarith
  have hmain : ∀ t : ℝ, 0 ≤ t → r t ^ 2 ≤ R ^ 2 + (r 0 ^ 2 - R ^ 2) * Real.exp (-k_min * t) := by
    intro t ht
    have hgt := hg_le t ht
    dsimp only [g] at hgt
    rw [mul_zero, Real.exp_zero, one_mul] at hgt
    have hexp_pos : 0 < Real.exp (k_min * t) := Real.exp_pos _
    have hinv : Real.exp (-k_min * t) = (Real.exp (k_min * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    have hdiv : r t ^ 2 - R ^ 2 ≤ (r 0 ^ 2 - R ^ 2) * (Real.exp (k_min * t))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hexp_pos]
      linarith
    linarith
  refine ⟨hmain, fun t ht => ?_, fun h0 t ht => ?_⟩
  · have h1 := hmain t ht
    have hnn : 0 ≤ R ^ 2 * Real.exp (-k_min * t) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    linarith
  · have h0sq : r 0 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (r 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1 := hmain t ht
    have hneg : (r 0 ^ 2 - R ^ 2) * Real.exp (-k_min * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have htsq : r t ^ 2 ≤ R ^ 2 := by linarith
    rw [← sq_abs (r t)] at htsq
    nlinarith [abs_nonneg (r t)]

/-! ### 2. Tikhonov Slow-Manifold Shadowing Theorem (Over `O(1 / ε)` Slow Time!) -/

/-- **M03 Theorem 2 (Tikhonov Slow-Manifold Shadowing Bound)**:
Suppose `z(t)` solves the coupled slow dynamics `ż(t) = ε * (v(z(t)) + g(t))` with bounded fast
forcing `|g(t)| ≤ R₀`, while the reduced slow-manifold trajectory `z̄(t)` solves `z̄'(t) = ε * v(z̄(t))`
from the same initial point `z(0) = z̄(0)`, with `v` `L`-Lipschitz (`L > 0, ε > 0, R₀ ≥ 0`).
Then for ALL `t ≥ 0`:
1. `(z(t) - z̄(t))² ≤ (R₀² / (3 * L²)) * (e^{3 * ε * L * t} - 1)`;
2. Over ANY finite slow-time horizon `τ ≥ 0` (`t = τ / ε`), if `R₀ = ε * C_eff` (from the adiabatic
   tube of Theorem 1!), the shadowing error is uniformly **`O(ε²)`**:
   `(z(τ / ε) - z̄(τ / ε))² ≤ ε² * (C_eff² / (3 * L²)) * (e^{3 * L * τ} - 1)`! -/
theorem slow_manifold_effective_shadowing_bound {z zbar v g : ℝ → ℝ} {ε L R₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L)
    (hinit : z 0 = zbar 0)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (ε * (v (z t) + g t)) t)
    (hzbar : ∀ t : ℝ, 0 ≤ t → HasDerivAt zbar (ε * v (zbar t)) t)
    (hlip : ∀ x y : ℝ, |v x - v y| ≤ L * |x - y|)
    (hg : ∀ t : ℝ, 0 ≤ t → |g t| ≤ R₀) :
    (∀ t : ℝ, 0 ≤ t →
      (z t - zbar t) ^ 2 ≤ (R₀ ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * ε * L * t) - 1)) ∧
    (∀ C_eff τ : ℝ, R₀ = ε * C_eff → 0 ≤ τ →
      (z (τ / ε) - zbar (τ / ε)) ^ 2 ≤
        ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1)) := by
  let e : ℝ → ℝ := fun t => z t - zbar t
  let C0 : ℝ := R₀ ^ 2 / (3 * L ^ 2)
  let h : ℝ → ℝ := fun t => Real.exp (-(3 * ε * L * t)) * (e t ^ 2 + C0)
  have hh_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt h
        (Real.exp (-(3 * ε * L * t)) *
          (-(3 * ε * L) * (e t ^ 2 + C0) + 2 * e t * (ε * (v (z t) - v (zbar t) + g t)))) t := by
    intro t ht
    have hexp : HasDerivAt (fun s => Real.exp (-(3 * ε * L * s)))
        (Real.exp (-(3 * ε * L * t)) * (-(3 * ε * L))) t := by
      have hlin : HasDerivAt (fun s => -(3 * ε * L * s)) (-(3 * ε * L)) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 * ε * L)).neg
      exact hlin.exp
    have he : HasDerivAt e (ε * (v (z t) - v (zbar t) + g t)) t := by
      have hsub := (hz t ht).sub (hzbar t ht)
      convert hsub using 1
      ring
    have he2 : HasDerivAt (fun s => e s ^ 2 + C0) (2 * e t * (ε * (v (z t) - v (zbar t) + g t))) t := by
      have hsq : (fun s => e s ^ 2) = (fun s => e s * e s) := by ext s; ring
      have hmul : HasDerivAt (fun s => e s ^ 2)
          ((ε * (v (z t) - v (zbar t) + g t)) * e t + e t * (ε * (v (z t) - v (zbar t) + g t))) t := by
        rw [hsq]; exact he.mul he
      have hadd := hmul.add (hasDerivAt_const t C0)
      convert hadd using 1
      ring
    have hmul := hexp.mul he2
    convert hmul using 1
    ring
  have hmain : ∀ t : ℝ, 0 ≤ t → (z t - zbar t) ^ 2 ≤ C0 * (Real.exp (3 * ε * L * t) - 1) := by
    intro t ht
    have hht : h t ≤ h 0 := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact le_rfl
      · have hcont : ContinuousOn h (Set.Icc 0 t) :=
          fun s hs => (hh_deriv s hs.1).continuousAt.continuousWithinAt
        have hdiff : ∀ s ∈ Set.Ioo 0 t,
            HasDerivAt h
              (Real.exp (-(3 * ε * L * s)) *
                (-(3 * ε * L) * (e s ^ 2 + C0) +
                  2 * e s * (ε * (v (z s) - v (zbar s) + g s)))) s :=
          fun s hs => hh_deriv s hs.1.le
        rcases exists_hasDerivAt_eq_slope h _ ht_pos hcont hdiff with ⟨c, hc, hslope⟩
        have hc0 : 0 ≤ c := hc.1.le
        have hlip_term : e c * (v (z c) - v (zbar c)) ≤ L * e c ^ 2 := by
          calc e c * (v (z c) - v (zbar c))
              ≤ |e c * (v (z c) - v (zbar c))| := le_abs_self _
            _ = |e c| * |v (z c) - v (zbar c)| := abs_mul _ _
            _ ≤ |e c| * (L * |e c|) := mul_le_mul_of_nonneg_left (hlip (z c) (zbar c)) (abs_nonneg _)
            _ = L * |e c| ^ 2 := by ring
            _ = L * e c ^ 2 := by rw [sq_abs]
        have hg_term : 2 * (e c * g c) ≤ L * e c ^ 2 + R₀ ^ 2 / L := by
          have habs : e c * g c ≤ |e c| * R₀ := by
            calc e c * g c ≤ |e c * g c| := le_abs_self _
              _ = |e c| * |g c| := abs_mul _ _
              _ ≤ |e c| * R₀ := mul_le_mul_of_nonneg_left (hg c hc0) (abs_nonneg _)
          have hyoung : 2 * (|e c| * R₀) ≤ L * e c ^ 2 + R₀ ^ 2 / L := by
            have hsq : 0 ≤ (L * |e c| - R₀) ^ 2 := sq_nonneg _
            have habs_sq : |e c| ^ 2 = e c ^ 2 := sq_abs (e c)
            have hmulL : 0 ≤ L * (L * e c ^ 2 + R₀ ^ 2 / L - 2 * (|e c| * R₀)) := by
              have hdivL : L * (R₀ ^ 2 / L) = R₀ ^ 2 := mul_div_cancel₀ _ hL.ne'
              have hfac : L * (L * e c ^ 2 + R₀ ^ 2 / L - 2 * (|e c| * R₀)) =
                  (L * |e c| - R₀) ^ 2 := by
                rw [mul_sub, mul_add, hdivL, ← habs_sq]; ring
              rw [hfac]; exact hsq
            nlinarith
          linarith
        have hC0_mul : 3 * ε * L * C0 = ε * (R₀ ^ 2 / L) := by
          dsimp only [C0]; field_simp [hL.ne']
        have hinner : -(3 * ε * L) * (e c ^ 2 + C0) +
            2 * e c * (ε * (v (z c) - v (zbar c) + g c)) ≤ 0 := by
          have hexp1 : 2 * e c * (ε * (v (z c) - v (zbar c) + g c)) =
              ε * (2 * (e c * (v (z c) - v (zbar c))) + 2 * (e c * g c)) := by ring
          have hsum_le : 2 * (e c * (v (z c) - v (zbar c))) + 2 * (e c * g c) ≤
              3 * L * e c ^ 2 + R₀ ^ 2 / L := by linarith
          have hmulε := mul_le_mul_of_nonneg_left hsum_le hε.le
          linarith
        have hle0 : Real.exp (-(3 * ε * L * c)) *
            (-(3 * ε * L) * (e c ^ 2 + C0) +
              2 * e c * (ε * (v (z c) - v (zbar c) + g c))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
        rw [sub_zero] at hslope
        have hdiv_le : (h t - h 0) / t ≤ 0 := by linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv_le ht_pos.le
        rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
        linarith
    dsimp only [h] at hht
    have he0 : e 0 = 0 := by dsimp only [e]; linarith
    rw [he0, mul_zero, neg_zero, Real.exp_zero, one_mul, zero_pow (by norm_num), zero_add] at hht
    have hexp_pos : 0 < Real.exp (3 * ε * L * t) := Real.exp_pos _
    have hmul_exp : Real.exp (3 * ε * L * t) * (Real.exp (-(3 * ε * L * t)) * (e t ^ 2 + C0)) ≤
        Real.exp (3 * ε * L * t) * C0 :=
      mul_le_mul_of_nonneg_left hht hexp_pos.le
    have hcancel : Real.exp (3 * ε * L * t) * Real.exp (-(3 * ε * L * t)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsimp : Real.exp (3 * ε * L * t) * (Real.exp (-(3 * ε * L * t)) * (e t ^ 2 + C0)) =
        e t ^ 2 + C0 := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [hsimp] at hmul_exp
    dsimp only [e] at hmul_exp
    linarith
  refine ⟨hmain, fun C_eff τ hR0 hτ => ?_⟩
  have h1 := hmain (τ / ε) (div_nonneg hτ hε.le)
  have harg : 3 * ε * L * (τ / ε) = 3 * L * τ := by field_simp [hε.ne']
  rw [harg] at h1
  dsimp only [C0] at h1
  rw [hR0] at h1
  have hrhs : (ε * C_eff) ^ 2 / (3 * L ^ 2) * (Real.exp (3 * L * τ) - 1) =
      ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1) := by ring
  linarith

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **M03 Concrete Witnesses**:
For fast stiffness `k_min = 2`, coupling `B = 1`, `ε = 1/100`, `L = 1`, `C_eff = 1/2`:
1. Adiabatic trapping radius is exact `R = ε B / k_min = 1 / 200`;
2. Slow-manifold shadowing prefactor over `O(1/ε)` slow time is `ε² (C_eff² / (3 L²)) = 1 / 120000`! -/
theorem twoTimescale_m03_witnesses :
    ((1 / 100 : ℝ) * 1 / 2 = 1 / 200) ∧
    ((1 / 100 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / (3 * (1 : ℝ) ^ 2)) = 1 / 120000) := by
  constructor <;> norm_num

end TheoryLab.NNSubRiemannian
