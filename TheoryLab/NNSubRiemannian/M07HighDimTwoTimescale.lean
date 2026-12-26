import TheoryLab.NNSubRiemannian.M03TwoTimescaleFiberDynamics

/-!
# M07 (`M03 × D01 × C01` | Upgrades `M-3 → ✅`): High-Dimensional Hilbert/Matrix Fast-Slow Singular Perturbation & Adiabatic Fiber Reduction

Upgrades **`M03`** (1D scalar two-timescale singular perturbation) to **arbitrary real inner product
spaces `E` and rectangular matrix manifolds**, directly bridging **`D01`** / **`C01`** imbalance
relaxation:

1. **Hilbert-Space `O(ε)` Adiabatic Trapping Tube (`hilbert_adiabatic_trapping_tube`)**:
   For ANY real inner product space `E` (covering arbitrary `ℝ^d` and matrix Frobenius spaces!),
   ANY `C¹` fast trajectory `r : ℝ → E` with time-varying strongly-contractive (possibly
   non-symmetric / nonlinear!) restoring field `F : ℝ → E → E` obeying `⟪r t, F t (r t)⟫ ≥ k_min ‖r t‖²`
   (`k_min > 0`) and perturbation `‖r' t + F t (r t)‖ ≤ ε B` (`ε, B ≥ 0`):
   - `‖r t‖² ≤ R² + (‖r 0‖² - R²) e^{-k_min t}` for ALL `t ≥ 0` (`R = ε B / k_min`);
   - `‖r t‖² ≤ ‖r 0‖² e^{-k_min t} + R²` for ALL `t ≥ 0`;
   - **Positive Invariance**: `‖r 0‖ ≤ R → ∀ t ≥ 0, ‖r t‖ ≤ R`.
2. **Hilbert-Space Tikhonov Slow-Manifold Shadowing (`hilbert_tikhonov_shadowing_bound`)**:
   For ANY real inner product space `E`, coupled slow dynamics `ż(t) = ε (v(z(t)) + g(t))`
   (`‖g(t)‖ ≤ R₀`) vs. reduced fiber flow `z̄'(t) = ε v(z̄(t))` (`v` `L`-Lipschitz, `z(0) = z̄(0)`):
   - `‖z t - z̄ t‖² ≤ (R₀² / (3 L²)) * (e^{3 ε L t} - 1)` for ALL `t ≥ 0`;
   - Over the FULL `O(1/ε)` slow horizon `t = τ / ε` with `R₀ = ε C_eff`:
     `‖z (τ / ε) - z̄ (τ / ε)‖² ≤ ε² * (C_eff² / (3 L²)) * (e^{3 L τ} - 1)` (`O(ε²)` uniformly!).
3. **Perturbed Matrix-Imbalance Adiabatic Tube & Non-Symmetric Coercivity
   (`matrix_imbalance_trapping_tube`, `perturbed_coercive_trapping_tube`)**:
   - Directly couples Theorem 1 to a matrix imbalance residual `C : ℝ → Matrix (Fin r) (Fin r) ℝ`
     with weight-decay relaxation `2 λ` and perturbation `‖Ċ + 2 λ C‖_F ≤ ε B` (arbitrary `r`,
     arbitrary perturbation from SGD noise or non-zero loss residual!): traps `‖C(t)‖_F` inside
     `R_C = ε B / (2 λ)` globally for all `t ≥ 0`!
   - Also proves robustness under operator perturbation `F(r) = F₀(r) + Δ(r)` (`‖Δ(r)‖ ≤ δ ‖r‖`,
     `δ < k_min`), shrinking effective stiffness to `k_min - δ > 0`.
4. **Concrete Non-Symmetric 2D Coupled Witness (`twoTimescale_highdim_m07_witness`)**:
   Uses the non-symmetric damped oscillator `K = [[2, -1], [1, 2]]` (complex eigenvalues `2 ± i`,
   exact coercivity `⟪r, K r⟫ = 2 ‖r‖²`), recovering exact `R = 1/200` and shadowing prefactor
   `1/120000` (matching `M03`).
-/

open scoped BigOperators Matrix
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert-Space `O(ε)` Adiabatic Trapping Tube -/

/-- **M07 Theorem 1 (High-Dimensional Hilbert-Space `O(ε)` Adiabatic Trapping Tube)**:
On ANY real inner product space `E`, if `r : ℝ → E` satisfies `HasDerivAt r (r' t) t`,
coercive restoring force `k_min * ‖r t‖² ≤ ⟪r t, F t (r t)⟫` (`k_min > 0`, allowing non-symmetric
and nonlinear `F`!), and perturbation `‖r' t + F t (r t)‖ ≤ ε * B` (`ε ≥ 0, B ≥ 0`), then for
`R = ε * B / k_min`:
1. `‖r t‖² ≤ R² + (‖r 0‖² - R²) * e^{-k_min * t}` for ALL `t ≥ 0`;
2. `‖r t‖² ≤ ‖r 0‖² * e^{-k_min * t} + R²` for ALL `t ≥ 0`;
3. Positive invariance: `‖r 0‖ ≤ R → ∀ t ≥ 0, ‖r t‖ ≤ R`. -/
theorem hilbert_adiabatic_trapping_tube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℝ → E} {F : ℝ → E → E} {k_min ε B : ℝ}
    (hk_min : 0 < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hcoerc : ∀ t : ℝ, 0 ≤ t → k_min * ‖r t‖ ^ 2 ≤ inner ℝ (r t) (F t (r t)))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖r' t + F t (r t)‖ ≤ ε * B) :
    let R := ε * B / k_min
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ R ^ 2 + (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-k_min * t)) ∧
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ ‖r 0‖ ^ 2 * Real.exp (-k_min * t) + R ^ 2) ∧
    (‖r 0‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ‖r t‖ ≤ R) := by
  intro R
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg hε hB) hk_min.le
  let g : ℝ → ℝ := fun t => Real.exp (k_min * t) * (‖r t‖ ^ 2 - R ^ 2)
  have hg_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt g
        (Real.exp (k_min * t) * (k_min * (‖r t‖ ^ 2 - R ^ 2) + 2 * inner ℝ (r t) (r' t))) t := by
    intro t ht
    have hexp : HasDerivAt (fun s => Real.exp (k_min * s)) (Real.exp (k_min * t) * k_min) t :=
      ((hasDerivAt_id t).const_mul k_min).exp.congr_deriv (by dsimp only [id_eq]; ring)
    have hnsq : HasDerivAt (fun s => ‖r s‖ ^ 2 - R ^ 2) (2 * inner ℝ (r t) (r' t)) t := by
      have hi := (hderiv t ht).inner ℝ (hderiv t ht)
      have hf : (fun s => @inner ℝ E _ (r s) (r s)) = (fun s => ‖r s‖ ^ 2) := by
        ext s; exact real_inner_self_eq_norm_sq _
      have hi' : HasDerivAt (fun s => ‖r s‖ ^ 2) (2 * inner ℝ (r t) (r' t)) t :=
        (hf ▸ hi).congr_deriv (by rw [real_inner_comm (r' t) (r t)]; ring)
      exact (hi'.sub (hasDerivAt_const t (R ^ 2))).congr_deriv (by ring)
    exact (hexp.mul hnsq).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hg_deriv t ht0).deriv]
      have hcs : inner ℝ (r t) (r' t + F t (r t)) ≤ ‖r t‖ * (ε * B) :=
        le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hpert t ht0) (norm_nonneg _))
      have hyoung : 2 * (‖r t‖ * (ε * B)) ≤ k_min * ‖r t‖ ^ 2 + k_min * R ^ 2 := by
        have hR_eq : k_min * R = ε * B := mul_div_cancel₀ _ hk_min.ne'
        have hR2 : k_min ^ 2 * R ^ 2 = (ε * B) ^ 2 := by rw [← mul_pow, hR_eq]
        nlinarith [sq_nonneg (k_min * ‖r t‖ - ε * B)]
      have hdecomp : inner ℝ (r t) (r' t) =
          inner ℝ (r t) (r' t + F t (r t)) - inner ℝ (r t) (F t (r t)) := by
        rw [inner_add_right]; ring
      have hinner : k_min * (‖r t‖ ^ 2 - R ^ 2) + 2 * inner ℝ (r t) (r' t) ≤ 0 := by
        linarith [hcoerc t ht0]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
  have hmain : ∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ R ^ 2 + (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-k_min * t) := by
    intro t ht
    have hgt := hanti Set.left_mem_Ici ht ht
    dsimp only [g] at hgt
    rw [mul_zero, Real.exp_zero, one_mul] at hgt
    have hinv : Real.exp (-k_min * t) = (Real.exp (k_min * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    have hdiv : ‖r t‖ ^ 2 - R ^ 2 ≤ (‖r 0‖ ^ 2 - R ^ 2) * (Real.exp (k_min * t))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
    linarith
  refine ⟨hmain, fun t ht => ?_, fun h0 t ht => ?_⟩
  · have hnn : 0 ≤ R ^ 2 * Real.exp (-k_min * t) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    linarith [hmain t ht]
  · have h0sq : ‖r 0‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hneg : (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-k_min * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have htsq : ‖r t‖ ^ 2 ≤ R ^ 2 := by linarith [hmain t ht]
    nlinarith [norm_nonneg (r t)]

/-! ### 2. Hilbert-Space Tikhonov Slow-Manifold Shadowing (Over `O(1/ε)` Slow Time!) -/

/-- **M07 Theorem 2 (High-Dimensional Tikhonov Slow-Manifold Shadowing Bound)**:
On ANY real inner product space `E`, if `z(t)` solves `ż = ε • (v(z) + g(t))` (`‖g(t)‖ ≤ R₀`)
and the reduced zero-residual flow `z̄(t)` solves `z̄' = ε • v(z̄)` with `z(0) = z̄(0)` and `v`
`L`-Lipschitz (`ε > 0, L > 0`), then for ALL `t ≥ 0`:
1. `‖z t - z̄ t‖² ≤ (R₀² / (3 * L²)) * (e^{3 * ε * L * t} - 1)`;
2. Over ANY slow-time horizon `τ ≥ 0` (`t = τ / ε`) with `R₀ = ε * C_eff`:
   `‖z (τ / ε) - z̄ (τ / ε)‖² ≤ ε² * (C_eff² / (3 * L²)) * (e^{3 * L * τ} - 1)`! -/
theorem hilbert_tikhonov_shadowing_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z zbar g : ℝ → E} {v : E → E} {ε L R₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L)
    (hinit : z 0 = zbar 0)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (ε • (v (z t) + g t)) t)
    (hzbar : ∀ t : ℝ, 0 ≤ t → HasDerivAt zbar (ε • v (zbar t)) t)
    (hlip : ∀ x y : E, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ R₀) :
    (∀ t : ℝ, 0 ≤ t →
      ‖z t - zbar t‖ ^ 2 ≤ (R₀ ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * ε * L * t) - 1)) ∧
    (∀ C_eff τ : ℝ, R₀ = ε * C_eff → 0 ≤ τ →
      ‖z (τ / ε) - zbar (τ / ε)‖ ^ 2 ≤
        ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1)) := by
  let e : ℝ → E := fun t => z t - zbar t
  let C0 : ℝ := R₀ ^ 2 / (3 * L ^ 2)
  let h : ℝ → ℝ := fun t => Real.exp (-(3 * ε * L * t)) * (‖e t‖ ^ 2 + C0)
  have hh_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt h
        (Real.exp (-(3 * ε * L * t)) *
          (-(3 * ε * L) * (‖e t‖ ^ 2 + C0) +
            2 * inner ℝ (e t) (ε • (v (z t) - v (zbar t) + g t)))) t := by
    intro t ht
    have hexp : HasDerivAt (fun s => Real.exp (-(3 * ε * L * s)))
        (Real.exp (-(3 * ε * L * t)) * (-(3 * ε * L))) t := by
      have hlin : HasDerivAt (fun s => -(3 * ε * L * s)) (-(3 * ε * L)) t :=
        ((hasDerivAt_id t).const_mul (3 * ε * L)).neg.congr_deriv (by ring)
      exact hlin.exp
    have he : HasDerivAt e (ε • (v (z t) - v (zbar t) + g t)) t := by
      refine ((hz t ht).sub (hzbar t ht)).congr_deriv ?_
      rw [← smul_sub]
      congr 1; abel
    have he2 : HasDerivAt (fun s => ‖e s‖ ^ 2 + C0)
        (2 * inner ℝ (e t) (ε • (v (z t) - v (zbar t) + g t))) t := by
      have hi := he.inner ℝ he
      have hf : (fun s => @inner ℝ E _ (e s) (e s)) = (fun s => ‖e s‖ ^ 2) := by
        ext s; exact real_inner_self_eq_norm_sq _
      have hi' : HasDerivAt (fun s => ‖e s‖ ^ 2)
          (2 * inner ℝ (e t) (ε • (v (z t) - v (zbar t) + g t))) t :=
        (hf ▸ hi).congr_deriv (by rw [real_inner_comm (ε • _) (e t)]; ring)
      exact hi'.add_const C0
    exact (hexp.mul he2).congr_deriv (by ring)
  have hanti : AntitoneOn h (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hh_deriv t ht0).deriv]
      have hlip_term : inner ℝ (e t) (v (z t) - v (zbar t)) ≤ L * ‖e t‖ ^ 2 := by
        calc inner ℝ (e t) (v (z t) - v (zbar t))
            ≤ ‖e t‖ * ‖v (z t) - v (zbar t)‖ := real_inner_le_norm _ _
          _ ≤ ‖e t‖ * (L * ‖e t‖) := mul_le_mul_of_nonneg_left (hlip (z t) (zbar t)) (norm_nonneg _)
          _ = L * ‖e t‖ ^ 2 := by ring
      have hg_term : 2 * inner ℝ (e t) (g t) ≤ L * ‖e t‖ ^ 2 + R₀ ^ 2 / L := by
        have hcs : inner ℝ (e t) (g t) ≤ ‖e t‖ * R₀ :=
          le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hg t ht0) (norm_nonneg _))
        have hfac : L * (L * ‖e t‖ ^ 2 + R₀ ^ 2 / L - 2 * (‖e t‖ * R₀)) =
            (L * ‖e t‖ - R₀) ^ 2 := by
          field_simp [hL.ne']; ring
        have hnn : 0 ≤ L * ‖e t‖ ^ 2 + R₀ ^ 2 / L - 2 * (‖e t‖ * R₀) :=
          nonneg_of_mul_nonneg_right (by rw [hfac]; exact sq_nonneg _) hL
        linarith
      have hC0_mul : 3 * ε * L * C0 = ε * (R₀ ^ 2 / L) := by
        dsimp only [C0]; field_simp [hL.ne']
      have hinner : -(3 * ε * L) * (‖e t‖ ^ 2 + C0) +
          2 * inner ℝ (e t) (ε • (v (z t) - v (zbar t) + g t)) ≤ 0 := by
        rw [inner_smul_right, inner_add_right]
        have hsum_le : 2 * inner ℝ (e t) (v (z t) - v (zbar t)) + 2 * inner ℝ (e t) (g t) ≤
            3 * L * ‖e t‖ ^ 2 + R₀ ^ 2 / L := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_le hε.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
  have hmain : ∀ t : ℝ, 0 ≤ t → ‖z t - zbar t‖ ^ 2 ≤ C0 * (Real.exp (3 * ε * L * t) - 1) := by
    intro t ht
    have hgt := hanti Set.left_mem_Ici ht ht
    dsimp only [h] at hgt
    have he0 : e 0 = 0 := by dsimp only [e]; rw [hinit, sub_self]
    rw [he0, norm_zero, zero_pow (by norm_num), zero_add, mul_zero, neg_zero, Real.exp_zero,
      one_mul] at hgt
    have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (3 * ε * L * t)).le
    have hcancel : Real.exp (3 * ε * L * t) * Real.exp (-(3 * ε * L * t)) = 1 := by
      rw [← Real.exp_add]; simp
    have hlin : Real.exp (3 * ε * L * t) * (Real.exp (-(3 * ε * L * t)) * (‖e t‖ ^ 2 + C0)) =
        ‖e t‖ ^ 2 + C0 := by rw [← mul_assoc, hcancel, one_mul]
    rw [hlin] at hmul
    dsimp only [e] at hmul
    linarith
  refine ⟨hmain, fun C_eff τ hR0 hτ => ?_⟩
  have h1 := hmain (τ / ε) (div_nonneg hτ hε.le)
  have harg : 3 * ε * L * (τ / ε) = 3 * L * τ := by field_simp [hε.ne']
  rw [harg] at h1
  dsimp only [C0] at h1
  rw [hR0] at h1
  linarith [show (ε * C_eff) ^ 2 / (3 * L ^ 2) * (Real.exp (3 * L * τ) - 1) =
    ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1) by ring]

/-! ### 3. Perturbed Coercivity & Matrix-Imbalance Adiabatic Trapping Tube (`D01 × C01`) -/

/-- **M07 Corollary 3a (Robustness Under Operator Perturbation)**:
If `F₀` has coercivity `k_min > 0` and `‖Δ t (r t)‖ ≤ δ * ‖r t‖` with `δ < k_min`, then
`F t = F₀ t + Δ t` retains coercivity `k_min - δ > 0`, trapping `‖r t‖` in `ε B / (k_min - δ)`. -/
theorem perturbed_coercive_trapping_tube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℝ → E} {F₀ Δ : ℝ → E → E} {k_min δ ε B : ℝ}
    (hδ : δ < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hcoerc : ∀ t : ℝ, 0 ≤ t → k_min * ‖r t‖ ^ 2 ≤ inner ℝ (r t) (F₀ t (r t)))
    (hΔ : ∀ t : ℝ, 0 ≤ t → ‖Δ t (r t)‖ ≤ δ * ‖r t‖)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖r' t + (F₀ t (r t) + Δ t (r t))‖ ≤ ε * B) :
    let R := ε * B / (k_min - δ)
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ R ^ 2 + (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-(k_min - δ) * t)) ∧
    (‖r 0‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ‖r t‖ ≤ R) := by
  have hcoerc' : ∀ t : ℝ, 0 ≤ t →
      (k_min - δ) * ‖r t‖ ^ 2 ≤ inner ℝ (r t) (F₀ t (r t) + Δ t (r t)) := fun t ht => by
    rw [inner_add_right]
    have h1 : -(δ * ‖r t‖ ^ 2) ≤ inner ℝ (r t) (Δ t (r t)) := by
      have hcs : inner ℝ (r t) (-(Δ t (r t))) ≤ ‖r t‖ * ‖-(Δ t (r t))‖ := real_inner_le_norm _ _
      rw [inner_neg_right, norm_neg] at hcs
      have hm := mul_le_mul_of_nonneg_left (hΔ t ht) (norm_nonneg (r t))
      linarith
    linarith [hcoerc t ht]
  have h := hilbert_adiabatic_trapping_tube (F := fun t x => F₀ t x + Δ t x)
    (by linarith) hε hB hcoerc' hderiv hpert
  exact ⟨h.1, h.2.2⟩

/-- **M07 Corollary 3b (`D01 × C01` Matrix Imbalance Adiabatic Trapping Tube)**:
For ANY finite hidden width `r`, ANY imbalance trajectory `C : ℝ → EuclideanSpace ℝ (Fin r × Fin r)`
(vectorized Frobenius space of `r × r` matrices!) relaxing under weight decay `2 * lam > 0` with
perturbation `‖Ċ + 2 lam C‖_F ≤ ε B` (e.g., from mini-batch noise `E02` or differential LR `E04`),
`‖C(t)‖_F` decays exponentially into and remains trapped inside `R_C = ε B / (2 * lam)`! -/
theorem matrix_imbalance_trapping_tube {r : ℕ}
    {C C' : ℝ → EuclideanSpace ℝ (Fin r × Fin r)} {lam ε B : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt C (C' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖C' t + (2 * lam) • C t‖ ≤ ε * B) :
    let R_C := ε * B / (2 * lam)
    (∀ t : ℝ, 0 ≤ t → ‖C t‖ ^ 2 ≤ R_C ^ 2 + (‖C 0‖ ^ 2 - R_C ^ 2) * Real.exp (-(2 * lam) * t)) ∧
    (‖C 0‖ ≤ R_C → ∀ t : ℝ, 0 ≤ t → ‖C t‖ ≤ R_C) := by
  have hcoerc : ∀ t : ℝ, 0 ≤ t →
      (2 * lam) * ‖C t‖ ^ 2 ≤ inner ℝ (C t) ((2 * lam) • C t) := fun t _ => by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have h := hilbert_adiabatic_trapping_tube (F := fun _ M => (2 * lam) • M)
    (by linarith) hε hB hcoerc hderiv hpert
  exact ⟨h.1, h.2.2⟩

/-! ### 4. Concrete Non-Symmetric 2D Coupled Witness -/

/-- **M07 Concrete Witness (Non-Symmetric `2D` Damped Oscillator `K = [[2, -1], [1, 2]]`)**:
`K` is non-symmetric (eigenvalues `2 ± i`, skew rotation coupling!) yet strictly coercive
`⟪r, K r⟫ = 2 ‖r‖²` for every `r ∈ ℝ²`; at `ε = 1/100, B = 1, L = 1, C_eff = 1/2`, the exact
trapping ball radius is `R = 1/200` and the `O(ε²)` slow-manifold shadowing prefactor is `1/120000`
(matching `M03.twoTimescale_m03_witnesses` in higher dimension!). -/
theorem twoTimescale_highdim_m07_witness :
    (let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
      WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![2 * v 0 - v 1, v 0 + 2 * v 1]
     ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v (K v) = 2 * ‖v‖ ^ 2) ∧
    ((1 / 100 : ℝ) * 1 / 2 = 1 / 200) ∧
    ((1 / 100 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / (3 * (1 : ℝ) ^ 2)) = 1 / 120000) := by
  refine ⟨fun v => ?_, twoTimescale_m03_witnesses.1, twoTimescale_m03_witnesses.2⟩
  rw [PiLp.inner_apply, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  change (2 * v 0 - v 1) * v 0 + (v 0 + 2 * v 1) * v 1 = 2 * (v 0 ^ 2 + v 1 ^ 2)
  ring

end TheoryLab.NNSubRiemannian
