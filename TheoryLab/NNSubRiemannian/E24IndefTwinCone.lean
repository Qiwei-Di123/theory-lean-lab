import TheoryLab.NNSubRiemannian.E22ArcsinhCurvatureAndScalarLimit

/-!
# E24: Twin Indefinite `Sym(2)` Warped Cone, Universal `-1/3` Anti-Scalar Duality,
# `L = 3` Real Matrix Pullback & Infinite-Depth `cothScaled` Boundary-Layer Soliton

Discovers the exact indefinite twin of E20/E21/E22's `SPD(2)` balanced metric cone:

1. **Twin Warped-Cone Algebra, Product Identity & Real Odd-Depth Matrix Pullback**:
   - Define `indefConeWarpSq m φ := (2 / L) * (cos^L φ + sin^L φ)^2 / deepK22 m (cos φ) (sin φ)`
     (`L = m + 1`) and `indefConeWarp m φ := √(indefConeWarpSq m φ)`.
   - Prove `indefConeWarpSq_eq_cos_two_mul`:
     `f_L^-(φ)² = (2 / L) cos(2φ) (cos^L φ + sin^L φ) / (cos^L φ - sin^L φ)`.
   - Prove the **universal twin product identity**:
     `coneWarp m φ * indefConeWarp m φ = (2 / L) cos(2φ)` (`φ ∈ (0, π/4)`).
   - Prove **odd-depth reflection duality**: for every odd `L = 2k + 1` (`Even m`),
     `indefConeWarpSq m φ = coneWarpSq m (-φ)`, and prove the **real indefinite matrix pullback**
     for `P(r, φ, θ) = R(θ) diag((r cos φ)^L, (-r sin φ)^L) R(θ)ᵀ` under
     `E19.balancedMetricOp m (R θ) ![r cos φ, -r sin φ]`.

2. **Exact Closed Forms (`L = 1, 2, 3, 4`) & Curvature Sign-Flip Thresholds**:
   - `L = 1`: `f₁^-(φ) = 2 sin(π/4 + φ)`, `K_link ≡ 1`, `K_cone ≡ 0`.
   - `L = 2`: `f₂^-(φ) ≡ 1`, `K_link ≡ 0`, **`K_cone = -1/(2r²) = -(1/3) K_cone^+` identically**.
   - `L = 3` (`t = sin(2φ)`): `f₃^-(φ)² = (2/3)(1+t)(2-t)/(2+t)`,
     **`K_link = (32 - 48t + t⁴)/(4 - t²)²`**, `StrictAntiOn` on `[0, 1)`,
     `2 → -5/3`, with exact sign-flip brackets `t₁ ∈ (1/3, 2/5)` (`K_cone = 0`) and
     `t₀ ∈ (3/5, 7/10)` (`K_link = 0`).
   - `L = 4` (`t = sin(2φ)`): `f₄^-(φ)² = (2 - t²)/4`,
     **`K_link = 4(2 - 4t² + t⁴)/(2 - t²)²`**, `StrictAntiOn` on `[0, 1]`,
     `2 → -4`, with exact closed-form zeros `t² = 2 - 2√6/3` (`K_cone = 0`) and
     `t² = 2 - √2` (`K_link = 0`).

3. **First-Principles 3D Riemann Tensor, Universal `-1/3` Anti-Scalar Duality & Sign Flip**:
   - Exact 3D Riemann tensor of `coneMetric L (indefConeWarp m)` via `E21.cone_riemann_and_sectional_exact`.
   - **Rank-1 boundary saturation** (`L ≥ 3`): `K_link^-(L, 0⁺) = 2`.
   - **Universal anti-scalar limit** (ALL `L = m + 1 ≥ 1`):
     `K_link^-(L, (π/4)⁻) = (4 - L²) / 3 = 1 - (L² - 1) / 3`.
   - **Universal `-1/3` duality** (ALL `L ≥ 2`):
     `(K_link^-(L, (π/4)⁻) - 1) / (K_link^+(L, (π/4)⁻) - 1) = -1/3`.
   - **Universal finite-depth sign flip** (ALL `L ≥ 3`): `∃ φ* ∈ (0, π/4)` where `K_cone^- = 0`!

4. **Infinite-Depth `cothScaled` Boundary-Layer Soliton & Exact Sign-Flip Threshold**:
   - Outer limit (`0 < φ < π/4`): `(L/2) f_L^-(φ)² → cos(2φ)` and `K_link^-(L, φ) → 1 + sec²(2φ)`.
   - Boundary layer `φ_L(s) = π/4 - s/L` (`s > 0`):
     - `(L²/4) f_L^+(φ_L(s))² → s tanh s = s² / cothScaled s`,
     - `(L²/4) f_L^-(φ_L(s))² → cothScaled s = s / tanh s`,
     - `K_link^±(L, φ_L(s)) / L² → solitonK± s`,
     - Exact sum identity `solitonKPlus s + solitonKMinus s = 1/(2s²) - 2/sinh²(2s) > 0`,
     - Origin limits `solitonKPlus → 1`, `solitonKMinus → -1/3`,
     - Large-`s` spikes `s² solitonKPlus → 1/4`, `s² solitonKMinus → 1/4`,
     - Sign-flip threshold `∃ s* ∈ (9/5, 2), solitonKMinus s* = 0` (`|a|/|b| = e^{2s*} ∈ (36.6, 54.6)`!).

5. **Exact Anti-Scalar Witness Table (`L = 1, 2, 3, 4, 5, 6`)**.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

private lemma e24_hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  rw [show Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 from funext Real.sinh_eq, Real.cosh_eq]
  exact (((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)).div_const 2).congr_deriv (by ring)

private lemma e24_hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  rw [show Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 from funext Real.cosh_eq, Real.sinh_eq]
  exact (((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)).div_const 2).congr_deriv (by ring)

private lemma e24_linkCurv_sqrt {h h' : ℝ → ℝ} {φ h'' : ℝ}
    (hh_pos : 0 < h φ)
    (hd1 : ∀ᶠ x in nhds φ, HasDerivAt h (h' x) x ∧ 0 < h x)
    (hd2 : HasDerivAt h' h'' φ) :
    linkCurv (fun x => Real.sqrt (h x)) φ = (h' φ ^ 2 - 2 * h φ * h'') / (4 * h φ ^ 2) := by
  have hdev : deriv h =ᶠ[nhds φ] h' := hd1.mono fun x hx => hx.1.deriv
  exact linkCurv_sqrt_eq hh_pos
    (hd1.mono fun x hx => ⟨hx.1.deriv ▸ hx.1, hx.2⟩)
    hd1.self_of_nhds.1.deriv
    (hd2.congr_of_eventuallyEq hdev)

/-! ### 1. Twin Warped-Cone Algebra, Product Identity & Odd-Depth Real Matrix Pullback -/

/-- Squared warping function of the indefinite `Sym(2)` balanced metric cone (`L = m + 1`):
`f_L^-(φ)² = (2 / L) (cos^L φ + sin^L φ)² / deepK22 m (cos φ) (sin φ)`. -/
noncomputable def indefConeWarpSq (m : ℕ) (φ : ℝ) : ℝ :=
  (2 / ((m + 1 : ℕ) : ℝ)) * (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) ^ 2 /
    deepK22 m (Real.cos φ) (Real.sin φ)

/-- Link warping function `f_L^-(φ) = √(indefConeWarpSq m φ)`. -/
noncomputable def indefConeWarp (m : ℕ) (φ : ℝ) : ℝ :=
  Real.sqrt (indefConeWarpSq m φ)

/-- Simplified algebraic form via `E13.deep_k22_geom_mul`:
`f_L^-(φ)² = (2 / L) cos(2φ) (cos^L φ + sin^L φ) / (cos^L φ - sin^L φ)`. -/
theorem indefConeWarpSq_eq_cos_two_mul (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    indefConeWarpSq m φ =
      (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ) *
        (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) /
        (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) := by
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hlt : Real.sin φ < Real.cos φ := by
    have htan : Real.tan φ < 1 := by
      have := Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφpi
      simpa [Real.tan_pi_div_four] using this
    rw [Real.tan_eq_sin_div_cos, div_lt_one hc_pos] at htan; exact htan
  have hdiff_pos : 0 < Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hlt (le_of_lt hs_pos) (by omega))
  have hk_pos : 0 < deepK22 m (Real.cos φ) (Real.sin φ) := deepK22_pos m hc_pos hs_pos
  have hgeom := deep_k22_geom_mul m (Real.cos φ) (Real.sin φ)
  have hpow2 : Real.cos φ ^ (2 * (m + 1)) - Real.sin φ ^ (2 * (m + 1)) =
      (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) *
        (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) := by
    rw [show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, pow_mul]; ring
  rw [← Real.cos_two_mul' φ, hpow2] at hgeom
  unfold indefConeWarpSq
  rw [div_eq_div_iff (ne_of_gt hk_pos) (ne_of_gt hdiff_pos)]
  calc 2 / ((m + 1 : ℕ) : ℝ) * (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) ^ 2 *
          (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1))
      = 2 / ((m + 1 : ℕ) : ℝ) * (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) *
          ((Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) *
            (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1))) := by ring
    _ = 2 / ((m + 1 : ℕ) : ℝ) * (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) *
          (Real.cos (2 * φ) * deepK22 m (Real.cos φ) (Real.sin φ)) := by rw [← hgeom]
    _ = 2 / ((m + 1 : ℕ) : ℝ) * Real.cos (2 * φ) *
          (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) *
          deepK22 m (Real.cos φ) (Real.sin φ) := by ring

lemma indefConeWarpSq_pos (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    0 < indefConeWarpSq m φ := by
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  unfold indefConeWarpSq
  exact div_pos (mul_pos (by positivity) (sq_pos_of_pos (by positivity))) (deepK22_pos m hc_pos hs_pos)

/-- **Universal Twin Product Identity**: for every depth `L = m + 1 ≥ 1` and `φ ∈ (0, π/4)`,
`f_L^+(φ) * f_L^-(φ) = (2 / L) * cos(2φ)`. -/
theorem indefCone_twin_product_identity (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarp m φ * indefConeWarp m φ = (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ) := by
  have hcos2_pos : 0 < Real.cos (2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hlt : Real.sin φ < Real.cos φ := by
    have htan : Real.tan φ < 1 := by
      have := Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφpi
      simpa [Real.tan_pi_div_four] using this
    rw [Real.tan_eq_sin_div_cos, div_lt_one hc_pos] at htan; exact htan
  have hsum_ne : Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) ≠ 0 := ne_of_gt (by positivity)
  have hdiff_ne : Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀ hlt (le_of_lt hs_pos) (by omega)))
  have hsq : coneWarpSq m φ * indefConeWarpSq m φ =
      ((2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ)) ^ 2 := by
    rw [coneWarpSq_eq_cos_two_mul m hφ0 hφpi, indefConeWarpSq_eq_cos_two_mul m hφ0 hφpi]
    field_simp [hsum_ne, hdiff_ne]
  unfold coneWarp indefConeWarp
  rw [← Real.sqrt_mul (le_of_lt (coneWarpSq_pos m hφ0 hφpi)), hsq,
    Real.sqrt_sq (by positivity)]

/-- **Odd-Depth Reflection Duality**: for every odd depth `L = m + 1` (`Even m`),
`indefConeWarpSq m φ = coneWarpSq m (-φ)` identically for all `φ ∈ ℝ`. -/
theorem indefCone_odd_reflection_duality {m : ℕ} (hm : Even m) (φ : ℝ) :
    indefConeWarpSq m φ = coneWarpSq m (-φ) := by
  have hodd : Odd (m + 1) := hm.add_one
  have hK : deepK22 m (Real.cos φ) (-Real.sin φ) = deepK22 m (Real.cos φ) (Real.sin φ) := by
    unfold deepK22
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow, Even.neg_one_pow (even_two_mul _), one_mul]
  unfold indefConeWarpSq coneWarpSq
  rw [Real.cos_neg, Real.sin_neg, hK, hodd.neg_pow, sub_neg_eq_add]

set_option maxHeartbeats 800000 in
/-- **Real Odd-Depth Indefinite Matrix Pullback**: for every odd `L = m + 1` (`Even m`),
the pullback of `E19.balancedMetricOp m (R θ) ![r cos φ, -r sin φ]` along the indefinite
matrix cone `P(r, φ, θ) = R(θ) diag((r cos φ)^L, (-r sin φ)^L) R(θ)ᵀ` is the exact
orthogonal warped metric cone `L (dr² + r² (dφ² + indefConeWarpSq m φ · dθ²))`. -/
theorem indefCone_real_matrix_pullback {m : ℕ} (hm : Even m) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L := m + 1
    let g := fun i : Fin 2 => if i = 0 then r * Real.cos φ else -(r * Real.sin φ)
    let dR := rot2Mat θ * Matrix.of ![![(L : ℝ) * r ^ m * Real.cos φ ^ L, 0],
                                       ![0, -((L : ℝ) * r ^ m * Real.sin φ ^ L)]] * (rot2Mat θ)ᵀ
    let dΦ := rot2Mat θ * Matrix.of ![![-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ, 0],
                                       ![0, -((L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ)]] * (rot2Mat θ)ᵀ
    let dΘ := rot2Mat θ * Matrix.of ![![0, r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L)],
                                       ![r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L), 0]] * (rot2Mat θ)ᵀ
    let P := fun (r' φ' θ' : ℝ) =>
      rot2Mat θ' * Matrix.of ![![(r' * Real.cos φ') ^ L, 0], ![0, (-(r' * Real.sin φ')) ^ L]] * (rot2Mat θ')ᵀ
    (∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r) ∧
    (∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ) ∧
    (∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dR) = (L : ℝ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΦ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΦ) = (L : ℝ) * r ^ 2 ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΘ (balancedMetricOp m (rot2Mat θ) g dΘ) = (L : ℝ) * r ^ 2 * indefConeWarpSq m φ := by
  intro L g dR dΦ dΘ P
  have hodd : Odd L := hm.add_one
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  rcases rot2Mat_orth θ with ⟨hQ1, hQ2⟩
  have hP_expand : ∀ r' φ' θ' i j, P r' φ' θ' i j =
      (r' * Real.cos φ') ^ L * (rot2Mat θ' i 0 * rot2Mat θ' j 0) -
      (r' * Real.sin φ') ^ L * (rot2Mat θ' i 1 * rot2Mat θ' j 1) := by
    intro r' φ' θ' i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add, hodd.neg_pow]
    ring
  have hd_r : ∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r := fun i j => by
    have h1 : HasDerivAt (fun x => (x * Real.cos φ) ^ L) ((L : ℝ) * r ^ m * Real.cos φ ^ L) r := by
      refine ((by simpa [L] using hasDerivAt_pow L r : HasDerivAt (fun x => x ^ L) ((L : ℝ) * r ^ m) r).mul_const
        (Real.cos φ ^ L)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => mul_pow x _ L)
    have h2 : HasDerivAt (fun x => (x * Real.sin φ) ^ L) ((L : ℝ) * r ^ m * Real.sin φ ^ L) r := by
      refine ((by simpa [L] using hasDerivAt_pow L r : HasDerivAt (fun x => x ^ L) ((L : ℝ) * r ^ m) r).mul_const
        (Real.sin φ ^ L)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => mul_pow x _ L)
    have hraw := (h1.mul_const (rot2Mat θ i 0 * rot2Mat θ j 0)).sub
      (h2.mul_const (rot2Mat θ i 1 * rot2Mat θ j 1))
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hP_expand x φ θ i j)).congr_deriv ?_
    simp only [dR, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]; ring
  have hd_φ : ∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ := fun i j => by
    have h1 : HasDerivAt (fun x => (r * Real.cos x) ^ L) (-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ) φ := by
      have hc := (Real.hasDerivAt_cos φ).pow L
      exact ((hc.const_mul (r ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow r _ L)).congr_deriv (by simp [L]; ring)
    have h2 : HasDerivAt (fun x => (r * Real.sin x) ^ L) ((L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ) φ := by
      have hs := (Real.hasDerivAt_sin φ).pow L
      exact ((hs.const_mul (r ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow r _ L)).congr_deriv (by simp [L]; ring)
    have hraw := (h1.mul_const (rot2Mat θ i 0 * rot2Mat θ j 0)).sub
      (h2.mul_const (rot2Mat θ i 1 * rot2Mat θ j 1))
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hP_expand r x θ i j)).congr_deriv ?_
    simp only [dΦ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]; ring
  have hd_r00 : HasDerivAt (fun x => rot2Mat x 0 0) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hd_r01 : HasDerivAt (fun x => rot2Mat x 0 1) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
  have hd_r10 : HasDerivAt (fun x => rot2Mat x 1 0) (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have hd_r11 : HasDerivAt (fun x => rot2Mat x 1 1) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hd_θ : ∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ := fun i j => by
    have hPeq : ∀ x, P r φ x i j =
        (r * Real.cos φ) ^ L * (rot2Mat x i 0 * rot2Mat x j 0) -
        (r * Real.sin φ) ^ L * (rot2Mat x i 1 * rot2Mat x j 1) := fun x => hP_expand r φ x i j
    fin_cases i <;> fin_cases j
    · refine ((((hd_r00.mul hd_r00).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r01.mul hd_r01).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hPeq x)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine ((((hd_r00.mul hd_r10).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r01.mul hd_r11).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hPeq x)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine ((((hd_r10.mul hd_r00).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r11.mul hd_r01).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hPeq x)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine ((((hd_r10.mul hd_r10).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r11.mul hd_r11).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hPeq x)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hpair : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      frobInnerN (rot2Mat θ * A * (rot2Mat θ)ᵀ)
        (balancedMetricOp m (rot2Mat θ) g (rot2Mat θ * B * (rot2Mat θ)ᵀ)) =
      ∑ i : Fin 2, ∑ j : Fin 2, (deepK22 m (g i) (g j))⁻¹ * (A i j * B i j) := fun A B => by
    have hback : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
        (rot2Mat θ)ᵀ * (rot2Mat θ * X * (rot2Mat θ)ᵀ) * rot2Mat θ = X := fun X => by
      calc (rot2Mat θ)ᵀ * (rot2Mat θ * X * (rot2Mat θ)ᵀ) * rot2Mat θ
          = ((rot2Mat θ)ᵀ * rot2Mat θ) * X * ((rot2Mat θ)ᵀ * rot2Mat θ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    have hconj_ip : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
        frobInnerN (rot2Mat θ * X * (rot2Mat θ)ᵀ) (rot2Mat θ * Y * (rot2Mat θ)ᵀ) = frobInnerN X Y :=
      fun X Y => by
        unfold frobInnerN
        have h1 : (rot2Mat θ * X * (rot2Mat θ)ᵀ)ᵀ * (rot2Mat θ * Y * (rot2Mat θ)ᵀ) =
            rot2Mat θ * (Xᵀ * Y) * (rot2Mat θ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
          calc rot2Mat θ * (Xᵀ * (rot2Mat θ)ᵀ) * (rot2Mat θ * Y * (rot2Mat θ)ᵀ)
              = rot2Mat θ * Xᵀ * ((rot2Mat θ)ᵀ * rot2Mat θ) * Y * (rot2Mat θ)ᵀ := by simp only [Matrix.mul_assoc]
            _ = rot2Mat θ * (Xᵀ * Y) * (rot2Mat θ)ᵀ := by rw [hQ2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul]
    unfold balancedMetricOp
    rw [hback B, hconj_ip]
    unfold frobInnerN Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hk00 : deepK22 m (g 0) (g 0) = (L : ℝ) * r ^ (2 * m) * Real.cos φ ^ (2 * m) := by
    simp only [g, ↓reduceIte, deepK22_self, L, mul_pow]; ring
  have hk11 : deepK22 m (g 1) (g 1) = (L : ℝ) * r ^ (2 * m) * Real.sin φ ^ (2 * m) := by
    simp only [g, Fin.one_eq_zero_iff, deepK22_self, L]
    norm_num; rw [mul_pow]; ring
  have hk01 : deepK22 m (g 0) (g 1) = r ^ (2 * m) * deepK22 m (Real.cos φ) (Real.sin φ) := by
    simp only [g, ↓reduceIte, Fin.one_eq_zero_iff, deepK22, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (r * Real.cos φ) ^ (2 * k.val) * (-(r * Real.sin φ)) ^ (2 * (m - k.val)) = _
    rw [neg_pow, Even.neg_one_pow (even_two_mul _), one_mul, mul_pow, mul_pow]
    have hpow : r ^ (2 * k.val) * r ^ (2 * (m - k.val)) = r ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    calc r ^ (2 * k.val) * Real.cos φ ^ (2 * k.val) *
            (r ^ (2 * (m - k.val)) * Real.sin φ ^ (2 * (m - k.val)))
        = (r ^ (2 * k.val) * r ^ (2 * (m - k.val))) *
            (Real.cos φ ^ (2 * k.val) * Real.sin φ ^ (2 * (m - k.val))) := by ring
      _ = r ^ (2 * m) * (Real.cos φ ^ (2 * k.val) * Real.sin φ ^ (2 * (m - k.val))) := by rw [hpow]
  have hk10 : deepK22 m (g 1) (g 0) = r ^ (2 * m) * deepK22 m (Real.cos φ) (Real.sin φ) := by
    rw [deepK22_comm, hk01]
  have hpyth := Real.cos_sq_add_sin_sq φ
  have hL_ne : (L : ℝ) ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hc_ne : Real.cos φ ≠ 0 := ne_of_gt hc_pos
  have hs_ne : Real.sin φ ≠ 0 := ne_of_gt hs_pos
  have hK_ne : deepK22 m (Real.cos φ) (Real.sin φ) ≠ 0 := ne_of_gt (deepK22_pos m hc_pos hs_pos)
  refine ⟨hd_r, hd_φ, hd_θ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, hk00, hk11]
    have hc2 : (Real.cos φ ^ L) ^ 2 = Real.cos φ ^ (2 * m) * Real.cos φ ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    have hs2 : (Real.sin φ ^ L) ^ 2 = Real.sin φ ^ (2 * m) * Real.sin φ ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    have hr2 : (r ^ m) ^ 2 = r ^ (2 * m) := by rw [← pow_mul]; congr 1; omega
    field_simp [hL_ne, hr_ne, hc_ne, hs_ne]
    rw [hc2, hs2, hr2]
    linear_combination r ^ (2 * m) * Real.cos φ ^ (2 * m) * Real.sin φ ^ (2 * m) * hpyth
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, hk00, hk11]
    have hc2 : Real.cos φ ^ L * Real.cos φ ^ m = Real.cos φ ^ (2 * m) * Real.cos φ := by
      dsimp only [L]; rw [← pow_add, ← pow_succ]; congr 1; omega
    have hs2 : Real.sin φ ^ L * Real.sin φ ^ m = Real.sin φ ^ (2 * m) * Real.sin φ := by
      dsimp only [L]; rw [← pow_add, ← pow_succ]; congr 1; omega
    field_simp [hL_ne, hr_ne, hc_ne, hs_ne]
    have h1' : Real.cos φ ^ (2 * m) * Real.sin φ ^ L * Real.sin φ ^ m * Real.cos φ =
        Real.cos φ ^ L * Real.cos φ ^ m * Real.sin φ * Real.sin φ ^ (2 * m) := by
      calc Real.cos φ ^ (2 * m) * Real.sin φ ^ L * Real.sin φ ^ m * Real.cos φ
          = Real.cos φ ^ (2 * m) * (Real.sin φ ^ L * Real.sin φ ^ m) * Real.cos φ := by ring
        _ = Real.cos φ ^ (2 * m) * (Real.sin φ ^ (2 * m) * Real.sin φ) * Real.cos φ := by rw [hs2]
        _ = (Real.cos φ ^ (2 * m) * Real.cos φ) * Real.sin φ * Real.sin φ ^ (2 * m) := by ring
        _ = (Real.cos φ ^ L * Real.cos φ ^ m) * Real.sin φ * Real.sin φ ^ (2 * m) := by rw [← hc2]
        _ = Real.cos φ ^ L * Real.cos φ ^ m * Real.sin φ * Real.sin φ ^ (2 * m) := by ring
    rw [h1']; ring
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, hk00, hk11]
    have hr2 : (r ^ L) ^ 2 = r ^ (2 * m) * r ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    have hc2 : (Real.cos φ ^ m) ^ 2 = Real.cos φ ^ (2 * m) := by rw [← pow_mul]; congr 1; omega
    have hs2 : (Real.sin φ ^ m) ^ 2 = Real.sin φ ^ (2 * m) := by rw [← pow_mul]; congr 1; omega
    field_simp [hL_ne, hr_ne, hc_ne, hs_ne]
    rw [hr2, hc2, hs2]
    linear_combination r ^ (2 * m) * r ^ 2 * Real.cos φ ^ (2 * m) * Real.sin φ ^ (2 * m) * hpyth
  · rw [hpair]; simp [Fin.sum_univ_two]
  · rw [hpair]; simp [Fin.sum_univ_two]
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hk00, hk11, hk01, hk10]
    unfold indefConeWarpSq
    have hr2 : (r ^ L) ^ 2 = r ^ (2 * m) * r ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    field_simp [hL_ne, hr_ne, hK_ne]
    rw [hr2]; dsimp only [L]; ring

/-! ### 2. Exact Closed Forms (`L = 1, 2, 3, 4`) & Curvature Sign-Flip Thresholds -/

/-- Exact `L = 1` and `L = 2` indefinite cone curvatures:
- `L = 1`: `f₁^-(φ) = 2 sin(π/4 + φ)`, `K_link ≡ 1`, `K_cone ≡ 0`.
- `L = 2`: `f₂^-(φ) ≡ 1` (flat cylinder link!), `K_link ≡ 0`, and
  **`K_cone^- = -1/(2r²) = -(1/3) K_cone^+` identically on `(0, π/4)`!** -/
theorem indefCone_curv_l1_and_l2 {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    indefConeWarp 0 φ = 2 * Real.sin (Real.pi / 4 + φ) ∧
    linkCurv (indefConeWarp 0) φ = 1 ∧
    (linkCurv (indefConeWarp 0) φ - 1) / (1 * r ^ 2) = 0 ∧
    indefConeWarp 1 φ = 1 ∧
    linkCurv (indefConeWarp 1) φ = 0 ∧
    (linkCurv (indefConeWarp 1) φ - 1) / (2 * r ^ 2) = -(1 / (2 * r ^ 2)) ∧
    (linkCurv (indefConeWarp 1) φ - 1) / (2 * r ^ 2) =
      -(1 / 3 : ℝ) * coneSecCurv 1 r φ := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hf1_eq : ∀ x : ℝ, 0 < x → x < Real.pi / 4 →
      indefConeWarp 0 x = 2 * Real.sin (Real.pi / 4 + x) := by
    intro x hx0 hxpi
    unfold indefConeWarp indefConeWarpSq deepK22
    simp only [zero_add, Nat.cast_one, div_one, pow_one]
    have hsp : 0 < Real.sin (Real.pi / 4 + x) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have htrig : Real.cos x + Real.sin x = Real.sqrt 2 * Real.sin (Real.pi / 4 + x) := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
      field_simp [hs2]; rw [hs2_sq]
    have hK0 : ∑ r : Fin 1, Real.cos x ^ (2 * r.val) * Real.sin x ^ (2 * (0 - r.val)) = 1 := by simp
    rw [hK0, div_one]
    rw [htrig, mul_pow, hs2_sq, show 2 * (2 * Real.sin (Real.pi / 4 + x) ^ 2) =
      (2 * Real.sin (Real.pi / 4 + x)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hmem : Set.Ioo 0 (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
  have hd1_1 : ∀ᶠ x in nhds φ, deriv (indefConeWarp 0) x = 2 * Real.cos (Real.pi / 4 + x) := by
    filter_upwards [hmem] with x hx
    have hev : indefConeWarp 0 =ᶠ[nhds x] fun t => 2 * Real.sin (Real.pi / 4 + t) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun t ht => hf1_eq t ht.1 ht.2
    rw [hev.deriv_eq]
    exact (((Real.hasDerivAt_sin (Real.pi / 4 + x)).comp x
      ((hasDerivAt_id x).const_add (Real.pi / 4))).const_mul 2).deriv.trans (by ring)
  have hd2_1 : deriv (deriv (indefConeWarp 0)) φ = -(2 * Real.sin (Real.pi / 4 + φ)) := by
    rw [Filter.EventuallyEq.deriv_eq hd1_1]
    exact (((Real.hasDerivAt_cos (Real.pi / 4 + φ)).comp φ
      ((hasDerivAt_id φ).const_add (Real.pi / 4))).const_mul 2).deriv.trans (by ring)
  have hk1 : linkCurv (indefConeWarp 0) φ = 1 := by
    unfold linkCurv; rw [hd2_1, hf1_eq φ hφ0 hφpi]
    have hsp : Real.sin (Real.pi / 4 + φ) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    field_simp [hsp]; exact div_self (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
  have hf2_eq : ∀ x : ℝ, 0 < x → x < Real.pi / 4 → indefConeWarp 1 x = 1 := by
    intro x hx0 hxpi
    unfold indefConeWarp
    rw [indefConeWarpSq_eq_cos_two_mul 1 hx0 hxpi]
    have hc2_pos : 0 < Real.cos (2 * x) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    norm_num
    rw [← Real.cos_two_mul' x, div_self (ne_of_gt hc2_pos)]
  have hd1_2 : ∀ᶠ x in nhds φ, deriv (indefConeWarp 1) x = 0 := by
    filter_upwards [hmem] with x hx
    have hev : indefConeWarp 1 =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun t ht => hf2_eq t ht.1 ht.2
    rw [hev.deriv_eq, deriv_const]
  have hd2_2 : deriv (deriv (indefConeWarp 1)) φ = 0 := by rw [Filter.EventuallyEq.deriv_eq hd1_2, deriv_const]
  have hk2 : linkCurv (indefConeWarp 1) φ = 0 := by
    unfold linkCurv; rw [hd2_2, hf2_eq φ hφ0 hφpi]; norm_num
  have hcp2 : coneSecCurv 1 r φ = 3 / (2 * r ^ 2) := (cone_curv_l2 hr hφ0 hφpi).2.2.1
  refine ⟨hf1_eq φ hφ0 hφpi, hk1, by rw [hk1]; norm_num, hf2_eq φ hφ0 hφpi, hk2,
    by rw [hk2]; ring, by rw [hk2, hcp2]; ring⟩

/-- **Exact `L = 3` Indefinite Cone Curvature & Sign-Flip Brackets**:
With `t = sin(2φ) ∈ (0, 1)`, `f₃^-(φ)² = (2/3)(1+t)(2-t)/(2+t)`,
`K_link^-(3, φ) = (32 - 48t + t⁴) / (4 - t²)²` (exact `t ↦ -t` twin of E20's `L = 3`!),
strictly decreasing from `2` (`t = 0`) to `-5/3` (`t = 1`), crossing `K_cone = 0` (`K_link = 1`)
in `(1/3, 2/5)` and `K_link = 0` in `(3/5, 7/10)`. -/
theorem indefCone_curv_l3 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k3m := fun s : ℝ => (32 - 48 * s + s ^ 4) / (4 - s ^ 2) ^ 2
    indefConeWarpSq 2 φ = (2 / 3 : ℝ) * (1 + t) * (2 - t) / (2 + t) ∧
    linkCurv (indefConeWarp 2) φ = k3m t ∧
    StrictAntiOn k3m (Set.Ico 0 1) ∧
    k3m 0 = 2 ∧ k3m 1 = -(5 / 3 : ℝ) ∧
    (∃ t₁ ∈ Set.Ioo (1 / 3 : ℝ) (2 / 5 : ℝ), k3m t₁ = 1) ∧
    (∃ t₀ ∈ Set.Ioo (3 / 5 : ℝ) (7 / 10 : ℝ), k3m t₀ = 0) := by
  intro t k3m
  have hwarp : ∀ x : ℝ, 0 < x → x < Real.pi / 4 →
      indefConeWarpSq 2 x = (2 / 3 : ℝ) * (1 + Real.sin (2 * x)) * (2 - Real.sin (2 * x)) /
        (2 + Real.sin (2 * x)) := by
    intro x hx0 hxpi
    rw [indefConeWarpSq_eq_cos_two_mul 2 hx0 hxpi]
    have hpyth := Real.cos_sq_add_sin_sq x
    have hsin2 := Real.sin_two_mul x
    have hcos2 := Real.cos_two_mul' x
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    have hlt : Real.sin x < Real.cos x := by
      have := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hxpi
      rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, div_lt_one hc] at this; exact this
    have hdiff_pos : 0 < Real.cos x - Real.sin x := sub_pos.mpr hlt
    have h2pt_pos : 0 < 2 + Real.sin (2 * x) := by linarith [Real.neg_one_le_sin (2 * x)]
    have hdiff3 : Real.cos x ^ 3 - Real.sin x ^ 3 =
        (Real.cos x - Real.sin x) * (2 + Real.sin (2 * x)) / 2 := by rw [hsin2]; nlinarith [hpyth]
    have hsum3 : Real.cos x ^ 3 + Real.sin x ^ 3 =
        (Real.cos x + Real.sin x) * (2 - Real.sin (2 * x)) / 2 := by rw [hsin2]; nlinarith [hpyth]
    have hsq_p : (Real.cos x + Real.sin x) ^ 2 = 1 + Real.sin (2 * x) := by rw [hsin2]; nlinarith [hpyth]
    norm_num
    rw [hdiff3, hsum3, hcos2]
    field_simp [ne_of_gt hdiff_pos, ne_of_gt h2pt_pos]
    rw [← hsq_p]; ring
  set g : ℝ → ℝ := fun s => (2 / 3 : ℝ) * (1 + s) * (2 - s) / (2 + s)
  set g' : ℝ → ℝ := fun s => (2 / 3 : ℝ) * (-s * (4 + s) / (2 + s) ^ 2)
  set g'' : ℝ → ℝ := fun s => (2 / 3 : ℝ) * (-8 / (2 + s) ^ 3)
  have hg_d : ∀ s, 2 + s ≠ 0 → HasDerivAt g (g' s) s := fun s hs => by
    have hnum : HasDerivAt (fun x => (2 / 3 : ℝ) * (1 + x) * (2 - x))
        ((2 / 3 : ℝ) * (1 - 2 * s)) s := by
      refine (((hasDerivAt_id s).const_add 1 |>.const_mul (2 / 3 : ℝ)).mul
        ((hasDerivAt_id s).const_sub 2)).congr_deriv (by dsimp only [id]; ring)
    refine (hnum.div ((hasDerivAt_id s).const_add 2) hs).congr_deriv ?_
    dsimp only [g', id]; field_simp [hs]; ring
  have hg'_d : ∀ s, 2 + s ≠ 0 → HasDerivAt g' (g'' s) s := fun s hs => by
    have hnum : HasDerivAt (fun x => (2 / 3 : ℝ) * (-x * (4 + x)))
        ((2 / 3 : ℝ) * (-4 - 2 * s)) s := by
      refine (((hasDerivAt_id s).neg.mul ((hasDerivAt_id s).const_add 4)).const_mul (2 / 3 : ℝ)).congr_deriv (by dsimp only [id, Pi.neg_apply]; ring)
    have hden : HasDerivAt (fun x => (2 + x) ^ 2) (2 * (2 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 2).pow 2
    have hraw : HasDerivAt (fun x => (2 / 3 : ℝ) * (-x * (4 + x)) / (2 + x) ^ 2) _ s :=
      hnum.div hden (pow_ne_zero 2 hs)
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by dsimp only [g']; ring)).congr_deriv ?_
    dsimp only [g'']; field_simp [hs]; ring
  have ht_d : ∀ x, HasDerivAt (fun y => Real.sin (2 * y)) (2 * Real.cos (2 * x)) x := fun x =>
    ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
  have hc_d : ∀ x, HasDerivAt (fun y => 2 * Real.cos (2 * y)) (-4 * Real.sin (2 * x)) x := fun x =>
    (((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul 2).congr_deriv (by ring)
  have hmem : Set.Ioo 0 (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
  have hne2 : ∀ x, 2 + Real.sin (2 * x) ≠ 0 := fun x => by linarith [Real.neg_one_le_sin (2 * x)]
  have hg_pos : ∀ x, 0 < x → x < Real.pi / 4 → 0 < g (Real.sin (2 * x)) := fun x hx0 hxpi => by
    dsimp only [g]; rw [← hwarp x hx0 hxpi]; exact indefConeWarpSq_pos 2 hx0 hxpi
  have hd2 : HasDerivAt (fun x => g' (Real.sin (2 * x)) * (2 * Real.cos (2 * x)))
      (g'' (Real.sin (2 * φ)) * (2 * Real.cos (2 * φ)) ^ 2 +
        g' (Real.sin (2 * φ)) * (-4 * Real.sin (2 * φ))) φ :=
    ((HasDerivAt.comp (h₂ := g') φ (hg'_d _ (hne2 φ)) (ht_d φ)).mul (hc_d φ)).congr_deriv
      (by dsimp only [Function.comp_apply]; ring)
  have hklink : linkCurv (indefConeWarp 2) φ = k3m t := by
    have hcongr : linkCurv (indefConeWarp 2) φ = linkCurv (fun x => Real.sqrt (g (Real.sin (2 * x)))) φ := by
      have hev : indefConeWarp 2 =ᶠ[nhds φ] fun x => Real.sqrt (g (Real.sin (2 * x))) :=
        Filter.Eventually.mono hmem fun x hx => by unfold indefConeWarp; rw [hwarp x hx.1 hx.2]
      have hdev : deriv (indefConeWarp 2) =ᶠ[nhds φ] deriv (fun x => Real.sqrt (g (Real.sin (2 * x)))) :=
        hev.deriv
      unfold linkCurv; rw [hdev.deriv_eq, hev.self_of_nhds]
    rw [hcongr]
    have hd1' : ∀ᶠ x in nhds φ, HasDerivAt (fun y => g (Real.sin (2 * y)))
        (g' (Real.sin (2 * x)) * (2 * Real.cos (2 * x))) x ∧ 0 < g (Real.sin (2 * x)) := by
      filter_upwards [hmem] with x hx
      exact ⟨HasDerivAt.comp (h₂ := g) x (hg_d _ (hne2 x)) (ht_d x), hg_pos x hx.1 hx.2⟩
    rw [e24_linkCurv_sqrt (h := fun y => g (Real.sin (2 * y))) hd1'.self_of_nhds.2 hd1' hd2]
    dsimp only [g, g', g'', k3m, t]
    have hc2 : Real.cos (2 * φ) ^ 2 = 1 - Real.sin (2 * φ) ^ 2 := Real.cos_sq' (2 * φ)
    have h1pt : 1 + Real.sin (2 * φ) ≠ 0 := by
      linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * φ) (by linarith : 2 * φ < Real.pi)]
    have h2mt : 2 - Real.sin (2 * φ) ≠ 0 := by linarith [Real.sin_le_one (2 * φ)]
    have h2pt : 2 + Real.sin (2 * φ) ≠ 0 := hne2 φ
    have h4mt2 : 4 - Real.sin (2 * φ) ^ 2 ≠ 0 := by nlinarith [Real.sin_le_one (2 * φ), Real.neg_one_le_sin (2 * φ)]
    simp only [mul_pow, hc2]; field_simp [h1pt, h2mt, h2pt, h4mt2]; ring
  have hk3m_anti : StrictAntiOn k3m (Set.Ico 0 1) := by
    have hd : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt k3m
        (16 * (s ^ 3 - 9 * s ^ 2 + 8 * s - 12) / (4 - s ^ 2) ^ 3) s :=
      fun s hs => by
        have hden_ne : 4 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
        have hnum : HasDerivAt (fun x : ℝ => 32 - 48 * x + x ^ 4) (-48 + 4 * s ^ 3) s :=
          (((hasDerivAt_const s (32 : ℝ)).sub ((hasDerivAt_id s).const_mul 48)).add
            (hasDerivAt_pow 4 s)).congr_deriv (by ring)
        have hden : HasDerivAt (fun x : ℝ => (4 - x ^ 2) ^ 2) (-4 * s * (4 - s ^ 2)) s :=
          (((hasDerivAt_const s (4 : ℝ)).sub (hasDerivAt_pow 2 s)).pow 2).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
        exact (hnum.div hden (pow_ne_zero 2 hden_ne)).congr_deriv (by field_simp [hden_ne]; ring)
    have hneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        16 * (s ^ 3 - 9 * s ^ 2 + 8 * s - 12) / (4 - s ^ 2) ^ 3 < 0 :=
      fun s hs => by
        have hden : 0 < (4 - s ^ 2) ^ 3 := pow_pos (by nlinarith [hs.1, hs.2]) 3
        have hnum : s ^ 3 - 9 * s ^ 2 + 8 * s - 12 < 0 := by
          have h1 : s ^ 3 < 1 := by nlinarith [hs.1, hs.2, sq_nonneg s]
          nlinarith [hs.1, hs.2, sq_nonneg s, h1]
        exact div_neg_of_neg_of_pos (by linarith) hden
    exact strictAntiOn_of_deriv_neg (convex_Ico 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Ico] at hs
        rw [(hd s ⟨le_of_lt hs.1, hs.2⟩).deriv]
        exact hneg s hs)
  have hcont_k3m : ContinuousOn k3m (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id) |>.add (continuousOn_pow 4)).div
      ((continuousOn_const.sub (continuousOn_pow 2)).pow 2)
      fun s hs => pow_ne_zero 2 (by nlinarith [hs.1, hs.2])
  have hbr1 : ∃ t₁ ∈ Set.Ioo (1 / 3 : ℝ) (2 / 5 : ℝ), k3m t₁ = 1 := by
    have hhi : k3m (2 / 5) < 1 := by dsimp only [k3m]; norm_num
    have hlo : 1 < k3m (1 / 3) := by dsimp only [k3m]; norm_num
    have hmem_ivt : (1 : ℝ) ∈ Set.Icc (k3m (2 / 5)) (k3m (1 / 3)) := ⟨le_of_lt hhi, le_of_lt hlo⟩
    have hc_sub : ContinuousOn k3m (Set.Icc (1 / 3 : ℝ) (2 / 5)) :=
      hcont_k3m.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases intermediate_value_Icc' (by norm_num : (1 / 3 : ℝ) ≤ 2 / 5) hc_sub hmem_ivt with ⟨t₁, ht₁, hval⟩
    refine ⟨t₁, ⟨lt_of_le_of_ne ht₁.1 fun h => by rw [← h] at hval; linarith,
      lt_of_le_of_ne ht₁.2 fun h => by rw [h] at hval; linarith⟩, hval⟩
  have hbr0 : ∃ t₀ ∈ Set.Ioo (3 / 5 : ℝ) (7 / 10 : ℝ), k3m t₀ = 0 := by
    have hhi : k3m (7 / 10) < 0 := by dsimp only [k3m]; norm_num
    have hlo : 0 < k3m (3 / 5) := by dsimp only [k3m]; norm_num
    have hmem_ivt : (0 : ℝ) ∈ Set.Icc (k3m (7 / 10)) (k3m (3 / 5)) := ⟨le_of_lt hhi, le_of_lt hlo⟩
    have hc_sub : ContinuousOn k3m (Set.Icc (3 / 5 : ℝ) (7 / 10)) :=
      hcont_k3m.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases intermediate_value_Icc' (by norm_num : (3 / 5 : ℝ) ≤ 7 / 10) hc_sub hmem_ivt with ⟨t₀, ht₀, hval⟩
    refine ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 fun h => by rw [← h] at hval; linarith,
      lt_of_le_of_ne ht₀.2 fun h => by rw [h] at hval; linarith⟩, hval⟩
  exact ⟨hwarp φ hφ0 hφpi, hklink, hk3m_anti, by dsimp only [k3m]; norm_num,
    by dsimp only [k3m]; norm_num, hbr1, hbr0⟩

/-- **Exact `L = 4` Indefinite Cone Curvature & Closed-Form Sign-Flip Zeros**:
With `t = sin(2φ) ∈ (0, 1)`, `f₄^-(φ)² = (2 - t²)/4`,
`K_link^-(4, φ) = 4(2 - 4t² + t⁴) / (2 - t²)²`, strictly decreasing from `2` (`t = 0`) to `-4`
(`t = 1`), with exact closed-form zeros `t₁² = 2 - 2√6/3` (`K_link = 1`) and `t₀² = 2 - √2`
(`K_link = 0`). -/
theorem indefCone_curv_l4 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k4m := fun s : ℝ => 4 * (2 - 4 * s ^ 2 + s ^ 4) / (2 - s ^ 2) ^ 2
    indefConeWarpSq 3 φ = (2 - t ^ 2) / 4 ∧
    linkCurv (indefConeWarp 3) φ = k4m t ∧
    StrictAntiOn k4m (Set.Icc 0 1) ∧
    k4m 0 = 2 ∧ k4m 1 = -4 ∧
    k4m (Real.sqrt (2 - 2 * Real.sqrt 6 / 3)) = 1 ∧
    k4m (Real.sqrt (2 - Real.sqrt 2)) = 0 := by
  intro t k4m
  have hwarp : ∀ x : ℝ, 0 < x → x < Real.pi / 4 →
      indefConeWarpSq 3 x = (2 - Real.sin (2 * x) ^ 2) / 4 := by
    intro x hx0 hxpi
    rw [indefConeWarpSq_eq_cos_two_mul 3 hx0 hxpi]
    have hpyth := Real.cos_sq_add_sin_sq x
    have hsin2 := Real.sin_two_mul x
    have hcos2 := Real.cos_two_mul' x
    have hc2_pos : 0 < Real.cos (2 * x) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hdiff4 : Real.cos x ^ 4 - Real.sin x ^ 4 = Real.cos (2 * x) := by
      rw [hcos2]; nlinarith [hpyth]
    have hsum4 : Real.cos x ^ 4 + Real.sin x ^ 4 = (2 - Real.sin (2 * x) ^ 2) / 2 := by
      rw [hsin2]; nlinarith [hpyth]
    norm_num; rw [hdiff4, hsum4]; field_simp [ne_of_gt hc2_pos]; ring
  set h : ℝ → ℝ := fun x => (2 - Real.sin (2 * x) ^ 2) / 4
  set h' : ℝ → ℝ := fun x => -(Real.sin (2 * x) * Real.cos (2 * x))
  set h'' : ℝ → ℝ := fun x => -2 * (Real.cos (2 * x) ^ 2 - Real.sin (2 * x) ^ 2)
  have hmem : Set.Ioo 0 (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
  have hh_d : ∀ x, HasDerivAt h (h' x) x := fun x => by
    have hs : HasDerivAt (fun y => Real.sin (2 * y)) (2 * Real.cos (2 * x)) x :=
      ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    exact (((hasDerivAt_const x (2 : ℝ)).sub (hs.pow 2)).div_const 4).congr_deriv (by dsimp only [h']; ring)
  have hh'_d : ∀ x, HasDerivAt h' (h'' x) x := fun x => by
    have hs : HasDerivAt (fun y => Real.sin (2 * y)) (2 * Real.cos (2 * x)) x :=
      ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    have hc : HasDerivAt (fun y => Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x :=
      ((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    exact ((hs.mul hc).neg).congr_deriv (by dsimp only [h'']; ring)
  have hklink : linkCurv (indefConeWarp 3) φ = k4m t := by
    have hev : indefConeWarp 3 =ᶠ[nhds φ] fun x => Real.sqrt (h x) :=
      Filter.Eventually.mono hmem fun x hx => by unfold indefConeWarp; rw [hwarp x hx.1 hx.2]
    have hcongr : linkCurv (indefConeWarp 3) φ = linkCurv (fun x => Real.sqrt (h x)) φ := by
      unfold linkCurv; rw [hev.deriv.deriv_eq, hev.self_of_nhds]
    rw [hcongr]
    have hd1' : ∀ᶠ x in nhds φ, HasDerivAt h (h' x) x ∧ 0 < h x :=
      Filter.Eventually.of_forall fun x => ⟨hh_d x, by dsimp only [h]; nlinarith [Real.sin_sq_le_one (2 * x)]⟩
    rw [e24_linkCurv_sqrt hd1'.self_of_nhds.2 hd1' (hh'_d φ)]
    dsimp only [h, h', h'', k4m, t]
    have hc2 : Real.cos (2 * φ) ^ 2 = 1 - Real.sin (2 * φ) ^ 2 := Real.cos_sq' (2 * φ)
    have h2mt2 : 2 - Real.sin (2 * φ) ^ 2 ≠ 0 := by nlinarith [Real.sin_sq_le_one (2 * φ)]
    field_simp [h2mt2]; simp only [hc2]; ring
  have hk4m_anti : StrictAntiOn k4m (Set.Icc 0 1) := by
    have heq_k4m : ∀ s ∈ Set.Icc (0 : ℝ) 1, k4m s = 4 - 8 / (2 - s ^ 2) ^ 2 := fun s hs => by
      dsimp only [k4m]
      have hne : 2 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      field_simp [hne]; ring
    intro x hx y hy hxy
    rw [heq_k4m x hx, heq_k4m y hy]
    have hdx : 0 < (2 - x ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [hx.1, hx.2])
    have hdy : 0 < (2 - y ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [hy.1, hy.2])
    have hlt : (2 - y ^ 2) ^ 2 < (2 - x ^ 2) ^ 2 := by
      have h1 : 2 - y ^ 2 < 2 - x ^ 2 := by nlinarith [hx.1, hy.1, hxy]
      have hxm : 0 ≤ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hym : 0 ≤ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
      nlinarith [h1, hxm, hym]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 8) hdy hlt]
  have hz1 : k4m (Real.sqrt (2 - 2 * Real.sqrt 6 / 3)) = 1 := by
    have h6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ 2 - 2 * Real.sqrt 6 / 3 := by nlinarith [h6_sq, Real.sqrt_nonneg 6]
    dsimp only [k4m]
    have h4 : Real.sqrt (2 - 2 * Real.sqrt 6 / 3) ^ 4 = (2 - 2 * Real.sqrt 6 / 3) ^ 2 := by
      rw [show Real.sqrt (2 - 2 * Real.sqrt 6 / 3) ^ 4 = (Real.sqrt (2 - 2 * Real.sqrt 6 / 3) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hnn]
    rw [h4, Real.sq_sqrt hnn]
    have hden_ne : 2 - (2 - 2 * Real.sqrt 6 / 3) ≠ 0 := by
      have : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num); linarith
    field_simp [hden_ne]; ring_nf; rw [h6_sq]; norm_num
  have hz0 : k4m (Real.sqrt (2 - Real.sqrt 2)) = 0 := by
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ 2 - Real.sqrt 2 := by nlinarith [h2_sq, Real.sqrt_nonneg 2]
    dsimp only [k4m]
    have h4 : Real.sqrt (2 - Real.sqrt 2) ^ 4 = (2 - Real.sqrt 2) ^ 2 := by
      rw [show Real.sqrt (2 - Real.sqrt 2) ^ 4 = (Real.sqrt (2 - Real.sqrt 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hnn]
    rw [h4, Real.sq_sqrt hnn]
    have hden_ne : 2 - (2 - Real.sqrt 2) ≠ 0 := by
      have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
    field_simp [hden_ne]; ring_nf; rw [h2_sq]; norm_num
  exact ⟨hwarp φ hφ0 hφpi, hklink, hk4m_anti, by dsimp only [k4m]; norm_num,
    by dsimp only [k4m]; norm_num, hz1, hz0⟩

/-! ### 3. First-Principles 3D Riemann Tensor, Universal `-1/3` Anti-Scalar Duality & Sign Flip -/

/-- Smooth extension of `indefConeWarpSq m` to all of `ℝ` (equal to `indefConeWarpSq m` on `(0, π/4)`). -/
noncomputable def indefConeWarpSqSmooth (m : ℕ) (φ : ℝ) : ℝ :=
  (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ) *
    (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) /
    (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1))

private lemma e24_indef_c2_on_Ioo (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    ContDiffAt ℝ 2 (indefConeWarp m) φ ∧ 0 < indefConeWarp m φ := by
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hlt : Real.sin φ < Real.cos φ := by
    have := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφpi
    rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, div_lt_one hc_pos] at this; exact this
  have hdiff_ne : Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀ hlt (le_of_lt hs_pos) (by omega)))
  have hsm_c2 : ContDiffAt ℝ 2 (indefConeWarpSqSmooth m) φ := by
    unfold indefConeWarpSqSmooth
    refine ((((contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp φ (contDiffAt_const.mul contDiffAt_id)))).mul
      ((Real.contDiff_cos.contDiffAt.pow _).add (Real.contDiff_sin.contDiffAt.pow _))).div
      ((Real.contDiff_cos.contDiffAt.pow _).sub (Real.contDiff_sin.contDiffAt.pow _)) hdiff_ne)
  have hpos_sq : 0 < indefConeWarpSqSmooth m φ := by
    rw [show indefConeWarpSqSmooth m φ = indefConeWarpSq m φ from
      (indefConeWarpSq_eq_cos_two_mul m hφ0 hφpi).symm]
    exact indefConeWarpSq_pos m hφ0 hφpi
  have hev : indefConeWarp m =ᶠ[nhds φ] fun x => Real.sqrt (indefConeWarpSqSmooth m x) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩) fun x hx => by
      unfold indefConeWarp; rw [indefConeWarpSq_eq_cos_two_mul m hx.1 hx.2]; rfl
  refine ⟨((Real.contDiffAt_sqrt (ne_of_gt hpos_sq)).comp φ hsm_c2).congr_of_eventuallyEq hev,
    Real.sqrt_pos.mpr (indefConeWarpSq_pos m hφ0 hφpi)⟩

/-- First-principles 3D Riemann & sectional curvature of the indefinite metric cone
`g = L · diag(1, r², r² f_L^-(φ)²)` via `E21.cone_riemann_and_sectional_exact`. -/
theorem indefCone_riemann_exact (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    let x : Fin 3 → ℝ := ![r, φ, θ]
    secCurvCoord (coneMetric L (indefConeWarp m)) (coneMetricInv L (indefConeWarp m)) 0 1 x = 0 ∧
    secCurvCoord (coneMetric L (indefConeWarp m)) (coneMetricInv L (indefConeWarp m)) 0 2 x = 0 ∧
    secCurvCoord (coneMetric L (indefConeWarp m)) (coneMetricInv L (indefConeWarp m)) 1 2 x =
      (linkCurv (indefConeWarp m) φ - 1) / (L * r ^ 2) := by
  intro L x
  rcases e24_indef_c2_on_Ioo m hφ0 hφpi with ⟨hc2, _⟩
  have hf_ev : ∀ᶠ t in nhds φ, DifferentiableAt ℝ (indefConeWarp m) t ∧ indefConeWarp m t ≠ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩] with t ht
    rcases e24_indef_c2_on_Ioo m ht.1 ht.2 with ⟨htc2, htpos⟩
    exact ⟨htc2.differentiableAt (by norm_num), ne_of_gt htpos⟩
  have hd2 : DifferentiableAt ℝ (deriv (indefConeWarp m)) φ := by
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (indefConeWarp m)) φ := hc2.fderiv_right (by norm_num)
    have hfd : DifferentiableAt ℝ (fun t => fderiv ℝ (indefConeWarp m) t 1) φ :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp φ (hf1.differentiableAt (by norm_num)))
    exact hfd
  have h := cone_riemann_and_sectional_exact (L := L) (f := indefConeWarp m) (x := x)
    (by positivity) (ne_of_gt hr) hf_ev hd2
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Exact Product Curvature Formula**: if `f * h = p` with `f, h, p ≠ 0` and `C²` near `φ`,
then `K_link(f, φ) + K_link(h, φ) = K_link(p, φ) + 2 * (f'(φ)/f(φ)) * (h'(φ)/h(φ))`. -/
lemma linkCurv_mul_identity {f h p : ℝ → ℝ} {φ : ℝ}
    (hf_ev : ∀ᶠ x in nhds φ, DifferentiableAt ℝ f x ∧ f x ≠ 0)
    (hh_ev : ∀ᶠ x in nhds φ, DifferentiableAt ℝ h x ∧ h x ≠ 0)
    (hp_eq : ∀ᶠ x in nhds φ, f x * h x = p x)
    (hf2 : DifferentiableAt ℝ (deriv f) φ)
    (hh2 : DifferentiableAt ℝ (deriv h) φ) :
    linkCurv f φ + linkCurv h φ =
      linkCurv p φ + 2 * (deriv f φ / f φ) * (deriv h φ / h φ) := by
  have hd1_p : ∀ᶠ x in nhds φ, deriv p x = deriv f x * h x + f x * deriv h x := by
    filter_upwards [hf_ev, hh_ev, hp_eq.eventually_nhds] with x hfx hhx hpeq
    have hdp : p =ᶠ[nhds x] fun y => f y * h y := hpeq.mono fun y hy => hy.symm
    rw [hdp.deriv_eq]; exact (hfx.1.hasDerivAt.mul hhx.1.hasDerivAt).deriv
  have hd2_p : deriv (deriv p) φ =
      deriv (deriv f) φ * h φ + 2 * deriv f φ * deriv h φ + f φ * deriv (deriv h) φ := by
    rw [Filter.EventuallyEq.deriv_eq hd1_p]
    have h1 := hf2.hasDerivAt.mul hh_ev.self_of_nhds.1.hasDerivAt
    have h2 := hf_ev.self_of_nhds.1.hasDerivAt.mul hh2.hasDerivAt
    exact (h1.add h2).deriv.trans (by ring)
  unfold linkCurv
  rw [hd2_p, ← hp_eq.self_of_nhds]
  field_simp [hf_ev.self_of_nhds.2, hh_ev.self_of_nhds.2]; ring

/-- Helper: `f(ε) / ε → d1` when `f(0) = 0` and `HasDerivAt f d1 0`. -/
private lemma e24_tendsto_div_id {f : ℝ → ℝ} {d1 : ℝ} (hf0 : f 0 = 0) (hd1 : HasDerivAt f d1 0) :
    Filter.Tendsto (fun ε : ℝ => f ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds d1) :=
  hd1.tendsto_slope_zero_right.congr fun x => by simp [hf0, smul_eq_mul, div_eq_inv_mul]

/-- Helper: MVT bound `|f ε| ≤ C * ε^(k+1)` when `f 0 = 0` and `|f' x| ≤ C * x^k`. -/
private lemma e24_abs_le_of_deriv_bound {f f' : ℝ → ℝ} {δ C : ℝ} {k : ℕ}
    (hf0 : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) δ, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) δ, |f' x| ≤ C * x ^ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεδ : ε < δ) :
    |f ε| ≤ C * ε ^ (k + 1) := by
  have hcont : ContinuousOn f (Set.Icc 0 ε) := fun x hx =>
    (hd x ⟨hx.1, le_trans hx.2 (le_of_lt hεδ)⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 ε) := fun x hx =>
    (hd x ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) (le_of_lt hεδ)⟩).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope f hε0 hcont hdiff with ⟨c, hc, hcs⟩
  have hfε : f ε = ε * f' c := by
    rw [(hd c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) (le_of_lt hεδ)⟩).deriv, hf0, sub_zero, sub_zero] at hcs
    field_simp [ne_of_gt hε0] at hcs; linarith
  have hcb := hbound c ⟨hc.1, lt_trans hc.2 hεδ⟩
  have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hcb) (pow_pos hc.1 k)
  calc |f ε| = ε * |f' c| := by rw [hfε, abs_mul, abs_of_pos hε0]
    _ ≤ ε * (C * c ^ k) := mul_le_mul_of_nonneg_left hcb (le_of_lt hε0)
    _ ≤ ε * (C * ε ^ k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hc.1) (le_of_lt hc.2) k) hC_nn) (le_of_lt hε0)
    _ = C * ε ^ (k + 1) := by rw [pow_succ]; ring

/-- Helper: `f(ε) / ε³ → d3 / 6` when `f(0) = f'(0) = f''(0) = 0` and `HasDerivAt f'' d3 0`. -/
private lemma e24_tendsto_div_cube {f f' f'' : ℝ → ℝ} {d3 : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hf''0 : f'' 0 = 0)
    (hd1 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt f (f' x) x)
    (hd2 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt f' (f'' x) x)
    (hd3 : HasDerivAt f'' d3 0) :
    Filter.Tendsto (fun ε : ℝ => f ε / ε ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds (d3 / 6)) := by
  set g : ℝ → ℝ := fun x => f x - (d3 / 6) * x ^ 3
  set g' : ℝ → ℝ := fun x => f' x - (d3 / 2) * x ^ 2
  set g'' : ℝ → ℝ := fun x => f'' x - d3 * x
  have hdg1 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt g (g' x) x :=
    hd1.mono fun x hx => (hx.sub ((hasDerivAt_pow 3 x).const_mul (d3 / 6))).congr_deriv (by ring)
  have hdg2 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt g' (g'' x) x :=
    hd2.mono fun x hx => (hx.sub ((hasDerivAt_pow 2 x).const_mul (d3 / 2))).congr_deriv (by ring)
  have hdg3 : HasDerivAt g'' 0 0 := (hd3.sub ((hasDerivAt_id 0).const_mul d3)).congr_deriv (by ring)
  have hslope := e24_tendsto_div_id (by simp [g'', hf''0]) hdg3
  have hg_zero : Filter.Tendsto (fun ε : ℝ => g ε / ε ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
    rcases Metric.mem_nhds_iff.mp (hdg1.and hdg2) with ⟨δ₁, hδ₁, hsub₁⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp hslope (η / 2) (by linarith) with ⟨δ₂, hδ₂, hsub₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε0 hεlt => ?_⟩
    have hε0' : 0 < ε := hε0
    have hεδ : ε < min δ₁ δ₂ := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hε0'] at hεlt
    set ε' := (ε + min δ₁ δ₂) / 2 with hε'_def
    have hε_lt : ε < ε' := by linarith [hε'_def, hεδ]
    have hε'_lt : ε' < min δ₁ δ₂ := by linarith [hε'_def, hεδ]
    have hgb2 : ∀ x ∈ Set.Ioo (0 : ℝ) (min δ₁ δ₂), |g'' x| ≤ (η / 2) * x ^ 1 := fun x hx => by
      have hres := hsub₂ hx.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_of_lt_of_le hx.2 (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx.1, div_lt_iff₀ hx.1] at hres
      simpa [pow_one] using le_of_lt hres
    have hgb1 : ∀ x ∈ Set.Ioo (0 : ℝ) ε', |g' x| ≤ (η / 2) * x ^ 2 := fun x hx =>
      e24_abs_le_of_deriv_bound (by simp [g', hf'0])
        (fun y hy => (hsub₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]; exact lt_of_lt_of_le (lt_of_le_of_lt hy.2 hε'_lt) (min_le_left _ _))).2)
        (fun y hy => hgb2 y ⟨hy.1, lt_trans hy.2 hε'_lt⟩) hx.1 hx.2
    have hgb0 : |g ε| ≤ (η / 2) * ε ^ 3 :=
      e24_abs_le_of_deriv_bound (by simp [g, hf0])
        (fun y hy => (hsub₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]; exact lt_of_lt_of_le (lt_of_le_of_lt hy.2 hε'_lt) (min_le_left _ _))).1)
        hgb1 hε0 hε_lt
    have hp3 : 0 < ε ^ 3 := pow_pos hε0 3
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp3, div_lt_iff₀ hp3]; nlinarith
  have hf' := hg_zero.add (tendsto_const_nhds (x := d3 / 6))
  simp only [zero_add] at hf'
  exact hf'.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => by
    simp only [g]; field_simp [ne_of_gt hε]; ring)

/-- Helper: `f(ε) / ε² → d2 / 2` when `f(0) = f'(0) = 0` and `HasDerivAt f' d2 0`. -/
private lemma e24_tendsto_div_sq {f f' : ℝ → ℝ} {d2 : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hd : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt f (f' x) x)
    (hd2 : HasDerivAt f' d2 0) :
    Filter.Tendsto (fun ε : ℝ => f ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (d2 / 2)) := by
  set g : ℝ → ℝ := fun x => f x - (d2 / 2) * x ^ 2
  set g' : ℝ → ℝ := fun x => f' x - d2 * x
  have hdg : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt g (g' x) x :=
    hd.mono fun x hx => (hx.sub ((hasDerivAt_pow 2 x).const_mul (d2 / 2))).congr_deriv (by ring)
  have hdg2 : HasDerivAt g' 0 0 := (hd2.sub ((hasDerivAt_id 0).const_mul d2)).congr_deriv (by ring)
  have hslope := e24_tendsto_div_id (by simp [g', hf'0]) hdg2
  have hg_zero : Filter.Tendsto (fun ε : ℝ => g ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
    rcases Metric.mem_nhds_iff.mp hdg with ⟨δ₁, hδ₁, hsub₁⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp hslope (η / 2) (by linarith) with ⟨δ₂, hδ₂, hsub₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε0 hεlt => ?_⟩
    have hε0' : 0 < ε := hε0
    have hεδ : ε < min δ₁ δ₂ := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hε0'] at hεlt
    set ε' := (ε + min δ₁ δ₂) / 2 with hε'_def
    have hε_lt : ε < ε' := by linarith [hε'_def, hεδ]
    have hε'_lt : ε' < min δ₁ δ₂ := by linarith [hε'_def, hεδ]
    have hgb1 : ∀ x ∈ Set.Ioo (0 : ℝ) ε', |g' x| ≤ (η / 2) * x ^ 1 := fun x hx => by
      have hres := hsub₂ hx.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_of_lt_of_le (lt_trans hx.2 hε'_lt) (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx.1, div_lt_iff₀ hx.1] at hres
      simpa [pow_one] using le_of_lt hres
    have hgb0 : |g ε| ≤ (η / 2) * ε ^ 2 :=
      e24_abs_le_of_deriv_bound (by simp [g, hf0])
        (fun y hy => hsub₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]; exact lt_of_lt_of_le (lt_of_le_of_lt hy.2 hε'_lt) (min_le_left _ _)))
        hgb1 hε0' hε_lt
    have hp2 : 0 < ε ^ 2 := pow_pos hε0 2
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp2, div_lt_iff₀ hp2]; nlinarith
  have hf' := hg_zero.add (tendsto_const_nhds (x := d2 / 2))
  simp only [zero_add] at hf'
  exact hf'.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => by
    simp only [g]; field_simp [ne_of_gt hε]; ring)

private lemma e24_sin_cos_pi_div_four_sub (ε : ℝ) :
    Real.cos (Real.pi / 4 - ε) = (Real.cos ε + Real.sin ε) / Real.sqrt 2 ∧
    Real.sin (Real.pi / 4 - ε) = (Real.cos ε - Real.sin ε) / Real.sqrt 2 ∧
    Real.cos (2 * (Real.pi / 4 - ε)) = Real.sin (2 * ε) := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhalf : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by field_simp [hs2]; linarith [hs2_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, hhalf]; field_simp [hs2]
  · rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hhalf]; field_simp [hs2]
  · rw [show 2 * (Real.pi / 4 - ε) = Real.pi / 2 - 2 * ε by ring, Real.cos_pi_div_two_sub]

set_option maxHeartbeats 800000 in
/-- **Universal All-Depth `-1/3` Anti-Scalar Duality (ALL `L = m + 1 ≥ 1`)**:
Using the product curvature identity `linkCurv_mul_identity` together with E22's
`cone_linkCurv_scalar_limit`:
1. `K_link^-(L, φ) → (4 - L²) / 3 = 1 - (L² - 1) / 3` as `φ → (π/4)⁻` (ALL `L ≥ 1`!),
2. For ALL `L ≥ 2`, `(K_link^-(L, (π/4)⁻) - 1) / (K_link^+(L, (π/4)⁻) - 1) = -1/3`! -/
theorem indefCone_universal_anti_scalar_duality (m : ℕ) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    Filter.Tendsto (linkCurv (indefConeWarp m)) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)))
      (nhds ((4 - L ^ 2) / 3)) ∧
    (1 ≤ m → ((4 - L ^ 2) / 3 - 1) / (L ^ 2 - 1) = -(1 / 3 : ℝ)) := by
  intro L
  set n : ℕ := m + 1
  have hL_eq : L = (n : ℝ) := rfl
  have hL_pos : 0 < L := by positivity
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  set a : ℝ → ℝ := fun ε => Real.cos ε + Real.sin ε
  set b : ℝ → ℝ := fun ε => Real.cos ε - Real.sin ε
  set N : ℝ → ℝ := fun ε => a ε ^ n - b ε ^ n
  set D : ℝ → ℝ := fun ε => a ε ^ n + b ε ^ n
  set q : ℝ → ℝ := fun ε => N ε / D ε
  set s2 : ℝ → ℝ := fun ε => Real.sin (2 * ε)
  set c2 : ℝ → ℝ := fun ε => Real.cos (2 * ε)
  set D' : ℝ → ℝ := fun ε => L * (a ε ^ m * b ε - b ε ^ m * a ε)
  set q' : ℝ → ℝ := fun ε => 4 * L * (a ε * b ε) ^ m / D ε ^ 2
  set q'' : ℝ → ℝ := fun ε =>
    4 * L * (((m : ℝ) * (a ε * b ε) ^ (m - 1) * (-2 * s2 ε)) * D ε -
      2 * (a ε * b ε) ^ m * D' ε) / D ε ^ 3
  have hmem_neg : Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) ∈ nhds (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ha_pos : ∀ ε ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), 0 < a ε := fun ε hε => by
    have hcp : 0 < Real.cos (Real.pi / 4 - ε) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1, Real.pi_pos]⟩
    rw [(e24_sin_cos_pi_div_four_sub ε).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
    exact hcp
  have hb_pos : ∀ ε ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), 0 < b ε := fun ε hε => by
    have hsp : 0 < Real.sin (Real.pi / 4 - ε) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.2]) (by linarith [hε.1, Real.pi_pos])
    rw [(e24_sin_cos_pi_div_four_sub ε).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
    exact hsp
  have hD_pos : ∀ ε ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), 0 < D ε := fun ε hε =>
    add_pos (pow_pos (ha_pos ε hε) n) (pow_pos (hb_pos ε hε) n)
  have hD_ev : ∀ᶠ ε in nhds (0 : ℝ), D ε ≠ 0 :=
    Filter.Eventually.mono hmem_neg fun ε hε => ne_of_gt (hD_pos ε hε)
  have ha_d : ∀ ε, HasDerivAt a (b ε) ε := fun ε =>
    ((Real.hasDerivAt_cos ε).add (Real.hasDerivAt_sin ε)).congr_deriv (by ring)
  have hb_d : ∀ ε, HasDerivAt b (-a ε) ε := fun ε =>
    ((Real.hasDerivAt_cos ε).sub (Real.hasDerivAt_sin ε)).congr_deriv (by ring)
  have hs2_d : ∀ ε, HasDerivAt s2 (2 * c2 ε) ε := fun ε =>
    ((Real.hasDerivAt_sin (2 * ε)).comp ε ((hasDerivAt_id ε).const_mul 2)).congr_deriv (by ring)
  have hc2_d : ∀ ε, HasDerivAt c2 (-2 * s2 ε) ε := fun ε =>
    ((Real.hasDerivAt_cos (2 * ε)).comp ε ((hasDerivAt_id ε).const_mul 2)).congr_deriv (by ring)
  have hD_d : ∀ ε, HasDerivAt D (D' ε) ε := fun ε => by
    have hp : HasDerivAt (fun x => a x ^ n) ((n : ℝ) * a ε ^ m * b ε) ε := by simpa [n] using (ha_d ε).pow n
    have hr : HasDerivAt (fun x => b x ^ n) ((n : ℝ) * b ε ^ m * (-a ε)) ε := by simpa [n] using (hb_d ε).pow n
    exact (hp.add hr).congr_deriv (by dsimp only [D', hL_eq]; ring)
  have hq_d : ∀ ε, D ε ≠ 0 → HasDerivAt q (q' ε) ε := fun ε hDe => by
    have hp : HasDerivAt (fun x => a x ^ n) ((n : ℝ) * a ε ^ m * b ε) ε := by simpa [n] using (ha_d ε).pow n
    have hr : HasDerivAt (fun x => b x ^ n) ((n : ℝ) * b ε ^ m * (-a ε)) ε := by simpa [n] using (hb_d ε).pow n
    have hN : HasDerivAt N ((n : ℝ) * (a ε ^ m * b ε + b ε ^ m * a ε)) ε := (hp.sub hr).congr_deriv (by ring)
    refine (hN.div (hD_d ε) hDe).congr_deriv ?_
    have hsq : a ε ^ 2 + b ε ^ 2 = 2 := by dsimp only [a, b]; nlinarith [Real.cos_sq_add_sin_sq ε]
    have hpa : a ε ^ n = a ε ^ m * a ε := by simp [n, pow_succ]
    have hpb : b ε ^ n = b ε ^ m * b ε := by simp [n, pow_succ]
    have hmp : (a ε * b ε) ^ m = a ε ^ m * b ε ^ m := mul_pow _ _ _
    change ((n : ℝ) * (a ε ^ m * b ε + b ε ^ m * a ε) * D ε - N ε * D' ε) / D ε ^ 2 =
      (4 * L * (a ε * b ε) ^ m) / D ε ^ 2
    rw [div_left_inj' (pow_ne_zero 2 hDe)]; dsimp only [N, D, D']; rw [hL_eq, hpa, hpb, hmp]
    linear_combination 2 * (n : ℝ) * a ε ^ m * b ε ^ m * hsq
  have hab_d : ∀ ε, HasDerivAt (fun x => a x * b x) (-2 * s2 ε) ε := fun ε =>
    ((ha_d ε).mul (hb_d ε)).congr_deriv (by dsimp only [a, b, s2]; rw [Real.sin_two_mul]; ring)
  have hq'_d : ∀ ε, D ε ≠ 0 → HasDerivAt q' (q'' ε) ε := fun ε hDe => by
    have hnum := ((hab_d ε).pow m).const_mul (4 * L)
    have hden : HasDerivAt (fun x => D x ^ 2) (2 * D ε * D' ε) ε := by
      simpa [mul_comm, mul_assoc] using (hD_d ε).pow 2
    exact (hnum.div hden (pow_ne_zero 2 hDe)).congr_deriv (by dsimp only [q'', Pi.pow_apply]; field_simp [hDe])
  have ha0 : a 0 = 1 := by simp [a]
  have hb0 : b 0 = 1 := by simp [b]
  have hD0 : D 0 = 2 := by simp [D, ha0, hb0]; norm_num
  have hD'0 : D' 0 = 0 := by simp [D', ha0, hb0]
  have hq0 : q 0 = 0 := by simp [q, N, ha0, hb0]
  have hq'0 : q' 0 = L := by simp [q', ha0, hb0, hD0]; ring
  have hq''0 : q'' 0 = 0 := by simp [q'', s2, ha0, hb0, hD0, hD'0]
  have hq''_d0 : HasDerivAt q'' (2 * L * (2 - L ^ 2)) 0 := by
    have hD'_d0 : HasDerivAt D' (2 * L * ((m : ℝ) - 1)) 0 :=
      ((((ha_d 0).pow m).mul (hb_d 0)).sub (((hb_d 0).pow m).mul (ha_d 0))).const_mul L
        |>.congr_deriv (by simp [ha0, hb0]; ring)
    have hu_d0 : HasDerivAt (fun x => (m : ℝ) * (a x * b x) ^ (m - 1) * (-2 * s2 x)) (-4 * (m : ℝ)) 0 := by
      have h1 : HasDerivAt (fun x => (m : ℝ) * (a x * b x) ^ (m - 1))
          ((m : ℝ) * (((m - 1 : ℕ) : ℝ) * (a 0 * b 0) ^ (m - 2) * (-2 * s2 0))) 0 :=
        ((hab_d 0).pow (m - 1)).const_mul (m : ℝ)
      have h2 : HasDerivAt (fun x => -2 * s2 x) (-4 * c2 0) 0 := ((hs2_d 0).const_mul (-2)).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by simp [s2, c2, ha0, hb0]; ring)
    have hv_d0 : HasDerivAt (fun x => (a x * b x) ^ m) 0 0 :=
      ((hab_d 0).pow m).congr_deriv (by simp [s2])
    have hs2_0 : s2 0 = 0 := by simp [s2]
    have hnum_d0 : HasDerivAt (fun x => 4 * L *
        (((m : ℝ) * (a x * b x) ^ (m - 1) * (-2 * s2 x)) * D x - 2 * (a x * b x) ^ m * D' x))
        (4 * L * (-8 * (m : ℝ) - 4 * L * ((m : ℝ) - 1))) 0 :=
      (((hu_d0.mul (hD_d 0)).sub ((hv_d0.const_mul 2).mul hD'_d0)).const_mul (4 * L)).congr_deriv
        (by rw [hs2_0, ha0, hb0, hD0, hD'0]; ring)
    have hden_d0 : HasDerivAt (fun x => D x ^ 3) 0 0 :=
      ((hD_d 0).pow 3).congr_deriv (by simp [hD'0])
    have hraw := hnum_d0.div hden_d0 (by rw [hD0]; norm_num)
    refine hraw.congr_deriv ?_
    rw [hD0]; have hLm : (m : ℝ) = L - 1 := by dsimp only [L]; push_cast; ring
    rw [hLm]; ring
  -- Taylor limits for `s2` and `q`
  have hq_o1 : Filter.Tendsto (fun ε => q ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    e24_tendsto_div_id hq0 (hq_d 0 (by rw [hD0]; norm_num) |>.congr_deriv hq'0)
  have hq_o3 : Filter.Tendsto (fun ε => (q ε - L * ε) / ε ^ 3) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (L * (2 - L ^ 2) / 3)) := by
    have h := e24_tendsto_div_cube (f := fun x => q x - L * x) (f' := fun x => q' x - L) (f'' := q'')
      (by simp [hq0]) (by simp [hq'0]) hq''0
      (hD_ev.mono fun x hx => ((hq_d x hx).sub ((hasDerivAt_id x).const_mul L)).congr_deriv (by ring))
      (hD_ev.mono fun x hx => ((hq'_d x hx).sub (hasDerivAt_const x L)).congr_deriv (by ring))
      hq''_d0
    rw [show 2 * L * (2 - L ^ 2) / 6 = L * (2 - L ^ 2) / 3 by ring] at h; exact h
  have hq'_o2 : Filter.Tendsto (fun ε => (q' ε - L) / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (L * (2 - L ^ 2))) := by
    have h := e24_tendsto_div_sq (f := fun x => q' x - L) (f' := q'')
      (by simp [hq'0]) hq''0
      (hD_ev.mono fun x hx => ((hq'_d x hx).sub (hasDerivAt_const x L)).congr_deriv (by ring))
      hq''_d0
    rw [show 2 * L * (2 - L ^ 2) / 2 = L * (2 - L ^ 2) by ring] at h; exact h
  have hs2_o1 : Filter.Tendsto (fun ε => s2 ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
    e24_tendsto_div_id (by simp [s2]) ((hs2_d 0).congr_deriv (by simp [c2]))
  have hs2_o3 : Filter.Tendsto (fun ε => (s2 ε - 2 * ε) / ε ^ 3) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(4 / 3 : ℝ))) := by
    have h := e24_tendsto_div_cube (d3 := -8) (f := fun x => s2 x - 2 * x) (f' := fun x => 2 * c2 x - 2)
      (f'' := fun x => -4 * s2 x) (by simp [s2]) (by simp [c2]) (by simp [s2])
      (Filter.Eventually.of_forall fun x => ((hs2_d x).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring))
      (Filter.Eventually.of_forall fun x => (((hc2_d x).const_mul 2).sub (hasDerivAt_const x 2)).congr_deriv (by ring))
      (((hs2_d 0).const_mul (-4)).congr_deriv (by simp [c2]; ring))
    rw [show (-8 : ℝ) / 6 = -(4 / 3 : ℝ) by norm_num] at h; exact h
  have hc2_o2 : Filter.Tendsto (fun ε => (c2 ε - 1) / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2)) := by
    have h := e24_tendsto_div_sq (d2 := -4) (f := fun x => c2 x - 1) (f' := fun x => -2 * s2 x)
      (by simp [c2]) (by simp [s2])
      (Filter.Eventually.of_forall fun x => ((hc2_d x).sub (hasDerivAt_const x 1)).congr_deriv (by ring))
      (((hs2_d 0).const_mul (-2)).congr_deriv (by simp [c2]; ring))
    rw [show (-4 : ℝ) / 2 = (-2 : ℝ) by norm_num] at h; exact h
  have hioo_0 : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4))
  have hsq_ne_ev : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), s2 ε ≠ 0 ∧ q ε ≠ 0 := fun ε hε => by
    have hap := ha_pos ε ⟨by linarith [hε.1, Real.pi_pos], hε.2⟩
    have hbp := hb_pos ε ⟨by linarith [hε.1, Real.pi_pos], hε.2⟩
    have hblt : b ε < a ε := by
      have hsp : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
      dsimp only [a, b]; linarith
    exact ⟨ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1]) (by linarith [hε.2, Real.pi_pos])),
      ne_of_gt (div_pos (sub_pos.mpr (pow_lt_pow_left₀ hblt (le_of_lt hbp) (by omega)))
        (add_pos (pow_pos hap n) (pow_pos hbp n)))⟩
  -- Compute `(h'/h) / ε → (L² - 4) / 3` and `ε * (f'/f) → 1`, where `f * h = (2/L) sin(2ε)`!
  have hlog_h_lim : Filter.Tendsto
      (fun ε => (2 * q ε * c2 ε - s2 ε * q' ε) / (2 * s2 ε * q ε * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((L ^ 2 - 4) / 3)) := by
    have hnum_lim : Filter.Tendsto
        (fun ε => (2 * q ε * c2 ε - s2 ε * q' ε) / ε ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * L * (L ^ 2 - 4) / 3)) := by
      have hid : ∀ ε : ℝ, ε ≠ 0 →
          (2 * q ε * c2 ε - s2 ε * q' ε) / ε ^ 3 =
          2 * ((q ε - L * ε) / ε ^ 3) * c2 ε + 2 * L * ((c2 ε - 1) / ε ^ 2) -
          ((s2 ε - 2 * ε) / ε ^ 3) * q' ε - 2 * ((q' ε - L) / ε ^ 2) := fun ε hε => by
        field_simp [hε]; ring
      have hc2_t : Filter.Tendsto c2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa [c2] using ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hq'_t : Filter.Tendsto q' (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
        have := (hq'_d 0 (by rw [hD0]; norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [hq'0] using this
      have ht := (((hq_o3.const_mul 2).mul hc2_t).add (hc2_o2.const_mul (2 * L))
        |>.sub (hs2_o3.mul hq'_t)).sub (hq'_o2.const_mul 2)
      refine (ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε =>
        (hid ε (ne_of_gt hε)).symm)).trans ?_
      have heq : 2 * (L * (2 - L ^ 2) / 3) * 1 + 2 * L * (-2) - -(4 / 3) * L - 2 * (L * (2 - L ^ 2)) =
          4 * L * (L ^ 2 - 4) / 3 := by ring
      rw [heq]
    have hden_lim : Filter.Tendsto (fun ε => 2 * (s2 ε / ε) * (q ε / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * L)) := by
      simpa [mul_assoc, show (2 : ℝ) * (2 * L) = 4 * L by ring] using (hs2_o1.const_mul 2).mul hq_o1
    have hdiv := hnum_lim.div hden_lim (by positivity)
    rw [show 4 * L * (L ^ 2 - 4) / 3 / (4 * L) = (L ^ 2 - 4) / 3 by field_simp [hL_ne]] at hdiv
    exact hdiv.congr' (Filter.Eventually.mono hioo_0 fun ε hε => by
      have hεne : ε ≠ 0 := ne_of_gt hε.1
      rcases hsq_ne_ev ε hε with ⟨hs2ne, hqne⟩
      dsimp only [Pi.div_apply]; field_simp [hεne, hs2ne, hqne])
  have hlog_f_lim : Filter.Tendsto
      (fun ε => ε * (2 * q ε * c2 ε + s2 ε * q' ε) / (2 * s2 ε * q ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hq'_t : Filter.Tendsto q' (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      simpa [hq'0] using (hq'_d 0 (by rw [hD0]; norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc2_t : Filter.Tendsto c2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [c2] using ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hnum := ((hq_o1.const_mul 2).mul hc2_t).add (hs2_o1.mul hq'_t)
    have hden := (hs2_o1.const_mul 2).mul hq_o1
    have hdiv := hnum.div hden (by positivity)
    rw [show (2 * L * 1 + 2 * L) / (2 * 2 * L) = 1 by field_simp [hL_ne]; ring] at hdiv
    exact hdiv.congr' (Filter.Eventually.mono hioo_0 fun ε hε => by
      have hεne : ε ≠ 0 := ne_of_gt hε.1
      rcases hsq_ne_ev ε hε with ⟨hs2ne, hqne⟩
      dsimp only [Pi.div_apply]; field_simp [hεne, hs2ne, hqne])
  -- Apply `linkCurv_mul_identity` on `φ = π/4 - ε` as `ε → 0⁺`!
  have hprod_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      linkCurv (indefConeWarp m) (Real.pi / 4 - ε) =
        4 - linkCurv (coneWarp m) (Real.pi / 4 - ε) +
        2 * ((ε * (2 * q ε * c2 ε + s2 ε * q' ε) / (2 * s2 ε * q ε)) *
          ((2 * q ε * c2 ε - s2 ε * q' ε) / (2 * s2 ε * q ε * ε))) := by
    filter_upwards [hioo_0] with ε hε
    set φ := Real.pi / 4 - ε with hφ_def
    have hφ0 : 0 < φ := by linarith [hφ_def, hε.2]
    have hφpi : φ < Real.pi / 4 := by linarith [hφ_def, hε.1]
    have hmem_φ : Set.Ioo 0 (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
    have hf_ev : ∀ᶠ x in nhds φ, DifferentiableAt ℝ (coneWarp m) x ∧ coneWarp m x ≠ 0 := by
      filter_upwards [hmem_φ] with x hx
      have hc2_p : 0 < coneWarpSq m x := coneWarpSq_pos m hx.1 hx.2
      have hev : coneWarp m =ᶠ[nhds x] fun t =>
          Real.sqrt ((2 / L) * Real.cos (2 * t) * (Real.cos t ^ n - Real.sin t ^ n) /
            (Real.cos t ^ n + Real.sin t ^ n)) :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun t ht => by
          unfold coneWarp; rw [coneWarpSq_eq_cos_two_mul m ht.1 ht.2]
      have hcd : ContDiffAt ℝ 2 (fun t =>
          Real.sqrt ((2 / L) * Real.cos (2 * t) * (Real.cos t ^ n - Real.sin t ^ n) /
            (Real.cos t ^ n + Real.sin t ^ n))) x := by
        have hcp : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
        have hsp : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
        have hdp : Real.cos x ^ n + Real.sin x ^ n ≠ 0 := ne_of_gt (by positivity)
        have hsqp : 0 < (2 / L) * Real.cos (2 * x) * (Real.cos x ^ n - Real.sin x ^ n) /
            (Real.cos x ^ n + Real.sin x ^ n) := by
          rwa [← coneWarpSq_eq_cos_two_mul m hx.1 hx.2]
        refine (Real.contDiffAt_sqrt (ne_of_gt hsqp)).comp x ?_
        exact ((((contDiffAt_const (c := 2 / L)).mul ((Real.contDiff_cos.contDiffAt.comp x ((contDiffAt_const (c := (2 : ℝ))).mul contDiffAt_id)))).mul
          ((Real.contDiff_cos.contDiffAt.pow n).sub (Real.contDiff_sin.contDiffAt.pow n))).div
          ((Real.contDiff_cos.contDiffAt.pow n).add (Real.contDiff_sin.contDiffAt.pow n)) hdp)
      exact ⟨((hcd.congr_of_eventuallyEq hev).differentiableAt (by norm_num)), ne_of_gt (Real.sqrt_pos.mpr hc2_p)⟩
    have hf2 : DifferentiableAt ℝ (deriv (coneWarp m)) φ := by
      have hcp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
      have hdp : Real.cos φ ^ n + Real.sin φ ^ n ≠ 0 := ne_of_gt (by positivity)
      have hsqp : 0 < (2 / L) * Real.cos (2 * φ) * (Real.cos φ ^ n - Real.sin φ ^ n) /
          (Real.cos φ ^ n + Real.sin φ ^ n) := by
        rw [← coneWarpSq_eq_cos_two_mul m hφ0 hφpi]; exact coneWarpSq_pos m hφ0 hφpi
      have hcd : ContDiffAt ℝ 2 (coneWarp m) φ :=
        ((Real.contDiffAt_sqrt (ne_of_gt hsqp)).comp φ
          ((((contDiffAt_const (c := 2 / L)).mul ((Real.contDiff_cos.contDiffAt.comp φ ((contDiffAt_const (c := (2 : ℝ))).mul contDiffAt_id)))).mul
            ((Real.contDiff_cos.contDiffAt.pow n).sub (Real.contDiff_sin.contDiffAt.pow n))).div
            ((Real.contDiff_cos.contDiffAt.pow n).add (Real.contDiff_sin.contDiffAt.pow n)) hdp)).congr_of_eventuallyEq
          (Filter.Eventually.mono hmem_φ fun t ht => by
            dsimp only [Function.comp_apply, id]; unfold coneWarp; rw [coneWarpSq_eq_cos_two_mul m ht.1 ht.2])
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp φ
        ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hh_ev : ∀ᶠ x in nhds φ, DifferentiableAt ℝ (indefConeWarp m) x ∧ indefConeWarp m x ≠ 0 := by
      filter_upwards [hmem_φ] with x hx
      rcases e24_indef_c2_on_Ioo m hx.1 hx.2 with ⟨hc2, hp⟩
      exact ⟨hc2.differentiableAt (by norm_num), ne_of_gt hp⟩
    have hh2 : DifferentiableAt ℝ (deriv (indefConeWarp m)) φ :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp φ
        (((e24_indef_c2_on_Ioo m hφ0 hφpi).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hp_eq : ∀ᶠ x in nhds φ, coneWarp m x * indefConeWarp m x = (2 / L) * Real.cos (2 * x) :=
      Filter.Eventually.mono hmem_φ fun x hx => indefCone_twin_product_identity m hx.1 hx.2
    have hmul := linkCurv_mul_identity hf_ev hh_ev hp_eq hf2 hh2
    have hkp : linkCurv (fun x => (2 / L) * Real.cos (2 * x)) φ = 4 := by
      have hd1 : ∀ x, deriv (fun t => (2 / L) * Real.cos (2 * t)) x = -(4 / L) * Real.sin (2 * x) :=
        fun x => (((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul (2 / L)).deriv.trans (by ring)
      have hd2 : deriv (deriv (fun t => (2 / L) * Real.cos (2 * t))) φ = -(8 / L) * Real.cos (2 * φ) := by
        rw [show deriv (fun t => (2 / L) * Real.cos (2 * t)) = fun x => -(4 / L) * Real.sin (2 * x) from funext hd1]
        exact (((Real.hasDerivAt_sin (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)).const_mul (-(4 / L))).deriv.trans (by ring)
      unfold linkCurv; rw [hd2]
      have hc2_ne : Real.cos (2 * φ) ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      field_simp [hL_ne, hc2_ne]; ring
    -- Compute `deriv (coneWarp m) φ / coneWarp m φ` and `deriv (indefConeWarp m) φ / indefConeWarp m φ` in terms of `s2, c2, q, q'`
    have hq_pos : 0 < q ε := by
      have hap := ha_pos ε ⟨by linarith [hε.1], hε.2⟩
      have hbp := hb_pos ε ⟨by linarith [hε.1], hε.2⟩
      have hblt : b ε < a ε := by
        have hsp : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
        dsimp only [a, b]; linarith
      exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hblt (le_of_lt hbp) (by omega))) (add_pos (pow_pos hap n) (pow_pos hbp n))
    have hq_ne : q ε ≠ 0 := ne_of_gt hq_pos
    have hs2_ne : s2 ε ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1]) (by linarith [hε.2, Real.pi_pos]))
    have hD_ne : D ε ≠ 0 := ne_of_gt (hD_pos ε ⟨by linarith [hε.1], hε.2⟩)
    have hfsq_at : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
        coneWarpSq m (Real.pi / 4 - t) = (2 / L) * (s2 t * q t) := fun t ht => by
      rw [coneWarpSq_eq_cos_two_mul m (by linarith [ht.2]) (by linarith [ht.1])]
      rcases e24_sin_cos_pi_div_four_sub t with ⟨hc, hs, hc2⟩
      rw [hc, hs, hc2, div_pow, div_pow]
      have hsp : Real.sqrt 2 ^ n ≠ 0 := pow_ne_zero n (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      dsimp only [s2, q, N, D, a, b]; field_simp [hsp]; dsimp only [L, n]; ring
    have hhsq_at : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
        indefConeWarpSq m (Real.pi / 4 - t) = (2 / L) * (s2 t / q t) := fun t ht => by
      rw [indefConeWarpSq_eq_cos_two_mul m (by linarith [ht.2]) (by linarith [ht.1])]
      rcases e24_sin_cos_pi_div_four_sub t with ⟨hc, hs, hc2⟩
      rw [hc, hs, hc2, div_pow, div_pow]
      have hsp : Real.sqrt 2 ^ n ≠ 0 := pow_ne_zero n (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      dsimp only [s2, q, N, D, a, b]; field_simp [hsp]; dsimp only [L, n]; ring
    have hlog_f : deriv (coneWarp m) φ / coneWarp m φ =
        -(2 * q ε * c2 ε + s2 ε * q' ε) / (2 * s2 ε * q ε) := by
      have hg_d : HasDerivAt (fun t => coneWarpSq m (Real.pi / 4 - t))
          ((2 / L) * (2 * c2 ε * q ε + s2 ε * q' ε)) ε :=
        (((hs2_d ε).mul (hq_d ε hD_ne)).const_mul (2 / L)).congr_of_eventuallyEq
          (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hε) fun t ht => by
            dsimp only [Pi.mul_apply]; exact (hfsq_at t ht).symm)
      have hcomp_d : HasDerivAt (coneWarpSq m) (-((2 / L) * (2 * c2 ε * q ε + s2 ε * q' ε))) φ := by
        have hlin : HasDerivAt (fun x => Real.pi / 4 - x) (-1) φ :=
          ((hasDerivAt_id φ).const_sub (Real.pi / 4)).congr_deriv (by ring)
        have hg_d' : HasDerivAt (fun t => coneWarpSq m (Real.pi / 4 - t))
            ((2 / L) * (2 * c2 ε * q ε + s2 ε * q' ε)) (Real.pi / 4 - φ) := by
          rw [show Real.pi / 4 - φ = ε by dsimp only [φ]; ring]; exact hg_d
        refine ((hg_d'.comp φ hlin).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by
            dsimp only [Function.comp_apply]
            rw [show Real.pi / 4 - (Real.pi / 4 - x) = x by ring])).congr_deriv (by ring)
      have hf_d : HasDerivAt (coneWarp m)
          (-((2 / L) * (2 * c2 ε * q ε + s2 ε * q' ε)) / (2 * coneWarp m φ)) φ := by
        unfold coneWarp
        exact (hcomp_d.sqrt (ne_of_gt (coneWarpSq_pos m hφ0 hφpi))).congr_deriv (by ring)
      rw [hf_d.deriv]
      have hsq : coneWarp m φ ^ 2 = (2 / L) * (s2 ε * q ε) := by
        unfold coneWarp; rw [Real.sq_sqrt (le_of_lt (coneWarpSq_pos m hφ0 hφpi)), hfsq_at ε hε]
      have hne_f : coneWarp m φ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (coneWarpSq_pos m hφ0 hφpi))
      rw [div_div, show 2 * coneWarp m φ * coneWarp m φ = 2 * coneWarp m φ ^ 2 by ring, hsq]
      field_simp [hL_ne, hs2_ne, hq_ne]; ring
    have hlog_h : deriv (indefConeWarp m) φ / indefConeWarp m φ =
        -(2 * q ε * c2 ε - s2 ε * q' ε) / (2 * s2 ε * q ε) := by
      have hg_d : HasDerivAt (fun t => indefConeWarpSq m (Real.pi / 4 - t))
          ((2 / L) * ((2 * c2 ε * q ε - s2 ε * q' ε) / q ε ^ 2)) ε :=
        (((hs2_d ε).div (hq_d ε hD_ne) hq_ne).const_mul (2 / L)).congr_of_eventuallyEq
          (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hε) fun t ht => by
            dsimp only [Pi.div_apply]; exact (hhsq_at t ht).symm)
      have hcomp_d : HasDerivAt (indefConeWarpSq m)
          (-((2 / L) * ((2 * c2 ε * q ε - s2 ε * q' ε) / q ε ^ 2))) φ := by
        have hlin : HasDerivAt (fun x => Real.pi / 4 - x) (-1) φ :=
          ((hasDerivAt_id φ).const_sub (Real.pi / 4)).congr_deriv (by ring)
        have hg_d' : HasDerivAt (fun t => indefConeWarpSq m (Real.pi / 4 - t))
            ((2 / L) * ((2 * c2 ε * q ε - s2 ε * q' ε) / q ε ^ 2)) (Real.pi / 4 - φ) := by
          rw [show Real.pi / 4 - φ = ε by dsimp only [φ]; ring]; exact hg_d
        refine ((hg_d'.comp φ hlin).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by
            dsimp only [Function.comp_apply]
            rw [show Real.pi / 4 - (Real.pi / 4 - x) = x by ring])).congr_deriv (by ring)
      have hh_d : HasDerivAt (indefConeWarp m)
          (-((2 / L) * ((2 * c2 ε * q ε - s2 ε * q' ε) / q ε ^ 2)) / (2 * indefConeWarp m φ)) φ := by
        unfold indefConeWarp
        exact (hcomp_d.sqrt (ne_of_gt (indefConeWarpSq_pos m hφ0 hφpi))).congr_deriv (by ring)
      rw [hh_d.deriv]
      have hsq : indefConeWarp m φ ^ 2 = (2 / L) * (s2 ε / q ε) := by
        unfold indefConeWarp; rw [Real.sq_sqrt (le_of_lt (indefConeWarpSq_pos m hφ0 hφpi)), hhsq_at ε hε]
      rw [div_div, show 2 * indefConeWarp m φ * indefConeWarp m φ = 2 * indefConeWarp m φ ^ 2 by ring, hsq]
      field_simp [hL_ne, hs2_ne, hq_ne]; ring
    rw [hkp, hlog_f, hlog_h] at hmul
    have hεne : ε ≠ 0 := ne_of_gt hε.1
    have hprod_eq : (-(2 * q ε * c2 ε + s2 ε * q' ε) / (2 * s2 ε * q ε)) *
        (-(2 * q ε * c2 ε - s2 ε * q' ε) / (2 * s2 ε * q ε)) =
        (ε * (2 * q ε * c2 ε + s2 ε * q' ε) / (2 * s2 ε * q ε)) *
        ((2 * q ε * c2 ε - s2 ε * q' ε) / (2 * s2 ε * q ε * ε)) := by
      field_simp [hεne, hs2_ne, hq_ne]; ring
    linarith [hmul, hprod_eq]
  have hsub_tendsto : Filter.Tendsto (fun ε : ℝ => Real.pi / 4 - ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := Real.pi / 4)).sub h0
    · filter_upwards [self_mem_nhdsWithin] with ε hε; change Real.pi / 4 - ε < Real.pi / 4; linarith [show 0 < ε from hε]
  have hkplus_lim := (cone_linkCurv_scalar_limit m).1.comp hsub_tendsto
  have hcomb_lim : Filter.Tendsto (fun ε => linkCurv (indefConeWarp m) (Real.pi / 4 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 - L ^ 2) / 3)) := by
    have ht := ((tendsto_const_nhds (x := (4 : ℝ))).sub hkplus_lim).add
      ((hlog_f_lim.mul hlog_h_lim).const_mul 2)
    rw [show 4 - L ^ 2 + 2 * (1 * ((L ^ 2 - 4) / 3)) = (4 - L ^ 2) / 3 by ring] at ht
    exact ht.congr' (hprod_ev.mono fun ε h => h.symm)
  have hlim_final : Filter.Tendsto (linkCurv (indefConeWarp m))
      (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds ((4 - L ^ 2) / 3)) := by
    have hmap : Filter.Tendsto (fun φ : ℝ => Real.pi / 4 - φ)
        (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Filter.Tendsto (fun φ : ℝ => φ) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds (Real.pi / 4)) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := Real.pi / 4)).sub h0
      · filter_upwards [self_mem_nhdsWithin] with φ hφ; change 0 < Real.pi / 4 - φ; linarith [show φ < Real.pi / 4 from hφ]
    exact (hcomb_lim.comp hmap).congr fun φ => by dsimp only [Function.comp_apply]; congr 1; ring
  refine ⟨hlim_final, fun hm1 => ?_⟩
  have hL2_ne : L ^ 2 - 1 ≠ 0 := by
    have hL2 : (2 : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast (by omega : 2 ≤ m + 1)
    nlinarith
  field_simp [hL2_ne]; ring

/-- **All-Depth Rank-1 Saturation (`K_link^-(L, 0⁺) = 2`, ALL `L ≥ 3`) & Universal Sign Flip**:
For every `L = m + 1 ≥ 3`, the indefinite cone has `K_link^-(L, φ) → 2 > 1` near rank-1 (`φ → 0⁺`)
and `K_link^-(L, φ) → (4 - L²)/3 < 1` near anti-scalar (`φ → (π/4)⁻`), forcing an exact zero
`∃ φ* ∈ (0, π/4), K_cone^-(m, r, φ*) = 0`! -/
theorem indefCone_rank1_limit_and_sign_flip {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    Filter.Tendsto (linkCurv (indefConeWarp m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
    ∃ φstar ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      (linkCurv (indefConeWarp m) φstar - 1) / (L * r ^ 2) = 0 := by
  intro L
  set n : ℕ := m + 1
  have hL_pos : 0 < L := by positivity
  set q : ℝ → ℝ := fun x => (Real.cos x ^ n + Real.sin x ^ n) / (Real.cos x ^ n - Real.sin x ^ n)
  set q' : ℝ → ℝ := fun x => 2 * L * (Real.cos x * Real.sin x) ^ m /
    (Real.cos x ^ n - Real.sin x ^ n) ^ 2
  set q'' : ℝ → ℝ := fun x =>
    2 * L * ((m : ℝ) * (Real.cos x * Real.sin x) ^ (m - 1) * Real.cos (2 * x) *
        (Real.cos x ^ n - Real.sin x ^ n) -
      2 * (Real.cos x * Real.sin x) ^ m *
        (-(L : ℝ) * Real.cos x ^ m * Real.sin x - (L : ℝ) * Real.sin x ^ m * Real.cos x)) /
    (Real.cos x ^ n - Real.sin x ^ n) ^ 3
  set h : ℝ → ℝ := indefConeWarpSqSmooth m
  set h' : ℝ → ℝ := fun x => (2 / L) * (-2 * Real.sin (2 * x) * q x + Real.cos (2 * x) * q' x)
  set h'' : ℝ → ℝ := fun x => (2 / L) * (-4 * Real.cos (2 * x) * q x -
    4 * Real.sin (2 * x) * q' x + Real.cos (2 * x) * q'' x)
  set Kexpr : ℝ → ℝ := fun x => (h' x ^ 2 - 2 * h x * h'' x) / (4 * h x ^ 2)
  have hmem_0 : Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) ∈ nhds (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hden_ne : ∀ x ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), Real.cos x ^ n - Real.sin x ^ n ≠ 0 :=
    fun x hx => by
      have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      have hlt : Real.sin x < Real.cos x := by
        have := Real.strictMonoOn_tan ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
        rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, div_lt_one hc] at this; exact this
      by_cases hsn : 0 ≤ Real.sin x
      · exact ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀ hlt hsn (by omega)))
      · have hs_neg : Real.sin x < 0 := lt_of_not_ge hsn
        have habs : |Real.sin x| < Real.cos x := by
          rw [abs_of_neg hs_neg]
          have := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩ hx.1
          rw [Real.tan_neg, Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
          linarith
        have hp : Real.sin x ^ n ≤ |Real.sin x| ^ n := by rw [← abs_pow]; exact le_abs_self _
        have hplt : |Real.sin x| ^ n < Real.cos x ^ n := pow_lt_pow_left₀ habs (abs_nonneg _) (by omega)
        exact ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hp hplt))
  have hD_d : ∀ x, HasDerivAt (fun t => Real.cos t ^ n - Real.sin t ^ n)
      (-(L : ℝ) * Real.cos x ^ m * Real.sin x - (L : ℝ) * Real.sin x ^ m * Real.cos x) x := fun x =>
    (((Real.hasDerivAt_cos x).pow n).sub ((Real.hasDerivAt_sin x).pow n)).congr_deriv (by simp [L, n]; ring)
  have hq_d : ∀ x, Real.cos x ^ n - Real.sin x ^ n ≠ 0 → HasDerivAt q (q' x) x := fun x hde => by
    have hN : HasDerivAt (fun t => Real.cos t ^ n + Real.sin t ^ n)
        (-(L : ℝ) * Real.cos x ^ m * Real.sin x + (L : ℝ) * Real.sin x ^ m * Real.cos x) x :=
      (((Real.hasDerivAt_cos x).pow n).add ((Real.hasDerivAt_sin x).pow n)).congr_deriv (by simp [L, n]; ring)
    refine (hN.div (hD_d x) hde).congr_deriv ?_
    dsimp only [q']; rw [div_left_inj' (pow_ne_zero 2 hde)]
    have hcp : Real.cos x ^ n = Real.cos x ^ m * Real.cos x := by simp [n, pow_succ]
    have hsp : Real.sin x ^ n = Real.sin x ^ m * Real.sin x := by simp [n, pow_succ]
    rw [hcp, hsp, mul_pow]
    linear_combination 2 * L * Real.cos x ^ m * Real.sin x ^ m * Real.cos_sq_add_sin_sq x
  have hq'_d : ∀ x, Real.cos x ^ n - Real.sin x ^ n ≠ 0 → HasDerivAt q' (q'' x) x := fun x hde => by
    have hcs : HasDerivAt (fun t => Real.cos t * Real.sin t) (Real.cos (2 * x)) x :=
      ((Real.hasDerivAt_cos x).mul (Real.hasDerivAt_sin x)).congr_deriv (by rw [Real.cos_two_mul']; ring)
    have hnum := (hcs.pow m).const_mul (2 * L)
    have hden : HasDerivAt (fun t => (Real.cos t ^ n - Real.sin t ^ n) ^ 2)
        (2 * (Real.cos x ^ n - Real.sin x ^ n) *
          (-(L : ℝ) * Real.cos x ^ m * Real.sin x - (L : ℝ) * Real.sin x ^ m * Real.cos x)) x := by
      simpa [mul_comm, mul_assoc] using (hD_d x).pow 2
    exact (hnum.div hden (pow_ne_zero 2 hde)).congr_deriv (by dsimp only [q'', Pi.pow_apply]; field_simp [hde])
  have hh_d : ∀ x, Real.cos x ^ n - Real.sin x ^ n ≠ 0 → HasDerivAt h (h' x) x := fun x hde => by
    have hc2 : HasDerivAt (fun t => Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x :=
      ((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    refine (((hc2.mul (hq_d x hde)).const_mul (2 / L)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by dsimp only [Pi.mul_apply, h, q, indefConeWarpSqSmooth, L, n]; ring)).congr_deriv
      (by dsimp only [h'])
  have hh'_d : ∀ x, Real.cos x ^ n - Real.sin x ^ n ≠ 0 → HasDerivAt h' (h'' x) x := fun x hde => by
    have hs2 : HasDerivAt (fun t => Real.sin (2 * t)) (2 * Real.cos (2 * x)) x :=
      ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    have hc2 : HasDerivAt (fun t => Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x :=
      ((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    exact ((((hs2.const_mul (-2)).mul (hq_d x hde)).add (hc2.mul (hq'_d x hde))).const_mul (2 / L)).congr_deriv
      (by dsimp only [h'']; ring)
  have hKeq : ∀ φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), linkCurv (indefConeWarp m) φ = Kexpr φ := by
    intro φ hφ
    have hmem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds hφ
    have hev : indefConeWarp m =ᶠ[nhds φ] fun x => Real.sqrt (h x) :=
      Filter.Eventually.mono hmem fun x hx => by unfold indefConeWarp; rw [indefConeWarpSq_eq_cos_two_mul m hx.1 hx.2]; rfl
    unfold linkCurv; rw [hev.deriv.deriv_eq, hev.self_of_nhds]
    have hd1 : ∀ᶠ x in nhds φ, HasDerivAt h (h' x) x ∧ 0 < h x :=
      Filter.Eventually.mono hmem fun x hx =>
        ⟨hh_d x (hden_ne x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩),
          by rw [show h x = indefConeWarpSq m x from (indefConeWarpSq_eq_cos_two_mul m hx.1 hx.2).symm]; exact indefConeWarpSq_pos m hx.1 hx.2⟩
    exact e24_linkCurv_sqrt hd1.self_of_nhds.2 hd1 (hh'_d φ (hden_ne φ ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩))
  have hm0 : m ≠ 0 := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  have hL0 : n ≠ 0 := by omega
  have hq0 : q 0 = 1 := by simp [q, zero_pow hL0]
  have hq'0 : q' 0 = 0 := by simp [q', zero_pow hm0]
  have hq''0 : q'' 0 = 0 := by simp [q'', zero_pow hm0, zero_pow hm1]
  have hh0 : h 0 = 2 / L := by simp [h, indefConeWarpSqSmooth, L]
  have hh'0 : h' 0 = 0 := by simp [h', hq0, hq'0]
  have hh''0 : h'' 0 = -8 / L := by simp [h'', hq0, hq'0, hq''0]; ring
  have hK0 : Kexpr 0 = 2 := by dsimp only [Kexpr]; rw [hh0, hh'0, hh''0]; field_simp [ne_of_gt hL_pos]; ring
  have hK_cont : ContinuousAt Kexpr 0 := by
    have hd0 : Real.cos 0 ^ n - Real.sin 0 ^ n ≠ 0 := by simp [zero_pow hL0]
    have hq_c : ContinuousAt q 0 := (hq_d 0 hd0).continuousAt
    have hq'_c : ContinuousAt q' 0 := (hq'_d 0 hd0).continuousAt
    have hq''_c : ContinuousAt q'' 0 := by
      have hsub := (Real.continuous_cos.pow n).sub (Real.continuous_sin.pow n)
      have hcs := Real.continuous_cos.mul Real.continuous_sin
      have hcos2 : Continuous (fun x : ℝ => Real.cos (2 * x)) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
      refine (continuous_const.mul
        ((((continuous_const.mul (hcs.pow (m - 1))).mul hcos2).mul hsub).sub
          ((continuous_const.mul (hcs.pow m)).mul
            (((continuous_const.mul (Real.continuous_cos.pow m)).mul Real.continuous_sin).sub
              ((continuous_const.mul (Real.continuous_sin.pow m)).mul Real.continuous_cos))))).continuousAt.div
        (hsub.pow 3).continuousAt (pow_ne_zero 3 hd0)
    have hh_c : ContinuousAt h 0 := (hh_d 0 hd0).continuousAt
    have hh'_c : ContinuousAt h' 0 := (hh'_d 0 hd0).continuousAt
    have hcos2_c : Continuous (fun x : ℝ => Real.cos (2 * x)) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsin2_c : Continuous (fun x : ℝ => Real.sin (2 * x)) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hh''_c : ContinuousAt h'' 0 := continuousAt_const.mul
      ((((continuousAt_const.mul hcos2_c.continuousAt).mul hq_c).sub
        ((continuousAt_const.mul hsin2_c.continuousAt).mul hq'_c)).add
        (hcos2_c.continuousAt.mul hq''_c))
    exact ((hh'_c.pow 2).sub ((continuousAt_const.mul hh_c).mul hh''_c)).div
      (continuousAt_const.mul (hh_c.pow 2)) (by rw [hh0]; positivity)
  have hlim1 : Filter.Tendsto (linkCurv (indefConeWarp m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
    (by simpa only [hK0] using hK_cont.tendsto.mono_left nhdsWithin_le_nhds :
      Filter.Tendsto Kexpr (nhdsWithin 0 (Set.Ioi 0)) (nhds 2)).congr'
      (Filter.Eventually.mono (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4)))
        fun φ hφ => (hKeq φ hφ).symm)
  -- Universal sign flip via IVT between `φ₁` near `0⁺` (`K_link > 1`) and `φ₂` near `(π/4)⁻` (`K_link < 1`)
  have hlim2 := (indefCone_universal_anti_scalar_duality m).1
  have hanti_lt1 : (4 - L ^ 2) / 3 < 1 := by
    have : (3 : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast (by omega : 3 ≤ m + 1)
    nlinarith
  have hev1 : ∀ᶠ φ in nhdsWithin (0 : ℝ) (Set.Ioi 0), φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) ∧ 1 < linkCurv (indefConeWarp m) φ :=
    Filter.Eventually.and (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4)))
      (hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  have hioo_pi4 : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)) := by
    rw [show Set.Ioo (0 : ℝ) (Real.pi / 4) = Set.Ioi 0 ∩ Set.Iio (Real.pi / 4) from rfl]
    exact Filter.inter_mem
      (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show (0 : ℝ) < Real.pi / 4 by positivity)))
      self_mem_nhdsWithin
  have hev2 : ∀ᶠ φ in nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)),
      φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) ∧ linkCurv (indefConeWarp m) φ < 1 :=
    Filter.Eventually.and hioo_pi4 (hlim2.eventually (Iio_mem_nhds hanti_lt1))
  rcases (Filter.Eventually.exists hev1) with ⟨φ₁, hφ₁_mem, hφ₁_gt⟩
  have hev2' : ∀ᶠ φ in nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)),
      φ₁ < φ ∧ φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) ∧ linkCurv (indefConeWarp m) φ < 1 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hφ₁_mem.2)) hev2
  rcases (Filter.Eventually.exists hev2') with ⟨φ₂, hφ₁₂, hφ₂_mem, hφ₂_lt⟩
  have hcont_K : ContinuousOn Kexpr (Set.Icc φ₁ φ₂) := fun x hx => by
    have hxin : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨lt_of_lt_of_le hφ₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hφ₂_mem.2⟩
    have hdx : Real.cos x ^ n - Real.sin x ^ n ≠ 0 := hden_ne x ⟨by linarith [hxin.1, Real.pi_pos], hxin.2⟩
    have hsub := (Real.continuous_cos.pow n).sub (Real.continuous_sin.pow n)
    have hcs := Real.continuous_cos.mul Real.continuous_sin
    have hcos2 : Continuous (fun x : ℝ => Real.cos (2 * x)) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsin2 : Continuous (fun x : ℝ => Real.sin (2 * x)) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hq_c : ContinuousAt q x := (hq_d x hdx).continuousAt
    have hq'_c : ContinuousAt q' x := (hq'_d x hdx).continuousAt
    have hq''_c : ContinuousAt q'' x :=
      (continuous_const.mul
        ((((continuous_const.mul (hcs.pow (m - 1))).mul hcos2).mul hsub).sub
          ((continuous_const.mul (hcs.pow m)).mul
            (((continuous_const.mul (Real.continuous_cos.pow m)).mul Real.continuous_sin).sub
              ((continuous_const.mul (Real.continuous_sin.pow m)).mul Real.continuous_cos))))).continuousAt.div
        (hsub.pow 3).continuousAt (pow_ne_zero 3 hdx)
    have hh_c : ContinuousAt h x := (hh_d x hdx).continuousAt
    have hh'_c : ContinuousAt h' x := (hh'_d x hdx).continuousAt
    have hh''_c : ContinuousAt h'' x := continuousAt_const.mul
      ((((continuousAt_const.mul hcos2.continuousAt).mul hq_c).sub
        ((continuousAt_const.mul hsin2.continuousAt).mul hq'_c)).add
        (hcos2.continuousAt.mul hq''_c))
    have hhp : 0 < h x := by
      rw [show h x = indefConeWarpSq m x from (indefConeWarpSq_eq_cos_two_mul m hxin.1 hxin.2).symm]
      exact indefConeWarpSq_pos m hxin.1 hxin.2
    exact (((hh'_c.pow 2).sub ((continuousAt_const.mul hh_c).mul hh''_c)).div
      (continuousAt_const.mul (hh_c.pow 2)) (by positivity : 4 * h x ^ 2 ≠ 0)).continuousWithinAt
  have hmem_ivt : (1 : ℝ) ∈ Set.Icc (Kexpr φ₂) (Kexpr φ₁) := by
    rw [← hKeq φ₁ hφ₁_mem, ← hKeq φ₂ hφ₂_mem]; exact ⟨le_of_lt hφ₂_lt, le_of_lt hφ₁_gt⟩
  rcases intermediate_value_Icc' (le_of_lt hφ₁₂) hcont_K hmem_ivt with ⟨φs, hφs, hKval⟩
  have hφs_in : φs ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨lt_of_lt_of_le hφ₁_mem.1 hφs.1, lt_of_le_of_lt hφs.2 hφ₂_mem.2⟩
  refine ⟨hlim1, φs, hφs_in, ?_⟩
  rw [hKeq φs hφs_in, hKval]; norm_num

/-! ### 4. Infinite-Depth Outer Limit & `cothScaled` Boundary-Layer Soliton -/

/-- Closed-form curvature of the positive boundary-layer soliton `g(s) = √(s tanh s)`:
`K_g(s) = 1/(4s²) + (2 cosh(2s) - 1)/sinh²(2s) - 1/(s sinh(2s))`. -/
noncomputable def solitonKPlus (s : ℝ) : ℝ :=
  1 / (4 * s ^ 2) + (2 * Real.cosh (2 * s) - 1) / Real.sinh (2 * s) ^ 2 - 1 / (s * Real.sinh (2 * s))

/-- Closed-form curvature of the indefinite boundary-layer soliton `h(s) = √(cothScaled s)`:
`K_h(s) = 1/(4s²) - (2 cosh(2s) + 1)/sinh²(2s) + 1/(s sinh(2s))`. -/
noncomputable def solitonKMinus (s : ℝ) : ℝ :=
  1 / (4 * s ^ 2) - (2 * Real.cosh (2 * s) + 1) / Real.sinh (2 * s) ^ 2 + 1 / (s * Real.sinh (2 * s))

set_option maxHeartbeats 800000 in
/-- Exact soliton properties, `cothScaled` identity, sum identity, origin/spike limits,
and infinite-depth indefinite sign-flip witness (`∃ s* ∈ (9/5, 2), K_h(s*) = 0`, `|a|/|b| = e^{2s*}`!). -/
theorem boundary_layer_soliton_laws :
    (∀ s : ℝ, 0 < s →
      linkCurv (fun t => Real.sqrt (t * Real.tanh t)) s = solitonKPlus s ∧
      linkCurv (fun t => Real.sqrt (cothScaled t)) s = solitonKMinus s ∧
      solitonKPlus s + solitonKMinus s = 1 / (2 * s ^ 2) - 2 / Real.sinh (2 * s) ^ 2 ∧
      0 < solitonKPlus s + solitonKMinus s) ∧
    Filter.Tendsto solitonKPlus (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Filter.Tendsto solitonKMinus (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 3 : ℝ))) ∧
    Filter.Tendsto (fun s => s ^ 2 * solitonKPlus s) Filter.atTop (nhds (1 / 4 : ℝ)) ∧
    Filter.Tendsto (fun s => s ^ 2 * solitonKMinus s) Filter.atTop (nhds (1 / 4 : ℝ)) ∧
    (∃ sstar ∈ Set.Ioo (9 / 5 : ℝ) (2 : ℝ), solitonKMinus sstar = 0) := by
  have hsinh_gt : ∀ x : ℝ, 0 < x → x < Real.sinh x := fun x hx => by
    have h0 : (0 : ℝ) = Real.sinh 0 := Real.sinh_zero.symm
    have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.sinh y - y) (Real.cosh t - 1) t :=
      fun t => (e24_hasDerivAt_sinh t).sub (hasDerivAt_id t)
    have hpos : 0 < Real.sinh x - x := by
      rcases exists_deriv_eq_slope (fun y => Real.sinh y - y) hx
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
      rw [(hd c).deriv, Real.sinh_zero, sub_zero, sub_zero, sub_zero] at hcs
      have hc1 : 1 < Real.cosh c := by
        rw [Real.cosh_eq]
        have he1 : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc.1
        have hmul : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [sq_pos_of_pos (sub_pos.mpr he1), Real.exp_pos (-c)]
      have : 0 < (Real.sinh x - x) / x := by linarith
      exact (div_pos_iff_of_pos_right hx).mp this
    linarith
  have hpart1 : ∀ s : ℝ, 0 < s →
      linkCurv (fun t => Real.sqrt (t * Real.tanh t)) s = solitonKPlus s ∧
      linkCurv (fun t => Real.sqrt (cothScaled t)) s = solitonKMinus s ∧
      solitonKPlus s + solitonKMinus s = 1 / (2 * s ^ 2) - 2 / Real.sinh (2 * s) ^ 2 ∧
      0 < solitonKPlus s + solitonKMinus s := by
    intro s hs
    have hsh_pos : 0 < Real.sinh (2 * s) := lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith))
    have hsh_ne : Real.sinh (2 * s) ≠ 0 := ne_of_gt hsh_pos
    have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
    have hsh1_pos : 0 < Real.sinh s := lt_trans hs (hsinh_gt s hs)
    have hch_ne : Real.cosh s ≠ 0 := ne_of_gt hch_pos
    have hsh1_ne : Real.sinh s ≠ 0 := ne_of_gt hsh1_pos
    have hsinh2 : Real.sinh (2 * s) = 2 * Real.sinh s * Real.cosh s := Real.sinh_two_mul s
    have hcosh2 : Real.cosh (2 * s) = Real.cosh s ^ 2 + Real.sinh s ^ 2 := by
      rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * s = s + s by ring,
        show -(s + s) = (-s) + (-s) by ring, Real.exp_add, Real.exp_add]; ring
    -- Positive soliton curvature
    have hKp : linkCurv (fun t => Real.sqrt (t * Real.tanh t)) s = solitonKPlus s := by
      set g : ℝ → ℝ := fun t => t * Real.tanh t
      set g' : ℝ → ℝ := fun t => Real.tanh t + t / Real.cosh t ^ 2
      set g'' : ℝ → ℝ := fun t => 2 / Real.cosh t ^ 2 - 2 * t * Real.sinh t / Real.cosh t ^ 3
      have hth_d : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := fun t => by
        rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
        exact ((e24_hasDerivAt_sinh t).div (e24_hasDerivAt_cosh t) (ne_of_gt (Real.cosh_pos t))).congr_deriv
          (by rw [show Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 by nlinarith [Real.cosh_sq_sub_sinh_sq t]])
      have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
        ((hasDerivAt_id t).mul (hth_d t)).congr_deriv (by dsimp only [g', id]; ring)
      have hg'_d : HasDerivAt g' (g'' s) s := by
        have h2 : HasDerivAt (fun t => t / Real.cosh t ^ 2)
            (1 / Real.cosh s ^ 2 - 2 * s * Real.sinh s / Real.cosh s ^ 3) s :=
          ((hasDerivAt_id s).div ((e24_hasDerivAt_cosh s).pow 2) (pow_ne_zero 2 hch_ne)).congr_deriv
            (by dsimp only [id, Pi.pow_apply]; field_simp [hch_ne]; ring)
        exact ((hth_d s).add h2).congr_deriv (by dsimp only [g'']; ring)
      have hd1 : ∀ᶠ t in nhds s, HasDerivAt g (g' t) t ∧ 0 < g t := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        refine ⟨hg_d t, mul_pos ht ?_⟩
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (lt_trans ht (hsinh_gt t ht)) (Real.cosh_pos t)
      rw [e24_linkCurv_sqrt hd1.self_of_nhds.2 hd1 hg'_d]
      dsimp only [g, g', g'', solitonKPlus]
      rw [Real.tanh_eq_sinh_div_cosh, hsinh2, hcosh2]
      field_simp [ne_of_gt hs, hch_ne, hsh1_ne]
      have hcs : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
      ring_nf; try simp only [hcs]; ring
    -- Indefinite soliton curvature (`cothScaled t = t * cosh t / sinh t` for `t ≠ 0`)
    have hKm : linkCurv (fun t => Real.sqrt (cothScaled t)) s = solitonKMinus s := by
      set h : ℝ → ℝ := fun t => t * (Real.cosh t / Real.sinh t)
      set h' : ℝ → ℝ := fun t => Real.cosh t / Real.sinh t - t / Real.sinh t ^ 2
      set h'' : ℝ → ℝ := fun t => -2 / Real.sinh t ^ 2 + 2 * t * Real.cosh t / Real.sinh t ^ 3
      have hhev : (fun t => Real.sqrt (cothScaled t)) =ᶠ[nhds s] fun t => Real.sqrt (h t) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun t ht => by
          dsimp only; rw [cothScaled_of_ne (ne_of_gt ht)]; dsimp only [h]; congr 1; ring
      have hcongr : linkCurv (fun t => Real.sqrt (cothScaled t)) s = linkCurv (fun t => Real.sqrt (h t)) s := by
        unfold linkCurv; rw [hhev.deriv.deriv_eq, hhev.self_of_nhds]
      rw [hcongr]
      have hcth_d : ∀ t : ℝ, 0 < t → HasDerivAt (fun y => Real.cosh y / Real.sinh y) (-(1 / Real.sinh t ^ 2)) t :=
        fun t ht => by
          have hst : Real.sinh t ≠ 0 := ne_of_gt (lt_trans ht (hsinh_gt t ht))
          exact ((e24_hasDerivAt_cosh t).div (e24_hasDerivAt_sinh t) hst).congr_deriv
            (by rw [show Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t = -1 by nlinarith [Real.cosh_sq_sub_sinh_sq t]]; ring)
      have hh_d : ∀ t : ℝ, 0 < t → HasDerivAt h (h' t) t := fun t ht =>
        ((hasDerivAt_id t).mul (hcth_d t ht)).congr_deriv (by dsimp only [h', id]; ring)
      have hh'_d : HasDerivAt h' (h'' s) s := by
        have h2 : HasDerivAt (fun t => t / Real.sinh t ^ 2)
            (1 / Real.sinh s ^ 2 - 2 * s * Real.cosh s / Real.sinh s ^ 3) s :=
          ((hasDerivAt_id s).div ((e24_hasDerivAt_sinh s).pow 2) (pow_ne_zero 2 hsh1_ne)).congr_deriv
            (by dsimp only [id, Pi.pow_apply]; field_simp [hsh1_ne]; ring)
        exact ((hcth_d s hs).sub h2).congr_deriv (by dsimp only [h'']; ring)
      have hd1 : ∀ᶠ t in nhds s, HasDerivAt h (h' t) t ∧ 0 < h t :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun t ht =>
          ⟨hh_d t ht, mul_pos ht (div_pos (Real.cosh_pos t) (lt_trans ht (hsinh_gt t ht)))⟩
      rw [e24_linkCurv_sqrt hd1.self_of_nhds.2 hd1 hh'_d]
      dsimp only [h, h', h'', solitonKMinus]
      rw [hsinh2, hcosh2]
      field_simp [ne_of_gt hs, hch_ne, hsh1_ne]
      have hcs : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
      ring_nf; try simp only [hcs]; ring
    have hsum : solitonKPlus s + solitonKMinus s = 1 / (2 * s ^ 2) - 2 / Real.sinh (2 * s) ^ 2 := by
      dsimp only [solitonKPlus, solitonKMinus]; ring
    have hsum_pos : 0 < solitonKPlus s + solitonKMinus s := by
      rw [hsum]
      have hlt : (2 * s) ^ 2 < Real.sinh (2 * s) ^ 2 :=
        pow_lt_pow_left₀ (hsinh_gt (2 * s) (by linarith)) (by linarith) two_ne_zero
      have h1 : 2 / Real.sinh (2 * s) ^ 2 < 2 / (2 * s) ^ 2 :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) hlt
      have h2 : 2 / (2 * s) ^ 2 = 1 / (2 * s ^ 2) := by field_simp [ne_of_gt hs]
      linarith
    exact ⟨hKp, hKm, hsum, hsum_pos⟩
  -- Origin limits via Taylor of `sinh(2s)` and `cosh(2s)`
  have hsh_lim : Filter.Tendsto (fun s : ℝ => (Real.sinh (2 * s) - 2 * s) / s ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 / 3 : ℝ)) := by
    have h := e24_tendsto_div_cube (d3 := 8) (f := fun x => Real.sinh (2 * x) - 2 * x)
      (f' := fun x => 2 * Real.cosh (2 * x) - 2) (f'' := fun x => 4 * Real.sinh (2 * x))
      (by simp) (by simp) (by simp)
      (Filter.Eventually.of_forall fun x =>
        (((e24_hasDerivAt_sinh (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).sub
          ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring))
      (Filter.Eventually.of_forall fun x =>
        ((((e24_hasDerivAt_cosh (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul 2).sub
          (hasDerivAt_const x 2)).congr_deriv (by ring))
      ((((e24_hasDerivAt_sinh (2 * 0)).comp 0 ((hasDerivAt_id 0).const_mul 2)).const_mul 4).congr_deriv
        (by simp; norm_num))
    rw [show (8 : ℝ) / 6 = 4 / 3 by norm_num] at h; exact h
  have hsh_o1 : Filter.Tendsto (fun s : ℝ => Real.sinh (2 * s) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
    e24_tendsto_div_id (by simp)
      (((e24_hasDerivAt_sinh (2 * 0)).comp 0 ((hasDerivAt_id 0).const_mul 2)).congr_deriv (by simp))
  have hch_o2 : Filter.Tendsto (fun s : ℝ => (Real.cosh (2 * s) - 1) / s ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h := e24_tendsto_div_sq (d2 := 4) (f := fun x => Real.cosh (2 * x) - 1) (f' := fun x => 2 * Real.sinh (2 * x))
      (by simp) (by simp)
      (Filter.Eventually.of_forall fun x =>
        (((e24_hasDerivAt_cosh (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).sub
          (hasDerivAt_const x 1)).congr_deriv (by ring))
      ((((e24_hasDerivAt_sinh (2 * 0)).comp 0 ((hasDerivAt_id 0).const_mul 2)).const_mul 2).congr_deriv
        (by simp; norm_num))
    rw [show (4 : ℝ) / 2 = 2 by norm_num] at h; exact h
  have hsum_lim0 : Filter.Tendsto (fun s => solitonKPlus s + solitonKMinus s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
    have hnum : Filter.Tendsto (fun s => (Real.sinh (2 * s) / s - 2 + 4) * ((Real.sinh (2 * s) - 2 * s) / s ^ 3))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (16 / 3 : ℝ)) := by
      have h := ((hsh_o1.sub_const 2).add_const 4).mul hsh_lim
      rwa [show (2 - 2 + 4) * (4 / 3 : ℝ) = 16 / 3 by norm_num] at h
    have hden : Filter.Tendsto (fun s => 2 * (Real.sinh (2 * s) / s) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 8) := by
      simpa [show (2 : ℝ) * 2 ^ 2 = 8 by norm_num] using (hsh_o1.pow 2).const_mul 2
    have hdiv := hnum.div hden (by norm_num)
    rw [show (16 / 3 : ℝ) / 8 = 2 / 3 by norm_num] at hdiv
    exact hdiv.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => by
      have hne : s ≠ 0 := ne_of_gt hs
      have hsh_ne : Real.sinh (2 * s) ≠ 0 := ne_of_gt (lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith)))
      dsimp only [Pi.div_apply, solitonKPlus, solitonKMinus]; field_simp [hne, hsh_ne]; ring)
  have hKm_lim0 : Filter.Tendsto solitonKMinus (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 3 : ℝ))) := by
    have hch4 : Filter.Tendsto (fun s => (Real.cosh (2 * s) - 1 - 2 * s ^ 2) / s ^ 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
      have hpos_ev : Filter.Tendsto (fun s : ℝ => (Real.cosh (2 * s) - 1 - 2 * s ^ 2) / s ^ 4)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
        -- Use `cosh(2s) - 1 = 2 sinh(s)^2`!
        have hs1_lim : Filter.Tendsto (fun s : ℝ => (Real.sinh s - s) / s ^ 3)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 6 : ℝ)) :=
          e24_tendsto_div_cube (f := fun x => Real.sinh x - x) (f' := fun x => Real.cosh x - 1) (f'' := Real.sinh)
            (by simp) (by simp) (by simp)
            (Filter.Eventually.of_forall fun x => (e24_hasDerivAt_sinh x).sub (hasDerivAt_id x))
            (Filter.Eventually.of_forall fun x => (e24_hasDerivAt_cosh x).sub_const 1)
            (by simpa using e24_hasDerivAt_sinh 0)
        have hs1_o1 : Filter.Tendsto (fun s : ℝ => Real.sinh s / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
          e24_tendsto_div_id (by simp) (by simpa using e24_hasDerivAt_sinh 0)
        have ht := ((hs1_o1.add_const 1).mul hs1_lim).const_mul 2
        rw [show (2 : ℝ) * ((1 + 1) * (1 / 6)) = 2 / 3 by norm_num] at ht
        exact ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => by
          have hne : s ≠ 0 := ne_of_gt hs
          have hch_eq : Real.cosh (2 * s) - 1 = 2 * Real.sinh s ^ 2 := by
            rw [Real.cosh_eq, Real.sinh_eq, show (2 : ℝ) * s = s + s by ring, Real.exp_add, Real.exp_neg, Real.exp_add,
              show Real.exp (-s) = (Real.exp s)⁻¹ from Real.exp_neg s]
            field_simp [ne_of_gt (Real.exp_pos s)]; ring
          dsimp only; rw [hch_eq]; field_simp [hne]; ring)
      exact hpos_ev
    -- Factor `solitonKMinus s = (1/2) * (sum) - (2s cosh(2s) - sinh(2s)) / (s sinh(2s)^2)`!
    have hdiff_o3 : Filter.Tendsto (fun s : ℝ => (2 * s * Real.cosh (2 * s) - Real.sinh (2 * s)) / s ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 / 3 : ℝ)) := by
      have h := (hch_o2.const_mul 2).sub hsh_lim
      rw [show (2 : ℝ) * 2 - 4 / 3 = 8 / 3 by norm_num] at h
      exact h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => by
        field_simp [ne_of_gt hs]; ring)
    have hD_lim : Filter.Tendsto (fun s : ℝ => (2 * s * Real.cosh (2 * s) - Real.sinh (2 * s)) / (s * Real.sinh (2 * s) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
      have hdiv := hdiff_o3.div (hsh_o1.pow 2) (by norm_num)
      rw [show (8 / 3 : ℝ) / 2 ^ 2 = 2 / 3 by norm_num] at hdiv
      exact hdiv.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => by
        have hne : s ≠ 0 := ne_of_gt hs
        have hsh_ne : Real.sinh (2 * s) ≠ 0 := ne_of_gt (lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith)))
        dsimp only [Pi.div_apply]; field_simp [hne, hsh_ne])
    have ht := (hsum_lim0.const_mul (1 / 2 : ℝ)).sub hD_lim
    rw [show (1 / 2 : ℝ) * (2 / 3) - 2 / 3 = -(1 / 3 : ℝ) by norm_num] at ht
    exact ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => by
      have hne : s ≠ 0 := ne_of_gt hs
      have hsh_ne : Real.sinh (2 * s) ≠ 0 := ne_of_gt (lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith)))
      dsimp only [solitonKPlus, solitonKMinus]; field_simp [hne, hsh_ne]; ring)
  have hKp_lim0 : Filter.Tendsto solitonKPlus (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have ht := hsum_lim0.sub hKm_lim0
    rw [show (2 / 3 : ℝ) - -(1 / 3) = 1 by norm_num] at ht
    exact ht.congr fun s => by ring
  -- Large-`s` spikes `s² K_±(s) → 1/4`
  have hterm1 : Filter.Tendsto (fun s : ℝ => s ^ 2 * Real.cosh (2 * s) / Real.sinh (2 * s) ^ 2)
      Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun s : ℝ => 16 * s ^ 2 / Real.exp (2 * s)) Filter.atTop (nhds 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
      have h' := h.const_mul 4
      rw [mul_zero] at h'
      exact h'.congr fun s => by dsimp only [Function.comp_apply, id]; rw [Real.exp_neg]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.mono (Filter.eventually_gt_atTop (0 : ℝ)) fun s hs => by
        have hsp : 0 < Real.sinh (2 * s) := lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith))
        have hcp : 0 < Real.cosh (2 * s) := Real.cosh_pos _
        positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    have he_gt : 2 ≤ Real.exp (2 * s) := by
      linarith [Real.add_one_le_exp (2 * s)]
    have hsh_lb : Real.exp (2 * s) / 4 ≤ Real.sinh (2 * s) := by
      rw [Real.sinh_eq]
      have hneg : Real.exp (-(2 * s)) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he_gt
      linarith
    have hch_ub : Real.cosh (2 * s) ≤ Real.exp (2 * s) := by
      rw [Real.cosh_eq]
      have hneg : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hsh_sq : (Real.exp (2 * s) / 4) ^ 2 ≤ Real.sinh (2 * s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh_lb 2
    rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hsh_lb) 2) (Real.exp_pos _)]
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [mul_le_mul_of_nonneg_left hch_ub hs2, hsh_sq, Real.exp_pos (2 * s)]
  have hterm2 : Filter.Tendsto (fun s : ℝ => s ^ 2 / Real.sinh (2 * s) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hterm1
      (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.mono (Filter.eventually_gt_atTop (0 : ℝ)) fun s _ =>
        div_le_div_of_nonneg_right (by
          have h1 : 1 ≤ Real.cosh (2 * s) := by
            rw [Real.cosh_eq]
            have := Real.exp_pos (2 * s)
            have hmul : Real.exp (2 * s) * Real.exp (-(2 * s)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            nlinarith [sq_nonneg (Real.exp (2 * s) - 1)]
          nlinarith [sq_nonneg s]) (sq_nonneg _))
  have hterm3 : Filter.Tendsto (fun s : ℝ => s / Real.sinh (2 * s)) Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun s : ℝ => 4 * s / Real.exp (2 * s)) Filter.atTop (nhds 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
      have h' := h.const_mul 2
      rw [mul_zero] at h'
      exact h'.congr fun s => by dsimp only [Function.comp_apply, id]; rw [pow_one, Real.exp_neg]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.mono (Filter.eventually_gt_atTop (0 : ℝ)) fun s hs => by
        exact div_nonneg (le_of_lt hs) (le_of_lt (lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith))))) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    have he_gt : 2 ≤ Real.exp (2 * s) := by
      linarith [Real.add_one_le_exp (2 * s)]
    have hsh_lb : Real.exp (2 * s) / 4 ≤ Real.sinh (2 * s) := by
      rw [Real.sinh_eq]
      have hneg : Real.exp (-(2 * s)) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he_gt
      linarith
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hsh_lb |>.trans_eq (by ring)
  have hKp_inf : Filter.Tendsto (fun s => s ^ 2 * solitonKPlus s) Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have ht := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).add ((hterm1.const_mul 2).sub hterm2)).sub hterm3
    rw [show (1 / 4 : ℝ) + (2 * 0 - 0) - 0 = 1 / 4 by norm_num] at ht
    exact ht.congr' (Filter.Eventually.mono (Filter.eventually_gt_atTop (0 : ℝ)) fun s hs => by
      have hne : s ≠ 0 := ne_of_gt hs
      have hsh_ne : Real.sinh (2 * s) ≠ 0 := ne_of_gt (lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith)))
      dsimp only [solitonKPlus]; field_simp [hne, hsh_ne])
  have hKm_inf : Filter.Tendsto (fun s => s ^ 2 * solitonKMinus s) Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have ht := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).sub ((hterm1.const_mul 2).add hterm2)).add hterm3
    rw [show (1 / 4 : ℝ) - (2 * 0 + 0) + 0 = 1 / 4 by norm_num] at ht
    exact ht.congr' (Filter.Eventually.mono (Filter.eventually_gt_atTop (0 : ℝ)) fun s hs => by
      have hne : s ≠ 0 := ne_of_gt hs
      have hsh_ne : Real.sinh (2 * s) ≠ 0 := ne_of_gt (lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith)))
      dsimp only [solitonKMinus]; field_simp [hne, hsh_ne])
  -- Rigorous sign-flip bracket: `solitonKMinus (9/5) < 0 < solitonKMinus 2` using `Real.exp_one_gt_d9` & `lt_d9`!
  have hKm_lo : solitonKMinus (9 / 5) < 0 := by
    have he1_gt : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he1_lt : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (18 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 18 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hE_gt : (36.5 : ℝ) < Real.exp (18 / 5 : ℝ) := by
      have h1 : (36.5 : ℝ) ^ 5 < (2.71828 : ℝ) ^ 18 := by norm_num
      have h2 : (2.71828 : ℝ) ^ 18 < Real.exp 1 ^ 18 := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
      have h3 : (36.5 : ℝ) ^ 5 < Real.exp (18 / 5 : ℝ) ^ 5 := by linarith [hpow]
      by_contra h; push_neg at h
      linarith [pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h 5]
    have hE_lt : Real.exp (18 / 5 : ℝ) < (36.7 : ℝ) := by
      have h1 : Real.exp 1 ^ 18 < (2.71829 : ℝ) ^ 18 := pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 : (2.71829 : ℝ) ^ 18 < (36.7 : ℝ) ^ 5 := by norm_num
      have h3 : Real.exp (18 / 5 : ℝ) ^ 5 < (36.7 : ℝ) ^ 5 := by linarith [hpow]
      by_contra h; push_neg at h
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 36.7) h 5]
    set E := Real.exp (18 / 5 : ℝ)
    have hE_pos : 0 < E := Real.exp_pos _
    have hsh_eq : Real.sinh (2 * (9 / 5 : ℝ)) = (E - E⁻¹) / 2 := by
      rw [show 2 * (9 / 5 : ℝ) = 18 / 5 by norm_num, Real.sinh_eq, Real.exp_neg]
    have hch_eq : Real.cosh (2 * (9 / 5 : ℝ)) = (E + E⁻¹) / 2 := by
      rw [show 2 * (9 / 5 : ℝ) = 18 / 5 by norm_num, Real.cosh_eq, Real.exp_neg]
    have hsh_pos : 0 < Real.sinh (2 * (9 / 5 : ℝ)) := by rw [hsh_eq]; field_simp [ne_of_gt hE_pos]; nlinarith [hE_gt]
    dsimp only [solitonKMinus]; rw [hsh_eq, hch_eq]
    have hE2m1 : 0 < E ^ 2 - 1 := by nlinarith [hE_gt]
    field_simp [ne_of_gt hE_pos, ne_of_gt hE2m1]
    set t := E - 36.5 with ht_def
    have ht0 : 0 ≤ t := by linarith [ht_def, hE_gt]
    have ht1 : t ≤ 0.2 := by linarith [ht_def, hE_lt]
    have hP : (5 : ℝ) ^ 2 * (E ^ 2 - 1) ^ 2 - 4 * 9 ^ 2 * 2 ^ 2 * E * (E ^ 2 + 1 + E) +
        4 * 9 * 5 * 2 * E * (E ^ 2 - 1) =
        25 * (t ^ 4 + 108.56 * t ^ 3 + 3839.98 * t ^ 2 + 40873.62 * t - 119854.5975) := by
      dsimp only [t]; ring
    rw [hP]
    have ht2 : t ^ 2 ≤ 0.04 := by rw [sq]; exact (mul_le_mul ht1 ht1 ht0 (by norm_num)).trans (by norm_num)
    have ht3 : t ^ 3 ≤ 0.008 := by rw [pow_succ]; exact (mul_le_mul ht2 ht1 ht0 (by norm_num)).trans (by norm_num)
    have ht4 : t ^ 4 ≤ 0.0016 := by rw [pow_succ]; exact (mul_le_mul ht3 ht1 ht0 (by norm_num)).trans (by norm_num)
    linarith
  have hKm_hi : 0 < solitonKMinus 2 := by
    have he1_gt : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hE_eq_pow : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hE_gt : (54.5 : ℝ) < Real.exp 4 := by
      have hnum : (54.5 : ℝ) < (2.71828 : ℝ) ^ 4 := by norm_num
      have hpow : (2.71828 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
        pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 4 ≠ 0)
      linarith [hE_eq_pow]
    set E := Real.exp (4 : ℝ)
    have hE_pos : 0 < E := Real.exp_pos _
    have hsh_eq : Real.sinh (2 * (2 : ℝ)) = (E - E⁻¹) / 2 := by
      rw [show 2 * (2 : ℝ) = 4 by norm_num, Real.sinh_eq, Real.exp_neg]
    have hch_eq : Real.cosh (2 * (2 : ℝ)) = (E + E⁻¹) / 2 := by
      rw [show 2 * (2 : ℝ) = 4 by norm_num, Real.cosh_eq, Real.exp_neg]
    dsimp only [solitonKMinus]; rw [hsh_eq, hch_eq]
    have hE2m1 : 0 < E ^ 2 - 1 := by nlinarith [hE_gt]
    field_simp [ne_of_gt hE_pos, ne_of_gt hE2m1]
    set t := E - 54.5
    have ht0 : 0 ≤ t := by linarith
    have hpoly : 0 < t ^ 4 + 170 * t ^ 3 + 9907.5 * t ^ 2 + 212524.5 * t + 851815.5625 := by positivity
    linarith [show (E ^ 2 - 1) ^ 2 - 16 * (2 : ℝ) ^ 2 * E * (E ^ 2 + E + 1) +
        8 * (2 : ℝ) * E * (E ^ 2 - 1) =
        t ^ 4 + 170 * t ^ 3 + 9907.5 * t ^ 2 + 212524.5 * t + 851815.5625 by
          dsimp only [t]; ring]
  have hcont_Km : ContinuousOn solitonKMinus (Set.Icc (9 / 5 : ℝ) 2) := fun s hs => by
    have hsp : 0 < s := by linarith [hs.1]
    have hsh_ne : Real.sinh (2 * s) ≠ 0 := ne_of_gt (lt_trans (by linarith) (hsinh_gt (2 * s) (by linarith)))
    have h1 : ContinuousAt (fun t : ℝ => 1 / (4 * t ^ 2)) s :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
    have h2 : ContinuousAt (fun t : ℝ => (2 * Real.cosh (2 * t) + 1) / Real.sinh (2 * t) ^ 2) s :=
      ((continuousAt_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt).add continuousAt_const).div
        (((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2).continuousAt) (pow_ne_zero 2 hsh_ne)
    have h3 : ContinuousAt (fun t : ℝ => 1 / (t * Real.sinh (2 * t))) s :=
      continuousAt_const.div (continuousAt_id.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt)
        (mul_ne_zero (ne_of_gt hsp) hsh_ne)
    exact ((h1.sub h2).add h3).continuousWithinAt
  rcases intermediate_value_Icc (by norm_num : (9 / 5 : ℝ) ≤ 2) hcont_Km ⟨le_of_lt hKm_lo, le_of_lt hKm_hi⟩ with ⟨sstar, hsstar, hval⟩
  have hbr : ∃ sstar ∈ Set.Ioo (9 / 5 : ℝ) (2 : ℝ), solitonKMinus sstar = 0 :=
    ⟨sstar, ⟨lt_of_le_of_ne hsstar.1 fun h => by rw [← h] at hval; linarith,
      lt_of_le_of_ne hsstar.2 fun h => by rw [h] at hval; linarith⟩, hval⟩
  exact ⟨hpart1, hKp_lim0, hKm_lim0, hKp_inf, hKm_inf, hbr⟩

/-- **Infinite-Depth Indefinite Outer Limit & Boundary-Layer `cothScaled` Profile Limit**:
1. Outer limit (`0 < φ < π/4`): `(L/2) f_L^-(φ)² → cos(2φ)` as `L → ∞`.
2. Boundary layer (`s > 0`, `φ_L = π/4 - s/L`):
   `(L²/4) f_L^+(φ_L)² → s tanh s = s² / cothScaled s` and
   `(L²/4) f_L^-(φ_L)² → cothScaled s` as `L → ∞`! -/
theorem indefCone_inf_depth_profiles {φ s : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) (hs : 0 < s) :
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / 2) * indefConeWarpSq m φ)
      Filter.atTop (nhds (Real.cos (2 * φ))) ∧
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2 / 4) *
      coneWarpSq m (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (s * Real.tanh s)) ∧
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2 / 4) *
      indefConeWarpSq m (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (cothScaled s)) := by
  -- Part 1: outer limit via `tan(φ)^L → 0`
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have htan_nn : 0 ≤ Real.tan φ := le_of_lt (Real.tan_pos_of_pos_of_lt_pi_div_two hφ0 (by linarith))
  have htan_lt1 : Real.tan φ < 1 := by
    have := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφpi
    simpa [Real.tan_pi_div_four] using this
  have htan_pow : Filter.Tendsto (fun m : ℕ => Real.tan φ ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one htan_nn htan_lt1).comp (Filter.tendsto_add_atTop_nat 1)
  have hpart1 : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / 2) * indefConeWarpSq m φ)
      Filter.atTop (nhds (Real.cos (2 * φ))) := by
    have ht := ((htan_pow.const_add 1).div ((tendsto_const_nhds (x := (1 : ℝ))).sub htan_pow) (by norm_num)).const_mul
      (Real.cos (2 * φ))
    simp only [add_zero, sub_zero, div_one, mul_one] at ht
    refine ht.congr fun m => ?_
    change Real.cos (2 * φ) * ((1 + Real.tan φ ^ (m + 1)) / (1 - Real.tan φ ^ (m + 1))) = _
    rw [indefConeWarpSq_eq_cos_two_mul m hφ0 hφpi, Real.tan_eq_sin_div_cos, div_pow]
    have hL_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcn_ne : Real.cos φ ^ (m + 1) ≠ 0 := ne_of_gt (pow_pos hc_pos _)
    have hdiff_ne : Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀ (by rwa [Real.tan_eq_sin_div_cos, div_lt_one hc_pos] at htan_lt1)
        (le_of_lt hs_pos) (by omega)))
    field_simp [hL_ne, hcn_ne, hdiff_ne]
  -- Parts 2 & 3: boundary layer `α_L = (L/2) log((cos(s/L)+sin(s/L))/(cos(s/L)-sin(s/L))) → s`
  set α : ℕ → ℝ := fun m =>
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    (L / 2) * Real.log ((Real.cos (s / L) + Real.sin (s / L)) / (Real.cos (s / L) - Real.sin (s / L)))
  have hlog_d : ∀ x ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
      HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log ((Real.cos t + Real.sin t) / (Real.cos t - Real.sin t)))
        (1 / Real.cos (2 * x)) x := fun x hx => by
    have hap : 0 < Real.cos x + Real.sin x := by
      have hcp : 0 < Real.cos (Real.pi / 4 - x) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1, Real.pi_pos]⟩
      rw [(e24_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
      exact hcp
    have hbp : 0 < Real.cos x - Real.sin x := by
      have hsp : 0 < Real.sin (Real.pi / 4 - x) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, Real.pi_pos])
      rw [(e24_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
      exact hsp
    have hq_d : HasDerivAt (fun t => (Real.cos t + Real.sin t) / (Real.cos t - Real.sin t))
        (2 / (Real.cos x - Real.sin x) ^ 2) x :=
      (((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).div
        ((Real.hasDerivAt_cos x).sub (Real.hasDerivAt_sin x)) (ne_of_gt hbp)).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.add_apply]; field_simp [ne_of_gt hbp]; linear_combination 2 * Real.cos_sq_add_sin_sq x)
    refine ((hq_d.log (ne_of_gt (div_pos hap hbp))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [Real.cos_two_mul']
    have hdiff : Real.cos x ^ 2 - Real.sin x ^ 2 = (Real.cos x - Real.sin x) * (Real.cos x + Real.sin x) := by ring
    rw [hdiff]; field_simp [ne_of_gt hap, ne_of_gt hbp]
  have hα_lim : Filter.Tendsto α Filter.atTop (nhds s) := by
    have hcos_lim : Filter.Tendsto (fun m : ℕ => s / Real.cos (2 * (s / ((m + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds s) := by
      have harg : Filter.Tendsto (fun m : ℕ => 2 * (s / ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := s)).div_atTop
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul 2
      have hcc := (Real.continuous_cos.continuousAt.tendsto.comp harg)
      simpa using (tendsto_const_nhds (x := s)).div hcc (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcos_lim ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (4 * s / Real.pi))] with m hm
      set L : ℝ := ((m + 1 : ℕ) : ℝ)
      have hx_lt : s / L < Real.pi / 4 := by
        have h1 : 4 * s / Real.pi < L := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [L]; exact_mod_cast (Nat.lt_succ_of_lt hm))
        have h2 : 4 * s < L * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hx_pos : 0 < s / L := by positivity
      set F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((Real.cos t + Real.sin t) / (Real.cos t - Real.sin t))
      rcases exists_deriv_eq_slope F hx_pos
        (fun t ht => (hlog_d t ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hx_lt⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hlog_d t ⟨by linarith [ht.1, Real.pi_pos], lt_trans ht.2 hx_lt⟩).differentiableAt.differentiableWithinAt)
        with ⟨c, hc, hcs⟩
      rw [(hlog_d c ⟨by linarith [hc.1, Real.pi_pos], lt_trans hc.2 hx_lt⟩).deriv] at hcs
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0, sub_zero, sub_zero] at hcs
      have hcos_pos : 0 < Real.cos (2 * c) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, hx_lt]⟩
      have hge1 : 1 ≤ 1 / Real.cos (2 * c) := (one_le_div hcos_pos).mpr (Real.cos_le_one _)
      have hα_eq : α m = L * F (s / L) := by dsimp only [α, F]; ring
      rw [hα_eq]
      have : s / L ≤ F (s / L) := by have := le_trans hge1 (le_of_eq hcs); rwa [le_div_iff₀ hx_pos, one_mul] at this
      nlinarith [this, (by positivity : (0 : ℝ) < L), show L * (s / L) = s by field_simp [(by positivity : L ≠ 0)]]
    · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (4 * s / Real.pi))] with m hm
      set L : ℝ := ((m + 1 : ℕ) : ℝ)
      have hx_lt : s / L < Real.pi / 4 := by
        have h1 : 4 * s / Real.pi < L := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [L]; exact_mod_cast (Nat.lt_succ_of_lt hm))
        have h2 : 4 * s < L * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hx_pos : 0 < s / L := by positivity
      set F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((Real.cos t + Real.sin t) / (Real.cos t - Real.sin t))
      rcases exists_deriv_eq_slope F hx_pos
        (fun t ht => (hlog_d t ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hx_lt⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hlog_d t ⟨by linarith [ht.1, Real.pi_pos], lt_trans ht.2 hx_lt⟩).differentiableAt.differentiableWithinAt)
        with ⟨c, hc, hcs⟩
      rw [(hlog_d c ⟨by linarith [hc.1, Real.pi_pos], lt_trans hc.2 hx_lt⟩).deriv] at hcs
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0, sub_zero, sub_zero] at hcs
      have hcos_lb : Real.cos (2 * (s / L)) ≤ Real.cos (2 * c) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hc.1], by linarith [hc.2, hx_lt, Real.pi_pos]⟩
          ⟨by linarith [hx_pos], by linarith [hx_lt, Real.pi_pos]⟩ (by linarith [hc.2])
      have hcos_x_pos : 0 < Real.cos (2 * (s / L)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx_pos, Real.pi_pos], by linarith [hx_lt]⟩
      have hle : 1 / Real.cos (2 * c) ≤ 1 / Real.cos (2 * (s / L)) :=
        div_le_div_of_nonneg_left (by norm_num) hcos_x_pos hcos_lb
      have hα_eq : α m = L * F (s / L) := by dsimp only [α, F]; ring
      rw [hα_eq]
      have hF_le : F (s / L) ≤ (s / L) / Real.cos (2 * (s / L)) := by
        have hraw : F (s / L) / (s / L) ≤ 1 / Real.cos (2 * (s / L)) := le_trans (le_of_eq hcs.symm) hle
        have := (div_le_iff₀ hx_pos).mp hraw; linarith [show 1 / Real.cos (2 * (s / L)) * (s / L) = (s / L) / Real.cos (2 * (s / L)) by ring]
      calc L * F (s / L) ≤ L * ((s / L) / Real.cos (2 * (s / L))) :=
            mul_le_mul_of_nonneg_left hF_le (by positivity)
        _ = s / Real.cos (2 * (s / L)) := by field_simp [(by positivity : L ≠ 0)]
  have hsin_lim : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / 2) * Real.sin (2 * (s / ((m + 1 : ℕ) : ℝ))))
      Filter.atTop (nhds s) := by
    have hinv : Filter.Tendsto (fun m : ℕ => 2 * (s / ((m + 1 : ℕ) : ℝ))) (Filter.atTop) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((tendsto_const_nhds (x := s)).div_atTop
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul 2)
        (Filter.Eventually.of_forall fun m => by change 0 < 2 * (s / ((m + 1 : ℕ) : ℝ)); positivity)
    have hsin_slope : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      e24_tendsto_div_id (by simp) (by simpa using Real.hasDerivAt_sin 0)
    have ht := (hsin_slope.comp hinv).const_mul s
    rw [mul_one] at ht
    exact ht.congr fun m => by
      dsimp only [Function.comp_apply]
      have hL_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hL_ne, ne_of_gt hs]
  have htanh_lim : Filter.Tendsto (fun m : ℕ => Real.tanh (α m)) Filter.atTop (nhds (Real.tanh s)) :=
    (((Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt (ne_of_gt (Real.cosh_pos s))).congr (Filter.Eventually.of_forall fun t => (Real.tanh_eq_sinh_div_cosh t).symm)).tendsto.comp hα_lim)
  have hq_eq_tanh : ∀ m : ℕ, s / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 →
      let x := s / ((m + 1 : ℕ) : ℝ)
      let n := m + 1
      ((Real.cos x + Real.sin x) ^ n - (Real.cos x - Real.sin x) ^ n) /
      ((Real.cos x + Real.sin x) ^ n + (Real.cos x - Real.sin x) ^ n) = Real.tanh (α m) := by
    intro m hxlt x n
    have hx_pos : 0 < x := by positivity
    have hap : 0 < Real.cos x + Real.sin x := by
      have hcp : 0 < Real.cos (Real.pi / 4 - x) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hxlt, Real.pi_pos], by linarith [hx_pos, Real.pi_pos]⟩
      rw [(e24_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
      exact hcp
    have hbp : 0 < Real.cos x - Real.sin x := by
      have hsp : 0 < Real.sin (Real.pi / 4 - x) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hxlt]) (by linarith [hx_pos, Real.pi_pos])
      rw [(e24_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
      exact hsp
    have hexp : Real.exp (2 * α m) = ((Real.cos x + Real.sin x) / (Real.cos x - Real.sin x)) ^ n := by
      have h2α : 2 * α m = (n : ℝ) * Real.log ((Real.cos x + Real.sin x) / (Real.cos x - Real.sin x)) := by
        dsimp only [α, x, n]; ring
      rw [h2α, Real.exp_nat_mul, Real.exp_log (div_pos hap hbp)]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have htr : (Real.exp (α m) - Real.exp (-α m)) / 2 / ((Real.exp (α m) + Real.exp (-α m)) / 2) =
        (Real.exp (2 * α m) - 1) / (Real.exp (2 * α m) + 1) := by
      have he : Real.exp (2 * α m) = Real.exp (α m) * Real.exp (α m) := by rw [← Real.exp_add]; congr 1; ring
      rw [Real.exp_neg, he]; field_simp [ne_of_gt (Real.exp_pos (α m))]
    rw [htr, hexp, div_pow]; field_simp [ne_of_gt (pow_pos hbp n)]
  have hpart2 : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2 / 4) *
      coneWarpSq m (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhds (s * Real.tanh s)) := by
    refine (hsin_lim.mul htanh_lim).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (4 * s / Real.pi))] with m hm
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    set x := s / L
    have hxlt : x < Real.pi / 4 := by
      have h1 : 4 * s / Real.pi < L := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [L]; exact_mod_cast (Nat.lt_succ_of_lt hm))
      have h2 : 4 * s < L * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [coneWarpSq_eq_cos_two_mul m (by linarith [hxlt]) (by linarith [(by positivity : 0 < x)])]
    rcases e24_sin_cos_pi_div_four_sub x with ⟨hc, hs', hc2⟩
    rw [hc, hs', hc2, div_pow, div_pow, ← hq_eq_tanh m hxlt]
    have hsp : Real.sqrt 2 ^ (m + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hap : 0 < Real.cos x + Real.sin x := by
      have hpos : 0 < Real.cos (Real.pi / 4 - x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hxlt, Real.pi_pos], by linarith [(by positivity : 0 < x), Real.pi_pos]⟩
      rw [hc] at hpos; exact (div_pos_iff_of_pos_right hsqrt_pos).mp hpos
    have hbp : 0 < Real.cos x - Real.sin x := by
      have hpos : 0 < Real.sin (Real.pi / 4 - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hxlt]) (by linarith [(by positivity : 0 < x), Real.pi_pos])
      rw [hs'] at hpos; exact (div_pos_iff_of_pos_right hsqrt_pos).mp hpos
    have hadd_ne : (Real.cos x + Real.sin x) ^ (m + 1) + (Real.cos x - Real.sin x) ^ (m + 1) ≠ 0 := by positivity
    dsimp only [L, x] at *
    field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), hsp, hadd_ne]; ring
  have hpart3 : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2 / 4) *
      indefConeWarpSq m (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhds (cothScaled s)) := by
    have hth_ne : Real.tanh s ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsp : 0 < Real.sinh s := by rw [Real.sinh_eq]; have : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs; have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
      exact ne_of_gt (div_pos hsp (Real.cosh_pos s))
    have ht := hsin_lim.div htanh_lim hth_ne
    rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, ← cothScaled_of_ne (ne_of_gt hs)] at ht
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (4 * s / Real.pi))] with m hm
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    set x := s / L
    have hxlt : x < Real.pi / 4 := by
      have h1 : 4 * s / Real.pi < L := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [L]; exact_mod_cast (Nat.lt_succ_of_lt hm))
      have h2 : 4 * s < L * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [indefConeWarpSq_eq_cos_two_mul m (by linarith [hxlt]) (by linarith [(by positivity : 0 < x)])]
    rcases e24_sin_cos_pi_div_four_sub x with ⟨hc, hs', hc2⟩
    dsimp only [Pi.div_apply]
    rw [hc, hs', hc2, div_pow, div_pow, ← hq_eq_tanh m hxlt]
    have hsp : Real.sqrt 2 ^ (m + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hap : 0 < Real.cos x + Real.sin x := by
      have hpos : 0 < Real.cos (Real.pi / 4 - x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hxlt, Real.pi_pos], by linarith [(by positivity : 0 < x), Real.pi_pos]⟩
      rw [hc] at hpos; exact (div_pos_iff_of_pos_right hsqrt_pos).mp hpos
    have hbp : 0 < Real.cos x - Real.sin x := by
      have hpos : 0 < Real.sin (Real.pi / 4 - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hxlt]) (by linarith [(by positivity : 0 < x), Real.pi_pos])
      rw [hs'] at hpos; exact (div_pos_iff_of_pos_right hsqrt_pos).mp hpos
    have hsp' : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hxlt, Real.pi_pos])
    have hsub_ne : (Real.cos x + Real.sin x) ^ (m + 1) - (Real.cos x - Real.sin x) ^ (m + 1) ≠ 0 := by
      have hlt : Real.cos x - Real.sin x < Real.cos x + Real.sin x := by linarith
      exact ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀ hlt (le_of_lt hbp) (by omega)))
    have hadd_ne : (Real.cos x + Real.sin x) ^ (m + 1) + (Real.cos x - Real.sin x) ^ (m + 1) ≠ 0 := by positivity
    dsimp only [L, x] at *
    field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), hsp, hsub_ne, hadd_ne]; ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 5. Exact Anti-Scalar Witness Table (`L = 1, 2, 3, 4, 5, 6`) -/

/-- Exact anti-scalar boundary values `K_link^-(L, (π/4)⁻) = (4 - L²)/3` and exact `-1/3` ratios
for `L = 1, 2, 3, 4, 5, 6`: `1, 0, -5/3, -4, -7, -32/3`. -/
theorem indefCone_anti_scalar_witness_table :
    let Km := fun L : ℝ => (4 - L ^ 2) / 3
    let Kp := fun L : ℝ => L ^ 2
    Km 1 = 1 ∧ Km 2 = 0 ∧ Km 3 = -(5 / 3 : ℝ) ∧ Km 4 = -4 ∧ Km 5 = -7 ∧ Km 6 = -(32 / 3 : ℝ) ∧
    (Km 2 - 1) / (Kp 2 - 1) = -(1 / 3 : ℝ) ∧
    (Km 3 - 1) / (Kp 3 - 1) = -(1 / 3 : ℝ) ∧
    (Km 4 - 1) / (Kp 4 - 1) = -(1 / 3 : ℝ) ∧
    (Km 5 - 1) / (Kp 5 - 1) = -(1 / 3 : ℝ) ∧
    (Km 6 - 1) / (Kp 6 - 1) = -(1 / 3 : ℝ) ∧
    Filter.Tendsto (linkCurv (indefConeWarp 2)) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)))
      (nhds (-(5 / 3 : ℝ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  convert (indefCone_universal_anti_scalar_duality 2).1 using 2; norm_num

end TheoryLab.NNSubRiemannian
