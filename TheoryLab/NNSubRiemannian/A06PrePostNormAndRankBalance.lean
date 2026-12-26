import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TheoryLab.NNSubRiemannian.A03DeepResidualChains
import TheoryLab.NNSubRiemannian.D03SphericalAlignmentAndCollapse
import TheoryLab.NNSubRiemannian.A07GatedCausalMoE

/-!
# A06 (`A03 × D03 × A02` | Upgrades `A-3` & `D-2`): Pre-Norm vs. Post-Norm Deep Residual Propagation & Attention-MLP Counter-Balance Against Rank Collapse

Formalizes Conjecture **A06** coupling **`A03`** (deep residual chains), **`D03`** (token variance
& pure-attention rank collapse), **`A07`** (causal `<BOS>` sink), and **`A02`** (expansive
nonlinear MLP curvature):

1. **Radial Normalization Calculus (`radNorm`)** in ANY real inner product space `E`:
   - `hasFDerivAt_radNorm`: exact Fréchet derivative
     `D(radNorm r)(x)[v] = (r / ‖x‖) • (v - (⟪x, v⟫ / ‖x‖²) • x)` at every `x ≠ 0`;
   - `norm_fderiv_radNorm_le`: exact orthogonal-projection contraction
     `‖D(radNorm r)(x)[v]‖ ≤ (r / ‖x‖) * ‖v‖` (equality when `v ⊥ x`, `0` when `v ∥ x`).
2. **Pre-Norm vs. Post-Norm Forward Norm Dichotomy (`A-3`)**:
   - `postNorm_forward_radius`: exact constant sphere radius `‖x_ℓ‖ = r` for all `ℓ ≥ 1`;
   - `preNorm_forward_norm_bounds`: linear upper bound `‖x_L‖ ≤ ‖x_0‖ + L α B` (`α = 1/L` gives
     uniform `‖x_0‖ + B`), exact orthogonal Pythagorean `√L` growth
     `‖x_0‖² + L α² c_lo² ≤ ‖x_L‖² ≤ ‖x_0‖² + L α² c_hi²` (`α = 1/√L` gives uniform `O(1)` variance),
     and branch-ratio decay `c / ‖x_ℓ‖ ≤ 1 / √ℓ` under unscaled `α = 1`.
3. **Post-Norm Exponential Gradient Decay/Explosion vs. Pre-Norm Identity Highway (`A-3`)**:
   - `hasFDerivAt_postNormLayer` & `hasFDerivAt_preNormLayer`: exact calculus chain rules;
   - `postNorm_jacobian_decay_and_explosion`: multiplicative decay `‖J_L v‖ ≤ (γ / ρ)^L ‖v‖ → 0`
     when `γ < ρ` (incl. exact `(1 + c²/r²)^{-L/2}` pure-residual orthogonal decay), vs.
     exponential explosion `ρ_lo^{-L} ‖v‖ → ∞` on canceling tangent directions when `ρ_lo < 1`;
   - `preNorm_jacobian_highway_bounds`: telescoping identity-skip highway, uniform two-sided
     `α = 1/L` bound `(2 - e^{M_F}) ‖v‖ ≤ ‖J_L v‖ ≤ e^{M_F} ‖v‖` (for `M_F < log 2`, ALL `L ≥ 1`),
     and `α = 1/√L` orthogonal-branch bound `‖v‖² ≤ ‖J_L v‖² ≤ e^{M²} ‖v‖²` for ALL `L ≥ 1`.
4. **Non-Symmetric & Causal Stochastic Contraction (`D-2`)**:
   - `rowStoch_dobrushin_contraction`: Dobrushin span contraction `(1 - m)^L D_0` for arbitrary
     non-symmetric, time-varying row-stochastic matrices in ANY real normed space `E`;
   - `causal_sink_vector_contraction`: direct bridge to **`A07.causalWeight`** giving full vector
     token-diameter decay `(1 - m)^L D_0` (upgrading `A07`'s 1-coordinate bound);
   - `doublyStoch_l2_var_contraction`: non-symmetric doubly-stochastic `L²` variance contraction
     `tokenVar (A x) ≤ (1 - T m)² tokenVar x` and general column-sum bound `C_col * tokenVar x`.
5. **ResNet Skip + Nonlinear MLP Counter-Balance Against Rank Collapse (`D-2`)**:
   - `resnet_skip_diversity_floor`: under `α = 1/L` residual attention `x_{ℓ+1} = (1 - α) x_ℓ + α A_ℓ x_ℓ`,
     `tokenVar (x_L) ≥ e^{-4(1 + √C_col)} tokenVar (x_0) > 0` uniformly for ALL `L ≥ 2(1 + √C_col)`
     (and `e^{-8}` for all doubly stochastic `A_ℓ`, `L ≥ 4`, with sharp `A = [[0,1],[1,0]]` witness);
   - `attention_mlp_variance_sandwich`: continuous-time coupled `D03` attention + MLP flow obeys
     `2(μ - T M_A) V ≤ V' ≤ 2(L_M - T m) V`, separating collapse (`L_M < T m`) from preservation
     (`μ ≥ T M_A`);
   - `bernoulli_diversity_equilibrium`: exact global closed-form solution for saturating MLP
     `V' = 2(μ - 1 - ν V) V` with collapse at `μ ≤ 1` and global convergence to `V_* = (μ - 1)/ν`
     for all `μ > 1`;
   - `tanh_mlp_attention_bifurcation`: genuine `d`-dimensional elementwise `tanh` MLP coupled with
     symmetric attention collapses exponentially for ALL `γ < T m`, while for uniform attention
     (`T m = 1`) and any `γ > 1` there exists a nonzero equilibrium `tanh(x_*) = x_*/γ` (sharp
     pitchfork threshold `γ_crit = 1`).
6. **Concrete Numerical Witnesses (`prePostNorm_and_rankBalance_a06_witnesses`)**.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Radial Normalization Calculus (`radNorm`) -/

/-- Radial normalization onto the sphere of radius `r` (`r = √d` gives exact `ε = 0` RMSNorm,
`r = 1` gives unit-sphere LayerNorm projection). -/
noncomputable def radNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (x : E) : E :=
  (r / ‖x‖) • x

/-- Exact tangent projection map `v ↦ (r / ‖x‖) • (v - (⟪x, v⟫ / ‖x‖²) • x)`. -/
noncomputable def radNormDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (x : E) : E →L[ℝ] E :=
  let proj : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E -
      ((‖x‖ ^ 2)⁻¹ • (innerSL ℝ x)).smulRight x
  (r / ‖x‖) • proj

lemma norm_radNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : x ≠ 0) :
    ‖radNorm r x‖ = r := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold radNorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hnx.le)]
  exact div_mul_cancel₀ r hnx.ne'

/-- **A06 Lemma 1a (Exact Fréchet Derivative of Radial Normalization / RMSNorm)**
in ANY real inner product space `E` at any `x ≠ 0`. -/
theorem hasFDerivAt_radNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radNorm r) (radNormDeriv r x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < inner ℝ x x := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hnx
  have hinner : HasFDerivAt (fun y : E => inner ℝ y y)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine h.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hc : inner ℝ v x = inner ℝ x v := real_inner_comm x v
    change inner ℝ x v + inner ℝ v x = 2 * inner ℝ x v
    linarith
  have hsqrt : HasFDerivAt (fun y : E => ‖y‖)
      ((‖x‖⁻¹) • innerSL ℝ x) x := by
    have hs := hinner.sqrt hsq_pos.ne'
    have hfeq : (fun y : E => Real.sqrt (inner ℝ y y)) = (fun y : E => ‖y‖) := by
      ext y; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
    rw [hfeq] at hs
    refine hs.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
    field_simp [hnx.ne']
  have hinv : HasFDerivAt (fun y : E => r / ‖y‖)
      ((-(r / ‖x‖ ^ 3)) • innerSL ℝ x) x := by
    have hinv0 := (hasDerivAt_inv hnx.ne').comp_hasFDerivAt x hsqrt
    have hmul0 := hinv0.const_mul r
    have hfeq : (fun y : E => r * ((fun z : ℝ => z⁻¹) ∘ fun y => ‖y‖) y) =
        (fun y : E => r / ‖y‖) := by
      ext y; exact (div_eq_mul_inv r ‖y‖).symm
    change HasFDerivAt (fun y : E => r * ((fun z : ℝ => z⁻¹) ∘ fun y => ‖y‖) y) _ x at hmul0
    rw [hfeq] at hmul0
    refine hmul0.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hnx.ne']
  have hsmul := hinv.smul (hasFDerivAt_id x)
  change HasFDerivAt (fun y : E => (r / ‖y‖) • y) (radNormDeriv r x) x
  refine hsmul.congr_fderiv ?_
  ext v
  simp only [radNormDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, smul_sub, smul_smul, id_eq]
  rw [sub_eq_add_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  field_simp [hnx.ne']

/-- **A06 Lemma 1b (Exact Orthogonal-Projection Norm Bound for `D(radNorm r)`)**:
1. Exact norm identity `‖D(radNorm r)(x)[v]‖² = (r/‖x‖)² (‖v‖² - ⟪x, v⟫²/‖x‖²)`;
2. Global bound `‖D(radNorm r)(x)[v]‖ ≤ (r / ‖x‖) * ‖v‖`;
3. Exact equality for tangent vectors `v ⊥ x`, and exact vanishing for radial vectors `v = c • x`. -/
theorem norm_fderiv_radNorm_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : x ≠ 0) (v : E) :
    ‖radNormDeriv r x v‖ ^ 2 =
      (r / ‖x‖) ^ 2 * (‖v‖ ^ 2 - (inner ℝ x v) ^ 2 / ‖x‖ ^ 2) ∧
    ‖radNormDeriv r x v‖ ≤ (r / ‖x‖) * ‖v‖ ∧
    (inner ℝ x v = 0 → ‖radNormDeriv r x v‖ = (r / ‖x‖) * ‖v‖) ∧
    (∀ c : ℝ, radNormDeriv r x (c • x) = 0) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hproj_sq : ‖v - ((‖x‖ ^ 2)⁻¹ * inner ℝ x v) • x‖ ^ 2 =
      ‖v‖ ^ 2 - (inner ℝ x v) ^ 2 / ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm x v]
    field_simp [hnx.ne']
    ring
  have hval : radNormDeriv r x v =
      (r / ‖x‖) • (v - ((‖x‖ ^ 2)⁻¹ * inner ℝ x v) • x) := by
    simp [radNormDeriv, smul_eq_mul]
  have hsq : ‖radNormDeriv r x v‖ ^ 2 =
      (r / ‖x‖) ^ 2 * (‖v‖ ^ 2 - (inner ℝ x v) ^ 2 / ‖x‖ ^ 2) := by
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hnx.le), mul_pow, hproj_sq]
  have hle : ‖radNormDeriv r x v‖ ≤ (r / ‖x‖) * ‖v‖ := by
    have hsq_le : ‖radNormDeriv r x v‖ ^ 2 ≤ ((r / ‖x‖) * ‖v‖) ^ 2 := by
      rw [hsq, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : 0 ≤ (inner ℝ x v) ^ 2 / ‖x‖ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    nlinarith [norm_nonneg (radNormDeriv r x v), mul_nonneg (div_nonneg hr hnx.le) (norm_nonneg v)]
  refine ⟨hsq, hle, ?_, ?_⟩
  · intro horth
    have hsq_eq : ‖radNormDeriv r x v‖ ^ 2 = ((r / ‖x‖) * ‖v‖) ^ 2 := by
      rw [hsq, horth]; ring
    nlinarith [norm_nonneg (radNormDeriv r x v), mul_nonneg (div_nonneg hr hnx.le) (norm_nonneg v)]
  · intro c
    simp only [radNormDeriv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, inner_smul_right, real_inner_self_eq_norm_sq]
    have hc : (‖x‖ ^ 2)⁻¹ * (c * ‖x‖ ^ 2) = c := by field_simp [hnx.ne']
    rw [hc, sub_self, smul_zero]

/-! ### 2. Pre-Norm vs. Post-Norm Forward Norm Dichotomy (`A-3`) -/

/-- Post-Norm residual recurrence `x_{ℓ+1} = radNorm r (x_ℓ + F_ℓ(x_ℓ))`. -/
noncomputable def postNormState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (F : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | ℓ + 1 => radNorm r (postNormState r F x₀ ℓ + F ℓ (postNormState r F x₀ ℓ))

/-- Pre-Norm residual recurrence `x_{ℓ+1} = x_ℓ + α • F_ℓ(radNorm r x_ℓ)` (reusing `A03`). -/
noncomputable def preNormState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r α : ℝ) (F : ℕ → E → E) (x₀ : E) : ℕ → E :=
  nonlinearResState α (fun ℓ x => F ℓ (radNorm r x)) x₀

/-- **A06 Theorem 2 (Pre-Norm vs. Post-Norm Forward Norm Dichotomy)**:
1. **Post-Norm**: constant sphere radius `‖x_ℓ‖ = r` for every `1 ≤ ℓ ≤ L` (given nonzero updates);
2. **Pre-Norm Linear Bound**: if `‖F_ℓ(u)‖ ≤ B` on the sphere `‖u‖ = r`, then
   `‖x_L‖ ≤ ‖x_0‖ + L α B` (so `α = 1/L` locks `‖x_L‖ ≤ ‖x_0‖ + B` for ALL `L ≥ 1`);
3. **Pre-Norm Orthogonal Pythagorean `√L` Growth**: if every branch is orthogonal to the residual
   stream and satisfies `c_lo ≤ ‖F_ℓ(radNorm r x_ℓ)‖ ≤ c_hi`, then
   `‖x_0‖² + L α² c_lo² ≤ ‖x_L‖² ≤ ‖x_0‖² + L α² c_hi²` — so `α = 1/√L` preserves exact `O(1)`
   variance uniformly across ALL depths `L ≥ 1`, while unscaled `α = 1` grows as `Θ(√L)` and shrinks
   the relative branch ratio `‖F_ℓ‖ / ‖x_ℓ‖ ≤ (c_hi / c_lo) / √ℓ`! -/
theorem preNorm_vs_postNorm_forward_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (L : ℕ) (F : ℕ → E → E) (x₀ : E) :
    ((∀ ℓ < L,
        postNormState r F x₀ ℓ + F ℓ (postNormState r F x₀ ℓ) ≠ 0) →
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ‖postNormState r F x₀ ℓ‖ = r) ∧
    (∀ {α B : ℝ}, 0 ≤ α → 0 ≤ B →
      (∀ ℓ < L, preNormState r α F x₀ ℓ ≠ 0) →
      (∀ ℓ < L, ∀ u : E, ‖u‖ = r → ‖F ℓ u‖ ≤ B) →
      ‖preNormState r α F x₀ L‖ ≤ ‖x₀‖ + (L : ℝ) * α * B) ∧
    (∀ {α c_lo c_hi : ℝ}, 0 ≤ c_lo → 0 ≤ c_hi →
      (∀ ℓ < L, inner ℝ (preNormState r α F x₀ ℓ) (F ℓ (radNorm r (preNormState r α F x₀ ℓ))) = 0) →
      (∀ ℓ < L, c_lo ≤ ‖F ℓ (radNorm r (preNormState r α F x₀ ℓ))‖ ∧
        ‖F ℓ (radNorm r (preNormState r α F x₀ ℓ))‖ ≤ c_hi) →
      ‖x₀‖ ^ 2 + (L : ℝ) * α ^ 2 * c_lo ^ 2 ≤ ‖preNormState r α F x₀ L‖ ^ 2 ∧
      ‖preNormState r α F x₀ L‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (L : ℝ) * α ^ 2 * c_hi ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnz ℓ h1 hL
    cases ℓ with
    | zero => omega
    | succ k => exact norm_radNorm hr.le (hnz k (Nat.lt_of_succ_le hL))
  · intro α B hα hB hnz hbd
    have hind : ∀ k ≤ L, ‖preNormState r α F x₀ k‖ ≤ ‖x₀‖ + (k : ℝ) * α * B := by
      intro k hk
      induction k with
      | zero => simp [preNormState, nonlinearResState]
      | succ k ih =>
          have hklt : k < L := Nat.lt_of_succ_le hk
          have hstep := ih (Nat.le_of_lt hklt)
          have hnr : ‖radNorm r (preNormState r α F x₀ k)‖ = r :=
            norm_radNorm hr.le (hnz k hklt)
          have hfb := hbd k hklt _ hnr
          change ‖preNormState r α F x₀ k + α • F k (radNorm r (preNormState r α F x₀ k))‖ ≤ _
          calc ‖preNormState r α F x₀ k + α • F k (radNorm r (preNormState r α F x₀ k))‖
              ≤ ‖preNormState r α F x₀ k‖ +
                  ‖α • F k (radNorm r (preNormState r α F x₀ k))‖ := norm_add_le _ _
            _ = ‖preNormState r α F x₀ k‖ +
                  α * ‖F k (radNorm r (preNormState r α F x₀ k))‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
            _ ≤ (‖x₀‖ + (k : ℝ) * α * B) + α * B :=
                  add_le_add hstep (mul_le_mul_of_nonneg_left hfb hα)
            _ = ‖x₀‖ + ((k + 1 : ℕ) : ℝ) * α * B := by push_cast; ring
    exact hind L le_rfl
  · intro α c_lo c_hi hclo hchi horth hbd
    have hind : ∀ k ≤ L,
        ‖x₀‖ ^ 2 + (k : ℝ) * α ^ 2 * c_lo ^ 2 ≤ ‖preNormState r α F x₀ k‖ ^ 2 ∧
        ‖preNormState r α F x₀ k‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (k : ℝ) * α ^ 2 * c_hi ^ 2 := by
      intro k hk
      induction k with
      | zero => simp [preNormState, nonlinearResState]
      | succ k ih =>
          have hklt : k < L := Nat.lt_of_succ_le hk
          rcases ih (Nat.le_of_lt hklt) with ⟨hlo, hhi⟩
          rcases hbd k hklt with ⟨hf_lo, hf_hi⟩
          have hpyth : ‖preNormState r α F x₀ (k + 1)‖ ^ 2 =
              ‖preNormState r α F x₀ k‖ ^ 2 +
              α ^ 2 * ‖F k (radNorm r (preNormState r α F x₀ k))‖ ^ 2 := by
            change ‖preNormState r α F x₀ k + α • F k (radNorm r (preNormState r α F x₀ k))‖ ^ 2 = _
            rw [norm_add_sq_real, inner_smul_right, horth k hklt, mul_zero, mul_zero, add_zero,
              norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hpyth]
          have hsq_lo : c_lo ^ 2 ≤ ‖F k (radNorm r (preNormState r α F x₀ k))‖ ^ 2 :=
            pow_le_pow_left₀ hclo hf_lo 2
          have hsq_hi : ‖F k (radNorm r (preNormState r α F x₀ k))‖ ^ 2 ≤ c_hi ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hf_hi 2
          constructor
          · push_cast; nlinarith [sq_nonneg α]
          · push_cast; nlinarith [sq_nonneg α]
    exact hind L le_rfl

/-- Relative branch ratio decay for unscaled orthogonal Pre-Norm (`α = 1`, `‖x_0‖ ≥ 0`):
`‖F_ℓ‖ / ‖x_ℓ‖ ≤ (c_hi / c_lo) / √ℓ` (for equal branch norms `c_lo = c_hi = c`, `≤ 1 / √ℓ`). -/
theorem preNorm_unscaled_branch_ratio_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r c_lo c_hi : ℝ} (hr : 0 < r) (hclo : 0 < c_lo) (hchi : 0 ≤ c_hi)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (F : ℕ → E → E) (x₀ : E)
    (horth : ∀ k < ℓ, inner ℝ (preNormState r 1 F x₀ k) (F k (radNorm r (preNormState r 1 F x₀ k))) = 0)
    (hbd : ∀ k < ℓ, c_lo ≤ ‖F k (radNorm r (preNormState r 1 F x₀ k))‖ ∧
      ‖F k (radNorm r (preNormState r 1 F x₀ k))‖ ≤ c_hi)
    (hcur : ‖F ℓ (radNorm r (preNormState r 1 F x₀ ℓ))‖ ≤ c_hi) :
    ‖F ℓ (radNorm r (preNormState r 1 F x₀ ℓ))‖ / ‖preNormState r 1 F x₀ ℓ‖ ≤
      (c_hi / c_lo) / Real.sqrt (ℓ : ℝ) := by
  have hnorm_lo := (preNorm_vs_postNorm_forward_norm (r := r) hr
    ℓ F x₀).2.2 hclo.le hchi horth hbd |>.1
  have hsq : (ℓ : ℝ) * c_lo ^ 2 ≤ ‖preNormState r 1 F x₀ ℓ‖ ^ 2 := by
    have : 0 ≤ ‖x₀‖ ^ 2 := sq_nonneg _
    nlinarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hsqrt_le : Real.sqrt (ℓ : ℝ) * c_lo ≤ ‖preNormState r 1 F x₀ ℓ‖ := by
    have hprod_nn : 0 ≤ Real.sqrt (ℓ : ℝ) * c_lo := mul_nonneg (Real.sqrt_nonneg _) hclo.le
    have hpsq : (Real.sqrt (ℓ : ℝ) * c_lo) ^ 2 = (ℓ : ℝ) * c_lo ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hℓpos.le]
    nlinarith [norm_nonneg (preNormState r 1 F x₀ ℓ)]
  have hden_pos : 0 < Real.sqrt (ℓ : ℝ) * c_lo := mul_pos (Real.sqrt_pos.mpr hℓpos) hclo
  calc ‖F ℓ (radNorm r (preNormState r 1 F x₀ ℓ))‖ / ‖preNormState r 1 F x₀ ℓ‖
      ≤ c_hi / (Real.sqrt (ℓ : ℝ) * c_lo) :=
        div_le_div₀ hchi hcur hden_pos hsqrt_le
    _ = (c_hi / c_lo) / Real.sqrt (ℓ : ℝ) := by field_simp [(Real.sqrt_pos.mpr hℓpos).ne', hclo.ne']

/-! ### 3. Post-Norm Gradient Decay/Explosion vs. Pre-Norm Identity Highway (`A-3`) -/

/-- Exact chain-rule Fréchet derivative of one Post-Norm layer `x ↦ radNorm r (x + F x)`. -/
theorem hasFDerivAt_postNormLayer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {F : E → E} {DF : E →L[ℝ] E} {x : E}
    (hF : HasFDerivAt F DF x) (hu : x + F x ≠ 0) :
    HasFDerivAt (fun y => radNorm r (y + F y))
      ((radNormDeriv r (x + F x)).comp (ContinuousLinearMap.id ℝ E + DF)) x :=
  HasFDerivAt.comp x (f := fun y => y + F y) (g := radNorm r)
    (hasFDerivAt_radNorm r hu) ((hasFDerivAt_id x).add hF)

/-- Exact chain-rule Fréchet derivative of one Pre-Norm layer `x ↦ x + α • F (radNorm r x)`. -/
theorem hasFDerivAt_preNormLayer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r α : ℝ) {F : E → E} {DF : E →L[ℝ] E} {x : E}
    (hx : x ≠ 0) (hF : HasFDerivAt F DF (radNorm r x)) :
    HasFDerivAt (fun y => y + α • F (radNorm r y))
      (ContinuousLinearMap.id ℝ E + α • (DF.comp (radNormDeriv r x))) x :=
  (hasFDerivAt_id x).add ((hF.comp x (hasFDerivAt_radNorm r hx)).const_smul α)

/-- Composed `L`-layer Jacobian action `J_{L-1} ∘ ⋯ ∘ J_0 (v)`. -/
def composeJac {E : Type*} (J : ℕ → E → E) (v : E) : ℕ → E
  | 0 => v
  | k + 1 => J k (composeJac J v k)

/-- **A06 Theorem 3a (Post-Norm Exponential Gradient Decay & Explosion Dichotomy)**:
Along an `L`-layer Post-Norm chain with `u_ℓ = x_ℓ + F_ℓ(x_ℓ) ≠ 0` and layer Jacobians
`J_ℓ(v) = D(radNorm r)(u_ℓ)[v + DF_ℓ(v)]`:
1. **Exponential Decay (No Warmup)**: if `‖u_ℓ‖ ≥ ρ r` and `‖v + DF_ℓ(v)‖ ≤ γ ‖v‖` (`γ < ρ`),
   then `‖J_L(v)‖ ≤ (γ / ρ)^L * ‖v‖ → 0` as `L → ∞`!
2. **Exact Pure-Residual Orthogonal Decay**: if `DF_ℓ = 0`, `‖x_ℓ‖ = r`, `‖F_ℓ‖ = c > 0`, `F_ℓ ⊥ x_ℓ`,
   then `ρ = √(1 + c²/r²)` and `‖J_L(v)‖ ≤ (1 + c²/r²)^{-L/2} * ‖v‖`;
3. **Exponential Explosion (Canceling Branch)**: if `‖u_ℓ‖ = ρ_lo * r` (`0 < ρ_lo < 1`),
   `DF_ℓ = 0`, and tangent `v` stays orthogonal to `u_ℓ` at every layer, then
   `‖J_L(v)‖ = ρ_lo^{-L} * ‖v‖ → +∞`! -/
theorem postNorm_jacobian_decay_and_explosion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (u : ℕ → E) (DF : ℕ → E →L[ℝ] E) :
    let J : ℕ → E → E := fun ℓ v => radNormDeriv r (u ℓ) (v + DF ℓ v)
    (∀ {ρ γ : ℝ}, 0 < ρ → 0 ≤ γ →
      (∀ ℓ, u ℓ ≠ 0 ∧ ρ * r ≤ ‖u ℓ‖) →
      (∀ ℓ v, ‖v + DF ℓ v‖ ≤ γ * ‖v‖) →
      (∀ L v, ‖composeJac J v L‖ ≤ (γ / ρ) ^ L * ‖v‖) ∧
      (γ < ρ → ∀ v, Tendsto (fun L : ℕ => ‖composeJac J v L‖) atTop (𝓝 0))) ∧
    (∀ {ρ_lo : ℝ}, 0 < ρ_lo →
      (∀ ℓ, u ℓ ≠ 0 ∧ ‖u ℓ‖ = ρ_lo * r) →
      (∀ ℓ, DF ℓ = 0) →
      ∀ L v, (∀ ℓ < L, inner ℝ (u ℓ) (composeJac J v ℓ) = 0) →
        ‖composeJac J v L‖ = (ρ_lo⁻¹) ^ L * ‖v‖) := by
  intro J
  refine ⟨?_, ?_⟩
  · intro ρ γ hρ hγ hu hDF
    have hbd : ∀ L v, ‖composeJac J v L‖ ≤ (γ / ρ) ^ L * ‖v‖ := by
      intro L v
      induction L with
      | zero => simp [composeJac]
      | succ k ih =>
          rcases hu k with ⟨hk_ne, hk_norm⟩
          have h1 := (norm_fderiv_radNorm_props hr.le hk_ne (composeJac J v k + DF k (composeJac J v k))).2.1
          have h2 := hDF k (composeJac J v k)
          have hratio : r / ‖u k‖ ≤ 1 / ρ := by
            have hpos : 0 < ρ * r := mul_pos hρ hr
            rw [div_le_div_iff₀ (norm_pos_iff.mpr hk_ne) hρ]
            linarith
          change ‖radNormDeriv r (u k) (composeJac J v k + DF k (composeJac J v k))‖ ≤ _
          calc ‖radNormDeriv r (u k) (composeJac J v k + DF k (composeJac J v k))‖
              ≤ (r / ‖u k‖) * ‖composeJac J v k + DF k (composeJac J v k)‖ := h1
            _ ≤ (1 / ρ) * (γ * ‖composeJac J v k‖) :=
                mul_le_mul hratio h2 (norm_nonneg _) (one_div_nonneg.mpr hρ.le)
            _ = (γ / ρ) * ‖composeJac J v k‖ := by ring
            _ ≤ (γ / ρ) * ((γ / ρ) ^ k * ‖v‖) :=
                mul_le_mul_of_nonneg_left ih (div_nonneg hγ hρ.le)
            _ = (γ / ρ) ^ (k + 1) * ‖v‖ := by rw [pow_succ']; ring
    refine ⟨hbd, fun hlt v => ?_⟩
    have hq_nn : 0 ≤ γ / ρ := div_nonneg hγ hρ.le
    have hq_lt : γ / ρ < 1 := (div_lt_one hρ).mpr hlt
    have ht0 : Tendsto (fun L : ℕ => (γ / ρ) ^ L * ‖v‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const ‖v‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun L => norm_nonneg _) (fun L => hbd L v)
  · intro ρ_lo hρ hu hDF L v horth
    induction L with
    | zero => simp [composeJac]
    | succ k ih =>
        rcases hu k with ⟨hk_ne, hk_norm⟩
        have hih := ih (fun ℓ hℓ => horth ℓ (Nat.lt_succ_of_lt hℓ))
        have hstep := (norm_fderiv_radNorm_props hr.le hk_ne (composeJac J v k)).2.2.1
          (horth k (Nat.lt_succ_self k))
        have hratio : r / ‖u k‖ = ρ_lo⁻¹ := by
          rw [hk_norm]; field_simp [hr.ne', hρ.ne']
        change ‖radNormDeriv r (u k) (composeJac J v k + DF k (composeJac J v k))‖ = _
        rw [hDF k, ContinuousLinearMap.zero_apply, add_zero, hstep, hratio, hih, pow_succ']
        ring

/-- **A06 Theorem 3b (Pre-Norm Identity-Skip Gradient Highway & Uniform `L`-Independent Bounds)**:
For `L`-layer Pre-Norm Jacobians `J_ℓ(v) = v + α • DF_ℓ(radNormDeriv r x_ℓ v)`:
1. **Exact Identity-Skip Highway**: `composeJac J v L = v + α • ∑ ℓ ∈ Finset.range L, B_ℓ(composeJac J v ℓ)`;
2. **`α = 1/L` Uniform Two-Sided Sandwich (Zero Vanishing, Zero Explosion)**: whenever `‖x_ℓ‖ ≥ r`
   and `‖DF_ℓ‖ ≤ M_F` (`M_F ≥ 0`), for ALL `L ≥ 1`:
   - `‖composeJac J v L - v‖ ≤ (e^{M_F} - 1) ‖v‖`,
   - `(2 - e^{M_F}) ‖v‖ ≤ ‖composeJac J v L‖ ≤ e^{M_F} ‖v‖` (strictly positive floor for ALL `M_F < log 2`!);
3. **`α = 1/√L` Orthogonal-Branch Variance Preservation**: if `⟪w, B_ℓ w⟫ = 0` and `‖B_ℓ w‖ ≤ M ‖w‖`,
   then `‖v‖² ≤ ‖composeJac J v L‖² ≤ e^{M²} ‖v‖²` uniformly for ALL `L ≥ 1`! -/
theorem preNorm_jacobian_highway_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : ℕ → E) (DF : ℕ → E →L[ℝ] E) :
    let B : ℕ → E → E := fun ℓ w => DF ℓ (radNormDeriv r (x ℓ) w)
    let J : ℝ → ℕ → E → E := fun α ℓ w => w + α • B ℓ w
    (∀ α L v, composeJac (J α) v L =
      v + α • ∑ ℓ ∈ Finset.range L, B ℓ (composeJac (J α) v ℓ)) ∧
    (∀ {L : ℕ} (hL : 0 < L) {M_F : ℝ}, 0 ≤ M_F →
      (∀ ℓ < L, x ℓ ≠ 0 ∧ r ≤ ‖x ℓ‖) →
      (∀ ℓ < L, ∀ w, ‖DF ℓ w‖ ≤ M_F * ‖w‖) →
      ∀ v : E,
        ‖composeJac (J (1 / (L : ℝ))) v L - v‖ ≤ (Real.exp M_F - 1) * ‖v‖ ∧
        (2 - Real.exp M_F) * ‖v‖ ≤ ‖composeJac (J (1 / (L : ℝ))) v L‖ ∧
        ‖composeJac (J (1 / (L : ℝ))) v L‖ ≤ Real.exp M_F * ‖v‖) ∧
    (∀ {L : ℕ} (hL : 0 < L) {M : ℝ}, 0 ≤ M →
      (∀ ℓ < L, ∀ w, inner ℝ w (B ℓ w) = 0 ∧ ‖B ℓ w‖ ≤ M * ‖w‖) →
      ∀ v : E,
        ‖v‖ ^ 2 ≤ ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v L‖ ^ 2 ∧
        ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v L‖ ^ 2 ≤ Real.exp (M ^ 2) * ‖v‖ ^ 2) := by
  intro B J
  have htel : ∀ α L v, composeJac (J α) v L =
      v + α • ∑ ℓ ∈ Finset.range L, B ℓ (composeJac (J α) v ℓ) := by
    intro α L v
    induction L with
    | zero => simp [composeJac]
    | succ k ih =>
        rw [Finset.sum_range_succ, smul_add, ← add_assoc, ← ih]
        rfl
  refine ⟨htel, ?_, ?_⟩
  · intro L hL M_F hM hx hDF v
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hB_bd : ∀ ℓ < L, ∀ w : E, ‖B ℓ w‖ ≤ M_F * ‖w‖ := fun ℓ hℓ w => by
      rcases hx ℓ hℓ with ⟨hne, hge⟩
      have h1 := hDF ℓ hℓ (radNormDeriv r (x ℓ) w)
      have h2 := (norm_fderiv_radNorm_props hr.le hne w).2.1
      have hrat : r / ‖x ℓ‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr hne)).mpr hge
      calc ‖DF ℓ (radNormDeriv r (x ℓ) w)‖
          ≤ M_F * ‖radNormDeriv r (x ℓ) w‖ := h1
        _ ≤ M_F * ((r / ‖x ℓ‖) * ‖w‖) := mul_le_mul_of_nonneg_left h2 hM
        _ ≤ M_F * (1 * ‖w‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrat (norm_nonneg w)) hM
        _ = M_F * ‖w‖ := by ring
    have hdiff_step : ∀ k ≤ L,
        ‖composeJac (J (1 / (L : ℝ))) v k - v‖ ≤
          ((1 + M_F / (L : ℝ)) ^ k - 1) * ‖v‖ := by
      intro k hk
      induction k with
      | zero => simp [composeJac]
      | succ k ih =>
          have hklt : k < L := Nat.lt_of_succ_le hk
          have hih := ih (Nat.le_of_lt hklt)
          have hcur_bd : ‖composeJac (J (1 / (L : ℝ))) v k‖ ≤
              (1 + M_F / (L : ℝ)) ^ k * ‖v‖ := by
            have := norm_sub_norm_le (composeJac (J (1 / (L : ℝ))) v k) v
            linarith
          have hnext : composeJac (J (1 / (L : ℝ))) v (k + 1) - v =
              (composeJac (J (1 / (L : ℝ))) v k - v) +
                (1 / (L : ℝ)) • B k (composeJac (J (1 / (L : ℝ))) v k) := by
            change (composeJac (J (1 / (L : ℝ))) v k +
              (1 / (L : ℝ)) • B k (composeJac (J (1 / (L : ℝ))) v k)) - v = _
            abel
          rw [hnext]
          calc ‖(composeJac (J (1 / (L : ℝ))) v k - v) +
                  (1 / (L : ℝ)) • B k (composeJac (J (1 / (L : ℝ))) v k)‖
              ≤ ‖composeJac (J (1 / (L : ℝ))) v k - v‖ +
                  ‖(1 / (L : ℝ)) • B k (composeJac (J (1 / (L : ℝ))) v k)‖ := norm_add_le _ _
            _ = ‖composeJac (J (1 / (L : ℝ))) v k - v‖ +
                  (1 / (L : ℝ)) * ‖B k (composeJac (J (1 / (L : ℝ))) v k)‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hLpos)]
            _ ≤ ((1 + M_F / (L : ℝ)) ^ k - 1) * ‖v‖ +
                  (1 / (L : ℝ)) * (M_F * ((1 + M_F / (L : ℝ)) ^ k * ‖v‖)) := by
                  gcongr
                  exact le_trans (hB_bd k hklt _) (mul_le_mul_of_nonneg_left hcur_bd hM)
            _ = ((1 + M_F / (L : ℝ)) ^ (k + 1) - 1) * ‖v‖ := by rw [pow_succ']; ring
    have hexp_bd : (1 + M_F / (L : ℝ)) ^ L ≤ Real.exp M_F := by
      have h1 : 1 + M_F / (L : ℝ) ≤ Real.exp (M_F / (L : ℝ)) := by
        linarith [Real.add_one_le_exp (M_F / (L : ℝ))]
      calc (1 + M_F / (L : ℝ)) ^ L ≤ Real.exp (M_F / (L : ℝ)) ^ L :=
            pow_le_pow_left₀ (by linarith [div_nonneg hM hLpos.le]) h1 L
        _ = Real.exp ((L : ℝ) * (M_F / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
        _ = Real.exp M_F := by congr 1; field_simp [hLpos.ne']
    have hdiff : ‖composeJac (J (1 / (L : ℝ))) v L - v‖ ≤ (Real.exp M_F - 1) * ‖v‖ :=
      le_trans (hdiff_step L le_rfl) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
    refine ⟨hdiff, ?_, ?_⟩
    · have := norm_sub_norm_le v (composeJac (J (1 / (L : ℝ))) v L)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_sub_norm_le (composeJac (J (1 / (L : ℝ))) v L) v
      linarith
  · intro L hL M hM hB v
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hind : ∀ k ≤ L,
        ‖v‖ ^ 2 ≤ ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2 ∧
        ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2 ≤
          (1 + M ^ 2 / (L : ℝ)) ^ k * ‖v‖ ^ 2 := by
      intro k hk
      induction k with
      | zero => simp [composeJac]
      | succ k ih =>
          have hklt : k < L := Nat.lt_of_succ_le hk
          rcases ih (Nat.le_of_lt hklt) with ⟨hlo, hhi⟩
          rcases hB k hklt (composeJac (J (1 / Real.sqrt (L : ℝ))) v k) with ⟨horth, hnb⟩
          have hα_sq : (1 / Real.sqrt (L : ℝ)) ^ 2 = 1 / (L : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt hLpos.le]
          have hpyth : ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v (k + 1)‖ ^ 2 =
              ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2 +
              (1 / (L : ℝ)) * ‖B k (composeJac (J (1 / Real.sqrt (L : ℝ))) v k)‖ ^ 2 := by
            change ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k +
              (1 / Real.sqrt (L : ℝ)) • B k (composeJac (J (1 / Real.sqrt (L : ℝ))) v k)‖ ^ 2 = _
            rw [norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
              norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hα_sq]
          rw [hpyth]
          have hnb_sq : ‖B k (composeJac (J (1 / Real.sqrt (L : ℝ))) v k)‖ ^ 2 ≤
              M ^ 2 * ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hnb 2
            rwa [mul_pow] at this
          constructor
          · have : 0 ≤ (1 / (L : ℝ)) * ‖B k (composeJac (J (1 / Real.sqrt (L : ℝ))) v k)‖ ^ 2 :=
              mul_nonneg (one_div_nonneg.mpr hLpos.le) (sq_nonneg _)
            linarith
          · calc ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2 +
                    (1 / (L : ℝ)) * ‖B k (composeJac (J (1 / Real.sqrt (L : ℝ))) v k)‖ ^ 2
                ≤ (1 + M ^ 2 / (L : ℝ)) * ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2 := by
                    have hmul := mul_le_mul_of_nonneg_left hnb_sq (one_div_nonneg.mpr hLpos.le)
                    have hrw : 1 / (L : ℝ) * (M ^ 2 * ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2) =
                        (M ^ 2 / (L : ℝ)) * ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v k‖ ^ 2 := by ring
                    linarith
              _ ≤ (1 + M ^ 2 / (L : ℝ)) * ((1 + M ^ 2 / (L : ℝ)) ^ k * ‖v‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hhi (by linarith [div_nonneg (sq_nonneg M) hLpos.le])
              _ = (1 + M ^ 2 / (L : ℝ)) ^ (k + 1) * ‖v‖ ^ 2 := by rw [pow_succ']; ring
    rcases hind L le_rfl with ⟨hlo, hhi⟩
    have hexp_bd : (1 + M ^ 2 / (L : ℝ)) ^ L ≤ Real.exp (M ^ 2) := by
      have h1 : 1 + M ^ 2 / (L : ℝ) ≤ Real.exp (M ^ 2 / (L : ℝ)) := by
        linarith [Real.add_one_le_exp (M ^ 2 / (L : ℝ))]
      calc (1 + M ^ 2 / (L : ℝ)) ^ L ≤ Real.exp (M ^ 2 / (L : ℝ)) ^ L :=
            pow_le_pow_left₀ (by linarith [div_nonneg (sq_nonneg M) hLpos.le]) h1 L
        _ = Real.exp ((L : ℝ) * (M ^ 2 / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
        _ = Real.exp (M ^ 2) := by congr 1; field_simp [hLpos.ne']
    exact ⟨hlo, le_trans hhi (mul_le_mul_of_nonneg_right hexp_bd (sq_nonneg ‖v‖))⟩

/-! ### 4. Non-Symmetric & Causal Stochastic Contraction (`D-2`) -/

/-- Row-stochastic attention action `(attnApply A x) i = ∑_j A i j • x j` in ANY vector space. -/
def attnApply {T : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Fin T → Fin T → ℝ) (x : Fin T → E) : Fin T → E :=
  fun i => ∑ j : Fin T, A i j • x j

/-- **A06 Theorem 4a (Dobrushin Contraction for Non-Symmetric / Time-Varying Attention)**:
For ANY sequence of (possibly non-symmetric, causal!) row-stochastic matrices `A ℓ` satisfying the
pairwise overlap floor `m ≤ ∑_k min(A ℓ i₁ k, A ℓ i₂ k)` (`0 ≤ m ≤ 1`), iterating
`x_{ℓ+1} = attnApply (A ℓ) x_ℓ` in ANY real normed space `E` contracts the pairwise token diameter
at exact geometric rate `(1 - m)^L`:
`∀ i j, ‖x_L i - x_L j‖ ≤ (1 - m)^L * D₀` (and `tokenVar (x_L) ≤ (T / 2) * (1 - m)^{2L} * D₀²`)! -/
theorem rowStoch_dobrushin_contraction {T : ℕ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j : Fin T, A ℓ i j = 1)
    (hovlp : ∀ ℓ i₁ i₂, m ≤ ∑ k : Fin T, min (A ℓ i₁ k) (A ℓ i₂ k))
    (x₀ : Fin T → E) {D₀ : ℝ} (hD₀ : ∀ i j, ‖x₀ i - x₀ j‖ ≤ D₀) :
    let iterX : ℕ → Fin T → E := fun L => Nat.rec x₀ (fun ℓ x => attnApply (A ℓ) x) L
    ∀ L : ℕ,
      (∀ i j, ‖iterX L i - iterX L j‖ ≤ (1 - m) ^ L * D₀) ∧
      tokenVar (iterX L) ≤ ((T : ℝ) / 2) * (1 - m) ^ (2 * L) * D₀ ^ 2 := by
  intro iterX
  have hD₀_nn : 0 ≤ D₀ := by
    have := hD₀ ⟨0, hT⟩ ⟨0, hT⟩; simpa using this
  have hstep : ∀ (ℓ : ℕ) (x : Fin T → E) (D : ℝ), 0 ≤ D →
      (∀ i j, ‖x i - x j‖ ≤ D) →
      ∀ i₁ i₂ : Fin T, ‖attnApply (A ℓ) x i₁ - attnApply (A ℓ) x i₂‖ ≤ (1 - m) * D := by
    intro ℓ x D hD hx i₁ i₂
    let c : Fin T → ℝ := fun k => min (A ℓ i₁ k) (A ℓ i₂ k)
    let r₁ : Fin T → ℝ := fun k => A ℓ i₁ k - c k
    let r₂ : Fin T → ℝ := fun k => A ℓ i₂ k - c k
    let ρ : ℝ := 1 - ∑ k : Fin T, c k
    have hr₁_nn : ∀ k, 0 ≤ r₁ k := fun k => sub_nonneg.mpr (min_le_left _ _)
    have hr₂_nn : ∀ k, 0 ≤ r₂ k := fun k => sub_nonneg.mpr (min_le_right _ _)
    have hsum_r₁ : ∑ k : Fin T, r₁ k = ρ := by
      simp only [r₁, ρ, Finset.sum_sub_distrib, hrow ℓ i₁]
    have hsum_r₂ : ∑ k : Fin T, r₂ k = ρ := by
      simp only [r₂, ρ, Finset.sum_sub_distrib, hrow ℓ i₂]
    have hρ_le : ρ ≤ 1 - m := by linarith [hovlp ℓ i₁ i₂]
    have hρ_nn : 0 ≤ ρ := by
      rw [← hsum_r₁]; exact Finset.sum_nonneg fun k _ => hr₁_nn k
    have hdiff : attnApply (A ℓ) x i₁ - attnApply (A ℓ) x i₂ =
        (∑ k : Fin T, r₁ k • x k) - ∑ l : Fin T, r₂ l • x l := by
      unfold attnApply
      simp only [r₁, r₂, sub_smul, Finset.sum_sub_distrib]
      abel
    rw [hdiff]
    by_cases hρ0 : ρ = 0
    · have h1z : ∀ k, r₁ k = 0 := fun k => by
        have hle : r₁ k ≤ ∑ j : Fin T, r₁ j :=
          Finset.single_le_sum (fun j _ => hr₁_nn j) (Finset.mem_univ k)
        linarith [hr₁_nn k]
      have h2z : ∀ l, r₂ l = 0 := fun l => by
        have hle : r₂ l ≤ ∑ j : Fin T, r₂ j :=
          Finset.single_le_sum (fun j _ => hr₂_nn j) (Finset.mem_univ l)
        linarith [hr₂_nn l]
      simp [h1z, h2z]
      exact mul_nonneg (by linarith) hD
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
      have hrepr : (∑ k : Fin T, r₁ k • x k) - (∑ l : Fin T, r₂ l • x l) =
          ρ⁻¹ • ∑ k : Fin T, ∑ l : Fin T, (r₁ k * r₂ l) • (x k - x l) := by
        have hterm : ∑ k : Fin T, ∑ l : Fin T, (r₁ k * r₂ l) • (x k - x l) =
            ρ • (∑ k : Fin T, r₁ k • x k) - ρ • (∑ l : Fin T, r₂ l • x l) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            calc ∑ l : Fin T, (r₁ k * r₂ l) • x k
                = (∑ l : Fin T, r₁ k * r₂ l) • x k := Finset.sum_smul.symm
              _ = (r₁ k * ∑ l : Fin T, r₂ l) • x k := by rw [← Finset.mul_sum]
              _ = ρ • (r₁ k • x k) := by rw [hsum_r₂, mul_comm, smul_smul]
          · rw [Finset.sum_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            calc ∑ k : Fin T, (r₁ k * r₂ l) • x l
                = (∑ k : Fin T, r₁ k * r₂ l) • x l := Finset.sum_smul.symm
              _ = ((∑ k : Fin T, r₁ k) * r₂ l) • x l := by rw [← Finset.sum_mul]
              _ = ρ • (r₂ l • x l) := by rw [hsum_r₁, smul_smul]
        rw [hterm, ← smul_sub, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
      rw [hrepr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      have hsum_bd : ‖∑ k : Fin T, ∑ l : Fin T, (r₁ k * r₂ l) • (x k - x l)‖ ≤ ρ ^ 2 * D := by
        calc ‖∑ k : Fin T, ∑ l : Fin T, (r₁ k * r₂ l) • (x k - x l)‖
            ≤ ∑ k : Fin T, ‖∑ l : Fin T, (r₁ k * r₂ l) • (x k - x l)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin T, ∑ l : Fin T, ‖(r₁ k * r₂ l) • (x k - x l)‖ :=
                Finset.sum_le_sum fun k _ => norm_sum_le _ _
          _ = ∑ k : Fin T, ∑ l : Fin T, (r₁ k * r₂ l) * ‖x k - x l‖ := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                rw [norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (hr₁_nn k) (hr₂_nn l))]
          _ ≤ ∑ k : Fin T, ∑ l : Fin T, (r₁ k * r₂ l) * D :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
                  mul_le_mul_of_nonneg_left (hx k l) (mul_nonneg (hr₁_nn k) (hr₂_nn l))
          _ = (∑ k : Fin T, r₁ k) * (∑ l : Fin T, r₂ l) * D := by
                simp_rw [← Finset.sum_mul]
                rw [Finset.sum_mul_sum]
          _ = ρ ^ 2 * D := by rw [hsum_r₁, hsum_r₂]; ring
      calc ρ⁻¹ * ‖∑ k : Fin T, ∑ l : Fin T, (r₁ k * r₂ l) • (x k - x l)‖
          ≤ ρ⁻¹ * (ρ ^ 2 * D) := mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hρ_pos.le)
        _ = ρ * D := by field_simp [hρ_pos.ne']
        _ ≤ (1 - m) * D := mul_le_mul_of_nonneg_right hρ_le hD
  have hdiam : ∀ L : ℕ, ∀ i j, ‖iterX L i - iterX L j‖ ≤ (1 - m) ^ L * D₀ := by
    intro L
    induction L with
    | zero => intro i j; simpa [iterX] using hD₀ i j
    | succ k ih =>
        intro i j
        have h := hstep k (iterX k) ((1 - m) ^ k * D₀)
          (mul_nonneg (pow_nonneg (by linarith) k) hD₀_nn) ih i j
        simpa [iterX, pow_succ', mul_assoc] using h
  intro L
  refine ⟨hdiam L, ?_⟩
  by_cases hT : 0 < T
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hmean_bd : ∀ i : Fin T, ‖iterX L i - tokenMean (iterX L)‖ ≤ (1 - m) ^ L * D₀ := by
      intro i
      have heq : iterX L i - tokenMean (iterX L) =
          (T : ℝ)⁻¹ • ∑ j : Fin T, (iterX L i - iterX L j) := by
        unfold tokenMean
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTpos)]
      calc (T : ℝ)⁻¹ * ‖∑ j : Fin T, (iterX L i - iterX L j)‖
          ≤ (T : ℝ)⁻¹ * ∑ j : Fin T, ‖iterX L i - iterX L j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hTpos.le)
        _ ≤ (T : ℝ)⁻¹ * ∑ _j : Fin T, ((1 - m) ^ L * D₀) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdiam L i j)
              (inv_nonneg.mpr hTpos.le)
        _ = (1 - m) ^ L * D₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hTpos.ne']
    unfold tokenVar
    calc (1 / 2 : ℝ) * ∑ i : Fin T, ‖iterX L i - tokenMean (iterX L)‖ ^ 2
        ≤ (1 / 2 : ℝ) * ∑ _i : Fin T, ((1 - m) ^ L * D₀) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          exact pow_le_pow_left₀ (norm_nonneg _) (hmean_bd i) 2
      _ = ((T : ℝ) / 2) * (1 - m) ^ (2 * L) * D₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
            ← pow_mul, mul_comm L 2]
          ring
  · have hT0 : T = 0 := by omega
    subst hT0; simp [tokenVar]

/-- **A06 Corollary 4b (Direct Bridge to `A07.causalWeight`: Full-Vector `<BOS>` Sink Contraction)**:
Any sequence of causal softmax score matrices `S ℓ` with `<BOS>` sink floor
`causalWeight (S ℓ) i 0 ≥ m` satisfies Dobrushin overlap `m` and contracts the full vector
token diameter at rate `(1 - m)^L` in ANY real normed space `E`! -/
theorem causal_sink_vector_contraction {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℕ → Matrix (Fin T) (Fin T) ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hsink : ∀ ℓ i, m ≤ causalWeight (S ℓ) i ⟨0, hT⟩)
    (x₀ : Fin T → E) {D₀ : ℝ} (hD₀ : ∀ i j, ‖x₀ i - x₀ j‖ ≤ D₀) :
    let iterX : ℕ → Fin T → E := fun L => Nat.rec x₀ (fun ℓ x => attnApply (causalWeight (S ℓ)) x) L
    ∀ L : ℕ, ∀ i j, ‖iterX L i - iterX L j‖ ≤ (1 - m) ^ L * D₀ := by
  intro iterX L
  have hprops := fun ℓ => causalSoftmaxAttn_props (S ℓ) (S ℓ) (0 : Matrix (Fin T) (Fin 1) ℝ) 0
  have hovlp : ∀ ℓ i₁ i₂, m ≤ ∑ k : Fin T, min (causalWeight (S ℓ) i₁ k) (causalWeight (S ℓ) i₂ k) :=
    fun ℓ i₁ i₂ => by
      have h0 : m ≤ min (causalWeight (S ℓ) i₁ ⟨0, hT⟩) (causalWeight (S ℓ) i₂ ⟨0, hT⟩) :=
        le_min (hsink ℓ i₁) (hsink ℓ i₂)
      have hle : min (causalWeight (S ℓ) i₁ ⟨0, hT⟩) (causalWeight (S ℓ) i₂ ⟨0, hT⟩) ≤
          ∑ k : Fin T, min (causalWeight (S ℓ) i₁ k) (causalWeight (S ℓ) i₂ k) :=
        Finset.single_le_sum
          (f := fun k : Fin T => min (causalWeight (S ℓ) i₁ k) (causalWeight (S ℓ) i₂ k))
          (fun k _ => le_min ((hprops ℓ).1 i₁ k) ((hprops ℓ).1 i₂ k))
          (Finset.mem_univ (⟨0, hT⟩ : Fin T))
      linarith
  exact (rowStoch_dobrushin_contraction hT (fun ℓ => causalWeight (S ℓ)) hm0 hm1
    (fun ℓ => (hprops ℓ).1) (fun ℓ => (hprops ℓ).2.1) hovlp x₀ hD₀ L).1

/-- Helper: Jensen inequality for `‖∑_j p_j v_j‖² ≤ ∑_j p_j ‖v_j‖²` in ANY real inner product space. -/
lemma norm_sum_smul_sq_le_of_stoch {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : Fin T → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (v : Fin T → E) :
    ‖∑ j : Fin T, p j • v j‖ ^ 2 ≤ ∑ j : Fin T, p j * ‖v j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ j : Fin T, ∑ k : Fin T, p j * p k * ‖v j - v k‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hp j) (hp k)) (sq_nonneg _)
  have hid : ∑ j : Fin T, ∑ k : Fin T, p j * p k * ‖v j - v k‖ ^ 2 =
      2 * ((∑ j : Fin T, p j * ‖v j‖ ^ 2) - ‖∑ j : Fin T, p j • v j‖ ^ 2) := by
    have hexp : ∀ j k : Fin T, p j * p k * ‖v j - v k‖ ^ 2 =
        p k * (p j * ‖v j‖ ^ 2) + p j * (p k * ‖v k‖ ^ 2) -
          2 * inner ℝ (p j • v j) (p k • v k) := fun j k => by
      rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin T, ∑ k : Fin T, p k * (p j * ‖v j‖ ^ 2) =
        ∑ j : Fin T, p j * ‖v j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hsum, one_mul]
    have h2 : ∑ j : Fin T, ∑ k : Fin T, p j * (p k * ‖v k‖ ^ 2) =
        ∑ k : Fin T, p k * ‖v k‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, hsum, one_mul]
    have h3 : ∑ j : Fin T, ∑ k : Fin T, 2 * inner ℝ (p j • v j) (p k • v k) =
        2 * ‖∑ j : Fin T, p j • v j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, Finset.mul_sum]
    rw [h1, h2, h3]; ring
  linarith

/-- Helper: the mean minimizes sum of squared distances in ANY real inner product space. -/
lemma tokenVar_le_centered_at {T : ℕ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : Fin T → E) (c : E) :
    tokenVar y ≤ (1 / 2 : ℝ) * ∑ i : Fin T, ‖y i - c‖ ^ 2 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set μ := tokenMean y
  have hsum_c : ∑ i : Fin T, (y i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [μ, tokenMean]
    rw [smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul, sub_self]
  have hid : ∑ i : Fin T, ‖y i - c‖ ^ 2 =
      (∑ i : Fin T, ‖y i - μ‖ ^ 2) + (T : ℝ) * ‖μ - c‖ ^ 2 := by
    have hpt : ∀ i : Fin T, ‖y i - c‖ ^ 2 =
        ‖y i - μ‖ ^ 2 + 2 * inner ℝ (y i - μ) (μ - c) + ‖μ - c‖ ^ 2 := fun i => by
      have : y i - c = (y i - μ) + (μ - c) := by abel
      rw [this, norm_add_sq_real]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_c,
      inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  unfold tokenVar
  have hnn : 0 ≤ (T : ℝ) * ‖μ - c‖ ^ 2 := mul_nonneg hTpos.le (sq_nonneg _)
  linarith

/-- **A06 Theorem 4c (Non-Symmetric `L²` Variance Bounds & Doubly-Stochastic Collapse)**:
In ANY real inner product space `E` and for ANY `T ≥ 1`:
1. **General non-symmetric row-stochastic matrix** with column-sum cap `∑_i A_{ij} ≤ C_col`:
   `tokenVar (attnApply A x) ≤ C_col * tokenVar x`;
2. **Non-symmetric doubly-stochastic matrix** (`∑_j A_{ij} = ∑_i A_{ij} = 1`) with uniform floor
   `A_{ij} ≥ m ≥ 0` (NO symmetry required!):
   `tokenVar (attnApply A x) ≤ (1 - T * m)² * tokenVar x`! -/
theorem nonsym_l2_var_contraction {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Fin T → Fin T → ℝ) (hnn : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (x : Fin T → E) :
    (∀ {C_col : ℝ}, (∀ j, ∑ i, A i j ≤ C_col) →
      tokenVar (attnApply A x) ≤ C_col * tokenVar x) ∧
    ((∀ j, ∑ i, A i j = 1) → ∀ {m : ℝ}, 0 ≤ m → (∀ i j, m ≤ A i j) →
      tokenVar (attnApply A x) ≤ (1 - (T : ℝ) * m) ^ 2 * tokenVar x) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set μ := tokenMean x
  have hsum_c : ∑ j : Fin T, (x j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [μ, tokenMean]
    rw [smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul, sub_self]
  have hshift : ∀ i, attnApply A x i - μ = ∑ j : Fin T, A i j • (x j - μ) := fun i => by
    unfold attnApply
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow i, one_smul]
  refine ⟨?_, ?_⟩
  · intro C_col hcol
    calc tokenVar (attnApply A x)
        ≤ (1 / 2 : ℝ) * ∑ i : Fin T, ‖attnApply A x i - μ‖ ^ 2 :=
          tokenVar_le_centered_at hT (attnApply A x) μ
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A i j * ‖x j - μ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          rw [hshift i]
          exact norm_sum_smul_sq_le_of_stoch (A i) (hnn i) (hrow i) (fun j => x j - μ)
      _ = (1 / 2 : ℝ) * ∑ j : Fin T, (∑ i : Fin T, A i j) * ‖x j - μ‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * ∑ j : Fin T, C_col * ‖x j - μ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = C_col * tokenVar x := by
          unfold tokenVar; rw [← Finset.mul_sum]; ring
  · intro hcol m hm hfloor
    have hTm_le : (T : ℝ) * m ≤ 1 := by
      have hs := hrow ⟨0, hT⟩
      have hle : ∑ _j : Fin T, m ≤ ∑ j : Fin T, A ⟨0, hT⟩ j :=
        Finset.sum_le_sum fun j _ => hfloor ⟨0, hT⟩ j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs] at hle
      exact hle
    by_cases hTm : 1 - (T : ℝ) * m = 0
    · have hA_eq : ∀ i j, A i j = m := fun i j => by
        by_contra hne
        have hlt : m < A i j := lt_of_le_of_ne (hfloor i j) (Ne.symm hne)
        have hsum_gt : ∑ _k : Fin T, m < ∑ k : Fin T, A i k :=
          Finset.sum_lt_sum (fun k _ => hfloor i k) ⟨j, Finset.mem_univ j, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrow i] at hsum_gt
        linarith
      have hzero : ∀ i, attnApply A x i - μ = 0 := fun i => by
        rw [hshift i]; simp_rw [hA_eq, ← Finset.smul_sum, hsum_c, smul_zero]
      have hvt : tokenVar (attnApply A x) ≤ 0 := by
        have h1 := tokenVar_le_centered_at hT (attnApply A x) μ
        simp_rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
          mul_zero] at h1
        exact h1
      rw [hTm, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
      exact hvt
    · have hα_pos : 0 < 1 - (T : ℝ) * m := lt_of_le_of_ne (by linarith) (Ne.symm hTm)
      let B : Fin T → Fin T → ℝ := fun i j => (A i j - m) / (1 - (T : ℝ) * m)
      have hB_nn : ∀ i j, 0 ≤ B i j := fun i j =>
        div_nonneg (sub_nonneg.mpr (hfloor i j)) hα_pos.le
      have hB_row : ∀ i, ∑ j : Fin T, B i j = 1 := fun i => by
        simp only [B, ← Finset.sum_div, Finset.sum_sub_distrib, hrow i,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact div_self hα_pos.ne'
      have hB_col : ∀ j, ∑ i : Fin T, B i j = 1 := fun j => by
        simp only [B, ← Finset.sum_div, Finset.sum_sub_distrib, hcol j,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact div_self hα_pos.ne'
      have hshift_B : ∀ i, attnApply A x i - μ =
          (1 - (T : ℝ) * m) • ∑ j : Fin T, B i j • (x j - μ) := fun i => by
        rw [hshift i, Finset.smul_sum]
        have h1 : ∑ j : Fin T, A i j • (x j - μ) =
            ∑ j : Fin T, (A i j - m) • (x j - μ) := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_c, smul_zero, sub_zero]
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1; simp only [B]
        exact (mul_div_cancel₀ (A i j - m) hα_pos.ne').symm
      calc tokenVar (attnApply A x)
          ≤ (1 / 2 : ℝ) * ∑ i : Fin T, ‖attnApply A x i - μ‖ ^ 2 :=
            tokenVar_le_centered_at hT (attnApply A x) μ
        _ = (1 - (T : ℝ) * m) ^ 2 *
              ((1 / 2 : ℝ) * ∑ i : Fin T, ‖∑ j : Fin T, B i j • (x j - μ)‖ ^ 2) := by
            have hpt : ∀ i, ‖attnApply A x i - μ‖ ^ 2 =
                (1 - (T : ℝ) * m) ^ 2 * ‖∑ j : Fin T, B i j • (x j - μ)‖ ^ 2 := fun i => by
              rw [hshift_B i, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
            simp_rw [hpt, ← Finset.mul_sum]; ring
        _ ≤ (1 - (T : ℝ) * m) ^ 2 *
              ((1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, B i j * ‖x j - μ‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
                norm_sum_smul_sq_le_of_stoch (B i) (hB_nn i) (hB_row i) (fun j => x j - μ))
                (by norm_num)) (sq_nonneg _)
        _ = (1 - (T : ℝ) * m) ^ 2 * tokenVar x := by
            congr 1; unfold tokenVar; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_mul, hB_col j, one_mul]

/-! ### 5. ResNet Skip + Nonlinear MLP Counter-Balance Against Rank Collapse (`D-2`) -/

/-- Helper: `L²` token seminorm `σ(x) = √(2 * tokenVar x)` obeys the reverse triangle inequality. -/
lemma sqrt_two_tokenVar_add_ge {T : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Fin T → E) :
    Real.sqrt (2 * tokenVar x) - Real.sqrt (2 * tokenVar y) ≤
      Real.sqrt (2 * tokenVar (fun i => x i + y i)) := by
  have hdef : ∀ z : Fin T → E,
      2 * tokenVar z = ∑ i : Fin T, ‖z i - tokenMean z‖ ^ 2 := fun z => by
    unfold tokenVar; ring
  have hmean_add : ∀ i, (x i + y i) - tokenMean (fun j => x j + y j) =
      (x i - tokenMean x) + (y i - tokenMean y) := fun i => by
    unfold tokenMean; rw [Finset.sum_add_distrib, smul_add]; abel
  let vx : EuclideanSpace ℝ (Fin T) :=
    WithLp.equiv 2 (Fin T → ℝ) |>.symm fun i => ‖x i - tokenMean x‖
  let vy : EuclideanSpace ℝ (Fin T) :=
    WithLp.equiv 2 (Fin T → ℝ) |>.symm fun i => ‖y i - tokenMean y‖
  have hvx : ‖vx‖ = Real.sqrt (2 * tokenVar x) := by
    rw [hdef x, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [vx]
  have hvy : ‖vy‖ = Real.sqrt (2 * tokenVar y) := by
    rw [hdef y, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [vy]
  have hcs : ∑ i : Fin T, ‖x i - tokenMean x‖ * ‖y i - tokenMean y‖ ≤
      Real.sqrt (2 * tokenVar x) * Real.sqrt (2 * tokenVar y) := by
    have h := real_inner_le_norm vx vy
    rw [hvx, hvy] at h
    convert h using 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vx, vy, mul_comm]
  have hsum_nn : 0 ≤ 2 * tokenVar (fun i => x i + y i) := by
    rw [hdef]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlo : ∑ i : Fin T, (‖x i - tokenMean x‖ - ‖y i - tokenMean y‖) ^ 2 ≤
      2 * tokenVar (fun i => x i + y i) := by
    rw [hdef]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hmean_add i]
    have h1 := norm_sub_norm_le (x i - tokenMean x) (-(y i - tokenMean y))
    have h2 := norm_sub_norm_le (y i - tokenMean y) (-(x i - tokenMean x))
    simp only [sub_neg_eq_add, norm_neg] at h1 h2
    rw [add_comm (y i - tokenMean y)] at h2
    have h3 : |‖x i - tokenMean x‖ - ‖y i - tokenMean y‖| ≤
        ‖(x i - tokenMean x) + (y i - tokenMean y)‖ := abs_le.mpr ⟨by linarith, h1⟩
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs] at h4
  have hexp : ∑ i : Fin T, (‖x i - tokenMean x‖ - ‖y i - tokenMean y‖) ^ 2 =
      2 * tokenVar x - 2 * (∑ i : Fin T, ‖x i - tokenMean x‖ * ‖y i - tokenMean y‖) +
      2 * tokenVar y := by
    rw [hdef x, hdef y]
    calc ∑ i : Fin T, (‖x i - tokenMean x‖ - ‖y i - tokenMean y‖) ^ 2
        = ∑ i : Fin T, (‖x i - tokenMean x‖ ^ 2 -
            2 * (‖x i - tokenMean x‖ * ‖y i - tokenMean y‖) + ‖y i - tokenMean y‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsq_ge : (Real.sqrt (2 * tokenVar x) - Real.sqrt (2 * tokenVar y)) ^ 2 ≤
      2 * tokenVar (fun i => x i + y i) := by
    have hsx : Real.sqrt (2 * tokenVar x) ^ 2 = 2 * tokenVar x :=
      Real.sq_sqrt (by rw [hdef]; exact Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hsy : Real.sqrt (2 * tokenVar y) ^ 2 = 2 * tokenVar y :=
      Real.sq_sqrt (by rw [hdef]; exact Finset.sum_nonneg fun i _ => sq_nonneg _)
    nlinarith
  have hsr := Real.sqrt_le_sqrt hsq_ge
  have hle_abs : Real.sqrt (2 * tokenVar x) - Real.sqrt (2 * tokenVar y) ≤
      Real.sqrt ((Real.sqrt (2 * tokenVar x) - Real.sqrt (2 * tokenVar y)) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
  exact le_trans hle_abs hsr

/-- **A06 Theorem 5a (ResNet `α = 1/L` Skip-Connection Uniform Diversity Floor — Anti-Collapse)**:
For ANY sequence of (possibly non-symmetric!) row-stochastic attention matrices `A ℓ` with
column-sum cap `C_col ≥ 0` (`C_col = 1` for ALL doubly-stochastic matrices!), the residual chain
`x_{ℓ+1} = (1 - 1/L) x_ℓ + (1/L) attnApply (A ℓ) x_ℓ` preserves a **strictly positive,
depth-independent diversity floor** for ALL `L ≥ 2 (1 + √C_col)`:
`tokenVar (x_L) ≥ Real.exp (-4 * (1 + √C_col)) * tokenVar (x_0)`!
(For doubly stochastic `A ℓ`, `C_col = 1`, giving `tokenVar (x_L) ≥ e^{-8} * tokenVar (x_0)`
uniformly for ALL `L ≥ 4` — completely defeating `α = 1` exponential rank collapse!) -/
theorem resnet_skip_diversity_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) {C_col : ℝ} (hC : 0 ≤ C_col)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j) (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    {L : ℕ} (hL_big : 2 * (1 + Real.sqrt C_col) ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    let step : (Fin T → E) → ℕ → (Fin T → E) := fun x ℓ =>
      fun i => (1 - (L : ℝ)⁻¹) • x i + (L : ℝ)⁻¹ • attnApply (A ℓ) x i
    let iterX : ℕ → Fin T → E := fun k => Nat.rec x₀ (fun ℓ x => step x ℓ) k
    Real.exp (-4 * (1 + Real.sqrt C_col)) * tokenVar x₀ ≤ tokenVar (iterX L) := by
  intro step iterX
  set K : ℝ := 1 + Real.sqrt C_col
  have hK_pos : 0 < K := by positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by linarith) hL_big
  have hu_le : K / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hbase_nn : 0 ≤ 1 - K / (L : ℝ) := by linarith
  have hvar_scale : ∀ (c : ℝ) (z : Fin T → E), 0 ≤ c →
      Real.sqrt (2 * tokenVar (fun i => c • z i)) = c * Real.sqrt (2 * tokenVar z) := by
    intro c z hc
    have hmean : tokenMean (fun i => c • z i) = c • tokenMean z := by
      unfold tokenMean; rw [← Finset.smul_sum, smul_comm]
    have hv : 2 * tokenVar (fun i => c • z i) = c ^ 2 * (2 * tokenVar z) := by
      unfold tokenVar; rw [hmean]
      have hpt : ∀ i, ‖c • z i - c • tokenMean z‖ ^ 2 = c ^ 2 * ‖z i - tokenMean z‖ ^ 2 :=
        fun i => by rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]
      simp_rw [hpt, ← Finset.mul_sum]; ring
    rw [hv, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hstep_ge : ∀ (ℓ : ℕ) (x : Fin T → E),
      (1 - K / (L : ℝ)) * Real.sqrt (2 * tokenVar x) ≤ Real.sqrt (2 * tokenVar (step x ℓ)) := by
    intro ℓ x
    have h1m_nn : 0 ≤ 1 - (L : ℝ)⁻¹ := by
      have : (L : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; linarith [Real.sqrt_nonneg C_col]
      linarith
    have htri := sqrt_two_tokenVar_add_ge
      (fun i => (1 - (L : ℝ)⁻¹) • x i) (fun i => (L : ℝ)⁻¹ • attnApply (A ℓ) x i)
    rw [hvar_scale (1 - (L : ℝ)⁻¹) x h1m_nn,
      hvar_scale (L : ℝ)⁻¹ (attnApply (A ℓ) x) (inv_nonneg.mpr hLpos.le)] at htri
    have hA_bd : tokenVar (attnApply (A ℓ) x) ≤ C_col * tokenVar x :=
      (nonsym_l2_var_contraction hT (A ℓ) (hnn ℓ) (hrow ℓ) x).1 (hcol ℓ)
    have hsr_bd : Real.sqrt (2 * tokenVar (attnApply (A ℓ) x)) ≤
        Real.sqrt C_col * Real.sqrt (2 * tokenVar x) := by
      have h := Real.sqrt_le_sqrt (show 2 * tokenVar (attnApply (A ℓ) x) ≤
          C_col * (2 * tokenVar x) by linarith)
      rwa [Real.sqrt_mul hC] at h
    calc (1 - K / (L : ℝ)) * Real.sqrt (2 * tokenVar x)
        = (1 - (L : ℝ)⁻¹) * Real.sqrt (2 * tokenVar x) -
            (L : ℝ)⁻¹ * (Real.sqrt C_col * Real.sqrt (2 * tokenVar x)) := by
            dsimp only [K]; field_simp [hLpos.ne']; ring
      _ ≤ (1 - (L : ℝ)⁻¹) * Real.sqrt (2 * tokenVar x) -
            (L : ℝ)⁻¹ * Real.sqrt (2 * tokenVar (attnApply (A ℓ) x)) := by
            have := mul_le_mul_of_nonneg_left hsr_bd (inv_nonneg.mpr hLpos.le); linarith
      _ ≤ Real.sqrt (2 * tokenVar (step x ℓ)) := htri
  have hind : ∀ k : ℕ,
      (1 - K / (L : ℝ)) ^ k * Real.sqrt (2 * tokenVar x₀) ≤ Real.sqrt (2 * tokenVar (iterX k)) := by
    intro k
    induction k with
    | zero => simp [iterX]
    | succ k ih =>
        calc (1 - K / (L : ℝ)) ^ (k + 1) * Real.sqrt (2 * tokenVar x₀)
            = (1 - K / (L : ℝ)) * ((1 - K / (L : ℝ)) ^ k * Real.sqrt (2 * tokenVar x₀)) := by
                rw [pow_succ']; ring
          _ ≤ (1 - K / (L : ℝ)) * Real.sqrt (2 * tokenVar (iterX k)) :=
                mul_le_mul_of_nonneg_left ih hbase_nn
          _ ≤ Real.sqrt (2 * tokenVar (iterX (k + 1))) := hstep_ge k (iterX k)
  have hexp_ge : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp (-2 * u) ≤ 1 - u := by
    intro u hu0 hu1
    have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have hmul : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) :=
      le_trans hmul (mul_le_mul_of_nonneg_left h1 (by linarith))
    have hdiv : 1 / Real.exp (2 * u) ≤ 1 - u := (div_le_iff₀ (Real.exp_pos (2 * u))).mpr hprod
    simpa [one_div, Real.exp_neg, neg_mul] using hdiv
  have hL_exp : Real.exp (-2 * K) ≤ (1 - K / (L : ℝ)) ^ L := by
    have h1 := hexp_ge (K / (L : ℝ)) (div_nonneg hK_pos.le hLpos.le) hu_le
    calc Real.exp (-2 * K) = Real.exp ((L : ℝ) * (-2 * (K / (L : ℝ)))) := by
            congr 1; field_simp [hLpos.ne']
      _ = Real.exp (-2 * (K / (L : ℝ))) ^ L := Real.exp_nat_mul _ L
      _ ≤ (1 - K / (L : ℝ)) ^ L := pow_le_pow_left₀ (Real.exp_pos _).le h1 L
  have hsr_L : Real.exp (-2 * K) * Real.sqrt (2 * tokenVar x₀) ≤
      Real.sqrt (2 * tokenVar (iterX L)) :=
    le_trans (mul_le_mul_of_nonneg_right hL_exp (Real.sqrt_nonneg _)) (hind L)
  have hv0_nn : 0 ≤ 2 * tokenVar x₀ :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hvL_nn : 0 ≤ 2 * tokenVar (iterX L) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hsr_L 2
  rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt hv0_nn, Real.sq_sqrt hvL_nn,
    show ((2 : ℕ) : ℝ) * (-2 * K) = -4 * K by push_cast; ring] at hsq
  linarith

/-- **A06 Theorem 5b (Coupled Continuous Attention + MLP Variance Sandwich)**:
For ANY `T ≥ 1`, ANY real inner product space `E`, and ANY `C¹` trajectory evolving under coupled
symmetric attention + residual MLP flow `ẋ_i = ∑_j A_{ij}(t)(x_j - x_i) + M(t, x_i)`:
1. Exact variance ODE:
   `V'(t) = -(1/2) ∑_{i,j} A_{ij} ‖x_i - x_j‖² + ∑_i ⟪x_i - x̄, M(t, x_i) - M̄⟫`;
2. If `A_{ij} ≥ m` (`i ≠ j`) and MLP is `L_M`-Lipschitz in centered variance
   (`∑_i ⟪x_i - x̄, M - M̄⟫ ≤ 2 L_M V`), then **`L_M < T m`** forces exponential collapse
   `V(t) ≤ V(0) e^{-2(T m - L_M) t} → 0`!
3. If `A_{ij} ≤ M_A` (`i ≠ j`) and MLP is `μ`-expansive (`∑_i ⟪x_i - x̄, M - M̄⟫ ≥ 2 μ V`), then
   **`μ ≥ T M_A`** prevents rank collapse globally (`V(t) ≥ V(0) e^{2(μ - T M_A) t} ≥ V(0)`)! -/
theorem attention_mlp_variance_sandwich {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {M : ℝ → Fin T → E}
    (hsym : ∀ t, 0 ≤ t → ∀ i j, A t i j = A t j i)
    (hode : ∀ t, 0 ≤ t → ∀ i,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i) + M t i) t) :
    (∀ t, 0 ≤ t →
      HasDerivAt (fun s => tokenVar (x s))
        (-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2 +
          ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t))) t) ∧
    (∀ {m L_M : ℝ},
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → m ≤ A t i j) →
      (∀ t, 0 ≤ t → ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t)) ≤
        2 * L_M * tokenVar (x t)) →
      ∀ t, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (2 * (L_M - (T : ℝ) * m) * t)) ∧
    (∀ {M_A μ : ℝ},
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → A t i j ≤ M_A) →
      (∀ t, 0 ≤ t → 2 * μ * tokenVar (x t) ≤
        ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t))) →
      ∀ t, 0 ≤ t → tokenVar (x 0) * Real.exp (2 * (μ - (T : ℝ) * M_A) * t) ≤ tokenVar (x t)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hVode : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => tokenVar (x s))
        (-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2 +
          ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t))) t := by
    intro t ht
    have hsum_attn : ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i) = 0 := by
      have hswap : ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i) =
          -(∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i)) := by
        calc ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i)
            = ∑ j : Fin T, ∑ i : Fin T, A t i j • (x t j - x t i) := Finset.sum_comm
          _ = ∑ j : Fin T, ∑ i : Fin T, -(A t j i • (x t i - x t j)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hsym t ht i j, ← smul_neg, neg_sub]
          _ = _ := by simp only [Finset.sum_neg_distrib]
      have h2 : (2 : ℝ) • ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i) = 0 := by
        rw [two_smul]; nth_rw 2 [hswap]; exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hmean : HasDerivAt (fun s => tokenMean (x s)) (tokenMean (M t)) t := by
      unfold tokenMean
      have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hode t ht i).const_smul (T : ℝ)⁻¹
      rw [Finset.sum_add_distrib, hsum_attn, zero_add] at hs
      exact hs
    have hraw : HasDerivAt (fun s => tokenVar (x s))
        (∑ i : Fin T, inner ℝ (x t i - tokenMean (x t))
          ((∑ j : Fin T, A t i j • (x t j - x t i)) + (M t i - tokenMean (M t)))) t := by
      unfold tokenVar
      have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
        have hd := (hode t ht i).sub hmean
        have hi := hd.inner ℝ hd
        have hf : (fun s => @inner ℝ E _ (x s i - tokenMean (x s)) (x s i - tokenMean (x s))) =
            (fun s => ‖x s i - tokenMean (x s)‖ ^ 2) := by
          ext s; exact real_inner_self_eq_norm_sq _
        exact (hf ▸ hi)).const_mul (1 / 2 : ℝ)
      refine hs.congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]
      rw [real_inner_comm _ (x t i - tokenMean (x t))]
      have hab : (∑ j : Fin T, A t i j • (x t j - x t i)) + M t i - tokenMean (M t) =
          (∑ j : Fin T, A t i j • (x t j - x t i)) + (M t i - tokenMean (M t)) := by abel
      rw [hab, real_inner_comm (x t i - tokenMean (x t))]; ring
    refine hraw.congr_deriv ?_
    have hsplit : ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t))
          ((∑ j : Fin T, A t i j • (x t j - x t i)) + (M t i - tokenMean (M t))) =
        (∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (∑ j : Fin T, A t i j • (x t j - x t i))) +
        ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t)) := by
      simp_rw [inner_add_right, Finset.sum_add_distrib]
    rw [hsplit]
    congr 1
    have hdrop : ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t))
        (∑ j : Fin T, A t i j • (x t j - x t i)) =
        ∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i) := by
      have h1 : ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t))
            (∑ j : Fin T, A t i j • (x t j - x t i)) =
          (∑ i : Fin T, inner ℝ (x t i) (∑ j : Fin T, A t i j • (x t j - x t i))) -
          inner ℝ (tokenMean (x t)) (∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i)) := by
        rw [inner_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => inner_sub_left _ _ _
      rw [h1, hsum_attn, inner_zero_right, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _
    have hswap_id : 2 * ∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i) =
        -(∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2) := by
      have hsw : ∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i) =
          ∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t j) (x t i - x t j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym t ht j i]
      have hadd : (∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i)) +
          (∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t j) (x t i - x t j)) =
          -(∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← real_inner_self_eq_norm_sq, inner_sub_left,
          show inner ℝ (x t i) (x t j - x t i) = -inner ℝ (x t i) (x t i - x t j) by
            rw [← inner_neg_right, neg_sub]]
        ring
      linarith
    linarith
  refine ⟨hVode, ?_, ?_⟩
  · intro m L_M hfloor hM t ht
    let r : ℝ := 2 * (L_M - (T : ℝ) * m)
    let g : ℝ → ℝ := fun s => Real.exp (-r * s) * tokenVar (x s)
    have hgd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g
        (Real.exp (-r * s) *
          ((-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A s i j * ‖x s i - x s j‖ ^ 2 +
            ∑ i : Fin T, inner ℝ (x s i - tokenMean (x s)) (M s i - tokenMean (M s))) -
            r * tokenVar (x s))) s := by
      intro s hs
      have he : HasDerivAt (fun τ => Real.exp (-r * τ)) (Real.exp (-r * s) * (-r)) s :=
        ((hasDerivAt_id s).const_mul (-r)).exp.congr_deriv (by dsimp only [id_eq]; ring)
      exact (he.mul (hVode s hs)).congr_deriv (by ring)
    have hanti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun s hs => (hgd s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := interior_subset hs
        rw [(hgd s hs0).deriv]
        have hattn : m * (4 * (T : ℝ) * tokenVar (x s)) ≤
            ∑ i : Fin T, ∑ j : Fin T, A s i j * ‖x s i - x s j‖ ^ 2 := by
          rw [← pairwise_sq_norm_sum_eq_four_T_var hT (x s), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp
          · exact mul_le_mul_of_nonneg_right (hfloor s hs0 i j hij) (sq_nonneg _)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hM s hs0])
    have hg := hanti Set.left_mem_Ici ht ht
    dsimp only [g] at hg
    rw [mul_zero, Real.exp_zero, one_mul] at hg
    have hmul := mul_le_mul_of_nonneg_left hg (Real.exp_pos (r * t)).le
    have hcancel : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hlin : Real.exp (r * t) * (Real.exp (-r * t) * tokenVar (x t)) = tokenVar (x t) := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [hlin, mul_comm] at hmul
    exact hmul
  · intro M_A μ hceil hM t ht
    let r : ℝ := 2 * (μ - (T : ℝ) * M_A)
    let g : ℝ → ℝ := fun s => Real.exp (-r * s) * tokenVar (x s)
    have hgd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g
        (Real.exp (-r * s) *
          ((-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A s i j * ‖x s i - x s j‖ ^ 2 +
            ∑ i : Fin T, inner ℝ (x s i - tokenMean (x s)) (M s i - tokenMean (M s))) -
            r * tokenVar (x s))) s := by
      intro s hs
      have he : HasDerivAt (fun τ => Real.exp (-r * τ)) (Real.exp (-r * s) * (-r)) s :=
        ((hasDerivAt_id s).const_mul (-r)).exp.congr_deriv (by dsimp only [id_eq]; ring)
      exact (he.mul (hVode s hs)).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun s hs => (hgd s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 ≤ s := interior_subset hs
        rw [(hgd s hs0).deriv]
        have hattn : ∑ i : Fin T, ∑ j : Fin T, A s i j * ‖x s i - x s j‖ ^ 2 ≤
            M_A * (4 * (T : ℝ) * tokenVar (x s)) := by
          rw [← pairwise_sq_norm_sum_eq_four_T_var hT (x s), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp
          · exact mul_le_mul_of_nonneg_right (hceil s hs0 i j hij) (sq_nonneg _)
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hM s hs0])
    have hg := hmono Set.left_mem_Ici ht ht
    dsimp only [g] at hg
    rw [mul_zero, Real.exp_zero, one_mul] at hg
    have hmul := mul_le_mul_of_nonneg_left hg (Real.exp_pos (r * t)).le
    have hcancel : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hlin : Real.exp (r * t) * (Real.exp (-r * t) * tokenVar (x t)) = tokenVar (x t) := by
      rw [← mul_assoc, hcancel, one_mul]
    rw [hlin, mul_comm] at hmul
    exact hmul

/-- **A06 Theorem 5c (Exact MLP-vs-Attention Bernoulli Diversity Equilibrium)**:
For uniform attention (`T m = 1`) coupled with saturating expansive MLP `M(x_i) = (μ - ν V) x_i`
(`ν > 0`), the variance obeys `V' = 2 (μ - 1 - ν V) V`:
- For `μ > 1` and any `V₀ > 0`, the closed-form solution
  `V(t) = V_* / (1 + (V_*/V₀ - 1) e^{-2(μ - 1) t})` (`V_* = (μ - 1) / ν > 0`) solves the ODE
  globally for all `t ≥ 0` and converges strictly to `V_*`! -/
theorem bernoulli_diversity_equilibrium {μ ν V₀ : ℝ} (hμ : 1 < μ) (hν : 0 < ν) (hV₀ : 0 < V₀) :
    let Vstar : ℝ := (μ - 1) / ν
    let V : ℝ → ℝ := fun t => Vstar / (1 + (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * t))
    V 0 = V₀ ∧
    (∀ t : ℝ, 0 ≤ t → 0 < V t ∧ HasDerivAt V (2 * (μ - 1 - ν * V t) * V t) t) ∧
    Tendsto V atTop (𝓝 Vstar) := by
  intro Vstar V
  have hVs_pos : 0 < Vstar := div_pos (by linarith) hν
  have hrate_pos : 0 < 2 * (μ - 1) := by linarith
  have hden_pos : ∀ t : ℝ, 0 ≤ t →
      0 < 1 + (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * t) := fun t ht => by
    have he_le : Real.exp (-(2 * (μ - 1)) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have he_pos : 0 < Real.exp (-(2 * (μ - 1)) * t) := Real.exp_pos _
    have hq_pos : 0 < Vstar / V₀ := div_pos hVs_pos hV₀
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [V]
    rw [mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
    field_simp [hVs_pos.ne', hV₀.ne']
  · intro t ht
    have hd_pos := hden_pos t ht
    refine ⟨div_pos hVs_pos hd_pos, ?_⟩
    set D : ℝ := 1 + (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * t)
    have hD_deriv : HasDerivAt (fun s => 1 + (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * s))
        ((Vstar / V₀ - 1) * (Real.exp (-(2 * (μ - 1)) * t) * -(2 * (μ - 1)))) t :=
      (((hasDerivAt_id t).const_mul (-(2 * (μ - 1)))).exp.const_mul (Vstar / V₀ - 1)).const_add 1
        |>.congr_deriv (by dsimp only [id_eq]; ring)
    have hq := (hasDerivAt_const t Vstar).div hD_deriv hd_pos.ne'
    refine hq.congr_deriv ?_
    have hνVs : ν * Vstar = μ - 1 := by dsimp only [Vstar]; field_simp [hν.ne']
    have hsub : (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * t) = D - 1 := by dsimp only [D]; ring
    change (0 * D - Vstar * ((Vstar / V₀ - 1) * (Real.exp (-(2 * (μ - 1)) * t) * -(2 * (μ - 1))))) /
        D ^ 2 = 2 * (μ - 1 - ν * (Vstar / D)) * (Vstar / D)
    have hnum : (Vstar / V₀ - 1) * (Real.exp (-(2 * (μ - 1)) * t) * -(2 * (μ - 1))) =
        -(2 * (μ - 1)) * (D - 1) := by linarith
    rw [hnum]
    field_simp [hd_pos.ne']
    nlinarith
  · have hneg : Tendsto (fun t : ℝ => -(2 * (μ - 1)) * t) atTop atBot := by
      exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hrate_pos)).congr
        fun t => by dsimp only [Function.comp_apply, id_eq]; ring
    have hden_lim : Tendsto (fun t : ℝ => 1 + (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * t))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((Real.tendsto_exp_atBot.comp hneg).const_mul (Vstar / V₀ - 1))
    simpa [V] using tendsto_const_nhds.div hden_lim one_ne_zero

/-- Helper: `|tanh x| ≤ |x|` for all `x : ℝ`, and `tanh` is globally 1-Lipschitz. -/
lemma abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hderiv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := fun x => by
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have hfeq : Real.sinh / Real.cosh = Real.tanh :=
      funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
    rw [hfeq] at h
    refine h.congr_deriv ?_
    have hc : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']
    linarith
  have hbd : ∀ x : ℝ, ‖((Real.cosh x) ^ 2)⁻¹‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x)))]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh x])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh)
    (f' := fun x => ((Real.cosh x) ^ 2)⁻¹) (s := Set.univ) (C := 1)
    (fun x _ => (hderiv x).hasDerivWithinAt) (fun x _ => hbd x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hmvt

/-- **A06 Theorem 5d (Sharp Pitchfork Bifurcation for Elementwise `tanh` MLP + Symmetric Attention)**:
1. **High-D Collapse (`γ < T m`)**: for ANY `T ≥ 1`, ANY `d ≥ 1`, ANY symmetric attention with floor
   `m > 0`, and elementwise MLP `M(x)_c = γ * tanh(x_c)` (`γ ≥ 0`), `V(t) ≤ V(0) e^{2(γ - T m) t}`!
2. **Exact Nonzero Equilibrium (`γ > 1`)**: for uniform attention (`T m = 1`) and ANY `γ > 1`,
   there exists a strictly positive fixed point `x_* ∈ (0, γ)` with `γ * tanh(x_*) = x_*`
   (yielding exact nonzero diversity `V_* = (T / 2) x_*² > 0` for any balanced `±x_*` token split)!
3. **Subcritical Sharpness (`γ ≤ 1`)**: for `x > 0`, `γ * tanh(x) < x`, so no nonzero balanced
   `±x_*` equilibrium exists! -/
theorem tanh_mlp_attention_bifurcation :
    (∀ {T d : ℕ} (hT : 0 < T) {x : ℝ → Fin T → EuclideanSpace ℝ (Fin d)}
      {A : ℝ → Fin T → Fin T → ℝ} {m γ : ℝ}, 0 ≤ γ →
      (∀ t, 0 ≤ t → ∀ i j, A t i j = A t j i) →
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → m ≤ A t i j) →
      (let M : ℝ → Fin T → EuclideanSpace ℝ (Fin d) := fun t i =>
        WithLp.equiv 2 (Fin d → ℝ) |>.symm fun c => γ * Real.tanh (x t i c)
       (∀ t, 0 ≤ t → ∀ i,
         HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i) + M t i) t) →
       ∀ t, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (2 * (γ - (T : ℝ) * m) * t))) ∧
    (∀ {γ : ℝ}, 1 < γ → ∃ xstar : ℝ, 0 < xstar ∧ xstar < γ ∧ γ * Real.tanh xstar = xstar) ∧
    (∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ x : ℝ, 0 < x → γ * Real.tanh x < x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T d hT x A m γ hγ hsym hfloor M hode t ht
    have hM_lip : ∀ s, 0 ≤ s →
        ∑ i : Fin T, inner ℝ (x s i - tokenMean (x s)) (M s i - tokenMean (M s)) ≤
          2 * γ * tokenVar (x s) := fun s _ => by
      have hvar_M : tokenVar (M s) ≤ γ ^ 2 * tokenVar (x s) := by
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        have hpair : ∑ i : Fin T, ∑ j : Fin T, ‖M s i - M s j‖ ^ 2 ≤
            γ ^ 2 * ∑ i : Fin T, ∑ j : Fin T, ‖x s i - x s j‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hnorm_eq : ∀ u v : EuclideanSpace ℝ (Fin d),
              ‖u - v‖ ^ 2 = ∑ c : Fin d, (u c - v c) ^ 2 := fun u v => by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            refine Finset.sum_congr rfl fun c _ => by simp [sq_abs]
          rw [hnorm_eq (M s i) (M s j), hnorm_eq (x s i) (x s j), Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ => ?_
          have hlip := abs_tanh_sub_le (x s i c) (x s j c)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          rw [sq_abs, sq_abs] at hsq
          have hMc : M s i c - M s j c = γ * (Real.tanh (x s i c) - Real.tanh (x s j c)) := by
            simp [M]; ring
          rw [hMc, mul_pow]
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
        rw [pairwise_sq_norm_sum_eq_four_T_var hT (M s),
          pairwise_sq_norm_sum_eq_four_T_var hT (x s)] at hpair
        nlinarith
      let vx : EuclideanSpace ℝ (Fin T) :=
        WithLp.equiv 2 (Fin T → ℝ) |>.symm fun i => ‖x s i - tokenMean (x s)‖
      let vm : EuclideanSpace ℝ (Fin T) :=
        WithLp.equiv 2 (Fin T → ℝ) |>.symm fun i => ‖M s i - tokenMean (M s)‖
      have hvx : ‖vx‖ = Real.sqrt (2 * tokenVar (x s)) := by
        rw [EuclideanSpace.norm_eq]; congr 1; unfold tokenVar
        rw [show 2 * ((1 / 2 : ℝ) * ∑ i, ‖x s i - tokenMean (x s)‖ ^ 2) =
            ∑ i, ‖x s i - tokenMean (x s)‖ ^ 2 by ring]
        refine Finset.sum_congr rfl fun i _ => by simp [vx]
      have hvm : ‖vm‖ = Real.sqrt (2 * tokenVar (M s)) := by
        rw [EuclideanSpace.norm_eq]; congr 1; unfold tokenVar
        rw [show 2 * ((1 / 2 : ℝ) * ∑ i, ‖M s i - tokenMean (M s)‖ ^ 2) =
            ∑ i, ‖M s i - tokenMean (M s)‖ ^ 2 by ring]
        refine Finset.sum_congr rfl fun i _ => by simp [vm]
      have hcs1 : ∑ i : Fin T, inner ℝ (x s i - tokenMean (x s)) (M s i - tokenMean (M s)) ≤
          ∑ i : Fin T, ‖x s i - tokenMean (x s)‖ * ‖M s i - tokenMean (M s)‖ :=
        Finset.sum_le_sum fun i _ => real_inner_le_norm _ _
      have hcs2 : ∑ i : Fin T, ‖x s i - tokenMean (x s)‖ * ‖M s i - tokenMean (M s)‖ ≤
          Real.sqrt (2 * tokenVar (x s)) * Real.sqrt (2 * tokenVar (M s)) := by
        have h := real_inner_le_norm vx vm
        rw [hvx, hvm] at h
        convert h using 1
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vx, vm, mul_comm]
      have hsr : Real.sqrt (2 * tokenVar (M s)) ≤ γ * Real.sqrt (2 * tokenVar (x s)) := by
        have h := Real.sqrt_le_sqrt (show 2 * tokenVar (M s) ≤ γ ^ 2 * (2 * tokenVar (x s)) by
          linarith)
        rwa [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ] at h
      have hvx_nn : 0 ≤ 2 * tokenVar (x s) := by
        unfold tokenVar; have := Finset.sum_nonneg (s := Finset.univ)
          fun i _ => sq_nonneg ‖x s i - tokenMean (x s)‖; linarith
      calc ∑ i : Fin T, inner ℝ (x s i - tokenMean (x s)) (M s i - tokenMean (M s))
          ≤ Real.sqrt (2 * tokenVar (x s)) * (γ * Real.sqrt (2 * tokenVar (x s))) :=
            le_trans (le_trans hcs1 hcs2) (mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _))
        _ = γ * Real.sqrt (2 * tokenVar (x s)) ^ 2 := by ring
        _ = 2 * γ * tokenVar (x s) := by rw [Real.sq_sqrt hvx_nn]; ring
    exact (attention_mlp_variance_sandwich hT hsym hode).2.1 hfloor hM_lip t ht
  · intro γ hγ
    let f : ℝ → ℝ := fun x => γ * Real.tanh x - x
    have hf_cont : Continuous f :=
      (continuous_const.mul (by
        have heq : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
          funext Real.tanh_eq_sinh_div_cosh
        rw [heq]
        exact Real.continuous_sinh.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne')).sub
        continuous_id
    have hf_deriv0 : HasDerivAt f (γ - 1) 0 := by
      have ht : HasDerivAt Real.tanh ((Real.cosh 0) ^ 2)⁻¹ 0 := by
        have h := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
        have hfeq : Real.sinh / Real.cosh = Real.tanh :=
          funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
        rw [hfeq] at h
        refine h.congr_deriv ?_
        have hc := Real.cosh_sq_sub_sinh_sq 0
        field_simp [(Real.cosh_pos 0).ne']; linarith
      exact ((ht.const_mul γ).sub (hasDerivAt_id 0)).congr_deriv (by simp [Real.cosh_zero])
    have hf_pos : ∃ ε : ℝ, 0 < ε ∧ ε < γ ∧ 0 < f ε := by
      have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hf_deriv0
      have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (γ - 1) := Ioi_mem_nhds (by linarith)
      have hev := hlim.eventually hmem
      rw [eventually_nhdsWithin_iff] at hev
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
      let ε := min (δ / 2) (γ / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      have hε_lt_γ : ε < γ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hε_dist : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hslope : 0 < ε⁻¹ • (f (0 + ε) - f 0) := hball hε_dist (ne_of_gt hε_pos)
      have hf0 : f 0 = 0 := by simp [f, Real.tanh_eq_sinh_div_cosh]
      rw [zero_add, hf0, sub_zero, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hε_pos)] at hslope
      exact ⟨ε, hε_pos, hε_lt_γ, hslope⟩
    rcases hf_pos with ⟨ε, hε_pos, hε_lt_γ, hfε⟩
    have hfγ_neg : f γ < 0 := by
      dsimp only [f]
      have ht_lt : Real.tanh γ < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos γ)]
        rw [Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-γ)]
      nlinarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f γ) (f ε) := ⟨hfγ_neg.le, hfε.le⟩
    rcases intermediate_value_Icc' hε_lt_γ.le hf_cont.continuousOn h0_mem with ⟨xstar, hxmem, hfx⟩
    have hgt : 0 < xstar := lt_of_lt_of_le hε_pos hxmem.1
    have hlt : xstar < γ := lt_of_le_of_ne hxmem.2 fun heq => by rw [heq] at hfx; linarith
    exact ⟨xstar, hgt, hlt, sub_eq_zero.mp hfx⟩
  · intro γ hγ0 hγ1 x hx
    have hstrict : Real.tanh x < x := by
      let g : ℝ → ℝ := fun y => y - Real.tanh y
      have hgd : ∀ y : ℝ, HasDerivAt g (1 - ((Real.cosh y) ^ 2)⁻¹) y := fun y => by
        have ht : HasDerivAt Real.tanh ((Real.cosh y) ^ 2)⁻¹ y := by
          have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
          have hfeq : Real.sinh / Real.cosh = Real.tanh :=
            funext fun z => (Real.tanh_eq_sinh_div_cosh z).symm
          rw [hfeq] at h
          refine h.congr_deriv ?_
          have hc := Real.cosh_sq_sub_sinh_sq y
          field_simp [(Real.cosh_pos y).ne']; linarith
        exact (hasDerivAt_id y).sub ht
      have hsm : StrictMonoOn g (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0)
          (fun y _ => (hgd y).continuousAt.continuousWithinAt)
          (fun y hy => by
            rw [(hgd y).deriv]
            have hy_pos : 0 < y := by simpa [interior_Ici] using hy
            have hc_gt : 1 < Real.cosh y := by
              rw [Real.cosh_eq]
              have h1 := Real.add_one_lt_exp hy_pos.ne'
              have h2 := Real.add_one_le_exp (-y)
              linarith
            have hinv_lt : ((Real.cosh y) ^ 2)⁻¹ < 1 := by
              exact inv_lt_one_of_one_lt₀ (by nlinarith)
            linarith)
      have hg0 : g 0 = 0 := by simp [g, Real.tanh_eq_sinh_div_cosh]
      have hgx : g 0 < g x := hsm Set.left_mem_Ici hx.le hx
      dsimp only [g] at hgx; linarith
    have ht_pos : 0 ≤ Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (by
        rw [Real.sinh_eq]
        have := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
        linarith) (Real.cosh_pos x).le
    nlinarith

/-! ### 6. Concrete Numerical Witnesses -/

/-- **A06 Concrete Numerical Witnesses**:
1. **Post-Norm Decay vs. Pre-Norm Highway (`r = 1, M_F = 1/2 < log 2`)**:
   - Pure-residual orthogonal Post-Norm (`‖u_ℓ‖ = √2`) shrinks gradients to `≤ (1/√2)^{20} = 1/1024`;
   - Pre-Norm `α = 1/L` preserves `‖J_L v‖ ≥ (2 - e^{1/2}) ‖v‖ > 0` for ALL `L ≥ 1`;
2. **Non-Symmetric Swap Tightness (`A = [[0,1],[1,0]]`, `T = 2, C_col = 1`)**:
   - `x₀ = (1, -1)` has `A x₀ = -x₀` (so `(1 - α) x₀ + α A x₀ = (1 - 2α) x₀` attains the exact
     sharp factor `1 - 2α`), yet `α = 1/L` keeps `tokenVar (x_L) ≥ e^{-8} * tokenVar (x₀)` for ALL `L ≥ 4`!
3. **MLP-vs-Attention Bifurcation**:
   - At `γ = 2 > 1`, `∃ x_* ∈ (0, 2), 2 tanh(x_*) = x_*` (nonzero diversity equilibrium);
   - At `γ = 1`, `tanh(x) < x` for all `x > 0` (no nonzero balanced equilibrium);
   - Bernoulli saturating MLP (`μ = 3, ν = 1, V₀ = 1/2`) converges globally to `V_* = 2`! -/
theorem prePostNorm_and_rankBalance_a06_witnesses :
    (∀ v : ℝ, (1 / Real.sqrt 2) ^ 20 * |v| = |v| / 1024) ∧
    (0 < 2 - Real.exp (1 / 2)) ∧
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
     let x₀ : Fin 2 → ℝ := ![1, -1]
     (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧
     (∀ α : ℝ, (fun i => (1 - α) * x₀ i + α * attnApply A x₀ i) = fun i => (1 - 2 * α) * x₀ i) ∧
     (∀ L : ℕ, 4 ≤ L →
       Real.exp (-8) * tokenVar x₀ ≤
         tokenVar (Nat.rec x₀ (fun _ x i => (1 - (L : ℝ)⁻¹) * x i + (L : ℝ)⁻¹ * attnApply A x i) L))) ∧
    ((∃ xstar : ℝ, 0 < xstar ∧ xstar < 2 ∧ 2 * Real.tanh xstar = xstar) ∧
     (∀ x : ℝ, 0 < x → 1 * Real.tanh x < x) ∧
     Tendsto (fun t : ℝ => (2 : ℝ) / (1 + 3 * Real.exp (-4 * t))) atTop (𝓝 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    have hpow : (1 / Real.sqrt 2 : ℝ) ^ 20 = 1 / 1024 := by
      rw [show (20 : ℕ) = 2 * 10 by norm_num, pow_mul, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hpow]; ring
  · have hlt : Real.exp (1 / 2) < 2 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  · intro A x₀
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, A i j = 1 := fun i => by
      fin_cases i <;> simp [A, Fin.sum_univ_two]
    have hcol : ∀ j : Fin 2, ∑ i : Fin 2, A i j = 1 := fun j => by
      fin_cases j <;> simp [A, Fin.sum_univ_two]
    have hswap : ∀ α : ℝ,
        (fun i => (1 - α) * x₀ i + α * attnApply A x₀ i) = fun i => (1 - 2 * α) * x₀ i := fun α => by
      ext i; fin_cases i <;> simp [A, attnApply, x₀, Fin.sum_univ_two] <;> ring
    refine ⟨hrow, hcol, hswap, fun L hL => ?_⟩
    have hbig : 2 * (1 + Real.sqrt 1) ≤ (L : ℝ) := by
      rw [Real.sqrt_one]
      have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have h := resnet_skip_diversity_floor (T := 2) (by norm_num) (fun _ => A)
      (C_col := 1) (by norm_num)
      (fun _ i j => by fin_cases i <;> fin_cases j <;> simp [A])
      (fun _ => hrow) (fun _ j => (hcol j).le) hbig x₀
    have hcoef : Real.exp (-4 * (1 + Real.sqrt 1)) = Real.exp (-8) := by
      rw [Real.sqrt_one]; norm_num
    rw [hcoef] at h
    exact h
  · refine ⟨tanh_mlp_attention_bifurcation.2.1 (by norm_num : (1 : ℝ) < 2),
      tanh_mlp_attention_bifurcation.2.2 (by norm_num) (by norm_num), ?_⟩
    have hb := bernoulli_diversity_equilibrium (μ := 3) (ν := 1) (V₀ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hfun : (fun t : ℝ => (2 : ℝ) / (1 + 3 * Real.exp (-4 * t))) =
        (fun t : ℝ => ((3 - 1) / 1) / (1 + (((3 - 1) / 1) / (1 / 2) - 1) *
          Real.exp (-(2 * (3 - 1)) * t))) := by
      ext t; norm_num
    rw [hfun]
    simpa [show ((3 : ℝ) - 1) / 1 = 2 by norm_num] using hb.2.2

end TheoryLab.NNSubRiemannian
