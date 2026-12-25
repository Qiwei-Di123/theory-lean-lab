import TheoryLab.NNSubRiemannian.E01TwoLayerNonlinear

/-!
# A02 (Pillar 4.2): Multi-Neuron Nonlinear Competition & Feature Specialization (`m ≥ 2`)

Upgrades **E01** (`m = 1` curvature isolation) to general multi-neuron networks (`m ≥ 2`):
`Φ(a, W)_α = ∑ j : Fin m, a_j * σ(⟪w_j, x_α⟫)`.

1. **Multi-Neuron Vertical Fiber & Cross-Neuron `S⁻` Decomposition**:
   - `twoLayer_mem_vertSpace_iff`: exact characterization of `V_θ = ker DΦ(θ)` for all `m, d, N`.
   - `multiNeuron_inner_vertCouplingMinus_decomp`: exact split of `⟪v, S_θ⁻(u, w)⟫` into
     inter-neuron `σ`–`σ'` cross-coupling + intra-neuron `σ''` curvature coupling.
   - `twin_neuron_splitting_mode_holonomy`: for two co-linear neurons `w_{j₁} = w_{j₂}` with
     nonzero readouts `a_{j₁}, a_{j₂}`, the antisymmetric splitting vector lies in `V_θ` and its
     `S⁻` pairing is proportional to `(1/a_{j₁} - 1/a_{j₂})` (cross) and `(a_{j₁} - a_{j₂})`
     (curvature) — vanishing at exact twins `a_{j₁} = a_{j₂}` and switching on immediately when
     readouts differ!
2. **Twin-Neuron Invariant Submanifold & Competition / Specialization Bifurcation**:
   - `twin_neuron_horizField_eq`: identical neurons (`a_{j₁} = a_{j₂}, w_{j₁} = w_{j₂}`) receive
     identical horizontal velocities `X_u(θ)`, forming an exact tangent-invariant width-collapse
     submanifold of continuous gradient flow.
   - `twin_neuron_competition_jacobian` & `twin_neuron_splitting_growth_rate`: linearizing the
     velocity difference `(X_u(a + ε_a, w + ε_w) - X_u(a - ε_a, w - ε_w)) / 2` around a twin state
     `(a, w)` yields the exact symmetric competition operator
     `[[0, g(u)ᵀ], [g(u), a H(u)]]` and exact instantaneous splitting growth rate
     `2 δa ⟪g(u), δw⟫ + a ⟪δw, H(u) δw⟫`. Along any orthogonal direction (`δa = 0, ⟪g(u), δw⟫ = 0`),
     splitting is 100% governed by `a ⟪δw, H(u) δw⟫`: zero for linear/locally-linear activations,
     strictly repulsive (`> 0`, spontaneous feature specialization) when positive, and strictly
     contractive (`< 0`, feature merging) when negative!
3. **Exact `p`-Homogeneous Per-Neuron Balance Conservation (ReLU & Squared-ReLU)**:
   - `homogeneous_neuron_balance_tangent_zero` & `homogeneous_neuron_balance_const_open`:
     whenever `z * σ'(z) = p * σ(z)` at all pre-activations of neuron `j` (covering `p = 1`
     linear/ReLU on active cones and `p = 2` quadratic/Squared-ReLU), gradient flow conserves
     `p * a_j(t)² - ‖w_j(t)‖²` individually for every neuron `j`, even at `m ≥ 2`!
4. **Concrete `m = 2, d = 2` Witnesses (`multiNeuron_a02_witnesses`)**:
   - Linear `m = 2` cross-neuron non-zero holonomy (showing why E01's `m = 1` vanishing breaks);
   - Quadratic `σ_c(z) = z + (c/2) z²` orthogonal specialization trichotomy (`c = 0 → 0`,
     `c = 1 → +2 > 0` repulsion, `c = -1 → -2 < 0` merging);
   - Exact `p = 1` (ReLU) and `p = 2` (Squared-ReLU) per-neuron balance identities.
-/

open scoped BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Multi-Neuron Vertical Fiber & `S⁻` Cross-Neuron Decomposition -/

/-- Exact characterization of the vertical fiber `V_θ = ker DΦ(θ)` for arbitrary width `m`. -/
theorem twoLayer_mem_vertSpace_iff {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    (v : TwoLayerParam m d) :
    v ∈ vertSpace (twoLayerNet σ X) θ ↔
      ∀ α : Fin N,
        ∑ j : Fin m, (v (Sum.inl j) * σ (preActCLM X j α θ) +
          θ (Sum.inl j) * deriv σ (preActCLM X j α θ) * preActCLM X j α v) = 0 := by
  have hΦ : DifferentiableAt ℝ (twoLayerNet (m := m) σ X) θ := by
    have h1 : ∀ α : Fin N, DifferentiableAt ℝ (scalarFun (twoLayerNet (m := m) σ X) (stdE α)) θ :=
      fun α => (hasFDerivAt_twoLayer_scalarFun σ X hσ (stdE α)).differentiableAt
    have hfun : twoLayerNet (m := m) σ X = fun x : TwoLayerParam m d =>
        ∑ α : Fin N, scalarFun (twoLayerNet (m := m) σ X) (stdE α) x • stdE α := by
      funext x
      rw [← sum_smul_stdE (twoLayerNet (m := m) σ X x)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [scalarFun, inner_stdE_left]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun α _ => (h1 α).smul_const (stdE α)
  change fderiv ℝ (twoLayerNet σ X) θ v = 0 ↔ _
  constructor
  · intro hv α
    have h0 : inner ℝ (stdE α) (fderiv ℝ (twoLayerNet σ X) θ v) = 0 := by rw [hv, inner_zero_right]
    rw [← fderiv_scalarFun_apply (stdE α) hΦ v,
      (hasFDerivAt_twoLayer_scalarFun σ X hσ (stdE α)).fderiv] at h0
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, coordCLM_apply, smul_eq_mul] at h0
    have hstd : ∀ β : Fin N, (stdE α : EuclideanSpace ℝ (Fin N)) β = if β = α then 1 else 0 :=
      fun β => rfl
    simp only [hstd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro hall
    ext α
    rw [PiLp.zero_apply, ← inner_stdE_left α, ← fderiv_scalarFun_apply (stdE α) hΦ v,
      (hasFDerivAt_twoLayer_scalarFun σ X hσ (stdE α)).fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, coordCLM_apply, smul_eq_mul]
    have hstd : ∀ β : Fin N, (stdE α : EuclideanSpace ℝ (Fin N)) β = if β = α then 1 else 0 :=
      fun β => rfl
    simp only [hstd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hall α]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **A02 Theorem 1 (Multi-Neuron `S⁻` Cross-Neuron vs. Curvature Decomposition)**:
For ANY width `m ≥ 1` and ANY vertical vector `v ∈ V_θ`, `⟪v, S_θ⁻(u, w)⟫` decomposes
identically into the inter-neuron `σ`–`σ'` cross term plus the intra-neuron `σ''` curvature term.
Unlike `m = 1` (E01), the cross term survives at `m ≥ 2` even when `σ'' ≡ 0`. -/
theorem multiNeuron_inner_vertCouplingMinus_decomp {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u w : EuclideanSpace ℝ (Fin N))
    {v : TwoLayerParam m d} (hv : v ∈ vertSpace (twoLayerNet σ X) θ) :
    inner ℝ v (vertCouplingMinus (twoLayerNet σ X) θ u w) =
      (2⁻¹ : ℝ) * ∑ j : Fin m, ∑ k : Fin d,
        v (Sum.inr (j, k)) *
          (actS σ X θ w j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ w j k) +
      (2⁻¹ : ℝ) * ∑ j : Fin m, θ (Sum.inl j) ^ 2 * ∑ k : Fin d,
        v (Sum.inr (j, k)) *
          ∑ k' : Fin d,
            (curvH σ X θ u j k k' * featG σ X θ w j k' -
              curvH σ X θ w j k k' * featG σ X θ u j k') := by
  have hraw_proj : inner ℝ v (vertCouplingMinus (twoLayerNet σ X) θ u w) =
      inner ℝ v ((2⁻¹ : ℝ) •
        (rawCoupling (twoLayerNet σ X) θ u w - rawCoupling (twoLayerNet σ X) θ w u)) := by
    rw [vertCouplingMinus, inner_smul_right, inner_sub_right, vertCoupling, vertCoupling,
      inner_vertProj_of_mem _ _ hv, inner_vertProj_of_mem _ _ hv,
      ← inner_sub_right, ← inner_smul_right]
  rw [hraw_proj, twoLayer_rawCouplingMinus_eq σ X hσ u w, PiLp.inner_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, twoLayerVec_inl, twoLayerVec_inr, zero_mul,
    Finset.sum_const_zero, zero_add]
  have h1 : ∑ j : Fin m, ∑ k : Fin d,
      ((2⁻¹ : ℝ) * (actS σ X θ w j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ w j k) +
          (2⁻¹ : ℝ) * θ (Sum.inl j) ^ 2 *
            (∑ k' : Fin d, curvH σ X θ u j k k' * featG σ X θ w j k' -
              ∑ k' : Fin d, curvH σ X θ w j k k' * featG σ X θ u j k')) *
        v (Sum.inr (j, k)) =
      ∑ j : Fin m,
        ((2⁻¹ : ℝ) * ∑ k : Fin d, v (Sum.inr (j, k)) *
            (actS σ X θ w j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ w j k) +
         (2⁻¹ : ℝ) * (θ (Sum.inl j) ^ 2 * ∑ k : Fin d, v (Sum.inr (j, k)) *
            ∑ k' : Fin d,
              (curvH σ X θ u j k k' * featG σ X θ w j k' -
                curvH σ X θ w j k k' * featG σ X θ u j k'))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_sub_distrib]; ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sum_two_ite {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (A B : ℝ) :
    ∑ j : Fin m, (if j = j₁ then A else if j = j₂ then B else 0) = A + B := by
  have h' : ∑ j : Fin m, (if j = j₁ then A else if j = j₂ then B else 0) =
      (∑ j : Fin m, if j = j₁ then A else 0) +
      (∑ j : Fin m, if j = j₁ then 0 else if j = j₂ then B else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single j₂]
  · simp [hne.symm]
  · intro j _ hj2; by_cases h1 : j = j₁ <;> simp [h1, hj2]
  · intro h2; exact (h2 (Finset.mem_univ j₂)).elim

/-- Antisymmetric neuron-splitting tangent vector between two neurons `j₁ ≠ j₂` along direction
`h : Fin d → ℝ`, weighted by `1 / a_{j₁}` and `-1 / a_{j₂}` so it lies in `ker DΦ(θ)` whenever
`w_{j₁} = w_{j₂}`. -/
noncomputable def splitModeVec {m d : ℕ} (j₁ j₂ : Fin m) (a₁ a₂ : ℝ) (h : Fin d → ℝ) :
    TwoLayerParam m d :=
  twoLayerVec (fun _ => 0)
    (fun j k => if j = j₁ then h k / a₁ else if j = j₂ then -(h k / a₂) else 0)

/-- **A02 Theorem 2 (Twin-Neuron Splitting Mode Holonomy)**:
When two neurons `j₁ ≠ j₂` share the same input weight (`w_{j₁} = w_{j₂}`) with nonzero readouts
`a₁, a₂`, the antisymmetric splitting vector `splitModeVec j₁ j₂ a₁ a₂ h` lies in `V_θ`, and its
holonomy pairing `⟪v, S_θ⁻(u, w)⟫` equals
`½ (1/a₁ - 1/a₂) (s(w) ⟪h, g(u)⟫ - s(u) ⟪h, g(w)⟫) + ½ (a₁ - a₂) (⟪h, H(u) g(w)⟫ - ⟪h, H(w) g(u)⟫)`.
In particular, it vanishes iff `a₁ = a₂` (exact twins) and activates as soon as `a₁ ≠ a₂`! -/
theorem twin_neuron_splitting_mode_holonomy {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (ha₁ : θ (Sum.inl j₁) ≠ 0) (ha₂ : θ (Sum.inl j₂) ≠ 0)
    (h : Fin d → ℝ) (u w : EuclideanSpace ℝ (Fin N)) :
    let v := splitModeVec j₁ j₂ (θ (Sum.inl j₁)) (θ (Sum.inl j₂)) h
    v ∈ vertSpace (twoLayerNet σ X) θ ∧
    inner ℝ v (vertCouplingMinus (twoLayerNet σ X) θ u w) =
      (2⁻¹ : ℝ) * ((θ (Sum.inl j₁))⁻¹ - (θ (Sum.inl j₂))⁻¹) *
        ∑ k : Fin d, h k *
          (actS σ X θ w j₁ * featG σ X θ u j₁ k - actS σ X θ u j₁ * featG σ X θ w j₁ k) +
      (2⁻¹ : ℝ) * (θ (Sum.inl j₁) - θ (Sum.inl j₂)) *
        ∑ k : Fin d, h k *
          ∑ k' : Fin d,
            (curvH σ X θ u j₁ k k' * featG σ X θ w j₁ k' -
              curvH σ X θ w j₁ k k' * featG σ X θ u j₁ k') := by
  intro v
  have hpre_eq : ∀ α : Fin N, preActCLM X j₁ α θ = preActCLM X j₂ α θ := fun α => by
    simp only [preActCLM_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hw_eq k]
  have hS_eq : ∀ y, actS σ X θ y j₂ = actS σ X θ y j₁ := fun y => by
    unfold actS; exact Finset.sum_congr rfl fun α _ => by rw [hpre_eq α]
  have hG_eq : ∀ y k, featG σ X θ y j₂ k = featG σ X θ y j₁ k := fun y k => by
    unfold featG; exact Finset.sum_congr rfl fun α _ => by rw [hpre_eq α]
  have hH_eq : ∀ y k k', curvH σ X θ y j₂ k k' = curvH σ X θ y j₁ k k' := fun y k k' => by
    unfold curvH; exact Finset.sum_congr rfl fun α _ => by rw [hpre_eq α]
  have hv_mem : v ∈ vertSpace (twoLayerNet σ X) θ := by
    rw [twoLayer_mem_vertSpace_iff σ X (fun j α => (hσ j α).differentiableAt (by norm_num))]
    intro α
    have hterm : ∀ j : Fin m,
        v (Sum.inl j) * σ (preActCLM X j α θ) +
          θ (Sum.inl j) * deriv σ (preActCLM X j α θ) * preActCLM X j α v =
        if j = j₁ then deriv σ (preActCLM X j₁ α θ) * ∑ k : Fin d, h k * X α k
        else if j = j₂ then -(deriv σ (preActCLM X j₁ α θ) * ∑ k : Fin d, h k * X α k)
        else 0 := fun j => by
      have hv_a : v (Sum.inl j) = 0 := rfl
      rw [hv_a, zero_mul, zero_add]
      have hv_pre : preActCLM X j α v = ∑ k : Fin d, v (Sum.inr (j, k)) * X α k :=
        preActCLM_apply X j α v
      rw [hv_pre]
      by_cases hj1 : j = j₁
      · subst hj1
        simp only [↓reduceIte, v, splitModeVec, twoLayerVec_inr]
        have hs : ∑ k : Fin d, h k / θ (Sum.inl j) * X α k =
            (∑ k : Fin d, h k * X α k) / θ (Sum.inl j) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [hs]; field_simp [ha₁]
      · by_cases hj2 : j = j₂
        · subst hj2
          simp only [hj1, ↓reduceIte, v, splitModeVec, twoLayerVec_inr, hpre_eq α]
          have hs : ∑ k : Fin d, -(h k / θ (Sum.inl j)) * X α k =
              -((∑ k : Fin d, h k * X α k) / θ (Sum.inl j)) := by
            rw [Finset.sum_div, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [hs]; field_simp [ha₂]
        · simp only [hj1, hj2, ↓reduceIte, v, splitModeVec, twoLayerVec_inr, zero_mul,
            Finset.sum_const_zero, mul_zero]
    simp_rw [hterm]
    rw [sum_two_ite hne, add_neg_cancel]
  refine ⟨hv_mem, ?_⟩
  rw [multiNeuron_inner_vertCouplingMinus_decomp σ X hσ u w hv_mem]
  have hsum1 : ∑ j : Fin m, ∑ k : Fin d, v (Sum.inr (j, k)) *
        (actS σ X θ w j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ w j k) =
      ((θ (Sum.inl j₁))⁻¹ - (θ (Sum.inl j₂))⁻¹) * ∑ k : Fin d, h k *
        (actS σ X θ w j₁ * featG σ X θ u j₁ k - actS σ X θ u j₁ * featG σ X θ w j₁ k) := by
    have hpair : ∀ j : Fin m, ∑ k : Fin d, v (Sum.inr (j, k)) *
        (actS σ X θ w j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ w j k) =
      if j = j₁ then (θ (Sum.inl j₁))⁻¹ * ∑ k : Fin d, h k *
        (actS σ X θ w j₁ * featG σ X θ u j₁ k - actS σ X θ u j₁ * featG σ X θ w j₁ k)
      else if j = j₂ then -(θ (Sum.inl j₂))⁻¹ * ∑ k : Fin d, h k *
        (actS σ X θ w j₁ * featG σ X θ u j₁ k - actS σ X θ u j₁ * featG σ X θ w j₁ k)
      else 0 := fun j => by
      by_cases hj1 : j = j₁
      · subst hj1
        simp only [↓reduceIte, v, splitModeVec, twoLayerVec_inr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring
      · by_cases hj2 : j = j₂
        · subst hj2
          simp only [hj1, ↓reduceIte, v, splitModeVec, twoLayerVec_inr, hS_eq, hG_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring
        · simp only [hj1, hj2, ↓reduceIte, v, splitModeVec, twoLayerVec_inr, zero_mul,
            Finset.sum_const_zero]
    simp_rw [hpair]
    rw [sum_two_ite hne]; ring
  have hsum2 : ∑ j : Fin m, θ (Sum.inl j) ^ 2 * ∑ k : Fin d, v (Sum.inr (j, k)) *
        ∑ k' : Fin d,
          (curvH σ X θ u j k k' * featG σ X θ w j k' -
            curvH σ X θ w j k k' * featG σ X θ u j k') =
      (θ (Sum.inl j₁) - θ (Sum.inl j₂)) * ∑ k : Fin d, h k *
        ∑ k' : Fin d,
          (curvH σ X θ u j₁ k k' * featG σ X θ w j₁ k' -
            curvH σ X θ w j₁ k k' * featG σ X θ u j₁ k') := by
    have hpair : ∀ j : Fin m, θ (Sum.inl j) ^ 2 * ∑ k : Fin d, v (Sum.inr (j, k)) *
        ∑ k' : Fin d,
          (curvH σ X θ u j k k' * featG σ X θ w j k' -
            curvH σ X θ w j k k' * featG σ X θ u j k') =
      if j = j₁ then θ (Sum.inl j₁) * ∑ k : Fin d, h k *
        ∑ k' : Fin d,
          (curvH σ X θ u j₁ k k' * featG σ X θ w j₁ k' -
            curvH σ X θ w j₁ k k' * featG σ X θ u j₁ k')
      else if j = j₂ then -θ (Sum.inl j₂) * ∑ k : Fin d, h k *
        ∑ k' : Fin d,
          (curvH σ X θ u j₁ k k' * featG σ X θ w j₁ k' -
            curvH σ X θ w j₁ k k' * featG σ X θ u j₁ k')
      else 0 := fun j => by
      by_cases hj1 : j = j₁
      · subst hj1
        simp only [↓reduceIte, v, splitModeVec, twoLayerVec_inr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by field_simp [ha₁]
      · by_cases hj2 : j = j₂
        · subst hj2
          simp only [hj1, ↓reduceIte, v, splitModeVec, twoLayerVec_inr, hH_eq, hG_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by field_simp [ha₂]
        · simp only [hj1, hj2, ↓reduceIte, v, splitModeVec, twoLayerVec_inr, zero_mul,
            Finset.sum_const_zero, mul_zero]
    simp_rw [hpair]
    rw [sum_two_ite hne]; ring
  rw [hsum1, hsum2]; ring

/-! ### 2. Twin-Neuron Invariant Submanifold & Competition / Specialization Bifurcation -/

/-- **A02 Theorem 3 (Twin-Neuron Tangent-Invariant Width-Collapse Submanifold)**:
Whenever two neurons `j₁, j₂` are identical (`a_{j₁} = a_{j₂}` and `w_{j₁} = w_{j₂}`), the
horizontal gradient field `X_u(θ)` assigns them identical velocities for every costate `u`. -/
theorem twin_neuron_horizField_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m}
    (ha_eq : θ (Sum.inl j₁) = θ (Sum.inl j₂))
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (u : EuclideanSpace ℝ (Fin N)) :
    horizField (twoLayerNet σ X) u θ (Sum.inl j₁) =
      horizField (twoLayerNet σ X) u θ (Sum.inl j₂) ∧
    ∀ k : Fin d,
      horizField (twoLayerNet σ X) u θ (Sum.inr (j₁, k)) =
        horizField (twoLayerNet σ X) u θ (Sum.inr (j₂, k)) := by
  rw [twoLayer_horizField_eq σ X hσ u]
  have hpre : ∀ α : Fin N, preActCLM X j₁ α θ = preActCLM X j₂ α θ := fun α => by
    simp only [preActCLM_apply]; exact Finset.sum_congr rfl fun k _ => by rw [hw_eq k]
  constructor
  · simp only [twoLayerVec_inl, actS]
    exact Finset.sum_congr rfl fun α _ => by rw [hpre α]
  · intro k
    simp only [twoLayerVec_inr, featG, ha_eq]
    congr 1
    exact Finset.sum_congr rfl fun α _ => by rw [hpre α]

/-- Antisymmetric perturbation of two neurons `j₁ ≠ j₂` by `(δa, δw)` around a base state `θ`. -/
def twinPerturb {m d : ℕ} (j₁ j₂ : Fin m) (δa : ℝ) (δw : Fin d → ℝ) : TwoLayerParam m d :=
  twoLayerVec
    (fun j => if j = j₁ then δa else if j = j₂ then -δa else 0)
    (fun j k => if j = j₁ then δw k else if j = j₂ then -δw k else 0)

/-- **A02 Theorem 4 (Exact Competition / Feature-Specialization Bifurcation Law)**:
Linearizing the antisymmetric velocity difference
`t ↦ (X_u(θ + t · δ)_{j₁} - X_u(θ + t · δ)_{j₂}) / 2` around a twin state (`a_{j₁} = a_{j₂} = a`,
`w_{j₁} = w_{j₂} = w`) yields the exact symmetric competition operator:
- Readout splitting derivative: `⟪g(u), δw⟫`
- Weight splitting derivative: `δa · g(u)_k + a · (H(u) δw)_k`
- Instantaneous quadratic splitting growth rate:
  `δa · (δa)' + ⟪δw, (δw)'⟫ = 2 δa ⟪g(u), δw⟫ + a ⟪δw, H(u) δw⟫`!
In particular, along any orthogonal direction (`δa = 0, ⟪g(u), δw⟫ = 0`), feature specialization
(`> 0`) vs. merging (`< 0`) is 100% determined by `a · ⟪δw, H(u) δw⟫` (`σ''` curvature)! -/
theorem twin_neuron_competition_bifurcation {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (ha_eq : θ (Sum.inl j₁) = θ (Sum.inl j₂))
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (u : EuclideanSpace ℝ (Fin N)) (δa : ℝ) (δw : Fin d → ℝ) :
    let δ := twinPerturb j₁ j₂ δa δw
    let Da : ℝ := ∑ k : Fin d, featG σ X θ u j₁ k * δw k
    let Dw : Fin d → ℝ := fun k =>
      δa * featG σ X θ u j₁ k +
        θ (Sum.inl j₁) * ∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k'
    HasDerivAt (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₁) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₂)) / 2) Da 0 ∧
    (∀ k : Fin d, HasDerivAt (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₁, k)) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₂, k))) / 2) (Dw k) 0) ∧
    (δa * Da + ∑ k : Fin d, δw k * Dw k =
      2 * δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
      θ (Sum.inl j₁) * ∑ α : Fin N,
        u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (∑ k : Fin d, δw k * X α k) ^ 2) := by
  intro δ Da Dw
  have hpre_eq : ∀ α : Fin N, preActCLM X j₁ α θ = preActCLM X j₂ α θ := fun α => by
    simp only [preActCLM_apply]; exact Finset.sum_congr rfl fun k _ => by rw [hw_eq k]
  have hpre_δ1 : ∀ α : Fin N, preActCLM X j₁ α δ = ∑ k : Fin d, δw k * X α k := fun α => by
    simp only [preActCLM_apply, δ, twinPerturb, twoLayerVec_inr, ↓reduceIte]
  have hpre_δ2 : ∀ α : Fin N, preActCLM X j₂ α δ = -(∑ k : Fin d, δw k * X α k) := fun α => by
    simp only [preActCLM_apply, δ, twinPerturb, twoLayerVec_inr, hne.symm, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib]
  have hcont_t : Filter.Tendsto (fun t : ℝ => θ + t • δ) (nhds 0) (nhds θ) := by
    have h0 : θ + (0 : ℝ) • δ = θ := by simp
    have hcont : Continuous (fun t : ℝ => θ + t • δ) := by fun_prop
    simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hev_diff : ∀ᶠ t : ℝ in nhds 0, ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α (θ + t • δ)) := by
    refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun α => ?_
    have hcont := (preActCLM X j α).continuous.continuousAt.tendsto.comp hcont_t
    exact hcont.eventually (((hσ j α).eventually (by norm_num)).mono fun z hz =>
      hz.differentiableAt (by norm_num))
  have hline : ∀ j α, HasDerivAt (fun t : ℝ => preActCLM X j α (θ + t • δ))
      (preActCLM X j α δ) 0 := fun j α => by
    have hfun : (fun t : ℝ => preActCLM X j α (θ + t • δ)) =
        fun t => preActCLM X j α θ + t * preActCLM X j α δ := by
      funext t; rw [map_add, map_smul, smul_eq_mul]
    rw [hfun]
    simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (preActCLM X j α δ)).const_add _
  have hS1 : HasDerivAt (fun t : ℝ => actS σ X (θ + t • δ) u j₁)
      (∑ k : Fin d, featG σ X θ u j₁ k * δw k) 0 := by
    have hterm : ∀ α : Fin N, HasDerivAt (fun t : ℝ => u α * σ (preActCLM X j₁ α (θ + t • δ)))
        (u α * (deriv σ (preActCLM X j₁ α θ) * preActCLM X j₁ α δ)) 0 := fun α => by
      have h0 : preActCLM X j₁ α (θ + (0 : ℝ) • δ) = preActCLM X j₁ α θ := by simp
      have hσ_at : HasDerivAt σ (deriv σ (preActCLM X j₁ α θ)) (preActCLM X j₁ α (θ + (0 : ℝ) • δ)) := by
        rw [h0]; exact ((hσ j₁ α).differentiableAt (by norm_num)).hasDerivAt
      exact (hσ_at.comp (0 : ℝ) (hline j₁ α)).const_mul (u α)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun α _ => hterm α
    refine hsum.congr_deriv ?_
    unfold featG
    simp_rw [hpre_δ1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => by ring
  have hS2 : HasDerivAt (fun t : ℝ => actS σ X (θ + t • δ) u j₂)
      (-(∑ k : Fin d, featG σ X θ u j₁ k * δw k)) 0 := by
    have hterm : ∀ α : Fin N, HasDerivAt (fun t : ℝ => u α * σ (preActCLM X j₂ α (θ + t • δ)))
        (u α * (deriv σ (preActCLM X j₂ α θ) * preActCLM X j₂ α δ)) 0 := fun α => by
      have h0 : preActCLM X j₂ α (θ + (0 : ℝ) • δ) = preActCLM X j₂ α θ := by simp
      have hσ_at : HasDerivAt σ (deriv σ (preActCLM X j₂ α θ)) (preActCLM X j₂ α (θ + (0 : ℝ) • δ)) := by
        rw [h0]; exact ((hσ j₂ α).differentiableAt (by norm_num)).hasDerivAt
      exact (hσ_at.comp (0 : ℝ) (hline j₂ α)).const_mul (u α)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun α _ => hterm α
    refine hsum.congr_deriv ?_
    unfold featG
    simp_rw [hpre_δ2, ← hpre_eq, mul_neg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => by ring
  have hDa : HasDerivAt (fun t : ℝ =>
      (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₁) -
       horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₂)) / 2) Da 0 := by
    have hev : (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₁) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₂)) / 2) =ᶠ[nhds 0]
        fun t => (actS σ X (θ + t • δ) u j₁ - actS σ X (θ + t • δ) u j₂) / 2 := by
      filter_upwards [hev_diff] with t ht
      rw [twoLayer_horizField_eq σ X ht u]; rfl
    have hd : HasDerivAt (fun t : ℝ => (actS σ X (θ + t • δ) u j₁ - actS σ X (θ + t • δ) u j₂) / 2)
        ((Da - (-Da)) / 2) 0 := (hS1.sub hS2).div_const 2
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hDw : ∀ k : Fin d, HasDerivAt (fun t : ℝ =>
      (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₁, k)) -
       horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₂, k))) / 2) (Dw k) 0 := fun k => by
    have hσ' : ∀ j α, DifferentiableAt ℝ (deriv σ) (preActCLM X j α θ) := fun j α => by
      have hfd : DifferentiableAt ℝ (fderiv ℝ σ) (preActCLM X j α θ) :=
        ((hσ j α).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp _ hfd
    have hG1 : HasDerivAt (fun t : ℝ => featG σ X (θ + t • δ) u j₁ k)
        (∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k') 0 := by
      have hterm : ∀ α : Fin N, HasDerivAt
          (fun t : ℝ => (u α * X α k) * deriv σ (preActCLM X j₁ α (θ + t • δ)))
          ((u α * X α k) * (deriv (deriv σ) (preActCLM X j₁ α θ) * preActCLM X j₁ α δ)) 0 :=
        fun α => by
          have h0 : preActCLM X j₁ α (θ + (0 : ℝ) • δ) = preActCLM X j₁ α θ := by simp
          have hσ'_at : HasDerivAt (deriv σ) (deriv (deriv σ) (preActCLM X j₁ α θ))
              (preActCLM X j₁ α (θ + (0 : ℝ) • δ)) := by
            rw [h0]; exact (hσ' j₁ α).hasDerivAt
          exact (hσ'_at.comp (0 : ℝ) (hline j₁ α)).const_mul (u α * X α k)
      have hfun : (fun t : ℝ => featG σ X (θ + t • δ) u j₁ k) =
          fun t => ∑ α : Fin N, (u α * X α k) * deriv σ (preActCLM X j₁ α (θ + t • δ)) := by
        funext t; unfold featG; exact Finset.sum_congr rfl fun α _ => by ring
      rw [hfun]
      refine (HasDerivAt.fun_sum fun α _ => hterm α).congr_deriv ?_
      unfold curvH
      simp_rw [hpre_δ1, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k' _ => by ring
    have hG2 : HasDerivAt (fun t : ℝ => featG σ X (θ + t • δ) u j₂ k)
        (-(∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k')) 0 := by
      have hterm : ∀ α : Fin N, HasDerivAt
          (fun t : ℝ => (u α * X α k) * deriv σ (preActCLM X j₂ α (θ + t • δ)))
          ((u α * X α k) * (deriv (deriv σ) (preActCLM X j₂ α θ) * preActCLM X j₂ α δ)) 0 :=
        fun α => by
          have h0 : preActCLM X j₂ α (θ + (0 : ℝ) • δ) = preActCLM X j₂ α θ := by simp
          have hσ'_at : HasDerivAt (deriv σ) (deriv (deriv σ) (preActCLM X j₂ α θ))
              (preActCLM X j₂ α (θ + (0 : ℝ) • δ)) := by
            rw [h0]; exact (hσ' j₂ α).hasDerivAt
          exact (hσ'_at.comp (0 : ℝ) (hline j₂ α)).const_mul (u α * X α k)
      have hfun : (fun t : ℝ => featG σ X (θ + t • δ) u j₂ k) =
          fun t => ∑ α : Fin N, (u α * X α k) * deriv σ (preActCLM X j₂ α (θ + t • δ)) := by
        funext t; unfold featG; exact Finset.sum_congr rfl fun α _ => by ring
      rw [hfun]
      refine (HasDerivAt.fun_sum fun α _ => hterm α).congr_deriv ?_
      unfold curvH
      simp_rw [hpre_δ2, ← hpre_eq, mul_neg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k' _ => by ring
    have ha1 : HasDerivAt (fun t : ℝ => (θ + t • δ) (Sum.inl j₁)) δa 0 := by
      have hfun : (fun t : ℝ => (θ + t • δ) (Sum.inl j₁)) = fun t => θ (Sum.inl j₁) + t * δa := by
        funext t; simp [δ, twinPerturb]
      rw [hfun]
      simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const δa).const_add _
    have ha2 : HasDerivAt (fun t : ℝ => (θ + t • δ) (Sum.inl j₂)) (-δa) 0 := by
      have hfun : (fun t : ℝ => (θ + t • δ) (Sum.inl j₂)) = fun t => θ (Sum.inl j₂) + t * (-δa) := by
        funext t; simp [δ, twinPerturb, hne.symm]
      rw [hfun]
      simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (-δa)).const_add _
    have hprod1 := ha1.mul hG1
    have hprod2 := ha2.mul hG2
    have hev : (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₁, k)) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₂, k))) / 2) =ᶠ[nhds 0]
        fun t => ((θ + t • δ) (Sum.inl j₁) * featG σ X (θ + t • δ) u j₁ k -
          (θ + t • δ) (Sum.inl j₂) * featG σ X (θ + t • δ) u j₂ k) / 2 := by
      filter_upwards [hev_diff] with t ht
      rw [twoLayer_horizField_eq σ X ht u]; rfl
    have hG_eq : featG σ X θ u j₂ k = featG σ X θ u j₁ k := by
      unfold featG; exact Finset.sum_congr rfl fun α _ => by rw [hpre_eq α]
    refine (((hprod1.sub hprod2).div_const 2).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [zero_smul, add_zero, hG_eq, ← ha_eq]
    dsimp only [Dw]; ring
  have hrate : δa * Da + ∑ k : Fin d, δw k * Dw k =
      2 * δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
      θ (Sum.inl j₁) * ∑ α : Fin N,
        u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (∑ k : Fin d, δw k * X α k) ^ 2 := by
    dsimp only [Da, Dw]
    have hcurv : ∑ k : Fin d, δw k * ∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k' =
        ∑ α : Fin N, u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (∑ k : Fin d, δw k * X α k) ^ 2 := by
      unfold curvH
      calc ∑ k : Fin d, δw k * ∑ k' : Fin d,
              (∑ α : Fin N, u α * deriv (deriv σ) (preActCLM X j₁ α θ) * X α k * X α k') * δw k'
          = ∑ k : Fin d, ∑ k' : Fin d, ∑ α : Fin N,
              u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (δw k * X α k) * (δw k' * X α k') := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ k : Fin d, ∑ α : Fin N, ∑ k' : Fin d,
              u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (δw k * X α k) * (δw k' * X α k') :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ α : Fin N, ∑ k : Fin d, ∑ k' : Fin d,
              u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (δw k * X α k) * (δw k' * X α k') :=
            Finset.sum_comm
        _ = ∑ α : Fin N, u α * deriv (deriv σ) (preActCLM X j₁ α θ) *
              (∑ k : Fin d, δw k * X α k) ^ 2 := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
    calc δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
          ∑ k : Fin d, δw k * (δa * featG σ X θ u j₁ k +
            θ (Sum.inl j₁) * ∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k')
        = δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
          (∑ k : Fin d, δa * (featG σ X θ u j₁ k * δw k) +
            ∑ k : Fin d, θ (Sum.inl j₁) * (δw k * ∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k')) := by
          congr 1
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 2 * δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
          θ (Sum.inl j₁) * ∑ k : Fin d, δw k * ∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k' := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = 2 * δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
          θ (Sum.inl j₁) * ∑ α : Fin N,
            u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (∑ k : Fin d, δw k * X α k) ^ 2 := by
          rw [hcurv]
  exact ⟨hDa, hDw, hrate⟩

/-! ### 3. Exact `p`-Homogeneous Per-Neuron Balance Conservation (ReLU & Squared-ReLU) -/

/-- Per-neuron `p`-weighted balance quantity `B_{p, j}(θ) = p * a_j² - ‖w_j‖²`. -/
def neuronBalance {m d : ℕ} (p : ℝ) (θ : TwoLayerParam m d) (j : Fin m) : ℝ :=
  p * θ (Sum.inl j) ^ 2 - ∑ k : Fin d, θ (Sum.inr (j, k)) ^ 2

/-- **A02 Theorem 5 (Per-Neuron `p`-Homogeneous Balance Conservation)**:
If activation `σ` satisfies Euler's `p`-homogeneity identity `z * σ'(z) = p * σ(z)` at all
pre-activations of neuron `j` (e.g., `p = 1` for linear or ReLU on open active cones; `p = 2` for
quadratic / Squared-ReLU), then along ANY horizontal gradient-flow trajectory `θ'(t) = X_{u(t)}(θ(t))`,
`B_{p, j}(θ(t)) = p * a_j(t)² - ‖w_j(t)‖²` has zero time derivative and is strictly conserved on
any open connected interval (even for arbitrary width `m ≥ 2` and arbitrary time-varying `u(t)`)! -/
theorem homogeneous_neuron_balance_hasDerivAt_zero {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (p : ℝ) (j : Fin m)
    (θ : ℝ → TwoLayerParam m d) (u : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hσ : ∀ j' α, DifferentiableAt ℝ σ (preActCLM X j' α (θ t)))
    (hhom : ∀ α : Fin N,
      preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t)) = p * σ (preActCLM X j α (θ t)))
    (hflow : HasDerivAt θ (horizField (twoLayerNet σ X) (u t) (θ t)) t) :
    HasDerivAt (fun s => neuronBalance p (θ s) j) 0 t := by
  have ha : HasDerivAt (fun s => θ s (Sum.inl j))
      (horizField (twoLayerNet σ X) (u t) (θ t) (Sum.inl j)) t :=
    (coordCLM (ι := Fin m ⊕ (Fin m × Fin d)) (Sum.inl j)).hasFDerivAt.comp_hasDerivAt t hflow
  have hw : ∀ k : Fin d, HasDerivAt (fun s => θ s (Sum.inr (j, k)))
      (horizField (twoLayerNet σ X) (u t) (θ t) (Sum.inr (j, k))) t := fun k =>
    (coordCLM (ι := Fin m ⊕ (Fin m × Fin d)) (Sum.inr (j, k))).hasFDerivAt.comp_hasDerivAt t hflow
  have hsq_a : HasDerivAt (fun s => p * θ s (Sum.inl j) ^ 2)
      (p * (2 * θ t (Sum.inl j) * horizField (twoLayerNet σ X) (u t) (θ t) (Sum.inl j))) t := by
    have hfun : (fun s => p * θ s (Sum.inl j) ^ 2) = fun s => p * (θ s (Sum.inl j) * θ s (Sum.inl j)) := by
      funext s; ring
    rw [hfun]
    refine ((ha.mul ha).const_mul p).congr_deriv ?_; ring
  have hsq_w : HasDerivAt (fun s => ∑ k : Fin d, θ s (Sum.inr (j, k)) ^ 2)
      (∑ k : Fin d, 2 * θ t (Sum.inr (j, k)) * horizField (twoLayerNet σ X) (u t) (θ t) (Sum.inr (j, k))) t := by
    have hfun : (fun s => ∑ k : Fin d, θ s (Sum.inr (j, k)) ^ 2) =
        fun s => ∑ k : Fin d, θ s (Sum.inr (j, k)) * θ s (Sum.inr (j, k)) := by
      funext s; exact Finset.sum_congr rfl fun k _ => sq _
    rw [hfun]
    exact HasDerivAt.fun_sum fun k _ => ((hw k).mul (hw k)).congr_deriv (by ring)
  refine (hsq_a.sub hsq_w).congr_deriv ?_
  rw [twoLayer_horizField_eq σ X hσ (u t)]
  simp only [twoLayerVec_inl, twoLayerVec_inr]
  unfold actS featG
  have hmatch : ∑ k : Fin d, 2 * θ t (Sum.inr (j, k)) *
        (θ t (Sum.inl j) * ∑ α : Fin N, u t α * deriv σ (preActCLM X j α (θ t)) * X α k) =
      2 * θ t (Sum.inl j) * ∑ α : Fin N,
        u t α * (preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t))) := by
    calc ∑ k : Fin d, 2 * θ t (Sum.inr (j, k)) *
            (θ t (Sum.inl j) * ∑ α : Fin N, u t α * deriv σ (preActCLM X j α (θ t)) * X α k)
        = ∑ k : Fin d, ∑ α : Fin N,
            2 * θ t (Sum.inl j) * (u t α * (θ t (Sum.inr (j, k)) * X α k * deriv σ (preActCLM X j α (θ t)))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α : Fin N, ∑ k : Fin d,
            2 * θ t (Sum.inl j) * (u t α * (θ t (Sum.inr (j, k)) * X α k * deriv σ (preActCLM X j α (θ t)))) :=
          Finset.sum_comm
      _ = 2 * θ t (Sum.inl j) * ∑ α : Fin N,
            u t α * (preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [preActCLM_apply, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  rw [hmatch]
  have hhom_sum : ∑ α : Fin N, u t α * (preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t))) =
      p * ∑ α : Fin N, u t α * σ (preActCLM X j α (θ t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hhom α]; ring
  rw [hhom_sum]; ring

/-- Open-interval conservation of `neuronBalance p (θ t) j = p * a_j(t)² - ‖w_j(t)‖²`. -/
theorem homogeneous_neuron_balance_const_open {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (p : ℝ) (j : Fin m)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → TwoLayerParam m d) (u : ℝ → EuclideanSpace ℝ (Fin N))
    (hσ : ∀ t ∈ s, ∀ j' α, DifferentiableAt ℝ σ (preActCLM X j' α (θ t)))
    (hhom : ∀ t ∈ s, ∀ α : Fin N,
      preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t)) = p * σ (preActCLM X j α (θ t)))
    (hflow : ∀ t ∈ s, HasDerivAt θ (horizField (twoLayerNet σ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    neuronBalance p (θ t₁) j = neuronBalance p (θ t₂) j :=
  hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (homogeneous_neuron_balance_hasDerivAt_zero σ X p j θ u t
      (hσ t ht) (hhom t ht) (hflow t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (homogeneous_neuron_balance_hasDerivAt_zero σ X p j θ u t
      (hσ t ht) (hhom t ht) (hflow t ht)).deriv)
    ht₁ ht₂

/-! ### 4. Concrete `m = 2, d = 2` Witnesses -/

/-- **A02 Concrete Witnesses (`m = 2, d = 2, N = 2`)**:
1. **Linear `m = 2` Cross-Neuron Holonomy (`σ = id`, `a = (2, 1)`, `w₁ = w₂ = (1, 0)`)**:
   Even with `σ'' ≡ 0` and both readouts strictly nonzero, the splitting vector `v = (0, 0; (0, 1/2), (0, -1))`
   lies in `V_θ` and satisfies `⟪v, S⁻(e₀, e₁)⟫ = 1/4 ≠ 0` (proving `E01`'s `m = 1` vanishing
   strictly fails at `m ≥ 2`!).
2. **Orthogonal Feature Specialization Trichotomy (`σ_c(z) = z + (c/2) z²`)**:
   At twin neurons `a = (1, 1)`, `w₁ = w₂ = (1, 0)`, `X = [(1, 1), (1, -1)]`, `u = (1, 1)`,
   orthogonal perturbation `δa = 0, δw = (0, 1)` has `⟪g(u), δw⟫ = 0` and exact splitting rate `2 c`:
   - `c = 0` (linear): rate `= 0`;
   - `c = 1` (convex): rate `= +2 > 0` (spontaneous orthogonal specialization!);
   - `c = -1` (concave): rate `= -2 < 0` (feature collapse / merging!).
3. **Homogeneity Identities**: `p = 1` (`z * id'(z) = 1 * z`, active ReLU) and `p = 2`
   (`z * (z²)' = 2 * z²`, Squared-ReLU). -/
theorem multiNeuron_a02_witnesses :
    -- Witness 1: m = 2 linear non-zero cross-neuron holonomy
    (let X1 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
     let θ1 : TwoLayerParam 2 2 :=
       twoLayerVec ![2, 1] ![fun k => if k = 0 then 1 else 0, fun k => if k = 0 then 1 else 0]
     let v1 := splitModeVec (0 : Fin 2) 1 2 1 (fun k => if k = 1 then 1 else 0)
     v1 ∈ vertSpace (twoLayerNet id X1) θ1 ∧
     inner ℝ v1 (vertCouplingMinus (twoLayerNet id X1) θ1 (stdE 0) (stdE 1)) = 1 / 4) ∧
    -- Witness 2: m = 2 orthogonal feature specialization trichotomy under σ_c(z) = z + (c/2) z²
    (let X2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]]
     let θ2 : TwoLayerParam 2 2 :=
       twoLayerVec ![1, 1] ![fun k => if k = 0 then 1 else 0, fun k => if k = 0 then 1 else 0]
     let u2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
     let δw2 : Fin 2 → ℝ := fun k => if k = 1 then 1 else 0
     ∀ c : ℝ,
       let σc : ℝ → ℝ := fun z => z + (c / 2) * z ^ 2
       (∑ k : Fin 2, featG σc X2 θ2 u2 0 k * δw2 k = 0) ∧
       (θ2 (Sum.inl 0) * ∑ α : Fin 2,
         u2 α * deriv (deriv σc) (preActCLM X2 0 α θ2) * (∑ k : Fin 2, δw2 k * X2 α k) ^ 2 =
         2 * c)) ∧
    -- Witness 3: p = 1 (active ReLU / linear) and p = 2 (Squared-ReLU / quadratic) Euler identities
    ((∀ z : ℝ, z * deriv (fun t : ℝ => t) z = 1 * z) ∧
     (∀ z : ℝ, z * deriv (fun t : ℝ => t ^ 2) z = 2 * z ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Witness 1
    intro X1 θ1 v1
    have hσ : ∀ j α, ContDiffAt ℝ 2 (id : ℝ → ℝ) (preActCLM X1 j α θ1) :=
      fun _ _ => contDiff_id.contDiffAt
    have hw_eq : ∀ k : Fin 2, θ1 (Sum.inr (0, k)) = θ1 (Sum.inr (1, k)) := by
      intro k; fin_cases k <;> rfl
    have hth := twin_neuron_splitting_mode_holonomy (id : ℝ → ℝ) X1 hσ
      (by decide : (0 : Fin 2) ≠ 1) hw_eq
      (by norm_num [θ1]) (by norm_num [θ1])
      (fun k => if k = 1 then 1 else 0) (stdE 0) (stdE 1)
    have hv_eq : v1 = splitModeVec (0 : Fin 2) 1 (θ1 (Sum.inl 0)) (θ1 (Sum.inl 1))
        (fun k => if k = 1 then 1 else 0) := rfl
    rw [hv_eq]
    refine ⟨hth.1, ?_⟩
    rw [hth.2]
    have hderiv_id : ∀ z : ℝ, deriv (id : ℝ → ℝ) z = 1 := fun z => by simp
    have hderiv2_id : ∀ z : ℝ, deriv (deriv (id : ℝ → ℝ)) z = 0 := fun z => by
      have : deriv (id : ℝ → ℝ) = fun _ => (1 : ℝ) := funext hderiv_id
      rw [this, deriv_const]
    have hpre0 : preActCLM X1 0 0 θ1 = 1 := by
      rw [preActCLM_apply, Fin.sum_univ_two]; simp [X1, θ1]
    have hpre1 : preActCLM X1 0 1 θ1 = 1 := by
      rw [preActCLM_apply, Fin.sum_univ_two]; simp [X1, θ1]
    have hS0 : actS id X1 θ1 (stdE 0) 0 = 1 := by
      unfold actS; rw [Fin.sum_univ_two, hpre0, hpre1]; simp [stdE]
    have hS1 : actS id X1 θ1 (stdE 1) 0 = 1 := by
      unfold actS; rw [Fin.sum_univ_two, hpre0, hpre1]; simp [stdE]
    have hG01 : featG id X1 θ1 (stdE 0) 0 1 = 0 := by
      unfold featG; rw [Fin.sum_univ_two]; simp [stdE, X1, hderiv_id]
    have hG11 : featG id X1 θ1 (stdE 1) 0 1 = 1 := by
      unfold featG; rw [Fin.sum_univ_two]; simp [stdE, X1, hderiv_id]
    have hH0 : ∀ u k k', curvH id X1 θ1 u 0 k k' = 0 := fun u k k' => by
      unfold curvH; simp
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hS0, hS1, hG01, hG11, hH0, zero_mul, sub_self, Finset.sum_const_zero, mul_zero,
      add_zero, θ1, twoLayerVec_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · -- Witness 2
    intro X2 θ2 u2 δw2 c σc
    have hd1 : ∀ z : ℝ, deriv σc z = 1 + c * z := fun z => by
      have h : HasDerivAt σc (1 + c * z) z := by
        have h1 : HasDerivAt (fun t : ℝ => t + (c / 2) * t ^ 2) (1 + (c / 2) * (2 * z ^ 1)) z :=
          (hasDerivAt_id z).add (((hasDerivAt_pow 2 z).const_mul (c / 2)))
        refine h1.congr_deriv ?_; ring
      exact h.deriv
    have hd2 : ∀ z : ℝ, deriv (deriv σc) z = c := fun z => by
      have heq : deriv σc = fun t => 1 + c * t := funext hd1
      rw [heq]
      have h : HasDerivAt (fun t : ℝ => 1 + c * t) c z := by
        simpa using ((hasDerivAt_id z).const_mul c).const_add (1 : ℝ)
      exact h.deriv
    have hpre0 : preActCLM X2 0 0 θ2 = 1 := by
      rw [preActCLM_apply, Fin.sum_univ_two]; simp [X2, θ2]
    have hpre1 : preActCLM X2 0 1 θ2 = 1 := by
      rw [preActCLM_apply, Fin.sum_univ_two]; simp [X2, θ2]
    constructor
    · rw [Fin.sum_univ_two]
      unfold featG
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hpre0, hpre1]
      simp [X2, u2, δw2, hd1]; ring
    · rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, hd2, X2, θ2, u2, δw2, twoLayerVec_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
      norm_num; ring
  · -- Witness 3
    constructor
    · intro z; simp
    · intro z
      have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      rw [h.deriv]; ring

end TheoryLab.NNSubRiemannian
