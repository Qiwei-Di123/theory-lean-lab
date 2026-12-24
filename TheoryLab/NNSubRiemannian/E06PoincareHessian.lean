import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C06MirrorHessian

/-!
# E06: Converse Poincaré Lemma on Star-Shaped Open Sets — Closing Claim 3 (C06) into a Full `iff`

Completes `FRAMEWORK.md` Claim 3 and the Poincaré-lemma gap transparently disclosed in `C06MirrorHessian.lean`:
1. **Closed 1-form Poincaré Lemma (`poincare_one_form`)**:
   On any open set `U ⊆ EuclideanSpace ℝ (Fin N)` star-shaped around `y₀ ∈ U` (`StarConvex ℝ y₀ U`),
   if `ω : Fin N → EuclideanSpace ℝ (Fin N) → ℝ` is `Cⁿ` (`n ≥ 1`) on `U` and closed
   (`∂_i ω_j = ∂_j ω_i` on `U`), then the radial line integral
   `φ(z) = ∫ t in 0..1, ∑ j, ω_j(y₀ + t(z - y₀)) (z_j - y₀_j)`
   satisfies `ContDiffOn ℝ (n + 1) φ U`, `HasGradientAt φ (ω z) z`, and `fderiv ℝ φ z = ∑ i, ω_i z • eCoord i`
   for all `z ∈ U`.
2. **Codazzi-Flat Metric Poincaré Lemma (`poincare_hessian_of_codazzi`)**:
   On any open star-shaped set `U ⊆ EuclideanSpace ℝ (Fin N)`, every symmetric `C¹` Codazzi-flat
   matrix field `g` (`g_{ab} = g_{ba}` and `∂_c g_{ab} = ∂_b g_{ac}` on `U`) is globally Hessian:
   there exists `ψ : EuclideanSpace ℝ (Fin N) → ℝ` with `ContDiffOn ℝ 3 ψ U` and
   `g z i j = ⟪e_j, D(∇ψ)(z) e_i⟫` for all `z ∈ U`.
3. **Full Claim 3 `iff` (`mirror_descent_iff_hessian_on_starConvex`, `mirror_descent_local_iff_ball`)**:
   Combines `poincare_hessian_of_codazzi` with `C06MirrorHessian`'s `horizProj_lieBracket_eq_zero_iff_codazzi`
   and `horizProj_lieBracket_eq_zero_of_hessian` (symmetry of `g = (K^{(2)})⁻¹` follows automatically
   from `ntk2_symm`!).
4. **Sharpness Counterexamples & Non-Vacuous Witness**:
   - `non_symmetric_codazzi_no_hessian`: constant non-symmetric `g = [[0,1],[0,0]]` is Codazzi-flat
     everywhere yet admits no local `C²` Hessian potential.
   - `annulus_codazzi_pd_no_global_hessian`: on the open annulus `U = {z ∈ ℝ² | 1 < ‖z‖}`,
     `g = 2 I₂ + ∇² θ` is symmetric, strictly positive definite (`vᵀ g v ≥ ‖v‖²`), and Codazzi-flat
     everywhere on `U`, yet admits NO global `C³` potential `ψ` on `U` (winding obstruction `2π ≠ 0`).
   - `quad_mirror_potential_witness`: nonlinear strictly convex metric `g(z) = diag(1 + 3z₀², 1 + 3z₁²)`
     on `ℝ²` satisfying all hypotheses and matching `∇²((z₀² + z₁²)/2 + (z₀⁴ + z₁⁴)/4)`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-- Coordinate projection as a continuous linear functional on `EuclideanSpace ℝ (Fin N)`. -/
private def eCoord {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma eCoord_apply {N : ℕ} (i : Fin N) (z : EuclideanSpace ℝ (Fin N)) :
    eCoord i z = z i := rfl

private lemma eCoord_stdE {N : ℕ} (i j : Fin N) :
    eCoord i (stdE j) = if i = j then (1 : ℝ) else 0 := by
  simp [eCoord_apply, stdE]

private lemma contDiffOn_finset_sum' {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {s : Set E} (t : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ t, ContDiffOn ℝ n (f i) s) :
    ContDiffOn ℝ n (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contDiffOn_const
  | @insert a t ha ih =>
      have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_of_hasFDerivAt_coords {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {c : Fin N → ℝ} {z : EuclideanSpace ℝ (Fin N)}
    (h : HasFDerivAt f (∑ i : Fin N, c i • eCoord i) z) :
    HasGradientAt f (WithLp.toLp 2 c) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    eCoord_apply, mul_comm]

private lemma euclid_ext_of_stdE {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, v i • stdE i = v := sum_smul_stdE v

/-- Radial line-integral primitive for a 1-form `ω` centered at `y₀`:
`φ(z) = ∫ t in 0..1, ∑ j, ω_j(y₀ + t(z - y₀)) (z_j - y₀_j)`. -/
noncomputable def radialPotential {N : ℕ}
    (y₀ : EuclideanSpace ℝ (Fin N))
    (ω : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ j : Fin N, ω j (y₀ + t • (z - y₀)) * (z j - y₀ j)

private lemma continuousOn_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X × Y → Z} {A : Set X} {B : Set Y} {x : X} (hx : x ∈ A)
    (hg : ContinuousOn g (A ×ˢ B)) : ContinuousOn (fun y => g (x, y)) B :=
  hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx, hy⟩

private lemma intervalIntegrable_of_continuousOn_Icc {F : Type*}
    [NormedAddCommGroup F] {f : ℝ → F} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private lemma aestronglyMeasurable_of_continuousOn_Icc {F : Type*}
    [NormedAddCommGroup F] {f : ℝ → F} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (intervalIntegrable_of_continuousOn_Icc hf).1.aestronglyMeasurable

set_option maxHeartbeats 800000 in
/-- **E06 Step 1 — Poincaré Lemma for Closed `Cⁿ` 1-Forms on Star-Shaped Open Sets**:
If `U ⊆ ℝ^N` is open and star-shaped around `y₀ ∈ U`, and `ω` is `Cⁿ` (`n ≥ 1`) and closed
(`∂_i ω_j = ∂_j ω_i`) on `U`, then `φ = radialPotential y₀ ω` is `C^{n+1}` on `U` and satisfies
`fderiv ℝ φ z = ∑ i, ω_i z • eCoord i` and `gradient φ z = WithLp.toLp 2 (ω · z)` on `U`. -/
theorem poincare_one_form {N n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin N))} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hstar : StarConvex ℝ y₀ U)
    {ω : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hω : ∀ j : Fin N, ContDiffOn ℝ (n : WithTop ℕ∞) (ω j) U)
    (hclosed : ∀ z ∈ U, ∀ i j : Fin N,
      fderiv ℝ (ω j) z (stdE i) = fderiv ℝ (ω i) z (stdE j)) :
    let φ := radialPotential y₀ ω
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ U ∧
    (∀ z ∈ U, fderiv ℝ φ z = ∑ i : Fin N, ω i z • eCoord i) ∧
    (∀ z ∈ U, ∀ i : Fin N, fderiv ℝ φ z (stdE i) = ω i z) ∧
    (∀ z ∈ U, HasGradientAt φ (WithLp.toLp 2 fun i => ω i z) z) := by
  intro φ
  have h1le : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hω_c1 : ∀ j : Fin N, ContDiffOn ℝ 1 (ω j) U := fun j => (hω j).of_le h1le
  have hω_diff : ∀ j : Fin N, ∀ x ∈ U, DifferentiableAt ℝ (ω j) x := by
    intro j x hx
    exact ((hω_c1 j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hω_cont : ∀ j : Fin N, ContinuousOn (ω j) U := fun j => (hω_c1 j).continuousOn
  have hω_fd_cont : ∀ j : Fin N, ContinuousOn (fderiv ℝ (ω j)) U := fun j =>
    (hω_c1 j).continuousOn_fderiv_of_isOpen hU le_rfl
  let γ : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) :=
    fun p => y₀ + p.2 • (p.1 - y₀)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  let F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
    fun x t => ∑ j : Fin N, ω j (γ (x, t)) * (x j - y₀ j)
  have hhasF : ∀ z ∈ U, HasFDerivAt φ (∑ i : Fin N, ω i z • eCoord i) z := by
    intro z hz
    have hsub : ({z} : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' U := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have hx' : x = z := hx
      rw [hx']
      change y₀ + t • (z - y₀) ∈ U
      have hmem := hstar hz (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
      have heq : (1 - t) • y₀ + t • z = y₀ + t • (z - y₀) := by module
      rwa [heq] at hmem
    rcases generalized_tube_lemma isCompact_singleton isCompact_Icc (hU.preimage hγ_cont) hsub with
      ⟨u', v', hu'_open, _, hzu', hIv', huv'⟩
    let u : Set (EuclideanSpace ℝ (Fin N)) := u' ∩ U
    have hu_open : IsOpen u := hu'_open.inter hU
    have hzu : z ∈ u := ⟨hzu' rfl, hz⟩
    have hmaps : Set.MapsTo γ (u ×ˢ Set.uIcc (0 : ℝ) 1) U := by
      intro p hp
      have ht : p.2 ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp.2
      exact huv' ⟨hp.1.1, hIv' ht⟩
    rcases Metric.isOpen_iff.mp hu_open z hzu with ⟨εF, hεF, hballF⟩
    let δF : ℝ := εF / 2
    have hδF : 0 < δF := half_pos hεF
    have hcbF_sub : ∀ x ∈ Metric.closedBall z δF, x ∈ u := fun x hx =>
      hballF (lt_of_le_of_lt hx (half_lt_self hεF))
    have hcbF_map : ∀ p ∈ Metric.closedBall z δF ×ˢ Set.Icc (0 : ℝ) 1, γ p ∈ U := by
      intro p hp
      have ht : p.2 ∈ Set.uIcc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp.2
      exact hmaps ⟨hcbF_sub p.1 hp.1, ht⟩
    let F' : EuclideanSpace ℝ (Fin N) → ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
      fun x t => ∑ j : Fin N,
        (ω j (γ (x, t)) • eCoord j + (x j - y₀ j) • (t • fderiv ℝ (ω j) (γ (x, t))))
    have hF_cont_cb : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ => F p.1 p.2)
        (Metric.closedBall z δF ×ˢ Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_finset_sum Finset.univ fun j _ => ?_
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ => ω j (γ p))
          (Metric.closedBall z δF ×ˢ Set.Icc (0 : ℝ) 1) :=
        (hω_cont j).comp hγ_cont.continuousOn hcbF_map
      have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ => eCoord j p.1 - y₀ j) :=
        ((eCoord j).continuous.comp continuous_fst).sub continuous_const
      exact h1.mul h2.continuousOn
    have hF'_cont_cb : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ => F' p.1 p.2)
        (Metric.closedBall z δF ×ˢ Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_finset_sum Finset.univ fun j _ => ?_
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ => ω j (γ p))
          (Metric.closedBall z δF ×ˢ Set.Icc (0 : ℝ) 1) :=
        (hω_cont j).comp hγ_cont.continuousOn hcbF_map
      have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ => fderiv ℝ (ω j) (γ p))
          (Metric.closedBall z δF ×ˢ Set.Icc (0 : ℝ) 1) :=
        (hω_fd_cont j).comp hγ_cont.continuousOn hcbF_map
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ => eCoord j p.1 - y₀ j) :=
        ((eCoord j).continuous.comp continuous_fst).sub continuous_const
      exact (h1.smul continuousOn_const).add (hc.continuousOn.smul (continuous_snd.continuousOn.smul h2))
    rcases ((isCompact_closedBall z δF).prod isCompact_Icc).exists_bound_of_continuousOn
        hF'_cont_cb with ⟨BF, hBF⟩
    have hF_meas_nhds : ∀ᶠ x in nhds z,
        MeasureTheory.AEStronglyMeasurable (F x)
          (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      filter_upwards [Metric.ball_mem_nhds z hδF] with x hx
      exact aestronglyMeasurable_of_continuousOn_Icc
        (continuousOn_slice (g := fun p : EuclideanSpace ℝ (Fin N) × ℝ => F p.1 p.2)
          (Metric.ball_subset_closedBall hx) hF_cont_cb)
    have hF_int_z : IntervalIntegrable (F z) MeasureTheory.volume 0 1 :=
      intervalIntegrable_of_continuousOn_Icc
        (continuousOn_slice (g := fun p : EuclideanSpace ℝ (Fin N) × ℝ => F p.1 p.2)
          (Metric.mem_closedBall_self hδF.le) hF_cont_cb)
    have hF'_meas_z : MeasureTheory.AEStronglyMeasurable (F' z)
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      aestronglyMeasurable_of_continuousOn_Icc
        (continuousOn_slice (g := fun p : EuclideanSpace ℝ (Fin N) × ℝ => F' p.1 p.2)
          (Metric.mem_closedBall_self hδF.le) hF'_cont_cb)
    have hF_fderiv : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        ∀ x ∈ Metric.ball z δF, HasFDerivAt (fun y => F y t) (F' x t) x := by
      refine Filter.Eventually.of_forall fun t ht x hx => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)
      have hmemU : γ (x, t) ∈ U := hcbF_map (x, t) ⟨Metric.ball_subset_closedBall hx, ht'⟩
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hγ_x : HasFDerivAt (fun y => γ (y, t)) (t • ContinuousLinearMap.id ℝ _) x :=
        ((hasFDerivAt_id x).sub_const y₀).const_smul t |>.const_add y₀
      have hω_x : HasFDerivAt (fun y => ω j (γ (y, t))) (t • fderiv ℝ (ω j) (γ (x, t))) x := by
        have hc := (hω_diff j _ hmemU).hasFDerivAt.comp x hγ_x
        convert hc using 1
        ext v; simp
      have hcoord_x : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => y j - y₀ j) (eCoord j) x :=
        (eCoord j).hasFDerivAt.sub_const (y₀ j)
      exact hω_x.mul hcoord_x
    have hfd_int := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := (1 : ℝ))
      (F := F) (F' := F') (bound := fun _ => BF)
      hδF
      hF_meas_nhds hF_int_z hF'_meas_z
      (Filter.Eventually.of_forall fun t ht x hx => by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
          Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)
        exact hBF (x, t) ⟨Metric.ball_subset_closedBall hx, ht'⟩)
      intervalIntegrable_const
      hF_fderiv
    set L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      ∫ t in (0 : ℝ)..1, F' z t
    have hL_eval : ∀ i : Fin N, L (stdE i) = ω i z := by
      intro i
      have hline : HasDerivAt (fun s : ℝ => z + s • stdE i) (stdE i) 0 := by
        simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (stdE i)).const_add z
      have hL_d : HasDerivAt (fun s : ℝ => φ (z + s • stdE i)) (L (stdE i)) 0 := by
        have hfd0 : HasFDerivAt φ L (z + (0 : ℝ) • stdE i) := by
          simpa only [zero_smul, add_zero] using hfd_int
        exact hfd0.comp_hasDerivAt 0 hline
      have hpre_open : IsOpen ((fun s : ℝ => z + s • stdE i) ⁻¹' u) :=
        hu_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have h0mem : (0 : ℝ) ∈ (fun s : ℝ => z + s • stdE i) ⁻¹' u := by
        simpa using hzu
      rcases Metric.isOpen_iff.mp hpre_open 0 h0mem with ⟨ε, hε, hball_sub⟩
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := half_pos hε
      have hcb_sub : ∀ s ∈ Metric.closedBall (0 : ℝ) δ, z + s • stdE i ∈ u := by
        intro s hs
        apply hball_sub
        exact lt_of_le_of_lt hs (half_lt_self hε)
      let G : ℝ → ℝ → ℝ := fun s t => F (z + s • stdE i) t
      let G' : ℝ → ℝ → ℝ := fun s t =>
        ω i (γ (z + s • stdE i, t)) +
          t * ∑ j : Fin N, fderiv ℝ (ω j) (γ (z + s • stdE i, t)) (stdE i) *
            ((z + s • stdE i) j - y₀ j)
      have hG_map : ∀ p ∈ Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1,
          γ (z + p.1 • stdE i, p.2) ∈ U := by
        intro p hp
        have ht : p.2 ∈ Set.uIcc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hp.2
        exact hmaps ⟨hcb_sub p.1 hp.1, ht⟩
      have hpath_cont : Continuous (fun p : ℝ × ℝ => γ (z + p.1 • stdE i, p.2)) :=
        hγ_cont.comp ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
          continuous_snd)
      have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
          (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine continuousOn_finset_sum Finset.univ fun j _ => ?_
        have h1 : ContinuousOn (fun p : ℝ × ℝ => ω j (γ (z + p.1 • stdE i, p.2)))
            (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) :=
          (hω_cont j).comp hpath_cont.continuousOn hG_map
        have h2 : Continuous (fun p : ℝ × ℝ => (z + p.1 • stdE i) j - y₀ j) :=
          ((eCoord j).continuous.comp
            (continuous_const.add (continuous_fst.smul continuous_const))).sub continuous_const
        exact h1.mul h2.continuousOn
      have hG'_cont : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2)
          (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hA : ContinuousOn (fun p : ℝ × ℝ => ω i (γ (z + p.1 • stdE i, p.2)))
            (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) :=
          (hω_cont i).comp hpath_cont.continuousOn hG_map
        have hS : ContinuousOn (fun p : ℝ × ℝ =>
            ∑ j : Fin N, fderiv ℝ (ω j) (γ (z + p.1 • stdE i, p.2)) (stdE i) *
              ((z + p.1 • stdE i) j - y₀ j))
            (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) := by
          refine continuousOn_finset_sum Finset.univ fun j _ => ?_
          have h1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (ω j) (γ (z + p.1 • stdE i, p.2)))
              (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) :=
            (hω_fd_cont j).comp hpath_cont.continuousOn hG_map
          have h2 : ContinuousOn (fun p : ℝ × ℝ =>
              fderiv ℝ (ω j) (γ (z + p.1 • stdE i, p.2)) (stdE i))
              (Metric.closedBall (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) 1) :=
            (ContinuousLinearMap.apply ℝ ℝ (stdE i)).continuous.comp_continuousOn h1
          have h3 : Continuous (fun p : ℝ × ℝ => (z + p.1 • stdE i) j - y₀ j) :=
            ((eCoord j).continuous.comp
              (continuous_const.add (continuous_fst.smul continuous_const))).sub continuous_const
          exact h2.mul h3.continuousOn
        exact hA.add (continuous_snd.continuousOn.mul hS)
      rcases ((isCompact_closedBall (0 : ℝ) δ).prod isCompact_Icc).exists_bound_of_continuousOn
          hG'_cont with ⟨B, hB⟩
      have hG_diff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ s ∈ Metric.ball (0 : ℝ) δ,
          HasDerivAt (fun r => G r t) (G' s t) s := by
        intro t ht s hs
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
        have hs' : s ∈ Metric.closedBall (0 : ℝ) δ := Metric.ball_subset_closedBall hs
        have hmemU : γ (z + s • stdE i, t) ∈ U := hG_map (s, t) ⟨hs', ht'⟩
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
            HasDerivAt (fun r : ℝ => ω j (γ (z + r • stdE i, t)) * ((z + r • stdE i) j - y₀ j))
              (t * fderiv ℝ (ω j) (γ (z + s • stdE i, t)) (stdE i) *
                  ((z + s • stdE i) j - y₀ j) +
                ω j (γ (z + s • stdE i, t)) * (if j = i then (1 : ℝ) else 0)) s := by
          intro j _
          have hline_s : HasDerivAt (fun r : ℝ => z + r • stdE i) (stdE i) s := by
            simpa only [one_smul] using ((hasDerivAt_id s).smul_const (stdE i)).const_add z
          have hγ_s : HasDerivAt (fun r : ℝ => γ (z + r • stdE i, t)) (t • stdE i) s := by
            simpa only [γ] using ((hline_s.sub_const y₀).const_smul t).const_add y₀
          have hω_s : HasDerivAt (fun r : ℝ => ω j (γ (z + r • stdE i, t)))
              (t * fderiv ℝ (ω j) (γ (z + s • stdE i, t)) (stdE i)) s := by
            have hc := (hω_diff j _ hmemU).hasFDerivAt.comp_hasDerivAt s hγ_s
            simpa only [map_smul, smul_eq_mul] using hc
          have hcoord_s : HasDerivAt (fun r : ℝ => (z + r • stdE i) j - y₀ j)
              (if j = i then (1 : ℝ) else 0) s := by
            have hc := ((eCoord j).hasFDerivAt.comp_hasDerivAt s hline_s).sub_const (y₀ j)
            simpa only [eCoord_apply, eCoord_stdE] using hc
          exact hω_s.mul hcoord_s
        refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
        rw [Finset.sum_add_distrib]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp only [G']
        rw [Finset.mul_sum]
        have hswap : ∑ j : Fin N, t * fderiv ℝ (ω j) (γ (z + s • stdE i, t)) (stdE i) *
              ((z + s • stdE i) j - y₀ j) =
            ∑ j : Fin N, t * (fderiv ℝ (ω j) (γ (z + s • stdE i, t)) (stdE i) *
              ((z + s • stdE i) j - y₀ j)) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hswap, add_comm]
      have hG_meas : ∀ᶠ s in nhds (0 : ℝ),
          MeasureTheory.AEStronglyMeasurable (G s)
            (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
        exact aestronglyMeasurable_of_continuousOn_Icc
          (continuousOn_slice (g := fun p : ℝ × ℝ => G p.1 p.2)
            (Metric.ball_subset_closedBall hs) hG_cont)
      have hG_int0 : IntervalIntegrable (G 0) MeasureTheory.volume 0 1 :=
        intervalIntegrable_of_continuousOn_Icc
          (continuousOn_slice (g := fun p : ℝ × ℝ => G p.1 p.2)
            (Metric.mem_closedBall_self hδ.le) hG_cont)
      have hG'_icc0 : ContinuousOn (G' 0) (Set.Icc (0 : ℝ) 1) :=
        continuousOn_slice (g := fun p : ℝ × ℝ => G' p.1 p.2)
          (Metric.mem_closedBall_self hδ.le) hG'_cont
      have hG'_int0 : ContinuousOn (G' 0) (Set.uIcc (0 : ℝ) 1) := by
        rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hG'_meas0 : MeasureTheory.AEStronglyMeasurable (G' 0)
          (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
        aestronglyMeasurable_of_continuousOn_Icc hG'_icc0
      have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := (1 : ℝ))
        (F := G) (F' := G') (bound := fun _ => B)
        hδ
        hG_meas hG_int0 hG'_meas0
        (Filter.Eventually.of_forall fun t ht s hs => by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
            Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)
          exact hB (s, t) ⟨Metric.ball_subset_closedBall hs, ht'⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t ht s hs => by
          have ht_ioc : t ∈ Set.Ioc (0 : ℝ) 1 := by
            simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
          have ht_uicc : t ∈ Set.uIcc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using Set.Ioc_subset_Icc_self ht_ioc
          exact hG_diff t ht_uicc s hs)
      have huniq : L (stdE i) = ∫ t in (0 : ℝ)..1, G' 0 t := hL_d.unique hparam.2
      rw [huniq]
      have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ => r * ω i (γ (z, r))) (G' 0 t) t := by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
        have hmemU : γ (z, t) ∈ U := hmaps ⟨hzu, ht⟩
        have hγ_t : HasDerivAt (fun r : ℝ => γ (z, r)) (z - y₀) t := by
          simpa only [γ, one_smul] using ((hasDerivAt_id t).smul_const (z - y₀)).const_add y₀
        have hω_t : HasDerivAt (fun r : ℝ => ω i (γ (z, r)))
            (fderiv ℝ (ω i) (γ (z, t)) (z - y₀)) t :=
          (hω_diff i _ hmemU).hasFDerivAt.comp_hasDerivAt t hγ_t
        have hprod := (hasDerivAt_id t).mul hω_t
        refine hprod.congr_deriv ?_
        have hsum_eq : ∑ j : Fin N, fderiv ℝ (ω j) (γ (z, t)) (stdE i) * (z j - y₀ j) =
            fderiv ℝ (ω i) (γ (z, t)) (z - y₀) := by
          calc ∑ j : Fin N, fderiv ℝ (ω j) (γ (z, t)) (stdE i) * (z j - y₀ j)
              = ∑ j : Fin N, (z - y₀) j * fderiv ℝ (ω i) (γ (z, t)) (stdE j) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hclosed _ hmemU i j]
                  change fderiv ℝ (ω i) (γ (z, t)) (stdE j) * (z j - y₀ j) =
                    (z j - y₀ j) * fderiv ℝ (ω i) (γ (z, t)) (stdE j)
                  ring
            _ = fderiv ℝ (ω i) (γ (z, t)) (∑ j : Fin N, (z - y₀) j • stdE j) := by
                  rw [map_sum]
                  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
            _ = fderiv ℝ (ω i) (γ (z, t)) (z - y₀) := by rw [euclid_ext_of_stdE]
        dsimp only [G']
        simp only [zero_smul, add_zero, id_eq, one_mul]
        rw [hsum_eq, add_comm]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hG'_int0.intervalIntegrable]
      simp [γ]
    have hLeq : L = ∑ i : Fin N, ω i z • eCoord i := by
      ext v
      rw [← euclid_ext_of_stdE v, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL_eval i]
      simp [eCoord_stdE]
    rwa [← hLeq]
  have hfderiv : ∀ z ∈ U, fderiv ℝ φ z = ∑ i : Fin N, ω i z • eCoord i :=
    fun z hz => (hhasF z hz).fderiv
  have hdiffOn : DifferentiableOn ℝ φ U :=
    fun z hz => (hhasF z hz).differentiableAt.differentiableWithinAt
  have hfd_cn : ContDiffOn ℝ (n : WithTop ℕ∞) (fderiv ℝ φ) U := by
    have hsum_cn : ContDiffOn ℝ (n : WithTop ℕ∞)
        (fun z => ∑ i : Fin N, ω i z • eCoord i) U :=
      contDiffOn_finset_sum' Finset.univ fun i _ => (hω i).smul contDiffOn_const
    exact hsum_cn.congr fun z hz => hfderiv z hz
  have hφ_cn1 : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ U := by
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [hsucc, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hdiffOn, by simp, hfd_cn⟩
  refine ⟨hφ_cn1, hfderiv, ?_, ?_⟩
  · intro z hz i
    rw [hfderiv z hz]
    simp [eCoord_stdE]
  · intro z hz
    exact hasGradientAt_of_hasFDerivAt_coords (hhasF z hz)

/-- **E06 Step 2 — Converse Poincaré Lemma for Symmetric Codazzi-Flat Metrics**:
On any open set `U ⊆ EuclideanSpace ℝ (Fin N)` star-shaped around `y₀ ∈ U`, every symmetric `C¹`
Codazzi-flat matrix field `g` admits a `C³` scalar potential `ψ` on `U` with `g = ∇² ψ` on `U`. -/
theorem poincare_hessian_of_codazzi {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hstar : StarConvex ℝ y₀ U)
    {g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hg_c1 : ∀ a b : Fin N, ContDiffOn ℝ 1 (fun z => g z a b) U)
    (hg_symm : ∀ z ∈ U, ∀ a b : Fin N, g z a b = g z b a)
    (hg_cod : ∀ z ∈ U, ∀ a b c : Fin N,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) :
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 3 ψ U ∧
      ∀ z ∈ U, ∀ i j : Fin N,
        g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  let φ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun a => radialPotential y₀ (fun b z => g z a b)
  have hφ : ∀ a : Fin N,
      ContDiffOn ℝ 2 (φ a) U ∧
      (∀ z ∈ U, fderiv ℝ (φ a) z = ∑ b : Fin N, g z a b • eCoord b) ∧
      (∀ z ∈ U, ∀ b : Fin N, fderiv ℝ (φ a) z (stdE b) = g z a b) ∧
      (∀ z ∈ U, HasGradientAt (φ a) (WithLp.toLp 2 fun b => g z a b) z) := by
    intro a
    have h := poincare_one_form (n := 1) le_rfl hU hstar (ω := fun b z => g z a b)
      (fun b => hg_c1 a b) (fun z hz c b => hg_cod z hz a b c)
    simpa only [show ((1 + 1 : ℕ) : WithTop ℕ∞) = 2 by norm_num] using h
  have hφ_closed : ∀ z ∈ U, ∀ i j : Fin N,
      fderiv ℝ (φ j) z (stdE i) = fderiv ℝ (φ i) z (stdE j) := by
    intro z hz i j
    rw [(hφ j).2.2.1 z hz i, (hφ i).2.2.1 z hz j]
    exact hg_symm z hz j i
  have hψ := poincare_one_form (n := 2) (by norm_num) hU hstar (ω := φ)
    (fun a => (hφ a).1) hφ_closed
  let ψ := radialPotential y₀ φ
  refine ⟨ψ, by simpa only [show ((2 + 1 : ℕ) : WithTop ℕ∞) = 3 by norm_num] using hψ.1, ?_⟩
  intro z hz i j
  have hgrad_ev : gradient ψ =ᶠ[nhds z] (fun x => ∑ a : Fin N, φ a x • stdE a) := by
    filter_upwards [hU.mem_nhds hz] with x hx
    rw [(hψ.2.2.2 x hx).gradient]
    exact (euclid_ext_of_stdE (WithLp.toLp 2 fun a => φ a x)).symm
  have hfd_sum : HasFDerivAt (fun x => ∑ a : Fin N, φ a x • stdE a)
      (∑ a : Fin N, (fderiv ℝ (φ a) z).smulRight (stdE a)) z := by
    refine HasFDerivAt.fun_sum fun a _ => ?_
    have hda : DifferentiableAt ℝ (φ a) z :=
      ((hφ a).1.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    exact hda.hasFDerivAt.smul_const (stdE a)
  rw [hgrad_ev.fderiv_eq, hfd_sum.fderiv, ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, inner_sum, inner_smul_right]
  have hinner : ∀ a : Fin N, inner ℝ (stdE j) (stdE a) = if a = j then (1 : ℝ) else 0 := by
    intro a; rw [inner_stdE_left]; simp [stdE, eq_comm]
  simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [(hφ j).2.2.1 z hz i, hg_symm z hz j i]

/-- **E06 Step 3 — Full Claim 3 `iff` on Star-Shaped Open Sets**:
On a closed, invertible region over an open star-shaped set `U = Φ '' W`, horizontal Lie brackets
vanish identically on `W` if and only if `g = (K^{(2)})⁻¹` is the Hessian `∇² ψ` of a global `C³`
mirror-descent potential `ψ` on `U`. Symmetry of `g` is derived automatically from `ntk2_symm`. -/
theorem mirror_descent_iff_hessian_on_starConvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)}
    {W : Set E} {U : Set (EuclideanSpace ℝ (Fin N))} {y₀ : EuclideanSpace ℝ (Fin N)}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hW : IsOpen W) (hU : IsOpen U) (hstar : StarConvex ℝ y₀ U)
    (hmaps : ∀ x ∈ W, Φ x ∈ U)
    (hsurj : ∀ z ∈ U, ∃ x ∈ W, Φ x = z)
    (hΦ : ∀ x ∈ W, ContDiffAt ℝ 2 Φ x)
    (hK_diff : ∀ z ∈ U, ∀ r s : Fin N, DifferentiableAt ℝ (fun y => K y r s) z)
    (hg_c1 : ∀ a b : Fin N, ContDiffOn ℝ 1 (fun z => g z a b) U)
    (hclosed : ∀ x ∈ W, ∀ r s : Fin N, ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ z ∈ U, g z * K z = 1)
    (hKg : ∀ z ∈ U, K z * g z = 1) :
    (∀ x ∈ W, ∀ j k : Fin N,
      horizProj Φ x (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) x) = 0) ↔
    (∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 3 ψ U ∧
      ∀ z ∈ U, ∀ i j : Fin N,
        g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))) := by
  have hg_diff : ∀ z ∈ U, ∀ r s : Fin N, DifferentiableAt ℝ (fun y => g y r s) z :=
    fun z hz r s => ((hg_c1 r s).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  constructor
  · intro hzero
    have hg_symm : ∀ z ∈ U, ∀ a b : Fin N, g z a b = g z b a := by
      intro z hz
      rcases hsurj z hz with ⟨x, hx, rfl⟩
      have hK_symm : (K (Φ x))ᵀ = K (Φ x) := by
        ext r s
        change K (Φ x) s r = K (Φ x) r s
        rw [← hclosed x hx s r, ← hclosed x hx r s]
        exact ntk2_symm Φ x (stdE s) (stdE r)
      have hgt : (g (Φ x))ᵀ = g (Φ x) := calc
        (g (Φ x))ᵀ = (g (Φ x))ᵀ * (K (Φ x) * g (Φ x)) := by rw [hKg _ hz, Matrix.mul_one]
        _ = ((g (Φ x))ᵀ * (K (Φ x))ᵀ) * g (Φ x) := by rw [hK_symm, Matrix.mul_assoc]
        _ = (K (Φ x) * g (Φ x))ᵀ * g (Φ x) := by rw [Matrix.transpose_mul]
        _ = g (Φ x) := by rw [hKg _ hz, Matrix.transpose_one, Matrix.one_mul]
      intro a b
      exact (congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M a b) hgt).symm
    have hg_cod : ∀ z ∈ U, ∀ a b c : Fin N,
        fderiv ℝ (fun y => g y a b) z (stdE c) = fderiv ℝ (fun y => g y a c) z (stdE b) := by
      intro z hz
      rcases hsurj z hz with ⟨x, hx, rfl⟩
      have hcl_ev : ∀ᶠ x' in nhds x, ∀ r s : Fin N,
          ntk2 Φ x' (stdE r) (stdE s) = K (Φ x') r s := by
        filter_upwards [hW.mem_nhds hx] with x' hx' using hclosed x' hx'
      have hgK_ev : ∀ᶠ y in nhds (Φ x), g y * K y = 1 := by
        filter_upwards [hU.mem_nhds hz] with y hy using hgK y hy
      exact (horizProj_lieBracket_eq_zero_iff_codazzi (hΦ x hx) (hK_diff _ hz) (hg_diff _ hz)
        hcl_ev hgK_ev (hKg _ hz)).mp (hzero x hx)
    exact poincare_hessian_of_codazzi hU hstar hg_c1 hg_symm hg_cod
  · rintro ⟨ψ, hψ, hg_hess⟩ x hx
    have hzx : Φ x ∈ U := hmaps x hx
    have hcl_ev : ∀ᶠ x' in nhds x, ∀ r s : Fin N,
        ntk2 Φ x' (stdE r) (stdE s) = K (Φ x') r s := by
      filter_upwards [hW.mem_nhds hx] with x' hx' using hclosed x' hx'
    have hgK_ev : ∀ᶠ y in nhds (Φ x), g y * K y = 1 := by
      filter_upwards [hU.mem_nhds hzx] with y hy using hgK y hy
    have hhess_ev : ∀ᶠ y in nhds (Φ x), ∀ i j : Fin N,
        g y i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) y (stdE i)) := by
      filter_upwards [hU.mem_nhds hzx] with y hy using hg_hess y hy
    exact horizProj_lieBracket_eq_zero_of_hessian (hΦ x hx) (hK_diff _ hzx) (hg_diff _ hzx)
      hcl_ev hgK_ev (hKg _ hzx) (hψ.contDiffAt (hU.mem_nhds hzx)) hhess_ev

/-- Local open-ball corollary of `mirror_descent_iff_hessian_on_starConvex`. -/
theorem mirror_descent_local_iff_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)}
    {W : Set E} {y₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hW : IsOpen W)
    (hmaps : ∀ x ∈ W, Φ x ∈ Metric.ball y₀ r)
    (hsurj : ∀ z ∈ Metric.ball y₀ r, ∃ x ∈ W, Φ x = z)
    (hΦ : ∀ x ∈ W, ContDiffAt ℝ 2 Φ x)
    (hK_diff : ∀ z ∈ Metric.ball y₀ r, ∀ a b : Fin N, DifferentiableAt ℝ (fun y => K y a b) z)
    (hg_c1 : ∀ a b : Fin N, ContDiffOn ℝ 1 (fun z => g z a b) (Metric.ball y₀ r))
    (hclosed : ∀ x ∈ W, ∀ a b : Fin N, ntk2 Φ x (stdE a) (stdE b) = K (Φ x) a b)
    (hgK : ∀ z ∈ Metric.ball y₀ r, g z * K z = 1)
    (hKg : ∀ z ∈ Metric.ball y₀ r, K z * g z = 1) :
    (∀ x ∈ W, ∀ j k : Fin N,
      horizProj Φ x (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) x) = 0) ↔
    (∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 3 ψ (Metric.ball y₀ r) ∧
      ∀ z ∈ Metric.ball y₀ r, ∀ i j : Fin N,
        g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))) :=
  mirror_descent_iff_hessian_on_starConvex hW Metric.isOpen_ball
    ((convex_ball y₀ r).starConvex (Metric.mem_ball_self hr))
    hmaps hsurj hΦ hK_diff hg_c1 hclosed hgK hKg

/-- **Necessity of Symmetry (`g = gᵀ`)**:
The constant non-symmetric matrix `g(z) = [[0, 1], [0, 0]]` satisfies Codazzi flatness everywhere
on `ℝ²`, yet admits no local `C²` Hessian potential around `0`. -/
theorem non_symmetric_codazzi_no_hessian :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => ![![0, 1], ![0, 0]]
    (∀ z a b c,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) ∧
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 2 ψ 0 ∧
        ∀ᶠ z in nhds (0 : EuclideanSpace ℝ (Fin 2)), ∀ i j : Fin 2,
          g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  intro g
  refine ⟨fun z a b c => by simp [g], ?_⟩
  rintro ⟨ψ, hψ, heq⟩
  have h01 := heq.self_of_nhds 0 1
  have h10 := heq.self_of_nhds 1 0
  have hsym : inner ℝ (stdE 1) (fderiv ℝ (gradient ψ) 0 (stdE 0)) =
      inner ℝ (stdE 0) (fderiv ℝ (gradient ψ) 0 (stdE 1)) :=
    inner_fderiv_gradient_symm hψ (stdE 0) (stdE 1)
  rw [← h01, ← h10] at hsym
  simp [g] at hsym

set_option maxHeartbeats 800000 in
/-- **Necessity of Star-Shaped / Simply-Connected Domain (Strictly Positive-Definite Annulus Counterexample)**:
On the open annulus `U = {z ∈ ℝ² | 1 < ‖z‖}`, the smooth metric `g(x, y) = 2 I₂ + ∇² θ(x, y)` is:
1. Symmetric (`g_{ab} = g_{ba}` on `U`);
2. Strictly positive definite (`vᵀ g(z) v ≥ ‖v‖²` on `U`);
3. Codazzi-flat (`∂_c g_{ab} = ∂_b g_{ac}` everywhere on `U`);
4. Yet admits NO global `C³` potential `ψ` on `U` satisfying `g = ∇² ψ` (winding obstruction `2π ≠ 0`). -/
theorem annulus_codazzi_pd_no_global_hessian :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | 1 < ‖z‖}
    let r2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => z 0 ^ 2 + z 1 ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
      ![![2 + 2 * z 0 * z 1 / r2 z ^ 2, (z 1 ^ 2 - z 0 ^ 2) / r2 z ^ 2],
        ![(z 1 ^ 2 - z 0 ^ 2) / r2 z ^ 2, 2 - 2 * z 0 * z 1 / r2 z ^ 2]]
    (∀ z ∈ U, ∀ a b : Fin 2, g z a b = g z b a) ∧
    (∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖v‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * g z i j * v j) ∧
    (∀ z ∈ U, ∀ a b c : Fin 2,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) ∧
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ z ∈ U, ∀ i j : Fin 2,
          g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  intro U r2 g
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = r2 z := by
    intro z
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [r2]
  have hr2_pos : ∀ z ∈ U, 1 < r2 z := by
    intro z hz
    rw [← hnorm_sq]
    have h1 : (1 : ℝ) < ‖z‖ := hz
    nlinarith
  have hr2_ne : ∀ z ∈ U, r2 z ≠ 0 := fun z hz => ne_of_gt (by linarith [hr2_pos z hz])
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let ω : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun a z =>
    match a with
    | 0 => 2 * z 0 + (-z 1) / r2 z
    | 1 => 2 * z 1 + z 0 / r2 z
  have hr2_cd : ContDiff ℝ 2 r2 :=
    ((eCoord 0).contDiff.pow 2).add ((eCoord 1).contDiff.pow 2)
  have hω_cd : ∀ a : Fin 2, ∀ z ∈ U, ContDiffAt ℝ 2 (ω a) z := by
    intro a z hz
    have hne := hr2_ne z hz
    fin_cases a
    · exact ((contDiffAt_const.mul (eCoord 0).contDiff.contDiffAt)).add
        ((eCoord 1).contDiff.contDiffAt.neg.div hr2_cd.contDiffAt hne)
    · exact ((contDiffAt_const.mul (eCoord 1).contDiff.contDiffAt)).add
        ((eCoord 0).contDiff.contDiffAt.div hr2_cd.contDiffAt hne)
  have hω_fd : ∀ a : Fin 2, ∀ z ∈ U, ∀ b : Fin 2,
      fderiv ℝ (ω a) z (stdE b) = g z a b := by
    intro a z hz b
    have hne := hr2_ne z hz
    have hr2_fd : HasFDerivAt r2 ((2 * z 0) • eCoord 0 + (2 * z 1) • eCoord 1) z := by
      have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 0 * x 0)
          (z 0 • eCoord 0 + z 0 • eCoord 0) z :=
        (eCoord 0).hasFDerivAt.mul (eCoord 0).hasFDerivAt
      have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 1 * x 1)
          (z 1 • eCoord 1 + z 1 • eCoord 1) z :=
        (eCoord 1).hasFDerivAt.mul (eCoord 1).hasFDerivAt
      have hfun : r2 = fun x => x 0 * x 0 + x 1 * x 1 := by funext x; simp [r2, sq]
      rw [hfun]
      convert h0.add h1 using 1
      ext v; simp [eCoord_apply]; ring
    have hne' : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := hne
    fin_cases a
    · have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (r2 x)⁻¹)
          (-(r2 z ^ 2)⁻¹ • ((2 * z 0) • eCoord 0 + (2 * z 1) • eCoord 1)) z :=
        (hasDerivAt_inv hne).comp_hasFDerivAt z hr2_fd
      have hquot : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (-x 1) / r2 x)
          ((-z 1) • (-(r2 z ^ 2)⁻¹ • ((2 * z 0) • eCoord 0 + (2 * z 1) • eCoord 1)) +
            (r2 z)⁻¹ • (-(eCoord (N := 2) 1))) z :=
        ((eCoord (N := 2) 1).hasFDerivAt.neg.mul hinv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by
            change (-x 1) / r2 x = (-x 1) * (r2 x)⁻¹
            exact div_eq_mul_inv _ _)
      have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => 2 * x 0)
          ((2 : ℝ) • eCoord 0) z :=
        (eCoord 0).hasFDerivAt.const_mul 2
      have hfd0 : HasFDerivAt (ω 0) _ z :=
        (hlin.add hquot).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      change fderiv ℝ (ω 0) z (stdE b) = g z 0 b
      rw [hfd0.fderiv]
      fin_cases b <;> (simp [g, r2, eCoord_stdE]; field_simp [hne']; try ring)
    · have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (r2 x)⁻¹)
          (-(r2 z ^ 2)⁻¹ • ((2 * z 0) • eCoord 0 + (2 * z 1) • eCoord 1)) z :=
        (hasDerivAt_inv hne).comp_hasFDerivAt z hr2_fd
      have hquot : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 0 / r2 x)
          ((z 0) • (-(r2 z ^ 2)⁻¹ • ((2 * z 0) • eCoord 0 + (2 * z 1) • eCoord 1)) +
            (r2 z)⁻¹ • eCoord (N := 2) 0) z :=
        ((eCoord (N := 2) 0).hasFDerivAt.mul hinv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by
            change x 0 / r2 x = x 0 * (r2 x)⁻¹
            exact div_eq_mul_inv _ _)
      have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => 2 * x 1)
          ((2 : ℝ) • eCoord 1) z :=
        (eCoord 1).hasFDerivAt.const_mul 2
      have hfd1 : HasFDerivAt (ω 1) _ z :=
        (hlin.add hquot).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      change fderiv ℝ (ω 1) z (stdE b) = g z 1 b
      rw [hfd1.fderiv]
      fin_cases b <;> (simp [g, r2, eCoord_stdE]; field_simp [hne']; try ring)
  have hsymm : ∀ z ∈ U, ∀ a b : Fin 2, g z a b = g z b a := by
    intro z _ a b; fin_cases a <;> fin_cases b <;> rfl
  have hpd : ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖v‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * g z i j * v j := by
    intro z hz v
    have hr := hr2_pos z hz
    have hpos2 : 0 < r2 z ^ 2 := by positivity
    rw [hnorm_sq v]
    simp only [Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, r2]
    have hcs : (2 * z 0 * z 1 * (v 0 ^ 2 - v 1 ^ 2) + 2 * (z 1 ^ 2 - z 0 ^ 2) * v 0 * v 1) ^ 2 ≤
        (z 0 ^ 2 + z 1 ^ 2) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (2 * z 0 * z 1 * (2 * v 0 * v 1) - (z 1 ^ 2 - z 0 ^ 2) * (v 0 ^ 2 - v 1 ^ 2))]
    have hbound : -(z 0 ^ 2 + z 1 ^ 2) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) ≤
        2 * z 0 * z 1 * (v 0 ^ 2 - v 1 ^ 2) + 2 * (z 1 ^ 2 - z 0 ^ 2) * v 0 * v 1 := by
      have hM_nonneg : 0 ≤ (z 0 ^ 2 + z 1 ^ 2) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by positivity
      have hA_sq : (2 * z 0 * z 1 * (v 0 ^ 2 - v 1 ^ 2) + 2 * (z 1 ^ 2 - z 0 ^ 2) * v 0 * v 1) ^ 2 ≤
          ((z 0 ^ 2 + z 1 ^ 2) ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) ^ 2 := by
        dsimp [r2] at hr
        have hr_sq1 : 1 ≤ (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by nlinarith
        have hr_sq : (z 0 ^ 2 + z 1 ^ 2) ^ 2 ≤ (z 0 ^ 2 + z 1 ^ 2) ^ 4 := by
          nlinarith [hr_sq1, sq_nonneg (z 0 ^ 2 + z 1 ^ 2)]
        have hvv : 0 ≤ (v 0 ^ 2 + v 1 ^ 2) ^ 2 := sq_nonneg _
        nlinarith [hcs, hr_sq, hvv]
      by_contra hlt
      push_neg at hlt
      nlinarith [hM_nonneg, hA_sq, hlt]
    set D : ℝ := (z 0 ^ 2 + z 1 ^ 2) ^ 2
    have hD_pos : 0 < D := hpos2
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hmul :
        (v 0 * (2 + 2 * z 0 * z 1 / D) * v 0 +
          v 0 * ((z 1 ^ 2 - z 0 ^ 2) / D) * v 1 +
          (v 1 * ((z 1 ^ 2 - z 0 ^ 2) / D) * v 0 +
            v 1 * (2 - 2 * z 0 * z 1 / D) * v 1)) * D =
        2 * D * (v 0 ^ 2 + v 1 ^ 2) +
          (2 * z 0 * z 1 * (v 0 ^ 2 - v 1 ^ 2) + 2 * (z 1 ^ 2 - z 0 ^ 2) * v 0 * v 1) := by
      field_simp [hD_ne]
      ring
    have hineq : (v 0 ^ 2 + v 1 ^ 2) * D ≤
        2 * D * (v 0 ^ 2 + v 1 ^ 2) +
          (2 * z 0 * z 1 * (v 0 ^ 2 - v 1 ^ 2) + 2 * (z 1 ^ 2 - z 0 ^ 2) * v 0 * v 1) := by
      have : 0 ≤ D * (v 0 ^ 2 + v 1 ^ 2) := by positivity
      dsimp only [D]
      linarith [hbound]
    have hgoal : v 0 ^ 2 + v 1 ^ 2 ≤
        v 0 * (2 + 2 * z 0 * z 1 / D) * v 0 +
          v 0 * ((z 1 ^ 2 - z 0 ^ 2) / D) * v 1 +
          (v 1 * ((z 1 ^ 2 - z 0 ^ 2) / D) * v 0 +
            v 1 * (2 - 2 * z 0 * z 1 / D) * v 1) := by
      rw [← hmul] at hineq
      exact le_of_mul_le_mul_right hineq hD_pos
    exact hgoal
  have hcod : ∀ z ∈ U, ∀ a b c : Fin 2,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b) := by
    intro z hz a b c
    have hga_ev : ∀ p : Fin 2, (fun x => g x a p) =ᶠ[nhds z]
        (fun x => inner ℝ (stdE p) (gradient (ω a) x)) := by
      intro p
      filter_upwards [hU_open.mem_nhds hz] with x hx
      have hdx : DifferentiableAt ℝ (ω a) x := (hω_cd a x hx).differentiableAt (by norm_num)
      rw [← hω_fd a x hx p]
      have hgr := hasGradientAt_iff_hasFDerivAt.mp hdx.hasGradientAt
      have hev := congrArg (fun L => L (stdE p)) hgr.fderiv
      simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hev
    have hd_ev : ∀ p q : Fin 2,
        fderiv ℝ (fun x => g x a p) z (stdE q) =
          inner ℝ (stdE p) (fderiv ℝ (gradient (ω a)) z (stdE q)) := by
      intro p q
      rw [(hga_ev p).fderiv_eq]
      have hfd_d : DifferentiableAt ℝ (fderiv ℝ (ω a)) z :=
        ((hω_cd a z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toLinearIsometry.toContinuousLinearMap
      have hgd : DifferentiableAt ℝ (gradient (ω a)) z := T.differentiableAt.comp z hfd_d
      have hc := (innerSL ℝ (stdE p)).hasFDerivAt.comp z hgd.hasFDerivAt
      rw [show (fun x => inner ℝ (stdE p) (gradient (ω a) x)) =
        (innerSL ℝ (stdE p)) ∘ (gradient (ω a)) from rfl, hc.fderiv]
      rfl
    rw [hd_ev b c, hd_ev c b]
    exact inner_fderiv_gradient_symm (hω_cd a z hz) (stdE c) (stdE b)
  refine ⟨hsymm, hpd, hcod, ?_⟩
  rintro ⟨ψ, hψ, hgψ⟩
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z => gradient ψ z - WithLp.toLp 2 (fun a => ω a z)
  have hF_fd : ∀ z ∈ U,
      HasFDerivAt F (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) z := by
    intro z hz
    have hψ_z : ContDiffAt ℝ 3 ψ z := hψ.contDiffAt (hU_open.mem_nhds hz)
    have hfd_ψ : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
      (hψ_z.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toLinearIsometry.toContinuousLinearMap
    have hgrad_d : DifferentiableAt ℝ (gradient ψ) z := T.differentiableAt.comp z hfd_ψ
    have hω_vec_eq : (fun x => WithLp.toLp 2 (fun a => ω a x)) =
        fun x => ∑ a : Fin 2, ω a x • stdE a := by
      funext x; exact (euclid_ext_of_stdE _).symm
    have hω_vec_fd : HasFDerivAt (fun x => WithLp.toLp 2 (fun a => ω a x))
        (∑ a : Fin 2, (fderiv ℝ (ω a) z).smulRight (stdE a)) z := by
      rw [hω_vec_eq]
      exact HasFDerivAt.fun_sum fun a _ =>
        ((hω_cd a z hz).differentiableAt (by norm_num)).hasFDerivAt.smul_const (stdE a)
    have hsub := hgrad_d.hasFDerivAt.sub hω_vec_fd
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fderiv ℝ (gradient ψ) z - ∑ a : Fin 2, (fderiv ℝ (ω a) z).smulRight (stdE (N := 2) a)
    have hzero : D = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.zero_apply, ← euclid_ext_of_stdE v, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      have h0 : D (stdE i) = 0 := by
        ext k
        have hk : inner ℝ (stdE k) (D (stdE i)) = 0 := by
          dsimp only [D]
          rw [ContinuousLinearMap.sub_apply, inner_sub_right,
            ContinuousLinearMap.sum_apply, inner_sum]
          have hinner : ∀ a : Fin 2,
              inner ℝ (stdE k) (stdE a) = if a = k then (1 : ℝ) else 0 := by
            intro a; rw [inner_stdE_left]; simp [stdE, eq_comm]
          simp only [ContinuousLinearMap.smulRight_apply, inner_smul_right, hinner,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [← hgψ z hz i k, hω_fd k z hz i, hsymm z hz i k, sub_self]
        rw [inner_stdE_left] at hk
        simpa using hk
      rw [h0, smul_zero]
    exact (hsub.congr_fderiv hzero).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t => (2 * Real.cos t) • stdE 0 + (2 * Real.sin t) • stdE 1
  let γ' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t => (-2 * Real.sin t) • stdE 0 + (2 * Real.cos t) • stdE 1
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ => (2 * Real.cos s) • stdE (N := 2) 0)
        ((-2 * Real.sin t) • stdE (N := 2) 0) t := by
      have hc := (Real.hasDerivAt_cos t).const_mul 2
      refine (hc.smul_const (stdE (N := 2) 0)).congr_deriv ?_
      congr 1; ring
    have h1 : HasDerivAt (fun s : ℝ => (2 * Real.sin s) • stdE (N := 2) 1)
        ((2 * Real.cos t) • stdE (N := 2) 1) t :=
      ((Real.hasDerivAt_sin t).const_mul 2).smul_const (stdE (N := 2) 1)
    exact (h0.add h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hγ_coords : ∀ t : ℝ, γ t 0 = 2 * Real.cos t ∧ γ t 1 = 2 * Real.sin t := fun t => by
    simp [γ, stdE]
  have hγ'_coords : ∀ t : ℝ, γ' t 0 = -2 * Real.sin t ∧ γ' t 1 = 2 * Real.cos t := fun t => by
    simp [γ', stdE]
  have hγ_mem : ∀ t : ℝ, γ t ∈ U := by
    intro t
    change 1 < ‖γ t‖
    have hsq : ‖γ t‖ ^ 2 = 4 := by
      rw [hnorm_sq]; simp [r2, (hγ_coords t).1, (hγ_coords t).2]
      nlinarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (γ t)]
  have hF_const : ∀ t : ℝ, F (γ t) = F (γ 0) := by
    have hFd : ∀ t : ℝ, HasDerivAt (fun s => F (γ s)) 0 t := fun t => by
      have hc := (hF_fd (γ t) (hγ_mem t)).comp_hasDerivAt t (hγ_d t)
      simpa only [ContinuousLinearMap.zero_apply] using hc
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt)
      (fun s => (hFd s).deriv) t 0
  let c : EuclideanSpace ℝ (Fin 2) := F (γ 0)
  let M : ℝ → ℝ := fun t => ψ (γ t) - inner ℝ c (γ t) - t
  have hM_d : ∀ t : ℝ, HasDerivAt M 0 t := by
    intro t
    have hψ_d : HasDerivAt (fun s => ψ (γ s)) (inner ℝ (gradient ψ (γ t)) (γ' t)) t := by
      have hd : DifferentiableAt ℝ ψ (γ t) :=
        (hψ.contDiffAt (hU_open.mem_nhds (hγ_mem t))).differentiableAt (by norm_num)
      have hc := hd.hasFDerivAt.comp_hasDerivAt t (hγ_d t)
      have hg := hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt
      rw [hg.fderiv, InnerProductSpace.toDual_apply_apply] at hc
      exact hc
    have hc_d : HasDerivAt (fun s => inner ℝ c (γ s)) (inner ℝ c (γ' t)) t :=
      (innerSL ℝ c).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hcalc : inner ℝ (gradient ψ (γ t)) (γ' t) - inner ℝ c (γ' t) - 1 = 0 := by
      have hdecomp : gradient ψ (γ t) = c + WithLp.toLp 2 (fun a => ω a (γ t)) := by
        have hfc := hF_const t
        dsimp only [F, c] at hfc ⊢
        rw [← hfc]; abel
      rw [hdecomp, inner_add_left]
      have hω_dot : inner ℝ (WithLp.toLp 2 (fun a => ω a (γ t))) (γ' t) = 1 := by
        have hr4 : r2 (γ t) = 4 := by
          simp [r2, (hγ_coords t).1, (hγ_coords t).2]
          nlinarith [Real.sin_sq_add_cos_sq t]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, (hγ'_coords t).1, (hγ'_coords t).2]
        change -2 * Real.sin t * ω 0 (γ t) + 2 * Real.cos t * ω 1 (γ t) = 1
        simp only [ω, (hγ_coords t).1, (hγ_coords t).2, hr4]
        calc (-2 * Real.sin t) * (2 * (2 * Real.cos t) + -(2 * Real.sin t) / 4) +
              (2 * Real.cos t) * (2 * (2 * Real.sin t) + (2 * Real.cos t) / 4)
            = Real.sin t ^ 2 + Real.cos t ^ 2 := by ring
          _ = 1 := Real.sin_sq_add_cos_sq t
      rw [hω_dot]; ring
    exact ((hψ_d.sub hc_d).sub (hasDerivAt_id t)).congr_deriv hcalc
  have hMeq : M (2 * Real.pi) = M 0 :=
    is_const_of_deriv_eq_zero (fun s => (hM_d s).differentiableAt)
      (fun s => (hM_d s).deriv) (2 * Real.pi) 0
  have hγ_per : γ (2 * Real.pi) = γ 0 := by
    simp [γ, Real.cos_two_pi, Real.sin_two_pi]
  dsimp only [M] at hMeq
  rw [hγ_per] at hMeq
  linarith [Real.pi_pos]

/-- **Non-Vacuous Positive Witness**:
The nonlinear strictly convex metric `g(z) = diag(1 + 3 z₀², 1 + 3 z₁²)` on `ℝ²` is symmetric,
strictly positive definite (`vᵀ g v ≥ ‖v‖²`), `C¹`, and Codazzi-flat everywhere on `ℝ²`, and equals
the Hessian of the quartic mirror-descent potential `ψ(z) = (z₀² + z₁²)/2 + (z₀⁴ + z₁⁴)/4`. -/
theorem quad_mirror_potential_witness :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
      ![![1 + 3 * z 0 ^ 2, 0], ![0, 1 + 3 * z 1 ^ 2]]
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
      (z 0 ^ 2 + z 1 ^ 2) / 2 + (z 0 ^ 4 + z 1 ^ 4) / 4
    ContDiff ℝ 3 ψ ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), ∀ a b c : Fin 2,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 2,
      g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))) := by
  intro g ψ
  have hψ_cd : ContDiff ℝ 3 ψ :=
    ((((eCoord 0).contDiff.pow 2).add ((eCoord 1).contDiff.pow 2)).div_const 2).add
      ((((eCoord 0).contDiff.pow 4).add ((eCoord 1).contDiff.pow 4)).div_const 4)
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
      gradient ψ z = (z 0 + z 0 ^ 3) • stdE 0 + (z 1 + z 1 ^ 3) • stdE 1 := by
    intro z
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 0 ^ 2 / 2 + x 0 ^ 4 / 4)
        ((z 0 + z 0 ^ 3) • eCoord 0) z := by
      have h2 := (((eCoord (N := 2) 0).hasFDerivAt (x := z)).pow 2).const_mul ((2 : ℝ)⁻¹)
      have h4 := (((eCoord (N := 2) 0).hasFDerivAt (x := z)).pow 4).const_mul ((4 : ℝ)⁻¹)
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) => x 0 ^ 2 / 2 + x 0 ^ 4 / 4) =
          fun x => (2 : ℝ)⁻¹ * (eCoord (N := 2) 0 x ^ 2) + (4 : ℝ)⁻¹ * (eCoord (N := 2) 0 x ^ 4) := by
        funext x; simp [eCoord_apply]; ring
      rw [hfun]
      convert h2.add h4 using 1
      ext v; simp [eCoord_apply]; ring
    have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 1 ^ 2 / 2 + x 1 ^ 4 / 4)
        ((z 1 + z 1 ^ 3) • eCoord 1) z := by
      have h2 := (((eCoord (N := 2) 1).hasFDerivAt (x := z)).pow 2).const_mul ((2 : ℝ)⁻¹)
      have h4 := (((eCoord (N := 2) 1).hasFDerivAt (x := z)).pow 4).const_mul ((4 : ℝ)⁻¹)
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) => x 1 ^ 2 / 2 + x 1 ^ 4 / 4) =
          fun x => (2 : ℝ)⁻¹ * (eCoord (N := 2) 1 x ^ 2) + (4 : ℝ)⁻¹ * (eCoord (N := 2) 1 x ^ 4) := by
        funext x; simp [eCoord_apply]; ring
      rw [hfun]
      convert h2.add h4 using 1
      ext v; simp [eCoord_apply]; ring
    have hsum : HasFDerivAt ψ (∑ i : Fin 2, (z i + z i ^ 3) • eCoord i) z := by
      have hfun : ψ = fun x => (x 0 ^ 2 / 2 + x 0 ^ 4 / 4) + (x 1 ^ 2 / 2 + x 1 ^ 4 / 4) := by
        funext x; dsimp [ψ]; ring
      rw [hfun, Fin.sum_univ_two]
      exact hp0.add hp1
    rw [(hasGradientAt_of_hasFDerivAt_coords hsum).gradient]
    rw [← euclid_ext_of_stdE (WithLp.toLp 2 fun i => z i + z i ^ 3), Fin.sum_univ_two]
  have hhess : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 2,
      g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
    intro z i j
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (x 0 + x 0 ^ 3) • stdE (N := 2) 0)
        (((1 + 3 * z 0 ^ 2) • eCoord (N := 2) 0).smulRight (stdE (N := 2) 0)) z := by
      have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 0 + x 0 ^ 3)
          ((1 + 3 * z 0 ^ 2) • eCoord (N := 2) 0) z := by
        convert ((eCoord (N := 2) 0).hasFDerivAt (x := z)).add
          (((eCoord (N := 2) 0).hasFDerivAt (x := z)).pow 3) using 1
        ext v; simp [eCoord_apply]; ring
      exact hs.smul_const (stdE (N := 2) 0)
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => (x 1 + x 1 ^ 3) • stdE (N := 2) 1)
        (((1 + 3 * z 1 ^ 2) • eCoord (N := 2) 1).smulRight (stdE (N := 2) 1)) z := by
      have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 1 + x 1 ^ 3)
          ((1 + 3 * z 1 ^ 2) • eCoord (N := 2) 1) z := by
        convert ((eCoord (N := 2) 1).hasFDerivAt (x := z)).add
          (((eCoord (N := 2) 1).hasFDerivAt (x := z)).pow 3) using 1
        ext v; simp [eCoord_apply]; ring
      exact hs.smul_const (stdE (N := 2) 1)
    have hsum_fd : HasFDerivAt (gradient ψ)
        (((1 + 3 * z 0 ^ 2) • eCoord (N := 2) 0).smulRight (stdE (N := 2) 0) +
          ((1 + 3 * z 1 ^ 2) • eCoord (N := 2) 1).smulRight (stdE (N := 2) 1)) z :=
      (h0.add h1).congr_of_eventuallyEq (Filter.Eventually.of_forall hgrad)
    rw [hsum_fd.fderiv]
    have hinner : ∀ a b : Fin 2, inner ℝ (stdE a) (stdE b) = if a = b then (1 : ℝ) else 0 := by
      intro a b; rw [inner_stdE_left]; simp [stdE]
    have heval : ∀ (a b : Fin 2),
        inner ℝ (stdE b)
          ((((1 + 3 * z 0 ^ 2) • eCoord (N := 2) 0).smulRight (stdE (N := 2) 0) +
            ((1 + 3 * z 1 ^ 2) • eCoord (N := 2) 1).smulRight (stdE (N := 2) 1)) (stdE a)) =
        (1 + 3 * z 0 ^ 2) * (if (0 : Fin 2) = a then 1 else 0) * (if b = 0 then 1 else 0) +
          (1 + 3 * z 1 ^ 2) * (if (1 : Fin 2) = a then 1 else 0) * (if b = 1 then 1 else 0) := by
      intro a b
      rw [ContinuousLinearMap.add_apply, inner_add_right,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, inner_smul_right, inner_smul_right,
        eCoord_stdE, eCoord_stdE, hinner, hinner]
    rw [heval i j]
    fin_cases i <;> fin_cases j <;> simp [g]
  refine ⟨hψ_cd, ?_, hhess⟩
  intro z a b c
  have hab : (fun x => g x a b) = fun x => inner ℝ (stdE b) (fderiv ℝ (gradient ψ) x (stdE a)) :=
    funext fun x => hhess x a b
  have hac : (fun x => g x a c) = fun x => inner ℝ (stdE c) (fderiv ℝ (gradient ψ) x (stdE a)) :=
    funext fun x => hhess x a c
  rw [hab, hac]
  exact hessian_satisfies_codazzi hψ_cd.contDiffAt a b c

end TheoryLab.NNSubRiemannian
