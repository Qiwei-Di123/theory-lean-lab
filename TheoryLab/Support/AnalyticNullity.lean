import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Reusable Pure-Math Support: Analytic Zero-Set Nullity, Cone-Tonelli Saddle Exclusion &
# Real-Analytic Matrix Square Root / Inverse Square Root

Pure-mathematics helpers under `TheoryLab/Support/` (no `A/O/D/M` number consumed):

1. `analyticOnNhd_zero_set_volume_zero`:
   Every real-analytic function `f : (Fin k → ℝ) → ℝ` on an open set `Ω ⊆ Fin k → ℝ` that is
   not identically zero on any connected component of `Ω` vanishes on a Lebesgue-null subset
   `{z ∈ Ω | f z = 0}`.
2. `local_cone_tonelli_null`:
   Elementary hyperbolic/center-stable saddle exclusion (no Center-Stable Manifold Theorem needed):
   if `F : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ)` (`0 < q`) preserves the
   unstable cone `{‖Δx‖ ≤ ‖Δy‖}` and expands `‖Δy‖` by `γ > 1` on a closed product ball `V`,
   then `⋂ t, F^[t] ⁻¹' V` has exact Lebesgue measure `0` (every `x`-slice is `Subsingleton`).
3. `analyticAt_symSqrt_of_spd` & `analyticAt_symInvSqrt_of_spd`:
   Via `OpenPartialHomeomorph.hasFPowerSeriesAt_symm` applied to `X ↦ X * X` (whose derivative
   `H ↦ X₀ H + H X₀` is bijective on all matrices for every SPD `X₀`) and `Matrix.inv = det⁻¹ • adj`,
   the canonical symmetric positive-definite square root and inverse square root are real-analytic
   in a neighborhood of every SPD matrix (restricted to symmetric matrices).
-/

open scoped BigOperators Matrix
open MeasureTheory Filter Topology

namespace TheoryLab.Support.AnalyticNullity

/-! ### 1. Lebesgue Nullity of Real-Analytic Zero Sets -/

private lemma analyticOnNhd_zero_set_volume_zero_1d {a b : ℝ} {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g (Set.Ioo a b))
    (hne : ∃ x₀ ∈ Set.Ioo a b, g x₀ ≠ 0) :
    (volume : Measure ℝ) {x ∈ Set.Ioo a b | g x = 0} = 0 := by
  let Z : Set ℝ := {x ∈ Set.Ioo a b | g x = 0}
  obtain ⟨x₀, hx₀, hg₀⟩ := hne
  have hisol : ∀ x ∈ Z, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ∩ Z = {x} := by
    intro x hx
    rcases (hg x hx.1).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
    · exfalso
      exact hg₀ (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hx.1 hz hx₀)
    · rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnz
      obtain ⟨V, hV_nhds, hV_sub⟩ := hnz
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hV_nhds
      refine ⟨U, hU_open, hxU, ?_⟩
      ext y; constructor
      · rintro ⟨hyU, hyZ⟩
        by_contra hyne
        exact hV_sub ⟨hU_sub hyU, hyne⟩ hyZ.2
      · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨hxU, hx⟩
  choose U hU_open hxU hU_inter using fun (x : Z) => hisol x.1 x.2
  obtain ⟨S, hS_cnt, hS_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hZ_sub : Z ⊆ Subtype.val '' S := by
    intro x hx
    have hmem : x ∈ ⋃ s : Z, U s := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    rw [← hS_eq] at hmem
    obtain ⟨s, hsS, hxs⟩ := Set.mem_iUnion₂.mp hmem
    have hxeq : x = s.1 := Set.mem_singleton_iff.mp ((hU_inter s) ▸ ⟨hxs, hx⟩)
    exact ⟨s, hsS, hxeq.symm⟩
  exact (hS_cnt.image Subtype.val |>.mono hZ_sub).measure_zero volume

private lemma measurableSet_zero_in_open {k : ℕ} {B : Set (Fin k → ℝ)} (hB : IsOpen B)
    {f : (Fin k → ℝ) → ℝ} (hf : ContinuousOn f B) :
    MeasurableSet {z ∈ B | f z = 0} := by
  have hne_open : IsOpen {z ∈ B | f z ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzB, hfne⟩
    have hc : ContinuousAt f z := hf.continuousAt (hB.mem_nhds hzB)
    exact Filter.inter_mem (hB.mem_nhds hzB) (hc.preimage_mem_nhds (isOpen_ne.mem_nhds hfne))
  have heq : {z ∈ B | f z = 0} = B \ {z ∈ B | f z ≠ 0} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_diff, not_and, not_not]
    exact ⟨fun ⟨hB', h0⟩ => ⟨hB', fun _ => h0⟩, fun ⟨hB', h0⟩ => ⟨hB', h0 hB'⟩⟩
  rw [heq]
  exact hB.measurableSet.diff hne_open.measurableSet

private lemma analyticAt_finCons_left {k : ℕ} (y : Fin k → ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => Fin.cons (α := fun _ => ℝ) t y) x := by
  let L : ℝ →L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      Fin.cases (ContinuousLinearMap.id ℝ ℝ) (fun _ => (0 : ℝ →L[ℝ] ℝ)) i
  have h : (fun t : ℝ => Fin.cons (α := fun _ => ℝ) t y) =
      fun t => (fun i => Fin.cases (0 : ℝ) y i) + L t := by
    funext t i; refine Fin.cases ?_ ?_ i <;> simp [L]
  rw [h]
  exact analyticAt_const.add (L.analyticAt _)

private lemma analyticAt_finCons_right {k : ℕ} (x : ℝ) (y : Fin k → ℝ) :
    AnalyticAt ℝ (fun w : Fin k → ℝ => Fin.cons (α := fun _ => ℝ) x w) y := by
  let L : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      Fin.cases (0 : (Fin k → ℝ) →L[ℝ] ℝ)
        (fun j => ContinuousLinearMap.proj (R := ℝ) j) i
  have h : (fun w : Fin k → ℝ => Fin.cons (α := fun _ => ℝ) x w) =
      fun w => (fun i => Fin.cases x (fun _ => (0 : ℝ)) i) + L w := by
    funext w i; refine Fin.cases ?_ ?_ i <;> simp [L]
  rw [h]
  exact analyticAt_const.add (L.analyticAt _)

private lemma analyticOnNhd_zero_set_volume_zero_box :
    ∀ {k : ℕ} (a b : Fin k → ℝ) {f : (Fin k → ℝ) → ℝ},
      AnalyticOnNhd ℝ f (Set.univ.pi fun i => Set.Ioo (a i) (b i)) →
      (∃ z₀ ∈ Set.univ.pi (fun i => Set.Ioo (a i) (b i)), f z₀ ≠ 0) →
      (volume : Measure (Fin k → ℝ))
        {z ∈ Set.univ.pi (fun i => Set.Ioo (a i) (b i)) | f z = 0} = 0
  | 0, a, b, f, _, ⟨z₀, _, hne⟩ => by
      have hempty : {z ∈ Set.univ.pi (fun i : Fin 0 => Set.Ioo (a i) (b i)) | f z = 0} = ∅ := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h0⟩
        exact hne (by rwa [Subsingleton.elim z₀ z])
      rw [hempty, measure_empty]
  | k + 1, a, b, f, hf, ⟨z₀, hz₀, hne⟩ => by
      let B : Set (Fin (k + 1) → ℝ) := Set.univ.pi fun i => Set.Ioo (a i) (b i)
      let I : Set ℝ := Set.Ioo (a 0) (b 0)
      let B' : Set (Fin k → ℝ) := Set.univ.pi fun j => Set.Ioo (a j.succ) (b j.succ)
      have hB_open : IsOpen B := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
      have hS_meas : MeasurableSet {z ∈ B | f z = 0} :=
        measurableSet_zero_in_open hB_open hf.continuousOn
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hmp : MeasurePreserving e (volume : Measure (Fin (k + 1) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) := by
        simpa [e] using volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      let S_prod : Set (ℝ × (Fin k → ℝ)) := e.symm ⁻¹' {z ∈ B | f z = 0}
      have hS_prod_meas : MeasurableSet S_prod := e.symm.measurable hS_meas
      have hpre : {z ∈ B | f z = 0} = e ⁻¹' S_prod := by
        ext z; simp [S_prod]
      rw [hpre, hmp.measure_preimage hS_prod_meas.nullMeasurableSet]
      rw [Measure.measure_prod_null hS_prod_meas]
      -- Show `x₀ ∈ I`, `y₀ ∈ B'`, `f (Fin.cons x₀ y₀) ≠ 0`
      let x₀ : ℝ := z₀ 0
      let y₀ : Fin k → ℝ := fun j => z₀ j.succ
      have hx₀ : x₀ ∈ I := hz₀ 0 (Set.mem_univ _)
      have hy₀ : y₀ ∈ B' := fun j _ => hz₀ j.succ (Set.mem_univ _)
      have hcons₀ : Fin.cons (α := fun _ => ℝ) x₀ y₀ = z₀ := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [x₀, y₀]
      have hf₀ : f (Fin.cons x₀ y₀) ≠ 0 := by rwa [hcons₀]
      -- The bad `x` set where `y ↦ f(x, y)` vanishes at `y₀` is null by 1D lemma
      let Bad : Set ℝ := {x ∈ I | f (Fin.cons x y₀) = 0}
      have hBad_null : (volume : Measure ℝ) Bad = 0 := by
        refine analyticOnNhd_zero_set_volume_zero_1d ?_ ⟨x₀, hx₀, hf₀⟩
        intro x hx
        have hmemB : Fin.cons x y₀ ∈ B := by
          intro i _; refine Fin.cases ?_ ?_ i
          · exact hx
          · intro j; exact hy₀ j (Set.mem_univ _)
        exact (hf (Fin.cons (α := fun _ => ℝ) x y₀) hmemB).comp_of_eq
          (analyticAt_finCons_left y₀ x) rfl
      have hae_not_bad : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Bad :=
        ae_iff.mpr (by simpa [Bad] using hBad_null)
      filter_upwards [hae_not_bad] with x hx_nb
      by_cases hxI : x ∈ I
      · have hfx_ne : f (Fin.cons x y₀) ≠ 0 := fun h0 => hx_nb ⟨hxI, h0⟩
        have hsub : Prod.mk x ⁻¹' S_prod ⊆ {y ∈ B' | f (Fin.cons x y) = 0} := by
          intro y hy
          have hmem : Fin.cons x y ∈ B ∧ f (Fin.cons x y) = 0 := by
            simpa [S_prod, e, Fin.consEquiv] using hy
          refine ⟨fun j _ => by simpa using hmem.1 j.succ (Set.mem_univ _), hmem.2⟩
        refine measure_mono_null hsub ?_
        refine analyticOnNhd_zero_set_volume_zero_box (fun j => a j.succ) (fun j => b j.succ) ?_
          ⟨y₀, hy₀, hfx_ne⟩
        intro y hy
        have hmemB : Fin.cons x y ∈ B := by
          intro i _; refine Fin.cases ?_ ?_ i
          · exact hxI
          · intro j; exact hy j (Set.mem_univ _)
        exact (hf (Fin.cons (α := fun _ => ℝ) x y) hmemB).comp_of_eq
          (analyticAt_finCons_right x y) rfl
      · have hemp : Prod.mk x ⁻¹' S_prod = ∅ := by
          ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hy
          have hmem : Fin.cons x y ∈ B ∧ f (Fin.cons x y) = 0 := by
            simpa [S_prod, e, Fin.consEquiv] using hy
          exact hxI (by simpa using hmem.1 0 (Set.mem_univ _))
        rw [hemp, measure_empty]; rfl

/-- **Analytic Zero-Set Nullity**:
Any real-analytic function `f : (Fin k → ℝ) → ℝ` on an open set `Ω ⊆ Fin k → ℝ` that does not
vanish identically on any connected component of `Ω` has a Lebesgue-null zero set in `Ω`. -/
theorem analyticOnNhd_zero_set_volume_zero {k : ℕ} {Ω : Set (Fin k → ℝ)}
    (hΩ : IsOpen Ω) {f : (Fin k → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Ω)
    (hcomp : ∀ z ∈ Ω, ∃ w ∈ connectedComponentIn Ω z, f w ≠ 0) :
    (volume : Measure (Fin k → ℝ)) {z ∈ Ω | f z = 0} = 0 := by
  let QBox := {q : (Fin k → ℚ) × (Fin k → ℚ) //
    (∀ i, q.1 i < q.2 i) ∧ (Set.univ.pi fun i => Set.Ioo (q.1 i : ℝ) (q.2 i : ℝ)) ⊆ Ω}
  let box : QBox → Set (Fin k → ℝ) := fun q =>
    Set.univ.pi fun i => Set.Ioo (q.1.1 i : ℝ) (q.1.2 i : ℝ)
  have hcov : {z ∈ Ω | f z = 0} ⊆ ⋃ q : QBox, {z ∈ box q | f z = 0} := by
    intro z ⟨hzΩ, hf0⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ z hzΩ
    have hex_q : ∀ i : Fin k, ∃ p : ℚ × ℚ, (p.1 : ℝ) < z i ∧ z i < (p.2 : ℝ) ∧
        z i - r < (p.1 : ℝ) ∧ (p.2 : ℝ) < z i + r := fun i => by
      obtain ⟨q₁, h1a, h1b⟩ := exists_rat_btwn (show z i - r < z i by linarith)
      obtain ⟨q₂, h2a, h2b⟩ := exists_rat_btwn (show z i < z i + r by linarith)
      exact ⟨(q₁, q₂), h1b, h2a, h1a, h2b⟩
    choose p hp1 hp2 hp3 hp4 using hex_q
    let q1 : Fin k → ℚ := fun i => (p i).1
    let q2 : Fin k → ℚ := fun i => (p i).2
    have hlt : ∀ i : Fin k, q1 i < q2 i := fun i => by
      exact_mod_cast (lt_trans (hp1 i) (hp2 i))
    have hsub : (Set.univ.pi fun i => Set.Ioo (q1 i : ℝ) (q2 i : ℝ)) ⊆ Ω := by
      intro w hw
      refine hr_sub ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro i
      have hi := hw i (Set.mem_univ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hi.1, hi.2, hp3 i, hp4 i]
    refine Set.mem_iUnion.mpr ⟨⟨(q1, q2), hlt, hsub⟩, ?_, hf0⟩
    intro i _; exact ⟨hp1 i, hp2 i⟩
  refine measure_mono_null hcov (measure_iUnion_null fun q => ?_)
  have hB_sub : box q ⊆ Ω := q.2.2
  have hB_ne : (box q).Nonempty := by
    refine ⟨fun i => ((q.1.1 i : ℝ) + (q.1.2 i : ℝ)) / 2, fun i _ => ?_⟩
    have hlt : (q.1.1 i : ℝ) < (q.1.2 i : ℝ) := by exact_mod_cast q.2.1 i
    exact ⟨by linarith, by linarith⟩
  obtain ⟨z, hzB⟩ := hB_ne
  have hB_open : IsOpen (box q) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hB_preconn : IsPreconnected (box q) :=
    (convex_pi fun _ _ => convex_Ioo _ _).isPreconnected
  have hB_comp : box q ⊆ connectedComponentIn Ω z :=
    hB_preconn.subset_connectedComponentIn hzB hB_sub
  have hex_nz : ∃ z₀ ∈ box q, f z₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    obtain ⟨w, hw_comp, hfw⟩ := hcomp z (hB_sub hzB)
    have hev : ∀ᶠ u in 𝓝 z, f u = 0 := Filter.mem_of_superset (hB_open.mem_nhds hzB) hall
    have hconn_pre : IsPreconnected (connectedComponentIn Ω z) :=
      isConnected_connectedComponentIn_iff.mpr (hB_sub hzB) |>.isPreconnected
    exact hfw ((hf.mono (connectedComponentIn_subset Ω z)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn_pre (mem_connectedComponentIn (hB_sub hzB)) hev hw_comp)
  exact analyticOnNhd_zero_set_volume_zero_box (fun i => (q.1.1 i : ℝ)) (fun i => (q.1.2 i : ℝ))
    (hf.mono hB_sub) hex_nz

/-! ### 2. Elementary Cone-Tonelli Saddle Exclusion -/

/-- **Elementary Hyperbolic Saddle Stable-Set Nullity (No Stable Manifold Theorem Needed!)**:
If `F : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ)` (`0 < q`) preserves the
unstable cone `{‖Δx‖ ≤ ‖Δy‖}` and expands `‖Δy‖` by `γ > 1` on a closed product ball
`V = closedBall x₀ r ×ˢ closedBall y₀ r`, then `⋂ t, F^[t] ⁻¹' V` has Lebesgue measure `0`. -/
theorem local_cone_tonelli_null {p q : ℕ} (hq : 0 < q)
    (x₀ : Fin p → ℝ) (y₀ : Fin q → ℝ) {r γ : ℝ} (hγ : 1 < γ)
    (F : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ))
    (hFm : Measurable F)
    (hcone : ∀ z ∈ Metric.closedBall x₀ r ×ˢ Metric.closedBall y₀ r,
             ∀ z' ∈ Metric.closedBall x₀ r ×ˢ Metric.closedBall y₀ r,
             ‖z.1 - z'.1‖ ≤ ‖z.2 - z'.2‖ →
             ‖(F z).1 - (F z').1‖ ≤ ‖(F z).2 - (F z').2‖ ∧
             γ * ‖z.2 - z'.2‖ ≤ ‖(F z).2 - (F z').2‖) :
    (volume : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
      (⋂ t : ℕ, F^[t] ⁻¹' (Metric.closedBall x₀ r ×ˢ Metric.closedBall y₀ r)) = 0 := by
  let V := Metric.closedBall x₀ r ×ˢ Metric.closedBall y₀ r
  let K := ⋂ t : ℕ, F^[t] ⁻¹' V
  have hV_meas : MeasurableSet V :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hK_meas : MeasurableSet K :=
    MeasurableSet.iInter fun t => (hFm.iterate t) hV_meas
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hK_meas]
  haveI : NoAtoms (volume : Measure (Fin q → ℝ)) := by
    haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    infer_instance
  refine Filter.Eventually.of_forall fun x => ?_
  have hsub : (Prod.mk x ⁻¹' K).Subsingleton := by
    intro y hy y' hy'
    have hind : ∀ t : ℕ,
        ‖(F^[t] (x, y)).1 - (F^[t] (x, y')).1‖ ≤ ‖(F^[t] (x, y)).2 - (F^[t] (x, y')).2‖ ∧
        γ ^ t * ‖y - y'‖ ≤ ‖(F^[t] (x, y)).2 - (F^[t] (x, y')).2‖ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          have hzt : F^[t] (x, y) ∈ V := Set.mem_iInter.mp hy t
          have hzt' : F^[t] (x, y') ∈ V := Set.mem_iInter.mp hy' t
          have hc := hcone _ hzt _ hzt' ih.1
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          refine ⟨hc.1, ?_⟩
          calc γ ^ (t + 1) * ‖y - y'‖
              = γ * (γ ^ t * ‖y - y'‖) := by ring
            _ ≤ γ * ‖(F^[t] (x, y)).2 - (F^[t] (x, y')).2‖ :=
                  mul_le_mul_of_nonneg_left ih.2 (by linarith)
            _ ≤ ‖(F (F^[t] (x, y))).2 - (F (F^[t] (x, y'))).2‖ := hc.2
    have hbd : ∀ t : ℕ, γ ^ t * ‖y - y'‖ ≤ 2 * r := fun t => by
      have hzt : F^[t] (x, y) ∈ V := Set.mem_iInter.mp hy t
      have hzt' : F^[t] (x, y') ∈ V := Set.mem_iInter.mp hy' t
      have h1 : ‖(F^[t] (x, y)).2 - y₀‖ ≤ r := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hzt.2
      have h2 : ‖(F^[t] (x, y')).2 - y₀‖ ≤ r := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hzt'.2
      have htri : ‖(F^[t] (x, y)).2 - (F^[t] (x, y')).2‖ ≤ 2 * r := by
        calc ‖(F^[t] (x, y)).2 - (F^[t] (x, y')).2‖
            = ‖((F^[t] (x, y)).2 - y₀) - ((F^[t] (x, y')).2 - y₀)‖ := by abel_nf
          _ ≤ ‖(F^[t] (x, y)).2 - y₀‖ + ‖(F^[t] (x, y')).2 - y₀‖ := norm_sub_le _ _
          _ ≤ 2 * r := by linarith
      exact le_trans (hind t).2 htri
    by_contra hne
    have hpos : 0 < ‖y - y'‖ := norm_sub_pos_iff.mpr hne
    have htend : Filter.Tendsto (fun t : ℕ => γ ^ t * ‖y - y'‖) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hpos
    obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (2 * r)).exists
    linarith [hbd t]
  exact hsub.measure_zero volume

/-! ### 3. Real-Analytic Matrix Multiplication, Inversion & SPD Square Root -/

/-- Entrywise multiplication as a continuous bilinear map on `Fin m → Fin m → ℝ`. -/
def matMulBilin (m : ℕ) :
    (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun B => fun i j => ∑ k : Fin m, A i k * B k j
          map_add' := fun B₁ B₂ => by
            funext i j; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c B => by
            funext i j; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring }
      map_add' := fun A₁ A₂ => by
        ext B i j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext B i j; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring }

private lemma analyticAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {x : E} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun u => ∑ i ∈ s, f i u) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (0 : ℝ)) x)
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using h1.add h2

private lemma analyticAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {x : E} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun u => ∏ i ∈ s, f i u) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (1 : ℝ)) x)
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.prod_insert ha] using h1.mul h2

lemma analyticAt_matMul {m n p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin m) (Fin n) ℝ} {g : E → Matrix (Fin n) (Fin p) ℝ} {x : E}
    (hf : ∀ i j, AnalyticAt ℝ (fun u => f u i j) x)
    (hg : ∀ i j, AnalyticAt ℝ (fun u => g u i j) x) (i : Fin m) (j : Fin p) :
    AnalyticAt ℝ (fun u => (f u * g u) i j) x := by
  have heq : (fun u => (f u * g u) i j) = fun u => ∑ k : Fin n, f u i k * g u k j := by
    funext u; rfl
  rw [heq]
  exact analyticAt_finset_sum Finset.univ fun k _ => (hf i k).mul (hg k j)

lemma analyticAt_matDet {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin m) (Fin m) ℝ} {x : E}
    (hf : ∀ i j, AnalyticAt ℝ (fun u => f u i j) x) :
    AnalyticAt ℝ (fun u => (f u).det) x := by
  have heq : (fun u => (f u).det) =
      fun u => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, f u (σ i) i := by
    funext u; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine analyticAt_finset_sum Finset.univ fun σ _ => analyticAt_const.mul ?_
  exact analyticAt_finset_prod Finset.univ fun i _ => hf (σ i) i

lemma analyticAt_matAdjugate {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin m) (Fin m) ℝ} {x : E}
    (hf : ∀ i j, AnalyticAt ℝ (fun u => f u i j) x) (i j : Fin m) :
    AnalyticAt ℝ (fun u => (f u).adjugate i j) x := by
  have heq : (fun u => (f u).adjugate i j) =
      fun u => (Matrix.updateRow (f u) j (Pi.single i 1)).det := by
    funext u; exact Matrix.adjugate_apply (f u) i j
  rw [heq]
  refine analyticAt_matDet fun r c => ?_
  by_cases hr : r = j
  · subst hr
    have : (fun u => Matrix.updateRow (f u) r (Pi.single i 1) r c) =
        fun _ => (Pi.single i (1 : ℝ) : Fin m → ℝ) c := by funext u; simp
    rw [this]; exact analyticAt_const
  · have : (fun u => Matrix.updateRow (f u) j (Pi.single i 1) r c) = fun u => f u r c := by
      funext u; simp [hr]
    rw [this]; exact hf r c

lemma analyticAt_matInv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin m) (Fin m) ℝ} {x : E}
    (hf : ∀ i j, AnalyticAt ℝ (fun u => f u i j) x)
    (hdet : (f x).det ≠ 0) (i j : Fin m) :
    AnalyticAt ℝ (fun u => (f u)⁻¹ i j) x := by
  have heq : (fun u => (f u)⁻¹ i j) = fun u => ((f u).det)⁻¹ * (f u).adjugate i j := by
    funext u
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact ((analyticAt_matDet hf).inv hdet).mul (analyticAt_matAdjugate hf i j)

/-- A real matrix is symmetric positive definite (`Sᵀ = S ∧ ∀ v ≠ 0, 0 < vᵀ S v`). -/
def IsSPD {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Sᵀ = S ∧ ∀ v : Fin m → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)

private lemma dotProduct_mulVec_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct (Mᵀ.mulVec x) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Uniqueness of symmetric positive-definite square root. -/
lemma eq_of_isSPD_sq_eq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsSPD A) (hB : IsSPD B) (hsq : A * A = B * B) : A = B := by
  have hAh : A.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hA.1
  have hBh : B.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hB.1
  let UA : Matrix (Fin m) (Fin m) ℝ := hAh.eigenvectorUnitary
  let UB : Matrix (Fin m) (Fin m) ℝ := hBh.eigenvectorUnitary
  have hUA_spec : A = UA * Matrix.diagonal hAh.eigenvalues * UAᵀ := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hAh.spectral_theorem
  have hUB_spec : B = UB * Matrix.diagonal hBh.eigenvalues * UBᵀ := by
    simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hBh.spectral_theorem
  have hUA1 : UAᵀ * UA = 1 := by
    have h := (hAh.eigenvectorUnitary.prop).1
    simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUA2 : UA * UAᵀ = 1 := by
    have h := (hAh.eigenvectorUnitary.prop).2
    simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUB1 : UBᵀ * UB = 1 := by
    have h := (hBh.eigenvectorUnitary.prop).1
    simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUB2 : UB * UBᵀ = 1 := by
    have h := (hBh.eigenvectorUnitary.prop).2
    simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hlamA_pos : ∀ i, 0 < hAh.eigenvalues i := fun i => by
    let v : Fin m → ℝ := fun r => UA r i
    have hv_norm : dotProduct v v = 1 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hUA1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
    have hv_ne : v ≠ 0 := fun h0 => by simp [h0] at hv_norm
    have hval : dotProduct v (A.mulVec v) = hAh.eigenvalues i := by
      have hmul : A.mulVec v = hAh.eigenvalues i • v := by
        calc A.mulVec v = (UA * Matrix.diagonal hAh.eigenvalues * UAᵀ).mulVec v :=
                congrArg (fun M => M.mulVec v) hUA_spec
          _ = UA.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec (UAᵀ.mulVec v)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = UA.mulVec ((Matrix.diagonal hAh.eigenvalues).mulVec (Pi.single i 1)) := by
                have h1 : UAᵀ.mulVec v = Pi.single i 1 := by
                  ext j
                  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hUA1
                  simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
                    Matrix.one_apply, Pi.single_apply, v] using h
                rw [h1]
          _ = hAh.eigenvalues i • v := by
                ext j
                have hd : Matrix.diagonal hAh.eigenvalues *ᵥ (Pi.single i (1 : ℝ) : Fin m → ℝ) =
                    hAh.eigenvalues i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
                  ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
                rw [hd, Matrix.mulVec_smul]
                simp [Matrix.mulVec, Pi.single_apply, v]
      rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    rw [← hval]; exact hA.2 v hv_ne
  have hlamB_pos : ∀ j, 0 < hBh.eigenvalues j := fun j => by
    let v : Fin m → ℝ := fun r => UB r j
    have hv_norm : dotProduct v v = 1 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j j) hUB1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
    have hv_ne : v ≠ 0 := fun h0 => by simp [h0] at hv_norm
    have hval : dotProduct v (B.mulVec v) = hBh.eigenvalues j := by
      have hmul : B.mulVec v = hBh.eigenvalues j • v := by
        calc B.mulVec v = (UB * Matrix.diagonal hBh.eigenvalues * UBᵀ).mulVec v :=
                congrArg (fun M => M.mulVec v) hUB_spec
          _ = UB.mulVec ((Matrix.diagonal hBh.eigenvalues).mulVec (UBᵀ.mulVec v)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = UB.mulVec ((Matrix.diagonal hBh.eigenvalues).mulVec (Pi.single j 1)) := by
                have h1 : UBᵀ.mulVec v = Pi.single j 1 := by
                  ext l
                  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M l j) hUB1
                  simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
                    Matrix.one_apply, Pi.single_apply, v] using h
                rw [h1]
          _ = hBh.eigenvalues j • v := by
                ext l
                have hd : Matrix.diagonal hBh.eigenvalues *ᵥ (Pi.single j (1 : ℝ) : Fin m → ℝ) =
                    hBh.eigenvalues j • (Pi.single j (1 : ℝ) : Fin m → ℝ) := by
                  ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
                rw [hd, Matrix.mulVec_smul]
                simp [Matrix.mulVec, Pi.single_apply, v]
      rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    rw [← hval]; exact hB.2 v hv_ne
  let C : Matrix (Fin m) (Fin m) ℝ := UAᵀ * UB
  have hAsq : A * A = UA * Matrix.diagonal (fun i => hAh.eigenvalues i ^ 2) * UAᵀ := by
    calc A * A = (UA * Matrix.diagonal hAh.eigenvalues * UAᵀ) *
            (UA * Matrix.diagonal hAh.eigenvalues * UAᵀ) :=
              congrArg₂ (· * ·) hUA_spec hUA_spec
      _ = UA * Matrix.diagonal hAh.eigenvalues * (UAᵀ * UA) *
          Matrix.diagonal hAh.eigenvalues * UAᵀ := by simp only [Matrix.mul_assoc]
      _ = UA * (Matrix.diagonal hAh.eigenvalues * Matrix.diagonal hAh.eigenvalues) * UAᵀ := by
            rw [hUA1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UA * Matrix.diagonal (fun i => hAh.eigenvalues i ^ 2) * UAᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            rw [congrArg Matrix.diagonal (funext fun i => (sq (hAh.eigenvalues i)).symm)]
  have hBsq : B * B = UB * Matrix.diagonal (fun j => hBh.eigenvalues j ^ 2) * UBᵀ := by
    calc B * B = (UB * Matrix.diagonal hBh.eigenvalues * UBᵀ) *
            (UB * Matrix.diagonal hBh.eigenvalues * UBᵀ) :=
              congrArg₂ (· * ·) hUB_spec hUB_spec
      _ = UB * Matrix.diagonal hBh.eigenvalues * (UBᵀ * UB) *
          Matrix.diagonal hBh.eigenvalues * UBᵀ := by simp only [Matrix.mul_assoc]
      _ = UB * (Matrix.diagonal hBh.eigenvalues * Matrix.diagonal hBh.eigenvalues) * UBᵀ := by
            rw [hUB1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UB * Matrix.diagonal (fun j => hBh.eigenvalues j ^ 2) * UBᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            rw [congrArg Matrix.diagonal (funext fun j => (sq (hBh.eigenvalues j)).symm)]
  have hcomm_sq : Matrix.diagonal (fun i => hAh.eigenvalues i ^ 2) * C =
      C * Matrix.diagonal (fun j => hBh.eigenvalues j ^ 2) := by
    have h := congrArg (fun M => UAᵀ * M * UB) hsq
    rw [hAsq, hBsq] at h
    calc Matrix.diagonal (fun i => hAh.eigenvalues i ^ 2) * C
        = (UAᵀ * UA) * Matrix.diagonal (fun i => hAh.eigenvalues i ^ 2) * (UAᵀ * UB) := by
            rw [hUA1, Matrix.one_mul]
      _ = UAᵀ * (UA * Matrix.diagonal (fun i => hAh.eigenvalues i ^ 2) * UAᵀ) * UB := by
            simp only [Matrix.mul_assoc]
      _ = UAᵀ * (UB * Matrix.diagonal (fun j => hBh.eigenvalues j ^ 2) * UBᵀ) * UB := h
      _ = (UAᵀ * UB) * Matrix.diagonal (fun j => hBh.eigenvalues j ^ 2) * (UBᵀ * UB) := by
            simp only [Matrix.mul_assoc]
      _ = C * Matrix.diagonal (fun j => hBh.eigenvalues j ^ 2) := by rw [hUB1, Matrix.mul_one]
  have hcomm : Matrix.diagonal hAh.eigenvalues * C = C * Matrix.diagonal hBh.eigenvalues := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hcomm_sq
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hC0 : C i j = 0
    · simp [hC0]
    · have hsq_eq : hAh.eigenvalues i ^ 2 = hBh.eigenvalues j ^ 2 :=
        mul_right_cancel₀ hC0 (by linarith)
      have hfac : (hAh.eigenvalues i - hBh.eigenvalues j) *
          (hAh.eigenvalues i + hBh.eigenvalues j) = 0 := by linarith
      have heq : hAh.eigenvalues i = hBh.eigenvalues j :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith [hlamA_pos i, hlamB_pos j]))
      rw [heq]; ring
  calc A = UA * Matrix.diagonal hAh.eigenvalues * UAᵀ := hUA_spec
    _ = UA * Matrix.diagonal hAh.eigenvalues * (UAᵀ * (UB * UBᵀ)) := by
          rw [hUB2, Matrix.mul_one]
    _ = UA * (Matrix.diagonal hAh.eigenvalues * C) * UBᵀ := by
          simp only [C, Matrix.mul_assoc]
    _ = UA * (C * Matrix.diagonal hBh.eigenvalues) * UBᵀ := by rw [hcomm]
    _ = (UA * UAᵀ) * UB * Matrix.diagonal hBh.eigenvalues * UBᵀ := by
          simp only [C, Matrix.mul_assoc]
    _ = UB * Matrix.diagonal hBh.eigenvalues * UBᵀ := by rw [hUA2, Matrix.one_mul]
    _ = B := hUB_spec.symm

/-- Canonical symmetric positive-definite square root via Mathlib's `IsHermitian.spectral_theorem`. -/
noncomputable def spdSqrt {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  if h : S.IsHermitian then
    (h.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal (fun i => Real.sqrt (h.eigenvalues i)) *
      (h.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ
  else 0

lemma spdSqrt_spec {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsSPD S) :
    IsSPD (spdSqrt S) ∧ spdSqrt S * spdSqrt S = S := by
  have hSh : S.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hS.1
  let U : Matrix (Fin m) (Fin m) ℝ := hSh.eigenvectorUnitary
  have hU1 : Uᵀ * U = 1 := by
    have h := (hSh.eigenvectorUnitary.prop).1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU2 : U * Uᵀ = 1 := by
    have h := (hSh.eigenvectorUnitary.prop).2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hS_spec : S = U * Matrix.diagonal hSh.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hSh.spectral_theorem
  have hlam_pos : ∀ i, 0 < hSh.eigenvalues i := fun i => by
    let v : Fin m → ℝ := fun r => U r i
    have hv_norm : dotProduct v v = 1 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hU1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
    have hv_ne : v ≠ 0 := fun h0 => by simp [h0] at hv_norm
    have hval : dotProduct v (S.mulVec v) = hSh.eigenvalues i := by
      have hmul : S.mulVec v = hSh.eigenvalues i • v := by
        calc S.mulVec v = (U * Matrix.diagonal hSh.eigenvalues * Uᵀ).mulVec v :=
                congrArg (fun M => M.mulVec v) hS_spec
          _ = U.mulVec ((Matrix.diagonal hSh.eigenvalues).mulVec (Uᵀ.mulVec v)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = U.mulVec ((Matrix.diagonal hSh.eigenvalues).mulVec (Pi.single i 1)) := by
                have h1 : Uᵀ.mulVec v = Pi.single i 1 := by
                  ext j
                  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hU1
                  simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
                    Matrix.one_apply, Pi.single_apply, v] using h
                rw [h1]
          _ = hSh.eigenvalues i • v := by
                ext j
                have hd : Matrix.diagonal hSh.eigenvalues *ᵥ (Pi.single i (1 : ℝ) : Fin m → ℝ) =
                    hSh.eigenvalues i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
                  ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
                rw [hd, Matrix.mulVec_smul]
                simp [Matrix.mulVec, Pi.single_apply, v]
      rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    rw [← hval]; exact hS.2 v hv_ne
  have heq : spdSqrt S = U * Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i)) * Uᵀ := by
    simp [spdSqrt, hSh, U]
  rw [heq]
  refine ⟨⟨by simp [Matrix.transpose_mul, Matrix.mul_assoc], fun v hv => ?_⟩, ?_⟩
  · let w := Uᵀ.mulVec v
    have hw_ne : w ≠ 0 := fun hw0 => hv <| by
      calc v = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (U * Uᵀ).mulVec v := by rw [hU2]
        _ = U.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hquad : dotProduct v
        ((U * Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i)) * Uᵀ).mulVec v) =
        ∑ i : Fin m, Real.sqrt (hSh.eigenvalues i) * w i ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_adjoint]
      simp only [dotProduct, Matrix.mulVec_diagonal, w]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra h; push_neg at h; exact hw_ne (funext h)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (Real.sqrt_pos.mpr (hlam_pos i)) (sq_pos_of_ne_zero hi)⟩
  · calc U * Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i)) * Uᵀ *
          (U * Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i)) * Uᵀ)
        = U * Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i)) *
            Matrix.diagonal (fun i => Real.sqrt (hSh.eigenvalues i))) * Uᵀ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hSh.eigenvalues * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              congrArg Matrix.diagonal (funext fun i => Real.mul_self_sqrt (hlam_pos i).le)]
      _ = S := hS_spec.symm

lemma isOpen_isSPD {m : ℕ} : IsOpen {S : Matrix (Fin m) (Fin m) ℝ | ∀ v : Fin m → ℝ,
    v ≠ 0 → 0 < dotProduct v (S.mulVec v)} := by
  by_cases hm : m = 0
  · subst hm
    have : {S : Matrix (Fin 0) (Fin 0) ℝ | ∀ v : Fin 0 → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)} =
        Set.univ := by
      ext S; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro v hv; exact (hv (Subsingleton.elim v 0)).elim
    rw [this]; exact isOpen_univ
  let sph : Set (Fin m → ℝ) := Metric.sphere 0 1
  have hsph_comp : IsCompact sph := isCompact_sphere 0 1
  have hsph_ne : sph.Nonempty := by
    let e0 : Fin m → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp [e0, Pi.norm_single]
  have hiff : ∀ S : Matrix (Fin m) (Fin m) ℝ,
      (∀ v : Fin m → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)) ↔
      ∀ v ∈ sph, 0 < dotProduct v (S.mulVec v) := fun S => by
    constructor
    · intro h v hv
      have hne : v ≠ 0 := fun h0 => by simp [sph, h0] at hv
      exact h v hne
    · intro h v hv
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u := ‖v‖⁻¹ • v
      have hu : u ∈ sph := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hpos.ne']
      have hval := h u hu
      have hsc : dotProduct u (S.mulVec u) = ‖v‖⁻¹ ^ 2 * dotProduct v (S.mulVec v) := by
        simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hsc] at hval
      exact pos_of_mul_pos_right hval (sq_nonneg _)
  rw [show {S : Matrix (Fin m) (Fin m) ℝ | ∀ v : Fin m → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)} =
      {S | ∀ v ∈ sph, 0 < dotProduct v (S.mulVec v)} by ext S; exact hiff S]
  rw [isOpen_iff_mem_nhds]
  intro S₀ hS₀
  let q : (Fin m → Fin m → ℝ) × (Fin m → ℝ) → ℝ :=
    fun p => dotProduct p.2 ((Matrix.of p.1).mulVec p.2)
  have hq_cont : Continuous q := by
    simp only [q, dotProduct, Matrix.mulVec, Matrix.of_apply]
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul
        (continuous_finset_sum _ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
            ((continuous_apply j).comp continuous_snd))
  have hlow : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ sph, δ ≤ dotProduct v (S₀.mulVec v) := by
    have hc : ContinuousOn (fun v => dotProduct v (S₀.mulVec v)) sph :=
      (hq_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨v₀, hv₀, hmin⟩ := hsph_comp.exists_isMinOn hsph_ne hc
    exact ⟨dotProduct v₀ (S₀.mulVec v₀), hS₀ v₀ hv₀, fun v hv => hmin hv⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hlow
  let B : Set (Fin m → Fin m → ℝ) :=
    {S | ∀ i j, |S i j - S₀ i j| < δ / (2 * (m : ℝ) ^ 2 + 1)}
  have hB_open : IsOpen B := by
    have : B = ⋂ i : Fin m, ⋂ j : Fin m,
        {S : Fin m → Fin m → ℝ | |S i j - S₀ i j| < δ / (2 * (m : ℝ) ^ 2 + 1)} := by
      ext S; simp [B]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt
      ((((continuous_apply j).comp (continuous_apply i)).sub continuous_const).abs)
      continuous_const
  have hS₀_B : (S₀ : Fin m → Fin m → ℝ) ∈ B := fun i j => by
    simp only [sub_self, abs_zero]
    positivity
  refine Filter.mem_of_superset (hB_open.mem_nhds hS₀_B) fun S hSB v hv => ?_
  have hv_le1 : ∀ i : Fin m, |v i| ≤ 1 := fun i => by
    have hnorm : ‖v‖ = 1 := by simpa [sph, dist_zero_right] using hv
    have := norm_le_pi_norm v i
    rw [hnorm] at this
    simpa [Real.norm_eq_abs] using this
  have hdiff : |dotProduct v ((Matrix.of S).mulVec v) - dotProduct v (S₀.mulVec v)| ≤
      (m : ℝ) ^ 2 * (δ / (2 * (m : ℝ) ^ 2 + 1)) := by
    have heq : dotProduct v ((Matrix.of S).mulVec v) - dotProduct v (S₀.mulVec v) =
        ∑ i : Fin m, ∑ j : Fin m, v i * (S i j - S₀ i j) * v j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    calc |∑ i : Fin m, ∑ j : Fin m, v i * (S i j - S₀ i j) * v j|
        ≤ ∑ i : Fin m, ∑ j : Fin m, |v i * (S i j - S₀ i j) * v j| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (δ / (2 * (m : ℝ) ^ 2 + 1)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := hv_le1 i
            have h2 := hv_le1 j
            have h3 := (hSB i j).le
            have h4 : 0 ≤ δ / (2 * (m : ℝ) ^ 2 + 1) := by positivity
            calc |v i| * |S i j - S₀ i j| * |v j|
                ≤ 1 * (δ / (2 * (m : ℝ) ^ 2 + 1)) * 1 := by gcongr
              _ = δ / (2 * (m : ℝ) ^ 2 + 1) := by ring
      _ = (m : ℝ) ^ 2 * (δ / (2 * (m : ℝ) ^ 2 + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsmall : (m : ℝ) ^ 2 * (δ / (2 * (m : ℝ) ^ 2 + 1)) < δ := by
    have hden : 0 < 2 * (m : ℝ) ^ 2 + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [sq_nonneg (m : ℝ)]
  have hlo := hδ_le v hv
  have hab := abs_le.mp hdiff
  change 0 < dotProduct v ((Matrix.of S).mulVec v)
  linarith

/-- Local real-analytic branch agreeing with `spdSqrt` on all symmetric matrices near `S₀ ∈ SPD`. -/
theorem exists_analytic_spdSqrt_branch {m : ℕ} {S₀ : Matrix (Fin m) (Fin m) ℝ} (hS₀ : IsSPD S₀) :
    ∃ g : (Fin m → Fin m → ℝ) → (Fin m → Fin m → ℝ),
      AnalyticAt ℝ g (fun i j => S₀ i j) ∧
      ∀ᶠ S in 𝓝 (fun i j => S₀ i j),
        (Matrix.of S)ᵀ = Matrix.of S → g S = fun i j => spdSqrt (Matrix.of S) i j := by
  let X₀m : Matrix (Fin m) (Fin m) ℝ := spdSqrt S₀
  let X₀ : Fin m → Fin m → ℝ := fun i j => X₀m i j
  let S₀f : Fin m → Fin m → ℝ := fun i j => S₀ i j
  have hX₀_spec : IsSPD X₀m ∧ X₀m * X₀m = S₀ := spdSqrt_spec hS₀
  have hX₀ : IsSPD X₀m := hX₀_spec.1
  let sqF : (Fin m → Fin m → ℝ) → (Fin m → Fin m → ℝ) :=
    fun X => matMulBilin m X X
  have hsq_X₀ : sqF X₀ = S₀f := by
    funext i j
    exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hX₀_spec.2
  have hsq_an : AnalyticAt ℝ sqF X₀ := by
    have analyticAt_pi_of : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [FiniteDimensional ℝ F] (φ : (Fin m → Fin m → ℝ) → (Fin m → F)),
        (∀ i, AnalyticAt ℝ (fun X => φ X i) X₀) → AnalyticAt ℝ φ X₀ := by
      intro F _ _ _ φ hφ
      have hsum : ∀ (s : Finset (Fin m)),
          AnalyticAt ℝ (fun X => ∑ i ∈ s,
            (LinearMap.single ℝ (fun _ : Fin m => F) i).toContinuousLinearMap (φ X i)) X₀ := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using (analyticAt_const (𝕜 := ℝ) (v := (0 : Fin m → F)))
        | @insert a s ha ih =>
          let La : F →L[ℝ] (Fin m → F) :=
            (LinearMap.single ℝ (fun _ : Fin m => F) a).toContinuousLinearMap
          have hLa : AnalyticAt ℝ (fun y : F => La y) (φ X₀ a) := La.analyticAt (φ X₀ a)
          have hstep : AnalyticAt ℝ (fun X => La (φ X a)) X₀ :=
            AnalyticAt.comp (g := fun y : F => La y) (f := fun X => φ X a) (x := X₀) hLa (hφ a)
          simpa [Finset.sum_insert ha, La] using hstep.add ih
      have heq : (fun X => ∑ i : Fin m,
          (LinearMap.single ℝ (fun _ : Fin m => F) i).toContinuousLinearMap (φ X i)) = φ := by
        funext X j
        simp [Finset.sum_apply, LinearMap.single_apply, Pi.single_apply]
      exact heq ▸ hsum Finset.univ
    refine analyticAt_pi_of (F := Fin m → ℝ) sqF fun i =>
      analyticAt_pi_of (F := ℝ) (fun X => sqF X i) fun j => ?_
    have hproj : ∀ r c : Fin m, AnalyticAt ℝ (fun X : Fin m → Fin m → ℝ => X r c) X₀ := fun r c =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) c).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).analyticAt X₀
    exact analyticAt_matMul (f := fun X : Fin m → Fin m → ℝ => Matrix.of X)
      (g := fun X : Fin m → Fin m → ℝ => Matrix.of X) hproj hproj i j
  -- Explicit Sylvester derivative `L(H) = X₀m * H + H * X₀m`
  let L_lm : (Fin m → Fin m → ℝ) →ₗ[ℝ] (Fin m → Fin m → ℝ) :=
    { toFun := fun H i j => (X₀m * Matrix.of H + Matrix.of H * X₀m) i j
      map_add' := fun H₁ H₂ => by
        funext i j
        change (X₀m * (Matrix.of H₁ + Matrix.of H₂) + (Matrix.of H₁ + Matrix.of H₂) * X₀m) i j =
          (X₀m * Matrix.of H₁ + Matrix.of H₁ * X₀m + (X₀m * Matrix.of H₂ + Matrix.of H₂ * X₀m)) i j
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring
      map_smul' := fun c H => by
        funext i j
        change (X₀m * (c • Matrix.of H) + (c • Matrix.of H) * X₀m) i j =
          (c • (X₀m * Matrix.of H + Matrix.of H * X₀m)) i j
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul]; ring }
  have hL_inj : Function.Injective L_lm := by
    intro H₁ H₂ h12
    let Dm : Matrix (Fin m) (Fin m) ℝ := Matrix.of H₁ - Matrix.of H₂
    have h0 : X₀m * Dm + Dm * X₀m = 0 := by
      ext i j
      have hsub := congrArg (fun M : Fin m → Fin m → ℝ => M i j)
        (show L_lm (H₁ - H₂) = 0 by rw [map_sub, h12, sub_self])
      exact hsub
    have hXh : X₀m.IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hX₀.1
    let U : Matrix (Fin m) (Fin m) ℝ := hXh.eigenvectorUnitary
    have hU1 : Uᵀ * U = 1 := by
      have h := (hXh.eigenvectorUnitary.prop).1
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hU2 : U * Uᵀ = 1 := by
      have h := (hXh.eigenvectorUnitary.prop).2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hX_spec : X₀m = U * Matrix.diagonal hXh.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hXh.spectral_theorem
    have hlam_pos : ∀ i, 0 < hXh.eigenvalues i := fun i => by
      let v : Fin m → ℝ := fun r => U r i
      have hv_norm : dotProduct v v = 1 := by
        have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hU1
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
      have hv_ne : v ≠ 0 := fun h0' => by simp [h0'] at hv_norm
      have hval : dotProduct v (X₀m.mulVec v) = hXh.eigenvalues i := by
        have hmul : X₀m.mulVec v = hXh.eigenvalues i • v := by
          calc X₀m.mulVec v = (U * Matrix.diagonal hXh.eigenvalues * Uᵀ).mulVec v :=
                  congrArg (fun M => M.mulVec v) hX_spec
            _ = U.mulVec ((Matrix.diagonal hXh.eigenvalues).mulVec (Uᵀ.mulVec v)) := by
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = U.mulVec ((Matrix.diagonal hXh.eigenvalues).mulVec (Pi.single i 1)) := by
                  have h1 : Uᵀ.mulVec v = Pi.single i 1 := by
                    ext j
                    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hU1
                    simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
                      Matrix.one_apply, Pi.single_apply, v] using h
                  rw [h1]
            _ = hXh.eigenvalues i • v := by
                  ext j
                  have hd : Matrix.diagonal hXh.eigenvalues *ᵥ (Pi.single i (1 : ℝ) : Fin m → ℝ) =
                      hXh.eigenvalues i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
                    ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
                  rw [hd, Matrix.mulVec_smul]
                  simp [Matrix.mulVec, Pi.single_apply, v]
        rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
      rw [← hval]; exact hX₀.2 v hv_ne
    let K : Matrix (Fin m) (Fin m) ℝ := Uᵀ * Dm * U
    have hK_eq : Matrix.diagonal hXh.eigenvalues * K + K * Matrix.diagonal hXh.eigenvalues = 0 := by
      have h := congrArg (fun M => Uᵀ * M * U) h0
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h
      calc Matrix.diagonal hXh.eigenvalues * K + K * Matrix.diagonal hXh.eigenvalues
          = (Uᵀ * U) * Matrix.diagonal hXh.eigenvalues * (Uᵀ * Dm * U) +
            (Uᵀ * Dm * U) * Matrix.diagonal hXh.eigenvalues * (Uᵀ * U) := by
              rw [hU1, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * Matrix.diagonal hXh.eigenvalues * Uᵀ * Dm) * U +
            Uᵀ * (Dm * (U * Matrix.diagonal hXh.eigenvalues * Uᵀ)) * U := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rwa [← hX_spec]
    have hK0 : K = 0 := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hK_eq
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hij
      have hsum : (hXh.eigenvalues i + hXh.eigenvalues j) * K i j = 0 := by linarith
      exact (mul_eq_zero.mp hsum).resolve_left (by linarith [hlam_pos i, hlam_pos j])
    have hDm0 : Dm = 0 := by
      calc Dm = (U * Uᵀ) * Dm * (U * Uᵀ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * K * Uᵀ := by simp only [K, Matrix.mul_assoc]
        _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
    funext i j
    exact sub_eq_zero.mp (congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hDm0)
  let L_cle : (Fin m → Fin m → ℝ) ≃L[ℝ] (Fin m → Fin m → ℝ) :=
    (LinearEquiv.ofBijective L_lm ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hsq_fderiv : HasFDerivAt sqF (L_cle : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)) X₀ := by
    have h1 := ((matMulBilin m).hasFDerivAt (x := X₀)).clm_apply (hasFDerivAt_id X₀)
    refine h1.congr_fderiv ?_
    ext H i j
    change (X₀m * Matrix.of H + Matrix.of H * X₀m) i j =
      (matMulBilin m X₀ H + matMulBilin m H X₀) i j
    rfl
  obtain ⟨p, hp⟩ := hsq_an
  let curry1 := continuousMultilinearCurryFin1 ℝ (Fin m → Fin m → ℝ) (Fin m → Fin m → ℝ)
  have hp1 : p 1 = curry1.symm (L_cle : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)) := by
    have huniq : curry1 (p 1) = (L_cle : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)) :=
      hp.hasFDerivAt.unique hsq_fderiv
    have := congrArg curry1.symm huniq
    simpa [curry1] using this
  have hstrict : HasStrictFDerivAt sqF (L_cle : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)) X₀ := by
    have hs := hp.hasStrictFDerivAt
    rwa [hp.hasFDerivAt.unique hsq_fderiv] at hs
  let f := hstrict.toOpenPartialHomeomorph sqF
  have hX₀_src : X₀ ∈ f.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hS₀_tgt : S₀f ∈ f.target := hsq_X₀ ▸ f.map_source hX₀_src
  have hsymm_X₀ : f.symm S₀f = X₀ := hsq_X₀ ▸ f.left_inv hX₀_src
  have hsymm_hp : HasFPowerSeriesAt (f.symm : (Fin m → Fin m → ℝ) → (Fin m → Fin m → ℝ))
      (p.leftInv L_cle X₀) S₀f := by
    rw [← hsq_X₀]
    exact f.hasFPowerSeriesAt_symm hX₀_src hp hp1
  have hsymm_an : AnalyticAt ℝ (f.symm : (Fin m → Fin m → ℝ) → (Fin m → Fin m → ℝ)) S₀f :=
    hsymm_hp.analyticAt
  refine ⟨f.symm, hsymm_an, ?_⟩
  have hcont_symm : ContinuousAt f.symm S₀f :=
    f.continuousOn_symm.continuousAt (f.open_target.mem_nhds hS₀_tgt)
  have hcont_T : ContinuousAt (fun S : Fin m → Fin m → ℝ => fun i j => f.symm S j i) S₀f :=
    (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp (continuous_apply j)).continuousAt.comp hcont_symm
  have h1 : ∀ᶠ S in 𝓝 S₀f, S ∈ f.target := f.open_target.mem_nhds hS₀_tgt
  have h2 : ∀ᶠ S in 𝓝 S₀f, (fun i j => f.symm S j i) ∈ f.source := by
    refine hcont_T.preimage_mem_nhds (f.open_source.mem_nhds ?_)
    have hX₀T : (fun i j => f.symm S₀f j i) = X₀ := by
      rw [hsymm_X₀]; funext i j
      exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hX₀.1
    rwa [hX₀T]
  have h3 : ∀ᶠ S in 𝓝 S₀f, ∀ v : Fin m → ℝ, v ≠ 0 →
      0 < dotProduct v ((Matrix.of (f.symm S)).mulVec v) := by
    refine hcont_symm.preimage_mem_nhds (isOpen_isSPD.mem_nhds ?_)
    rw [hsymm_X₀]; exact hX₀.2
  filter_upwards [h1, h2, h3] with S hStgt hSTsrc hSpd hSsym
  let Xm : Matrix (Fin m) (Fin m) ℝ := Matrix.of (f.symm S)
  let Sm : Matrix (Fin m) (Fin m) ℝ := Matrix.of S
  have hXsrc : f.symm S ∈ f.source := f.map_target hStgt
  have hXX : Xm * Xm = Sm := by
    have h := f.right_inv hStgt
    ext i j; exact congrArg (fun M : Fin m → Fin m → ℝ => M i j) h
  have hXXT : Xmᵀ * Xmᵀ = Sm := by
    have h := congrArg Matrix.transpose hXX
    rw [Matrix.transpose_mul] at h
    exact h.trans hSsym
  have hsymX : Xmᵀ = Xm := by
    have h := f.injOn hSTsrc hXsrc (by
      funext i j
      change (Xmᵀ * Xmᵀ) i j = (Xm * Xm) i j
      rw [hXXT, hXX])
    ext i j; exact congrArg (fun M : Fin m → Fin m → ℝ => M i j) h
  have hspdX : IsSPD Xm := ⟨hsymX, hSpd⟩
  have hspdS : IsSPD Sm := by
    refine ⟨hSsym, fun v hv => ?_⟩
    have hmul : dotProduct v (Sm.mulVec v) = dotProduct (Xm.mulVec v) (Xm.mulVec v) := by
      rw [← hXX, ← Matrix.mulVec_mulVec, dotProduct_mulVec_adjoint, hsymX]
    rw [hmul]
    have hXv_ne : Xm.mulVec v ≠ 0 := fun h0 => by
      have hpos := hSpd v hv
      rw [h0, dotProduct_zero] at hpos; linarith
    obtain ⟨i, hi⟩ : ∃ i, Xm.mulVec v i ≠ 0 := by
      by_contra h; push_neg at h; exact hXv_ne (funext h)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  have hsp := spdSqrt_spec hspdS
  have heq := eq_of_isSPD_sq_eq hspdX hsp.1 (hXX.trans hsp.2.symm)
  funext i j; exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) heq

end TheoryLab.Support.AnalyticNullity
