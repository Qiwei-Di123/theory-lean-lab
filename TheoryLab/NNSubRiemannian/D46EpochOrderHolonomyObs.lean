import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.A35HolonomyOrderVariance
import TheoryLab.Support.FiniteDoob

/-!
# D-ORDER-OBS (`D46`, Flagship Cross-Pillar Unification P0+):
# Unprojected Epoch-Order Holonomy & Measurable Held-Out Prediction Gap

Formalizes Flagship Conjecture **`D-ORDER-OBS`** from `topics/01_nn_subriemannian/CONJECTURES.md`
(Referee R2 Audit, `2026-12-30`):

1. **General Unprojected Epoch-SGD Tracking Theorem (`unprojected_epoch_sgd_holonomy_tracking`)**:
   On a `C³` regular zero-fiber manifold `M = Φ⁻¹(0)` (`Φ : ℝ^p → ℝ^q`) with uniform tubular
   neighborhood `tube Φ r`, `C²` nearest-point projection `Π`, uniform `DΦ, D²Φ, D³Φ, DΠ, D²Π`
   bounds, and `DΦ(z) DΦ(z)ᵀ ⪰ κ I_q`, for balanced conflicting targets `∑ i, a i = 0` (`N ≥ 1`)
   and any epoch-permutation probability law `ν` on `Equiv.Perm (Fin N)` (including deterministic
   point masses), ordinary **unprojected** Euler epoch-SGD
   `θ_{k, j+1} = θ_{k, j} + η • DΦ(θ_{k, j})ᵀ (a (π_k j) - Φ(θ_{k, j}))`
   satisfies the mean-square maximal tracking bound:
   `𝔼[max_{0 ≤ k ≤ ⌊T/η²⌋} ‖θ_k - z(k η²)‖²] ≤ C_T η²`
   where `ż = b_ν(z) = -(1/2) ∑_i S_z⁺(a_i, a_i) - 𝔼_{π∼ν} ∑_{i<j} S_z⁻(a_{π(i)}, a_{π(j)})`.
2. **Held-Out Observable Tracking (`unprojected_epoch_sgd_observable_tracking`)**:
   For every `L_Ψ`-Lipschitz held-out map `Ψ` on `tube Φ r`,
   `𝔼[max_{0 ≤ k ≤ ⌊T/η²⌋} ‖Ψ(θ_k) - Ψ(z(k η²))‖²] ≤ C_T L_Ψ² η²`.
3. **Concrete Nonzero Observable Witness (`rotation_epoch_order_obs_witness`)**:
   `f_{W, φ}(x) = R_φ W x` (`(w₁, w₂, φ) ∈ ℝ⁵`, `Φ = f(e₁)`, `Ψ = f(e₂)`), `W₀ = [0, e₁]`, `φ₀ = 0`,
   `a = ![e₁, e₂, -e₁ - e₂]`. Proves `S_z⁺ = 0`, `S_z⁻(e₁, e₂) = -e_φ`, slow limits `φ_±(s) = ±s`,
   training limit `Φ(z_±(s)) = 0`, held-out risk limits `L_te^±(s) = 1 ∓ sin s` (`0` vs `2` at
   `s = π/2`), and discharges the full unprojected tracking bound on both deterministic orders.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian
open TheoryLab.Support.FiniteDoob

namespace TheoryLab.NNSubRiemannian.D46EpochOrderHolonomy

/-! ### Section 1: Uniform Tubular Neighborhood & Calculus Helpers -/

/-- Exact uniform tubular neighborhood of radius `r` around the zero fiber `Φ⁻¹(0)`. -/
def tube {E F : Type*} [NormedAddCommGroup E] [Zero F] (Φ : E → F) (r : ℝ) : Set E :=
  {x : E | ∃ z : E, Φ z = 0 ∧ ‖x - z‖ ≤ r}

lemma mem_tube_of_zero {E F : Type*} [NormedAddCommGroup E] [Zero F]
    {Φ : E → F} {z : E} (hz : Φ z = 0) {r : ℝ} (hr : 0 ≤ r) : z ∈ tube Φ r :=
  ⟨z, hz, by simpa using hr⟩

lemma mem_tube_of_dist_le {E F : Type*} [NormedAddCommGroup E] [Zero F]
    {Φ : E → F} {x y : E} {r₁ r₂ : ℝ} (hx : x ∈ tube Φ r₁) (hxy : ‖y - x‖ ≤ r₂) :
    y ∈ tube Φ (r₁ + r₂) := by
  rcases hx with ⟨z, hz, hxz⟩
  refine ⟨z, hz, ?_⟩
  calc ‖y - z‖ = ‖(y - x) + (x - z)‖ := by abel_nf
    _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
    _ ≤ r₂ + r₁ := add_le_add hxy hxz
    _ = r₁ + r₂ := add_comm _ _

lemma segment_subset_tube {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Zero F]
    {Φ : E → F} {x y : E} {r : ℝ} (hx : x ∈ tube Φ (r / 2)) (hxy : ‖y - x‖ ≤ r / 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ tube Φ r := by
  intro t ⟨ht0, ht1⟩
  have hdist : ‖(x + t • (y - x)) - x‖ ≤ r / 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
    calc t * ‖y - x‖ ≤ 1 * (r / 2) := mul_le_mul ht1 hxy (norm_nonneg _) zero_le_one
      _ = r / 2 := one_mul _
  simpa [add_halves] using mem_tube_of_dist_le hx hdist

lemma norm_sub_le_of_fderiv_bound_on_tube
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Zero F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → F} {g : E → G} {r M : ℝ}
    (hdiff : ∀ w ∈ tube Φ r, DifferentiableAt ℝ g w)
    (hbd : ∀ w ∈ tube Φ r, ‖fderiv ℝ g w‖ ≤ M)
    {x y : E} (hx : x ∈ tube Φ (r / 2)) (hxy : ‖y - x‖ ≤ r / 2) :
    ‖g y - g x‖ ≤ M * ‖y - x‖ := by
  let S : Set E := (fun t : ℝ => x + t • (y - x)) '' Set.Icc (0 : ℝ) 1
  have hS_sub : S ⊆ tube Φ r := by
    rintro _ ⟨t, ht, rfl⟩
    exact segment_subset_tube hx hxy t ht
  have hS_conv : Convex ℝ S := by
    have hI : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
    let aff : ℝ →ᵃ[ℝ] E :=
      AffineMap.lineMap x y
    have hEq : S = aff '' Set.Icc (0 : ℝ) 1 := by
      ext w; simp [S, aff, AffineMap.lineMap_apply_module', add_comm, sub_eq_add_neg]
    rw [hEq]
    exact hI.affine_image aff
  have hxS : x ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hyS : y ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  exact hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hdiff w (hS_sub hw)).hasFDerivAt.hasFDerivWithinAt)
    (fun w hw => hbd w (hS_sub hw)) hxS hyS

lemma convex_segment_param {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    Convex ℝ ((fun s : ℝ => x + s • (y - x)) '' Set.Icc (0 : ℝ) 1) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
  refine ⟨a * s + b * t, ⟨by nlinarith [hs.1, ht.1], by nlinarith [hs.2, ht.2]⟩, ?_⟩
  have hx1 : x = (a + b) • x := by rw [hab, one_smul]
  dsimp only
  calc x + (a * s + b * t) • (y - x)
      = (a + b) • x + (a * s + b * t) • (y - x) := by rw [← hx1]
    _ = (a • x + b • x) + ((a * s) • (y - x) + (b * t) • (y - x)) := by rw [add_smul, add_smul]
    _ = a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
        rw [smul_add, smul_add, mul_smul, mul_smul]; abel

/-- Mean-value Lipschitz bound on `fderiv ℝ (fderiv ℝ Φ)` avoiding depth-3 `Norm` synthesis. -/
lemma norm_sub_le_of_d3_bound_on_tube
    {p q : ℕ} {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {r M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hcd3 : ∀ w ∈ tube Φ r, ContDiffAt ℝ 3 Φ w)
    (hbd : ∀ w ∈ tube Φ r, ∀ u v h : EuclideanSpace ℝ (Fin p),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) w u v h‖ ≤ M₃ * ‖u‖ * ‖v‖ * ‖h‖)
    {x y : EuclideanSpace ℝ (Fin p)} (hx : x ∈ tube Φ (r / 2)) (hxy : ‖y - x‖ ≤ r / 2) :
    ‖fderiv ℝ (fderiv ℝ Φ) y - fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M₃ * ‖y - x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₃ (norm_nonneg _)) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hM₃ (norm_nonneg _)) (norm_nonneg _)) fun h => ?_
  change ‖(fderiv ℝ (fderiv ℝ Φ) y v) h - (fderiv ℝ (fderiv ℝ Φ) x v) h‖ ≤
    M₃ * ‖y - x‖ * ‖v‖ * ‖h‖
  let g : ℝ → EuclideanSpace ℝ (Fin q) := fun t => fderiv ℝ (fderiv ℝ Φ) (x + t • (y - x)) v h
  have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g
        (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x + t • (y - x)) (y - x) v h) (Set.Icc 0 1) t := by
    intro t ht
    set w := x + t • (y - x)
    have hp : w ∈ tube Φ r := segment_subset_tube hx hxy t ht
    have hcd_d2 := ((hcd3 w hp).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)
    have hd2_h : HasFDerivAt (fderiv ℝ (fderiv ℝ Φ)) (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) w) w := by
      convert (hcd_d2.differentiableAt (by norm_num)).hasFDerivAt
    have hconst_v : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin p) => v)
        (0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) w := hasFDerivAt_const v w
    have hconst_h : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin p) => h)
        (0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) w := hasFDerivAt_const h w
    have h1 := hd2_h.clm_apply hconst_v
    have h2 := h1.clm_apply hconst_h
    have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hc := h2.comp_hasDerivAt t hline
    refine (hc.congr_deriv ?_).hasDerivWithinAt
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
      zero_add, add_zero]
  have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) (x + t • (y - x)) (y - x) v h‖ ≤
        M₃ * ‖y - x‖ * ‖v‖ * ‖h‖ :=
    fun t ht => hbd _ (segment_subset_tube hx hxy t ht) (y - x) v h
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_d hg_bd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hEq : g 1 - g 0 = (fderiv ℝ (fderiv ℝ Φ) y v) h - (fderiv ℝ (fderiv ℝ Φ) x v) h := by
    simp only [g, one_smul, zero_smul, add_zero, add_sub_cancel]
  rw [hEq, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
  exact hmv

lemma norm_sub_fderiv_le_of_d2_on_tube
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Zero F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → F} {g : E → G} {r M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hcd : ∀ w ∈ tube Φ r, ContDiffAt ℝ 2 g w)
    (hbd : ∀ w ∈ tube Φ r, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ M₂)
    {x y : E} (hx : x ∈ tube Φ (r / 2)) (hxy : ‖y - x‖ ≤ r / 2) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ M₂ * ‖y - x‖ ^ 2 := by
  let h : ℝ → G := fun t => g (x + t • (y - x)) - t • fderiv ℝ g x (y - x)
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h
        (fderiv ℝ g (x + t • (y - x)) (y - x) - fderiv ℝ g x (y - x)) (Set.Icc 0 1) t := by
    intro t ht
    have hp : x + t • (y - x) ∈ tube Φ r := segment_subset_tube hx hxy t ht
    have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hg1 : HasDerivAt (fun s : ℝ => g (x + s • (y - x)))
        (fderiv ℝ g (x + t • (y - x)) (y - x)) t :=
      ((hcd _ hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hline
    have hg2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ g x (y - x)) (fderiv ℝ g x (y - x)) t := by
      simpa only [one_smul] using (hasDerivAt_id t).smul_const (fderiv ℝ g x (y - x))
    exact (hg1.sub hg2).hasDerivWithinAt
  have hh_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ g (x + t • (y - x)) (y - x) - fderiv ℝ g x (y - x)‖ ≤ M₂ * ‖y - x‖ ^ 2 := by
    intro t ht
    have hdist : ‖(x + t • (y - x)) - x‖ ≤ r / 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖y - x‖ ≤ 1 * (r / 2) := mul_le_mul ht.2 hxy (norm_nonneg _) zero_le_one
        _ = r / 2 := one_mul _
    have hfd_lip : ‖fderiv ℝ g (x + t • (y - x)) - fderiv ℝ g x‖ ≤
        M₂ * ‖(x + t • (y - x)) - x‖ :=
      norm_sub_le_of_fderiv_bound_on_tube
        (fun w hw => ((hcd w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        hbd hx hdist
    have hdt_le : ‖(x + t • (y - x)) - x‖ ≤ ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖y - x‖ := one_mul _
    calc ‖fderiv ℝ g (x + t • (y - x)) (y - x) - fderiv ℝ g x (y - x)‖
        = ‖(fderiv ℝ g (x + t • (y - x)) - fderiv ℝ g x) (y - x)‖ := by rfl
      _ ≤ ‖fderiv ℝ g (x + t • (y - x)) - fderiv ℝ g x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hfd_lip (norm_nonneg _)
      _ ≤ (M₂ * ‖y - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le hM₂) (norm_nonneg _)
      _ = M₂ * ‖y - x‖ ^ 2 := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hh_deriv hh_bd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hEq : h 1 - h 0 = g y - g x - fderiv ℝ g x (y - x) := by
    simp only [h, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]
    abel
  rw [hEq, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
  exact hmv

/-- Exact adjoint formula: `horizField Φ u θ = (fderiv ℝ Φ θ).adjoint u`. -/
lemma horizField_eq_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F) :
    horizField Φ u θ = (fderiv ℝ Φ θ).adjoint u := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_horizField_eq_inner_fderiv u hΦ v, ContinuousLinearMap.adjoint_inner_left]

/-- Exact derivative of `horizField Φ u`: `D(X_u)(θ)[v] = (D²Φ(θ)[v])* u`. -/
lemma fderiv_horizField_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (u : F) (v : E) :
    fderiv ℝ (horizField Φ u) θ v = (fderiv ℝ (fderiv ℝ Φ) θ v).adjoint u := by
  have hEv : horizField Φ u =ᶠ[nhds θ] fun x => (fderiv ℝ Φ x).adjoint u := by
    filter_upwards [hΦ.eventually (by norm_num)] with x hx
    exact horizField_eq_adjoint (hx.differentiableAt (by norm_num)) u
  let adjMap : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).toLinearIsometry.toContinuousLinearMap
  let evalU : (F →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E u
  have hfd_Φ : DifferentiableAt ℝ (fderiv ℝ Φ) θ :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun x => (fderiv ℝ Φ x).adjoint u)
      ((evalU.comp adjMap).comp (fderiv ℝ (fderiv ℝ Φ) θ)) θ :=
    (evalU.comp adjMap).hasFDerivAt.comp θ hfd_Φ.hasFDerivAt
  rw [hEv.fderiv_eq, hcomp.fderiv]
  rfl

/-- Component gradient descent field `F_a(θ) = DΦ(θ)ᵀ (a - Φ(θ))` for `ℓ_a(θ) = ½‖Φ(θ) - a‖²`. -/
noncomputable def compField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Φ : E → F) (a : F) (θ : E) : E :=
  (fderiv ℝ Φ θ).adjoint (a - Φ θ)

lemma compField_eq_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (a : F) :
    compField Φ a θ = horizField Φ (a - Φ θ) θ :=
  (horizField_eq_adjoint hΦ (a - Φ θ)).symm

lemma fderiv_compField_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a : F) (v : E) :
    fderiv ℝ (compField Φ a) θ v =
      (fderiv ℝ (fderiv ℝ Φ) θ v).adjoint (a - Φ θ) -
        (fderiv ℝ Φ θ).adjoint (fderiv ℝ Φ θ v) := by
  let adjMap : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).toLinearIsometry.toContinuousLinearMap
  have hfd_Φ : DifferentiableAt ℝ (fderiv ℝ Φ) θ :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun x => (fderiv ℝ Φ x).adjoint)
      (adjMap.comp (fderiv ℝ (fderiv ℝ Φ) θ)) θ :=
    adjMap.hasFDerivAt.comp θ hfd_Φ.hasFDerivAt
  have h2 : HasFDerivAt (fun x => a - Φ x) (-(fderiv ℝ Φ θ)) θ :=
    (hΦ.differentiableAt (by norm_num)).hasFDerivAt.const_sub a
  have hclm := h1.clm_apply h2
  rw [show compField Φ a = fun x => (fderiv ℝ Φ x).adjoint (a - Φ x) from rfl, hclm.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.neg_apply, map_neg, sub_eq_add_neg]
  abel

lemma norm_adjoint_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) : ‖L.adjoint‖ = ‖L‖ :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).norm_map L

/-! ### Section 2: Tubular Fiber Specification & Derived Geometry -/

/-- Exact regularity and coercivity assumptions of `D-ORDER-OBS` on a `C³` regular
zero-fiber manifold `M = Φ⁻¹(0)` with `C²` nearest-point projection `Π`. -/
structure TubularFiberSpec {p q : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (r M₁ M₂ M₃ P₁ P₂ κ : ℝ) : Prop where
  hr_pos : 0 < r
  hM₁_pos : 0 < M₁
  hM₂_pos : 0 < M₂
  hM₃_pos : 0 < M₃
  hP₁_pos : 0 < P₁
  hP₂_nn : 0 ≤ P₂
  hκ_pos : 0 < κ
  hΦ_cd : ∀ x ∈ tube Φ r, ContDiffAt ℝ 3 Φ x
  hPm_cd : ∀ x ∈ tube Φ r, ContDiffAt ℝ 2 Pmap x
  hPm_mem : ∀ x ∈ tube Φ r, Φ (Pmap x) = 0
  hPm_fix : ∀ z, Φ z = 0 → Pmap z = z
  hPm_nearest : ∀ x ∈ tube Φ r, ∀ z, Φ z = 0 → ‖x - Pmap x‖ ≤ ‖x - z‖
  hΦ_d1 : ∀ x ∈ tube Φ r, ‖fderiv ℝ Φ x‖ ≤ M₁
  hΦ_d2 : ∀ x ∈ tube Φ r, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M₂
  hΦ_d3 : ∀ x ∈ tube Φ r, ∀ u v w : EuclideanSpace ℝ (Fin p),
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x u v w‖ ≤ M₃ * ‖u‖ * ‖v‖ * ‖w‖
  hPm_d1 : ∀ x ∈ tube Φ r, ‖fderiv ℝ Pmap x‖ ≤ P₁
  hPm_d2 : ∀ x ∈ tube Φ r, ‖fderiv ℝ (fderiv ℝ Pmap) x‖ ≤ P₂
  hgram : ∀ z, Φ z = 0 → ∀ u, κ * ‖u‖ ^ 2 ≤ ‖horizField Φ u z‖ ^ 2

namespace TubularFiberSpec

variable {p q : ℕ}
variable {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
variable {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
variable {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}

lemma hΦ_cd2 (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ tube Φ r) : ContDiffAt ℝ 2 Φ x :=
  (h.hΦ_cd x hx).of_le (by norm_num)

lemma hΦ_diff (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ tube Φ r) : DifferentiableAt ℝ Φ x :=
  (h.hΦ_cd x hx).differentiableAt (by norm_num)

lemma hPm_diff (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ tube Φ r) : DifferentiableAt ℝ Pmap x :=
  (h.hPm_cd x hx).differentiableAt (by norm_num)

lemma surj_on_fiber (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    {z : EuclideanSpace ℝ (Fin p)} (hz : Φ z = 0) :
    Function.Surjective (fderiv ℝ Φ z) := by
  have hmem : z ∈ tube Φ r := mem_tube_of_zero hz h.hr_pos.le
  have hdz := h.hΦ_diff hmem
  have hinj : Function.Injective (fderiv ℝ Φ z).adjoint := by
    intro u v huv
    have h0 : (fderiv ℝ Φ z).adjoint (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsq := h.hgram z hz (u - v)
    rw [horizField_eq_adjoint hdz, h0, norm_zero, zero_pow (by norm_num)] at hsq
    have hnu : ‖u - v‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith [h.hκ_pos, sq_pos_of_pos hpos]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnu)
  -- In finite dimensions, injective adjoint implies surjective operator (via orthogonal complement).
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := LinearMap.range (fderiv ℝ Φ z).toLinearMap
  have hR_orth : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have h0 : (fderiv ℝ Φ z).adjoint u = 0 := by
      refine ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
      exact hu _ ⟨v, rfl⟩
    exact hinj (by simpa using h0)
  have hR_top : R = ⊤ := by
    have := Submodule.orthogonal_orthogonal R
    rw [hR_orth, Submodule.bot_orthogonal_eq_top] at this
    exact this.symm
  intro y
  have hy : y ∈ R := hR_top ▸ Submodule.mem_top
  exact hy

/-- Derived from `A35.nearestPoint_fderiv_eq_vertProj`: `DΠ(z) = P_{V_z}` on `M = Φ⁻¹(0)`. -/
lemma fderiv_proj_eq_vertProj (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    {z : EuclideanSpace ℝ (Fin p)} (hz : Φ z = 0) :
    fderiv ℝ Pmap z = (vertSpace Φ z).starProjection := by
  have hz_mem : z ∈ tube Φ r := mem_tube_of_zero hz h.hr_pos.le
  have hball_sub : Metric.ball z r ⊆ tube Φ r := fun x hx =>
    ⟨z, hz, (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le)⟩
  refine A35.nearestPoint_fderiv_eq_vertProj (h.hΦ_cd2 hz_mem) (h.surj_on_fiber hz)
    (h.hPm_fix z hz) (h.hPm_diff hz_mem) ?_ ⟨r, h.hr_pos, fun x hx y _ hy => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds z h.hr_pos] with x hx
    rw [h.hPm_mem x (hball_sub hx), hz]
  · exact h.hPm_nearest x (hball_sub hx) y (by rwa [hz] at hy)

lemma vertCoupling_eq_fderiv_proj (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    {z : EuclideanSpace ℝ (Fin p)} (hz : Φ z = 0) (u v : EuclideanSpace ℝ (Fin q)) :
    vertCoupling Φ z u v = fderiv ℝ Pmap z (fderiv ℝ (horizField Φ u) z (horizField Φ v z)) := by
  rw [h.fderiv_proj_eq_vertProj hz]; rfl

/-- Normal vector `x - Π x` is orthogonal to `V_{Π x}` (first-order optimality of nearest point). -/
lemma sub_proj_mem_vert_orth (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ tube Φ r) :
    x - Pmap x ∈ (vertSpace Φ (Pmap x))ᗮ := by
  have hz : Φ (Pmap x) = 0 := h.hPm_mem x hx
  have hdist : ‖x - Pmap x‖ ≤ r := by
    have ⟨z₀, hz₀, hxz₀⟩ := id hx
    exact le_trans (h.hPm_nearest x hx z₀ hz₀) hxz₀
  -- Wait: for `z = Π x`, take any curve `γ(t) = Π(z + t v)` with `Φ(γ(t)) = 0`, `γ'(0) = v` for `v ∈ V_z`.
  intro v hv
  have hmem_z : Pmap x ∈ tube Φ r := mem_tube_of_zero hz h.hr_pos.le
  let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t => Pmap (Pmap x + t • v)
  have hγ0 : γ 0 = Pmap x := by simp [γ, h.hPm_fix _ hz]
  have hline : HasDerivAt (fun t : ℝ => Pmap x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (Pmap x)
  have hγ_d : HasDerivAt γ (fderiv ℝ Pmap (Pmap x) v) 0 := by
    have hd : HasFDerivAt Pmap (fderiv ℝ Pmap (Pmap x)) (Pmap x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (h.hPm_diff hmem_z).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have hγ_vel : fderiv ℝ Pmap (Pmap x) v = v := by
    rw [h.fderiv_proj_eq_vertProj hz]
    exact vertProj_eq_self Φ (Pmap x) hv
  rw [hγ_vel] at hγ_d
  let f : ℝ → ℝ := fun t => ‖x - γ t‖ ^ 2
  have hf_d : HasDerivAt f (-2 * inner ℝ (x - Pmap x) v) 0 := by
    have hsub : HasDerivAt (fun t => x - γ t) (-v) 0 := hγ_d.const_sub x
    have hsq := hsub.inner ℝ hsub
    have hfeq : f = fun t => inner ℝ (x - γ t) (x - γ t) := by
      funext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [hfeq]
    convert hsq using 1
    rw [hγ0, inner_neg_left, inner_neg_right, real_inner_comm v (x - Pmap x)]
    ring
  have hf_min : IsLocalMin f 0 := by
    have hball : ∀ᶠ t : ℝ in nhds 0, Pmap x + t • v ∈ tube Φ r := by
      have ht : ∀ᶠ t : ℝ in nhds (0 : ℝ), ‖t • v‖ < r := by
        have hcont : Continuous (fun t : ℝ => ‖t • v‖) := by continuity
        have : ‖(0 : ℝ) • v‖ < r := by simpa using h.hr_pos
        exact (hcont.tendsto 0).eventually (gt_mem_nhds this)
      filter_upwards [ht] with t htn
      exact ⟨Pmap x, hz, by simpa [add_sub_cancel_left] using htn.le⟩
    filter_upwards [hball] with t htb
    show ‖x - γ 0‖ ^ 2 ≤ ‖x - γ t‖ ^ 2
    rw [hγ0]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.hPm_nearest x hx (γ t) (h.hPm_mem _ htb)) 2
  have h0 : -2 * inner ℝ (x - Pmap x) v = 0 := hf_min.hasDerivAt_eq_zero hf_d
  rw [real_inner_comm]
  linarith

/-- On `tube Φ r`, `‖x - Π x‖ ≤ (2 / √κ) ‖Φ x‖` whenever `r ≤ √κ / (2 M₂)`. -/
lemma norm_sub_proj_le_output (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hr_small : r ≤ Real.sqrt κ / (2 * M₂))
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ tube Φ r) :
    ‖x - Pmap x‖ ≤ (2 / Real.sqrt κ) * ‖Φ x‖ := by
  set z := Pmap x
  have hz : Φ z = 0 := h.hPm_mem x hx
  have hn_le : ‖x - z‖ ≤ r := by
    have ⟨z₀, hz₀, hxz₀⟩ := id hx
    exact le_trans (h.hPm_nearest x hx z₀ hz₀) hxz₀
  -- Because `x - z ∈ (ker DΦ(z))⊥ = range (DΦ(z)*)` (finite-dim), pick `u` with `DΦ(z)* u = x - z`.
  have hrange : x - z ∈ LinearMap.range ((fderiv ℝ Φ z).adjoint).toLinearMap := by
    have horth := h.sub_proj_mem_vert_orth hx
    have heq : LinearMap.range ((fderiv ℝ Φ z).adjoint).toLinearMap = (vertSpace Φ z)ᗮ := by
      have h1 : (LinearMap.range ((fderiv ℝ Φ z).adjoint).toLinearMap)ᗮ = vertSpace Φ z := by
        ext v; constructor
        · intro hv
          change fderiv ℝ Φ z v = 0
          refine ext_inner_left ℝ fun u => ?_
          rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
          exact hv _ ⟨u, rfl⟩
        · intro hv w ⟨u, hu⟩
          subst hu
          change inner ℝ ((fderiv ℝ Φ z).adjoint u) v = 0
          rw [ContinuousLinearMap.adjoint_inner_left, show fderiv ℝ Φ z v = 0 from hv, inner_zero_right]
      rw [← h1, Submodule.orthogonal_orthogonal]
    rw [heq]; exact horth
  rcases hrange with ⟨u, hu⟩
  have hu' : (fderiv ℝ Φ z).adjoint u = x - z := hu
  have hdz := h.hΦ_diff (mem_tube_of_zero hz h.hr_pos.le)
  have hu_bd : Real.sqrt κ * ‖u‖ ≤ ‖x - z‖ := by
    have hsq := h.hgram z hz u
    rw [horizField_eq_adjoint hdz, hu'] at hsq
    have h1 : (Real.sqrt κ * ‖u‖) ^ 2 = κ * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h.hκ_pos.le]
    nlinarith [Real.sqrt_nonneg κ, norm_nonneg u, norm_nonneg (x - z)]
  have hlin_lo : Real.sqrt κ * ‖x - z‖ ≤ ‖fderiv ℝ Φ z (x - z)‖ := by
    have hcs : ‖x - z‖ ^ 2 ≤ ‖u‖ * ‖fderiv ℝ Φ z (x - z)‖ := by
      calc ‖x - z‖ ^ 2 = inner ℝ (x - z) (x - z) := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ ((fderiv ℝ Φ z).adjoint u) (x - z) := by rw [hu']
        _ = inner ℝ u (fderiv ℝ Φ z (x - z)) := ContinuousLinearMap.adjoint_inner_left _ _ _
        _ ≤ ‖u‖ * ‖fderiv ℝ Φ z (x - z)‖ := real_inner_le_norm _ _
    have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr h.hκ_pos
    by_cases h0 : ‖x - z‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖x - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith [norm_nonneg (fderiv ℝ Φ z (x - z))]
  -- Quadratic Taylor bound from `z` to `x`: `‖Φ x - DΦ(z)(x - z)‖ ≤ M₂ ‖x - z‖²`.
  have hrem : ‖Φ x - Φ z - fderiv ℝ Φ z (x - z)‖ ≤ M₂ * ‖x - z‖ ^ 2 := by
    let hh : ℝ → EuclideanSpace ℝ (Fin q) := fun t => Φ (z + t • (x - z)) - t • fderiv ℝ Φ z (x - z)
    have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + t • (x - z) ∈ tube Φ r := fun t ⟨ht0, ht1⟩ =>
      ⟨z, hz, by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
        calc t * ‖x - z‖ ≤ 1 * r := mul_le_mul ht1 hn_le (norm_nonneg _) zero_le_one
          _ = r := one_mul _⟩
    have hh_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt hh
          (fderiv ℝ Φ (z + t • (x - z)) (x - z) - fderiv ℝ Φ z (x - z)) (Set.Icc 0 1) t := by
      intro t ht
      have hline : HasDerivAt (fun s : ℝ => z + s • (x - z)) (x - z) t := by
        simpa only [one_smul] using ((hasDerivAt_id t).smul_const (x - z)).const_add z
      have h1 := (h.hΦ_diff (hmem_seg t ht)).hasFDerivAt.comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ Φ z (x - z)) (fderiv ℝ Φ z (x - z)) t := by
        simpa only [one_smul] using (hasDerivAt_id t).smul_const _
      exact (h1.sub h2).hasDerivWithinAt
    have hh_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ Φ (z + t • (x - z)) (x - z) - fderiv ℝ Φ z (x - z)‖ ≤ M₂ * ‖x - z‖ ^ 2 := by
      intro t ht
      have hseg_conv := convex_segment_param z x
      have hseg_sub : (fun s : ℝ => z + s • (x - z)) '' Set.Icc 0 1 ⊆ tube Φ r := by
        rintro _ ⟨s, hs, rfl⟩; exact hmem_seg s hs
      have hz_mem : z ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, add_zero]⟩
      have ht_mem : z + t • (x - z) ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
        ⟨t, ht, rfl⟩
      have hlip := hseg_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fderiv ℝ Φ) (fun w hw => (((h.hΦ_cd2 (hseg_sub hw)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
        (fun w hw => h.hΦ_d2 w (hseg_sub hw))
        hz_mem ht_mem
      have hdt : ‖(z + t • (x - z)) - z‖ ≤ ‖x - z‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖x - z‖ ≤ 1 * ‖x - z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖x - z‖ := one_mul _
      calc ‖fderiv ℝ Φ (z + t • (x - z)) (x - z) - fderiv ℝ Φ z (x - z)‖
          = ‖(fderiv ℝ Φ (z + t • (x - z)) - fderiv ℝ Φ z) (x - z)‖ := rfl
        _ ≤ ‖fderiv ℝ Φ (z + t • (x - z)) - fderiv ℝ Φ z‖ * ‖x - z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * ‖(z + t • (x - z)) - z‖) * ‖x - z‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ ≤ (M₂ * ‖x - z‖) * ‖x - z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt h.hM₂_pos.le) (norm_nonneg _)
        _ = M₂ * ‖x - z‖ ^ 2 := by ring
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hh_d hh_bd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hEq : hh 1 - hh 0 = Φ x - Φ z - fderiv ℝ Φ z (x - z) := by
      simp only [hh, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]; abel
    rw [hEq, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
    exact hmv
  rw [hz, sub_zero] at hrem
  have htri : ‖fderiv ℝ Φ z (x - z)‖ - ‖Φ x‖ ≤ M₂ * ‖x - z‖ ^ 2 := by
    have := norm_sub_norm_le (fderiv ℝ Φ z (x - z)) (Φ x)
    rw [norm_sub_rev] at this
    linarith
  have hsmall : M₂ * ‖x - z‖ ≤ Real.sqrt κ / 2 := by
    calc M₂ * ‖x - z‖ ≤ M₂ * r := mul_le_mul_of_nonneg_left hn_le h.hM₂_pos.le
      _ ≤ M₂ * (Real.sqrt κ / (2 * M₂)) := mul_le_mul_of_nonneg_left hr_small h.hM₂_pos.le
      _ = Real.sqrt κ / 2 := by field_simp [h.hM₂_pos.ne']
  have hhalf : (Real.sqrt κ / 2) * ‖x - z‖ ≤ ‖Φ x‖ := by
    nlinarith [norm_nonneg (x - z)]
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr h.hκ_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
  linarith

/-- Uniform Gram coercivity on `tube Φ r` when `r ≤ √κ / (2 M₂)`. -/
lemma gram_lower_on_tube (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hr_small : r ≤ Real.sqrt κ / (2 * M₂))
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ tube Φ r) (u : EuclideanSpace ℝ (Fin q)) :
    (κ / 4) * ‖u‖ ^ 2 ≤ ‖horizField Φ u x‖ ^ 2 := by
  set z := Pmap x
  have hz : Φ z = 0 := h.hPm_mem x hx
  have hn_le : ‖x - z‖ ≤ r := by
    have ⟨z₀, hz₀, hxz₀⟩ := id hx
    exact le_trans (h.hPm_nearest x hx z₀ hz₀) hxz₀
  have hseg_conv := convex_segment_param z x
  have hseg_sub : (fun s : ℝ => z + s • (x - z)) '' Set.Icc 0 1 ⊆ tube Φ r := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨z, hz, by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
      calc s * ‖x - z‖ ≤ 1 * r := mul_le_mul hs1 hn_le (norm_nonneg _) zero_le_one
        _ = r := one_mul _⟩
  have hz_mem : z ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, add_zero]⟩
  have hx_mem : x ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [one_smul, add_sub_cancel]⟩
  have hlip : ‖fderiv ℝ Φ x - fderiv ℝ Φ z‖ ≤ M₂ * ‖x - z‖ :=
    hseg_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ Φ) (fun w hw => (((h.hΦ_cd2 (hseg_sub hw)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => h.hΦ_d2 w (hseg_sub hw))
      hz_mem hx_mem
  have hdiff_adj : ‖horizField Φ u x - horizField Φ u z‖ ≤ (Real.sqrt κ / 2) * ‖u‖ := by
    rw [horizField_eq_adjoint (h.hΦ_diff hx), horizField_eq_adjoint (h.hΦ_diff (mem_tube_of_zero hz h.hr_pos.le)),
      ← ContinuousLinearMap.sub_apply, ← map_sub]
    calc ‖(fderiv ℝ Φ x - fderiv ℝ Φ z).adjoint u‖
        ≤ ‖(fderiv ℝ Φ x - fderiv ℝ Φ z).adjoint‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Φ x - fderiv ℝ Φ z‖ * ‖u‖ := by rw [norm_adjoint_eq]
      _ ≤ (M₂ * ‖x - z‖) * ‖u‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ ≤ (M₂ * r) * ‖u‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn_le h.hM₂_pos.le) (norm_nonneg _)
      _ ≤ (Real.sqrt κ / 2) * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc M₂ * r ≤ M₂ * (Real.sqrt κ / (2 * M₂)) := mul_le_mul_of_nonneg_left hr_small h.hM₂_pos.le
            _ = Real.sqrt κ / 2 := by field_simp [h.hM₂_pos.ne']
  have hz_lo : Real.sqrt κ * ‖u‖ ≤ ‖horizField Φ u z‖ := by
    have hsq := h.hgram z hz u
    have h1 : (Real.sqrt κ * ‖u‖) ^ 2 = κ * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h.hκ_pos.le]
    nlinarith [Real.sqrt_nonneg κ, norm_nonneg u, norm_nonneg (horizField Φ u z)]
  have htri : ‖horizField Φ u z‖ - ‖horizField Φ u x‖ ≤ ‖horizField Φ u x - horizField Φ u z‖ := by
    have := norm_sub_norm_le (horizField Φ u z) (horizField Φ u x)
    rw [norm_sub_rev] at this; exact this
  have hx_lo : (Real.sqrt κ / 2) * ‖u‖ ≤ ‖horizField Φ u x‖ := by linarith
  have hsq : ((Real.sqrt κ / 2) * ‖u‖) ^ 2 = (κ / 4) * ‖u‖ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt h.hκ_pos.le]; ring
  have hpow : ((Real.sqrt κ / 2) * ‖u‖) ^ 2 ≤ ‖horizField Φ u x‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hx_lo 2
  linarith

lemma norm_compField_le (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ tube Φ r) (a : EuclideanSpace ℝ (Fin q)) :
    ‖compField Φ a x‖ ≤ M₁ * (‖a‖ + M₁ * r) := by
  rcases hx with ⟨z, hz, hxz⟩
  have hΦx : ‖Φ x‖ ≤ M₁ * r := by
    have hseg := convex_segment_param z x
    have hsub : (fun s : ℝ => z + s • (x - z)) '' Set.Icc 0 1 ⊆ tube Φ r := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨z, hz, by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
        calc s * ‖x - z‖ ≤ 1 * r := mul_le_mul hs1 hxz (norm_nonneg _) zero_le_one
          _ = r := one_mul _⟩
    have hz_mem : z ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, add_zero]⟩
    have hx_mem : x ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [one_smul, add_sub_cancel]⟩
    have hmv := hseg.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (h.hΦ_diff (hsub hw)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => h.hΦ_d1 w (hsub hw))
      hz_mem hx_mem
    simp only [hz, sub_zero] at hmv
    exact le_trans hmv (mul_le_mul_of_nonneg_left hxz h.hM₁_pos.le)
  have hsub_bd : ‖a - Φ x‖ ≤ ‖a‖ + M₁ * r := by linarith [norm_sub_le a (Φ x), hΦx]
  calc ‖compField Φ a x‖
      ≤ ‖(fderiv ℝ Φ x).adjoint‖ * ‖a - Φ x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ Φ x‖ * ‖a - Φ x‖ := by rw [norm_adjoint_eq]
    _ ≤ M₁ * (‖a‖ + M₁ * r) := mul_le_mul (h.hΦ_d1 x ⟨z, hz, hxz⟩) hsub_bd (norm_nonneg _) h.hM₁_pos.le

lemma norm_fderiv_compField_le (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ tube Φ r) (a : EuclideanSpace ℝ (Fin q)) :
    ‖fderiv ℝ (compField Φ a) x‖ ≤ M₂ * (‖a‖ + M₁ * r) + M₁ ^ 2 := by
  have hΦx : ‖Φ x‖ ≤ M₁ * r := by
    rcases hx with ⟨z, hz, hxz⟩
    have hseg := convex_segment_param z x
    have hsub : (fun s : ℝ => z + s • (x - z)) '' Set.Icc 0 1 ⊆ tube Φ r := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨z, hz, by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
        calc s * ‖x - z‖ ≤ 1 * r := mul_le_mul hs1 hxz (norm_nonneg _) zero_le_one
          _ = r := one_mul _⟩
    have hz_mem : z ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, add_zero]⟩
    have hx_mem : x ∈ (fun s : ℝ => z + s • (x - z)) '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [one_smul, add_sub_cancel]⟩
    have hmv := hseg.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (h.hΦ_diff (hsub hw)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => h.hΦ_d1 w (hsub hw))
      hz_mem hx_mem
    simp only [hz, sub_zero] at hmv
    exact le_trans hmv (mul_le_mul_of_nonneg_left hxz h.hM₁_pos.le)
  have hM₁ := h.hM₁_pos; have hM₂ := h.hM₂_pos; have hr := h.hr_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_compField_apply (h.hΦ_cd2 hx)]
  have h1 : ‖(fderiv ℝ (fderiv ℝ Φ) x v).adjoint (a - Φ x)‖ ≤ M₂ * (‖a‖ + M₁ * r) * ‖v‖ := by
    calc ‖(fderiv ℝ (fderiv ℝ Φ) x v).adjoint (a - Φ x)‖
        ≤ ‖(fderiv ℝ (fderiv ℝ Φ) x v).adjoint‖ * ‖a - Φ x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ Φ) x v‖ * ‖a - Φ x‖ := by rw [norm_adjoint_eq]
      _ ≤ (‖fderiv ℝ (fderiv ℝ Φ) x‖ * ‖v‖) * ‖a - Φ x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (M₂ * ‖v‖) * (‖a‖ + M₁ * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h.hΦ_d2 x hx) (norm_nonneg _))
            (le_trans (norm_sub_le _ _) (add_le_add le_rfl hΦx)) (norm_nonneg _) (by positivity)
      _ = M₂ * (‖a‖ + M₁ * r) * ‖v‖ := by ring
  have h2 : ‖(fderiv ℝ Φ x).adjoint (fderiv ℝ Φ x v)‖ ≤ M₁ ^ 2 * ‖v‖ := by
    calc ‖(fderiv ℝ Φ x).adjoint (fderiv ℝ Φ x v)‖
        ≤ ‖(fderiv ℝ Φ x).adjoint‖ * ‖fderiv ℝ Φ x v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Φ x‖ * ‖fderiv ℝ Φ x v‖ := by rw [norm_adjoint_eq]
      _ ≤ M₁ * (M₁ * ‖v‖) :=
          mul_le_mul (h.hΦ_d1 x hx)
            (le_trans (ContinuousLinearMap.le_opNorm _ _)
              (mul_le_mul_of_nonneg_right (h.hΦ_d1 x hx) (norm_nonneg _)))
            (norm_nonneg _) h.hM₁_pos.le
      _ = M₁ ^ 2 * ‖v‖ := by ring
  calc ‖(fderiv ℝ (fderiv ℝ Φ) x v).adjoint (a - Φ x) - (fderiv ℝ Φ x).adjoint (fderiv ℝ Φ x v)‖
      ≤ ‖(fderiv ℝ (fderiv ℝ Φ) x v).adjoint (a - Φ x)‖ +
          ‖(fderiv ℝ Φ x).adjoint (fderiv ℝ Φ x v)‖ := norm_sub_le _ _
    _ ≤ M₂ * (‖a‖ + M₁ * r) * ‖v‖ + M₁ ^ 2 * ‖v‖ := add_le_add h1 h2
    _ = (M₂ * (‖a‖ + M₁ * r) + M₁ ^ 2) * ‖v‖ := by ring

lemma norm_fderiv_compField_sub_le (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (a : EuclideanSpace ℝ (Fin q))
    {x y : EuclideanSpace ℝ (Fin p)} (hx : x ∈ tube Φ (r / 2)) (hxy : ‖y - x‖ ≤ r / 2) :
    ‖fderiv ℝ (compField Φ a) y - fderiv ℝ (compField Φ a) x‖ ≤
      (M₃ * (‖a‖ + M₁ * r) + 3 * M₁ * M₂) * ‖y - x‖ := by
  have hy : y ∈ tube Φ r := by simpa [add_halves] using mem_tube_of_dist_le hx hxy
  have hxr : x ∈ tube Φ r := by rcases hx with ⟨z, hz, hxz⟩; exact ⟨z, hz, by linarith [h.hr_pos]⟩
  have hΦ_lip : ‖Φ y - Φ x‖ ≤ M₁ * ‖y - x‖ :=
    norm_sub_le_of_fderiv_bound_on_tube (fun _ hw => h.hΦ_diff hw) h.hΦ_d1 hx hxy
  have hDΦ_lip : ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤ M₂ * ‖y - x‖ :=
    norm_sub_le_of_fderiv_bound_on_tube
      (fun _ hw => ((h.hΦ_cd2 hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      h.hΦ_d2 hx hxy
  have hD2Φ_lip : ‖fderiv ℝ (fderiv ℝ Φ) y - fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M₃ * ‖y - x‖ :=
    norm_sub_le_of_d3_bound_on_tube h.hM₃_pos.le h.hΦ_cd h.hΦ_d3 hx hxy
  have hΦy : ‖Φ y‖ ≤ M₁ * r := by
    rcases hy with ⟨z, hz, hyz⟩
    have hseg := convex_segment_param z y
    have hsub : (fun s : ℝ => z + s • (y - z)) '' Set.Icc 0 1 ⊆ tube Φ r := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨z, hz, by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
        calc s * ‖y - z‖ ≤ 1 * r := mul_le_mul hs1 hyz (norm_nonneg _) zero_le_one
          _ = r := one_mul _⟩
    have hz_mem : z ∈ (fun s : ℝ => z + s • (y - z)) '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [zero_smul, add_zero]⟩
    have hy_mem : y ∈ (fun s : ℝ => z + s • (y - z)) '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [one_smul, add_sub_cancel]⟩
    have hmv := hseg.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (h.hΦ_diff (hsub hw)).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => h.hΦ_d1 w (hsub hw))
      hz_mem hy_mem
    simp only [hz, sub_zero] at hmv
    exact le_trans hmv (mul_le_mul_of_nonneg_left hyz h.hM₁_pos.le)
  have hM₁ := h.hM₁_pos; have hM₂ := h.hM₂_pos; have hM₃ := h.hM₃_pos; have hr := h.hr_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.sub_apply,
    fderiv_compField_apply (h.hΦ_cd2 hy), fderiv_compField_apply (h.hΦ_cd2 hxr)]
  let e1 := (fderiv ℝ (fderiv ℝ Φ) y v - fderiv ℝ (fderiv ℝ Φ) x v).adjoint (a - Φ y)
  let e2 := (fderiv ℝ (fderiv ℝ Φ) x v).adjoint (Φ y - Φ x)
  let e3 := (fderiv ℝ Φ y - fderiv ℝ Φ x).adjoint (fderiv ℝ Φ y v)
  let e4 := (fderiv ℝ Φ x).adjoint ((fderiv ℝ Φ y - fderiv ℝ Φ x) v)
  have hsplit :
      ((fderiv ℝ (fderiv ℝ Φ) y v).adjoint (a - Φ y) - (fderiv ℝ Φ y).adjoint (fderiv ℝ Φ y v)) -
        ((fderiv ℝ (fderiv ℝ Φ) x v).adjoint (a - Φ x) - (fderiv ℝ Φ x).adjoint (fderiv ℝ Φ x v)) =
      (e1 - e2) - (e3 + e4) := by
    dsimp only [e1, e2, e3, e4]
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [hsplit]
  have t1 : ‖e1‖ ≤ M₃ * (‖a‖ + M₁ * r) * ‖y - x‖ * ‖v‖ := by
    calc ‖e1‖
        ≤ ‖(fderiv ℝ (fderiv ℝ Φ) y v - fderiv ℝ (fderiv ℝ Φ) x v).adjoint‖ * ‖a - Φ y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(fderiv ℝ (fderiv ℝ Φ) y - fderiv ℝ (fderiv ℝ Φ) x) v‖ * ‖a - Φ y‖ := by
          rw [norm_adjoint_eq]; rfl
      _ ≤ (‖fderiv ℝ (fderiv ℝ Φ) y - fderiv ℝ (fderiv ℝ Φ) x‖ * ‖v‖) * (‖a‖ + M₁ * r) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _)
            (le_trans (norm_sub_le _ _) (add_le_add le_rfl hΦy)) (norm_nonneg _) (by positivity)
      _ ≤ ((M₃ * ‖y - x‖) * ‖v‖) * (‖a‖ + M₁ * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD2Φ_lip (norm_nonneg _)) (by positivity)
      _ = M₃ * (‖a‖ + M₁ * r) * ‖y - x‖ * ‖v‖ := by ring
  have t2 : ‖e2‖ ≤ M₁ * M₂ * ‖y - x‖ * ‖v‖ := by
    calc ‖e2‖
        ≤ ‖fderiv ℝ (fderiv ℝ Φ) x v‖ * ‖Φ y - Φ x‖ := by
          rw [← norm_adjoint_eq]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖v‖) * (M₁ * ‖y - x‖) :=
          mul_le_mul (le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (h.hΦ_d2 x hxr) (norm_nonneg _))) hΦ_lip (norm_nonneg _) (by positivity)
      _ = M₁ * M₂ * ‖y - x‖ * ‖v‖ := by ring
  have t3 : ‖e3‖ ≤ M₁ * M₂ * ‖y - x‖ * ‖v‖ := by
    calc ‖e3‖
        ≤ ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ * ‖fderiv ℝ Φ y v‖ := by
          rw [← norm_adjoint_eq]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖y - x‖) * (M₁ * ‖v‖) :=
          mul_le_mul hDΦ_lip (le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (h.hΦ_d1 y hy) (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = M₁ * M₂ * ‖y - x‖ * ‖v‖ := by ring
  have t4 : ‖e4‖ ≤ M₁ * M₂ * ‖y - x‖ * ‖v‖ := by
    calc ‖e4‖
        ≤ ‖fderiv ℝ Φ x‖ * ‖(fderiv ℝ Φ y - fderiv ℝ Φ x) v‖ := by
          rw [← norm_adjoint_eq]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * ((M₂ * ‖y - x‖) * ‖v‖) :=
          mul_le_mul (h.hΦ_d1 x hxr) (le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right hDΦ_lip (norm_nonneg _))) (norm_nonneg _) hM₁.le
      _ = M₁ * M₂ * ‖y - x‖ * ‖v‖ := by ring
  calc ‖(e1 - e2) - (e3 + e4)‖
      ≤ ‖e1 - e2‖ + ‖e3 + e4‖ := norm_sub_le _ _
    _ ≤ (‖e1‖ + ‖e2‖) + (‖e3‖ + ‖e4‖) := add_le_add (norm_sub_le _ _) (norm_add_le _ _)
    _ ≤ (M₃ * (‖a‖ + M₁ * r) * ‖y - x‖ * ‖v‖ + M₁ * M₂ * ‖y - x‖ * ‖v‖) +
          (M₁ * M₂ * ‖y - x‖ * ‖v‖ + M₁ * M₂ * ‖y - x‖ * ‖v‖) :=
        add_le_add (add_le_add t1 t2) (add_le_add t3 t4)
    _ = (M₃ * (‖a‖ + M₁ * r) + 3 * M₁ * M₂) * ‖y - x‖ * ‖v‖ := by ring

lemma vertCoupling_norm_le (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    {z : EuclideanSpace ℝ (Fin p)} (hz : Φ z = 0) (u v : EuclideanSpace ℝ (Fin q)) :
    ‖vertCoupling Φ z u v‖ ≤ P₁ * M₂ * M₁ * ‖u‖ * ‖v‖ := by
  have hzm : z ∈ tube Φ r := mem_tube_of_zero hz h.hr_pos.le
  rw [h.vertCoupling_eq_fderiv_proj hz, fderiv_horizField_apply (h.hΦ_cd2 hzm), horizField_eq_adjoint (h.hΦ_diff hzm)]
  have hv_bd : ‖(fderiv ℝ Φ z).adjoint v‖ ≤ M₁ * ‖v‖ := by
    calc ‖(fderiv ℝ Φ z).adjoint v‖
        ≤ ‖(fderiv ℝ Φ z).adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Φ z‖ * ‖v‖ := by rw [norm_adjoint_eq]
      _ ≤ M₁ * ‖v‖ := mul_le_mul_of_nonneg_right (h.hΦ_d1 z hzm) (norm_nonneg _)
  calc ‖fderiv ℝ Pmap z ((fderiv ℝ (fderiv ℝ Φ) z ((fderiv ℝ Φ z).adjoint v)).adjoint u)‖
      ≤ P₁ * ‖(fderiv ℝ (fderiv ℝ Φ) z ((fderiv ℝ Φ z).adjoint v)).adjoint u‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (h.hPm_d1 z hzm) (norm_nonneg _))
    _ ≤ P₁ * (M₂ * (M₁ * ‖v‖) * ‖u‖) := by
        refine mul_le_mul_of_nonneg_left ?_ h.hP₁_pos.le
        calc ‖(fderiv ℝ (fderiv ℝ Φ) z ((fderiv ℝ Φ z).adjoint v)).adjoint u‖
            ≤ ‖(fderiv ℝ (fderiv ℝ Φ) z ((fderiv ℝ Φ z).adjoint v)).adjoint‖ * ‖u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (fderiv ℝ Φ) z ((fderiv ℝ Φ z).adjoint v)‖ * ‖u‖ := by rw [norm_adjoint_eq]
          _ ≤ (‖fderiv ℝ (fderiv ℝ Φ) z‖ * ‖(fderiv ℝ Φ z).adjoint v‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (M₂ * (M₁ * ‖v‖)) * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (h.hΦ_d2 z hzm) hv_bd (norm_nonneg _) h.hM₂_pos.le) (norm_nonneg _)
    _ = P₁ * M₂ * M₁ * ‖u‖ * ‖v‖ := by ring

set_option maxHeartbeats 400000 in
lemma vertCoupling_global_lip (h : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (u v : EuclideanSpace ℝ (Fin q))
    {z₁ z₂ : EuclideanSpace ℝ (Fin p)} (hz₁ : Φ z₁ = 0) (hz₂ : Φ z₂ = 0) :
    ‖vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v‖ ≤
      ((P₂ * M₂ * M₁ + P₁ * M₃ * M₁ + P₁ * M₂ ^ 2) + 4 * P₁ * M₂ * M₁ / r) *
        ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
  have hP₁ := h.hP₁_pos; have hP₂ := h.hP₂_nn
  have hM₁ := h.hM₁_pos; have hM₂ := h.hM₂_pos; have hM₃ := h.hM₃_pos
  by_cases hfar : r / 2 ≤ ‖z₂ - z₁‖
  · have hb1 := h.vertCoupling_norm_le hz₁ u v
    have hb2 := h.vertCoupling_norm_le hz₂ u v
    have h1 : ‖vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v‖ ≤
        2 * (P₁ * M₂ * M₁ * ‖u‖ * ‖v‖) := by
      linarith [norm_sub_le (vertCoupling Φ z₂ u v) (vertCoupling Φ z₁ u v)]
    have h2 : 2 * (P₁ * M₂ * M₁ * ‖u‖ * ‖v‖) ≤ (4 * P₁ * M₂ * M₁ / r) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
      have : 2 ≤ 4 / r * ‖z₂ - z₁‖ := by
        have hmul : r ≤ 2 * ‖z₂ - z₁‖ := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ h.hr_pos]; linarith
      have hc : 0 ≤ P₁ * M₂ * M₁ * ‖u‖ * ‖v‖ := by positivity
      calc 2 * (P₁ * M₂ * M₁ * ‖u‖ * ‖v‖)
          ≤ (4 / r * ‖z₂ - z₁‖) * (P₁ * M₂ * M₁ * ‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_right this hc
        _ = (4 * P₁ * M₂ * M₁ / r) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by ring
    have hextra : 0 ≤ (P₂ * M₂ * M₁ + P₁ * M₃ * M₁ + P₁ * M₂ ^ 2) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
      positivity
    linarith
  · push_neg at hfar
    have hz₁_half : z₁ ∈ tube Φ (r / 2) := mem_tube_of_zero hz₁ (by linarith [h.hr_pos])
    have hz₁m : z₁ ∈ tube Φ r := mem_tube_of_zero hz₁ h.hr_pos.le
    have hz₂m : z₂ ∈ tube Φ r := mem_tube_of_zero hz₂ h.hr_pos.le
    have hDPm_lip : ‖fderiv ℝ Pmap z₂ - fderiv ℝ Pmap z₁‖ ≤ P₂ * ‖z₂ - z₁‖ :=
      norm_sub_le_of_fderiv_bound_on_tube
        (fun _ hw => ((h.hPm_cd _ hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        h.hPm_d2 hz₁_half hfar.le
    have hDΦ_lip : ‖fderiv ℝ Φ z₂ - fderiv ℝ Φ z₁‖ ≤ M₂ * ‖z₂ - z₁‖ :=
      norm_sub_le_of_fderiv_bound_on_tube
        (fun _ hw => ((h.hΦ_cd2 hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        h.hΦ_d2 hz₁_half hfar.le
    have hD2Φ_lip : ‖fderiv ℝ (fderiv ℝ Φ) z₂ - fderiv ℝ (fderiv ℝ Φ) z₁‖ ≤ M₃ * ‖z₂ - z₁‖ :=
      norm_sub_le_of_d3_bound_on_tube hM₃.le h.hΦ_cd h.hΦ_d3 hz₁_half hfar.le
    set w₁ := fderiv ℝ (horizField Φ u) z₁ (horizField Φ v z₁)
    set w₂ := fderiv ℝ (horizField Φ u) z₂ (horizField Φ v z₂)
    have hw₁_bd : ‖w₁‖ ≤ M₂ * M₁ * ‖u‖ * ‖v‖ := by
      dsimp only [w₁]
      rw [fderiv_horizField_apply (h.hΦ_cd2 hz₁m), horizField_eq_adjoint (h.hΦ_diff hz₁m)]
      have hv₁_bd : ‖(fderiv ℝ Φ z₁).adjoint v‖ ≤ M₁ * ‖v‖ := by
        calc ‖(fderiv ℝ Φ z₁).adjoint v‖
            ≤ ‖(fderiv ℝ Φ z₁).adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Φ z₁‖ * ‖v‖ := by rw [norm_adjoint_eq]
          _ ≤ M₁ * ‖v‖ := mul_le_mul_of_nonneg_right (h.hΦ_d1 z₁ hz₁m) (norm_nonneg _)
      calc ‖(fderiv ℝ (fderiv ℝ Φ) z₁ ((fderiv ℝ Φ z₁).adjoint v)).adjoint u‖
          ≤ ‖fderiv ℝ (fderiv ℝ Φ) z₁ ((fderiv ℝ Φ z₁).adjoint v)‖ * ‖u‖ := by
            rw [← norm_adjoint_eq]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * (M₁ * ‖v‖)) * ‖u‖ := mul_le_mul_of_nonneg_right
            (le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul (h.hΦ_d2 z₁ hz₁m) hv₁_bd (norm_nonneg _) hM₂.le))
            (norm_nonneg _)
        _ = M₂ * M₁ * ‖u‖ * ‖v‖ := by ring
    have hw_lip : ‖w₂ - w₁‖ ≤ (M₃ * M₁ + M₂ ^ 2) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
      dsimp only [w₁, w₂]
      rw [fderiv_horizField_apply (h.hΦ_cd2 hz₂m), fderiv_horizField_apply (h.hΦ_cd2 hz₁m),
        horizField_eq_adjoint (h.hΦ_diff hz₂m), horizField_eq_adjoint (h.hΦ_diff hz₁m)]
      set v₁ := (fderiv ℝ Φ z₁).adjoint v
      set v₂ := (fderiv ℝ Φ z₂).adjoint v
      have hv₂_bd : ‖v₂‖ ≤ M₁ * ‖v‖ := by
        calc ‖v₂‖ ≤ ‖(fderiv ℝ Φ z₂).adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Φ z₂‖ * ‖v‖ := by rw [norm_adjoint_eq]
          _ ≤ M₁ * ‖v‖ := mul_le_mul_of_nonneg_right (h.hΦ_d1 z₂ hz₂m) (norm_nonneg _)
      have hv_lip : ‖v₂ - v₁‖ ≤ M₂ * ‖v‖ * ‖z₂ - z₁‖ := by
        change ‖(fderiv ℝ Φ z₂).adjoint v - (fderiv ℝ Φ z₁).adjoint v‖ ≤ _
        rw [← ContinuousLinearMap.sub_apply, ← map_sub]
        calc ‖(fderiv ℝ Φ z₂ - fderiv ℝ Φ z₁).adjoint v‖
            ≤ ‖(fderiv ℝ Φ z₂ - fderiv ℝ Φ z₁).adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Φ z₂ - fderiv ℝ Φ z₁‖ * ‖v‖ := by rw [norm_adjoint_eq]
          _ ≤ (M₂ * ‖z₂ - z₁‖) * ‖v‖ := mul_le_mul_of_nonneg_right hDΦ_lip (norm_nonneg _)
          _ = M₂ * ‖v‖ * ‖z₂ - z₁‖ := by ring
      let d2z₁ := fderiv ℝ (fderiv ℝ Φ) z₁
      let d2z₂ := fderiv ℝ (fderiv ℝ Φ) z₂
      let t_a := ((d2z₂ - d2z₁) v₂).adjoint u
      let t_b := (d2z₁ (v₂ - v₁)).adjoint u
      have hsp : (d2z₂ v₂).adjoint u - (d2z₁ v₁).adjoint u = t_a + t_b := by
        dsimp only [t_a, t_b]
        have hta : ((d2z₂ - d2z₁) v₂).adjoint u = (d2z₂ v₂).adjoint u - (d2z₁ v₂).adjoint u := by
          rw [ContinuousLinearMap.sub_apply, map_sub, ContinuousLinearMap.sub_apply]
        have htb : (d2z₁ (v₂ - v₁)).adjoint u = (d2z₁ v₂).adjoint u - (d2z₁ v₁).adjoint u := by
          rw [map_sub, map_sub, ContinuousLinearMap.sub_apply]
        rw [hta, htb]; abel
      rw [show (fderiv ℝ (fderiv ℝ Φ) z₂ v₂).adjoint u - (fderiv ℝ (fderiv ℝ Φ) z₁ v₁).adjoint u =
        t_a + t_b from hsp]
      have ha : ‖t_a‖ ≤ M₃ * M₁ * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
        calc ‖t_a‖
            ≤ ‖((d2z₂ - d2z₁) v₂).adjoint‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖(d2z₂ - d2z₁) v₂‖ * ‖u‖ := by rw [norm_adjoint_eq]
          _ ≤ ((M₃ * ‖z₂ - z₁‖) * (M₁ * ‖v‖)) * ‖u‖ := mul_le_mul_of_nonneg_right
              (le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul hD2Φ_lip hv₂_bd (norm_nonneg _) (by positivity)))
              (norm_nonneg _)
          _ = M₃ * M₁ * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by ring
      have hb : ‖t_b‖ ≤ M₂ ^ 2 * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
        calc ‖t_b‖
            ≤ ‖(d2z₁ (v₂ - v₁)).adjoint‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖d2z₁ (v₂ - v₁)‖ * ‖u‖ := by rw [norm_adjoint_eq]
          _ ≤ (M₂ * (M₂ * ‖v‖ * ‖z₂ - z₁‖)) * ‖u‖ := mul_le_mul_of_nonneg_right
              (le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul (h.hΦ_d2 z₁ hz₁m) hv_lip (norm_nonneg _) hM₂.le))
              (norm_nonneg _)
          _ = M₂ ^ 2 * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by ring
      calc ‖t_a + t_b‖ ≤ ‖t_a‖ + ‖t_b‖ := norm_add_le t_a t_b
        _ ≤ M₃ * M₁ * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ + M₂ ^ 2 * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := add_le_add ha hb
        _ = (M₃ * M₁ + M₂ ^ 2) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by ring
    rw [h.vertCoupling_eq_fderiv_proj hz₂, h.vertCoupling_eq_fderiv_proj hz₁]
    let p_a := (fderiv ℝ Pmap z₂ - fderiv ℝ Pmap z₁) w₁
    let p_b := fderiv ℝ Pmap z₂ (w₂ - w₁)
    have hsp : fderiv ℝ Pmap z₂ w₂ - fderiv ℝ Pmap z₁ w₁ = p_a + p_b := by
      dsimp only [p_a, p_b]; simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [hsp]
    have h1 : ‖p_a‖ ≤ P₂ * M₂ * M₁ * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
      calc ‖p_a‖ ≤ ‖fderiv ℝ Pmap z₂ - fderiv ℝ Pmap z₁‖ * ‖w₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (P₂ * ‖z₂ - z₁‖) * (M₂ * M₁ * ‖u‖ * ‖v‖) := mul_le_mul hDPm_lip hw₁_bd (norm_nonneg _) (mul_nonneg hP₂ (norm_nonneg _))
        _ = P₂ * M₂ * M₁ * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by ring
    have h2 : ‖p_b‖ ≤ P₁ * (M₃ * M₁ + M₂ ^ 2) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
      calc ‖p_b‖ ≤ P₁ * ‖w₂ - w₁‖ := le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (h.hPm_d1 z₂ hz₂m) (norm_nonneg _))
        _ ≤ P₁ * ((M₃ * M₁ + M₂ ^ 2) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖) := mul_le_mul_of_nonneg_left hw_lip hP₁.le
        _ = P₁ * (M₃ * M₁ + M₂ ^ 2) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by ring
    have hextra : 0 ≤ (4 * P₁ * M₂ * M₁ / r) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
      have hr := h.hr_pos; positivity
    calc ‖p_a + p_b‖ ≤ ‖p_a‖ + ‖p_b‖ := norm_add_le p_a p_b
      _ ≤ P₂ * M₂ * M₁ * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ + P₁ * (M₃ * M₁ + M₂ ^ 2) * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := add_le_add h1 h2
      _ ≤ _ := by linarith

end TubularFiberSpec

/-! ### Section 3: Unprojected Euler Epoch, Slow Drift Field & One-Epoch Expansion -/

/-- Recursive iterates of one unprojected Euler epoch `θ_{k, j}` (`0 ≤ j ≤ N`). -/
noncomputable def epochIter {p q N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (a : Fin N → EuclideanSpace ℝ (Fin q)) (η : ℝ) (π : Equiv.Perm (Fin N))
    (θ : EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => θ
  | j + 1 =>
    if hj : j < N then
      epochIter Φ a η π θ j + η • compField Φ (a (π ⟨j, hj⟩)) (epochIter Φ a η π θ j)
    else
      epochIter Φ a η π θ j

/-- One complete **unprojected** Euler epoch `θ_{k+1} = θ_{k, N}` (zero projection!). -/
noncomputable def eulerEpoch {p q N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (a : Fin N → EuclideanSpace ℝ (Fin q)) (η : ℝ) (π : Equiv.Perm (Fin N))
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  epochIter Φ a η π θ N

/-- Multi-epoch unprojected trajectory `θ_k(ω)` driven by epoch permutations `ω : Fin K → S_N`. -/
noncomputable def epochTraj {p q N K : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (a : Fin N → EuclideanSpace ℝ (Fin q)) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (ω : Fin K → Equiv.Perm (Fin N)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => θ₀
  | k + 1 =>
    if hk : k < K then
      eulerEpoch Φ a η (ω ⟨k, hk⟩) (epochTraj Φ a η θ₀ ω k)
    else
      epochTraj Φ a η θ₀ ω k

lemma epochTraj_prefixMeas {p q N K : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (a : Fin N → EuclideanSpace ℝ (Fin q)) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    PrefixMeas k (fun ω : Fin K → Equiv.Perm (Fin N) => epochTraj Φ a η θ₀ ω k) := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro ω ω' h
    simp only [epochTraj]
    by_cases hk : k < K
    · simp only [hk, ↓reduceDIte]
      exact congrArg₂ (eulerEpoch Φ a η) (h ⟨k, hk⟩ (Nat.lt_succ_self k))
        (ih ω ω' (fun j hj => h j (Nat.lt_succ_of_lt hj)))
    · simp only [hk, ↓reduceDIte]
      exact ih ω ω' (fun j hj => h j (by omega))

/-- Realized single-epoch holonomy drift term for permutation `π`. -/
noncomputable def orderDriftTerm {p q N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (a : Fin N → EuclideanSpace ℝ (Fin q)) (π : Equiv.Perm (Fin N))
    (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  -(2⁻¹ : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) -
    ∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingMinus Φ z (a (π pr.1)) (a (π pr.2)) else 0

/-- Exact expected slow vector field `b_ν(z) = -½ ∑_i S_z⁺(a_i, a_i) - 𝔼_{π∼ν} ∑_{i<j} S_z⁻(a_{π(i)}, a_{π(j)})`. -/
noncomputable def orderDrift {p q N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (a : Fin N → EuclideanSpace ℝ (Fin q)) (ν : Equiv.Perm (Fin N) → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∑ π : Equiv.Perm (Fin N), ν π • orderDriftTerm Φ a π z

/-- Exact algebraic identity: under `∑ i, a i = 0`,
`∑_{i < j} S_z(a_{π(j)}, a_{π(i)}) = orderDriftTerm Φ a π z`. -/
lemma sum_pair_vertCoupling_eq_orderDriftTerm {p q N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {z : EuclideanSpace ℝ (Fin p)} (hΦ : ContDiffAt ℝ 2 Φ z)
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    (π : Equiv.Perm (Fin N)) :
    (∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCoupling Φ z (a (π pr.2)) (a (π pr.1)) else 0) =
      orderDriftTerm Φ a π z := by
  -- Bilinearity of `vertCoupling Φ z` in both arguments.
  have hadd_L : ∀ u₁ u₂ v, vertCoupling Φ z (u₁ + u₂) v = vertCoupling Φ z u₁ v + vertCoupling Φ z u₂ v := by
    intro u₁ u₂ v
    have hfd : ∀ w, fderiv ℝ (horizField Φ w) z = fun h => (fderiv ℝ (fderiv ℝ Φ) z h).adjoint w := by
      intro w; funext h; exact fderiv_horizField_apply hΦ w h
    unfold vertCoupling vertProj rawCoupling
    rw [congrFun (hfd (u₁ + u₂)) _, congrFun (hfd u₁) _, congrFun (hfd u₂) _, map_add, map_add]
  have hzero_L : ∀ v, vertCoupling Φ z 0 v = 0 := by
    intro v; unfold vertCoupling vertProj rawCoupling
    rw [fderiv_horizField_apply hΦ 0, map_zero, map_zero]
  have hsum_L : ∀ (s : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin q)) v,
      vertCoupling Φ z (∑ i ∈ s, f i) v = ∑ i ∈ s, vertCoupling Φ z (f i) v := by
    intro s f v
    induction s using Finset.cons_induction with
    | empty => simpa using hzero_L v
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, hadd_L, ih]
  have hadd_R : ∀ u v₁ v₂, vertCoupling Φ z u (v₁ + v₂) = vertCoupling Φ z u v₁ + vertCoupling Φ z u v₂ := by
    intro u v₁ v₂
    have hX : horizField Φ (v₁ + v₂) z = horizField Φ v₁ z + horizField Φ v₂ z := by
      rw [horizField_eq_adjoint (hΦ.differentiableAt (by norm_num)),
        horizField_eq_adjoint (hΦ.differentiableAt (by norm_num)),
        horizField_eq_adjoint (hΦ.differentiableAt (by norm_num)), map_add]
    unfold vertCoupling vertProj rawCoupling
    rw [hX, map_add, map_add]
  have hzero_R : ∀ u, vertCoupling Φ z u 0 = 0 := by
    intro u
    have hX : horizField Φ 0 z = 0 := by
      rw [horizField_eq_adjoint (hΦ.differentiableAt (by norm_num)), map_zero]
    unfold vertCoupling vertProj rawCoupling
    rw [hX, map_zero, map_zero]
  have hsum_R : ∀ u (s : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin q)),
      vertCoupling Φ z u (∑ i ∈ s, f i) = ∑ i ∈ s, vertCoupling Φ z u (f i) := by
    intro u s f
    induction s using Finset.cons_induction with
    | empty => simpa using hzero_R u
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, hadd_R, ih]
  have hdecomp : ∀ u v,
      vertCoupling Φ z v u = vertCouplingPlus Φ z u v - vertCouplingMinus Φ z u v := by
    intro u v; unfold vertCouplingPlus vertCouplingMinus
    rw [← smul_sub]
    have : (vertCoupling Φ z u v + vertCoupling Φ z v u) - (vertCoupling Φ z u v - vertCoupling Φ z v u) =
        (2 : ℝ) • vertCoupling Φ z v u := by module
    rw [this, smul_smul]; norm_num
  have hplus_symm : ∀ u v, vertCouplingPlus Φ z u v = vertCouplingPlus Φ z v u := by
    intro u v; unfold vertCouplingPlus; rw [add_comm]
  have hplus_sum_zero : ∑ pr : Fin N × Fin N, vertCouplingPlus Φ z (a pr.1) (a pr.2) = 0 := by
    unfold vertCouplingPlus
    rw [← Finset.smul_sum, Finset.sum_add_distrib]
    have h1 : ∑ pr : Fin N × Fin N, vertCoupling Φ z (a pr.1) (a pr.2) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only
      rw [← hsum_R (a i) Finset.univ a, hsum0, hzero_R]
    have h2 : ∑ pr : Fin N × Fin N, vertCoupling Φ z (a pr.2) (a pr.1) = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only
      rw [← hsum_R (a j) Finset.univ a, hsum0, hzero_R]
    rw [h1, h2, add_zero, smul_zero]
  have hplus_pair :
      (∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) =
        -(2⁻¹ : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) := by
    have hperm : ∑ pr : Fin N × Fin N, vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) = 0 := by
      have := (Equiv.prodCongr π π).sum_comp (fun pr : Fin N × Fin N => vertCouplingPlus Φ z (a pr.1) (a pr.2))
      simpa [hplus_sum_zero] using this
    have hdiag : ∑ i : Fin N, vertCouplingPlus Φ z (a (π i)) (a (π i)) =
        ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) :=
      Equiv.sum_comp π (fun i => vertCouplingPlus Φ z (a i) (a i))
    have htri : ∀ pr : Fin N × Fin N,
        vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) =
          (if pr.1 < pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) +
          (if pr.2 < pr.1 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) +
          (if pr.1 = pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) := by
      intro ⟨i, j⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le, ne_of_lt hlt]
      · simp
      · simp [hgt, not_lt.mpr hgt.le, ne_of_gt hgt]
    have hswap :
        (∑ pr : Fin N × Fin N, if pr.2 < pr.1 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) =
          ∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0 := by
      rw [← (Equiv.prodComm (Fin N) (Fin N)).sum_comp]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      simp [hplus_symm]
    have hdiag' :
        (∑ pr : Fin N × Fin N, if pr.1 = pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) =
          ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) := by
      rw [Fintype.sum_prod_type]
      simp [hdiag]
    set Slt := ∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0
    have h2S : (2 : ℝ) • Slt + ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) = 0 := by
      calc (2 : ℝ) • Slt + ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i)
          = (Slt + Slt) + ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) := by rw [two_smul]
        _ = ∑ pr : Fin N × Fin N, vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) := by
            have hsum_tri := Finset.sum_congr rfl (fun pr (_ : pr ∈ (Finset.univ : Finset (Fin N × Fin N))) => htri pr)
            rw [hsum_tri, Finset.sum_add_distrib, Finset.sum_add_distrib, hswap, hdiag']
        _ = 0 := hperm
    have hS : (2 : ℝ) • Slt = - ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) :=
      eq_neg_of_add_eq_zero_left h2S
    calc Slt = (2⁻¹ : ℝ) • ((2 : ℝ) • Slt) := by rw [smul_smul]; norm_num
      _ = (2⁻¹ : ℝ) • (- ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i)) := by rw [hS]
      _ = -(2⁻¹ : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (a i) (a i) := by rw [smul_neg, neg_smul]
  calc (∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCoupling Φ z (a (π pr.2)) (a (π pr.1)) else 0)
      = ∑ pr : Fin N × Fin N,
          ((if pr.1 < pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) -
           (if pr.1 < pr.2 then vertCouplingMinus Φ z (a (π pr.1)) (a (π pr.2)) else 0)) := by
        refine Finset.sum_congr rfl fun pr _ => ?_
        split_ifs
        · exact hdecomp _ _
        · simp
    _ = (∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingPlus Φ z (a (π pr.1)) (a (π pr.2)) else 0) -
          (∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingMinus Φ z (a (π pr.1)) (a (π pr.2)) else 0) :=
        Finset.sum_sub_distrib _ _
    _ = orderDriftTerm Φ a π z := by rw [hplus_pair]; rfl

set_option maxHeartbeats 3000000 in
/-- Exact 1-epoch Taylor expansion + normal contraction + projected fiber step bundled cleanly. -/
lemma eulerEpoch_expansion {p q N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}
    (hspec : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hN : 1 ≤ N) (hr_small : r ≤ Real.sqrt κ / (2 * M₂))
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    {A : ℝ} (hA : ∀ i : Fin N, ‖a i‖ ≤ A) (hA0 : 0 ≤ A) :
    ∃ (C_Φ C_n C_R η_ep : ℝ), 0 < C_Φ ∧ 0 < C_n ∧ 4 * C_Φ / ((N : ℝ) * κ) ≤ C_n ∧ 0 < C_R ∧ 0 < η_ep ∧
      (∀ η : ℝ, 0 < η → η ≤ η_ep → (N : ℝ) * (κ / 4) * η < 1) ∧
      (∀ (η : ℝ) (π : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin p)),
        0 < η → η ≤ η_ep → x ∈ tube Φ (r / 2) → ‖eulerEpoch Φ a η π x - x‖ ≤ r / 2) ∧
      (∀ (η : ℝ) (π : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin p)),
        0 < η → η ≤ η_ep → x ∈ tube Φ (r / 2) →
        ‖Φ (eulerEpoch Φ a η π x)‖ ≤ (1 - (N : ℝ) * (κ / 4) * η) * ‖Φ x‖ + C_Φ * η ^ 2) ∧
      (∀ (η : ℝ) (π : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin p)),
        0 < η → η ≤ η_ep → x ∈ tube Φ (r / 2) →
        ‖Φ x‖ ≤ C_n * η →
        ‖Pmap (eulerEpoch Φ a η π x) - Pmap x - η ^ 2 • orderDriftTerm Φ a π (Pmap x)‖ ≤ C_R * η ^ 3) := by
  let B₀ : ℝ := M₁ * (A + M₁ * r)
  let B₁ : ℝ := M₂ * (A + M₁ * r) + M₁ ^ 2
  let B₂ : ℝ := M₃ * (A + M₁ * r) + 3 * M₁ * M₂
  have hB₀ : 0 ≤ B₀ := by have := hspec.hM₁_pos; have := hspec.hr_pos; positivity
  have hB₁ : 0 ≤ B₁ := by have := hspec.hM₁_pos; have := hspec.hM₂_pos; have := hspec.hr_pos; positivity
  have hB₂ : 0 ≤ B₂ := by have := hspec.hM₁_pos; have := hspec.hM₂_pos; have := hspec.hM₃_pos; have := hspec.hr_pos; positivity
  let C_ep : ℝ := (N : ℝ) ^ 3 * (B₁ ^ 2 * B₀ + B₂ * B₀ ^ 2)
  let C_Φ : ℝ := M₁ * ((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) + M₂ * ((N : ℝ) * B₀) ^ 2
  let C_n : ℝ := 4 * C_Φ / ((N : ℝ) * κ) + 1
  let K_n : ℝ := (2 / Real.sqrt κ) * C_n
  let C_Δ : ℝ := (N : ℝ) * M₁ * C_n + (N : ℝ) ^ 2 * B₁ * B₀ + C_ep
  let C_R : ℝ :=
    P₂ * C_Δ ^ 2 + P₂ * K_n * C_Δ +
    P₁ * (N : ℝ) * M₂ * K_n * C_n +
    P₁ * (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) +
    P₁ * C_ep
  let η_ep : ℝ :=
    min (r / (2 * ((N : ℝ) * B₀ + 1)))
      (min (1 / (2 * ((N : ℝ) * M₁ ^ 2 + 1)))
        (min (1 / ((N : ℝ) * κ + 1))
          (min (r / (2 * (K_n + 1)))
            (min (r / (2 * (C_Δ + 1))) 1))))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM₁ : 0 < M₁ := hspec.hM₁_pos
  have hM₂ : 0 < M₂ := hspec.hM₂_pos
  have hM₃ : 0 < M₃ := hspec.hM₃_pos
  have hP₁ : 0 < P₁ := hspec.hP₁_pos
  have hP₂ : 0 ≤ P₂ := hspec.hP₂_nn
  have hκ : 0 < κ := hspec.hκ_pos
  have hr : 0 < r := hspec.hr_pos
  have hCep : 0 ≤ C_ep := by dsimp only [C_ep]; positivity
  have hCΦ_nn : 0 ≤ C_Φ := by dsimp only [C_Φ]; positivity
  have hCn_pos : 0 < C_n := by dsimp only [C_n]; positivity
  have hKn_nn : 0 ≤ K_n := by dsimp only [K_n]; positivity
  have hCΔ_nn : 0 ≤ C_Δ := by dsimp only [C_Δ]; positivity
  have hη_ep_pos : 0 < η_ep := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) zero_lt_one))))
  have hη_step_le : ∀ η, 0 < η → η ≤ η_ep → (N : ℝ) * B₀ * η ≤ r / 2 := by
    intro η hη0 hη1
    have h1 : η ≤ r / (2 * ((N : ℝ) * B₀ + 1)) := le_trans hη1 (min_le_left _ _)
    have h2 : (N : ℝ) * B₀ * η ≤ ((N : ℝ) * B₀ + 1) * (r / (2 * ((N : ℝ) * B₀ + 1))) :=
      mul_le_mul (by linarith) h1 hη0.le (by positivity)
    have h3 : ((N : ℝ) * B₀ + 1) * (r / (2 * ((N : ℝ) * B₀ + 1))) = r / 2 := by
      field_simp [show (N : ℝ) * B₀ + 1 ≠ 0 by positivity]
    linarith
  have hη_gram : ∀ η, 0 < η → η ≤ η_ep → (N : ℝ) * M₁ ^ 2 * η ≤ 1 / 2 := by
    intro η hη0 hη1
    have h1 : η ≤ 1 / (2 * ((N : ℝ) * M₁ ^ 2 + 1)) :=
      le_trans hη1 (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : (N : ℝ) * M₁ ^ 2 * η ≤ ((N : ℝ) * M₁ ^ 2 + 1) * (1 / (2 * ((N : ℝ) * M₁ ^ 2 + 1))) :=
      mul_le_mul (by linarith) h1 hη0.le (by positivity)
    have h3 : ((N : ℝ) * M₁ ^ 2 + 1) * (1 / (2 * ((N : ℝ) * M₁ ^ 2 + 1))) = 1 / 2 := by
      field_simp [show (N : ℝ) * M₁ ^ 2 + 1 ≠ 0 by positivity]
    linarith
  have hη_κ : ∀ η, 0 < η → η ≤ η_ep → (N : ℝ) * (κ / 4) * η < 1 := by
    intro η hη0 hη1
    have h1 : η ≤ 1 / ((N : ℝ) * κ + 1) :=
      le_trans hη1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 : (N : ℝ) * κ * η < 1 := by
      have hm : (N : ℝ) * κ * η ≤ (N : ℝ) * κ / ((N : ℝ) * κ + 1) := by
        simpa [mul_one_div] using mul_le_mul_of_nonneg_left h1 (mul_nonneg hN_pos.le hκ.le)
      have hlt : (N : ℝ) * κ / ((N : ℝ) * κ + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    nlinarith
  have hη_Kn : ∀ η, 0 < η → η ≤ η_ep → K_n * η ≤ r / 2 := by
    intro η hη0 hη1
    have h1 : η ≤ r / (2 * (K_n + 1)) :=
      le_trans hη1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hKn1 : 0 < K_n + 1 := by linarith
    have h2 : K_n * η ≤ (K_n + 1) * (r / (2 * (K_n + 1))) :=
      mul_le_mul (by linarith) h1 hη0.le hKn1.le
    have h3 : (K_n + 1) * (r / (2 * (K_n + 1))) = r / 2 := by
      field_simp [hKn1.ne']
    linarith
  have hη_Δ : ∀ η, 0 < η → η ≤ η_ep → C_Δ * η ^ 2 ≤ r / 2 := by
    intro η hη0 hη1
    have hη_le1 : η ≤ 1 :=
      le_trans hη1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
    have h1 : η ≤ r / (2 * (C_Δ + 1)) :=
      le_trans hη1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
    have hsq : η ^ 2 ≤ η := by rw [sq]; exact mul_le_of_le_one_right hη0.le hη_le1
    have hCΔ1 : 0 < C_Δ + 1 := by linarith
    have h2 : C_Δ * η ≤ (C_Δ + 1) * (r / (2 * (C_Δ + 1))) :=
      mul_le_mul (by linarith) h1 hη0.le hCΔ1.le
    have h3 : (C_Δ + 1) * (r / (2 * (C_Δ + 1))) = r / 2 := by
      field_simp [hCΔ1.ne']
    calc C_Δ * η ^ 2 ≤ C_Δ * η := mul_le_mul_of_nonneg_left hsq hCΔ_nn
      _ ≤ r / 2 := by linarith
  have hη_le1 : ∀ η, η ≤ η_ep → η ≤ 1 := fun η hη1 =>
    le_trans hη1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  -- First prove iterate bounds & 2nd-order Taylor expansion of `eulerEpoch`!
  have hiter_dist : ∀ (η : ℝ) (π : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin p)),
      0 < η → η ≤ η_ep → x ∈ tube Φ (r / 2) →
      ∀ j ≤ N, ‖epochIter Φ a η π x j - x‖ ≤ (j : ℝ) * B₀ * η := by
    intro η π x hη0 hη1 hx j
    induction j with
    | zero => intro _; simp [epochIter]
    | succ j ih =>
      intro hjN
      have hj : j < N := by omega
      have hih := ih hj.le
      have hxj_dist : ‖epochIter Φ a η π x j - x‖ ≤ r / 2 := by
        calc ‖epochIter Φ a η π x j - x‖ ≤ (j : ℝ) * B₀ * η := hih
          _ ≤ (N : ℝ) * B₀ * η := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hB₀) hη0.le
          _ ≤ r / 2 := hη_step_le η hη0 hη1
      have hxj_tube : epochIter Φ a η π x j ∈ tube Φ r := by
        simpa [add_halves] using mem_tube_of_dist_le hx hxj_dist
      have hF_bd : ‖compField Φ (a (π ⟨j, hj⟩)) (epochIter Φ a η π x j)‖ ≤ B₀ := by
        refine le_trans (hspec.norm_compField_le hxj_tube _) ?_
        have := hA (π ⟨j, hj⟩); dsimp only [B₀]; nlinarith
      simp only [epochIter, hj, ↓reduceDIte]
      set dx := epochIter Φ a η π x j - x
      set step := compField Φ (a (π ⟨j, hj⟩)) (epochIter Φ a η π x j)
      calc ‖epochIter Φ a η π x j + η • step - x‖
          = ‖dx + η • step‖ := by dsimp only [dx]; abel_nf
        _ ≤ ‖dx‖ + ‖η • step‖ := norm_add_le dx (η • step)
        _ = ‖dx‖ + η * ‖step‖ := by rw [norm_smul, Real.norm_of_nonneg hη0.le]
        _ ≤ (j : ℝ) * B₀ * η + η * B₀ := add_le_add hih (mul_le_mul_of_nonneg_left hF_bd hη0.le)
        _ = ((j + 1 : ℕ) : ℝ) * B₀ * η := by push_cast; ring
  have hcomp_diff : ∀ (u : EuclideanSpace ℝ (Fin q)) (w : EuclideanSpace ℝ (Fin p)),
      w ∈ tube Φ r → DifferentiableAt ℝ (compField Φ u) w := by
    intro u w hw
    let adjMap : (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q)) →L[ℝ]
        (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
    have h1 : DifferentiableAt ℝ (fun y => (fderiv ℝ Φ y).adjoint) w :=
      adjMap.differentiableAt.comp w (((hspec.hΦ_cd2 hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have h2 : DifferentiableAt ℝ (fun y => u - Φ y) w := (hspec.hΦ_diff hw).const_sub _
    exact h1.clm_apply h2
  have hiter_lin : ∀ (η : ℝ) (π : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin p)),
      0 < η → η ≤ η_ep → x ∈ tube Φ (r / 2) →
      ∀ j ≤ N,
        ‖epochIter Φ a η π x j - x -
            η • ∑ i : Fin N, (if i.val < j then compField Φ (a (π i)) x else 0)‖ ≤
          (j : ℝ) ^ 2 * B₁ * B₀ * η ^ 2 := by
    intro η π x hη0 hη1 hx j
    induction j with
    | zero =>
      intro _
      simp only [epochIter, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, smul_zero,
        sub_self, norm_zero, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, le_refl]
    | succ j ih =>
      intro hjN
      have hj : j < N := by omega
      have hih := ih hj.le
      have hxj_dist : ‖epochIter Φ a η π x j - x‖ ≤ (j : ℝ) * B₀ * η := hiter_dist η π x hη0 hη1 hx j hj.le
      have hxj_r2 : ‖epochIter Φ a η π x j - x‖ ≤ r / 2 :=
        le_trans hxj_dist (le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hB₀) hη0.le) (hη_step_le η hη0 hη1))
      have hF_lip : ‖compField Φ (a (π ⟨j, hj⟩)) (epochIter Φ a η π x j) -
          compField Φ (a (π ⟨j, hj⟩)) x‖ ≤ B₁ * ‖epochIter Φ a η π x j - x‖ := by
        refine norm_sub_le_of_fderiv_bound_on_tube
          (fun w hw => hcomp_diff _ w hw)
          (fun w hw => le_trans (hspec.norm_fderiv_compField_le hw _) ?_) hx hxj_r2
        have := hA (π ⟨j, hj⟩); dsimp only [B₁]; nlinarith
      have hsum_split :
          (∑ i : Fin N, if i.val < j + 1 then compField Φ (a (π i)) x else 0) =
            (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) +
              compField Φ (a (π ⟨j, hj⟩)) x := by
        have : ∀ i : Fin N,
            (if i.val < j + 1 then compField Φ (a (π i)) x else 0) =
              (if i.val < j then compField Φ (a (π i)) x else 0) +
                (if i = ⟨j, hj⟩ then compField Φ (a (π i)) x else 0) := by
          intro i
          by_cases hi : i = ⟨j, hj⟩
          · subst hi; simp
          · have hne : i.val ≠ j := fun hh => hi (Fin.ext hh)
            by_cases hlt : i.val < j
            · simp [hlt, show i.val < j + 1 by omega, hi]
            · simp [hlt, show ¬ i.val < j + 1 by omega, hi]
        simp_rw [this]
        simp [Finset.sum_add_distrib]
      simp only [epochIter, hj, ↓reduceDIte]
      rw [hsum_split, smul_add]
      set prev := epochIter Φ a η π x j - x -
        η • ∑ i : Fin N, (if i.val < j then compField Φ (a (π i)) x else 0)
      set diff := compField Φ (a (π ⟨j, hj⟩)) (epochIter Φ a η π x j) -
        compField Φ (a (π ⟨j, hj⟩)) x
      have hsp :
          epochIter Φ a η π x j + η • compField Φ (a (π ⟨j, hj⟩)) (epochIter Φ a η π x j) - x -
            (η • ∑ i : Fin N, (if i.val < j then compField Φ (a (π i)) x else 0) +
              η • compField Φ (a (π ⟨j, hj⟩)) x) = prev + η • diff := by
        dsimp only [prev, diff]; rw [smul_sub]; abel
      rw [hsp]
      calc ‖prev + η • diff‖
          ≤ ‖prev‖ + ‖η • diff‖ := norm_add_le prev (η • diff)
        _ = ‖prev‖ + η * ‖diff‖ := by rw [norm_smul, Real.norm_of_nonneg hη0.le]
        _ ≤ (j : ℝ) ^ 2 * B₁ * B₀ * η ^ 2 + η * (B₁ * ((j : ℝ) * B₀ * η)) :=
            add_le_add hih (mul_le_mul_of_nonneg_left (le_trans hF_lip (mul_le_mul_of_nonneg_left hxj_dist hB₁)) hη0.le)
        _ = ((j : ℝ) ^ 2 + (j : ℝ)) * B₁ * B₀ * η ^ 2 := by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * B₁ * B₀ * η ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            push_cast; nlinarith [mul_nonneg hB₁ hB₀]
  have hsum_F_eq : ∀ (x : EuclideanSpace ℝ (Fin p)) (π : Equiv.Perm (Fin N)),
      (∑ i : Fin N, compField Φ (a (π i)) x) = -(N : ℝ) • (fderiv ℝ Φ x).adjoint (Φ x) := by
    intro x π
    have h1 : ∀ i : Fin N, compField Φ (a (π i)) x =
        (fderiv ℝ Φ x).adjoint (a (π i)) - (fderiv ℝ Φ x).adjoint (Φ x) :=
      fun i => map_sub _ _ _
    simp_rw [h1, Finset.sum_sub_distrib, ← map_sum, Equiv.sum_comp π a, hsum0, map_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, zero_sub, ← Nat.cast_smul_eq_nsmul ℝ]
    simp [neg_smul]
  have htaylor2 : ∀ (η : ℝ) (π : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin p)),
      0 < η → η ≤ η_ep → x ∈ tube Φ (r / 2) →
      ‖eulerEpoch Φ a η π x - x -
          ((-(N : ℝ) * η) • (fderiv ℝ Φ x).adjoint (Φ x) +
            η ^ 2 • ∑ pr : Fin N × Fin N,
              if pr.1 < pr.2 then fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0)‖ ≤
        C_ep * η ^ 3 := by
    intro η π x hη0 hη1 hx
    have hxr : x ∈ tube Φ r := by rcases hx with ⟨z, hz, hxz⟩; exact ⟨z, hz, by linarith [hspec.hr_pos]⟩
    have hstep_err : ∀ j ≤ N,
        ‖epochIter Φ a η π x j - x -
            (η • (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) +
              η ^ 2 • ∑ pr : Fin N × Fin N,
                if pr.1 < pr.2 ∧ pr.2.val < j then
                  fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x)
                else 0)‖ ≤
          (j : ℝ) ^ 3 * (B₁ ^ 2 * B₀ + B₂ * B₀ ^ 2) * η ^ 3 := by
      intro j
      induction j with
      | zero => intro _; simp [epochIter]
      | succ j ih =>
        intro hjN
        have hj : j < N := by omega
        have hih := ih hj.le
        set xj := epochIter Φ a η π x j
        set Fj := compField Φ (a (π ⟨j, hj⟩))
        have hxj_dist : ‖xj - x‖ ≤ (j : ℝ) * B₀ * η := hiter_dist η π x hη0 hη1 hx j hj.le
        have hxj_r2 : ‖xj - x‖ ≤ r / 2 :=
          le_trans hxj_dist (le_trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hB₀) hη0.le) (hη_step_le η hη0 hη1))
        have hFj_t2 : ‖Fj xj - Fj x - fderiv ℝ Fj x (xj - x)‖ ≤ B₂ * ‖xj - x‖ ^ 2 := by
          let gg : ℝ → EuclideanSpace ℝ (Fin p) := fun t => Fj (x + t • (xj - x)) - t • fderiv ℝ Fj x (xj - x)
          have hgg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              HasDerivWithinAt gg
                (fderiv ℝ Fj (x + t • (xj - x)) (xj - x) - fderiv ℝ Fj x (xj - x)) (Set.Icc 0 1) t := by
            intro t ht
            have hp : x + t • (xj - x) ∈ tube Φ r := segment_subset_tube hx hxj_r2 t ht
            have hline : HasDerivAt (fun s : ℝ => x + s • (xj - x)) (xj - x) t := by
              simpa only [one_smul] using ((hasDerivAt_id t).smul_const (xj - x)).const_add x
            have h1 := (hcomp_diff (a (π ⟨j, hj⟩)) (x + t • (xj - x)) hp).hasFDerivAt.comp_hasDerivAt t hline
            have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ Fj x (xj - x)) (fderiv ℝ Fj x (xj - x)) t := by
              simpa only [one_smul] using (hasDerivAt_id t).smul_const _
            exact (h1.sub h2).hasDerivWithinAt
          have hgg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ‖fderiv ℝ Fj (x + t • (xj - x)) (xj - x) - fderiv ℝ Fj x (xj - x)‖ ≤ B₂ * ‖xj - x‖ ^ 2 := by
            intro t ht
            have hdt : ‖(x + t • (xj - x)) - x‖ ≤ ‖xj - x‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
              calc t * ‖xj - x‖ ≤ 1 * ‖xj - x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                _ = ‖xj - x‖ := one_mul _
            have hlip := hspec.norm_fderiv_compField_sub_le (a (π ⟨j, hj⟩)) hx (le_trans hdt hxj_r2)
            have hlip' : ‖fderiv ℝ Fj (x + t • (xj - x)) - fderiv ℝ Fj x‖ ≤ B₂ * ‖xj - x‖ := by
              have hAa : ‖a (π ⟨j, hj⟩)‖ ≤ A := hA (π ⟨j, hj⟩)
              have hcoef_le : M₃ * (‖a (π ⟨j, hj⟩)‖ + M₁ * r) + 3 * M₁ * M₂ ≤ B₂ := by
                have := mul_le_mul_of_nonneg_left (add_le_add_right hAa (M₁ * r)) hspec.hM₃_pos.le
                dsimp only [B₂]; linarith
              calc _ ≤ (M₃ * (‖a (π ⟨j, hj⟩)‖ + M₁ * r) + 3 * M₁ * M₂) * ‖(x + t • (xj - x)) - x‖ := hlip
                _ ≤ B₂ * ‖xj - x‖ := mul_le_mul hcoef_le hdt (norm_nonneg _) hB₂
            calc ‖(fderiv ℝ Fj (x + t • (xj - x)) - fderiv ℝ Fj x) (xj - x)‖
                ≤ ‖fderiv ℝ Fj (x + t • (xj - x)) - fderiv ℝ Fj x‖ * ‖xj - x‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (B₂ * ‖xj - x‖) * ‖xj - x‖ := mul_le_mul_of_nonneg_right hlip' (norm_nonneg _)
              _ = B₂ * ‖xj - x‖ ^ 2 := by ring
          have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
            hgg_d hgg_bd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          have hEq : gg 1 - gg 0 = Fj xj - Fj x - fderiv ℝ Fj x (xj - x) := by
            simp only [gg, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel]; abel
          rw [hEq, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
          exact hmv
        have hDF_lin := hiter_lin η π x hη0 hη1 hx j hj.le
        have hDF_bd : ‖fderiv ℝ Fj x‖ ≤ B₁ := by
          refine le_trans (hspec.norm_fderiv_compField_le hxr _) ?_
          have hAa : ‖a (π ⟨j, hj⟩)‖ ≤ A := hA (π ⟨j, hj⟩)
          have := mul_le_mul_of_nonneg_left (add_le_add_right hAa (M₁ * r)) hspec.hM₂_pos.le
          dsimp only [B₁]; linarith
        have hpair_split :
            (∑ pr : Fin N × Fin N, if pr.1 < pr.2 ∧ pr.2.val < j + 1 then
                fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0) =
              (∑ pr : Fin N × Fin N, if pr.1 < pr.2 ∧ pr.2.val < j then
                fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0) +
              fderiv ℝ Fj x (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) := by
          rw [map_sum]
          have h2 : (∑ i : Fin N, fderiv ℝ Fj x (if i.val < j then compField Φ (a (π i)) x else 0)) =
              ∑ pr : Fin N × Fin N, if pr.1 < pr.2 ∧ pr.2 = ⟨j, hj⟩ then
                fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single ⟨j, hj⟩]
            · by_cases hlt : i.val < j
              · simp only [hlt, show i < ⟨j, hj⟩ from hlt, and_true, ↓reduceIte, Fj]
              · simp only [hlt, show ¬ i < ⟨j, hj⟩ from hlt, false_and, ↓reduceIte, map_zero]
            · intro k _ hkne; simp only [hkne, and_false, ↓reduceIte]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          have h2' : (∑ i : Fin N, fderiv ℝ Fj x (if i.val < j then compField Φ (a (π i)) x else 0)) =
              ∑ i : Fin N, if i.val < j then fderiv ℝ Fj x (compField Φ (a (π i)) x) else 0 :=
            Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          rw [h2', ← h2', h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ⟨i, k⟩ _ => ?_
          by_cases hlt : i < k
          · by_cases hk : k.val < j
            · have hne : k ≠ ⟨j, hj⟩ := fun hh => by rw [hh] at hk; exact Nat.lt_irrefl j hk
              simp [hlt, hk, show k.val < j + 1 by omega, hne]
            · by_cases hkeq : k = ⟨j, hj⟩
              · subst hkeq; simp [hlt]
              · have hkne : k.val ≠ j := fun hh => hkeq (Fin.ext hh)
                have hk1 : ¬ k.val < j + 1 := by omega
                simp [hlt, hk, hk1, hkeq]
          · simp [hlt]
        have hsum1_split :
            (∑ i : Fin N, if i.val < j + 1 then compField Φ (a (π i)) x else 0) =
              (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) + Fj x := by
          have : ∀ i : Fin N,
              (if i.val < j + 1 then compField Φ (a (π i)) x else 0) =
                (if i.val < j then compField Φ (a (π i)) x else 0) +
                  (if i = ⟨j, hj⟩ then compField Φ (a (π i)) x else 0) := by
            intro i
            by_cases hi : i = ⟨j, hj⟩
            · subst hi; simp
            · have hne : i.val ≠ j := fun hh => hi (Fin.ext hh)
              by_cases hlt : i.val < j
              · simp [hlt, show i.val < j + 1 by omega, hi]
              · simp [hlt, show ¬ i.val < j + 1 by omega, hi]
          simp_rw [this]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fj]
        simp only [epochIter, hj, ↓reduceDIte]
        rw [hsum1_split, hpair_split, smul_add, smul_add]
        have hsp :
            xj + η • Fj xj - x -
              ((η • (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) + η • Fj x) +
                ((η ^ 2 • ∑ pr : Fin N × Fin N, if pr.1 < pr.2 ∧ pr.2.val < j then
                    fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0) +
                  η ^ 2 • fderiv ℝ Fj x (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0))) =
            (xj - x -
              (η • (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) +
                η ^ 2 • ∑ pr : Fin N × Fin N, if pr.1 < pr.2 ∧ pr.2.val < j then
                    fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0)) +
            η • (Fj xj - Fj x - fderiv ℝ Fj x (xj - x)) +
            η • fderiv ℝ Fj x (xj - x - η • ∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) := by
          have hlin : η • fderiv ℝ Fj x (xj - x - η • ∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) =
              η • fderiv ℝ Fj x (xj - x) -
              η ^ 2 • fderiv ℝ Fj x (∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0) := by
            rw [map_sub, map_smul, smul_sub, smul_smul, sq]
          rw [hlin, smul_sub, smul_sub]
          abel
        rw [hsp]
        have hterm2 : ‖η • (Fj xj - Fj x - fderiv ℝ Fj x (xj - x))‖ ≤
            ((j : ℝ) ^ 2 * B₂ * B₀ ^ 2) * η ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg hη0.le]
          calc η * ‖Fj xj - Fj x - fderiv ℝ Fj x (xj - x)‖
              ≤ η * (B₂ * ((j : ℝ) * B₀ * η) ^ 2) :=
                mul_le_mul_of_nonneg_left (le_trans hFj_t2 (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hxj_dist 2) hB₂)) hη0.le
            _ = (j : ℝ) ^ 2 * B₂ * B₀ ^ 2 * η ^ 3 := by ring
        have hterm3 : ‖η • fderiv ℝ Fj x (xj - x -
            η • ∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0)‖ ≤
            ((j : ℝ) ^ 2 * B₁ ^ 2 * B₀) * η ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg hη0.le]
          calc η * ‖fderiv ℝ Fj x (xj - x - η • ∑ i : Fin N, if i.val < j then compField Φ (a (π i)) x else 0)‖
              ≤ η * (B₁ * ((j : ℝ) ^ 2 * B₁ * B₀ * η ^ 2)) :=
                mul_le_mul_of_nonneg_left (le_trans (ContinuousLinearMap.le_opNorm _ _)
                  (mul_le_mul hDF_bd hDF_lin (norm_nonneg _) hB₁)) hη0.le
            _ = (j : ℝ) ^ 2 * B₁ ^ 2 * B₀ * η ^ 3 := by ring
        have htri := le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add hih hterm2)) hterm3)
        have hcoef : (j : ℝ) ^ 3 + (j : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 3 := by push_cast; nlinarith
        have hpos_coef : 0 ≤ (B₁ ^ 2 * B₀ + B₂ * B₀ ^ 2) * η ^ 3 := by positivity
        refine le_trans htri ?_
        calc ((j : ℝ) ^ 3 * (B₁ ^ 2 * B₀ + B₂ * B₀ ^ 2) * η ^ 3) +
              ((j : ℝ) ^ 2 * B₂ * B₀ ^ 2 * η ^ 3) + ((j : ℝ) ^ 2 * B₁ ^ 2 * B₀ * η ^ 3)
            = ((j : ℝ) ^ 3 + (j : ℝ) ^ 2) * ((B₁ ^ 2 * B₀ + B₂ * B₀ ^ 2) * η ^ 3) := by ring
          _ ≤ ((j + 1 : ℕ) : ℝ) ^ 3 * ((B₁ ^ 2 * B₀ + B₂ * B₀ ^ 2) * η ^ 3) :=
              mul_le_mul_of_nonneg_right hcoef hpos_coef
          _ = ((j + 1 : ℕ) : ℝ) ^ 3 * (B₁ ^ 2 * B₀ + B₂ * B₀ ^ 2) * η ^ 3 := by ring
    have hN' := hstep_err N le_rfl
    have h1 : (∑ i : Fin N, if i.val < N then compField Φ (a (π i)) x else 0) =
        -(N : ℝ) • (fderiv ℝ Φ x).adjoint (Φ x) := by
      simpa [Fin.is_lt] using hsum_F_eq x π
    have h2 : (∑ pr : Fin N × Fin N, if pr.1 < pr.2 ∧ pr.2.val < N then
        fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0) =
        ∑ pr : Fin N × Fin N, if pr.1 < pr.2 then
          fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0 := by
      simp [Fin.is_lt]
    rw [h1, h2] at hN'
    have hsm : η • (-(N : ℝ) • (fderiv ℝ Φ x).adjoint (Φ x)) =
        (-(N : ℝ) * η) • (fderiv ℝ Φ x).adjoint (Φ x) := by
      rw [smul_smul]; congr 1; ring
    rw [hsm] at hN'
    simpa [eulerEpoch, C_ep] using hN'
  -- Bound on `∑_{i<j} DF_j(x)(F_i(x))`
  have hpair_bd : ∀ (x : EuclideanSpace ℝ (Fin p)) (π : Equiv.Perm (Fin N)),
      x ∈ tube Φ r →
      ‖∑ pr : Fin N × Fin N,
        if pr.1 < pr.2 then fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0‖ ≤
        (N : ℝ) ^ 2 * B₁ * B₀ := by
    intro x π hx
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ pr : Fin N × Fin N,
          ‖if pr.1 < pr.2 then fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0‖
        ≤ ∑ _pr : Fin N × Fin N, B₁ * B₀ := by
          refine Finset.sum_le_sum fun ⟨i, j⟩ _ => ?_
          split_ifs
          · have hAj := hA (π j)
            have hAi := hA (π i)
            have hd : ‖fderiv ℝ (compField Φ (a (π j))) x‖ ≤ B₁ := by
              refine le_trans (hspec.norm_fderiv_compField_le hx _) ?_
              have := mul_le_mul_of_nonneg_left (add_le_add_right hAj (M₁ * r)) hspec.hM₂_pos.le
              dsimp only [B₁]; linarith
            have hf : ‖compField Φ (a (π i)) x‖ ≤ B₀ := by
              refine le_trans (hspec.norm_compField_le hx _) ?_
              have := mul_le_mul_of_nonneg_left (add_le_add_right hAi (M₁ * r)) hspec.hM₁_pos.le
              dsimp only [B₀]; linarith
            exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul hd hf (norm_nonneg _) hB₁)
          · rw [norm_zero]; exact mul_nonneg hB₁ hB₀
      _ = (N : ℝ) ^ 2 * B₁ * B₀ := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring
  -- Contraction of `I - s * J Jᵀ` when `J Jᵀ ⪰ (κ/4) I` and `s * ‖J‖² ≤ 1/2`.
  have hmat_contract : ∀ (x : EuclideanSpace ℝ (Fin p)) (s : ℝ),
      x ∈ tube Φ r → 0 ≤ s → s * M₁ ^ 2 ≤ 1 / 2 → s * (κ / 4) < 1 →
      ∀ u : EuclideanSpace ℝ (Fin q),
        ‖u - s • fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint u)‖ ≤ (1 - s * (κ / 4)) * ‖u‖ := by
    intro x s hx hs0 hsM hsκ u
    let T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) :=
      fun w => w - s • fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint w)
    have hT_symm : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w := fun v w => by
      simp only [T, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
      congr 2
      rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    have hT_nonneg : ∀ w, 0 ≤ inner ℝ w (T w) := fun w => by
      have hinner : inner ℝ w (fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint w)) =
          ‖(fderiv ℝ Φ x).adjoint w‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      rw [show inner ℝ w (T w) = ‖w‖ ^ 2 - s * ‖(fderiv ℝ Φ x).adjoint w‖ ^ 2 by
        simp [T, inner_sub_right, real_inner_smul_right, hinner, real_inner_self_eq_norm_sq]]
      have hna : ‖(fderiv ℝ Φ x).adjoint w‖ ≤ M₁ * ‖w‖ := by
        calc _ ≤ ‖(fderiv ℝ Φ x).adjoint‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Φ x‖ * ‖w‖ := by rw [norm_adjoint_eq]
          _ ≤ M₁ * ‖w‖ := mul_le_mul_of_nonneg_right (hspec.hΦ_d1 x hx) (norm_nonneg _)
      have hsq : ‖(fderiv ℝ Φ x).adjoint w‖ ^ 2 ≤ M₁ ^ 2 * ‖w‖ ^ 2 := by
        calc _ ≤ (M₁ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hna 2
          _ = M₁ ^ 2 * ‖w‖ ^ 2 := by ring
      have h1 : s * ‖(fderiv ℝ Φ x).adjoint w‖ ^ 2 ≤ (s * M₁ ^ 2) * ‖w‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hs0; linarith
      have h2 : (s * M₁ ^ 2) * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have hT_le : ∀ w, inner ℝ w (T w) ≤ (1 - s * (κ / 4)) * ‖w‖ ^ 2 := fun w => by
      have hlo := hspec.gram_lower_on_tube hr_small hx w
      rw [horizField_eq_adjoint (hspec.hΦ_diff hx)] at hlo
      have hinner : inner ℝ w (fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint w)) =
          ‖(fderiv ℝ Φ x).adjoint w‖ ^ 2 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      rw [show inner ℝ w (T w) = ‖w‖ ^ 2 - s * ‖(fderiv ℝ Φ x).adjoint w‖ ^ 2 by
        simp [T, inner_sub_right, real_inner_smul_right, hinner, real_inner_self_eq_norm_sq]]
      have hmul := mul_le_mul_of_nonneg_left hlo hs0
      linarith
    have hT_add : ∀ v w, T (v + w) = T v + T w := fun v w => by
      simp only [T, map_add, smul_add]; abel
    have hT_sub : ∀ v w, T (v - w) = T v - T w := fun v w => by
      simp only [T, map_sub, smul_sub]; abel
    have hT_smul : ∀ (c : ℝ) w, T (c • w) = c • T w := fun c w => by
      simp only [T, map_smul, smul_sub, smul_comm c s]
    have hc_pos : 0 < 1 - s * (κ / 4) := by linarith
    change ‖T u‖ ≤ (1 - s * (κ / 4)) * ‖u‖
    by_cases hTu0 : T u = 0
    · rw [hTu0, norm_zero]; positivity
    have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu0
    have hu_pos : 0 < ‖u‖ := by
      by_contra h
      push_neg at h
      have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg u))
      exact hTu0 (by simp [T, hu0])
    let α : ℝ := Real.sqrt (‖T u‖ / ‖u‖)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hTu_pos hu_pos)
    let a' := α • u
    let b' := α⁻¹ • T u
    have hpol : 4 * ‖T u‖ ^ 2 = inner ℝ (a' + b') (T (a' + b')) - inner ℝ (a' - b') (T (a' - b')) := by
      have h1 : inner ℝ (a' + b') (T (a' + b')) =
          inner ℝ a' (T a') + inner ℝ a' (T b') + inner ℝ b' (T a') + inner ℝ b' (T b') := by
        rw [hT_add, inner_add_left, inner_add_right, inner_add_right]; ring
      have h2 : inner ℝ (a' - b') (T (a' - b')) =
          inner ℝ a' (T a') - inner ℝ a' (T b') - inner ℝ b' (T a') + inner ℝ b' (T b') := by
        rw [hT_sub, inner_sub_left, inner_sub_right a' (T a') (T b'), inner_sub_right b' (T a') (T b')]; ring
      have hba : inner ℝ b' (T a') = inner ℝ a' (T b') := by
        rw [hT_symm b' a', real_inner_comm]
      have hab : inner ℝ a' (T b') = ‖T u‖ ^ 2 := by
        rw [hT_smul, real_inner_smul_left, real_inner_smul_right, hT_symm u (T u),
          real_inner_self_eq_norm_sq, show α * (α⁻¹ * ‖T u‖ ^ 2) = ‖T u‖ ^ 2 by field_simp [hα_pos.ne']]
      linarith only [h1, h2, hba, hab]
    have hsum_le : 4 * ‖T u‖ ^ 2 ≤ (1 - s * (κ / 4)) * ‖a' + b'‖ ^ 2 := by
      linarith only [hpol, hT_le (a' + b'), hT_nonneg (a' - b')]
    have hnorm_ab : ‖a' + b'‖ ^ 2 ≤ 4 * ‖u‖ * ‖T u‖ := by
      have hna : ‖a'‖ = Real.sqrt (‖u‖ * ‖T u‖) := by
        refine (sq_eq_sq₀ (norm_nonneg a') (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (mul_pos hu_pos hTu_pos).le, norm_smul, Real.norm_of_nonneg hα_pos.le,
          mul_pow, show α ^ 2 = ‖T u‖ / ‖u‖ from Real.sq_sqrt (div_pos hTu_pos hu_pos).le]
        field_simp [hu_pos.ne']
      have hnb : ‖b'‖ = Real.sqrt (‖u‖ * ‖T u‖) := by
        refine (sq_eq_sq₀ (norm_nonneg b') (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (mul_pos hu_pos hTu_pos).le, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hα_pos).le,
          mul_pow, inv_pow, show α ^ 2 = ‖T u‖ / ‖u‖ from Real.sq_sqrt (div_pos hTu_pos hu_pos).le]
        field_simp [hu_pos.ne', hTu_pos.ne']
      calc ‖a' + b'‖ ^ 2 ≤ (‖a'‖ + ‖b'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ = (2 * Real.sqrt (‖u‖ * ‖T u‖)) ^ 2 := by rw [hna, hnb]; ring
        _ = 4 * ‖u‖ * ‖T u‖ := by rw [mul_pow, Real.sq_sqrt (mul_pos hu_pos hTu_pos).le]; ring
    have hfin : 4 * ‖T u‖ ^ 2 ≤ 4 * (1 - s * (κ / 4)) * ‖u‖ * ‖T u‖ := by
      have hmul := mul_le_mul_of_nonneg_left hnorm_ab hc_pos.le
      linarith only [hsum_le, hmul]
    have hdiv : ‖T u‖ ≤ (1 - s * (κ / 4)) * ‖u‖ := by
      have hpos4 : 0 < 4 * ‖T u‖ := by positivity
      have hrew : ‖T u‖ * (4 * ‖T u‖) ≤ ((1 - s * (κ / 4)) * ‖u‖) * (4 * ‖T u‖) := by
        calc ‖T u‖ * (4 * ‖T u‖) = 4 * ‖T u‖ ^ 2 := by ring
          _ ≤ 4 * (1 - s * (κ / 4)) * ‖u‖ * ‖T u‖ := hfin
          _ = ((1 - s * (κ / 4)) * ‖u‖) * (4 * ‖T u‖) := by ring
      exact le_of_mul_le_mul_right hrew hpos4
    exact hdiv
  refine ⟨C_Φ, C_n, C_R, η_ep, ?_, ?_, by dsimp only [C_n]; linarith, ?_, hη_ep_pos, hη_κ, ?_, ?_, ?_⟩
  · have := hspec.hM₁_pos; have := hspec.hM₂_pos; positivity
  · have := hspec.hκ_pos; have := hspec.hM₁_pos; have := hspec.hM₂_pos; positivity
  · have := hspec.hP₁_pos; have := hspec.hP₂_nn; have := hspec.hM₁_pos; have := hspec.hM₂_pos; have := hspec.hκ_pos; positivity
  -- Step distance bound
  · intro η π x hη0 hη1 hx
    exact le_trans (hiter_dist η π x hη0 hη1 hx N le_rfl) (hη_step_le η hη0 hη1)
  -- Output contraction
  · intro η π x hη0 hη1 hx
    have hxr : x ∈ tube Φ r := by rcases hx with ⟨z, hz, hxz⟩; exact ⟨z, hz, by linarith [hspec.hr_pos]⟩
    set x' := eulerEpoch Φ a η π x
    have hdx_bd : ‖x' - x‖ ≤ (N : ℝ) * B₀ * η := hiter_dist η π x hη0 hη1 hx N le_rfl
    have hdx_r2 : ‖x' - x‖ ≤ r / 2 := le_trans hdx_bd (hη_step_le η hη0 hη1)
    have hΦ_t2 := norm_sub_fderiv_le_of_d2_on_tube hspec.hM₂_pos.le
      (fun _ hw => hspec.hΦ_cd2 hw) hspec.hΦ_d2 hx hdx_r2
    have hT2 := htaylor2 η π x hη0 hη1 hx
    have hpair_eq := hpair_bd x π hxr
    set lead := (-(N : ℝ) * η) • (fderiv ℝ Φ x).adjoint (Φ x)
    set pairS := ∑ pr : Fin N × Fin N,
      if pr.1 < pr.2 then fderiv ℝ (compField Φ (a (π pr.2))) x (compField Φ (a (π pr.1)) x) else 0
    have hrem_x : ‖(x' - x) - lead‖ ≤ ((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) * η ^ 2 := by
      have hsp : (x' - x) - lead = (x' - x - (lead + η ^ 2 • pairS)) + η ^ 2 • pairS := by abel
      have hη3 : η ^ 3 ≤ η ^ 2 := by
        calc η ^ 3 = η ^ 2 * η := by ring
          _ ≤ η ^ 2 * 1 := mul_le_mul_of_nonneg_left (hη_le1 η hη1) (sq_nonneg η)
          _ = η ^ 2 := mul_one _
      have hCep_nn : 0 ≤ C_ep := by positivity
      rw [hsp]
      calc ‖(x' - x - (lead + η ^ 2 • pairS)) + η ^ 2 • pairS‖
          ≤ ‖x' - x - (lead + η ^ 2 • pairS)‖ + η ^ 2 * ‖pairS‖ := by
            have ht := norm_add_le (x' - x - (lead + η ^ 2 • pairS)) (η ^ 2 • pairS)
            rwa [norm_smul, Real.norm_of_nonneg (sq_nonneg η)] at ht
        _ ≤ C_ep * η ^ 3 + η ^ 2 * ((N : ℝ) ^ 2 * B₁ * B₀) :=
            add_le_add hT2 (mul_le_mul_of_nonneg_left hpair_eq (sq_nonneg η))
        _ ≤ C_ep * η ^ 2 + η ^ 2 * ((N : ℝ) ^ 2 * B₁ * B₀) :=
            add_le_add (mul_le_mul_of_nonneg_left hη3 hCep_nn) le_rfl
        _ = ((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) * η ^ 2 := by ring
    have hcon := hmat_contract x ((N : ℝ) * η) hxr (by positivity)
      (by rw [mul_assoc, mul_comm η, ← mul_assoc]; exact hη_gram η hη0 hη1)
      (by rw [mul_assoc, mul_comm η, ← mul_assoc]; exact hη_κ η hη0 hη1) (Φ x)
    have hsp : Φ x' = (Φ x - ((N : ℝ) * η) • fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint (Φ x))) +
        fderiv ℝ Φ x ((x' - x) - lead) + (Φ x' - Φ x - fderiv ℝ Φ x (x' - x)) := by
      dsimp only [lead]; rw [map_sub, map_smul, neg_mul, neg_smul]; abel
    have hDΦ_rem : ‖fderiv ℝ Φ x ((x' - x) - lead)‖ ≤ M₁ * ((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) * η ^ 2 := by
      calc _ ≤ M₁ * ‖(x' - x) - lead‖ :=
            le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hspec.hΦ_d1 x hxr) (norm_nonneg _))
        _ ≤ M₁ * (((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) * η ^ 2) := mul_le_mul_of_nonneg_left hrem_x hspec.hM₁_pos.le
        _ = M₁ * ((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) * η ^ 2 := by ring
    have hΦ_t2' : ‖Φ x' - Φ x - fderiv ℝ Φ x (x' - x)‖ ≤ M₂ * ((N : ℝ) * B₀) ^ 2 * η ^ 2 := by
      calc _ ≤ M₂ * ‖x' - x‖ ^ 2 := hΦ_t2
        _ ≤ M₂ * ((N : ℝ) * B₀ * η) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdx_bd 2) hspec.hM₂_pos.le
        _ = M₂ * ((N : ℝ) * B₀) ^ 2 * η ^ 2 := by ring
    rw [hsp]
    have ht1 := norm_add_le
      ((Φ x - ((N : ℝ) * η) • fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint (Φ x))) + fderiv ℝ Φ x ((x' - x) - lead))
      (Φ x' - Φ x - fderiv ℝ Φ x (x' - x))
    have ht2 := norm_add_le
      (Φ x - ((N : ℝ) * η) • fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint (Φ x)))
      (fderiv ℝ Φ x ((x' - x) - lead))
    dsimp only [C_Φ]
    have hrhs_eq : (1 - (N : ℝ) * η * (κ / 4)) * ‖Φ x‖ = (1 - (N : ℝ) * (κ / 4) * η) * ‖Φ x‖ := by ring
    calc ‖_ + _ + _‖
        ≤ ‖Φ x - ((N : ℝ) * η) • fderiv ℝ Φ x ((fderiv ℝ Φ x).adjoint (Φ x))‖ +
            ‖fderiv ℝ Φ x ((x' - x) - lead)‖ + ‖Φ x' - Φ x - fderiv ℝ Φ x (x' - x)‖ :=
          le_trans ht1 (add_le_add ht2 le_rfl)
      _ ≤ (1 - (N : ℝ) * η * (κ / 4)) * ‖Φ x‖ +
            M₁ * ((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) * η ^ 2 +
            M₂ * ((N : ℝ) * B₀) ^ 2 * η ^ 2 :=
          add_le_add (add_le_add hcon hDΦ_rem) hΦ_t2'
      _ = (1 - (N : ℝ) * (κ / 4) * η) * ‖Φ x‖ +
            (M₁ * ((N : ℝ) ^ 2 * B₁ * B₀ + C_ep) + M₂ * ((N : ℝ) * B₀) ^ 2) * η ^ 2 := by
          rw [hrhs_eq]; ring
  -- Projected fiber step
  · intro η π x hη0 hη1 hx hΦx
    have hxr : x ∈ tube Φ r := by rcases hx with ⟨z, hz, hxz⟩; exact ⟨z, hz, by linarith [hspec.hr_pos]⟩
    set x' := eulerEpoch Φ a η π x
    set z := Pmap x
    have hz : Φ z = 0 := hspec.hPm_mem x hxr
    have hzm : z ∈ tube Φ r := mem_tube_of_zero hz hspec.hr_pos.le
    have hz_half : z ∈ tube Φ (r / 2) := mem_tube_of_zero hz (by linarith [hspec.hr_pos])
    have hn_bd : ‖x - z‖ ≤ K_n * η := by
      have h1 := hspec.norm_sub_proj_le_output hr_small hxr
      calc ‖x - z‖ ≤ (2 / Real.sqrt κ) * ‖Φ x‖ := h1
        _ ≤ (2 / Real.sqrt κ) * (C_n * η) := mul_le_mul_of_nonneg_left hΦx (by positivity)
        _ = K_n * η := by dsimp only [K_n]; ring
    have hn_r2 : ‖x - z‖ ≤ r / 2 := le_trans hn_bd (hη_Kn η hη0 hη1)
    have hT2 := htaylor2 η π x hη0 hη1 hx
    have hpair_x := hpair_bd x π hxr
    set lead := (-(N : ℝ) * η) • (fderiv ℝ Φ x).adjoint (Φ x)
    set pairS := fun y => ∑ pr : Fin N × Fin N,
      if pr.1 < pr.2 then fderiv ℝ (compField Φ (a (π pr.2))) y (compField Φ (a (π pr.1)) y) else 0
    have hdx_bd2 : ‖x' - x‖ ≤ C_Δ * η ^ 2 := by
      have hη1' : η ≤ 1 := hη_le1 η hη1
      have hlead : ‖lead‖ ≤ (N : ℝ) * M₁ * C_n * η ^ 2 := by
        dsimp only [lead]; rw [norm_smul, neg_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
        have : ‖(fderiv ℝ Φ x).adjoint (Φ x)‖ ≤ M₁ * (C_n * η) := by
          simpa [norm_adjoint_eq] using le_trans (ContinuousLinearMap.le_opNorm (fderiv ℝ Φ x).adjoint (Φ x))
            (mul_le_mul (by simpa [norm_adjoint_eq] using hspec.hΦ_d1 x hxr) hΦx (norm_nonneg _) hspec.hM₁_pos.le)
        calc (N : ℝ) * η * ‖(fderiv ℝ Φ x).adjoint (Φ x)‖
            ≤ (N : ℝ) * η * (M₁ * (C_n * η)) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = (N : ℝ) * M₁ * C_n * η ^ 2 := by ring
      have hsp : x' - x = (x' - x - (lead + η ^ 2 • pairS x)) + lead + η ^ 2 • pairS x := by abel
      rw [hsp]
      calc ‖_ + _ + _‖ ≤ ‖_‖ + ‖lead‖ + η ^ 2 * ‖pairS x‖ := by
            have h1 := norm_add_le (x' - x - (lead + η ^ 2 • pairS x) + lead) (η ^ 2 • pairS x)
            have h2 := norm_add_le (x' - x - (lead + η ^ 2 • pairS x)) lead
            simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg η)] at h1
            linarith only [h1, h2]
        _ ≤ C_ep * η ^ 3 + (N : ℝ) * M₁ * C_n * η ^ 2 + η ^ 2 * ((N : ℝ) ^ 2 * B₁ * B₀) :=
            add_le_add (add_le_add hT2 hlead) (mul_le_mul_of_nonneg_left hpair_x (sq_nonneg η))
        _ ≤ C_ep * η ^ 2 + (N : ℝ) * M₁ * C_n * η ^ 2 + η ^ 2 * ((N : ℝ) ^ 2 * B₁ * B₀) := by
            have hη3 : η ^ 3 ≤ η ^ 2 := by
              calc η ^ 3 = η ^ 2 * η := by ring
                _ ≤ η ^ 2 * 1 := mul_le_mul_of_nonneg_left hη1' (sq_nonneg η)
                _ = η ^ 2 := mul_one _
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hη3 (by positivity : 0 ≤ C_ep)) le_rfl) le_rfl
        _ = C_Δ * η ^ 2 := by dsimp only [C_Δ]; ring
    have hdx_r2 : ‖x' - x‖ ≤ r / 2 := le_trans hdx_bd2 (hη_Δ η hη0 hη1)
    have hPm_t2 : ‖Pmap x' - z - fderiv ℝ Pmap x (x' - x)‖ ≤ P₂ * C_Δ ^ 2 * η ^ 4 := by
      refine le_trans (norm_sub_fderiv_le_of_d2_on_tube hspec.hP₂_nn hspec.hPm_cd hspec.hPm_d2 hx hdx_r2) ?_
      calc P₂ * ‖x' - x‖ ^ 2 ≤ P₂ * (C_Δ * η ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdx_bd2 2) hspec.hP₂_nn
        _ = P₂ * C_Δ ^ 2 * η ^ 4 := by ring
    have hDPm_lip : ‖fderiv ℝ Pmap x - fderiv ℝ Pmap z‖ ≤ P₂ * K_n * η := by
      calc _ ≤ P₂ * ‖x - z‖ := norm_sub_le_of_fderiv_bound_on_tube
            (fun _ hw => ((hspec.hPm_cd _ hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
            hspec.hPm_d2 hz_half hn_r2
        _ ≤ P₂ * (K_n * η) := mul_le_mul_of_nonneg_left hn_bd hspec.hP₂_nn
        _ = P₂ * K_n * η := by ring
    have hDPm_swap : ‖fderiv ℝ Pmap x (x' - x) - fderiv ℝ Pmap z (x' - x)‖ ≤ P₂ * K_n * C_Δ * η ^ 3 := by
      calc ‖(fderiv ℝ Pmap x - fderiv ℝ Pmap z) (x' - x)‖
          ≤ ‖fderiv ℝ Pmap x - fderiv ℝ Pmap z‖ * ‖x' - x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (P₂ * K_n * η) * (C_Δ * η ^ 2) := mul_le_mul hDPm_lip hdx_bd2 (norm_nonneg _) (by positivity)
        _ = P₂ * K_n * C_Δ * η ^ 3 := by ring
    have hkill : fderiv ℝ Pmap z ((fderiv ℝ Φ z).adjoint (Φ x)) = 0 := by
      rw [hspec.fderiv_proj_eq_vertProj hz]
      have horth : (fderiv ℝ Φ z).adjoint (Φ x) ∈ (vertSpace Φ z)ᗮ := by
        intro v hv
        rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left,
          show fderiv ℝ Φ z v = 0 from hv, inner_zero_right]
      exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ z)).mpr horth
    have hlead_proj : ‖fderiv ℝ Pmap z lead‖ ≤ P₁ * (N : ℝ) * M₂ * K_n * C_n * η ^ 3 := by
      have hDΦ_lip : ‖fderiv ℝ Φ x - fderiv ℝ Φ z‖ ≤ M₂ * ‖x - z‖ :=
        norm_sub_le_of_fderiv_bound_on_tube
          (fun _ hw => ((hspec.hΦ_cd2 hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
          hspec.hΦ_d2 hz_half hn_r2
      have hdiff_v : fderiv ℝ Pmap z lead =
          -(((N : ℝ) * η) • fderiv ℝ Pmap z ((fderiv ℝ Φ x - fderiv ℝ Φ z).adjoint (Φ x))) := by
        dsimp only [lead]
        rw [map_smul, neg_mul, neg_smul]
        congr 2
        rw [map_sub, ContinuousLinearMap.sub_apply, map_sub, hkill, sub_zero]
      rw [hdiff_v, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (N : ℝ) * η * ‖fderiv ℝ Pmap z ((fderiv ℝ Φ x - fderiv ℝ Φ z).adjoint (Φ x))‖
          ≤ (N : ℝ) * η * (P₁ * (M₂ * (K_n * η) * (C_n * η))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ P₁ * ‖(fderiv ℝ Φ x - fderiv ℝ Φ z).adjoint (Φ x)‖ :=
                  le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hspec.hPm_d1 z hzm) (norm_nonneg _))
              _ ≤ P₁ * (‖fderiv ℝ Φ x - fderiv ℝ Φ z‖ * ‖Φ x‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ hspec.hP₁_pos.le
                  calc ‖(fderiv ℝ Φ x - fderiv ℝ Φ z).adjoint (Φ x)‖
                      ≤ ‖(fderiv ℝ Φ x - fderiv ℝ Φ z).adjoint‖ * ‖Φ x‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                    _ = ‖fderiv ℝ Φ x - fderiv ℝ Φ z‖ * ‖Φ x‖ := by rw [norm_adjoint_eq]
              _ ≤ P₁ * ((M₂ * (K_n * η)) * (C_n * η)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (le_trans hDΦ_lip
                    (mul_le_mul_of_nonneg_left hn_bd hspec.hM₂_pos.le)) hΦx (norm_nonneg _) (by positivity)) hspec.hP₁_pos.le
        _ = P₁ * (N : ℝ) * M₂ * K_n * C_n * η ^ 3 := by ring
    have hpair_z_eq : fderiv ℝ Pmap z (pairS z) = orderDriftTerm Φ a π z := by
      rw [← sum_pair_vertCoupling_eq_orderDriftTerm (hspec.hΦ_cd2 hzm) hsum0 π]
      dsimp only [pairS]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      split_ifs
      · rw [fderiv_compField_apply (hspec.hΦ_cd2 hzm), hz, sub_zero, map_sub]
        have hk : fderiv ℝ Pmap z ((fderiv ℝ Φ z).adjoint (fderiv ℝ Φ z (compField Φ (a (π i)) z))) = 0 := by
          rw [hspec.fderiv_proj_eq_vertProj hz]
          exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ z)).mpr fun v hv => by
            rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left,
              show fderiv ℝ Φ z v = 0 from hv, inner_zero_right]
        rw [hk, sub_zero, hspec.vertCoupling_eq_fderiv_proj hz,
          fderiv_horizField_apply (hspec.hΦ_cd2 hzm)]
        rw [compField_eq_horizField (hspec.hΦ_diff hzm), hz, sub_zero]
      · simp
    have hpair_lip : ‖pairS x - pairS z‖ ≤ (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η := by
      dsimp only [pairS]
      rw [← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ pr : Fin N × Fin N, ‖_ - _‖
          ≤ ∑ _pr : Fin N × Fin N, (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η := by
            refine Finset.sum_le_sum fun ⟨i, j⟩ _ => ?_
            split_ifs
            · have hDF_lip : ‖fderiv ℝ (compField Φ (a (π j))) x - fderiv ℝ (compField Φ (a (π j))) z‖ ≤
                  B₂ * (K_n * η) := by
                have hsub := hspec.norm_fderiv_compField_sub_le (a (π j)) hz_half hn_r2
                have hcoef_le : M₃ * (‖a (π j)‖ + M₁ * r) + 3 * M₁ * M₂ ≤ B₂ :=
                  add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hA (π j)) le_rfl) hspec.hM₃_pos.le) le_rfl
                exact le_trans hsub (mul_le_mul hcoef_le hn_bd (norm_nonneg _) hB₂)
              have hF_bd : ‖compField Φ (a (π i)) x‖ ≤ B₀ :=
                le_trans (hspec.norm_compField_le hxr _)
                  (mul_le_mul_of_nonneg_left (add_le_add (hA (π i)) le_rfl) hspec.hM₁_pos.le)
              have hDF_bd : ‖fderiv ℝ (compField Φ (a (π j))) z‖ ≤ B₁ :=
                le_trans (hspec.norm_fderiv_compField_le hzm _)
                  (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hA (π j)) le_rfl) hspec.hM₂_pos.le) le_rfl)
              have hF_lip : ‖compField Φ (a (π i)) x - compField Φ (a (π i)) z‖ ≤ B₁ * (K_n * η) :=
                le_trans (norm_sub_le_of_fderiv_bound_on_tube (fun _ hw => hcomp_diff _ _ hw)
                  (fun _ hw => le_trans (hspec.norm_fderiv_compField_le hw _)
                    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hA (π i)) le_rfl) hspec.hM₂_pos.le) le_rfl))
                  hz_half hn_r2)
                  (mul_le_mul_of_nonneg_left hn_bd hB₁)
              have hsp : fderiv ℝ (compField Φ (a (π j))) x (compField Φ (a (π i)) x) -
                  fderiv ℝ (compField Φ (a (π j))) z (compField Φ (a (π i)) z) =
                  (fderiv ℝ (compField Φ (a (π j))) x - fderiv ℝ (compField Φ (a (π j))) z) (compField Φ (a (π i)) x) +
                    fderiv ℝ (compField Φ (a (π j))) z (compField Φ (a (π i)) x - compField Φ (a (π i)) z) := by
                simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
              rw [hsp]
              calc _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
                _ ≤ (B₂ * (K_n * η)) * B₀ + B₁ * (B₁ * (K_n * η)) := add_le_add
                    (le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul hDF_lip hF_bd (norm_nonneg _) (by positivity)))
                    (le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul hDF_bd hF_lip (norm_nonneg _) hB₁))
                _ = (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η := by ring
            · rw [sub_self, norm_zero]; positivity
        _ = (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η := by
            simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring
    have hsp :
        Pmap x' - z - η ^ 2 • orderDriftTerm Φ a π z =
          (Pmap x' - z - fderiv ℝ Pmap x (x' - x)) +
          (fderiv ℝ Pmap x (x' - x) - fderiv ℝ Pmap z (x' - x)) +
          fderiv ℝ Pmap z (x' - x - (lead + η ^ 2 • pairS x)) +
          fderiv ℝ Pmap z lead +
          η ^ 2 • fderiv ℝ Pmap z (pairS x - pairS z) := by
      rw [← hpair_z_eq]
      simp only [map_sub, map_add, map_smul, smul_sub]
      abel
    rw [hsp]
    have hP1_T2 : ‖fderiv ℝ Pmap z (x' - x - (lead + η ^ 2 • pairS x))‖ ≤ P₁ * C_ep * η ^ 3 := by
      calc _ ≤ P₁ * ‖x' - x - (lead + η ^ 2 • pairS x)‖ :=
            le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hspec.hPm_d1 z hzm) (norm_nonneg _))
        _ ≤ P₁ * (C_ep * η ^ 3) := mul_le_mul_of_nonneg_left hT2 hspec.hP₁_pos.le
        _ = P₁ * C_ep * η ^ 3 := by ring
    have hP1_pair : ‖η ^ 2 • fderiv ℝ Pmap z (pairS x - pairS z)‖ ≤
        P₁ * (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η)]
      calc η ^ 2 * ‖fderiv ℝ Pmap z (pairS x - pairS z)‖
          ≤ η ^ 2 * (P₁ * ((N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η)) :=
            mul_le_mul_of_nonneg_left (le_trans (ContinuousLinearMap.le_opNorm _ _)
              (mul_le_mul (hspec.hPm_d1 z hzm) hpair_lip (norm_nonneg _) hspec.hP₁_pos.le)) (sq_nonneg η)
        _ = P₁ * (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η ^ 3 := by ring
    have hη4 : η ^ 4 ≤ η ^ 3 := by
      calc η ^ 4 = η ^ 3 * η := by ring
        _ ≤ η ^ 3 * 1 := mul_le_mul_of_nonneg_left (hη_le1 η hη1) (pow_nonneg hη0.le 3)
        _ = η ^ 3 := mul_one _
    have htri : ‖_ + _ + _ + _ + _‖ ≤
        P₂ * C_Δ ^ 2 * η ^ 4 + P₂ * K_n * C_Δ * η ^ 3 + P₁ * C_ep * η ^ 3 +
          P₁ * (N : ℝ) * M₂ * K_n * C_n * η ^ 3 +
          P₁ * (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η ^ 3 := by
      have t1 := norm_add_le (Pmap x' - z - fderiv ℝ Pmap x (x' - x) + (fderiv ℝ Pmap x (x' - x) - fderiv ℝ Pmap z (x' - x)) +
        fderiv ℝ Pmap z (x' - x - (lead + η ^ 2 • pairS x)) + fderiv ℝ Pmap z lead) (η ^ 2 • fderiv ℝ Pmap z (pairS x - pairS z))
      have t2 := norm_add_le (Pmap x' - z - fderiv ℝ Pmap x (x' - x) + (fderiv ℝ Pmap x (x' - x) - fderiv ℝ Pmap z (x' - x)) +
        fderiv ℝ Pmap z (x' - x - (lead + η ^ 2 • pairS x))) (fderiv ℝ Pmap z lead)
      have t3 := norm_add_le (Pmap x' - z - fderiv ℝ Pmap x (x' - x) + (fderiv ℝ Pmap x (x' - x) - fderiv ℝ Pmap z (x' - x)))
        (fderiv ℝ Pmap z (x' - x - (lead + η ^ 2 • pairS x)))
      have t4 := norm_add_le (Pmap x' - z - fderiv ℝ Pmap x (x' - x)) (fderiv ℝ Pmap x (x' - x) - fderiv ℝ Pmap z (x' - x))
      linarith only [t1, t2, t3, t4, hPm_t2, hDPm_swap, hP1_T2, hlead_proj, hP1_pair]
    have hP2C : 0 ≤ P₂ * C_Δ ^ 2 := by have := hspec.hP₂_nn; positivity
    refine le_trans htri ?_
    calc P₂ * C_Δ ^ 2 * η ^ 4 + P₂ * K_n * C_Δ * η ^ 3 + P₁ * C_ep * η ^ 3 +
          P₁ * (N : ℝ) * M₂ * K_n * C_n * η ^ 3 +
          P₁ * (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η ^ 3
        ≤ P₂ * C_Δ ^ 2 * η ^ 3 + P₂ * K_n * C_Δ * η ^ 3 + P₁ * C_ep * η ^ 3 +
          P₁ * (N : ℝ) * M₂ * K_n * C_n * η ^ 3 +
          P₁ * (N : ℝ) ^ 2 * (B₂ * K_n * B₀ + B₁ ^ 2 * K_n) * η ^ 3 :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hη4 hP2C) le_rfl) le_rfl) le_rfl) le_rfl
      _ = C_R * η ^ 3 := by dsimp only [C_R]; ring

set_option maxHeartbeats 1200000 in
/-- **Main General Theorem (`D-ORDER-OBS`)**:
Unprojected Euler epoch-SGD on a `C³` regular zero-fiber manifold `M = Φ⁻¹(0)` with balanced
conflicting targets `∑ i, a i = 0` tracks the slow-time holonomy ODE
`ż = b_ν(z) = -½ ∑_i S_z⁺(a_i, a_i) - 𝔼_{π∼ν} ∑_{i<j} S_z⁻(a_{π(i)}, a_{π(j)})`
at rate `𝔼[max_{0 ≤ k ≤ ⌊T/η²⌋} ‖θ_k - z(k η²)‖²] ≤ C_T η²`. -/
theorem unprojected_epoch_sgd_holonomy_tracking {p q N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}
    (hspec : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hN : 1 ≤ N)
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    {ν : Equiv.Perm (Fin N) → ℝ} (hν0 : ∀ π, 0 ≤ ν π) (hν1 : ∑ π, ν π = 1)
    {z₀ : EuclideanSpace ℝ (Fin p)} (hz₀ : Φ z₀ = 0)
    {T : ℝ} (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz_init : z 0 = z₀)
    (hz_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, Φ (z s) = 0 ∧ HasDerivAt z (orderDrift Φ a ν (z s)) s) :
    ∃ (C_T η₀ : ℝ), 0 < C_T ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor (T / η ^ 2)
        (∀ (ω : Fin K → Equiv.Perm (Fin N)) (k : ℕ), epochTraj Φ a η z₀ ω k ∈ tube Φ r) ∧
        ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω *
            ((Finset.range (K + 1)).sup' (by simp) fun k =>
              ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C_T * η ^ 2 := by
  classical
  -- Shrink `r` to `r' := min r (√κ / (2 M₂))` so `norm_sub_proj_le_output` and `gram_lower_on_tube` hold.
  let r' : ℝ := min r (Real.sqrt κ / (2 * M₂))
  have hr'_pos : 0 < r' := lt_min hspec.hr_pos (by have := hspec.hκ_pos; have := hspec.hM₂_pos; positivity)
  have hr'_le_r : r' ≤ r := min_le_left _ _
  have hr'_small : r' ≤ Real.sqrt κ / (2 * M₂) := min_le_right _ _
  have hspec' : TubularFiberSpec Φ Pmap r' M₁ M₂ M₃ P₁ P₂ κ :=
    { hr_pos := hr'_pos
      hM₁_pos := hspec.hM₁_pos
      hM₂_pos := hspec.hM₂_pos
      hM₃_pos := hspec.hM₃_pos
      hP₁_pos := hspec.hP₁_pos
      hP₂_nn := hspec.hP₂_nn
      hκ_pos := hspec.hκ_pos
      hΦ_cd := fun x ⟨w, hw, hx⟩ => hspec.hΦ_cd x ⟨w, hw, le_trans hx hr'_le_r⟩
      hPm_cd := fun x ⟨w, hw, hx⟩ => hspec.hPm_cd x ⟨w, hw, le_trans hx hr'_le_r⟩
      hPm_mem := fun x ⟨w, hw, hx⟩ => hspec.hPm_mem x ⟨w, hw, le_trans hx hr'_le_r⟩
      hPm_fix := hspec.hPm_fix
      hPm_nearest := fun x ⟨w, hw, hx⟩ => hspec.hPm_nearest x ⟨w, hw, le_trans hx hr'_le_r⟩
      hΦ_d1 := fun x ⟨w, hw, hx⟩ => hspec.hΦ_d1 x ⟨w, hw, le_trans hx hr'_le_r⟩
      hΦ_d2 := fun x ⟨w, hw, hx⟩ => hspec.hΦ_d2 x ⟨w, hw, le_trans hx hr'_le_r⟩
      hΦ_d3 := fun x ⟨w, hw, hx⟩ => hspec.hΦ_d3 x ⟨w, hw, le_trans hx hr'_le_r⟩
      hPm_d1 := fun x ⟨w, hw, hx⟩ => hspec.hPm_d1 x ⟨w, hw, le_trans hx hr'_le_r⟩
      hPm_d2 := fun x ⟨w, hw, hx⟩ => hspec.hPm_d2 x ⟨w, hw, le_trans hx hr'_le_r⟩
      hgram := hspec.hgram }
  let A : ℝ := ∑ i : Fin N, ‖a i‖
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hA : ∀ i : Fin N, ‖a i‖ ≤ A := fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
  obtain ⟨C_Φ, C_n, C_R, η_ep, hCΦ, hCn, hCn_ge, hCR, hηep, hηκ, hstep_r2, hcontr, hproj⟩ :=
    eulerEpoch_expansion hspec' hN hr'_small hsum0 hA hA0
  let K_n : ℝ := (2 / Real.sqrt κ) * C_n
  let η₀ : ℝ := min (min η_ep 1) (r' / (2 * (K_n + 1)))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hη₀_pos : 0 < η₀ := by
    have := hspec.hκ_pos; refine lt_min (lt_min hηep zero_lt_one) (by positivity)
  -- Uniform bound `C_b` and global Lipschitz constant `L_b` of `orderDriftTerm` and `orderDrift` on `M`.
  let C_b : ℝ := 2 * (N : ℝ) ^ 2 * P₁ * M₂ * M₁ * A ^ 2 + 1
  let L_S : ℝ := (P₂ * M₂ * M₁ + P₁ * M₃ * M₁ + P₁ * M₂ ^ 2) + 4 * P₁ * M₂ * M₁ / r'
  let L_b : ℝ := 2 * (N : ℝ) ^ 2 * L_S * A ^ 2 + 1
  have hCb_pos : 0 < C_b := by have := hspec.hP₁_pos; have := hspec.hM₂_pos; have := hspec.hM₁_pos; positivity
  have hLb_pos : 0 < L_b := by have := hspec.hP₂_nn; have := hspec.hP₁_pos; have := hspec.hM₁_pos; have := hspec.hM₂_pos; have := hspec.hM₃_pos; positivity
  have hb_term_bd : ∀ (π : Equiv.Perm (Fin N)) (w : EuclideanSpace ℝ (Fin p)),
      Φ w = 0 → ‖orderDriftTerm Φ a π w‖ ≤ C_b := by
    intro π w hw
    have h1 : ‖-(2⁻¹ : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ w (a i) (a i)‖ ≤
        (1 / 2 : ℝ) * ((N : ℝ) * (P₁ * M₂ * M₁ * A ^ 2)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have hsum_le : ‖∑ i : Fin N, vertCouplingPlus Φ w (a i) (a i)‖ ≤
          (N : ℝ) * (P₁ * M₂ * M₁ * A ^ 2) := by
        calc ‖∑ i : Fin N, vertCouplingPlus Φ w (a i) (a i)‖
            ≤ ∑ i : Fin N, ‖vertCouplingPlus Φ w (a i) (a i)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin N, P₁ * M₂ * M₁ * A ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              unfold vertCouplingPlus
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
              have hb := hspec'.vertCoupling_norm_le hw (a i) (a i)
              have hsq : ‖a i‖ * ‖a i‖ ≤ A ^ 2 := by
                rw [sq]; exact mul_le_mul (hA i) (hA i) (norm_nonneg _) hA0
              have hc : 0 ≤ P₁ * M₂ * M₁ := by
                have hP₁ := hspec.hP₁_pos; have hM₂ := hspec.hM₂_pos; have hM₁ := hspec.hM₁_pos; positivity
              calc 2⁻¹ * ‖vertCoupling Φ w (a i) (a i) + vertCoupling Φ w (a i) (a i)‖
                  ≤ 2⁻¹ * (‖vertCoupling Φ w (a i) (a i)‖ + ‖vertCoupling Φ w (a i) (a i)‖) :=
                    mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
                _ = ‖vertCoupling Φ w (a i) (a i)‖ := by ring
                _ ≤ P₁ * M₂ * M₁ * (‖a i‖ * ‖a i‖) := by linarith
                _ ≤ P₁ * M₂ * M₁ * A ^ 2 := mul_le_mul_of_nonneg_left hsq hc
          _ = (N : ℝ) * (P₁ * M₂ * M₁ * A ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hPM : 0 ≤ P₁ * M₂ * M₁ * A ^ 2 := by
      have hP₁ := hspec.hP₁_pos; have hM₂ := hspec.hM₂_pos; have hM₁ := hspec.hM₁_pos; positivity
    have h2 : ‖∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingMinus Φ w (a (π pr.1)) (a (π pr.2)) else 0‖ ≤
        (N : ℝ) ^ 2 * (P₁ * M₂ * M₁ * A ^ 2) := by
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ pr : Fin N × Fin N,
              ‖if pr.1 < pr.2 then vertCouplingMinus Φ w (a (π pr.1)) (a (π pr.2)) else 0‖
          ≤ ∑ _pr : Fin N × Fin N, P₁ * M₂ * M₁ * A ^ 2 := by
            refine Finset.sum_le_sum fun ⟨i, j⟩ _ => ?_
            split_ifs
            · unfold vertCouplingMinus
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
              have hb1 := hspec'.vertCoupling_norm_le hw (a (π i)) (a (π j))
              have hb2 := hspec'.vertCoupling_norm_le hw (a (π j)) (a (π i))
              have hsq : ‖a (π i)‖ * ‖a (π j)‖ ≤ A ^ 2 := by
                rw [sq]; exact mul_le_mul (hA (π i)) (hA (π j)) (norm_nonneg _) hA0
              have hc : 0 ≤ P₁ * M₂ * M₁ := by
                have hP₁ := hspec.hP₁_pos; have hM₂ := hspec.hM₂_pos; have hM₁ := hspec.hM₁_pos; positivity
              calc 2⁻¹ * ‖vertCoupling Φ w (a (π i)) (a (π j)) - vertCoupling Φ w (a (π j)) (a (π i))‖
                  ≤ 2⁻¹ * (‖vertCoupling Φ w (a (π i)) (a (π j))‖ + ‖vertCoupling Φ w (a (π j)) (a (π i))‖) :=
                    mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
                _ ≤ P₁ * M₂ * M₁ * (‖a (π i)‖ * ‖a (π j)‖) := by linarith
                _ ≤ P₁ * M₂ * M₁ * A ^ 2 := mul_le_mul_of_nonneg_left hsq hc
            · rw [norm_zero]; exact hPM
        _ = (N : ℝ) ^ 2 * (P₁ * M₂ * M₁ * A ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have htri := norm_sub_le (-(2⁻¹ : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ w (a i) (a i))
      (∑ pr : Fin N × Fin N, if pr.1 < pr.2 then vertCouplingMinus Φ w (a (π pr.1)) (a (π pr.2)) else 0)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    unfold orderDriftTerm; dsimp only [C_b]; nlinarith
  have hb_bd : ∀ w, Φ w = 0 → ‖orderDrift Φ a ν w‖ ≤ C_b := fun w hw => by
    calc ‖∑ π, ν π • orderDriftTerm Φ a π w‖
        ≤ ∑ π, ν π * ‖orderDriftTerm Φ a π w‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun π _ => by rw [norm_smul, Real.norm_of_nonneg (hν0 π)])
      _ ≤ ∑ π, ν π * C_b := Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hb_term_bd π w hw) (hν0 π)
      _ = C_b := by rw [← Finset.sum_mul, hν1, one_mul]
  have hb_lip : ∀ z₁ z₂, Φ z₁ = 0 → Φ z₂ = 0 → ‖orderDrift Φ a ν z₂ - orderDrift Φ a ν z₁‖ ≤ L_b * ‖z₂ - z₁‖ := by
    intro z₁ z₂ hz₁ hz₂
    have hterm_lip : ∀ π : Equiv.Perm (Fin N),
        ‖orderDriftTerm Φ a π z₂ - orderDriftTerm Φ a π z₁‖ ≤ L_b * ‖z₂ - z₁‖ := by
      intro π
      have hplus : ∀ u v, ‖vertCouplingPlus Φ z₂ u v - vertCouplingPlus Φ z₁ u v‖ ≤
          L_S * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
        intro u v; unfold vertCouplingPlus; rw [← smul_sub]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        have heq : (vertCoupling Φ z₂ u v + vertCoupling Φ z₂ v u) -
            (vertCoupling Φ z₁ u v + vertCoupling Φ z₁ v u) =
            (vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v) +
            (vertCoupling Φ z₂ v u - vertCoupling Φ z₁ v u) := by abel
        rw [heq]
        have h1 := hspec'.vertCoupling_global_lip u v hz₁ hz₂
        have h2 := hspec'.vertCoupling_global_lip v u hz₁ hz₂
        calc 2⁻¹ * ‖(vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v) +
                (vertCoupling Φ z₂ v u - vertCoupling Φ z₁ v u)‖
            ≤ 2⁻¹ * (‖vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v‖ +
                ‖vertCoupling Φ z₂ v u - vertCoupling Φ z₁ v u‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ ≤ L_S * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by dsimp only [L_S]; linarith
      have hminus : ∀ u v, ‖vertCouplingMinus Φ z₂ u v - vertCouplingMinus Φ z₁ u v‖ ≤
          L_S * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by
        intro u v; unfold vertCouplingMinus; rw [← smul_sub]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        have heq : (vertCoupling Φ z₂ u v - vertCoupling Φ z₂ v u) -
            (vertCoupling Φ z₁ u v - vertCoupling Φ z₁ v u) =
            (vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v) -
            (vertCoupling Φ z₂ v u - vertCoupling Φ z₁ v u) := by abel
        rw [heq]
        have h1 := hspec'.vertCoupling_global_lip u v hz₁ hz₂
        have h2 := hspec'.vertCoupling_global_lip v u hz₁ hz₂
        calc 2⁻¹ * ‖(vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v) -
                (vertCoupling Φ z₂ v u - vertCoupling Φ z₁ v u)‖
            ≤ 2⁻¹ * (‖vertCoupling Φ z₂ u v - vertCoupling Φ z₁ u v‖ +
                ‖vertCoupling Φ z₂ v u - vertCoupling Φ z₁ v u‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
          _ ≤ L_S * ‖u‖ * ‖v‖ * ‖z₂ - z₁‖ := by dsimp only [L_S]; linarith
      have hLS : 0 ≤ L_S := by
        have hP₂ := hspec.hP₂_nn; have hP₁ := hspec.hP₁_pos; have hM₁ := hspec.hM₁_pos
        have hM₂ := hspec.hM₂_pos; have hM₃ := hspec.hM₃_pos; positivity
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hs1 : ‖-(2⁻¹ : ℝ) • ∑ i : Fin N, (vertCouplingPlus Φ z₂ (a i) (a i) - vertCouplingPlus Φ z₁ (a i) (a i))‖ ≤
          (1 / 2 : ℝ) * (N : ℝ) * L_S * A ^ 2 * ‖z₂ - z₁‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        have hsum_le : ‖∑ i : Fin N, (vertCouplingPlus Φ z₂ (a i) (a i) - vertCouplingPlus Φ z₁ (a i) (a i))‖ ≤
            ∑ _i : Fin N, L_S * A ^ 2 * ‖z₂ - z₁‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
          have hsq : ‖a i‖ * ‖a i‖ ≤ A ^ 2 := by
            rw [sq]; exact mul_le_mul (hA i) (hA i) (norm_nonneg _) hA0
          calc ‖vertCouplingPlus Φ z₂ (a i) (a i) - vertCouplingPlus Φ z₁ (a i) (a i)‖
              ≤ L_S * (‖a i‖ * ‖a i‖) * ‖z₂ - z₁‖ := by linarith [hplus (a i) (a i)]
            _ ≤ L_S * A ^ 2 * ‖z₂ - z₁‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hLS) (norm_nonneg _)
        calc 2⁻¹ * ‖∑ i : Fin N, (vertCouplingPlus Φ z₂ (a i) (a i) - vertCouplingPlus Φ z₁ (a i) (a i))‖
            ≤ 2⁻¹ * ∑ _i : Fin N, L_S * A ^ 2 * ‖z₂ - z₁‖ :=
              mul_le_mul_of_nonneg_left hsum_le (by norm_num)
          _ = (1 / 2 : ℝ) * (N : ℝ) * L_S * A ^ 2 * ‖z₂ - z₁‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hs2 : ‖∑ pr : Fin N × Fin N,
          if pr.1 < pr.2 then vertCouplingMinus Φ z₂ (a (π pr.1)) (a (π pr.2)) - vertCouplingMinus Φ z₁ (a (π pr.1)) (a (π pr.2)) else 0‖ ≤
          (N : ℝ) ^ 2 * L_S * A ^ 2 * ‖z₂ - z₁‖ := by
        refine le_trans (norm_sum_le _ _) ?_
        calc ∑ pr : Fin N × Fin N,
                ‖if pr.1 < pr.2 then vertCouplingMinus Φ z₂ (a (π pr.1)) (a (π pr.2)) - vertCouplingMinus Φ z₁ (a (π pr.1)) (a (π pr.2)) else 0‖
            ≤ ∑ _pr : Fin N × Fin N, L_S * A ^ 2 * ‖z₂ - z₁‖ := by
              refine Finset.sum_le_sum fun ⟨i, j⟩ _ => ?_
              split_ifs
              · have hsq : ‖a (π i)‖ * ‖a (π j)‖ ≤ A ^ 2 := by
                  rw [sq]; exact mul_le_mul (hA (π i)) (hA (π j)) (norm_nonneg _) hA0
                calc ‖vertCouplingMinus Φ z₂ (a (π i)) (a (π j)) - vertCouplingMinus Φ z₁ (a (π i)) (a (π j))‖
                    ≤ L_S * (‖a (π i)‖ * ‖a (π j)‖) * ‖z₂ - z₁‖ := by linarith [hminus (a (π i)) (a (π j))]
                  _ ≤ L_S * A ^ 2 * ‖z₂ - z₁‖ :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hLS) (norm_nonneg _)
              · rw [norm_zero]; positivity
          _ = (N : ℝ) ^ 2 * L_S * A ^ 2 * ‖z₂ - z₁‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      let tPlus := -(2⁻¹ : ℝ) • ∑ i : Fin N, (vertCouplingPlus Φ z₂ (a i) (a i) - vertCouplingPlus Φ z₁ (a i) (a i))
      let tMinus := ∑ pr : Fin N × Fin N,
        if pr.1 < pr.2 then vertCouplingMinus Φ z₂ (a (π pr.1)) (a (π pr.2)) - vertCouplingMinus Φ z₁ (a (π pr.1)) (a (π pr.2)) else 0
      have hsp : orderDriftTerm Φ a π z₂ - orderDriftTerm Φ a π z₁ = tPlus - tMinus := by
        unfold orderDriftTerm
        dsimp only [tPlus, tMinus]
        simp_rw [Finset.sum_sub_distrib, smul_sub]
        have hite : ∀ pr : Fin N × Fin N,
            (if pr.1 < pr.2 then vertCouplingMinus Φ z₂ (a (π pr.1)) (a (π pr.2)) - vertCouplingMinus Φ z₁ (a (π pr.1)) (a (π pr.2)) else 0) =
            (if pr.1 < pr.2 then vertCouplingMinus Φ z₂ (a (π pr.1)) (a (π pr.2)) else 0) -
            (if pr.1 < pr.2 then vertCouplingMinus Φ z₁ (a (π pr.1)) (a (π pr.2)) else 0) := by
          intro pr; split_ifs <;> simp
        simp_rw [hite, Finset.sum_sub_distrib]; abel
      rw [hsp]
      have htri : ‖tPlus - tMinus‖ ≤ ‖tPlus‖ + ‖tMinus‖ := norm_sub_le tPlus tMinus
      have h12 : (1 / 2 : ℝ) * (N : ℝ) + (N : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
      have hs1' : ‖tPlus‖ ≤ (1 / 2 : ℝ) * (N : ℝ) * L_S * A ^ 2 * ‖z₂ - z₁‖ := hs1
      have hs2' : ‖tMinus‖ ≤ (N : ℝ) ^ 2 * L_S * A ^ 2 * ‖z₂ - z₁‖ := hs2
      calc ‖tPlus - tMinus‖
          ≤ ((1 / 2 : ℝ) * (N : ℝ) + (N : ℝ) ^ 2) * (L_S * A ^ 2 * ‖z₂ - z₁‖) := by linarith
        _ ≤ (2 * (N : ℝ) ^ 2) * (L_S * A ^ 2 * ‖z₂ - z₁‖) :=
            mul_le_mul_of_nonneg_right h12 (by positivity)
        _ ≤ L_b * ‖z₂ - z₁‖ := by dsimp only [L_b]; nlinarith [norm_nonneg (z₂ - z₁)]
    rw [show orderDrift Φ a ν z₂ - orderDrift Φ a ν z₁ =
        ∑ π, ν π • (orderDriftTerm Φ a π z₂ - orderDriftTerm Φ a π z₁) by
      simp [orderDrift, smul_sub, Finset.sum_sub_distrib]]
    calc ‖∑ π, ν π • (orderDriftTerm Φ a π z₂ - orderDriftTerm Φ a π z₁)‖
        ≤ ∑ π, ν π * (L_b * ‖z₂ - z₁‖) := le_trans
          (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun π _ => by
            rw [norm_smul, Real.norm_of_nonneg (hν0 π)]))
          (Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hterm_lip π) (hν0 π))
      _ = L_b * ‖z₂ - z₁‖ := by rw [← Finset.sum_mul, hν1, one_mul]
  let C_ρ : ℝ := C_R + L_b * C_b
  let C_T : ℝ := 4 * Real.exp (2 * L_b * T) * (16 * C_b ^ 2 * T + C_ρ ^ 2 * T ^ 2) + 2 * K_n ^ 2
  refine ⟨C_T, η₀, by positivity, hη₀_pos, fun η hη0 hη1 => ?_⟩
  intro K
  have hη_ep : η ≤ η_ep := le_trans hη1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη_le1 : η ≤ 1 := le_trans hη1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη_Kn : K_n * η ≤ r' / 2 := by
    have h1 : η ≤ r' / (2 * (K_n + 1)) := le_trans hη1 (min_le_right _ _)
    have h2 : K_n * η ≤ (K_n + 1) * (r' / (2 * (K_n + 1))) :=
      mul_le_mul (by linarith) h1 hη0.le (by positivity)
    have h3 : (K_n + 1) * (r' / (2 * (K_n + 1))) = r' / 2 := by
      field_simp [show K_n + 1 ≠ 0 by positivity]
    linarith
  have hK_T : (K : ℝ) * η ^ 2 ≤ T := by
    have : (K : ℝ) ≤ T / η ^ 2 := Nat.floor_le (div_nonneg hT.le (sq_nonneg η))
    exact (le_div_iff₀ (sq_pos_of_pos hη0)).mp this
  -- Deterministic tube invariance for all `k` and all `ω`!
  have htube : ∀ (ω : Fin K → Equiv.Perm (Fin N)) (k : ℕ),
      ‖Φ (epochTraj Φ a η z₀ ω k)‖ ≤ C_n * η ∧
      epochTraj Φ a η z₀ ω k ∈ tube Φ (r' / 2) ∧
      ‖epochTraj Φ a η z₀ ω k - Pmap (epochTraj Φ a η z₀ ω k)‖ ≤ K_n * η := by
    intro ω k
    induction k with
    | zero =>
      simp only [epochTraj, hz₀, norm_zero, hspec.hPm_fix z₀ hz₀, sub_self]
      refine ⟨by positivity, mem_tube_of_zero hz₀ (by linarith), by positivity⟩
    | succ k ih =>
      simp only [epochTraj]
      by_cases hk : k < K
      · simp only [hk, ↓reduceDIte]
        set x' := eulerEpoch Φ a η (ω ⟨k, hk⟩) (epochTraj Φ a η z₀ ω k)
        have hstep := hcontr η (ω ⟨k, hk⟩) (epochTraj Φ a η z₀ ω k) hη0 hη_ep ih.2.1
        have hα_lt1 : (N : ℝ) * (κ / 4) * η < 1 := hηκ η hη0 hη_ep
        have hx'_r' : x' ∈ tube Φ r' := by
          simpa [add_halves] using mem_tube_of_dist_le ih.2.1 (hstep_r2 η (ω ⟨k, hk⟩) _ hη0 hη_ep ih.2.1)
        have hΦ_new : ‖Φ x'‖ ≤ C_n * η := by
          have hmul : C_Φ * η ^ 2 ≤ ((N : ℝ) * (κ / 4) * η) * (C_n * η) := by
            have h1 : C_Φ ≤ (N : ℝ) * (κ / 4) * C_n := by
              have := (div_le_iff₀ (show 0 < (N : ℝ) * κ by have := hspec.hκ_pos; positivity)).mp hCn_ge
              linarith
            nlinarith [sq_nonneg η]
          have hprev := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 1 - (N : ℝ) * (κ / 4) * η by linarith)
          linarith
        have hn_new : ‖x' - Pmap x'‖ ≤ K_n * η := by
          calc ‖x' - Pmap x'‖ ≤ (2 / Real.sqrt κ) * ‖Φ x'‖ := hspec'.norm_sub_proj_le_output hr'_small hx'_r'
            _ ≤ (2 / Real.sqrt κ) * (C_n * η) := mul_le_mul_of_nonneg_left hΦ_new (by positivity)
            _ = K_n * η := by dsimp only [K_n]; ring
        refine ⟨hΦ_new, ⟨Pmap x', hspec'.hPm_mem x' hx'_r', le_trans hn_new hη_Kn⟩, hn_new⟩
      · simp only [hk, ↓reduceDIte]; exact ih
  have htube_all : ∀ (ω : Fin K → Equiv.Perm (Fin N)) (k : ℕ), epochTraj Φ a η z₀ ω k ∈ tube Φ r := by
    intro ω k
    rcases (htube ω k).2.1 with ⟨w, hw, hd⟩
    exact ⟨w, hw, by linarith⟩
  -- Define martingale differences `ξ k ω := η² • (orderDriftTerm (ω k) (Π θ_k) - orderDrift (Π θ_k))`.
  let ζ (k : ℕ) (ω : Fin K → Equiv.Perm (Fin N)) := Pmap (epochTraj Φ a η z₀ ω k)
  let ξ : Fin K → (Fin K → Equiv.Perm (Fin N)) → EuclideanSpace ℝ (Fin p) := fun k ω =>
    η ^ 2 • (orderDriftTerm Φ a (ω k) (ζ k.val ω) - orderDrift Φ a ν (ζ k.val ω))
  have hM : IsMartDiff ν ξ :=
    { adapted := fun k ω ω' h => by
        have hζ : ζ k.val ω = ζ k.val ω' := by
          simp only [ζ, epochTraj_prefixMeas Φ a η z₀ k.val ω ω' fun j hj => h j (by omega)]
        simp only [ξ, hζ, h k (by omega)]
      zero_mean := fun k ω => by
        have hζ : ∀ π, ζ k.val (Function.update ω k π) = ζ k.val ω := fun π =>
          congrArg Pmap ((epochTraj_prefixMeas Φ a η z₀ k.val).update_eq ω k π le_rfl)
        simp only [ξ, hζ, Function.update_self, smul_comm (ν _), ← Finset.smul_sum,
          smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hν1, one_smul, orderDrift, sub_self, smul_zero] }
  have hξ_bd : ∀ k ω, ‖ξ k ω‖ ≤ 2 * C_b * η ^ 2 := by
    intro k ω
    have hzk : Φ (ζ k.val ω) = 0 := hspec'.hPm_mem _ (by
      rcases (htube ω k.val).2.1 with ⟨w, hw, hd⟩; exact ⟨w, hw, by linarith⟩)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η)]
    have := hb_term_bd (ω k) (ζ k.val ω) hzk
    have := hb_bd (ζ k.val ω) hzk
    have htri := norm_sub_le (orderDriftTerm Φ a (ω k) (ζ k.val ω)) (orderDrift Φ a ν (ζ k.val ω))
    nlinarith [sq_nonneg η]
  -- Pointwise ODE local truncation error: `‖z((j+1)η²) - z(jη²) - η² • b(z(jη²))‖ ≤ L_b C_b η⁴`.
  have hode_trunc : ∀ j < K,
      ‖z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2) - η ^ 2 • orderDrift Φ a ν (z ((j : ℝ) * η ^ 2))‖ ≤
        L_b * C_b * η ^ 4 := by
    intro j hj
    set t₀ : ℝ := (j : ℝ) * η ^ 2
    set t₁ : ℝ := ((j + 1 : ℕ) : ℝ) * η ^ 2
    have hdt : t₁ - t₀ = η ^ 2 := by dsimp only [t₀, t₁]; push_cast; ring
    have hsub_Icc : Set.Icc t₀ t₁ ⊆ Set.Icc (0 : ℝ) T := fun s ⟨hs0, hs1⟩ =>
      ⟨le_trans (by positivity) hs0, le_trans hs1 (le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ K)) (sq_nonneg η)) hK_T)⟩
    let g : ℝ → EuclideanSpace ℝ (Fin p) := fun s => z s - s • orderDrift Φ a ν (z t₀)
    have hg_d : ∀ s ∈ Set.Icc t₀ t₁,
        HasDerivWithinAt g (orderDrift Φ a ν (z s) - orderDrift Φ a ν (z t₀)) (Set.Icc t₀ t₁) s := by
      intro s hs
      have h1 := (hz_ode s (hsub_Icc hs)).2
      have h2 : HasDerivAt (fun u : ℝ => u • orderDrift Φ a ν (z t₀)) (orderDrift Φ a ν (z t₀)) s := by
        simpa only [one_smul] using (hasDerivAt_id s).smul_const _
      exact (h1.sub h2).hasDerivWithinAt
    have hg_bd : ∀ s ∈ Set.Icc t₀ t₁,
        ‖orderDrift Φ a ν (z s) - orderDrift Φ a ν (z t₀)‖ ≤ L_b * C_b * η ^ 2 := by
      intro s hs
      have hzs_dist : ‖z s - z t₀‖ ≤ C_b * η ^ 2 := by
        have hmv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu => (hz_ode u (hsub_Icc hu)).2.hasDerivWithinAt)
          (fun u hu => hb_bd (z u) (hz_ode u (hsub_Icc hu)).1)
          ⟨le_rfl, by linarith [sq_nonneg η]⟩ hs
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)] at hmv
        calc ‖z s - z t₀‖ ≤ C_b * (s - t₀) := hmv
          _ ≤ C_b * η ^ 2 := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hCb_pos.le
      calc ‖orderDrift Φ a ν (z s) - orderDrift Φ a ν (z t₀)‖
          ≤ L_b * ‖z s - z t₀‖ := hb_lip (z t₀) (z s) (hz_ode t₀ (hsub_Icc ⟨le_rfl, by linarith [sq_nonneg η]⟩)).1 (hz_ode s (hsub_Icc hs)).1
        _ ≤ L_b * (C_b * η ^ 2) := mul_le_mul_of_nonneg_left hzs_dist hLb_pos.le
        _ = L_b * C_b * η ^ 2 := by ring
    have hmv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_d hg_bd ⟨le_rfl, by linarith [sq_nonneg η]⟩ ⟨by linarith [sq_nonneg η], le_rfl⟩
    have hEq : g t₁ - g t₀ = z t₁ - z t₀ - η ^ 2 • orderDrift Φ a ν (z t₀) := by
      dsimp only [g]; rw [← hdt, sub_smul]; abel
    rw [hEq, Real.norm_of_nonneg (sub_nonneg.mpr (by linarith [sq_nonneg η])), hdt] at hmv
    linarith
  -- Pointwise Grönwall bound on `max_{k ≤ K} ‖ζ k ω - z (k η²)‖ ≤ exp(L_b T) (M*_K(ω) + C_ρ T η)`.
  have hgron : ∀ ω : Fin K → Equiv.Perm (Fin N), ∀ k ≤ K,
      ‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ ≤
        Real.exp (L_b * T) * (martMaxNorm ξ ω + C_ρ * T * η) := by
    intro ω
    let u (k : ℕ) : ℝ := ‖ζ k ω - z ((k : ℝ) * η ^ 2)‖
    let rem (j : ℕ) : EuclideanSpace ℝ (Fin p) :=
      if hj : j < K then
        (ζ (j + 1) ω - ζ j ω - η ^ 2 • orderDriftTerm Φ a (ω ⟨j, hj⟩) (ζ j ω)) +
        η ^ 2 • (orderDrift Φ a ν (ζ j ω) - orderDrift Φ a ν (z ((j : ℝ) * η ^ 2))) -
        (z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2) - η ^ 2 • orderDrift Φ a ν (z ((j : ℝ) * η ^ 2)))
      else 0
    have htel : ∀ k ≤ K, ζ k ω - z ((k : ℝ) * η ^ 2) = martSum ξ k ω + ∑ j ∈ Finset.range k, rem j := by
      intro k
      induction k with
      | zero => intro _; simp [ζ, epochTraj, hz_init, hspec.hPm_fix z₀ hz₀, martSum_zero]
      | succ k ih =>
        intro hk
        have hklt : k < K := by omega
        rw [Finset.sum_range_succ, ← add_assoc, martSum_succ ξ ⟨k, hklt⟩ ω]
        have hih := ih hklt.le
        have heq_step : ζ (k + 1) ω - z (((k + 1 : ℕ) : ℝ) * η ^ 2) =
            (ζ k ω - z ((k : ℝ) * η ^ 2)) + ξ ⟨k, hklt⟩ ω + rem k := by
          simp only [ξ, rem, hklt, ↓reduceDIte, smul_sub]
          abel
        rw [heq_step, hih]; abel
    have hrec : ∀ k ≤ K, u k ≤ (martMaxNorm ξ ω + C_ρ * T * η) +
        (L_b * η ^ 2) * ∑ j ∈ Finset.range k, u j := by
      intro k hk
      dsimp only [u]
      rw [htel k hk]
      have hM_le : ‖martSum ξ k ω‖ ≤ martMaxNorm ξ ω := norm_martSum_le_martMaxNorm ξ hk ω
      have hrem_sum : ‖∑ j ∈ Finset.range k, rem j‖ ≤
          C_ρ * T * η + (L_b * η ^ 2) * ∑ j ∈ Finset.range k, u j := by
        calc ‖∑ j ∈ Finset.range k, rem j‖
            ≤ ∑ j ∈ Finset.range k, ‖rem j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range k, (C_ρ * η ^ 3 + L_b * η ^ 2 * u j) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjlt : j < K := by have := Finset.mem_range.mp hj; omega
              simp only [rem, hjlt, ↓reduceDIte]
              have h1 := hproj η (ω ⟨j, hjlt⟩) (epochTraj Φ a η z₀ ω j) hη0 hη_ep
                (htube ω j).2.1 (htube ω j).1
              have h1' : ‖ζ (j + 1) ω - ζ j ω - η ^ 2 • orderDriftTerm Φ a (ω ⟨j, hjlt⟩) (ζ j ω)‖ ≤ C_R * η ^ 3 := by
                simpa [ζ, epochTraj, hjlt] using h1
              have hzj_zero : Φ (ζ j ω) = 0 := hspec'.hPm_mem _ (by
                rcases (htube ω j).2.1 with ⟨w, hw, hd⟩; exact ⟨w, hw, by linarith⟩)
              have hjt_Icc : (j : ℝ) * η ^ 2 ∈ Set.Icc (0 : ℝ) T :=
                ⟨by positivity, le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjlt.le) (sq_nonneg η)) hK_T⟩
              have h2 : ‖η ^ 2 • (orderDrift Φ a ν (ζ j ω) - orderDrift Φ a ν (z ((j : ℝ) * η ^ 2)))‖ ≤
                  L_b * η ^ 2 * u j := by
                rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η)]
                have hbl := hb_lip (z ((j : ℝ) * η ^ 2)) (ζ j ω) (hz_ode _ hjt_Icc).1 hzj_zero
                calc η ^ 2 * ‖orderDrift Φ a ν (ζ j ω) - orderDrift Φ a ν (z ((j : ℝ) * η ^ 2))‖
                    ≤ η ^ 2 * (L_b * u j) := mul_le_mul_of_nonneg_left hbl (sq_nonneg η)
                  _ = L_b * η ^ 2 * u j := by ring
              have h3 := hode_trunc j hjlt
              have hη4 : η ^ 4 ≤ η ^ 3 := by
                have := mul_le_of_le_one_right (pow_nonneg hη0.le 3) hη_le1; simpa [pow_succ] using this
              have hLbCb : L_b * C_b * η ^ 4 ≤ L_b * C_b * η ^ 3 :=
                mul_le_mul_of_nonneg_left hη4 (mul_nonneg hLb_pos.le hCb_pos.le)
              have ht1 := norm_sub_le
                ((ζ (j + 1) ω - ζ j ω - η ^ 2 • orderDriftTerm Φ a (ω ⟨j, hjlt⟩) (ζ j ω)) +
                  η ^ 2 • (orderDrift Φ a ν (ζ j ω) - orderDrift Φ a ν (z ((j : ℝ) * η ^ 2))))
                (z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2) - η ^ 2 • orderDrift Φ a ν (z ((j : ℝ) * η ^ 2)))
              have ht2 := norm_add_le
                (ζ (j + 1) ω - ζ j ω - η ^ 2 • orderDriftTerm Φ a (ω ⟨j, hjlt⟩) (ζ j ω))
                (η ^ 2 • (orderDrift Φ a ν (ζ j ω) - orderDrift Φ a ν (z ((j : ℝ) * η ^ 2))))
              have hCρ_eq : C_ρ * η ^ 3 = C_R * η ^ 3 + L_b * C_b * η ^ 3 := by dsimp only [C_ρ]; ring
              linarith
          _ = (k : ℝ) * η ^ 2 * (C_ρ * η) + (L_b * η ^ 2) * ∑ j ∈ Finset.range k, u j := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum]
              simp [nsmul_eq_mul]; ring
          _ ≤ C_ρ * T * η + (L_b * η ^ 2) * ∑ j ∈ Finset.range k, u j := by
              have hkT : (k : ℝ) * η ^ 2 ≤ T :=
                le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg η)) hK_T
              have hCρ_nn : 0 ≤ C_ρ := by dsimp only [C_ρ]; positivity
              have hmul := mul_le_mul_of_nonneg_right hkT (mul_nonneg hCρ_nn hη0.le)
              linarith
      linarith [norm_add_le (martSum ξ k ω) (∑ j ∈ Finset.range k, rem j)]
    intro k hk
    have hCρ_nn : 0 ≤ C_ρ := by dsimp only [C_ρ]; positivity
    have hA_nn : 0 ≤ martMaxNorm ξ ω + C_ρ * T * η :=
      add_nonneg (martMaxNorm_nonneg ξ ω) (mul_nonneg (mul_nonneg hCρ_nn hT.le) hη0.le)
    have hdg := discrete_gronwall (u := u) (A := martMaxNorm ξ ω + C_ρ * T * η) (B := L_b * η ^ 2)
      hA_nn (by positivity) hrec k hk
    have hexp_le : Real.exp (L_b * η ^ 2 * (k : ℝ)) ≤ Real.exp (L_b * T) := by
      apply Real.exp_le_exp.mpr
      have hkT : (k : ℝ) * η ^ 2 ≤ T :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg η)) hK_T
      have := mul_le_mul_of_nonneg_left hkT hLb_pos.le
      linarith
    refine le_trans hdg ?_
    calc (martMaxNorm ξ ω + C_ρ * T * η) * Real.exp (L_b * η ^ 2 * (k : ℝ))
        ≤ (martMaxNorm ξ ω + C_ρ * T * η) * Real.exp (L_b * T) :=
          mul_le_mul_of_nonneg_left hexp_le hA_nn
      _ = Real.exp (L_b * T) * (martMaxNorm ξ ω + C_ρ * T * η) := mul_comm _ _
  -- Apply Doob's L² maximal inequality from `TheoryLab.Support.FiniteDoob`!
  have hdoob : ∑ ω : Fin K → Equiv.Perm (Fin N), prodWeight ν ω * (martMaxNorm ξ ω) ^ 2 ≤
      16 * C_b ^ 2 * T * η ^ 2 := by
    calc _ ≤ 4 * ∑ ω, prodWeight ν ω * ‖martSum ξ K ω‖ ^ 2 := finite_doob_l2_max hν0 hν1 hM
      _ = 4 * ∑ k : Fin K, ∑ ω, prodWeight ν ω * ‖ξ k ω‖ ^ 2 := by rw [martingale_sum_norm_sq hν1 hM]
      _ ≤ 4 * ∑ _k : Fin K, ∑ ω, prodWeight ν ω * (2 * C_b * η ^ 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ω _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ_bd k ω) 2) (prodWeight_nonneg hν0 ω)
      _ = 4 * ((K : ℝ) * (2 * C_b * η ^ 2) ^ 2) := by
          congr 1
          have hinner_sum : ∑ ω : Fin K → Equiv.Perm (Fin N), prodWeight ν ω * (2 * C_b * η ^ 2) ^ 2 =
              (2 * C_b * η ^ 2) ^ 2 := by
            rw [← Finset.sum_mul, sum_prodWeight_eq_one hν1 K, one_mul]
          simp only [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 16 * C_b ^ 2 * ((K : ℝ) * η ^ 2) * η ^ 2 := by ring
      _ ≤ 16 * C_b ^ 2 * T * η ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hK_T (by positivity : 0 ≤ 16 * C_b ^ 2)
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg η)
  -- Combine `‖θ_k - z(k η²)‖² ≤ 2 ‖ζ_k - z(k η²)‖² + 2 ‖θ_k - ζ_k‖²` and average!
  have hpt : ∀ ω : Fin K → Equiv.Perm (Fin N),
      ((Finset.range (K + 1)).sup' (by simp) fun k => ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2) ≤
        4 * Real.exp (2 * L_b * T) * ((martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2) + 2 * K_n ^ 2 * η ^ 2 := by
    intro ω
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htri : ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2 ≤
        2 * ‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ ^ 2 + 2 * ‖epochTraj Φ a η z₀ ω k - ζ k ω‖ ^ 2 := by
      have h1 : ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ≤
          ‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ + ‖epochTraj Φ a η z₀ ω k - ζ k ω‖ := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          norm_add_le (epochTraj Φ a η z₀ ω k - ζ k ω) (ζ k ω - z ((k : ℝ) * η ^ 2))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have ham : (‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ + ‖epochTraj Φ a η z₀ ω k - ζ k ω‖) ^ 2 ≤
          2 * ‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ ^ 2 + 2 * ‖epochTraj Φ a η z₀ ω k - ζ k ω‖ ^ 2 := by
        linarith [sq_nonneg (‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ - ‖epochTraj Φ a η z₀ ω k - ζ k ω‖)]
      exact le_trans hsq ham
    have hg := hgron ω k hkK
    have hgsq : ‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ ^ 2 ≤
        2 * Real.exp (2 * L_b * T) * ((martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hg 2
      have hpow : Real.exp (L_b * T) ^ 2 = Real.exp (2 * L_b * T) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have ham : (martMaxNorm ξ ω + C_ρ * T * η) ^ 2 ≤
          2 * ((martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2) := by
        linarith [sq_nonneg (martMaxNorm ξ ω - C_ρ * T * η)]
      calc ‖ζ k ω - z ((k : ℝ) * η ^ 2)‖ ^ 2
          ≤ (Real.exp (L_b * T) * (martMaxNorm ξ ω + C_ρ * T * η)) ^ 2 := hsq
        _ = Real.exp (2 * L_b * T) * (martMaxNorm ξ ω + C_ρ * T * η) ^ 2 := by rw [mul_pow, hpow]
        _ ≤ Real.exp (2 * L_b * T) * (2 * ((martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2)) :=
            mul_le_mul_of_nonneg_left ham (Real.exp_pos _).le
        _ = 2 * Real.exp (2 * L_b * T) * ((martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2) := by ring
    have hn := (htube ω k).2.2
    have hnsq : ‖epochTraj Φ a η z₀ ω k - ζ k ω‖ ^ 2 ≤ K_n ^ 2 * η ^ 2 := by
      calc ‖epochTraj Φ a η z₀ ω k - ζ k ω‖ ^ 2
          ≤ (K_n * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = K_n ^ 2 * η ^ 2 := by ring
    linarith
  refine ⟨htube_all, ?_⟩
  calc ∑ ω, prodWeight ν ω * ((Finset.range (K + 1)).sup' (by simp) fun k =>
          ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2)
      ≤ ∑ ω, prodWeight ν ω *
          (4 * Real.exp (2 * L_b * T) * ((martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2) + 2 * K_n ^ 2 * η ^ 2) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (prodWeight_nonneg hν0 ω)
    _ = 4 * Real.exp (2 * L_b * T) *
          (∑ ω, prodWeight ν ω * (martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2) + 2 * K_n ^ 2 * η ^ 2 := by
        have hsum1 := sum_prodWeight_eq_one hν1 K
        have hrew : ∀ ω, prodWeight ν ω *
            (4 * Real.exp (2 * L_b * T) * ((martMaxNorm ξ ω) ^ 2 + (C_ρ * T * η) ^ 2) + 2 * K_n ^ 2 * η ^ 2) =
            4 * Real.exp (2 * L_b * T) * (prodWeight ν ω * (martMaxNorm ξ ω) ^ 2) +
            prodWeight ν ω * (4 * Real.exp (2 * L_b * T) * (C_ρ * T * η) ^ 2 + 2 * K_n ^ 2 * η ^ 2) := fun ω => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]; ring
    _ ≤ 4 * Real.exp (2 * L_b * T) * (16 * C_b ^ 2 * T * η ^ 2 + C_ρ ^ 2 * T ^ 2 * η ^ 2) + 2 * K_n ^ 2 * η ^ 2 := by
        nlinarith [Real.exp_pos (2 * L_b * T), hdoob]
    _ = C_T * η ^ 2 := by dsimp only [C_T]; ring

/-- **Held-Out Observable Tracking Corollary (`D-ORDER-OBS`)**:
For every `L_Ψ`-Lipschitz held-out prediction map `Ψ` on `tube Φ r`,
`𝔼[max_{0 ≤ k ≤ ⌊T/η²⌋} ‖Ψ(θ_k) - Ψ(z(k η²))‖²] ≤ C_T L_Ψ² η²`. -/
theorem unprojected_epoch_sgd_observable_tracking {p q m N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}
    (hspec : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hN : 1 ≤ N)
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    {ν : Equiv.Perm (Fin N) → ℝ} (hν0 : ∀ π, 0 ≤ ν π) (hν1 : ∑ π, ν π = 1)
    {z₀ : EuclideanSpace ℝ (Fin p)} (hz₀ : Φ z₀ = 0)
    {T : ℝ} (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz_init : z 0 = z₀)
    (hz_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, Φ (z s) = 0 ∧ HasDerivAt z (orderDrift Φ a ν (z s)) s)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} {L_Ψ : ℝ} (hLΨ : 0 ≤ L_Ψ)
    (hΨ_lip : ∀ x ∈ tube Φ r, ∀ y ∈ tube Φ r, ‖Ψ x - Ψ y‖ ≤ L_Ψ * ‖x - y‖) :
    ∃ (C_T η₀ : ℝ), 0 < C_T ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor (T / η ^ 2)
        ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω *
            ((Finset.range (K + 1)).sup' (by simp) fun k =>
              ‖Ψ (epochTraj Φ a η z₀ ω k) - Ψ (z ((k : ℝ) * η ^ 2))‖ ^ 2) ≤
            C_T * L_Ψ ^ 2 * η ^ 2 := by
  obtain ⟨C_T, η₀, hCT, hη₀, htrack⟩ :=
    unprojected_epoch_sgd_holonomy_tracking hspec hN hsum0 hν0 hν1 hz₀ hT hz_init hz_ode
  refine ⟨C_T, η₀, hCT, hη₀, fun η hη0 hη1 => ?_⟩
  intro K
  obtain ⟨htube, hbd⟩ := htrack η hη0 hη1
  have hK_T : (K : ℝ) * η ^ 2 ≤ T :=
    (le_div_iff₀ (sq_pos_of_pos hη0)).mp (Nat.floor_le (div_nonneg hT.le (sq_nonneg η)))
  calc ∑ ω : Fin K → Equiv.Perm (Fin N),
        prodWeight ν ω * ((Finset.range (K + 1)).sup' (by simp) fun k =>
          ‖Ψ (epochTraj Φ a η z₀ ω k) - Ψ (z ((k : ℝ) * η ^ 2))‖ ^ 2)
      ≤ ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω * (L_Ψ ^ 2 * ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hν0 ω)
        refine Finset.sup'_le _ _ fun k hk => ?_
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkt : (k : ℝ) * η ^ 2 ∈ Set.Icc (0 : ℝ) T :=
          ⟨by positivity, le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) (sq_nonneg η)) hK_T⟩
        have hlip := hΨ_lip _ (htube ω k) _ (mem_tube_of_zero (hz_ode _ hkt).1 hspec.hr_pos.le)
        calc ‖Ψ (epochTraj Φ a η z₀ ω k) - Ψ (z ((k : ℝ) * η ^ 2))‖ ^ 2
            ≤ (L_Ψ * ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlip 2
          _ = L_Ψ ^ 2 * ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2 := by ring
          _ ≤ L_Ψ ^ 2 * ((Finset.range (K + 1)).sup' (by simp) fun j =>
                ‖epochTraj Φ a η z₀ ω j - z ((j : ℝ) * η ^ 2)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' (f := fun j => ‖epochTraj Φ a η z₀ ω j - z ((j : ℝ) * η ^ 2)‖ ^ 2) hk)
                (sq_nonneg L_Ψ)
    _ = L_Ψ ^ 2 * ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω * ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ L_Ψ ^ 2 * (C_T * η ^ 2) := mul_le_mul_of_nonneg_left hbd (sq_nonneg L_Ψ)
    _ = C_T * L_Ψ ^ 2 * η ^ 2 := by ring

/-! ### Section 5: Concrete Nonzero Observable Witness (`f_{W, φ}(x) = R_φ W x`) -/

/-- Planar rotation `R_φ v = (cos φ v₀ - sin φ v₁, sin φ v₀ + cos φ v₁)`. -/
noncomputable def rotVec (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1]

/-- Derivative of `R_φ` in `φ`: `J R_φ v = (-sin φ v₀ - cos φ v₁, cos φ v₀ - sin φ v₁)`. -/
noncomputable def rotVecJ (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-Real.sin φ * v 0 - Real.cos φ * v 1, Real.cos φ * v 0 - Real.sin φ * v 1]

/-- Extract a 2D vector from coordinates `(i, j)` of `ℝ⁵`. -/
def pair5 (i j : Fin 5) (θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![θ i, θ j]

/-- Extract the first column `w₁` of `W = [w₁, w₂]` from `θ = (w₁, w₂, φ) ∈ ℝ⁵`. -/
def rotW1 (θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) := pair5 0 1 θ

/-- Extract the second column `w₂` of `W = [w₁, w₂]` from `θ = (w₁, w₂, φ) ∈ ℝ⁵`. -/
def rotW2 (θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) := pair5 2 3 θ

/-- Training map `Φ(W, φ) = R_φ W e₁ = R_φ w₁`. -/
noncomputable def rotPhi (θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  rotVec (θ 4) (rotW1 θ)

/-- Held-out map `Ψ(W, φ) = R_φ W e₂ = R_φ w₂`. -/
noncomputable def rotPsi (θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  rotVec (θ 4) (rotW2 θ)

/-- Nearest-point projection `Π(w₁, w₂, φ) = (0, w₂, φ)` onto `rotPhi⁻¹(0)`. -/
def rotPiCLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 ![0, 0, θ 2, θ 3, θ 4]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Basis vectors `e₁, e₂ ∈ ℝ²` and `e_φ ∈ ℝ⁵`. -/
def rotE1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
def rotE2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
def rotEPhi : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0, 0, 1]

/-- Initial fiber point `z₀ = ([0, e₁], 0) = (0, 0, 1, 0, 0)`. -/
def rotInit : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 1, 0, 0]

/-- Balanced conflicting targets `a₁ = e₁, a₂ = e₂, a₃ = -e₁ - e₂`. -/
noncomputable def rotTargets : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![rotE1, rotE2, -rotE1 - rotE2]

/-- Held-out squared risk `L_te(W, φ) = ½ ‖Ψ(W, φ) - e₂‖²`. -/
noncomputable def rotTestLoss (θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (1 / 2 : ℝ) * ‖rotPsi θ - rotE2‖ ^ 2

/-- Analytic slow curves `z_+(s) = ([0, e₁], s)` and `z_-(s) = ([0, e₁], -s)`. -/
def rotSlow (σ : ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![0, 0, 1, 0, σ * s]

private lemma vec2_0 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
private lemma vec2_1 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl
private lemma vec2_mk0 (a b : ℝ) (h : 0 < 2) : (![a, b] : Fin 2 → ℝ) ⟨0, h⟩ = a := rfl
private lemma vec2_mk1 (a b : ℝ) (h : 1 < 2) : (![a, b] : Fin 2 → ℝ) ⟨1, h⟩ = b := rfl
private lemma vec5_0 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 0 = a := rfl
private lemma vec5_1 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 1 = b := rfl
private lemma vec5_2 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 2 = c := rfl
private lemma vec5_3 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 3 = d := rfl
private lemma vec5_4 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 4 = e := rfl

lemma rotVec_norm (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rotVec φ v‖ = ‖v‖ := by
  have hsq : ‖rotVec φ v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rotVec,
      vec2_0, vec2_1]
    have htrig := Real.sin_sq_add_cos_sq φ
    nlinarith
  nlinarith [norm_nonneg (rotVec φ v), norm_nonneg v]

lemma rotVecJ_norm (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rotVecJ φ v‖ = ‖v‖ := by
  have hsq : ‖rotVecJ φ v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rotVecJ,
      vec2_0, vec2_1]
    have htrig := Real.sin_sq_add_cos_sq φ
    nlinarith
  nlinarith [norm_nonneg (rotVecJ φ v), norm_nonneg v]

lemma rotPhi_eq_zero_iff (θ : EuclideanSpace ℝ (Fin 5)) :
    rotPhi θ = 0 ↔ θ 0 = 0 ∧ θ 1 = 0 := by
  have h : rotPhi θ = 0 ↔ rotW1 θ = 0 := by
    rw [← norm_eq_zero, rotPhi, rotVec_norm, norm_eq_zero]
  rw [h]
  constructor
  · intro hw
    exact ⟨by simpa [rotW1, pair5, vec2_0] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hw,
           by simpa [rotW1, pair5, vec2_1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hw⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [rotW1, pair5, h0, h1]

lemma rotTargets_sum_zero : ∑ i : Fin 3, rotTargets i = 0 := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, rotTargets, rotE1, rotE2]

lemma rotSlow_testLoss (s : ℝ) :
    rotTestLoss (rotSlow 1 s) = 1 - Real.sin s ∧ rotTestLoss (rotSlow (-1) s) = 1 + Real.sin s := by
  constructor
  · simp only [rotTestLoss, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, rotPsi, rotVec, rotW2, pair5, rotSlow, rotE2,
      vec2_0, vec2_1, vec5_2, vec5_3, vec5_4, one_mul]
    linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq s
  · simp only [rotTestLoss, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, rotPsi, rotVec, rotW2, pair5, rotSlow, rotE2,
      vec2_0, vec2_1, vec5_2, vec5_3, vec5_4, neg_one_mul, Real.cos_neg, Real.sin_neg]
    linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq s

/-- First derivative operator `DΦ(θ)[h] = R_φ h_w1 + h_φ J R_φ w₁`. -/
noncomputable def rotPhiD1 (θ : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => rotVec (θ 4) (rotW1 h) + h 4 • rotVecJ (θ 4) (rotW1 θ)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1] <;> ring }

private lemma hasFDerivAt_euclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {f : E → EuclideanSpace ℝ (Fin k)} {L : E →L[ℝ] EuclideanSpace ℝ (Fin k)} {x : E}
    (h : ∀ i : Fin k, HasFDerivAt (fun y => f y i) ((EuclideanSpace.proj i).comp L) x) :
    HasFDerivAt f L x := by
  have hpi : HasFDerivAt (fun y => (WithLp.equiv 2 (Fin k → ℝ)) (f y))
      (ContinuousLinearMap.pi fun i => (EuclideanSpace.proj i).comp L) x :=
    hasFDerivAt_pi.mpr h
  have hcomp := (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  convert hcomp using 1

private lemma hasDerivAt_euclid {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin k)} {v : EuclideanSpace ℝ (Fin k)} {s : ℝ}
    (h : ∀ i : Fin k, HasDerivAt (fun t => f t i) (v i) s) :
    HasDerivAt f v s := by
  have hpi : HasDerivAt (fun t => (WithLp.equiv 2 (Fin k → ℝ)) (f t))
      ((WithLp.equiv 2 (Fin k → ℝ)) v) s :=
    hasDerivAt_pi.mpr h
  have hcomp := (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpi
  convert hcomp using 1

lemma rotPhi_hasFDerivAt (θ : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt rotPhi (rotPhiD1 θ) θ := by
  let pr : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  have hcoord : ∀ i : Fin 5, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => x i) (pr i) θ :=
    fun i => (pr i).hasFDerivAt
  have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => Real.cos (x 4))
      ((-Real.sin (θ 4)) • pr 4) θ := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_cos (θ 4)).comp_hasFDerivAt θ (hcoord 4)
  have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => Real.sin (x 4))
      ((Real.cos (θ 4)) • pr 4) θ := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_sin (θ 4)).comp_hasFDerivAt θ (hcoord 4)
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => rotPhi x 0)
      (((Real.cos (θ 4)) • pr 0 - (Real.sin (θ 4)) • pr 1) +
        (-Real.sin (θ 4) * θ 0 - Real.cos (θ 4) * θ 1) • pr 4) θ := by
    have h1 := (hc.mul (hcoord 0)).sub (hs.mul (hcoord 1))
    convert h1 using 1
    ext h; simp [pr, EuclideanSpace.proj]; ring
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => rotPhi x 1)
      (((Real.sin (θ 4)) • pr 0 + (Real.cos (θ 4)) • pr 1) +
        (Real.cos (θ 4) * θ 0 - Real.sin (θ 4) * θ 1) • pr 4) θ := by
    have h1 := (hs.mul (hcoord 0)).add (hc.mul (hcoord 1))
    convert h1 using 1
    ext h; simp [pr, EuclideanSpace.proj]; ring
  refine hasFDerivAt_euclid fun i => ?_
  fin_cases i
  · convert hf0 using 1; ext h; simp [rotPhiD1, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, pr, EuclideanSpace.proj]; ring
  · convert hf1 using 1; ext h; simp [rotPhiD1, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, pr, EuclideanSpace.proj]; ring

lemma rotPhi_contDiff : ContDiff ℝ 3 rotPhi := by
  have hpi : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 5) => (WithLp.equiv 2 (Fin 2 → ℝ)) (rotPhi x)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · change ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 5) =>
        Real.cos (x 4) * x 0 - Real.sin (x 4) * x 1)
      fun_prop
    · change ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 5) =>
        Real.sin (x 4) * x 0 + Real.cos (x 4) * x 1)
      fun_prop
  have heq : rotPhi = WithLp.toLp 2 ∘
      (fun x : EuclideanSpace ℝ (Fin 5) => (WithLp.equiv 2 (Fin 2 → ℝ)) (rotPhi x)) := by
    funext x; simp
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private noncomputable def rotPhiD2 (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun h => v 4 • rotVecJ (x 4) (rotW1 h) + h 4 • rotVecJ (x 4) (rotW1 v) -
            (v 4 * h 4) • rotVec (x 4) (rotW1 x)
          map_add' := fun a b => by
            ext i; fin_cases i <;>
              simp only [rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1, PiLp.add_apply,
                PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
          map_smul' := fun c a => by
            ext i; fin_cases i <;>
              simp only [rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1, PiLp.add_apply,
                PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
      map_add' := fun a b => by
        ext h i; fin_cases i <;>
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.add_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      map_smul' := fun c a => by
        ext h i; fin_cases i <;>
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.smul_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }

private lemma rotPhiD2_apply (x v h : EuclideanSpace ℝ (Fin 5)) :
    rotPhiD2 x v h = v 4 • rotVecJ (x 4) (rotW1 h) + h 4 • rotVecJ (x 4) (rotW1 v) -
      (v 4 * h 4) • rotVec (x 4) (rotW1 x) := rfl

set_option maxHeartbeats 1200000 in
private noncomputable def rotPhiD3 (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) →L[ℝ]
      EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => LinearMap.toContinuousLinearMap
            { toFun := fun h =>
                -(u 4 * v 4) • rotVec (x 4) (rotW1 h) -
                (u 4 * h 4) • rotVec (x 4) (rotW1 v) -
                (v 4 * h 4) • rotVec (x 4) (rotW1 u) -
                (u 4 * v 4 * h 4) • rotVecJ (x 4) (rotW1 x)
              map_add' := fun a b => by
                ext i; fin_cases i <;>
                  simp only [rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1, PiLp.add_apply,
                    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
              map_smul' := fun c a => by
                ext i; fin_cases i <;>
                  simp only [rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1, PiLp.add_apply,
                    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
          map_add' := fun a b => by
            ext h i; fin_cases i <;>
              simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                ContinuousLinearMap.add_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1,
                PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
          map_smul' := fun c a => by
            ext h i; fin_cases i <;>
              simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                ContinuousLinearMap.smul_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1,
                PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
      map_add' := fun a b => by
        ext v h i; fin_cases i <;>
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.add_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      map_smul' := fun c a => by
        ext v h i; fin_cases i <;>
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.smul_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_1, vec2_mk0, vec2_mk1,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }

private lemma rotPhiD3_apply (x u v h : EuclideanSpace ℝ (Fin 5)) :
    rotPhiD3 x u v h =
      -(u 4 * v 4) • rotVec (x 4) (rotW1 h) -
      (u 4 * h 4) • rotVec (x 4) (rotW1 v) -
      (v 4 * h 4) • rotVec (x 4) (rotW1 u) -
      (u 4 * v 4 * h 4) • rotVecJ (x 4) (rotW1 x) := rfl

private lemma rot_hclm_fderiv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : EuclideanSpace ℝ (Fin 5) → (EuclideanSpace ℝ (Fin 5) →L[ℝ] G)}
    {L : EuclideanSpace ℝ (Fin 5) →L[ℝ] (EuclideanSpace ℝ (Fin 5) →L[ℝ] G)}
    {θ : EuclideanSpace ℝ (Fin 5)}
    (h : ∀ hvec, HasFDerivAt (fun x => f x hvec) (L.flip hvec) θ) : HasFDerivAt f L θ := by
  let mk (i : Fin 5) : G →L[ℝ] (EuclideanSpace ℝ (Fin 5) →L[ℝ] G) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 5)) G) (EuclideanSpace.proj i)
  have hfeq : f = fun x => ∑ i : Fin 5, mk i (f x (EuclideanSpace.single i 1)) := by
    funext x; ext v
    have hv : v = ∑ i : Fin 5, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Fin.sum_univ_five, EuclideanSpace.single_apply]; fin_cases j <;> simp
    conv_lhs => rw [hv, map_sum]
    simp [mk, ContinuousLinearMap.sum_apply, map_smul, EuclideanSpace.proj]
  have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
    (mk i).hasFDerivAt.comp θ (h (EuclideanSpace.single i 1))
  rw [hfeq]
  convert hs using 1
  ext u v
  have hv : v = ∑ i : Fin 5, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Fin.sum_univ_five, EuclideanSpace.single_apply]; fin_cases j <;> simp
  conv_lhs => rw [hv, map_sum]
  simp [mk, ContinuousLinearMap.sum_apply, map_smul, EuclideanSpace.proj]

private lemma rotPhiD1_hasFDerivAt (θ : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt rotPhiD1 (rotPhiD2 θ) θ := by
  let pr : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  have hcoord : ∀ i : Fin 5, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => x i) (pr i) θ :=
    fun i => (pr i).hasFDerivAt
  have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => Real.cos (x 4))
      ((-Real.sin (θ 4)) • pr 4) θ := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_cos (θ 4)).comp_hasFDerivAt θ (hcoord 4)
  have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) => Real.sin (x 4))
      ((Real.cos (θ 4)) • pr 4) θ := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_sin (θ 4)).comp_hasFDerivAt θ (hcoord 4)
  refine rot_hclm_fderiv fun h => ?_
  have hh0 := (hc.mul_const (h 0)).sub (hs.mul_const (h 1))
  have hh1 := (hs.mul_const (h 0)).add (hc.mul_const (h 1))
  have hj0 := (((hs.neg.mul (hcoord 0)).sub (hc.mul (hcoord 1))).mul_const (h 4))
  have hj1 := (((hc.mul (hcoord 0)).sub (hs.mul (hcoord 1))).mul_const (h 4))
  refine hasFDerivAt_euclid fun i => ?_
  fin_cases i
  · refine ((hh0.add hj0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [rotPhiD1, rotVec, rotVecJ, rotW1, pair5]; ring
    · ext v; simp [rotPhiD2_apply, rotVec, rotVecJ, rotW1, pair5, pr, EuclideanSpace.proj]; ring
  · refine ((hh1.add hj1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [rotPhiD1, rotVec, rotVecJ, rotW1, pair5]; ring
    · ext v; simp [rotPhiD2_apply, rotVec, rotVecJ, rotW1, pair5, pr, EuclideanSpace.proj]; ring

set_option maxHeartbeats 1200000 in
lemma rotPhi_tube_spec :
    TubularFiberSpec rotPhi rotPiCLM 1 2 3 4 1 0 1 := by
  have hnorm_coord4 : ∀ v : EuclideanSpace ℝ (Fin 5), |v 4| ≤ ‖v‖ := fun v => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (4 : Fin 5)
  have hnorm_w1 : ∀ v : EuclideanSpace ℝ (Fin 5), ‖rotW1 v‖ ≤ ‖v‖ := fun v => by
    have hsq : ‖rotW1 v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_five, Real.norm_eq_abs,
        sq_abs, rotW1, pair5, vec2_0, vec2_1]
      nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4)]
    nlinarith [norm_nonneg (rotW1 v), norm_nonneg v]
  have hrotW1_tube : ∀ θ ∈ tube rotPhi 1, ‖rotW1 θ‖ ≤ 1 := by
    intro θ ⟨z, hz, hθz⟩
    rw [rotPhi_eq_zero_iff] at hz
    have hsq : ‖rotW1 θ‖ ^ 2 ≤ ‖θ - z‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_five, Real.norm_eq_abs,
        sq_abs, rotW1, pair5, vec2_0, vec2_1, PiLp.sub_apply, hz.1, hz.2, sub_zero]
      nlinarith [sq_nonneg (θ 2 - z 2), sq_nonneg (θ 3 - z 3), sq_nonneg (θ 4 - z 4)]
    nlinarith [norm_nonneg (rotW1 θ), norm_nonneg (θ - z)]
  have hrotD1_norm : ∀ θ ∈ tube rotPhi 1, ‖rotPhiD1 θ‖ ≤ 2 := by
    intro θ hθ
    have hw1 := hrotW1_tube θ hθ
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_
    calc ‖rotVec (θ 4) (rotW1 h) + h 4 • rotVecJ (θ 4) (rotW1 θ)‖
        ≤ ‖rotVec (θ 4) (rotW1 h)‖ + |h 4| * ‖rotVecJ (θ 4) (rotW1 θ)‖ := by
          have ht := norm_add_le (rotVec (θ 4) (rotW1 h)) (h 4 • rotVecJ (θ 4) (rotW1 θ))
          rwa [norm_smul, Real.norm_eq_abs] at ht
      _ = ‖rotW1 h‖ + |h 4| * ‖rotW1 θ‖ := by rw [rotVec_norm, rotVecJ_norm]
      _ ≤ ‖h‖ + ‖h‖ * 1 := add_le_add (hnorm_w1 h) (mul_le_mul (hnorm_coord4 h) hw1 (norm_nonneg _) (norm_nonneg _))
      _ = 2 * ‖h‖ := by ring
  have hfd1_eq : fderiv ℝ rotPhi = rotPhiD1 := funext fun x => (rotPhi_hasFDerivAt x).fderiv
  have hfd2_eq : fderiv ℝ (fderiv ℝ rotPhi) = rotPhiD2 := by
    rw [hfd1_eq]; exact funext fun x => (rotPhiD1_hasFDerivAt x).fderiv
  have hD2_bd : ∀ θ ∈ tube rotPhi 1, ‖fderiv ℝ (fderiv ℝ rotPhi) θ‖ ≤ 3 := by
    intro θ hθ
    have hw1 := hrotW1_tube θ hθ
    rw [hfd2_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [rotPhiD2_apply]
    have t1 : ‖v 4 • rotVecJ (θ 4) (rotW1 h)‖ ≤ ‖v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, rotVecJ_norm]
      exact mul_le_mul (hnorm_coord4 v) (hnorm_w1 h) (norm_nonneg _) (norm_nonneg _)
    have t2 : ‖h 4 • rotVecJ (θ 4) (rotW1 v)‖ ≤ ‖v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, rotVecJ_norm]
      calc |h 4| * ‖rotW1 v‖ ≤ ‖h‖ * ‖v‖ :=
            mul_le_mul (hnorm_coord4 h) (hnorm_w1 v) (norm_nonneg _) (norm_nonneg _)
        _ = ‖v‖ * ‖h‖ := mul_comm _ _
    have t3 : ‖(v 4 * h 4) • rotVec (θ 4) (rotW1 θ)‖ ≤ ‖v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, rotVec_norm]
      calc |v 4| * |h 4| * ‖rotW1 θ‖ ≤ (‖v‖ * ‖h‖) * 1 :=
            mul_le_mul (mul_le_mul (hnorm_coord4 v) (hnorm_coord4 h) (abs_nonneg _) (norm_nonneg _))
              hw1 (norm_nonneg _) (by positivity)
        _ = ‖v‖ * ‖h‖ := mul_one _
    have ht := norm_sub_le (v 4 • rotVecJ (θ 4) (rotW1 h) + h 4 • rotVecJ (θ 4) (rotW1 v))
      ((v 4 * h 4) • rotVec (θ 4) (rotW1 θ))
    have ht' := norm_add_le (v 4 • rotVecJ (θ 4) (rotW1 h)) (h 4 • rotVecJ (θ 4) (rotW1 v))
    linarith only [t1, t2, t3, ht, ht']
  have hD3_bd : ∀ θ ∈ tube rotPhi 1, ∀ u v h : EuclideanSpace ℝ (Fin 5),
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ rotPhi)) θ u v h‖ ≤ 4 * ‖u‖ * ‖v‖ * ‖h‖ := by
    intro θ hθ u v h
    have hw1 := hrotW1_tube θ hθ
    have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ rotPhi)) θ u v h = rotPhiD3 θ u v h := by
      have hcd_d2 := ((rotPhi_contDiff.contDiffAt (x := θ)).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)
      have hd2_h : HasFDerivAt (fderiv ℝ (fderiv ℝ rotPhi))
          (fderiv ℝ (fderiv ℝ (fderiv ℝ rotPhi)) θ) θ := by
        convert (hcd_d2.differentiableAt (by norm_num)).hasFDerivAt
      have hconst_v : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 5) => v)
          (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5)) θ := hasFDerivAt_const v θ
      have hconst_h : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 5) => h)
          (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5)) θ := hasFDerivAt_const h θ
      have hline : HasDerivAt (fun s : ℝ => θ + s • u) u 0 := by
        simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ
      have hc1 : HasDerivAt (fun s : ℝ => rotPhiD2 (θ + s • u) v h)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ rotPhi)) θ u v h) 0 := by
        have hc := ((hd2_h.clm_apply hconst_v).clm_apply hconst_h).comp_hasDerivAt 0 hline
        have hc' : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ rotPhi) (θ + s • u) v h)
            (fderiv ℝ (fderiv ℝ (fderiv ℝ rotPhi)) θ u v h) 0 := by
          refine hc.congr_deriv ?_
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]
        simpa only [hfd2_eq] using hc'
      have hx0 : HasDerivAt (fun s : ℝ => θ 0 + s * u 0) (u 0) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add (θ 0)
      have hx1 : HasDerivAt (fun s : ℝ => θ 1 + s * u 1) (u 1) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).const_add (θ 1)
      have hx4 : HasDerivAt (fun s : ℝ => θ 4 + s * u 4) (u 4) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (u 4)).const_add (θ 4)
      have hcs : HasDerivAt (fun s : ℝ => Real.cos (θ 4 + s * u 4))
          (-Real.sin (θ 4) * u 4) 0 := by
        simpa only [zero_mul, add_zero] using (Real.hasDerivAt_cos (θ 4 + 0 * u 4)).comp 0 hx4
      have hsn : HasDerivAt (fun s : ℝ => Real.sin (θ 4 + s * u 4))
          (Real.cos (θ 4) * u 4) 0 := by
        simpa only [zero_mul, add_zero] using (Real.hasDerivAt_sin (θ 4 + 0 * u 4)).comp 0 hx4
      have hc2 : HasDerivAt (fun s : ℝ => rotPhiD2 (θ + s • u) v h) (rotPhiD3 θ u v h) 0 := by
        refine hasDerivAt_euclid fun i => ?_
        fin_cases i
        · have hd := ((((hsn.neg.mul_const (h 0)).sub (hcs.mul_const (h 1))).const_mul (v 4)).add
            (((hsn.neg.mul_const (v 0)).sub (hcs.mul_const (v 1))).const_mul (h 4))).sub
            (((hcs.mul hx0).sub (hsn.mul hx1)).const_mul (v 4 * h 4))
          refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
          · simp [rotPhiD2_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_mk0,
              PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          · simp [rotPhiD3_apply, rotVec, rotVecJ, rotW1, pair5, vec2_0, vec2_mk0,
              PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
            ring
        · have hd := ((((hcs.mul_const (h 0)).sub (hsn.mul_const (h 1))).const_mul (v 4)).add
            (((hcs.mul_const (v 0)).sub (hsn.mul_const (v 1))).const_mul (h 4))).sub
            (((hsn.mul hx0).add (hcs.mul hx1)).const_mul (v 4 * h 4))
          refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
          · simp [rotPhiD2_apply, rotVec, rotVecJ, rotW1, pair5, vec2_1, vec2_mk1,
              PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          · simp [rotPhiD3_apply, rotVec, rotVecJ, rotW1, pair5, vec2_1, vec2_mk1,
              PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
            ring
      exact hc1.unique hc2
    rw [h3, rotPhiD3_apply]
    have t1 : ‖-(u 4 * v 4) • rotVec (θ 4) (rotW1 h)‖ ≤ ‖u‖ * ‖v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, rotVec_norm]
      exact mul_le_mul (mul_le_mul (hnorm_coord4 u) (hnorm_coord4 v) (abs_nonneg _) (norm_nonneg _))
        (hnorm_w1 h) (norm_nonneg _) (by positivity)
    have t2 : ‖(u 4 * h 4) • rotVec (θ 4) (rotW1 v)‖ ≤ ‖u‖ * ‖v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, rotVec_norm]
      calc |u 4| * |h 4| * ‖rotW1 v‖ ≤ (‖u‖ * ‖h‖) * ‖v‖ :=
            mul_le_mul (mul_le_mul (hnorm_coord4 u) (hnorm_coord4 h) (abs_nonneg _) (norm_nonneg _))
              (hnorm_w1 v) (norm_nonneg _) (by positivity)
        _ = ‖u‖ * ‖v‖ * ‖h‖ := by ring
    have t3 : ‖(v 4 * h 4) • rotVec (θ 4) (rotW1 u)‖ ≤ ‖u‖ * ‖v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, rotVec_norm]
      calc |v 4| * |h 4| * ‖rotW1 u‖ ≤ (‖v‖ * ‖h‖) * ‖u‖ :=
            mul_le_mul (mul_le_mul (hnorm_coord4 v) (hnorm_coord4 h) (abs_nonneg _) (norm_nonneg _))
              (hnorm_w1 u) (norm_nonneg _) (by positivity)
        _ = ‖u‖ * ‖v‖ * ‖h‖ := by ring
    have t4 : ‖(u 4 * v 4 * h 4) • rotVecJ (θ 4) (rotW1 θ)‖ ≤ ‖u‖ * ‖v‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, rotVecJ_norm]
      calc |u 4| * |v 4| * |h 4| * ‖rotW1 θ‖ ≤ (‖u‖ * ‖v‖ * ‖h‖) * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul (hnorm_coord4 u) (hnorm_coord4 v) (abs_nonneg _) (norm_nonneg _))
              (hnorm_coord4 h) (abs_nonneg _) (by positivity)) hw1 (norm_nonneg _) (by positivity)
        _ = ‖u‖ * ‖v‖ * ‖h‖ := mul_one _
    have ht1 := norm_sub_le (-(u 4 * v 4) • rotVec (θ 4) (rotW1 h) - (u 4 * h 4) • rotVec (θ 4) (rotW1 v) -
      (v 4 * h 4) • rotVec (θ 4) (rotW1 u)) ((u 4 * v 4 * h 4) • rotVecJ (θ 4) (rotW1 θ))
    have ht2 := norm_sub_le (-(u 4 * v 4) • rotVec (θ 4) (rotW1 h) - (u 4 * h 4) • rotVec (θ 4) (rotW1 v))
      ((v 4 * h 4) • rotVec (θ 4) (rotW1 u))
    have ht3 := norm_sub_le (-(u 4 * v 4) • rotVec (θ 4) (rotW1 h)) ((u 4 * h 4) • rotVec (θ 4) (rotW1 v))
    linarith
  exact
    { hr_pos := zero_lt_one
      hM₁_pos := by norm_num
      hM₂_pos := by norm_num
      hM₃_pos := by norm_num
      hP₁_pos := zero_lt_one
      hP₂_nn := le_rfl
      hκ_pos := zero_lt_one
      hΦ_cd := fun x _ => rotPhi_contDiff.contDiffAt
      hPm_cd := fun x _ => rotPiCLM.contDiff.contDiffAt
      hPm_mem := fun x _ => (rotPhi_eq_zero_iff _).mpr ⟨rfl, rfl⟩
      hPm_fix := fun z hz => by
        rw [rotPhi_eq_zero_iff] at hz
        ext i; fin_cases i <;> simp [rotPiCLM, hz.1, hz.2]
      hPm_nearest := fun x _ z hz => by
        rw [rotPhi_eq_zero_iff] at hz
        have hsq : ‖x - rotPiCLM x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, rotPiCLM, hz.1, hz.2]
          linarith only [sq_nonneg (x.ofLp 2 - z.ofLp 2), sq_nonneg (x.ofLp 3 - z.ofLp 3),
            sq_nonneg (x.ofLp 4 - z.ofLp 4)]
        nlinarith only [hsq, norm_nonneg (x - rotPiCLM x), norm_nonneg (x - z)]
      hΦ_d1 := fun x hx => by rw [(rotPhi_hasFDerivAt x).fderiv]; exact hrotD1_norm x hx
      hΦ_d2 := hD2_bd
      hΦ_d3 := hD3_bd
      hPm_d1 := fun x _ => by
        rw [rotPiCLM.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        have hsq : ‖rotPiCLM v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, rotPiCLM]
          linarith only [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
        nlinarith only [hsq, norm_nonneg (rotPiCLM v), norm_nonneg v]
      hPm_d2 := fun x _ => by
        have hfd : fderiv ℝ rotPiCLM = fun _ => rotPiCLM := funext fun _ => rotPiCLM.fderiv
        rw [hfd, fderiv_const_apply]
        refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_
        rw [ContinuousLinearMap.zero_apply, zero_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w => ?_
        rw [ContinuousLinearMap.zero_apply, zero_mul, norm_zero]
        exact le_rfl
      hgram := fun z hz u => by
        rw [rotPhi_eq_zero_iff] at hz
        have hX : horizField rotPhi u z = WithLp.toLp 2
            ![Real.cos (z 4) * u 0 + Real.sin (z 4) * u 1,
              -Real.sin (z 4) * u 0 + Real.cos (z 4) * u 1, 0, 0, 0] := by
          refine ext_inner_right ℝ fun v => ?_
          rw [inner_horizField_eq_inner_fderiv u (rotPhi_hasFDerivAt z).differentiableAt v,
            (rotPhi_hasFDerivAt z).fderiv]
          simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_five, RCLike.inner_apply,
            conj_trivial, rotPhiD1, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, rotVec, rotVecJ, rotW1, pair5, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, hz.1, hz.2, mul_zero,
            sub_zero, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hX]
        have hsq : ‖WithLp.toLp 2
            ![Real.cos (z 4) * u 0 + Real.sin (z 4) * u 1,
              -Real.sin (z 4) * u 0 + Real.cos (z 4) * u 1, 0, 0, 0]‖ ^ 2 = ‖u‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_five, Real.norm_eq_abs,
            sq_abs, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
            Matrix.head_cons]
          nlinarith [Real.sin_sq_add_cos_sq (z 4)]
        linarith [hsq] }

/-- Exact vertical coupling tensors on the zero fiber `w₁ = 0`:
`S_z(u, v) = (v₀ u₁ - v₁ u₀) e_φ`, `S_z⁺ = 0`, `S_z⁻(e₁, e₂) = -e_φ`. -/
lemma rotPhi_vertCoupling_on_fiber {z : EuclideanSpace ℝ (Fin 5)} (hz : rotPhi z = 0)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    vertCoupling rotPhi z u v = (v 0 * u 1 - v 1 * u 0) • rotEPhi ∧
    vertCouplingPlus rotPhi z u v = 0 ∧
    vertCouplingMinus rotPhi z u v = (v 0 * u 1 - v 1 * u 0) • rotEPhi := by
  have hz01 := (rotPhi_eq_zero_iff z).mp hz
  have hXu : ∀ (u' : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 5)),
      horizField rotPhi u' x = WithLp.toLp 2
      ![Real.cos (x 4) * u' 0 + Real.sin (x 4) * u' 1,
        -Real.sin (x 4) * u' 0 + Real.cos (x 4) * u' 1,
        0, 0,
        (-Real.sin (x 4) * x 0 - Real.cos (x 4) * x 1) * u' 0 +
          (Real.cos (x 4) * x 0 - Real.sin (x 4) * x 1) * u' 1] := by
    intro u' x
    refine ext_inner_right ℝ fun h => ?_
    rw [inner_horizField_eq_inner_fderiv u' (rotPhi_hasFDerivAt x).differentiableAt h,
      (rotPhi_hasFDerivAt x).fderiv]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_five, RCLike.inner_apply,
      conj_trivial, rotPhiD1, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, rotVec, rotVecJ, rotW1, pair5, WithLp.ofLp_toLp,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hXvz : horizField rotPhi v z = WithLp.toLp 2
      ![Real.cos (z 4) * v 0 + Real.sin (z 4) * v 1,
        -Real.sin (z 4) * v 0 + Real.cos (z 4) * v 1, 0, 0, 0] := by
    rw [hXu v z]; ext i; fin_cases i <;> simp [hz01.1, hz01.2]
  have hproj_eq : vertProj rotPhi z = rotPiCLM := by
    have hp := rotPhi_tube_spec.fderiv_proj_eq_vertProj hz
    rw [rotPiCLM.fderiv] at hp
    funext w
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) => L w) hp.symm
  have hS : ∀ u' v' : EuclideanSpace ℝ (Fin 2),
      vertCoupling rotPhi z u' v' = (v' 0 * u' 1 - v' 1 * u' 0) • rotEPhi := by
    intro u' v'
    unfold vertCoupling rawCoupling
    rw [hproj_eq]
    have h4 : HasDerivAt (fun t : ℝ => (horizField rotPhi u' (z + t • horizField rotPhi v' z)) 4)
        (v' 0 * u' 1 - v' 1 * u' 0) 0 := by
      have hfun : (fun t : ℝ => (horizField rotPhi u' (z + t • horizField rotPhi v' z)) 4) =
          fun t : ℝ =>
            t * ((-Real.sin (z 4) * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1) -
                  Real.cos (z 4) * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1)) * u' 0 +
                 (Real.cos (z 4) * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1) -
                  Real.sin (z 4) * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1)) * u' 1) := by
        funext t
        have hline4 : (z + t • horizField rotPhi v' z) 4 = z 4 := by
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hXu v' z]
          have h4z : (WithLp.toLp 2 ![Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1,
            -Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1, 0, 0,
            (-Real.sin (z 4) * z 0 - Real.cos (z 4) * z 1) * v' 0 +
              (Real.cos (z 4) * z 0 - Real.sin (z 4) * z 1) * v' 1]) 4 =
            (-Real.sin (z 4) * z 0 - Real.cos (z 4) * z 1) * v' 0 +
              (Real.cos (z 4) * z 0 - Real.sin (z 4) * z 1) * v' 1 := rfl
          rw [h4z, hz01.1, hz01.2]; ring
        rw [hXu u' (z + t • horizField rotPhi v' z), hline4]
        have h0 : (z + t • horizField rotPhi v' z) 0 =
            t * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1) := by
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hXu v' z, hz01.1]
          change 0 + t * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1) = _; ring
        have h1 : (z + t • horizField rotPhi v' z) 1 =
            t * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1) := by
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hXu v' z, hz01.2]
          change 0 + t * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1) = _; ring
        rw [h0, h1]
        change (-Real.sin (z 4) * (t * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1)) -
            Real.cos (z 4) * (t * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1))) * u' 0 +
          (Real.cos (z 4) * (t * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1)) -
            Real.sin (z 4) * (t * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1))) * u' 1 = _
        ring
      rw [hfun]
      have hval : (-Real.sin (z 4) * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1) -
            Real.cos (z 4) * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1)) * u' 0 +
           (Real.cos (z 4) * (Real.cos (z 4) * v' 0 + Real.sin (z 4) * v' 1) -
            Real.sin (z 4) * (-Real.sin (z 4) * v' 0 + Real.cos (z 4) * v' 1)) * u' 1 =
          v' 0 * u' 1 - v' 1 * u' 0 := by
        linear_combination (v' 0 * u' 1 - v' 1 * u' 0) * Real.sin_sq_add_cos_sq (z 4)
      rw [hval]; simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v' 0 * u' 1 - v' 1 * u' 0)
    have hdiff := differentiableAt_horizField (θ := z) u'
      (rotPhi_contDiff.contDiffAt.of_le (by norm_num))
    have hline : HasDerivAt (fun t : ℝ => z + t • horizField rotPhi v' z) (horizField rotPhi v' z) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add z
    have hdiff' : HasFDerivAt (horizField rotPhi u') (fderiv ℝ (horizField rotPhi u') z)
        (z + (0 : ℝ) • horizField rotPhi v' z) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hfd_line := (EuclideanSpace.proj (4 : Fin 5)).hasFDerivAt.comp_hasDerivAt 0
      (hdiff'.comp_hasDerivAt 0 hline)
    have hcoord4 : fderiv ℝ (horizField rotPhi u') z (horizField rotPhi v' z) 4 =
        v' 0 * u' 1 - v' 1 * u' 0 := by
      have := hfd_line.unique h4
      simpa [EuclideanSpace.proj] using this
    have hcoord23 : ∀ k : Fin 5, (k = 2 ∨ k = 3) →
        fderiv ℝ (horizField rotPhi u') z (horizField rotPhi v' z) k = 0 := by
      intro k hk
      have hc : (fun t : ℝ => (horizField rotPhi u' (z + t • horizField rotPhi v' z)) k) = fun _ => 0 := by
        funext t; rcases hk with rfl | rfl <;> (rw [hXu u']; rfl)
      have hd' : HasDerivAt (fun t : ℝ => (horizField rotPhi u' (z + t • horizField rotPhi v' z)) k)
          ((fderiv ℝ (horizField rotPhi u') z (horizField rotPhi v' z)) k) 0 := by
        simpa [Function.comp_def, EuclideanSpace.proj] using
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0
            (hdiff'.comp_hasDerivAt 0 hline)
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
      rw [hc] at hd'
      exact hd'.unique h0
    ext i; fin_cases i
    · simp [rotPiCLM, rotEPhi]
    · simp [rotPiCLM, rotEPhi]
    · simp [rotPiCLM, rotEPhi, hcoord23 2 (Or.inl rfl)]
    · simp [rotPiCLM, rotEPhi, hcoord23 3 (Or.inr rfl)]
    · simp [rotPiCLM, rotEPhi, hcoord4]
  refine ⟨hS u v, ?_, ?_⟩
  · unfold vertCouplingPlus; rw [hS u v, hS v u, ← add_smul]
    have : (v 0 * u 1 - v 1 * u 0) + (u 0 * v 1 - u 1 * v 0) = 0 := by ring
    rw [this, zero_smul, smul_zero]
  · unfold vertCouplingMinus; rw [hS u v, hS v u, ← sub_smul, smul_smul]
    have : (2⁻¹ : ℝ) * ((v 0 * u 1 - v 1 * u 0) - (u 0 * v 1 - u 1 * v 0)) =
        v 0 * u 1 - v 1 * u 0 := by ring
    rw [this]

/-- **Concrete Witness (`D-ORDER-OBS`)**:
Forward order `(1, 2, 3)` vs. reverse order `(3, 2, 1)` on `f_{W, φ}(x) = R_φ W x` (`W₀ = [0, e₁]`,
`φ₀ = 0`, `a = (e₁, e₂, -e₁ - e₂)`) with **zero projection** in the optimizer:
- `S_z⁺ = 0` and `S_z⁻(e₁, e₂) = -e_φ`;
- Slow limits satisfy `φ_±(s) = ±s`, training outputs `Φ(z_±(s)) = 0`, and held-out risks
  `L_te^±(s) = 1 ∓ sin s` (`0` vs `2` at `s = π/2`);
- Full unprojected Euler trajectories track `z_±` at rate `O(η²)` in squared error over `[0, π/2]`. -/
theorem rotation_epoch_order_obs_witness :
    let ν_fwd : Equiv.Perm (Fin 3) → ℝ := fun π => if π = 1 then 1 else 0
    let ν_rev : Equiv.Perm (Fin 3) → ℝ := fun π => if π = Equiv.swap 0 2 then 1 else 0
    (∀ z, rotPhi z = 0 → vertCouplingPlus rotPhi z rotE1 rotE2 = 0 ∧
        vertCouplingMinus rotPhi z rotE1 rotE2 = -rotEPhi) ∧
    (∀ s : ℝ, rotPhi (rotSlow 1 s) = 0 ∧ rotPhi (rotSlow (-1) s) = 0 ∧
        rotTestLoss (rotSlow 1 s) = 1 - Real.sin s ∧ rotTestLoss (rotSlow (-1) s) = 1 + Real.sin s) ∧
    (rotTestLoss (rotSlow 1 (Real.pi / 2)) = 0 ∧ rotTestLoss (rotSlow (-1) (Real.pi / 2)) = 2) ∧
    (∃ (C η₀ : ℝ), 0 < C ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor ((Real.pi / 2) / η ^ 2)
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => (1 : Equiv.Perm (Fin 3))) k -
              rotSlow 1 ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C * η ^ 2 ∧
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => Equiv.swap (0 : Fin 3) 2) k -
              rotSlow (-1) ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C * η ^ 2) := by
  intro ν_fwd ν_rev
  have hS_witness : ∀ z, rotPhi z = 0 → vertCouplingPlus rotPhi z rotE1 rotE2 = 0 ∧
      vertCouplingMinus rotPhi z rotE1 rotE2 = -rotEPhi := by
    intro z hz
    obtain ⟨_, hp, hm⟩ := rotPhi_vertCoupling_on_fiber hz rotE1 rotE2
    exact ⟨hp, by simpa [rotE1, rotE2] using hm⟩
  have hrisk_pi2 : rotTestLoss (rotSlow 1 (Real.pi / 2)) = 0 ∧
      rotTestLoss (rotSlow (-1) (Real.pi / 2)) = 2 := by
    obtain ⟨h1, h2⟩ := rotSlow_testLoss (Real.pi / 2)
    rw [Real.sin_pi_div_two] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hdrift_fwd : ∀ z, rotPhi z = 0 → orderDrift rotPhi rotTargets ν_fwd z = rotEPhi := by
    intro z hz
    simp only [orderDrift, ν_fwd, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold orderDriftTerm
    have hp0 : ∀ i : Fin 3, vertCouplingPlus rotPhi z (rotTargets i) (rotTargets i) = 0 :=
      fun i => (rotPhi_vertCoupling_on_fiber hz _ _).2.1
    simp_rw [hp0, Finset.sum_const_zero, smul_zero, zero_sub]
    have hm : ∀ i j : Fin 3, vertCouplingMinus rotPhi z (rotTargets i) (rotTargets j) =
        (rotTargets j 0 * rotTargets i 1 - rotTargets j 1 * rotTargets i 0) • rotEPhi :=
      fun i j => (rotPhi_vertCoupling_on_fiber hz _ _).2.2
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.isValue, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show (1 : Fin 3) < 2 by decide, ↓reduceIte,
      not_lt.mpr (show (0 : Fin 3) ≤ 0 by decide), not_lt.mpr (show (0 : Fin 3) ≤ 1 by decide),
      not_lt.mpr (show (0 : Fin 3) ≤ 2 by decide), not_lt.mpr (show (1 : Fin 3) ≤ 1 by decide),
      not_lt.mpr (show (1 : Fin 3) ≤ 2 by decide), not_lt.mpr (show (2 : Fin 3) ≤ 2 by decide),
      Equiv.Perm.coe_one, id_eq, hm, add_zero, zero_add]
    ext i; fin_cases i <;> simp [rotTargets, rotE1, rotE2, rotEPhi] <;> ring
  have hdrift_rev : ∀ z, rotPhi z = 0 → orderDrift rotPhi rotTargets ν_rev z = -rotEPhi := by
    intro z hz
    simp only [orderDrift, ν_rev, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold orderDriftTerm
    have hp0 : ∀ i : Fin 3, vertCouplingPlus rotPhi z (rotTargets i) (rotTargets i) = 0 :=
      fun i => (rotPhi_vertCoupling_on_fiber hz _ _).2.1
    simp_rw [hp0, Finset.sum_const_zero, smul_zero, zero_sub]
    have hm : ∀ i j : Fin 3, vertCouplingMinus rotPhi z (rotTargets i) (rotTargets j) =
        (rotTargets j 0 * rotTargets i 1 - rotTargets j 1 * rotTargets i 0) • rotEPhi :=
      fun i j => (rotPhi_vertCoupling_on_fiber hz _ _).2.2
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.isValue, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show (1 : Fin 3) < 2 by decide, ↓reduceIte,
      not_lt.mpr (show (0 : Fin 3) ≤ 0 by decide), not_lt.mpr (show (0 : Fin 3) ≤ 1 by decide),
      not_lt.mpr (show (0 : Fin 3) ≤ 2 by decide), not_lt.mpr (show (1 : Fin 3) ≤ 1 by decide),
      not_lt.mpr (show (1 : Fin 3) ≤ 2 by decide), not_lt.mpr (show (2 : Fin 3) ≤ 2 by decide),
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide),
      hm, add_zero, zero_add]
    ext i; fin_cases i <;> simp [rotTargets, rotE1, rotE2, rotEPhi] <;> ring
  have hslow_d : ∀ (σ s : ℝ), HasDerivAt (rotSlow σ) (σ • rotEPhi) s := by
    intro σ s
    refine hasDerivAt_euclid fun i => ?_
    fin_cases i
    · simpa [rotSlow, rotEPhi] using hasDerivAt_const s (0 : ℝ)
    · simpa [rotSlow, rotEPhi] using hasDerivAt_const s (0 : ℝ)
    · simpa [rotSlow, rotEPhi] using hasDerivAt_const s (1 : ℝ)
    · simpa [rotSlow, rotEPhi] using hasDerivAt_const s (0 : ℝ)
    · simpa [rotSlow, rotEPhi] using (hasDerivAt_id s).const_mul σ
  have hinit_zero : rotPhi rotInit = 0 := (rotPhi_eq_zero_iff _).mpr ⟨rfl, rfl⟩
  have hslow_zero : ∀ σ s, rotPhi (rotSlow σ s) = 0 := fun σ s => (rotPhi_eq_zero_iff _).mpr ⟨rfl, rfl⟩
  obtain ⟨Cf, ηf, hCf, hηf, hf⟩ := unprojected_epoch_sgd_holonomy_tracking
    rotPhi_tube_spec (by omega : 1 ≤ 3) rotTargets_sum_zero
    (fun π => by change 0 ≤ if π = 1 then (1 : ℝ) else 0; split_ifs <;> norm_num)
    (by show ∑ π : Equiv.Perm (Fin 3), (if π = 1 then (1 : ℝ) else 0) = 1; simp)
    hinit_zero (by positivity : 0 < Real.pi / 2)
    (z := rotSlow 1) (by ext i; fin_cases i <;> simp [rotSlow, rotInit])
    (fun s _ => ⟨hslow_zero 1 s, by rw [hdrift_fwd _ (hslow_zero 1 s)]; simpa using hslow_d 1 s⟩)
  obtain ⟨Cr, ηr, hCr, hηr, hr⟩ := unprojected_epoch_sgd_holonomy_tracking
    rotPhi_tube_spec (by omega : 1 ≤ 3) rotTargets_sum_zero
    (fun π => by change 0 ≤ if π = Equiv.swap 0 2 then (1 : ℝ) else 0; split_ifs <;> norm_num)
    (by show ∑ π : Equiv.Perm (Fin 3), (if π = Equiv.swap 0 2 then (1 : ℝ) else 0) = 1; simp)
    hinit_zero (by positivity : 0 < Real.pi / 2)
    (z := rotSlow (-1)) (by ext i; fin_cases i <;> simp [rotSlow, rotInit])
    (fun s _ => ⟨hslow_zero (-1) s, by rw [hdrift_rev _ (hslow_zero (-1) s)]; simpa using hslow_d (-1) s⟩)
  refine ⟨hS_witness, fun s => ⟨hslow_zero 1 s, hslow_zero (-1) s, (rotSlow_testLoss s).1, (rotSlow_testLoss s).2⟩,
    hrisk_pi2, max Cf Cr, min ηf ηr, lt_max_of_lt_left hCf, lt_min hηf hηr, fun η hη0 hη1 => ?_⟩
  intro K
  have h1 := (hf η hη0 (le_trans hη1 (min_le_left _ _))).2
  have h2 := (hr η hη0 (le_trans hη1 (min_le_right _ _))).2
  have hw1 : ∀ ω : Fin K → Equiv.Perm (Fin 3),
      prodWeight ν_fwd ω = if ω = fun _ => 1 then 1 else 0 := by
    intro ω; unfold prodWeight
    by_cases h : ω = fun _ => 1
    · subst h; simp [ν_fwd]
    · simp only [h, ↓reduceIte]
      have ⟨k, hk⟩ : ∃ k, ω k ≠ 1 := by
        by_contra hall; push_neg at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [ν_fwd, hk])
  have hw2 : ∀ ω : Fin K → Equiv.Perm (Fin 3),
      prodWeight ν_rev ω = if ω = fun _ => Equiv.swap 0 2 then 1 else 0 := by
    intro ω; unfold prodWeight
    by_cases h : ω = fun _ => Equiv.swap 0 2
    · subst h; simp [ν_rev]
    · simp only [h, ↓reduceIte]
      have ⟨k, hk⟩ : ∃ k, ω k ≠ Equiv.swap 0 2 := by
        by_contra hall; push_neg at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [ν_rev, hk])
  have h1' : ((Finset.range (K + 1)).sup' (by simp) fun k =>
      ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => (1 : Equiv.Perm (Fin 3))) k -
        rotSlow 1 ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ Cf * η ^ 2 := by
    have heq : ∑ ω : Fin K → Equiv.Perm (Fin 3), prodWeight ν_fwd ω *
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
          ‖epochTraj rotPhi rotTargets η rotInit ω k - rotSlow 1 ((k : ℝ) * η ^ 2)‖ ^ 2) =
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
          ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => (1 : Equiv.Perm (Fin 3))) k -
            rotSlow 1 ((k : ℝ) * η ^ 2)‖ ^ 2) := by
      rw [Finset.sum_eq_single (fun _ : Fin K => (1 : Equiv.Perm (Fin 3)))]
      · rw [hw1]; simp
      · intro ω _ hne; rw [hw1, if_neg hne, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    linarith
  have h2' : ((Finset.range (K + 1)).sup' (by simp) fun k =>
      ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => Equiv.swap (0 : Fin 3) 2) k -
        rotSlow (-1) ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ Cr * η ^ 2 := by
    have heq : ∑ ω : Fin K → Equiv.Perm (Fin 3), prodWeight ν_rev ω *
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
          ‖epochTraj rotPhi rotTargets η rotInit ω k - rotSlow (-1) ((k : ℝ) * η ^ 2)‖ ^ 2) =
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
          ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => Equiv.swap (0 : Fin 3) 2) k -
            rotSlow (-1) ((k : ℝ) * η ^ 2)‖ ^ 2) := by
      rw [Finset.sum_eq_single (fun _ : Fin K => Equiv.swap (0 : Fin 3) 2)]
      · rw [hw2]; simp
      · intro ω _ hne; rw [hw2, if_neg hne, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    linarith
  exact ⟨le_trans h1' (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η)),
         le_trans h2' (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η))⟩

end TheoryLab.NNSubRiemannian.D46EpochOrderHolonomy
