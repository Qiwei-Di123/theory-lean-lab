import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O46WideAsymmetricPolarTwoCycle
import TheoryLab.NNSubRiemannian.M37WidePolarGaussianLaw

/-!
# O46-R Closure (`O46WidePolarOneByNAe.lean` | Reuses Immutable ID `O46`):
# Unconditional Lebesgue-a.e. Top-Mode Convergence for `1 × n` Wide Asymmetric Polar Descent

Advances the reopened `O46-R` obligation from the Post-R2 Audit in `CONJECTURES.md` by
discharging the trajectory-wide avoidance hypothesis `∀ t, Y t 0 ≠ 0` of
`O46WideTwoCycle.wide_polar_1xn_global_top_mode_convergence` for **Lebesgue-almost-every**
initialization `Y₀ : Fin n → ℝ` (for arbitrary `n ≥ 1`, `0 < lam_i < 1`, `0 < k_i`, `η, s > 0`,
and unique strict top multiplier `μ_0 > μ_i` for `i ≠ 0`):

1. **Diagonal Coordinate Reduction & Smooth Polar Step Map**:
   In `u_j = k_j y_j` coordinates (`u ≠ 0`, `r = ‖u‖₂`), the step map is
   `G(u)_j = φ_j(r) u_j` with `φ_j(r) = 1 - lam_j - c k_j / r` (`c = η s > 0`).
   We prove `G` is `C^∞` (in particular `ContDiffAt ℝ 1`) on `{u ≠ 0}` with exact Fréchet
   derivative matrix `J(u) = diag(φ(r)) + (c / r³) (k ⊙ u) uᵀ`.
2. **Exact Rank-1 Jacobian & Polynomial Zero-Set Nullity**:
   Using `Matrix.det_one_add_mul_comm`, on `{u ≠ 0 ∧ ∀ j, φ_j(r) ≠ 0}`:
   `r^{n+2} det J(u) = r² ∏_j (r(1 - lam_j) - c k_j) + c ∑_j k_j u_j² ∏_{l ≠ j} (r(1 - lam_l) - c k_l)`.
   Splitting powers of `r` mod `r² = ∑ u_l²` into `p_ev(u) + r p_od(u)` produces a single
   multivariate polynomial `P_det = p_ev² - R₂ p_od²`, proved nonzero by plugging in `u = t e₀`
   at `t = 1 + ∑_j c k_j / (1 - lam_j)` (where `-c k₀` and `+c k₀` cancel!).
   Applying `M37GaussianLaw.mvPolynomial_zero_set_volume_zero` yields `volume Ω_regᶜ = 0`.
3. **Luzin `N⁻¹` (`QuasiMeasurePreserving G volume volume`)**:
   On the open regular set `Ω_reg`, `ContDiffAt` + `HasStrictFDerivAt.toOpenPartialHomeomorph`
   + `HasFDerivAt.of_local_left_inverse` give a local differentiable inverse around every
   `G(u)`. By `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` and
   second-countability of `Fin n → ℝ`, `volume (G⁻¹' N) = 0` for every Lebesgue-null set `N`!
4. **Unconditional `1 × n` Lebesgue-a.e. Top-Mode Convergence (`wide_polar_1xn_ae_top_mode_convergence`)**:
   Iterating `G`'s `QuasiMeasurePreserving` property kills `⋃_t {u : (G^[t] u)₀ = 0}`, proving
   that for `volume`-a.e. `Y₀ : Fin n → ℝ`, `∀ t, Y t 0 ≠ 0`, `α_t → 1 / μ_0`, `Y_t i → 0`
   (`i ≠ 0`), and `∃ σ ∈ {+1, -1}, (-1)^t Y_t 0 → σ η s / (2 - lam_0)`!
5. **Witness Bridge (`wide_polar_1xn_counterexample_on_null_sphere`)**:
   Verifies that `O46.wide_polar_1xn_zero_hit_counterexample`'s initial point `Y₀ = (√15/2, 1)`
   lies squarely on the exact Lebesgue-null critical sphere `φ₀(‖k ⊙ Y₀‖₂) = 0` (`‖u‖₂ = 4`).

*Honest scope note*: General `m ≥ 2` matrix Lebesgue-a.e. principal-subspace convergence
(nonprincipal saddle stable-manifold avoidance) remains open.
-/

open scoped BigOperators Matrix
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O46WideTwoCycle
open TheoryLab.NNSubRiemannian.M37GaussianLaw

namespace TheoryLab.NNSubRiemannian.O46WidePolarOneByNAe

/-! ### 1. Normalized `u = k ⊙ y` Polar Step Map & Exact Fréchet Derivative -/

private noncomputable def uSqNorm {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ j : Fin n, u j ^ 2

private noncomputable def uNorm {n : ℕ} (u : Fin n → ℝ) : ℝ := Real.sqrt (uSqNorm u)

private lemma uNorm_eq_vecNorm2 {n : ℕ} (u : Fin n → ℝ) : uNorm u = O45AsymmetricPolar.vecNorm2 u := by
  unfold uNorm uSqNorm O45AsymmetricPolar.vecNorm2 dotProduct
  congr 1; refine Finset.sum_congr rfl fun j _ => sq (u j)

private lemma uSqNorm_pos_of_ne_zero {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < uSqNorm u := by
  have ⟨j, hj⟩ : ∃ j : Fin n, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  exact Finset.sum_pos' (fun i _ => sq_nonneg (u i)) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩

private lemma uNorm_pos_of_ne_zero {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < uNorm u :=
  Real.sqrt_pos.mpr (uSqNorm_pos_of_ne_zero hu)

private lemma uNorm_sq {n : ℕ} (u : Fin n → ℝ) : uNorm u ^ 2 = uSqNorm u :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private noncomputable def phi {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) (j : Fin n) (r : ℝ) : ℝ :=
  1 - lam j - c * k j / r

private noncomputable def polarStepU {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    (u : Fin n → ℝ) : Fin n → ℝ :=
  fun j => phi lam k c j (uNorm u) * u j

private lemma polarStepU_conj {n : ℕ} (lam k : Fin n → ℝ) (η s : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    k j * ((1 - lam j) * y j - (η * s) * (k j * y j / O45AsymmetricPolar.vecNorm2 (fun l => k l * y l))) =
      polarStepU lam k (η * s) (fun l => k l * y l) j := by
  unfold polarStepU phi
  rw [uNorm_eq_vecNorm2]
  ring

private lemma contDiff_uSqNorm {n : ℕ} : ContDiff ℝ ⊤ (uSqNorm (n := n)) := by
  unfold uSqNorm
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2

private lemma contDiffAt_uNorm {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ 1 (uNorm (n := n)) u := by
  unfold uNorm
  exact (Real.contDiffAt_sqrt (uSqNorm_pos_of_ne_zero hu).ne').comp u
    (contDiff_uSqNorm.contDiffAt.of_le (by simp))

private lemma contDiffAt_polarStepU {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {u : Fin n → ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ 1 (polarStepU lam k c) u := by
  rw [contDiffAt_pi]
  intro j
  have hnorm := contDiffAt_uNorm hu
  have hne : uNorm u ≠ 0 := (uNorm_pos_of_ne_zero hu).ne'
  have hphi : ContDiffAt ℝ 1 (fun w => 1 - lam j - c * k j / uNorm w) u :=
    contDiffAt_const.sub (contDiffAt_const.div hnorm hne)
  exact hphi.mul (contDiff_apply ℝ ℝ j).contDiffAt

private lemma measurable_polarStepU {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) :
    Measurable (polarStepU lam k c) := by
  refine measurable_pi_lambda _ fun j => ?_
  have hnorm : Measurable (uNorm (n := n)) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).pow_const 2)
  exact (measurable_const.sub (measurable_const.div hnorm)).mul (measurable_pi_apply j)

private noncomputable def polarJacCLM {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    (u : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    phi lam k c i (uNorm u) • ContinuousLinearMap.proj (R := ℝ) i +
      (c * k i * u i / uNorm u ^ 3) •
        ∑ j : Fin n, u j • ContinuousLinearMap.proj (R := ℝ) j

private lemma hasFDerivAt_polarStepU {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {u : Fin n → ℝ} (hu : u ≠ 0) :
    HasFDerivAt (polarStepU lam k c) (polarJacCLM lam k c u) u := by
  unfold polarStepU polarJacCLM
  rw [hasFDerivAt_pi]
  intro i
  set r := uNorm u
  have hr_pos : 0 < r := uNorm_pos_of_ne_zero hu
  have hsq_pos : 0 < uSqNorm u := uSqNorm_pos_of_ne_zero hu
  have hsq_d : HasFDerivAt (uSqNorm (n := n))
      (∑ j : Fin n, (2 * u j) • ContinuousLinearMap.proj (R := ℝ) j) u := by
    unfold uSqNorm
    have h1 := HasFDerivAt.sum (u := Finset.univ)
      (A := fun j : Fin n => fun w : Fin n → ℝ => w j ^ 2)
      (A' := fun j : Fin n => (2 * u j) • ContinuousLinearMap.proj (R := ℝ) j)
      fun j _ => by
        have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt (x := u)
        exact (hp.pow 2).congr_fderiv (by
          ext v; simp [pow_one, mul_comm, mul_assoc])
    exact h1
  have hnorm_d : HasFDerivAt (uNorm (n := n))
      (r⁻¹ • ∑ j : Fin n, u j • ContinuousLinearMap.proj (R := ℝ) j) u := by
    unfold uNorm
    have hsqrt := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d
    refine hsqrt.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    have hr_eq : Real.sqrt (uSqNorm u) = r := rfl
    rw [hr_eq]
    refine Finset.sum_congr rfl fun j _ => by field_simp [hr_pos.ne']
  have hinv_d : HasFDerivAt (fun w : Fin n → ℝ => (uNorm w)⁻¹)
      ((-(r ^ 3)⁻¹) • ∑ j : Fin n, u j • ContinuousLinearMap.proj (R := ℝ) j) u := by
    have h1 := hnorm_d.inv hr_pos.ne'
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by field_simp [hr_pos.ne']
  have hphi_d : HasFDerivAt (fun w : Fin n → ℝ => phi lam k c i (uNorm w))
      ((c * k i / r ^ 3) • ∑ j : Fin n, u j • ContinuousLinearMap.proj (R := ℝ) j) u := by
    have heq : (fun w : Fin n → ℝ => phi lam k c i (uNorm w)) =
        fun w => (1 - lam i) - (c * k i) * (uNorm w)⁻¹ := by
      funext w; unfold phi; rw [div_eq_mul_inv]
    rw [heq]
    have h1 := (hasFDerivAt_const (1 - lam i) u).sub (hinv_d.const_mul (c * k i))
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, zero_sub]
    ring
  have hprod := hphi_d.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := u))
  refine hprod.congr_fderiv ?_
  ext v
  simp only [polarJacCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private noncomputable def polarJacMat {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => phi lam k c i (uNorm u)) +
    Matrix.of fun i j => (c * k i * u i / uNorm u ^ 3) * u j

private lemma toMatrix_polarJacCLM {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) (u : Fin n → ℝ) :
    LinearMap.toMatrix' (polarJacCLM lam k c u).toLinearMap = polarJacMat lam k c u := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [polarJacCLM, polarJacMat, ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j <;> simp [hij]

/-! ### 2. Exact Rank-1 Jacobian Determinant & Multivariate Polynomial Zero-Set Nullity -/

private lemma det_polarJacMat_mul_pow {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {u : Fin n → ℝ} (hu : u ≠ 0) (hphi_ne : ∀ j, phi lam k c j (uNorm u) ≠ 0) :
    let r := uNorm u
    r ^ (n + 2) * (polarJacMat lam k c u).det =
      r ^ 2 * (∏ j : Fin n, (r * (1 - lam j) - c * k j)) +
      c * ∑ j : Fin n, (k j * u j ^ 2) *
        ∏ l ∈ Finset.univ.erase j, (r * (1 - lam l) - c * k l) := by
  intro r
  have hr_pos : 0 < r := uNorm_pos_of_ne_zero hu
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => phi lam k c i r)
  let A : Matrix (Fin n) (Fin 1) ℝ :=
    Matrix.of fun i _ => c * k i * u i / (r ^ 3 * phi lam k c i r)
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => u j
  have hfac : polarJacMat lam k c u = D * (1 + A * B) := by
    ext i j
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
    change Matrix.diagonal (fun i => phi lam k c i r) i j + (c * k i * u i / r ^ 3) * u j =
      D i j + (D * (A * B)) i j
    congr 1
    simp only [D, A, B, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    have hpi : phi lam k c i r ≠ 0 := hphi_ne i
    field_simp [hr_ne, hpi]; try ring
  have hdet_rk1 : (1 + A * B).det = 1 + ∑ j : Fin n, (c * k j * u j ^ 2) / (r ^ 3 * phi lam k c j r) := by
    rw [Matrix.det_one_add_mul_comm A B]
    simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_apply, A, B, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hdet_J : (polarJacMat lam k c u).det =
      (∏ j : Fin n, phi lam k c j r) *
        (1 + ∑ j : Fin n, (c * k j * u j ^ 2) / (r ^ 3 * phi lam k c j r)) := by
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, hdet_rk1]
  have hlin_eq : ∀ j : Fin n, r * phi lam k c j r = r * (1 - lam j) - c * k j := fun j => by
    unfold phi; field_simp [hr_ne]
  have hprod_lin : r ^ n * (∏ j : Fin n, phi lam k c j r) =
      ∏ j : Fin n, (r * (1 - lam j) - c * k j) := by
    rw [show r ^ n = ∏ _j : Fin n, r by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hlin_eq j
  rw [hdet_J, show r ^ (n + 2) = r ^ 2 * r ^ n by ring, mul_assoc, ← mul_assoc (r ^ n), hprod_lin,
    mul_add, mul_one, mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∏ l : Fin n, (r * (1 - lam l) - c * k l) =
      (r * (1 - lam j) - c * k j) * ∏ l ∈ Finset.univ.erase j, (r * (1 - lam l) - c * k l) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hsplit, ← hlin_eq j]
  have hpi : phi lam k c j r ≠ 0 := hphi_ne j
  field_simp [hr_ne, hpi]

/-- Split a polynomial `q(r)` modulo `r² - R₂` into even and odd multivariate parts
`p_ev(u) + r * p_od(u)`. -/
private noncomputable def polyEven {n : ℕ} (R2 : MvPolynomial (Fin n) ℝ)
    (q : Polynomial (MvPolynomial (Fin n) ℝ)) : MvPolynomial (Fin n) ℝ :=
  q.sum fun m a => if m % 2 = 0 then a * R2 ^ (m / 2) else 0

private noncomputable def polyOdd {n : ℕ} (R2 : MvPolynomial (Fin n) ℝ)
    (q : Polynomial (MvPolynomial (Fin n) ℝ)) : MvPolynomial (Fin n) ℝ :=
  q.sum fun m a => if m % 2 = 1 then a * R2 ^ (m / 2) else 0

private lemma polyEven_add_mul_polyOdd_eval {n : ℕ} (R2 : MvPolynomial (Fin n) ℝ)
    (q : Polynomial (MvPolynomial (Fin n) ℝ)) (u : Fin n → ℝ) (r : ℝ)
    (hr : r ^ 2 = MvPolynomial.eval u R2) :
    MvPolynomial.eval u (polyEven R2 q) + r * MvPolynomial.eval u (polyOdd R2 q) =
      q.eval₂ (MvPolynomial.eval u) r := by
  unfold polyEven polyOdd
  change (MvPolynomial.eval u) (∑ m ∈ q.support, if m % 2 = 0 then q.coeff m * R2 ^ (m / 2) else 0) +
      r * (MvPolynomial.eval u) (∑ m ∈ q.support, if m % 2 = 1 then q.coeff m * R2 ^ (m / 2) else 0) =
      ∑ m ∈ q.support, (MvPolynomial.eval u) (q.coeff m) * r ^ m
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases he : m % 2 = 0
  · have ho : m % 2 ≠ 1 := by omega
    rw [if_pos he, if_neg ho, map_zero, mul_zero, add_zero, map_mul, map_pow, ← hr, ← pow_mul]
    congr 2; omega
  · have ho : m % 2 = 1 := by omega
    rw [if_neg he, if_pos ho, map_zero, zero_add, map_mul, map_pow, ← hr]
    have hpow : r * (r ^ 2) ^ (m / 2) = r ^ m := by
      rw [← pow_mul, ← pow_succ']
      congr 1; omega
    rw [mul_left_comm, hpow]

private noncomputable def regSet {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  {u | u ≠ 0 ∧ (∀ j, phi lam k c j (uNorm u) ≠ 0) ∧ (polarJacMat lam k c u).det ≠ 0}

private lemma isOpen_regSet {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) :
    IsOpen (regSet lam k c) := by
  have h1 : IsOpen {u : Fin n → ℝ | u ≠ 0} := isOpen_ne
  have hnorm_cont : Continuous (uNorm (n := n)) :=
    Real.continuous_sqrt.comp (contDiff_uSqNorm.continuous)
  have h2 : IsOpen {u : Fin n → ℝ | u ≠ 0 ∧ ∀ j, phi lam k c j (uNorm u) ≠ 0} := by
    rw [show {u : Fin n → ℝ | u ≠ 0 ∧ ∀ j, phi lam k c j (uNorm u) ≠ 0} =
        {u | u ≠ 0} ∩ ⋂ j : Fin n, {u | u ≠ 0 ∧ phi lam k c j (uNorm u) ≠ 0} by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h0, hj⟩ => ⟨h0, fun j => ⟨h0, hj j⟩⟩, fun ⟨h0, hj⟩ => ⟨h0, fun j => (hj j).2⟩⟩]
    refine h1.inter (isOpen_iInter_of_finite fun j => ?_)
    rw [isOpen_iff_mem_nhds]
    intro u ⟨hu0, hpu⟩
    have hc : ContinuousAt (fun w => phi lam k c j (uNorm w)) u :=
      continuousAt_const.sub (continuousAt_const.div hnorm_cont.continuousAt
        (uNorm_pos_of_ne_zero hu0).ne')
    exact Filter.inter_mem (h1.mem_nhds hu0) (hc.preimage_mem_nhds (isOpen_ne.mem_nhds hpu))
  rw [isOpen_iff_mem_nhds]
  intro u ⟨hu0, hphi, hdet⟩
  have hdet_cont : ContinuousAt (fun w => (polarJacMat lam k c w).det) u := by
    have hentry : ∀ i j : Fin n, ContinuousAt (fun w => polarJacMat lam k c w i j) u := fun i j => by
      have hphi_c : ContinuousAt (fun w => phi lam k c i (uNorm w)) u :=
        continuousAt_const.sub (continuousAt_const.div hnorm_cont.continuousAt
          (uNorm_pos_of_ne_zero hu0).ne')
      have hinv3 : ContinuousAt (fun w => uNorm w ^ 3) u := hnorm_cont.continuousAt.pow 3
      have hterm : ContinuousAt (fun w => c * k i * w i / uNorm w ^ 3 * w j) u :=
        ((continuousAt_const.mul (continuous_apply i).continuousAt).div hinv3
          (pow_ne_zero 3 (uNorm_pos_of_ne_zero hu0).ne')).mul (continuous_apply j).continuousAt
      dsimp only [polarJacMat, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
      by_cases hij : i = j
      · simpa [hij] using hphi_c.add hterm
      · simpa [hij] using hterm
    have hmat_cont : ContinuousAt (polarJacMat lam k c) u :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hentry i j
    exact (continuous_id.matrix_det).continuousAt.comp hmat_cont
  have hmem : {w : Fin n → ℝ | w ≠ 0 ∧ ∀ j, phi lam k c j (uNorm w) ≠ 0} ∩
      {w : Fin n → ℝ | (polarJacMat lam k c w).det ≠ 0} ∈ 𝓝 u :=
    Filter.inter_mem (h2.mem_nhds ⟨hu0, hphi⟩) (hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet))
  exact Filter.mem_of_superset hmem fun w ⟨⟨hw0, hwp⟩, hwd⟩ => ⟨hw0, hwp, hwd⟩

private lemma volume_regSet_compl_eq_zero {n : ℕ} (hn : 0 < n) (lam k : Fin n → ℝ) {c : ℝ}
    (hlam1 : ∀ j, lam j < 1) (hk : ∀ j, 0 < k j) (hc : 0 < c) :
    (volume : Measure (Fin n → ℝ)) (regSet lam k c)ᶜ = 0 := by
  let R2 : MvPolynomial (Fin n) ℝ := ∑ l : Fin n, MvPolynomial.X l ^ 2
  have hR2_eval : ∀ u : Fin n → ℝ, MvPolynomial.eval u R2 = uNorm u ^ 2 := fun u => by
    rw [uNorm_sq]; simp [R2, uSqNorm]
  -- Null set 0: `{u = 0}` ⊆ `{u_0 = 0}`
  have hzero_null : (volume : Measure (Fin n → ℝ)) {0} = 0 := by
    have hsub : ({0} : Set (Fin n → ℝ)) ⊆ {u | MvPolynomial.eval u (MvPolynomial.X ⟨0, hn⟩) = 0} := by
      intro u hu; simp [Set.mem_singleton_iff.mp hu]
    have hne : (MvPolynomial.X ⟨0, hn⟩ : MvPolynomial (Fin n) ℝ) ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h0
      simp at h1
    exact measure_mono_null hsub (mvPolynomial_zero_set_volume_zero n _ hne)
  -- Null set 1: `⋃ j, {u | phi_j(‖u‖) = 0}`
  have hphi_null : ∀ j : Fin n,
      (volume : Measure (Fin n → ℝ)) {u | u ≠ 0 ∧ phi lam k c j (uNorm u) = 0} = 0 := fun j => by
    let qj : MvPolynomial (Fin n) ℝ :=
      MvPolynomial.C ((1 - lam j) ^ 2) * R2 - MvPolynomial.C ((c * k j) ^ 2)
    have hqj_ne : qj ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval 0) h0
      have hck : c * k j ≠ 0 := (mul_pos hc (hk j)).ne'
      simp [qj, R2] at h1
      exact hck (by nlinarith)
    have hsub : {u : Fin n → ℝ | u ≠ 0 ∧ phi lam k c j (uNorm u) = 0} ⊆
        {u | MvPolynomial.eval u qj = 0} := by
      intro u ⟨hu0, hpu⟩
      have hr_ne : uNorm u ≠ 0 := (uNorm_pos_of_ne_zero hu0).ne'
      have heq : uNorm u * (1 - lam j) = c * k j := by
        unfold phi at hpu; field_simp [hr_ne] at hpu; linarith
      change MvPolynomial.eval u qj = 0
      simp only [qj, map_sub, map_mul, MvPolynomial.eval_C, hR2_eval]
      rw [show (1 - lam j) ^ 2 * uNorm u ^ 2 = (uNorm u * (1 - lam j)) ^ 2 by ring, heq, sub_self]
    exact measure_mono_null hsub (mvPolynomial_zero_set_volume_zero n qj hqj_ne)
  -- Null set 2: `{u | det J(u) = 0 ∧ ∀ j, φ_j(‖u‖) ≠ 0}` ⊆ `{P_det(u) = 0}`
  let lin : Fin n → Polynomial (MvPolynomial (Fin n) ℝ) := fun j =>
    Polynomial.C (MvPolynomial.C (1 - lam j)) * Polynomial.X -
      Polynomial.C (MvPolynomial.C (c * k j))
  let Hpoly : Polynomial (MvPolynomial (Fin n) ℝ) :=
    Polynomial.X ^ 2 * (∏ j : Fin n, lin j) +
      Polynomial.C (MvPolynomial.C c) *
        ∑ j : Fin n,
          Polynomial.C (MvPolynomial.C (k j) * MvPolynomial.X j ^ 2) *
            ∏ l ∈ Finset.univ.erase j, lin l
  have hH_eval : ∀ (u : Fin n → ℝ) (r : ℝ),
      Hpoly.eval₂ (MvPolynomial.eval u) r =
        r ^ 2 * (∏ j : Fin n, (r * (1 - lam j) - c * k j)) +
        c * ∑ j : Fin n, (k j * u j ^ 2) *
          ∏ l ∈ Finset.univ.erase j, (r * (1 - lam l) - c * k l) := fun u r => by
    let φ := Polynomial.eval₂RingHom (MvPolynomial.eval u) r
    have hlin_e : ∀ j : Fin n, φ (lin j) = r * (1 - lam j) - c * k j :=
      fun j => by simp [φ, lin, mul_comm]
    change φ Hpoly = _
    simp only [Hpoly, map_add, map_mul, map_pow, map_prod, map_sum, hlin_e]
    simp [φ, mul_comm]
  let Pdet : MvPolynomial (Fin n) ℝ := polyEven R2 Hpoly ^ 2 - R2 * polyOdd R2 Hpoly ^ 2
  have hPdet_eval : ∀ (u : Fin n → ℝ) (r : ℝ), r ^ 2 = uNorm u ^ 2 →
      MvPolynomial.eval u Pdet =
        Hpoly.eval₂ (MvPolynomial.eval u) r * Hpoly.eval₂ (MvPolynomial.eval u) (-r) :=
    fun u r hr => by
      have hr' : r ^ 2 = MvPolynomial.eval u R2 := by rw [hR2_eval, hr]
      have hpos := polyEven_add_mul_polyOdd_eval R2 Hpoly u r hr'
      have hneg := polyEven_add_mul_polyOdd_eval R2 Hpoly u (-r) (by simpa using hr')
      rw [← hpos, ← hneg]
      simp only [Pdet, map_sub, map_pow, map_mul, hR2_eval, ← hr]
      ring
  have hPdet_ne : Pdet ≠ 0 := by
    intro h0
    let j0 : Fin n := ⟨0, hn⟩
    let t : ℝ := 1 + ∑ j : Fin n, (c * k j) / (1 - lam j)
    have ht_pos : 0 < t := by
      have hs : 0 ≤ ∑ j : Fin n, (c * k j) / (1 - lam j) :=
        Finset.sum_nonneg fun j _ => div_nonneg (mul_pos hc (hk j)).le (by linarith [hlam1 j])
      linarith
    have ht_gt : ∀ j : Fin n, c * k j < t * (1 - lam j) := fun j => by
      have h1ml : 0 < 1 - lam j := by linarith [hlam1 j]
      have hle : (c * k j) / (1 - lam j) ≤ ∑ l : Fin n, (c * k l) / (1 - lam l) :=
        Finset.single_le_sum (f := fun l : Fin n => (c * k l) / (1 - lam l))
          (fun l _ => div_nonneg (mul_pos hc (hk l)).le (by linarith [hlam1 l]))
          (Finset.mem_univ j)
      have hgt : (c * k j) / (1 - lam j) < t := by linarith
      exact (div_lt_iff₀ h1ml).mp hgt
    let u0 : Fin n → ℝ := fun j => if j = j0 then t else 0
    have hnorm_u0 : uNorm u0 ^ 2 = t ^ 2 := by
      rw [uNorm_sq]; unfold uSqNorm
      rw [Finset.sum_eq_single j0]
      · simp [u0]
      · intro l _ hl; simp [u0, hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hHeval_axis : ∀ s : ℝ, s ≠ 0 →
        Hpoly.eval₂ (MvPolynomial.eval u0) s =
          s ^ 2 * (s * (1 - lam j0) + c * k j0 * (t ^ 2 / s ^ 2 - 1)) *
            ∏ l ∈ Finset.univ.erase j0, (s * (1 - lam l) - c * k l) := by
      intro s hs0; rw [hH_eval]
      have hsum : ∑ j : Fin n, (k j * u0 j ^ 2) *
          ∏ l ∈ Finset.univ.erase j, (s * (1 - lam l) - c * k l) =
          (k j0 * t ^ 2) * ∏ l ∈ Finset.univ.erase j0, (s * (1 - lam l) - c * k l) := by
        rw [Finset.sum_eq_single j0]
        · simp [u0]
        · intro l _ hl; simp [u0, hl]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)).symm]
      field_simp [hs0]; ring
    have hH_pos : Hpoly.eval₂ (MvPolynomial.eval u0) t ≠ 0 := by
      rw [hHeval_axis t ht_pos.ne']
      have hprod : ∏ l ∈ Finset.univ.erase j0, (t * (1 - lam l) - c * k l) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ => (sub_pos.mpr (ht_gt l)).ne'
      have hmid : t * (1 - lam j0) + c * k j0 * (t ^ 2 / t ^ 2 - 1) ≠ 0 := by
        rw [div_self (pow_ne_zero 2 ht_pos.ne'), sub_self, mul_zero, add_zero]
        exact (mul_pos ht_pos (by linarith [hlam1 j0])).ne'
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht_pos.ne') hmid) hprod
    have hH_neg : Hpoly.eval₂ (MvPolynomial.eval u0) (-t) ≠ 0 := by
      rw [hHeval_axis (-t) (neg_ne_zero.mpr ht_pos.ne')]
      have hprod : ∏ l ∈ Finset.univ.erase j0, (-t * (1 - lam l) - c * k l) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ => by
          have h1 : 0 < t * (1 - lam l) := mul_pos ht_pos (by linarith [hlam1 l])
          have h2 : 0 < c * k l := mul_pos hc (hk l)
          linarith
      have hmid : -t * (1 - lam j0) + c * k j0 * (t ^ 2 / (-t) ^ 2 - 1) ≠ 0 := by
        rw [neg_sq, div_self (pow_ne_zero 2 ht_pos.ne'), sub_self, mul_zero, add_zero]
        have h1 : 0 < t * (1 - lam j0) := mul_pos ht_pos (by linarith [hlam1 j0])
        linarith
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (neg_ne_zero.mpr ht_pos.ne')) hmid) hprod
    have hval := congrArg (MvPolynomial.eval u0) h0
    rw [map_zero, hPdet_eval u0 t hnorm_u0.symm] at hval
    exact mul_ne_zero hH_pos hH_neg hval
  have hdet_null : (volume : Measure (Fin n → ℝ))
      {u | u ≠ 0 ∧ (∀ j, phi lam k c j (uNorm u) ≠ 0) ∧ (polarJacMat lam k c u).det = 0} = 0 := by
    have hsub : {u : Fin n → ℝ | u ≠ 0 ∧ (∀ j, phi lam k c j (uNorm u) ≠ 0) ∧
        (polarJacMat lam k c u).det = 0} ⊆ {u | MvPolynomial.eval u Pdet = 0} := by
      intro u ⟨hu0, hphi, hdet⟩
      change MvPolynomial.eval u Pdet = 0
      rw [hPdet_eval u (uNorm u) rfl, hH_eval, ← det_polarJacMat_mul_pow lam k c hu0 hphi,
        hdet, mul_zero, zero_mul]
    exact measure_mono_null hsub (mvPolynomial_zero_set_volume_zero n Pdet hPdet_ne)
  -- Union bound
  have hcov : (regSet lam k c)ᶜ ⊆
      ({0} : Set (Fin n → ℝ)) ∪
      (⋃ j : Fin n, {u | u ≠ 0 ∧ phi lam k c j (uNorm u) = 0}) ∪
      {u | u ≠ 0 ∧ (∀ j, phi lam k c j (uNorm u) ≠ 0) ∧ (polarJacMat lam k c u).det = 0} := by
    intro u hu
    by_cases h0 : u = 0
    · exact Or.inl (Or.inl (Set.mem_singleton_iff.mpr h0))
    · by_cases hphi : ∀ j, phi lam k c j (uNorm u) ≠ 0
      · right; refine ⟨h0, hphi, ?_⟩
        by_contra hd; exact hu ⟨h0, hphi, hd⟩
      · push_neg at hphi; rcases hphi with ⟨j, hj⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, h0, hj⟩))
  refine measure_mono_null hcov ?_
  refine measure_union_null (measure_union_null hzero_null ?_) hdet_null
  exact measure_iUnion_null hphi_null

/-! ### 3. Luzin `N⁻¹` (`QuasiMeasurePreserving`) via Local Inverse & Mathlib Jacobian -/

private noncomputable def polarJacCLE {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {u : Fin n → ℝ} (hdet : (polarJacMat lam k c u).det ≠ 0) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  let L := (polarJacCLM lam k c u).toLinearMap
  have hinj : Function.Injective L := by
    intro x y hxy
    have hsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hmv : (polarJacMat lam k c u).mulVec (x - y) = 0 := by
      rw [← toMatrix_polarJacCLM, LinearMap.toMatrix'_mulVec]
      exact hsub
    have hmul : (polarJacMat lam k c u)⁻¹ * polarJacMat lam k c u = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    have hzero : x - y = 0 := by
      calc x - y = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (x - y) := (Matrix.one_mulVec _).symm
        _ = ((polarJacMat lam k c u)⁻¹ * polarJacMat lam k c u).mulVec (x - y) := by rw [hmul]
        _ = (polarJacMat lam k c u)⁻¹.mulVec ((polarJacMat lam k c u).mulVec (x - y)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hzero
  (LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

private lemma polarJacCLE_toCLM {n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {u : Fin n → ℝ} (hdet : (polarJacMat lam k c u).det ≠ 0) :
    (polarJacCLE lam k c hdet : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = polarJacCLM lam k c u := by
  ext v i; rfl

theorem quasiMeasurePreserving_polarStepU {n : ℕ} (hn : 0 < n) (lam k : Fin n → ℝ) {c : ℝ}
    (hlam1 : ∀ j, lam j < 1) (hk : ∀ j, 0 < k j) (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (polarStepU lam k c) (volume : Measure (Fin n → ℝ)) volume := by
  let G := polarStepU lam k c
  let Ω := regSet lam k c
  refine ⟨measurable_polarStepU lam k c, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_null => ?_
  rw [Measure.map_apply (measurable_polarStepU lam k c) hN_meas]
  -- At each regular point `u ∈ Ω`, build an open neighborhood `U_u ⊆ Ω` with `volume (G⁻¹' N ∩ U_u) = 0`
  have hlocal : ∀ u ∈ Ω, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ u ∈ U ∧ U ⊆ Ω ∧
      (volume : Measure (Fin n → ℝ)) (G ⁻¹' N ∩ U) = 0 := by
    intro u hu
    have hcd : ContDiffAt ℝ 1 G u := contDiffAt_polarStepU lam k c hu.1
    have hstrict0 : HasStrictFDerivAt G (fderiv ℝ G u) u := hcd.hasStrictFDerivAt (by norm_num)
    have hfderiv_eq : fderiv ℝ G u = polarJacCLM lam k c u :=
      (hasFDerivAt_polarStepU lam k c hu.1).fderiv
    let e := polarJacCLE lam k c hu.2.2
    have hstrict : HasStrictFDerivAt G (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) u := by
      rwa [polarJacCLE_toCLM, ← hfderiv_eq]
    let f := hstrict.toOpenPartialHomeomorph G
    let U : Set (Fin n → ℝ) := f.source ∩ Ω
    have hU_open : IsOpen U := f.open_source.inter (isOpen_regSet lam k c)
    have hu_U : u ∈ U := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hu⟩
    let W : Set (Fin n → ℝ) := f.target ∩ f.symm ⁻¹' U
    have hW_open : IsOpen W := f.continuousOn_symm.isOpen_inter_preimage f.open_target hU_open
    have hdiff_symm : DifferentiableOn ℝ f.symm W := by
      intro y hy
      have hx_U : f.symm y ∈ U := hy.2
      have hx_Ω : f.symm y ∈ Ω := hx_U.2
      let ex := polarJacCLE lam k c hx_Ω.2.2
      have hGx : HasFDerivAt G (ex : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (f.symm y) := by
        rw [polarJacCLE_toCLM]; exact hasFDerivAt_polarStepU lam k c hx_Ω.1
      have hcont_at : ContinuousAt f.symm y := f.continuousOn_symm.continuousAt (hW_open.mem_nhds hy)
      have hright : ∀ᶠ w in 𝓝 y, G (f.symm w) = w := by
        filter_upwards [f.open_target.mem_nhds hy.1] with w hw
        exact f.right_inv hw
      have hinv_d : HasFDerivAt f.symm (ex.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y :=
        HasFDerivAt.of_local_left_inverse hcont_at hGx (f := f.symm) (g := G) hright
      exact hinv_d.differentiableAt.differentiableWithinAt
    have hsub : G ⁻¹' N ∩ U ⊆ f.symm '' (N ∩ W) := by
      intro x ⟨hxN, hxU⟩
      have hx_src : x ∈ f.source := hxU.1
      have hGx_eq : f x = G x := rfl
      have hGx_tgt : G x ∈ f.target := hGx_eq ▸ f.map_source hx_src
      have hsymm_eq : f.symm (G x) = x := hGx_eq ▸ f.left_inv hx_src
      refine ⟨G x, ⟨hxN, hGx_tgt, ?_⟩, hsymm_eq⟩
      change f.symm (G x) ∈ U; rwa [hsymm_eq]
    have hNW_null : (volume : Measure (Fin n → ℝ)) (N ∩ W) = 0 :=
      measure_mono_null Set.inter_subset_left hN_null
    have himg_null : (volume : Measure (Fin n → ℝ)) (f.symm '' (N ∩ W)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (hdiff_symm.mono Set.inter_subset_right) hNW_null
    exact ⟨U, hU_open, hu_U, Set.inter_subset_right, measure_mono_null hsub himg_null⟩
  choose U hU_open hu_U hU_sub hU_null using fun (u : Ω) => hlocal u.1 u.2
  have hcov_Ω : Ω ⊆ ⋃ u : Ω, U u := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hu_U ⟨x, hx⟩⟩
  obtain ⟨S, hS_cnt, hS_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hreg_null : (volume : Measure (Fin n → ℝ)) (G ⁻¹' N ∩ Ω) = 0 := by
    have hsub : G ⁻¹' N ∩ Ω ⊆ ⋃ u ∈ S, (G ⁻¹' N ∩ U u) := by
      intro x ⟨hxN, hxΩ⟩
      have hx1 : x ∈ ⋃ u : Ω, U u := hcov_Ω hxΩ
      rw [← hS_eq] at hx1
      obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp hx1
      exact Set.mem_iUnion₂.mpr ⟨u, huS, hxN, hxu⟩
    haveI : Countable S := hS_cnt.to_subtype
    refine measure_mono_null hsub ?_
    rw [show (⋃ u ∈ S, (G ⁻¹' N ∩ U u)) = ⋃ u : S, (G ⁻¹' N ∩ U u.1) by
      ext x; simp]
    exact measure_iUnion_null fun u => hU_null u.1
  have hsplit : G ⁻¹' N ⊆ (G ⁻¹' N ∩ Ω) ∪ Ωᶜ := by
    intro x hx
    by_cases hΩ : x ∈ Ω
    · exact Or.inl ⟨hx, hΩ⟩
    · exact Or.inr hΩ
  exact measure_mono_null hsplit
    (measure_union_null hreg_null (volume_regSet_compl_eq_zero hn lam k hlam1 hk hc))

/-! ### 4. Unconditional `1 × n` Lebesgue-a.e. Top-Mode Convergence & Counterexample Bridge -/

/-- **O46-R Theorem (`wide_polar_1xn_ae_top_mode_convergence`)**:
Eliminates the trajectory-wide avoidance assumption `∀ t, Y t 0 ≠ 0` from
`O46WideTwoCycle.wide_polar_1xn_global_top_mode_convergence`: for **Lebesgue-almost-every**
initialization `Y₀ : Fin n → ℝ`, the `1 × n` wide asymmetric polar descent trajectory:
1. Never hits the zero-top-mode subspace (`∀ t, Y t 0 ≠ 0`);
2. Converges in polar scale `α_t → 1 / μ_0`;
3. Drives all non-top coordinates to zero (`∀ i ≠ 0, Y_t i → 0`);
4. Converges to the exact alternating top-mode two-cycle `(-1)^t Y_t 0 → σ η s / (2 - lam_0)`
   for some `σ ∈ {+1, -1}`! -/
theorem wide_polar_1xn_ae_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun y i =>
      (1 - lam i) * y i - (η * s) * (k i * y i / O45AsymmetricPolar.vecNorm2 (fun j => k j * y j))
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    ∀ᵐ Y₀ ∂(volume : Measure (Fin n → ℝ)),
      let Y : ℕ → (Fin n → ℝ) := fun t => step^[t] Y₀
      let α : ℕ → ℝ := fun t => (η * s) / O45AsymmetricPolar.vecNorm2 (fun j => k j * Y t j)
      (∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0) ∧
      Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
          (nhds (σ * (η * s / b ⟨0, hn⟩)))) := by
  intro step b μ
  let c := η * s
  have hc_pos : 0 < c := mul_pos hη hs
  let G := polarStepU lam k c
  have hQMP : Measure.QuasiMeasurePreserving G (volume : Measure (Fin n → ℝ)) volume :=
    quasiMeasurePreserving_polarStepU hn lam k hlam1 hk hc_pos
  have hQMP_iter : ∀ t : ℕ,
      Measure.QuasiMeasurePreserving (G^[t]) (volume : Measure (Fin n → ℝ)) volume := by
    intro t
    induction t with
    | zero => exact Measure.QuasiMeasurePreserving.id volume
    | succ t ih =>
        rw [Function.iterate_succ']
        exact hQMP.comp ih
  let Dk : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y i => k i * y i
      map_add' := fun x y => funext fun i => by simp [mul_add]
      map_smul' := fun r x => funext fun i => by simp; ring }
  have hDk_qmp : Measure.QuasiMeasurePreserving Dk (volume : Measure (Fin n → ℝ)) volume := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional Dk).measurable, ?_⟩
    refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_null => ?_
    rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional Dk).measurable hN_meas]
    let Dk_inv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun u i => (k i)⁻¹ * u i
        map_add' := fun x y => funext fun i => by simp [mul_add]
        map_smul' := fun r x => funext fun i => by simp; ring }
    have hpre : Dk ⁻¹' N = Dk_inv '' N := by
      ext y; constructor
      · intro hy; refine ⟨Dk y, hy, funext fun i => ?_⟩
        change (k i)⁻¹ * (k i * y i) = y i; field_simp [(hk i).ne']
      · rintro ⟨u, hu, rfl⟩
        have heq : Dk (Dk_inv u) = u := funext fun i => by
          change k i * ((k i)⁻¹ * u i) = u i; field_simp [(hk i).ne']
        change Dk (Dk_inv u) ∈ N; rwa [heq]
    rw [hpre, Measure.addHaar_image_linearMap volume Dk_inv N, hN_null, mul_zero]
  have hiter_conj : ∀ t : ℕ, ∀ y : Fin n → ℝ, Dk (step^[t] y) = G^[t] (Dk y) := by
    intro t
    induction t with
    | zero => intro y; rfl
    | succ t ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih y]
        funext j; exact polarStepU_conj lam k η s (step^[t] y) j
  let N0 : Set (Fin n → ℝ) := {u | u ⟨0, hn⟩ = 0}
  have hN0_null : (volume : Measure (Fin n → ℝ)) N0 = 0 := by
    have hne : (MvPolynomial.X ⟨0, hn⟩ : MvPolynomial (Fin n) ℝ) ≠ 0 := by
      intro h0; have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h0; simp at h1
    simpa [N0] using mvPolynomial_zero_set_volume_zero n (MvPolynomial.X ⟨0, hn⟩) hne
  have hbad_null : (volume : Measure (Fin n → ℝ)) (⋃ t : ℕ, (G^[t] ∘ Dk) ⁻¹' N0) = 0 :=
    measure_iUnion_null fun t => ((hQMP_iter t).comp hDk_qmp).preimage_null hN0_null
  have hae : ∀ᵐ Y₀ ∂(volume : Measure (Fin n → ℝ)),
      Y₀ ∉ ⋃ t : ℕ, (G^[t] ∘ Dk) ⁻¹' N0 :=
    ae_iff.mpr (by
      have hset : {Y₀ : Fin n → ℝ | ¬Y₀ ∉ ⋃ t : ℕ, (G^[t] ∘ Dk) ⁻¹' N0} =
          ⋃ t : ℕ, (G^[t] ∘ Dk) ⁻¹' N0 := by ext Y₀; simp
      rw [hset]; exact hbad_null)
  filter_upwards [hae] with Y₀ hY₀
  have hne : ∀ t : ℕ, step^[t] Y₀ ⟨0, hn⟩ ≠ 0 := fun t ht0 => by
    apply hY₀
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    change G^[t] (Dk Y₀) ⟨0, hn⟩ = 0
    rw [← hiter_conj t Y₀]
    change k ⟨0, hn⟩ * step^[t] Y₀ ⟨0, hn⟩ = 0
    rw [ht0, mul_zero]
  have hconv := wide_polar_1xn_global_top_mode_convergence hn lam k (fun t => step^[t] Y₀)
    hlam0 hlam1 hk hη hs htop hne (fun t i => by dsimp only; rw [Function.iterate_succ_apply'])
  exact ⟨hne, hconv.1, hconv.2.1, hconv.2.2⟩

/-- **Witness Bridge (`wide_polar_1xn_counterexample_on_null_sphere`)**:
The 1-step top-mode extinction counterexample `O46.wide_polar_1xn_zero_hit_counterexample`
(`Y₀ = (√15/2, 1)`, `lam = (1/2, 1/2)`, `k = (2, 1)`, `η = s = 1`) lies squarely on the
exact Lebesgue-null critical sphere `{u | phi 0 ‖u‖₂ = 0}` (`‖k ⊙ Y₀‖₂ = 4`)! -/
theorem wide_polar_1xn_counterexample_on_null_sphere :
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let k : Fin 2 → ℝ := ![2, 1]
    let Y₀ : Fin 2 → ℝ := ![Real.sqrt 15 / 2, 1]
    let u₀ : Fin 2 → ℝ := fun j => k j * Y₀ j
    uNorm u₀ = 4 ∧
    phi lam k 1 0 (uNorm u₀) = 0 ∧
    (volume : Measure (Fin 2 → ℝ)) {u | u ≠ 0 ∧ phi lam k 1 0 (uNorm u) = 0} = 0 := by
  intro lam k Y₀ u₀
  have hrt : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hnorm : uNorm u₀ = 4 := by
    unfold uNorm uSqNorm
    simp only [Fin.sum_univ_two, u₀, k, Y₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (2 * (Real.sqrt 15 / 2)) ^ 2 + (1 * 1) ^ 2 = 4 ^ 2 by nlinarith [hrt],
      Real.sqrt_sq (by norm_num)]
  have hphi0 : phi lam k 1 0 (uNorm u₀) = 0 := by
    rw [hnorm]; unfold phi; norm_num [lam, k]
  have hnull : (volume : Measure (Fin 2 → ℝ)) {u | u ≠ 0 ∧ phi lam k 1 0 (uNorm u) = 0} = 0 := by
    let R2 : MvPolynomial (Fin 2) ℝ := ∑ l : Fin 2, MvPolynomial.X l ^ 2
    let q0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (1 / 4 : ℝ) * R2 - MvPolynomial.C 4
    have hq0_ne : q0 ≠ 0 := by
      intro h0; have h1 := congrArg (MvPolynomial.eval 0) h0; simp [q0, R2] at h1
    have hsub : {u : Fin 2 → ℝ | u ≠ 0 ∧ phi lam k 1 0 (uNorm u) = 0} ⊆
        {u | MvPolynomial.eval u q0 = 0} := by
      intro u ⟨hu0, hp⟩
      have hr : uNorm u ≠ 0 := (uNorm_pos_of_ne_zero hu0).ne'
      have hu4 : uNorm u = 4 := by unfold phi at hp; simp [lam, k] at hp; field_simp [hr] at hp; linarith
      change MvPolynomial.eval u q0 = 0
      simp only [q0, map_sub, map_mul, MvPolynomial.eval_C,
        show MvPolynomial.eval u R2 = uNorm u ^ 2 by rw [uNorm_sq]; simp [R2, uSqNorm], hu4]
      norm_num
    exact measure_mono_null hsub (mvPolynomial_zero_set_volume_zero 2 q0 hq0_ne)
  exact ⟨hnorm, hphi0, hnull⟩

end TheoryLab.NNSubRiemannian.O46WidePolarOneByNAe
