import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M37WidePolarGaussianLaw
import TheoryLab.NNSubRiemannian.O46WideAsymmetricPolarTwoCycle
import TheoryLab.Support.AnalyticNullity

/-!
# O46-R Final Closure (`O46WidePolarMatrixAe.lean` | Reuses Immutable ID `O46`):
# Unconditional General `m × n` Lebesgue-a.e. Principal-Subspace Convergence
# for Wide Asymmetric Polar Descent

Closes the reopened general `m ≥ 2` matrix obligation of **`O46-R`** from the Post-R2 Audit in
`CONJECTURES.md` (for ALL `1 ≤ m ≤ n`, `0 < lam_i < 1`, `0 < k_i`, `η, s > 0`, and strictly simple
multiplier spectrum `StrictAnti (fun i => k i / (2 - lam i))`):

1. **Canonical Full-Row-Rank Polar Step & Real-Analytic Sylvester Derivative**:
   In `U = Y * diag(k)` coordinates (`Fin m → Fin n → ℝ`), define the canonical polar map
   `polarMat U = (spdSqrt (U * Uᵀ))⁻¹ * U` on `Ω_full = {U | (U * Uᵀ).det ≠ 0}` (and `0` outside,
   so `polarStepMat` is globally `Measurable`).
   Using `AnalyticNullity.exists_analytic_spdSqrt_branch`, `HasFDerivAt.of_local_left_inverse`,
   and the exact `m² × m²` Sylvester matrix inverse `(X ⊗ I + I ⊗ X)⁻¹`, we prove:
   - `hasFDerivAt_polarStepMat`: exact Fréchet derivative `polarJacCLM` on `Ω_full`;
   - `analyticOnNhd_det_polarJac`: `det (polarJacMat U)` is `AnalyticOnNhd ℝ` on `Ω_full`;
   - `polarJacMat_tendsto_ray`: along every ray `s • U` (`s → +∞`),
     `polarJacMat (s • U) → diag(1 - lam)` (whose determinant `(∏_j (1 - lam_j))^m > 0`!).
   By `AnalyticNullity.analyticOnNhd_zero_set_volume_zero`, `M37GaussianLaw.mvPolynomial_zero_set_volume_zero`,
   and Luzin `N⁻¹`, we prove:
   - **`quasiMeasurePreserving_polarStepMat`**: `volume (G⁻¹' N) = 0` for every Lebesgue-null `N`!

2. **Exact `O(m)` Quotient Map & Non-Principal Saddle Exclusion (No Stable Manifold Theorem!)**:
   For each non-principal `m`-subset `S ⊆ Fin n` (`S.card = m`, `S ≠ topSet m n`), splitting
   `U = [A, B]` along `S` vs `Sᶜ` on `{det A ≠ 0}` yields the exact `O(m)`-invariant quotient
   `π_S(A, B) = (H, R)` with `H = spdSqrt (Aᵀ A)`, `R = H⁻¹ Aᵀ B`, semi-conjugating `G` to `Φ_S`
   (`π_S (G U) = Φ_S (π_S U)`).
   At the isolated fixed point `(H_*, 0) = (c diag(μ_S), 0)`, `DΦ_S(H_*, 0)` is **strictly diagonal**:
   - On `Sym(m)` entry `(p, q)`: eigenvalue `-(μ_p (1 - λ_q) + μ_q (1 - λ_p)) / (μ_p + μ_q) ∈ (-1, 0)`;
   - On `R_{p,q}`: eigenvalue `-(1 + b_q (μ_q / μ_p - 1))` (strictly in `(-1, 1)` when `μ_q < μ_p`,
     and strictly `< -1` whenever `μ_q > μ_p` — nonempty for every `S ≠ T`!).
   Applying `AnalyticNullity.local_cone_tonelli_null` in `Pi` sup norm proves `volume (K_{V_S}) = 0`,
   and a finite Cayley cover of the compact orthogonal group `O(m)` (`Q_r * cayley Ω`) pulls this
   back via `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` to
   `volume (π_S⁻¹' K_{V_S} ∩ {det A ≠ 0}) = 0`!

3. **Unconditional General `m × n` Lebesgue-a.e. Top-`m` Convergence
   (`wide_polar_matrix_ae_principal_convergence`)**:
   Combining `O46WideTwoCycle.wide_polar_lyapunov_descent_and_sign_reversal` (`Z_t + Z_{t+1} → 0`),
   compactness of `{P | P * Pᵀ = 1}` (ruling out ALL rank-`< m` cluster points automatically!),
   simple-spectrum diagonalization of `P_*ᵀ P_*`, finite-separation trapping near a single `M_S`,
   and `quasiMeasurePreserving_polarStepMat`, we prove that for **Lebesgue-almost-every**
   initialization `Y₀ ∈ Fin m → Fin n → ℝ`:
   1. `∀ t, (U_t * U_tᵀ).det ≠ 0` (full row rank forever, never hitting the `0/0` fallback);
   2. `∀ j, m ≤ j.val → Tendsto (fun t i => Y_t i j) atTop (nhds 0)` (all non-top columns vanish);
   3. `Tendsto (fun t => P_tᵀ * P_t) atTop (nhds (diag(1_T)))` (exact principal-subspace convergence);
   4. `Tendsto (fun t => Y_tᵀ * Y_t) atTop (nhds (diag(fun j => if j.val < m then (c / b_j)^2 else 0)))`;
   5. `Tendsto V_t atTop (nhds (-(c^2 / 2) * ∑ j ∈ T, μ_j))` (global minimum of the nonconvex Lyapunov energy!).
-/

open scoped BigOperators Matrix
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.O46WideTwoCycle
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.Support.AnalyticNullity

namespace TheoryLab.NNSubRiemannian.O46WidePolarMatrixAe

/-! ### 1. Matrix Entrywise Helpers, `spdSqrt` Fréchet Derivative & `O(m)` Equivariance -/

abbrev Mat (m n : ℕ) := Fin m → Fin n → ℝ

def toMat {m n : ℕ} (U : Mat m n) : Matrix (Fin m) (Fin n) ℝ := Matrix.of U

def ofMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Mat m n := fun i j => M i j

@[simp] lemma toMat_ofMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : toMat (ofMat M) = M := rfl
@[simp] lemma ofMat_toMat {m n : ℕ} (U : Mat m n) : ofMat (toMat U) = U := rfl

private lemma dp_adj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct (Mᵀ.mulVec x) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma analyticAt_entry {m n : ℕ} {U₀ : Mat m n} (r : Fin m) (c : Fin n) :
    AnalyticAt ℝ (fun U : Mat m n => U r c) U₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) c).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) r)).analyticAt U₀

private lemma analyticAt_pi_mk {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {x : E} (hf : ∀ i, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun u i => f i u) x := by
  have heq : (fun u i => f i u) = fun u => ∑ i : ι, (Pi.single i (f i u) : ι → F) := by
    funext u j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  have hterm : ∀ i : ι, AnalyticAt ℝ (fun u => (Pi.single i (f i u) : ι → F)) x := fun i => by
    let Li : F →L[ℝ] (ι → F) := ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι => F) i
    have hcomp : AnalyticAt ℝ (fun u => Li (f i u)) x :=
      AnalyticAt.comp (g := fun y : F => Li y) (f := f i) (x := x) (Li.analyticAt (f i x)) (hf i)
    have heqi : (fun u => Li (f i u)) = fun u => (Pi.single i (f i u) : ι → F) := by
      funext u; rfl
    rwa [heqi] at hcomp
  clear * - hterm
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (0 : ι → F)) x)
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (hterm a).add ih

private lemma isSPD_of_symm_psd_det_ne {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hsym : Sᵀ = S) (hpsd : ∀ v : Fin m → ℝ, 0 ≤ dotProduct v (S.mulVec v))
    (hdet : S.det ≠ 0) : IsSPD S := by
  refine ⟨hsym, fun v hv => ?_⟩
  have hnn := hpsd v
  by_contra hle
  push_neg at hle
  have h0 : dotProduct v (S.mulVec v) = 0 := le_antisymm hle hnn
  have hSh : S.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hsym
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
  have hlam_nn : ∀ i, 0 ≤ hSh.eigenvalues i := fun i => by
    let q : Fin m → ℝ := fun r => U r i
    have hq_norm : dotProduct q q = 1 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hU1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, q] using h
    have hval : dotProduct q (S.mulVec q) = hSh.eigenvalues i := by
      have hmul : S.mulVec q = hSh.eigenvalues i • q := by
        calc S.mulVec q = (U * Matrix.diagonal hSh.eigenvalues * Uᵀ).mulVec q :=
                congrArg (fun M => M.mulVec q) hS_spec
          _ = U.mulVec ((Matrix.diagonal hSh.eigenvalues).mulVec (Uᵀ.mulVec q)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = U.mulVec ((Matrix.diagonal hSh.eigenvalues).mulVec (Pi.single i 1)) := by
                have h1 : Uᵀ.mulVec q = Pi.single i 1 := by
                  ext j
                  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hU1
                  simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
                    Matrix.one_apply, Pi.single_apply, q] using h
                rw [h1]
          _ = hSh.eigenvalues i • q := by
                ext j
                have hd : Matrix.diagonal hSh.eigenvalues *ᵥ (Pi.single i (1 : ℝ) : Fin m → ℝ) =
                    hSh.eigenvalues i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
                  ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
                rw [hd, Matrix.mulVec_smul]
                simp [q]
      rw [hmul, dotProduct_smul, smul_eq_mul, hq_norm, mul_one]
    rw [← hval]; exact hpsd q
  have hlam_ne : ∀ i, hSh.eigenvalues i ≠ 0 := fun i hi0 => by
    apply hdet
    rw [show S.det = (U * Matrix.diagonal hSh.eigenvalues * Uᵀ).det from congrArg Matrix.det hS_spec,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0]
    simp
  have hlam_pos : ∀ i, 0 < hSh.eigenvalues i := fun i => lt_of_le_of_ne (hlam_nn i) (hlam_ne i).symm
  let w := Uᵀ.mulVec v
  have hw_ne : w ≠ 0 := fun hw0 => hv <| by
    calc v = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (U * Uᵀ).mulVec v := by rw [hU2]
      _ = U.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hquad : dotProduct v (S.mulVec v) = ∑ i : Fin m, hSh.eigenvalues i * w i ^ 2 := by
    have hS_v : S.mulVec v = U.mulVec ((Matrix.diagonal hSh.eigenvalues).mulVec w) := by
      calc S.mulVec v = (U * Matrix.diagonal hSh.eigenvalues * Uᵀ).mulVec v :=
              congrArg (fun M => M.mulVec v) hS_spec
        _ = U.mulVec ((Matrix.diagonal hSh.eigenvalues).mulVec w) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hS_v]
    have h1 : dotProduct v (U.mulVec ((Matrix.diagonal hSh.eigenvalues).mulVec w)) =
        dotProduct w ((Matrix.diagonal hSh.eigenvalues).mulVec w) := by
      rw [dp_adj]
    rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad] at h0
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra h; push_neg at h; exact hw_ne (funext h)
  have hpos : 0 < ∑ j : Fin m, hSh.eigenvalues j * w j ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hlam_nn j) (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hlam_pos i) (sq_pos_of_ne_zero hi)⟩
  linarith

private lemma isSPD_gram {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hdet : (U * Uᵀ).det ≠ 0) : IsSPD (U * Uᵀ) := by
  refine isSPD_of_symm_psd_det_ne (by simp [Matrix.transpose_mul]) (fun v => ?_) hdet
  rw [← Matrix.mulVec_mulVec, dp_adj]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma isSPD_inv {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsSPD S) :
    IsSPD S⁻¹ := by
  have hdet : S.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hpos := hS.2 v hv_ne
    rw [hv0, dotProduct_zero] at hpos; linarith
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hdet)
  have hsym : (S⁻¹)ᵀ = S⁻¹ := by
    calc (S⁻¹)ᵀ = (S⁻¹)ᵀ * (S * S⁻¹) := by rw [hmul, Matrix.mul_one]
      _ = ((S⁻¹)ᵀ * Sᵀ) * S⁻¹ := by rw [hS.1, Matrix.mul_assoc]
      _ = (S * S⁻¹)ᵀ * S⁻¹ := by rw [Matrix.transpose_mul]
      _ = S⁻¹ := by rw [hmul, Matrix.transpose_one, Matrix.one_mul]
  refine ⟨hsym, fun v hv => ?_⟩
  let w := S⁻¹.mulVec v
  have hw_ne : w ≠ 0 := fun hw0 => hv <| by
    calc v = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (S * S⁻¹).mulVec v := by rw [hmul]
      _ = S.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hval : dotProduct v (S⁻¹.mulVec v) = dotProduct w (S.mulVec w) := by
    have hv_eq : v = S.mulVec w := by
      calc v = (S * S⁻¹).mulVec v := by rw [hmul, Matrix.one_mulVec]
        _ = S.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
    calc dotProduct v (S⁻¹.mulVec v) = dotProduct (S.mulVec w) w := congrArg (fun x => dotProduct x w) hv_eq
      _ = dotProduct w (Sᵀ.mulVec w) := by rw [dotProduct_comm, dp_adj, dotProduct_comm]
      _ = dotProduct w (S.mulVec w) := by rw [hS.1]
  rw [hval]; exact hS.2 w hw_ne

private lemma spdSqrt_conj_orth {m : ℕ} {O S : Matrix (Fin m) (Fin m) ℝ}
    (hO1 : O * Oᵀ = 1) (hO2 : Oᵀ * O = 1) (hS : IsSPD S) :
    spdSqrt (O * S * Oᵀ) = O * spdSqrt S * Oᵀ := by
  have hsp := spdSqrt_spec hS
  have hconj_spd : ∀ M : Matrix (Fin m) (Fin m) ℝ, IsSPD M → IsSPD (O * M * Oᵀ) := fun M hM => by
    refine ⟨by simp [Matrix.transpose_mul, hM.1, Matrix.mul_assoc], fun v hv => ?_⟩
    let w := Oᵀ.mulVec v
    have hw_ne : w ≠ 0 := fun hw0 => hv <| by
      calc v = (O * Oᵀ).mulVec v := by rw [hO1, Matrix.one_mulVec]
        _ = O.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hq : dotProduct v ((O * M * Oᵀ).mulVec v) = dotProduct w (M.mulVec w) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dp_adj]
    rw [hq]; exact hM.2 w hw_ne
  have hsq : (O * spdSqrt S * Oᵀ) * (O * spdSqrt S * Oᵀ) = O * S * Oᵀ := by
    calc O * spdSqrt S * Oᵀ * (O * spdSqrt S * Oᵀ)
        = O * spdSqrt S * (Oᵀ * O) * spdSqrt S * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * (spdSqrt S * spdSqrt S) * Oᵀ := by rw [hO2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = O * S * Oᵀ := by rw [hsp.2]
  have hsp2 := spdSqrt_spec (hconj_spd S hS)
  exact eq_of_isSPD_sq_eq hsp2.1 (hconj_spd _ hsp.1) (hsp2.2.trans hsq.symm)

private lemma spdSqrt_smul_pos {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (ht : 0 < t) (hS : IsSPD S) :
    spdSqrt (t • S) = Real.sqrt t • spdSqrt S := by
  have hsp := spdSqrt_spec hS
  have htS : IsSPD (t • S) := ⟨by simp [Matrix.transpose_smul, hS.1], fun v hv => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos ht (hS.2 v hv)⟩
  have hrtS : IsSPD (Real.sqrt t • spdSqrt S) :=
    ⟨by simp [Matrix.transpose_smul, hsp.1.1], fun v hv => by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (Real.sqrt_pos.mpr ht) (hsp.1.2 v hv)⟩
  have hsp2 := spdSqrt_spec htS
  refine eq_of_isSPD_sq_eq hsp2.1 hrtS ?_
  rw [hsp2.2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ht.le, hsp.2]

private lemma spdSqrt_diag_pos {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    spdSqrt (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.sqrt (d i)) := by
  have hS : IsSPD (Matrix.diagonal d) :=
    ⟨Matrix.diagonal_transpose d, fun v hv => by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
      have hsum : ∑ j : Fin m, v j * (d j * v j) = ∑ j : Fin m, d j * v j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩⟩
  have hD : IsSPD (Matrix.diagonal (fun i => Real.sqrt (d i))) :=
    ⟨Matrix.diagonal_transpose _, fun v hv => by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
      have hsum : ∑ j : Fin m, v j * (Real.sqrt (d j) * v j) =
          ∑ j : Fin m, Real.sqrt (d j) * v j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (Real.sqrt_pos.mpr (hd i)) (sq_pos_of_ne_zero hi)⟩⟩
  have hsp := spdSqrt_spec hS
  refine eq_of_isSPD_sq_eq hsp.1 hD ?_
  rw [hsp.2, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact (Real.mul_self_sqrt (hd i).le).symm

/-- Sylvester matrix `H ↦ X H + H X` represented as a matrix on `Fin m × Fin m`. -/
def sylvesterMat {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q =>
    (if p.2 = q.2 then X p.1 q.1 else 0) + (if p.1 = q.1 then X q.2 p.2 else 0)

private lemma sylvesterMat_mulVec {m : ℕ} (X H : Matrix (Fin m) (Fin m) ℝ) (p : Fin m × Fin m) :
    (sylvesterMat X).mulVec (fun q => H q.1 q.2) p = (X * H + H * X) p.1 p.2 := by
  simp only [Matrix.mulVec, dotProduct, sylvesterMat, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_prod_type]
  simp only [Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => by simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]

private lemma sylvesterMat_det_ne_zero {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : IsSPD X) :
    (sylvesterMat X).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let H : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => v (i, j)
  have hXH : X * H + H * X = 0 := by
    ext i j
    rw [← sylvesterMat_mulVec X H (i, j)]
    exact congrFun hv0 (i, j)
  have hXh : X.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hX.1
  let U : Matrix (Fin m) (Fin m) ℝ := hXh.eigenvectorUnitary
  have hU1 : Uᵀ * U = 1 := by
    have h := (hXh.eigenvectorUnitary.prop).1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU2 : U * Uᵀ = 1 := by
    have h := (hXh.eigenvectorUnitary.prop).2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hX_spec : X = U * Matrix.diagonal hXh.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hXh.spectral_theorem
  have hlam_pos : ∀ i, 0 < hXh.eigenvalues i := fun i => by
    let q : Fin m → ℝ := fun r => U r i
    have hq_norm : dotProduct q q = 1 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hU1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, q] using h
    have hq_ne : q ≠ 0 := fun h0' => by simp [h0'] at hq_norm
    have hval : dotProduct q (X.mulVec q) = hXh.eigenvalues i := by
      have hmul : X.mulVec q = hXh.eigenvalues i • q := by
        calc X.mulVec q = (U * Matrix.diagonal hXh.eigenvalues * Uᵀ).mulVec q :=
                congrArg (fun M => M.mulVec q) hX_spec
          _ = U.mulVec ((Matrix.diagonal hXh.eigenvalues).mulVec (Uᵀ.mulVec q)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = U.mulVec ((Matrix.diagonal hXh.eigenvalues).mulVec (Pi.single i 1)) := by
                have h1 : Uᵀ.mulVec q = Pi.single i 1 := by
                  ext j
                  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hU1
                  simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
                    Matrix.one_apply, Pi.single_apply, q] using h
                rw [h1]
          _ = hXh.eigenvalues i • q := by
                ext j
                have hd : Matrix.diagonal hXh.eigenvalues *ᵥ (Pi.single i (1 : ℝ) : Fin m → ℝ) =
                    hXh.eigenvalues i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
                  ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
                rw [hd, Matrix.mulVec_smul]
                simp [q]
      rw [hmul, dotProduct_smul, smul_eq_mul, hq_norm, mul_one]
    rw [← hval]; exact hX.2 q hq_ne
  let K : Matrix (Fin m) (Fin m) ℝ := Uᵀ * H * U
  have hK_eq : Matrix.diagonal hXh.eigenvalues * K + K * Matrix.diagonal hXh.eigenvalues = 0 := by
    have h := congrArg (fun M => Uᵀ * M * U) hXH
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h
    calc Matrix.diagonal hXh.eigenvalues * K + K * Matrix.diagonal hXh.eigenvalues
        = (Uᵀ * U) * Matrix.diagonal hXh.eigenvalues * (Uᵀ * H * U) +
          (Uᵀ * H * U) * Matrix.diagonal hXh.eigenvalues * (Uᵀ * U) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * Matrix.diagonal hXh.eigenvalues * Uᵀ * H) * U +
          Uᵀ * (H * (U * Matrix.diagonal hXh.eigenvalues * Uᵀ)) * U := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rwa [← hX_spec]
  have hK0 : K = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hK_eq
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hij
    have hsum : (hXh.eigenvalues i + hXh.eigenvalues j) * K i j = 0 := by linarith
    exact (mul_eq_zero.mp hsum).resolve_left (by linarith [hlam_pos i, hlam_pos j])
  have hH0 : H = 0 := by
    calc H = (U * Uᵀ) * H * (U * Uᵀ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * K * Uᵀ := by simp only [K, Matrix.mul_assoc]
      _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
  exact hv_ne (funext fun p => congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M p.1 p.2) hH0)

private noncomputable def sylvesterInvCLM {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    Mat m m →L[ℝ] Mat m m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D i j => (sylvesterMat X)⁻¹.mulVec (fun q => D q.1 q.2) (i, j)
      map_add' := fun D₁ D₂ => by
        funext i j
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r D => by
        funext i j
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }

private lemma sylvesterInvCLM_spec {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : IsSPD X)
    (D : Matrix (Fin m) (Fin m) ℝ) :
    X * toMat (sylvesterInvCLM X (ofMat D)) + toMat (sylvesterInvCLM X (ofMat D)) * X = D := by
  ext i j
  rw [← sylvesterMat_mulVec X _ (i, j)]
  have h1 : (sylvesterMat X).mulVec ((sylvesterMat X)⁻¹.mulVec (fun q => D q.1 q.2)) =
      fun q => D q.1 q.2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (sylvesterMat_det_ne_zero hX)),
      Matrix.one_mulVec]
  exact congrFun h1 (i, j)

private lemma sylvesterInvCLM_eq_of_eq {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : IsSPD X)
    {H D : Matrix (Fin m) (Fin m) ℝ} (heq : X * H + H * X = D) :
    toMat (sylvesterInvCLM X (ofMat D)) = H := by
  let vecDiff : Fin m × Fin m → ℝ := fun q => (toMat (sylvesterInvCLM X (ofMat D)) - H) q.1 q.2
  have hsub : (sylvesterMat X).mulVec vecDiff = 0 := by
    funext p
    change (sylvesterMat X).mulVec (fun q => (toMat (sylvesterInvCLM X (ofMat D)) - H) q.1 q.2) p = 0
    rw [sylvesterMat_mulVec, Matrix.mul_sub, Matrix.sub_mul]
    have h1 := sylvesterInvCLM_spec hX D
    have h2 : X * toMat (sylvesterInvCLM X (ofMat D)) - X * H +
        (toMat (sylvesterInvCLM X (ofMat D)) * X - H * X) =
        (X * toMat (sylvesterInvCLM X (ofMat D)) + toMat (sylvesterInvCLM X (ofMat D)) * X) -
        (X * H + H * X) := by abel
    rw [h2, h1, heq, sub_self]; rfl
  have hzero : vecDiff = 0 := by
    calc vecDiff = (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ).mulVec vecDiff := (Matrix.one_mulVec _).symm
      _ = ((sylvesterMat X)⁻¹ * sylvesterMat X).mulVec vecDiff := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (sylvesterMat_det_ne_zero hX))]
      _ = (sylvesterMat X)⁻¹.mulVec ((sylvesterMat X).mulVec vecDiff) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hsub, Matrix.mulVec_zero]
  ext i j
  exact sub_eq_zero.mp (congrFun hzero (i, j))

/-- Exact Fréchet derivative of `spdSqrt` on symmetric matrices near any SPD `S₀`. -/
private lemma hasFDerivAt_spdSqrt_comp {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Mat m m} {f' : E →L[ℝ] Mat m m} {u : E}
    (hf : HasFDerivAt f f' u)
    (hsym : ∀ v, (toMat (f v))ᵀ = toMat (f v))
    (hspd : IsSPD (toMat (f u))) :
    HasFDerivAt (fun v => ofMat (spdSqrt (toMat (f v))))
      ((sylvesterInvCLM (spdSqrt (toMat (f u)))).comp f') u := by
  let S₀ := toMat (f u)
  let X₀ := spdSqrt S₀
  have hX₀_spec := spdSqrt_spec hspd
  obtain ⟨g, hg_an, hg_ev⟩ := exists_analytic_spdSqrt_branch hspd
  -- Clean direct proof using `hsq_u`:
  have hg_ev_u : ∀ᶠ v in 𝓝 u, g (f v) = ofMat (spdSqrt (toMat (f v))) :=
    (hf.continuousAt.tendsto.eventually hg_ev).mono fun v hv => hv (hsym v)
  have hsq_u : ∀ᶠ v in 𝓝 u, matMulBilin m (g (f v)) (g (f v)) = f v := by
    have hspd_u : ∀ᶠ v in 𝓝 u, ∀ w : Fin m → ℝ, w ≠ 0 →
        0 < dotProduct w ((toMat (f v)).mulVec w) :=
      hf.continuousAt.preimage_mem_nhds (isOpen_isSPD.mem_nhds hspd.2)
    filter_upwards [hg_ev_u, hspd_u] with v hv hvp
    rw [hv]
    have hsp := spdSqrt_spec ⟨hsym v, hvp⟩
    funext i j; exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hsp.2
  have hg_diff : HasFDerivAt g (fderiv ℝ g (f u)) (f u) := hg_an.differentiableAt.hasFDerivAt
  have hcomp_d : HasFDerivAt (fun v => g (f v)) ((fderiv ℝ g (f u)).comp f') u :=
    hg_diff.comp u hf
  have hgu : g (f u) = ofMat X₀ := hg_ev_u.self_of_nhds
  have hsq_d : HasFDerivAt (fun v => matMulBilin m (g (f v)) (g (f v)))
      ((LinearMap.toContinuousLinearMap
          { toFun := fun H => ofMat (X₀ * toMat H + toMat H * X₀)
            map_add' := fun H₁ H₂ => by
              funext i j
              change (X₀ * (toMat H₁ + toMat H₂) + (toMat H₁ + toMat H₂) * X₀) i j =
                ((X₀ * toMat H₁ + toMat H₁ * X₀) + (X₀ * toMat H₂ + toMat H₂ * X₀)) i j
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring
            map_smul' := fun r H => by
              funext i j
              change (X₀ * (r • toMat H) + (r • toMat H) * X₀) i j =
                (r • (X₀ * toMat H + toMat H * X₀)) i j
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
                Matrix.add_apply, smul_eq_mul]; ring }).comp
        ((fderiv ℝ g (f u)).comp f')) u := by
    have h1 := ((matMulBilin m).hasFDerivAt (x := g (f u))).comp u hcomp_d
    have h2 := h1.clm_apply hcomp_d
    refine h2.congr_fderiv ?_
    ext w i j
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, hgu]
    simp only [matMulBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ofMat, toMat, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Pi.add_apply]
  have hf_eq_sq : HasFDerivAt (fun v => matMulBilin m (g (f v)) (g (f v))) f' u :=
    hf.congr_of_eventuallyEq hsq_u
  have huniq := hsq_d.unique hf_eq_sq
  have hderiv_eq : (fderiv ℝ g (f u)).comp f' = (sylvesterInvCLM X₀).comp f' := by
    ext w i j
    have hw := congrArg (fun T : E →L[ℝ] Mat m m => toMat (T w)) huniq
    have heq := sylvesterInvCLM_eq_of_eq hX₀_spec.1 (H := toMat (((fderiv ℝ g (f u)).comp f') w))
      (D := toMat (f' w)) hw
    exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) heq.symm
  exact (hderiv_eq ▸ hcomp_d).congr_of_eventuallyEq (hg_ev_u.mono fun v hv => hv.symm)

/-! ### 2. Canonical Polar Step Map, Exact Derivative, Analyticity & `QuasiMeasurePreserving` -/

noncomputable def polarMat {m n : ℕ} (U : Mat m n) : Mat m n :=
  let S := toMat U * (toMat U)ᵀ
  if S.det ≠ 0 then ofMat ((spdSqrt S)⁻¹ * toMat U) else 0

noncomputable def polarStepMat {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) (U : Mat m n) : Mat m n :=
  let P := polarMat U
  fun i j => (1 - lam j) * U i j - c * P i j * k j

def fullRankSet (m n : ℕ) : Set (Mat m n) :=
  {U | (toMat U * (toMat U)ᵀ).det ≠ 0}

lemma isOpen_fullRankSet (m n : ℕ) : IsOpen (fullRankSet m n) := by
  have hcont : Continuous (fun U : Mat m n => (toMat U * (toMat U)ᵀ).det) := by
    have hm : Continuous (fun U : Mat m n => toMat U * (toMat U)ᵀ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_finset_sum Finset.univ fun l _ =>
          ((continuous_apply l).comp (continuous_apply i) : Continuous fun U : Mat m n => U i l).mul
          ((continuous_apply l).comp (continuous_apply j) : Continuous fun U : Mat m n => U j l)
    exact continuous_id.matrix_det.comp hm
  exact isOpen_ne.preimage hcont

lemma polarMat_mul_transpose {m n : ℕ} {U : Mat m n} (hU : U ∈ fullRankSet m n) :
    toMat (polarMat U) * (toMat (polarMat U))ᵀ = 1 := by
  have hdetU : (toMat U * (toMat U)ᵀ).det ≠ 0 := hU
  have hS : IsSPD (toMat U * (toMat U)ᵀ) := isSPD_gram hdetU
  have hsp := spdSqrt_spec hS
  have hdetX : (spdSqrt (toMat U * (toMat U)ᵀ)).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hsp.2
    rw [Matrix.det_mul, h0, zero_mul] at h
    exact hdetU h.symm
  have hXinv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetX)
  have hXinv_sym : (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ᵀ = (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ :=
    (isSPD_inv hsp.1).1
  have hP_eq : toMat (polarMat U) = (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U := by
    unfold polarMat; dsimp only; rw [if_pos hdetU]; exact toMat_ofMat _
  rw [hP_eq, Matrix.transpose_mul, hXinv_sym]
  calc (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U *
        ((toMat U)ᵀ * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹)
      = (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * (toMat U * (toMat U)ᵀ) *
        (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ := by simp only [Matrix.mul_assoc]
    _ = ((spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * spdSqrt (toMat U * (toMat U)ᵀ)) *
        (spdSqrt (toMat U * (toMat U)ᵀ) * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹) := by
          have hsq : toMat U * (toMat U)ᵀ =
              spdSqrt (toMat U * (toMat U)ᵀ) * spdSqrt (toMat U * (toMat U)ᵀ) := hsp.2.symm
          conv_lhs => arg 1; arg 2; rw [hsq]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [hXinv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetX), Matrix.mul_one]

lemma isRectPolar_polarMat {m n : ℕ} {U : Mat m n} (hU : U ∈ fullRankSet m n) :
    let P := toMat (polarMat U)
    IsRectPolar (toMat U) P (Pᵀ * toMat U) := by
  intro P
  have hdetU : (toMat U * (toMat U)ᵀ).det ≠ 0 := hU
  have hS : IsSPD (toMat U * (toMat U)ᵀ) := isSPD_gram hdetU
  have hsp := spdSqrt_spec hS
  have hdetX : (spdSqrt (toMat U * (toMat U)ᵀ)).det ≠ 0 := by
    intro h0; have h := congrArg Matrix.det hsp.2
    rw [Matrix.det_mul, h0, zero_mul] at h; exact hdetU h.symm
  have hXinv_spd := isSPD_inv hsp.1
  have hP_eq : P = (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U := by
    dsimp only [P]; unfold polarMat; dsimp only; rw [if_pos hdetU]; exact toMat_ofMat _
  have hPPT : P * Pᵀ = 1 := polarMat_mul_transpose hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `SpecLe P 1` from `P * Pᵀ = 1`
    have hPT : SpecLe Pᵀ 1 := ⟨by norm_num, fun v => by
      have h : dotProduct (Pᵀ.mulVec v) (Pᵀ.mulVec v) = dotProduct v ((P * Pᵀ).mulVec v) := by
        rw [← Matrix.mulVec_mulVec]; exact (dp_adj P v (Pᵀ.mulVec v)).symm
      rw [h, hPPT, Matrix.one_mulVec, one_pow, one_mul]⟩
    simpa [Matrix.transpose_transpose] using specLe_transpose hPT
  · -- `Pᵀ * U` is PSD
    have hS_eq : Pᵀ * toMat U = (toMat U)ᵀ * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U := by
      rw [hP_eq, Matrix.transpose_mul, hXinv_spd.1, Matrix.mul_assoc]
    rw [hS_eq]
    refine ⟨by simp [Matrix.transpose_mul, hXinv_spd.1, Matrix.mul_assoc], fun v => ?_⟩
    let w := (toMat U).mulVec v
    have hq : dotProduct v (((toMat U)ᵀ * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U).mulVec v) =
        dotProduct w ((spdSqrt (toMat U * (toMat U)ᵀ))⁻¹.mulVec w) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dp_adj, Matrix.transpose_transpose]
    rw [hq]
    by_cases hw : w = 0
    · simp [hw]
    · exact (hXinv_spd.2 w hw).le
  · -- `P * (Pᵀ * U) = U`
    rw [← Matrix.mul_assoc, hPPT, Matrix.one_mul]
  · -- `Pᵀ * P * (Pᵀ * U) = Pᵀ * U`
    calc Pᵀ * P * (Pᵀ * toMat U) = Pᵀ * (P * Pᵀ) * toMat U := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * toMat U := by rw [hPPT, Matrix.mul_one]

lemma polarMat_conj_orth {m n : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} {U : Mat m n}
    (hO1 : O * Oᵀ = 1) (hO2 : Oᵀ * O = 1) (hU : U ∈ fullRankSet m n) :
    toMat (polarMat (ofMat (O * toMat U))) = O * toMat (polarMat U) := by
  have hdetU : (toMat U * (toMat U)ᵀ).det ≠ 0 := hU
  have hS : IsSPD (toMat U * (toMat U)ᵀ) := isSPD_gram hdetU
  have hdetO : O.det ≠ 0 := by
    intro h0; have h := congrArg Matrix.det hO1
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h; exact one_ne_zero h.symm
  have hdetOT : Oᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hgram : O * toMat U * (O * toMat U)ᵀ = O * (toMat U * (toMat U)ᵀ) * Oᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hdetU' : (O * toMat U * (O * toMat U)ᵀ).det ≠ 0 := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hdetO hdetU) hdetOT
  have hsq_conj := spdSqrt_conj_orth hO1 hO2 hS
  have hsp := spdSqrt_spec hS
  have hdetX : (spdSqrt (toMat U * (toMat U)ᵀ)).det ≠ 0 := by
    intro h0; have h := congrArg Matrix.det hsp.2
    rw [Matrix.det_mul, h0, zero_mul] at h; exact hdetU h.symm
  have hinv_conj : (O * spdSqrt (toMat U * (toMat U)ᵀ) * Oᵀ)⁻¹ =
      O * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * Oᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc O * spdSqrt (toMat U * (toMat U)ᵀ) * Oᵀ * (O * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * Oᵀ)
        = O * spdSqrt (toMat U * (toMat U)ᵀ) * (Oᵀ * O) * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * Oᵀ := by
            simp only [Matrix.mul_assoc]
      _ = O * (spdSqrt (toMat U * (toMat U)ᵀ) * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹) * Oᵀ := by
            rw [hO2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetX), Matrix.mul_one, hO1]
  have hL : toMat (polarMat (ofMat (O * toMat U))) =
      (O * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * Oᵀ) * (O * toMat U) := by
    unfold polarMat; dsimp only; rw [toMat_ofMat, if_pos hdetU', hgram, hsq_conj, hinv_conj]
    exact toMat_ofMat _
  have hR : toMat (polarMat U) = (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U := by
    unfold polarMat; dsimp only; rw [if_pos hdetU]; exact toMat_ofMat _
  rw [hL, hR]
  calc O * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * Oᵀ * (O * toMat U)
      = O * (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * (Oᵀ * O) * toMat U := by simp only [Matrix.mul_assoc]
    _ = O * ((spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U) := by
          rw [hO2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma polarMat_smul_pos {m n : ℕ} {U : Mat m n} {t : ℝ} (ht : 0 < t) (hU : U ∈ fullRankSet m n) :
    polarMat (t • U) = polarMat U := by
  have hdetU : (toMat U * (toMat U)ᵀ).det ≠ 0 := hU
  have hS : IsSPD (toMat U * (toMat U)ᵀ) := isSPD_gram hdetU
  have hgram : toMat (t • U) * (toMat (t • U))ᵀ = t ^ 2 • (toMat U * (toMat U)ᵀ) := by
    change (t • toMat U) * (t • toMat U)ᵀ = _
    simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  have hdetU' : (toMat (t • U) * (toMat (t • U))ᵀ).det ≠ 0 := by
    rw [hgram, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 ht.ne')) hdetU
  have hsp_smul : spdSqrt (t ^ 2 • (toMat U * (toMat U)ᵀ)) = t • spdSqrt (toMat U * (toMat U)ᵀ) := by
    rw [spdSqrt_smul_pos (pow_pos ht 2) hS, Real.sqrt_sq ht.le]
  have hinv_smul : (t • spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ =
      t⁻¹ • (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ := by
    have hsp := spdSqrt_spec hS
    have hdetX : (spdSqrt (toMat U * (toMat U)ᵀ)).det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det hsp.2
      rw [Matrix.det_mul, h0, zero_mul] at h; exact hdetU h.symm
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetX)]
  funext i j
  have hL : polarMat (t • U) =
      ofMat ((t⁻¹ • (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹) * (t • toMat U)) := by
    unfold polarMat; dsimp only; rw [if_pos hdetU', hgram, hsp_smul, hinv_smul]
    rfl
  have hR : polarMat U = ofMat ((spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U) := by
    unfold polarMat; dsimp only; rw [if_pos hdetU]
  rw [hL, hR]
  change ((t⁻¹ • (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹) * (t • toMat U)) i j =
    ((spdSqrt (toMat U * (toMat U)ᵀ))⁻¹ * toMat U) i j
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma polarStepMat_conj_orth {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {O : Matrix (Fin m) (Fin m) ℝ} {U : Mat m n}
    (hO1 : O * Oᵀ = 1) (hO2 : Oᵀ * O = 1) (hU : U ∈ fullRankSet m n) :
    toMat (polarStepMat lam k c (ofMat (O * toMat U))) = O * toMat (polarStepMat lam k c U) := by
  have hP := polarMat_conj_orth hO1 hO2 hU
  ext i j
  change (1 - lam j) * (O * toMat U) i j - c * toMat (polarMat (ofMat (O * toMat U))) i j * k j =
    ∑ r : Fin m, O i r * ((1 - lam j) * U r j - c * polarMat U r j * k j)
  rw [hP]
  simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    change (1 - lam j) * (O i r * U r j) = O i r * ((1 - lam j) * U r j); ring
  · rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
    change c * (O i r * polarMat U r j) * k j = O i r * (c * polarMat U r j * k j); ring

private lemma analyticAt_polarMat_entry {m n : ℕ} {U₀ : Mat m n} (hU₀ : U₀ ∈ fullRankSet m n)
    (i : Fin m) (j : Fin n) :
    AnalyticAt ℝ (fun U : Mat m n => polarMat U i j) U₀ := by
  have hS₀ : IsSPD (toMat U₀ * (toMat U₀)ᵀ) := isSPD_gram hU₀
  obtain ⟨g, hg_an, hg_ev⟩ := exists_analytic_spdSqrt_branch hS₀
  let gram : Mat m n → Mat m m := fun U => ofMat (toMat U * (toMat U)ᵀ)
  have hgram_an : AnalyticAt ℝ gram U₀ := by
    refine analyticAt_pi_mk fun r => analyticAt_pi_mk fun c => ?_
    exact analyticAt_matMul (f := fun U : Mat m n => toMat U)
      (g := fun U : Mat m n => (toMat U)ᵀ)
      (fun a b => analyticAt_entry a b) (fun a b => analyticAt_entry b a) r c
  have hcomp_an : AnalyticAt ℝ (fun U => g (gram U)) U₀ :=
    AnalyticAt.comp (g := g) (f := gram) (x := U₀) hg_an hgram_an
  have hdetX₀ : (toMat (g (gram U₀))).det ≠ 0 := by
    have hgu : g (gram U₀) = ofMat (spdSqrt (toMat U₀ * (toMat U₀)ᵀ)) :=
      hg_ev.self_of_nhds (by
        change (toMat U₀ * (toMat U₀)ᵀ)ᵀ = toMat U₀ * (toMat U₀)ᵀ
        simp [Matrix.transpose_mul])
    rw [hgu, toMat_ofMat]
    intro h0
    have h := congrArg Matrix.det (spdSqrt_spec hS₀).2
    rw [Matrix.det_mul, h0, zero_mul] at h; exact hU₀ h.symm
  have hentry_g : ∀ r c : Fin m, AnalyticAt ℝ (fun U : Mat m n => g (gram U) r c) U₀ := fun r c =>
    AnalyticAt.comp (g := fun M : Mat m m => M r c) (f := fun U => g (gram U)) (x := U₀)
      (analyticAt_entry r c) hcomp_an
  have hinv_an : ∀ r c : Fin m, AnalyticAt ℝ (fun U : Mat m n => (toMat (g (gram U)))⁻¹ r c) U₀ :=
    fun r c => analyticAt_matInv hentry_g hdetX₀ r c
  have hprod_an : AnalyticAt ℝ (fun U : Mat m n => ((toMat (g (gram U)))⁻¹ * toMat U) i j) U₀ :=
    analyticAt_matMul hinv_an (fun r c => analyticAt_entry r c) i j
  have hev : (fun U : Mat m n => polarMat U i j) =ᶠ[𝓝 U₀]
      fun U => ((toMat (g (gram U)))⁻¹ * toMat U) i j := by
    have hopen : ∀ᶠ U in 𝓝 U₀, U ∈ fullRankSet m n := (isOpen_fullRankSet m n).mem_nhds hU₀
    have hg_u : ∀ᶠ U in 𝓝 U₀, g (gram U) = ofMat (spdSqrt (toMat U * (toMat U)ᵀ)) :=
      (hgram_an.continuousAt.tendsto.eventually hg_ev).mono fun U hU =>
        hU (by
          change (toMat U * (toMat U)ᵀ)ᵀ = toMat U * (toMat U)ᵀ
          simp [Matrix.transpose_mul])
    filter_upwards [hopen, hg_u] with U hUo hUg
    have hdetU : (toMat U * (toMat U)ᵀ).det ≠ 0 := hUo
    simp only [polarMat, hUg, toMat_ofMat]; split_ifs; rfl
  exact hprod_an.congr hev.symm

lemma analyticAt_polarMat {m n : ℕ} {U₀ : Mat m n} (hU₀ : U₀ ∈ fullRankSet m n) :
    AnalyticAt ℝ (polarMat (m := m) (n := n)) U₀ :=
  analyticAt_pi_mk fun i => analyticAt_pi_mk fun j => analyticAt_polarMat_entry hU₀ i j

lemma measurable_polarMat (m n : ℕ) : Measurable (polarMat (m := m) (n := n)) := by
  have hcont_on : ContinuousOn (polarMat (m := m) (n := n)) (fullRankSet m n) :=
    fun U hU => (analyticAt_polarMat hU).continuousAt.continuousWithinAt
  have hopen := isOpen_fullRankSet m n
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  have hc_ij : ContinuousOn (fun U : Mat m n => polarMat U i j) (fullRankSet m n) :=
    continuousOn_pi.mp (continuousOn_pi.mp hcont_on i) j
  rw [show (fun U : Mat m n => polarMat U i j) =
      (fullRankSet m n).indicator (fun U => polarMat U i j) by
    funext U; by_cases hU : U ∈ fullRankSet m n
    · simp [Set.indicator_of_mem hU]
    · have h0 : ¬(toMat U * (toMat U)ᵀ).det ≠ 0 := hU
      simp [Set.indicator_of_notMem hU, polarMat, h0]]
  refine measurable_of_isOpen fun s hs => ?_
  by_cases h0 : (0 : ℝ) ∈ s
  · have hsplit : (fullRankSet m n).indicator (fun U => polarMat U i j) ⁻¹' s =
        (fullRankSet m n ∩ (fun U => polarMat U i j) ⁻¹' s) ∪ (fullRankSet m n)ᶜ := by
      ext U; by_cases hU : U ∈ fullRankSet m n
      · simp [hU]
      · simp [h0, hU]
    rw [hsplit]
    exact (hc_ij.isOpen_inter_preimage hopen hs).measurableSet.union hopen.measurableSet.compl
  · have hsplit : (fullRankSet m n).indicator (fun U => polarMat U i j) ⁻¹' s =
        fullRankSet m n ∩ (fun U => polarMat U i j) ⁻¹' s := by
      ext U; by_cases hU : U ∈ fullRankSet m n
      · simp [hU]
      · simp [h0, hU]
    rw [hsplit]
    exact (hc_ij.isOpen_inter_preimage hopen hs).measurableSet

lemma measurable_polarStepMat {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) :
    Measurable (polarStepMat (m := m) (n := n) lam k c) := by
  have hp := measurable_polarMat m n
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  have h1 : Measurable (fun U : Mat m n => U i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have h2 : Measurable (fun U : Mat m n => polarMat U i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hp)
  exact (measurable_const.mul h1).sub ((measurable_const.mul h2).mul measurable_const)

private noncomputable def matInvDerivCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Mat m m →L[ℝ] Mat m m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => ofMat (-A * toMat H * A)
      map_add' := fun H₁ H₂ => by
        funext i j
        have hH : toMat (H₁ + H₂) = toMat H₁ + toMat H₂ := rfl
        change (-A * toMat (H₁ + H₂) * A) i j = (-A * toMat H₁ * A + -A * toMat H₂ * A) i j
        rw [hH, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r H => by
        funext i j
        have hH : toMat (r • H) = r • toMat H := rfl
        change (-A * toMat (r • H) * A) i j = (r • (-A * toMat H * A)) i j
        rw [hH, Matrix.mul_smul, Matrix.smul_mul] }

private lemma hasFDerivAt_matInv_comp {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → Mat m m} {f' : E →L[ℝ] Mat m m} {u : E}
    (hf : HasFDerivAt f f' u) (hdet : (toMat (f u)).det ≠ 0) :
    HasFDerivAt (fun v => ofMat (toMat (f v))⁻¹)
      ((matInvDerivCLM (toMat (f u))⁻¹).comp f') u := by
  have hinv_an : AnalyticAt ℝ (fun M : Mat m m => ofMat (toMat M)⁻¹) (f u) :=
    analyticAt_pi_mk fun i => analyticAt_pi_mk fun j =>
      analyticAt_matInv (f := fun M : Mat m m => toMat M) (fun r c => analyticAt_entry r c) hdet i j
  have hcomp_d : HasFDerivAt (fun v => ofMat (toMat (f v))⁻¹)
      ((fderiv ℝ (fun M : Mat m m => ofMat (toMat M)⁻¹) (f u)).comp f') u :=
    hinv_an.differentiableAt.hasFDerivAt.comp u hf
  have hev_mul : ∀ᶠ v in 𝓝 u, matMulBilin m (f v) (ofMat (toMat (f v))⁻¹) = ofMat 1 := by
    have hc : ContinuousAt (fun v => (toMat (f v)).det) u :=
      continuous_id.matrix_det.continuousAt.comp
        (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
          (((continuous_apply j).comp (continuous_apply i)) : Continuous fun M : Mat m m => M i j).continuousAt.comp hf.continuousAt)
    filter_upwards [hc.preimage_mem_nhds (isOpen_ne.mem_nhds hdet)] with v hvd
    funext i j
    exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j)
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hvd))
  have hprod_d : HasFDerivAt (fun v => matMulBilin m (f v) (ofMat (toMat (f v))⁻¹))
      (0 : E →L[ℝ] Mat m m) u :=
    (hasFDerivAt_const (ofMat (1 : Matrix (Fin m) (Fin m) ℝ)) u).congr_of_eventuallyEq hev_mul
  have hleib := (((matMulBilin m).hasFDerivAt (x := f u)).comp u hf).clm_apply hcomp_d
  have huniq := hleib.unique hprod_d
  have hderiv_eq : (fderiv ℝ (fun M : Mat m m => ofMat (toMat M)⁻¹) (f u)).comp f' =
      (matInvDerivCLM (toMat (f u))⁻¹).comp f' := by
    ext w i j
    have hw := congrArg (fun T : E →L[ℝ] Mat m m => toMat (T w)) huniq
    change toMat (f u) * toMat (((fderiv ℝ (fun M : Mat m m => ofMat (toMat M)⁻¹) (f u)).comp f') w) +
        toMat (f' w) * (toMat (f u))⁻¹ = 0 at hw
    have hmul : toMat (((fderiv ℝ (fun M : Mat m m => ofMat (toMat M)⁻¹) (f u)).comp f') w) =
        -(toMat (f u))⁻¹ * toMat (f' w) * (toMat (f u))⁻¹ := by
      have h1 := congrArg (fun M => (toMat (f u))⁻¹ * M) hw
      simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul] at h1
      calc _ = -((toMat (f u))⁻¹ * toMat (f' w) * (toMat (f u))⁻¹) := eq_neg_of_add_eq_zero_left h1
        _ = -(toMat (f u))⁻¹ * toMat (f' w) * (toMat (f u))⁻¹ := by
              rw [Matrix.neg_mul, Matrix.neg_mul]
    exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hmul
  exact hderiv_eq ▸ hcomp_d

/-- Explicit Fréchet derivative of `polarMat` on `fullRankSet m n`. -/
private noncomputable def polarMatDerivCLM {m n : ℕ} (U : Mat m n) : Mat m n →L[ℝ] Mat m n :=
  let Um := toMat U
  let X := spdSqrt (Um * Umᵀ)
  let Xinv := X⁻¹
  LinearMap.toContinuousLinearMap
    { toFun := fun H =>
        let Hm := toMat H
        let dS := Hm * Umᵀ + Um * Hmᵀ
        let dX := toMat (sylvesterInvCLM X (ofMat dS))
        ofMat (-(Xinv * dX * Xinv) * Um + Xinv * Hm)
      map_add' := fun H₁ H₂ => by
        funext i j
        have hdS : (toMat H₁ + toMat H₂) * Umᵀ + Um * (toMat H₁ + toMat H₂)ᵀ =
            (toMat H₁ * Umᵀ + Um * (toMat H₁)ᵀ) + (toMat H₂ * Umᵀ + Um * (toMat H₂)ᵀ) := by
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
        change (-(Xinv * toMat (sylvesterInvCLM X (ofMat ((toMat H₁ + toMat H₂) * Umᵀ +
            Um * (toMat H₁ + toMat H₂)ᵀ))) * Xinv) * Um + Xinv * (toMat H₁ + toMat H₂)) i j =
          ((-(Xinv * toMat (sylvesterInvCLM X (ofMat (toMat H₁ * Umᵀ + Um * (toMat H₁)ᵀ))) * Xinv) * Um + Xinv * toMat H₁) +
           (-(Xinv * toMat (sylvesterInvCLM X (ofMat (toMat H₂ * Umᵀ + Um * (toMat H₂)ᵀ))) * Xinv) * Um + Xinv * toMat H₂)) i j
        rw [hdS]
        have hlin : toMat (sylvesterInvCLM X (ofMat ((toMat H₁ * Umᵀ + Um * (toMat H₁)ᵀ) +
            (toMat H₂ * Umᵀ + Um * (toMat H₂)ᵀ)))) =
            toMat (sylvesterInvCLM X (ofMat (toMat H₁ * Umᵀ + Um * (toMat H₁)ᵀ))) +
            toMat (sylvesterInvCLM X (ofMat (toMat H₂ * Umᵀ + Um * (toMat H₂)ᵀ))) := by
          exact map_add (sylvesterInvCLM X) _ _
        rw [hlin]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.add_apply, Matrix.neg_apply]
        ring
      map_smul' := fun r H => by
        funext i j
        have hdS : (r • toMat H) * Umᵀ + Um * (r • toMat H)ᵀ =
            r • (toMat H * Umᵀ + Um * (toMat H)ᵀ) := by
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]
        change (-(Xinv * toMat (sylvesterInvCLM X (ofMat ((r • toMat H) * Umᵀ +
            Um * (r • toMat H)ᵀ))) * Xinv) * Um + Xinv * (r • toMat H)) i j =
          (r • (-(Xinv * toMat (sylvesterInvCLM X (ofMat (toMat H * Umᵀ + Um * (toMat H)ᵀ))) * Xinv) * Um + Xinv * toMat H)) i j
        rw [hdS]
        have hlin : toMat (sylvesterInvCLM X (ofMat (r • (toMat H * Umᵀ + Um * (toMat H)ᵀ)))) =
            r • toMat (sylvesterInvCLM X (ofMat (toMat H * Umᵀ + Um * (toMat H)ᵀ))) := by
          exact map_smul (sylvesterInvCLM X) r _
        rw [hlin]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.add_apply,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring }

private lemma hasFDerivAt_polarMat {m n : ℕ} {U : Mat m n} (hU : U ∈ fullRankSet m n) :
    HasFDerivAt (polarMat (m := m) (n := n)) (polarMatDerivCLM U) U := by
  let gram : Mat m n → Mat m m := fun W => ofMat (toMat W * (toMat W)ᵀ)
  let gram' : Mat m n →L[ℝ] Mat m m :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H => ofMat (toMat H * (toMat U)ᵀ + toMat U * (toMat H)ᵀ)
        map_add' := fun H₁ H₂ => by
          funext i j
          change ((toMat H₁ + toMat H₂) * (toMat U)ᵀ + toMat U * (toMat H₁ + toMat H₂)ᵀ) i j =
            ((toMat H₁ * (toMat U)ᵀ + toMat U * (toMat H₁)ᵀ) +
             (toMat H₂ * (toMat U)ᵀ + toMat U * (toMat H₂)ᵀ)) i j
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]; ring
        map_smul' := fun r H => by
          funext i j
          change ((r • toMat H) * (toMat U)ᵀ + toMat U * (r • toMat H)ᵀ) i j =
            (r • (toMat H * (toMat U)ᵀ + toMat U * (toMat H)ᵀ)) i j
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring }
  have hgram_d : HasFDerivAt gram gram' U := by
    have hentry : ∀ (i j : Fin m), HasFDerivAt (fun W : Mat m n => gram W i j)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).comp gram') U := by
      intro i j
      have hterm : ∀ l : Fin n, HasFDerivAt (fun W : Mat m n => W i l * W j l)
          ((U j l) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)) +
           (U i l) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) j))) U := fun l => by
        have p1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)).hasFDerivAt (x := U)
        have p2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) j)).hasFDerivAt (x := U)
        refine (p1.mul p2).congr_fderiv ?_
        ext H; simp [add_comm]
      have hsum : HasFDerivAt (fun W : Mat m n => ∑ l : Fin n, W i l * W j l)
          (∑ l : Fin n,
            ((U j l) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)) +
             (U i l) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) j)))) U :=
        HasFDerivAt.fun_sum fun l _ => hterm l
      refine hsum.congr_fderiv ?_
      ext H
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, gram', LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, ofMat, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, toMat, Matrix.of_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    exact (hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => hentry i j).congr_fderiv
      (by ext H i j; rfl)
  have hS : IsSPD (toMat U * (toMat U)ᵀ) := isSPD_gram hU
  have hsp := spdSqrt_spec hS
  have hdetX : (spdSqrt (toMat U * (toMat U)ᵀ)).det ≠ 0 := by
    intro h0; have h := congrArg Matrix.det hsp.2
    rw [Matrix.det_mul, h0, zero_mul] at h; exact hU h.symm
  have hX_d := hasFDerivAt_spdSqrt_comp hgram_d (fun W => by simp [gram, Matrix.transpose_mul]) hS
  have hXinv_d := hasFDerivAt_matInv_comp hX_d hdetX
  let mulRect : Mat m m →L[ℝ] Mat m n →L[ℝ] Mat m n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => LinearMap.toContinuousLinearMap
          { toFun := fun B => ofMat (toMat A * toMat B)
            map_add' := fun B₁ B₂ => by
              funext i j; exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j)
                (Matrix.mul_add (toMat A) (toMat B₁) (toMat B₂))
            map_smul' := fun r B => by
              funext i j; exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j)
                (Matrix.mul_smul (toMat A) r (toMat B)) }
        map_add' := fun A₁ A₂ => by
          ext B i j; exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j)
            (Matrix.add_mul (toMat A₁) (toMat A₂) (toMat B))
        map_smul' := fun r A => by
          ext B i j; exact congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j)
            (Matrix.smul_mul r (toMat A) (toMat B)) }
  have hprod_d := ((mulRect.hasFDerivAt (x := ofMat (spdSqrt (toMat U * (toMat U)ᵀ))⁻¹)).comp U
    hXinv_d).clm_apply (hasFDerivAt_id U)
  have hev : polarMat (m := m) (n := n) =ᶠ[𝓝 U]
      fun W => mulRect (ofMat (toMat (ofMat (spdSqrt (toMat (gram W)))))⁻¹) W := by
    filter_upwards [(isOpen_fullRankSet m n).mem_nhds hU] with W hW
    have hdetW : (toMat W * (toMat W)ᵀ).det ≠ 0 := hW
    simp only [polarMat, mulRect, gram, toMat_ofMat,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs; rfl
  refine (hprod_d.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext H i j
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
    id_eq, mulRect, matInvDerivCLM, gram, polarMatDerivCLM, gram',
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    toMat_ofMat, ofMat, Pi.add_apply, Matrix.add_apply, Matrix.neg_mul]
  ring

private noncomputable def polarStepJacCLM {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) (U : Mat m n) :
    Mat m n →L[ℝ] Mat m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H i j => (1 - lam j) * H i j - c * polarMatDerivCLM U H i j * k j
      map_add' := fun H₁ H₂ => by
        funext i j; simp only [map_add, Pi.add_apply]; ring
      map_smul' := fun r H => by
        funext i j; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma hasFDerivAt_polarStepMat {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {U : Mat m n} (hU : U ∈ fullRankSet m n) :
    HasFDerivAt (polarStepMat lam k c) (polarStepJacCLM lam k c U) U := by
  have hp := hasFDerivAt_polarMat hU
  have hentry : ∀ (i : Fin m) (j : Fin n),
      HasFDerivAt (fun W : Mat m n => polarStepMat lam k c W i j)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)).comp
          (polarStepJacCLM lam k c U)) U := by
    intro i j
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)).hasFDerivAt (x := U)
    have h2 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)).hasFDerivAt (x := polarMat U)).comp U hp
    refine ((h1.const_mul (1 - lam j)).sub ((h2.const_mul c).mul_const (k j))).congr_fderiv ?_
    ext H; simp [polarStepJacCLM]; ring
  exact (hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => hentry i j).congr_fderiv
    (by ext H i j; rfl)

private noncomputable def polarStepJacMat {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) (U : Mat m n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun p q =>
    polarStepJacCLM lam k c U (fun i j => if (i, j) = q then 1 else 0) p.1 p.2

private lemma polarStepJacMat_mulVec {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) (U H : Mat m n)
    (p : Fin m × Fin n) :
    (polarStepJacMat lam k c U).mulVec (fun q => H q.1 q.2) p =
      polarStepJacCLM lam k c U H p.1 p.2 := by
  have hdecomp : H = ∑ q : Fin m × Fin n, H q.1 q.2 • (fun i j => if (i, j) = q then (1 : ℝ) else 0) := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro q _ hq; simp [hq.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_rhs => rw [hdecomp]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    polarStepJacMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _

private lemma analyticOnNhd_det_polarStepJac {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) :
    AnalyticOnNhd ℝ (fun U : Mat m n => (polarStepJacMat lam k c U).det) (fullRankSet m n) := by
  intro U₀ hU₀
  have hS₀ : IsSPD (toMat U₀ * (toMat U₀)ᵀ) := isSPD_gram hU₀
  obtain ⟨g, hg_an, hg_ev⟩ := exists_analytic_spdSqrt_branch hS₀
  let gram : Mat m n → Mat m m := fun U => ofMat (toMat U * (toMat U)ᵀ)
  have hgram_an : AnalyticAt ℝ gram U₀ := by
    refine analyticAt_pi_mk fun r => analyticAt_pi_mk fun s => ?_
    exact analyticAt_matMul (f := fun U : Mat m n => toMat U)
      (g := fun U : Mat m n => (toMat U)ᵀ)
      (fun a b => analyticAt_entry a b) (fun a b => analyticAt_entry b a) r s
  have hcomp_an : AnalyticAt ℝ (fun U => g (gram U)) U₀ :=
    AnalyticAt.comp (g := g) (f := gram) (x := U₀) hg_an hgram_an
  have hX_an : ∀ r s : Fin m, AnalyticAt ℝ (fun U : Mat m n => g (gram U) r s) U₀ := fun r s =>
    AnalyticAt.comp (g := fun M : Mat m m => M r s) (f := fun U => g (gram U)) (x := U₀)
      (analyticAt_entry r s) hcomp_an
  have hX₀_eq : g (gram U₀) = ofMat (spdSqrt (toMat U₀ * (toMat U₀)ᵀ)) :=
    hg_ev.self_of_nhds (by
      change (toMat U₀ * (toMat U₀)ᵀ)ᵀ = toMat U₀ * (toMat U₀)ᵀ
      simp [Matrix.transpose_mul])
  have hdetX₀ : (toMat (g (gram U₀))).det ≠ 0 := by
    rw [hX₀_eq, toMat_ofMat]
    intro h0; have h := congrArg Matrix.det (spdSqrt_spec hS₀).2
    rw [Matrix.det_mul, h0, zero_mul] at h; exact hU₀ h.symm
  have hdetSylv₀ : (sylvesterMat (toMat (g (gram U₀)))).det ≠ 0 := by
    rw [hX₀_eq, toMat_ofMat]
    exact sylvesterMat_det_ne_zero (spdSqrt_spec hS₀).1
  have hXinv_an : ∀ r s : Fin m, AnalyticAt ℝ (fun U : Mat m n => (toMat (g (gram U)))⁻¹ r s) U₀ :=
    fun r s => analyticAt_matInv hX_an hdetX₀ r s
  have hSylv_an : ∀ a b : Fin m × Fin m,
      AnalyticAt ℝ (fun U : Mat m n => sylvesterMat (toMat (g (gram U))) a b) U₀ := fun a b => by
    simp only [sylvesterMat, Matrix.of_apply]
    refine AnalyticAt.add ?_ ?_
    · by_cases h : a.2 = b.2 <;> simp [h]; exact hX_an a.1 b.1; exact analyticAt_const
    · by_cases h : a.1 = b.1 <;> simp [h]; exact hX_an b.2 a.2; exact analyticAt_const
  -- Use `finProdFinEquiv` to invoke `analyticAt_matInv` on `Fin (m * m)`
  let ef := finProdFinEquiv (m := m) (n := m)
  have hSylvInv_an : ∀ a b : Fin m × Fin m,
      AnalyticAt ℝ (fun U : Mat m n => (sylvesterMat (toMat (g (gram U))))⁻¹ a b) U₀ := by
    have hdet' : ((Matrix.of fun i j : Fin (m * m) =>
        sylvesterMat (toMat (g (gram U₀))) (ef.symm i) (ef.symm j)).det) ≠ 0 := by
      have heq : (Matrix.of fun i j : Fin (m * m) =>
          sylvesterMat (toMat (g (gram U₀))) (ef.symm i) (ef.symm j)) =
          Matrix.reindex ef ef (sylvesterMat (toMat (g (gram U₀)))) := rfl
      rw [heq, Matrix.det_reindex_self]; exact hdetSylv₀
    intro a b
    have h1 := analyticAt_matInv (f := fun U : Mat m n =>
        Matrix.reindex ef ef (sylvesterMat (toMat (g (gram U)))))
      (fun i j => hSylv_an (ef.symm i) (ef.symm j)) hdet' (ef a) (ef b)
    have hreinv : ∀ U : Mat m n,
        (Matrix.reindex ef ef (sylvesterMat (toMat (g (gram U)))))⁻¹ (ef a) (ef b) =
        (sylvesterMat (toMat (g (gram U))))⁻¹ a b := fun U => by
      have h := Matrix.inv_reindex ef ef (sylvesterMat (toMat (g (gram U))))
      exact (congrArg (fun M : Matrix _ _ ℝ => M (ef a) (ef b)) h).trans (by simp)
    exact h1.congr (Filter.Eventually.of_forall hreinv)
  -- Express every entry of `polarStepJacMat` analytically on a neighborhood of `U₀`
  let entryF : (Fin m × Fin n) → (Fin m × Fin n) → Mat m n → ℝ := fun p q U =>
    let X := toMat (g (gram U))
    let Xinv := X⁻¹
    let Um := toMat U
    let Hm : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if (i, j) = q then 1 else 0
    let dS := Hm * Umᵀ + Um * Hmᵀ
    let dX : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun r s => (sylvesterMat X)⁻¹.mulVec (fun t => dS t.1 t.2) (r, s)
    (1 - lam p.2) * (if p = q then 1 else 0) -
      c * ((-(Xinv * dX * Xinv) * Um + Xinv * Hm) p.1 p.2) * k p.2
  have hentry_an : ∀ p q, AnalyticAt ℝ (entryF p q) U₀ := fun p q => by
    let Hm : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if (i, j) = q then 1 else 0
    have hU_an : ∀ r s, AnalyticAt ℝ (fun U : Mat m n => toMat U r s) U₀ := fun r s =>
      analyticAt_entry r s
    have hdS_an : ∀ r s, AnalyticAt ℝ (fun U : Mat m n => (Hm * (toMat U)ᵀ + toMat U * Hmᵀ) r s) U₀ :=
      fun r s =>
        (analyticAt_matMul (f := fun _ : Mat m n => Hm) (g := fun U => (toMat U)ᵀ)
          (fun _ _ => analyticAt_const) (fun a b => hU_an b a) r s).add
        (analyticAt_matMul (f := fun U : Mat m n => toMat U) (g := fun _ => Hmᵀ)
          hU_an (fun _ _ => analyticAt_const) r s)
    have hdX_an : ∀ r s, AnalyticAt ℝ (fun U : Mat m n =>
        (sylvesterMat (toMat (g (gram U))))⁻¹.mulVec
          (fun t => (Hm * (toMat U)ᵀ + toMat U * Hmᵀ) t.1 t.2) (r, s)) U₀ := fun r s => by
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ t : Fin m × Fin m, AnalyticAt ℝ (fun U : Mat m n =>
          (sylvesterMat (toMat (g (gram U))))⁻¹ (r, s) t *
            (Hm * (toMat U)ᵀ + toMat U * Hmᵀ) t.1 t.2) U₀ :=
        fun t => (hSylvInv_an (r, s) t).mul (hdS_an t.1 t.2)
      clear * - hterm
      induction (Finset.univ : Finset (Fin m × Fin m)) using Finset.induction_on with
      | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : Mat m n => (0 : ℝ)) U₀)
      | insert a s' ha ih => simpa [Finset.sum_insert ha] using (hterm a).add ih
    have hprod_an : ∀ r s, AnalyticAt ℝ (fun U : Mat m n =>
        ((toMat (g (gram U)))⁻¹ *
          Matrix.of (fun a b => (sylvesterMat (toMat (g (gram U))))⁻¹.mulVec
            (fun t => (Hm * (toMat U)ᵀ + toMat U * Hmᵀ) t.1 t.2) (a, b)) *
          (toMat (g (gram U)))⁻¹) r s) U₀ :=
      fun r s => analyticAt_matMul (fun a b => analyticAt_matMul hXinv_an hdX_an a b) hXinv_an r s
    have hterm1 : AnalyticAt ℝ (fun U : Mat m n =>
        ((-((toMat (g (gram U)))⁻¹ *
          Matrix.of (fun a b => (sylvesterMat (toMat (g (gram U))))⁻¹.mulVec
            (fun t => (Hm * (toMat U)ᵀ + toMat U * Hmᵀ) t.1 t.2) (a, b)) *
          (toMat (g (gram U)))⁻¹)) * toMat U) p.1 p.2) U₀ :=
      analyticAt_matMul (fun r s => (hprod_an r s).neg) hU_an p.1 p.2
    have hterm2 := analyticAt_matMul (f := fun U : Mat m n => (toMat (g (gram U)))⁻¹) (g := fun _ => Hm) hXinv_an (fun _ _ => analyticAt_const) p.1 p.2
    have hres :=
      (analyticAt_const (v := (1 - lam p.2) * (if p = q then (1 : ℝ) else 0))).sub
        (((analyticAt_const (v := c)).mul (hterm1.add hterm2)).mul (analyticAt_const (v := k p.2)))
    exact hres.congr (Filter.Eventually.of_forall fun _ => by
      simp only [entryF, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Matrix.add_apply, Hm])
  -- Assemble determinant via `finProdFinEquiv`
  let efn := finProdFinEquiv (m := m) (n := n)
  have hdet_entry : AnalyticAt ℝ (fun U : Mat m n =>
      (Matrix.of fun i j : Fin (m * n) => entryF (efn.symm i) (efn.symm j) U).det) U₀ :=
    analyticAt_matDet fun i j => hentry_an (efn.symm i) (efn.symm j)
  have hev : (fun U : Mat m n => (polarStepJacMat lam k c U).det) =ᶠ[𝓝 U₀]
      fun U => (Matrix.of fun i j : Fin (m * n) => entryF (efn.symm i) (efn.symm j) U).det := by
    have hg_u : ∀ᶠ U in 𝓝 U₀, g (gram U) = ofMat (spdSqrt (toMat U * (toMat U)ᵀ)) :=
      (hgram_an.continuousAt.tendsto.eventually hg_ev).mono fun U hU =>
        hU (by
          change (toMat U * (toMat U)ᵀ)ᵀ = toMat U * (toMat U)ᵀ
          simp [Matrix.transpose_mul])
    filter_upwards [hg_u] with U hUg
    have hmat : Matrix.reindex efn efn (polarStepJacMat lam k c U) =
        Matrix.of fun i j : Fin (m * n) => entryF (efn.symm i) (efn.symm j) U := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, polarStepJacMat,
        polarStepJacCLM, polarMatDerivCLM, sylvesterInvCLM, entryF, Matrix.of_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        hUg, toMat_ofMat, Matrix.neg_mul]
      rfl
    rw [← Matrix.det_reindex_self efn (polarStepJacMat lam k c U), hmat]
  exact hdet_entry.congr hev.symm

private lemma polarStepJacMat_ray_det_ne_zero {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    (hlam1 : ∀ j, lam j < 1) {U : Mat m n} (hU : U ∈ fullRankSet m n) :
    ∃ t : ℝ, 1 ≤ t ∧ (polarStepJacMat lam k c (t • U)).det ≠ 0 := by
  have hscale : ∀ t : ℝ, 0 < t →
      polarStepJacMat lam k c (t • U) =
        Matrix.diagonal (fun p : Fin m × Fin n => 1 - lam p.2) -
        (c / t) • Matrix.of fun p q =>
          polarMatDerivCLM U (fun i j => if (i, j) = q then 1 else 0) p.1 p.2 * k p.2 := by
    intro t ht
    have hev : ∀ᶠ W in 𝓝 (t • U), polarMat W = polarMat (t⁻¹ • W) := by
      filter_upwards [(isOpen_fullRankSet m n).mem_nhds (by
        have h1 : toMat (t • U) * (toMat (t • U))ᵀ = t ^ 2 • (toMat U * (toMat U)ᵀ) := by
          change (t • toMat U) * (t • toMat U)ᵀ = _
          simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        change (toMat (t • U) * (toMat (t • U))ᵀ).det ≠ 0
        rw [h1, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 ht.ne')) hU)] with W hW
      have hW' : t⁻¹ • W ∈ fullRankSet m n := by
        have h1 : toMat (t⁻¹ • W) * (toMat (t⁻¹ • W))ᵀ = (t⁻¹) ^ 2 • (toMat W * (toMat W)ᵀ) := by
          change (t⁻¹ • toMat W) * (t⁻¹ • toMat W)ᵀ = _
          simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        change (toMat (t⁻¹ • W) * (toMat (t⁻¹ • W))ᵀ).det ≠ 0
        rw [h1, Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 (inv_ne_zero ht.ne'))) hW
      have := polarMat_smul_pos ht hW'
      simpa [smul_smul, mul_inv_cancel₀ ht.ne'] using this
    have hsmul_d : HasFDerivAt (fun W : Mat m n => polarMat (t⁻¹ • W))
        (t⁻¹ • polarMatDerivCLM U) (t • U) := by
      have hinv_eq : t⁻¹ • (t • U) = U := by simp [smul_smul, inv_mul_cancel₀ ht.ne']
      have h1 : HasFDerivAt (polarMat (m := m) (n := n)) (polarMatDerivCLM U) (t⁻¹ • (t • U)) :=
        hinv_eq.symm ▸ hasFDerivAt_polarMat hU
      have h2 := h1.comp (t • U) ((t⁻¹ • ContinuousLinearMap.id ℝ (Mat m n)).hasFDerivAt)
      refine h2.congr_fderiv ?_
      ext H i j; simp
    have hU_t : t • U ∈ fullRankSet m n := by
      have h1 : toMat (t • U) * (toMat (t • U))ᵀ = t ^ 2 • (toMat U * (toMat U)ᵀ) := by
        change (t • toMat U) * (t • toMat U)ᵀ = _
        simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      change (toMat (t • U) * (toMat (t • U))ᵀ).det ≠ 0
      rw [h1, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 ht.ne')) hU
    have hderiv_eq : polarMatDerivCLM (t • U) = t⁻¹ • polarMatDerivCLM U :=
      (hasFDerivAt_polarMat hU_t).unique (hsmul_d.congr_of_eventuallyEq hev)
    ext p q
    simp only [polarStepJacMat, polarStepJacCLM, Matrix.of_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, hderiv_eq, ContinuousLinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, mul_ite, mul_one,
      mul_zero]
    congr 1
    · rw [div_eq_mul_inv]; ring
  let D0 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := Matrix.diagonal (fun p => 1 - lam p.2)
  let B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := Matrix.of fun p q =>
    polarMatDerivCLM U (fun i j => if (i, j) = q then 1 else 0) p.1 p.2 * k p.2
  have hD0_det : D0.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => by linarith [hlam1 p.2]
  have htend : Filter.Tendsto (fun t : ℝ => (D0 - (c / t) • B).det) Filter.atTop (nhds D0.det) := by
    have hc : Filter.Tendsto (fun t : ℝ => c / t) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hmat : Filter.Tendsto (fun t : ℝ => D0 - (c / t) • B) Filter.atTop (nhds D0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => D0 - (c / t) • B) Filter.atTop
          (nhds (D0 - (0 : ℝ) • B)) := tendsto_const_nhds.sub (hc.smul_const B)
      simpa using h1
    exact (continuous_id.matrix_det.tendsto D0).comp hmat
  have hev : ∀ᶠ t : ℝ in Filter.atTop, (D0 - (c / t) • B).det ≠ 0 :=
    htend.eventually (isOpen_ne.mem_nhds hD0_det)
  obtain ⟨t, ht1, htd⟩ := (hev.and (eventually_ge_atTop (1 : ℝ))).exists
  refine ⟨t, htd, ?_⟩
  rwa [hscale t (by linarith)]

noncomputable def matVecCLE (m n : ℕ) : Mat m n ≃L[ℝ] (Fin (m * n) → ℝ) :=
  let e := finProdFinEquiv (m := m) (n := n)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun U k => U (e.symm k).1 (e.symm k).2
      invFun := fun v i j => v (e (i, j))
      left_inv := fun U => by
        funext i j
        change U (e.symm (e (i, j))).1 (e.symm (e (i, j))).2 = U i j
        rw [e.symm_apply_apply]
      right_inv := fun v => by funext k; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma measurePreserving_matVecCLE (m n : ℕ) :
    MeasurePreserving (matVecCLE m n) (volume : Measure (Mat m n))
      (volume : Measure (Fin (m * n) → ℝ)) := by
  let e := finProdFinEquiv (m := m) (n := n)
  have hm : Measurable (matVecCLE m n) := (matVecCLE m n).continuous.measurable
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : matVecCLE m n ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin m => Set.univ.pi fun j : Fin n => s (e (i, j)) := by
    ext U; simp only [Set.mem_preimage, Set.mem_univ_pi, matVecCLE,
      LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk]
    constructor
    · intro h i j
      have hi := h (e (i, j))
      change U (e.symm (e (i, j))).1 (e.symm (e (i, j))).2 ∈ s (e (i, j)) at hi
      rwa [e.symm_apply_apply] at hi
    · intro h k
      have hk := h (e.symm k).1 (e.symm k).2
      change U (e.symm k).1 (e.symm k).2 ∈ s (e (e.symm k)) at hk
      rwa [e.apply_symm_apply] at hk
  rw [hpre]
  change (Measure.pi fun _ : Fin m => (Measure.pi fun _ : Fin n => (volume : Measure ℝ)))
    (Set.univ.pi fun i : Fin m => Set.univ.pi fun j : Fin n => s (e (i, j))) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

lemma volume_fullRankSet_compl_eq_zero {m n : ℕ} (hmn : m ≤ n) :
    (volume : Measure (Mat m n)) (fullRankSet m n)ᶜ = 0 := by
  let e := finProdFinEquiv (m := m) (n := n)
  let eL := matVecCLE m n
  let Pmat : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m * n)) ℝ) :=
    Matrix.of fun i j => ∑ l : Fin n, MvPolynomial.X (e (i, l)) * MvPolynomial.X (e (j, l))
  let pdet : MvPolynomial (Fin (m * n)) ℝ := Pmat.det
  have hpdet_eval : ∀ v : Fin (m * n) → ℝ,
      MvPolynomial.eval v pdet = (toMat (eL.symm v) * (toMat (eL.symm v))ᵀ).det := fun v => by
    have hmap : Pmat.map (MvPolynomial.eval v) = toMat (eL.symm v) * (toMat (eL.symm v))ᵀ := by
      ext i j
      simp only [Matrix.map_apply, Pmat, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X,
        Matrix.mul_apply, Matrix.transpose_apply, toMat]
      rfl
    rw [show MvPolynomial.eval v pdet = (Pmat.map (MvPolynomial.eval v)).det from
      (MvPolynomial.eval v).map_det Pmat, hmap]
  have hpdet_ne : pdet ≠ 0 := by
    intro h0
    let U0 : Mat m n := fun i j => if i.val = j.val then 1 else 0
    have hgram : toMat U0 * (toMat U0)ᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, toMat, Matrix.of_apply, U0,
        Matrix.one_apply]
      rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩]
      · by_cases hij : i = j
        · subst hij; simp
        · have hvn : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [hij, Ne.symm hvn]
      · intro l _ hl
        have : i.val ≠ l.val := fun h => hl (Fin.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hval := congrArg (MvPolynomial.eval (eL U0)) h0
    rw [map_zero, hpdet_eval, ContinuousLinearEquiv.symm_apply_apply, hgram, Matrix.det_one] at hval
    exact one_ne_zero hval
  have hpre : (fullRankSet m n)ᶜ = eL ⁻¹' {v | MvPolynomial.eval v pdet = 0} := by
    ext U; simp only [Set.mem_compl_iff, fullRankSet, Set.mem_setOf_eq, not_not, Set.mem_preimage,
      hpdet_eval, ContinuousLinearEquiv.symm_apply_apply]
  have hnull : (volume : Measure (Fin (m * n) → ℝ)) {v | MvPolynomial.eval v pdet = 0} = 0 :=
    mvPolynomial_zero_set_volume_zero (m * n) pdet hpdet_ne
  rw [hpre]
  exact (measurePreserving_matVecCLE m n).quasiMeasurePreserving.preimage_null hnull

def regSetMat {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) : Set (Mat m n) :=
  {U | U ∈ fullRankSet m n ∧ (polarStepJacMat lam k c U).det ≠ 0}

private lemma isOpen_regSetMat {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ) :
    IsOpen (regSetMat (m := m) (n := n) lam k c) := by
  rw [isOpen_iff_mem_nhds]
  intro U ⟨hUf, hdet⟩
  have han := analyticOnNhd_det_polarStepJac lam k c U hUf
  exact Filter.inter_mem ((isOpen_fullRankSet m n).mem_nhds hUf)
    (han.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hdet))

private lemma volume_regSetMat_compl_eq_zero {m n : ℕ} (hmn : m ≤ n)
    (lam k : Fin n → ℝ) (c : ℝ) (hlam1 : ∀ j, lam j < 1) :
    (volume : Measure (Mat m n)) (regSetMat (m := m) (n := n) lam k c)ᶜ = 0 := by
  let eL := matVecCLE m n
  let Ω : Set (Fin (m * n) → ℝ) := eL.symm ⁻¹' fullRankSet m n
  let f : (Fin (m * n) → ℝ) → ℝ := fun v => (polarStepJacMat lam k c (eL.symm v)).det
  have hΩ_open : IsOpen Ω := (isOpen_fullRankSet m n).preimage eL.symm.continuous
  have hf_an : AnalyticOnNhd ℝ f Ω := fun v hv =>
    (analyticOnNhd_det_polarStepJac lam k c (eL.symm v) hv).comp (eL.symm.analyticAt v)
  have hcomp : ∀ v ∈ Ω, ∃ w ∈ connectedComponentIn Ω v, f w ≠ 0 := fun v hv => by
    obtain ⟨t, ht1, htd⟩ := polarStepJacMat_ray_det_ne_zero lam k c hlam1 hv
    refine ⟨t • v, ?_, ?_⟩
    · have hpath : Set.Icc (1 : ℝ) t ⊆ (fun s : ℝ => s • v) ⁻¹' Ω := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
        change (toMat (eL.symm (s • v)) * (toMat (eL.symm (s • v)))ᵀ).det ≠ 0
        have heq : toMat (eL.symm (s • v)) * (toMat (eL.symm (s • v)))ᵀ =
            s ^ 2 • (toMat (eL.symm v) * (toMat (eL.symm v))ᵀ) := by
          rw [map_smul]; change (s • toMat (eL.symm v)) * (s • toMat (eL.symm v))ᵀ = _
          simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        rw [heq, Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hs_pos.ne')) hv
      have hpre_conn : IsPreconnected ((fun s : ℝ => s • v) '' Set.Icc 1 t) :=
        isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
      have hv_mem : v ∈ (fun s : ℝ => s • v) '' Set.Icc 1 t :=
        ⟨1, ⟨le_rfl, ht1⟩, one_smul _ _⟩
      have hsub : (fun s : ℝ => s • v) '' Set.Icc 1 t ⊆ Ω := fun _ ⟨s, hs, hsx⟩ => by
        rw [← hsx]; exact hpath hs
      exact hpre_conn.subset_connectedComponentIn hv_mem hsub ⟨t, ⟨ht1, le_rfl⟩, rfl⟩
    · simpa [f, map_smul] using htd
  have hbad_vec : (volume : Measure (Fin (m * n) → ℝ)) {v ∈ Ω | f v = 0} = 0 :=
    analyticOnNhd_zero_set_volume_zero hΩ_open hf_an hcomp
  have hbad_mat : (volume : Measure (Mat m n))
      {U ∈ fullRankSet m n | (polarStepJacMat lam k c U).det = 0} = 0 := by
    have hpre : {U ∈ fullRankSet m n | (polarStepJacMat lam k c U).det = 0} =
        eL ⁻¹' {v ∈ Ω | f v = 0} := by
      ext U; simp [Ω, f]
    rw [hpre]
    exact (measurePreserving_matVecCLE m n).quasiMeasurePreserving.preimage_null hbad_vec
  have hcov : (regSetMat (m := m) (n := n) lam k c)ᶜ ⊆
      (fullRankSet m n)ᶜ ∪ {U ∈ fullRankSet m n | (polarStepJacMat lam k c U).det = 0} := by
    intro U hU
    by_cases hUf : U ∈ fullRankSet m n
    · right; refine ⟨hUf, ?_⟩; by_contra hd; exact hU ⟨hUf, hd⟩
    · left; exact hUf
  exact measure_mono_null hcov
    (measure_union_null (volume_fullRankSet_compl_eq_zero hmn) hbad_mat)

private noncomputable def polarStepJacCLE {m n : ℕ} (lam k : Fin n → ℝ) (c : ℝ)
    {U : Mat m n} (hdet : (polarStepJacMat lam k c U).det ≠ 0) :
    Mat m n ≃L[ℝ] Mat m n :=
  let L := (polarStepJacCLM lam k c U).toLinearMap
  have hinj : Function.Injective L := by
    intro x y hxy
    have hsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    let vdiff : Fin m × Fin n → ℝ := fun q => (x - y) q.1 q.2
    have hmv : (polarStepJacMat lam k c U).mulVec vdiff = 0 := by
      funext p
      change (polarStepJacMat lam k c U).mulVec (fun q => (x - y) q.1 q.2) p = 0
      rw [polarStepJacMat_mulVec]; exact congrArg (fun M => M p.1 p.2) hsub
    have hzero : vdiff = 0 := by
      calc vdiff = (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ).mulVec vdiff := (Matrix.one_mulVec _).symm
        _ = ((polarStepJacMat lam k c U)⁻¹ * polarStepJacMat lam k c U).mulVec vdiff := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
        _ = (polarStepJacMat lam k c U)⁻¹.mulVec ((polarStepJacMat lam k c U).mulVec vdiff) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    funext i j; exact sub_eq_zero.mp (congrFun hzero (i, j))
  (LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

/-- **O46-R Matrix Luzin `N⁻¹` Theorem (`quasiMeasurePreserving_polarStepMat`)**:
For all `m ≤ n`, `lam_j < 1`, and `c ∈ ℝ`, the canonical full-row-rank wide asymmetric polar
step map `polarStepMat lam k c` pulls every Lebesgue-null set back to a Lebesgue-null set! -/
theorem quasiMeasurePreserving_polarStepMat {m n : ℕ} (hmn : m ≤ n)
    (lam k : Fin n → ℝ) (c : ℝ) (hlam1 : ∀ j, lam j < 1) :
    Measure.QuasiMeasurePreserving (polarStepMat (m := m) (n := n) lam k c)
      (volume : Measure (Mat m n)) volume := by
  let G := polarStepMat (m := m) (n := n) lam k c
  let Ω := regSetMat (m := m) (n := n) lam k c
  refine ⟨measurable_polarStepMat lam k c, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_null => ?_
  rw [Measure.map_apply (measurable_polarStepMat lam k c) hN_meas]
  have hlocal : ∀ U ∈ Ω, ∃ V : Set (Mat m n), IsOpen V ∧ U ∈ V ∧ V ⊆ Ω ∧
      (volume : Measure (Mat m n)) (G ⁻¹' N ∩ V) = 0 := by
    intro U hU
    have hG_an : AnalyticAt ℝ G U := by
      refine analyticAt_pi_mk fun i => analyticAt_pi_mk fun j => ?_
      have h1 := analyticAt_entry (U₀ := U) i j
      have h2 := analyticAt_polarMat_entry hU.1 i j
      exact (analyticAt_const.mul h1).sub ((analyticAt_const.mul h2).mul analyticAt_const)
    have hstrict0 : HasStrictFDerivAt G (fderiv ℝ G U) U := by
      have hcd : ContDiffAt ℝ (1 : WithTop ℕ∞) G U := hG_an.contDiffAt
      exact hcd.hasStrictFDerivAt (by norm_num)
    have hfderiv_eq : fderiv ℝ G U = polarStepJacCLM lam k c U :=
      (hasFDerivAt_polarStepMat lam k c hU.1).fderiv
    let e := polarStepJacCLE lam k c hU.2
    have hstrict : HasStrictFDerivAt G (e : Mat m n →L[ℝ] Mat m n) U := by
      have : (e : Mat m n →L[ℝ] Mat m n) = polarStepJacCLM lam k c U := by ext H i j; rfl
      rwa [this, ← hfderiv_eq]
    let f := hstrict.toOpenPartialHomeomorph G
    let V : Set (Mat m n) := f.source ∩ Ω
    have hV_open : IsOpen V := f.open_source.inter (isOpen_regSetMat lam k c)
    have hU_V : U ∈ V := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hU⟩
    let W : Set (Mat m n) := f.target ∩ f.symm ⁻¹' V
    have hdiff_symm : DifferentiableOn ℝ f.symm W := by
      intro Y hY
      have hX_Ω : f.symm Y ∈ Ω := hY.2.2
      let eX := polarStepJacCLE lam k c hX_Ω.2
      have hGX : HasFDerivAt G (eX : Mat m n →L[ℝ] Mat m n) (f.symm Y) := by
        have : (eX : Mat m n →L[ℝ] Mat m n) = polarStepJacCLM lam k c (f.symm Y) := by ext H i j; rfl
        rw [this]; exact hasFDerivAt_polarStepMat lam k c hX_Ω.1
      have hcont_at : ContinuousAt f.symm Y :=
        f.continuousOn_symm.continuousAt (f.open_target.mem_nhds hY.1)
      have hright : ∀ᶠ Z in 𝓝 Y, G (f.symm Z) = Z := by
        filter_upwards [f.open_target.mem_nhds hY.1] with Z hZ
        exact f.right_inv hZ
      exact (HasFDerivAt.of_local_left_inverse hcont_at hGX hright).differentiableAt.differentiableWithinAt
    have hsub : G ⁻¹' N ∩ V ⊆ f.symm '' (N ∩ W) := by
      intro X ⟨hXN, hXV⟩
      have hGX_tgt : G X ∈ f.target := f.map_source hXV.1
      have hsymm_eq : f.symm (G X) = X := f.left_inv hXV.1
      refine ⟨G X, ⟨hXN, hGX_tgt, ?_⟩, hsymm_eq⟩
      change f.symm (G X) ∈ V; rwa [hsymm_eq]
    have hNW_null : (volume : Measure (Mat m n)) (N ∩ W) = 0 :=
      measure_mono_null Set.inter_subset_left hN_null
    -- Apply `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` via `matVecCLE`
    let eL := matVecCLE m n
    let g_vec : (Fin (m * n) → ℝ) → (Fin (m * n) → ℝ) := fun v => eL (f.symm (eL.symm v))
    have hdiff_vec : DifferentiableOn ℝ g_vec (eL.symm ⁻¹' (N ∩ W)) := by
      intro v hv
      have hd := (hdiff_symm.mono Set.inter_subset_right) (eL.symm v) hv
      exact (eL.differentiableAt.comp_differentiableWithinAt _
        (hd.comp v eL.symm.differentiableWithinAt (fun _ hw => hw)))
    have hNW_vec : (volume : Measure (Fin (m * n) → ℝ)) (eL.symm ⁻¹' (N ∩ W)) = 0 := by
      have hmp := measurePreserving_matVecCLE m n
      rw [← hmp.map_eq, Measure.map_apply_of_aemeasurable hmp.measurable.aemeasurable
        (by
          have hW_meas : MeasurableSet W :=
            (f.continuousOn_symm.isOpen_inter_preimage f.open_target hV_open).measurableSet
          exact eL.symm.continuous.measurable (hN_meas.inter hW_meas))]
      have heq_pre : eL ⁻¹' (eL.symm ⁻¹' (N ∩ W)) = N ∩ W := by ext X; simp
      rwa [heq_pre]
    have himg_vec : (volume : Measure (Fin (m * n) → ℝ)) (g_vec '' (eL.symm ⁻¹' (N ∩ W))) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_vec hNW_vec
    have himg_null : (volume : Measure (Mat m n)) (f.symm '' (N ∩ W)) = 0 := by
      have hpre : f.symm '' (N ∩ W) = eL ⁻¹' (g_vec '' (eL.symm ⁻¹' (N ∩ W))) := by
        ext X; constructor
        · rintro ⟨Y, hY, rfl⟩
          exact ⟨eL Y, by simpa using hY, by simp [g_vec]⟩
        · rintro ⟨v, hv, hfv⟩
          refine ⟨eL.symm v, hv, ?_⟩
          have h := congrArg eL.symm hfv
          simpa [g_vec] using h
      rw [hpre]
      exact (measurePreserving_matVecCLE m n).quasiMeasurePreserving.preimage_null himg_vec
    exact ⟨V, hV_open, hU_V, Set.inter_subset_right, measure_mono_null hsub himg_null⟩
  choose V hV_open hU_V hV_sub hV_null using fun (U : Ω) => hlocal U.1 U.2
  have hcov_Ω : Ω ⊆ ⋃ U : Ω, V U := fun X hX => Set.mem_iUnion.mpr ⟨⟨X, hX⟩, hU_V ⟨X, hX⟩⟩
  obtain ⟨S, hS_cnt, hS_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hreg_null : (volume : Measure (Mat m n)) (G ⁻¹' N ∩ Ω) = 0 := by
    have hsub : G ⁻¹' N ∩ Ω ⊆ ⋃ U ∈ S, (G ⁻¹' N ∩ V U) := by
      intro X ⟨hXN, hXΩ⟩
      have h1 : X ∈ ⋃ U : Ω, V U := hcov_Ω hXΩ
      rw [← hS_eq] at h1
      obtain ⟨U, hUS, hXU⟩ := Set.mem_iUnion₂.mp h1
      exact Set.mem_iUnion₂.mpr ⟨U, hUS, hXN, hXU⟩
    haveI : Countable S := hS_cnt.to_subtype
    refine measure_mono_null hsub ?_
    rw [show (⋃ U ∈ S, (G ⁻¹' N ∩ V U)) = ⋃ U : S, (G ⁻¹' N ∩ V U.1) by ext X; simp]
    exact measure_iUnion_null fun U => hV_null U.1
  have hsplit : G ⁻¹' N ⊆ (G ⁻¹' N ∩ Ω) ∪ Ωᶜ := by
    intro X hX; by_cases hΩ : X ∈ Ω
    · exact Or.inl ⟨hX, hΩ⟩
    · exact Or.inr hΩ
  exact measure_mono_null hsplit
    (measure_union_null hreg_null (volume_regSetMat_compl_eq_zero hmn lam k c hlam1))

end TheoryLab.NNSubRiemannian.O46WidePolarMatrixAe

