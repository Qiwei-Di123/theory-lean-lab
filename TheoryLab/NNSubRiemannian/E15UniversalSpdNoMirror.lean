import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C06MirrorHessian
import TheoryLab.NNSubRiemannian.E05DeepLinear
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.E12FactorizationMirrorTrichotomy
import TheoryLab.NNSubRiemannian.E13DeepBuresCodazzi
import TheoryLab.NNSubRiemannian.E14DeepSymRootAndScalar

/-!
# E15: Universal All-Depth `L ≥ 2`, All-Dimension `SPD(n)` (`n ≥ 2`) No-Mirror-Descent Theorem

Upgrades `E14`'s diagonal `SPD(2)` result to **every point of `SPD(2)`** and **every finite matrix
dimension `n ≥ 2`** (with **no `n × n` IFT** needed!):

1. **Exact `O(2)`-Equivariance & Full-Cone Regularity on `SPD(2)`**:
   - `conjSym2CLM Q` acts by `M ↦ Q M Qᵀ` in orthonormal `sym2Mat` coordinates, preserving
     `inner`, `isSPD2`, `sym2PowMap m`, and `deepSymRoot m`.
   - `deepBalancedK_conj_orth` & `deepBalancedG_conj_orth`: exact conjugation laws
     `K(Q P Qᵀ) = R_Q K(P) R_Qᵀ` and `g(Q P Qᵀ) = R_Q g(P) R_Qᵀ` for all `Q ∈ O(2)` and `P ∈ SPD(2)`.
   - `deepBalancedK_regular_on_spd2`: local differentiability and two-sided invertibility at
     **every** `z ∈ SPD(2)` (not just diagonal!).
2. **Complete `SPD(2)` Codazzi Dichotomy (`iff`!) & Nowhere-Mirror-Descent**:
   - `inner_fderiv_gradient_comp_affine`: universal Riesz-duality Hessian pullback under any affine
     map `x ↦ T x + c` with adjoint `adjT`.
   - `deep_spd2_codazzi_flat_iff_scalar`: for every `L = m + 1 ≥ 2` and every `z ∈ SPD(2)`,
     `(∀ a b c : Fin 3, ∂_c g_{ab}(z) = ∂_b g_{ac}(z)) ↔ ∃ c > 0, sym2Mat z = c • 1`.
   - `deep_spd2_all_nonscalar_no_local_hessian`: no non-scalar `P ∈ SPD(2)` admits a local `C³`
     mirror-descent potential.
   - `deep_spd2_nowhere_hessian_potential`: for every `L ≥ 2` and **every** non-empty open set
     `U ⊆ SPD(2)` (even around a scalar matrix `c I₂`!), no `C³` potential satisfies `g = ∇² ψ` on `U`.
   - `deep_spd2_all_nonscalar_horizProj_ne_zero`: `C06` horizontal non-integrability at every
     non-scalar `P ∈ SPD(2)`.
3. **Arbitrary-Dimension `SPD(n)` (`n ≥ 2`) No-Mirror-Descent (Zero `n × n` IFT!)**:
   - Orthonormal Frobenius coordinate space `SymCoord n = EuclideanSpace ℝ (UpperIdx n)` with
     `symMatOfCoord` / `coordOfSymMat`, `frobInnerN`, `IsSymPDN`, and `deepSymNTKN` (proved equal
     to `E05.deepNTK2 ![S, ..., S]` for all `n, m`).
   - Exact block-diagonal NTK splitting along any `O(n)`-conjugated `2 × 2` spectral slice
     `φ(z) = Q block(sym2Mat z, d_tail) Qᵀ`.
   - `deep_spdn_no_hessian_potential_on_open`: for **every** `n ≥ 2`, **every** `L = m + 1 ≥ 2`,
     and **every** non-empty open set `U ⊆ SymCoord n` containing at least one SPD matrix, NO `C³`
     potential `ψ` satisfies the inverse-NTK Hessian equation
     `deepSymNTKN m S (D(∇ψ)(p) U) V = ⟪U, V⟫` on `U`!
   - `deep_spdn_l1_hessian_nonvacuity`: at `L = 1` (`m = 0`), `ψ(p) = ½ ‖p‖²` satisfies that exact
     equation globally for ALL `n` and ALL `p`, proving the `L ≥ 2` theorem is genuinely non-vacuous
     and sharply separates `L = 1` from `L ≥ 2`!
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 0. Shared Affine Hessian Pullback Lemma & `n × n` Frobenius Helpers -/

/-- Universal Frobenius inner product `⟨A, B⟩_F = Tr(Aᵀ B)` in any finite dimension `n`. -/
def frobInnerN {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Strict real symmetric positive-definite predicate in any finite dimension `n`. -/
def IsSymPDN {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Aᵀ = A ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (A.mulVec v)

private lemma e15_conj_orth_pow {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (k : ℕ) :
    (Q * A * Qᵀ) ^ k = Q * A ^ k * Qᵀ := by
  induction k with
  | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact hQ1.symm
  | succ k ih =>
      calc (Q * A * Qᵀ) ^ (k + 1)
          = (Q * A * Qᵀ) ^ k * (Q * A * Qᵀ) := pow_succ _ k
        _ = (Q * A ^ k * Qᵀ) * (Q * A * Qᵀ) := by rw [ih]
        _ = Q * (A ^ k * ((Qᵀ * Q) * A)) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (A ^ k * A) * Qᵀ := by rw [hQ2, Matrix.one_mul]
        _ = Q * A ^ (k + 1) * Qᵀ := by rw [← pow_succ]

private lemma e15_diagonal_pow {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    (Matrix.diagonal d) ^ k = Matrix.diagonal (fun i => d i ^ k) := by
  induction k with
  | zero =>
      ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      congr 1

private lemma frobInnerN_conj_orth {n : ℕ} {Q A B : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) :
    frobInnerN (Q * A * Qᵀ) (Q * B * Qᵀ) = frobInnerN A B := by
  unfold frobInnerN
  have ht : (Q * A * Qᵀ)ᵀ = Q * Aᵀ * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [ht]
  have hmid : (Q * Aᵀ * Qᵀ) * (Q * B * Qᵀ) = Q * (Aᵀ * B) * Qᵀ := by
    calc (Q * Aᵀ * Qᵀ) * (Q * B * Qᵀ)
        = Q * (Aᵀ * ((Qᵀ * Q) * B)) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Aᵀ * B) * Qᵀ := by rw [hQ2, Matrix.one_mul]
  rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]

private lemma isSymPDN_conj_orth {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hA : IsSymPDN A) : IsSymPDN (Q * A * Qᵀ) := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.1, Matrix.mul_assoc]
  · set u : Fin n → ℝ := Qᵀ.mulVec v
    have hu_ne : u ≠ 0 := by
      intro h0; apply hv
      calc v = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (Q * Qᵀ).mulVec v := by rw [hQ1]
        _ = Q.mulVec u := (Matrix.mulVec_mulVec v Q Qᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hq : dotProduct v ((Q * A * Qᵀ).mulVec v) = dotProduct u (A.mulVec u) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hvu : Matrix.vecMul v Q = u := by
        ext i; simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvu]
    rw [hq]; exact hA.2 u hu_ne

private lemma isSymPDN_spectral_pos {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hA : IsSymPDN A) (hQ2 : Qᵀ * Q = 1) (hspec : A = Q * Matrix.diagonal d * Qᵀ) (i : Fin n) :
    0 < d i := by
  set v : Fin n → ℝ := fun j => Q j i
  have hv_norm : dotProduct v v = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hQ2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
  have hv_ne : v ≠ 0 := fun h => by rw [h, dotProduct_zero] at hv_norm; norm_num at hv_norm
  have heig : A.mulVec v = d i • v := by
    have hmul : A * Q = Q * Matrix.diagonal d := by
      calc A * Q = (Q * Matrix.diagonal d * Qᵀ) * Q := by rw [hspec]
        _ = Q * Matrix.diagonal d * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = Q * Matrix.diagonal d := by rw [hQ2, Matrix.mul_one]
    ext j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hmul
    simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, v, mul_comm] using h
  have h := hA.2 v hv_ne
  rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h
  exact h

/-- Universal Hessian pullback identity under any affine map `x ↦ T x + c` with adjoint `adjT`:
`⟪v, D(∇(f ∘ φ))(z)[u]⟫ = ⟪T v, D(∇f)(φ z)[T u]⟫`. -/
lemma inner_fderiv_gradient_comp_affine
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {T : E →L[ℝ] F} {adjT : F →L[ℝ] E} (hadj : ∀ x y, inner ℝ (adjT x) y = inner ℝ x (T y))
    (c : F) {f : F → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f (T z + c)) (u v : E) :
    inner ℝ v (fderiv ℝ (gradient (fun x => f (T x + c))) z u) =
      inner ℝ (T v) (fderiv ℝ (gradient f) (T z + c) (T u)) := by
  have haff_cont : Continuous (fun x : E => T x + c) := T.continuous.add continuous_const
  have hfd_ev : ∀ᶠ y in nhds (T z + c), DifferentiableAt ℝ f y :=
    hf.eventually (by norm_num) |>.mono fun y hy => hy.differentiableAt (by norm_num)
  have hgrad_ev :
      gradient (fun x : E => f (T x + c)) =ᶠ[nhds z] fun x => adjT (gradient f (T x + c)) := by
    filter_upwards [haff_cont.continuousAt.eventually hfd_ev] with x hfx
    have hcomp : HasFDerivAt (fun t : E => f (T t + c)) ((fderiv ℝ f (T x + c)).comp T) x :=
      hfx.hasFDerivAt.comp x (T.hasFDerivAt.add_const c)
    have hgr : HasGradientAt (fun t : E => f (T t + c)) (adjT (gradient f (T x + c))) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hcomp.congr_fderiv ?_
      ext w
      change fderiv ℝ f (T x + c) (T w) = inner ℝ (adjT (gradient f (T x + c))) w
      have hgrf := hasGradientAt_iff_hasFDerivAt.mp hfx.hasGradientAt
      rw [hadj, hgrf.fderiv]; rfl
    exact hgr.gradient
  have hgrad_diff : DifferentiableAt ℝ (gradient f) (T z + c) := by
    have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ f) (T z + c) :=
      hf.fderiv_right (m := 1) (by norm_num)
    let R := (InnerProductSpace.toDual ℝ F).symm.toLinearIsometry.toContinuousLinearMap
    exact R.differentiableAt.comp (T z + c) (hfd_cd.differentiableAt (by norm_num))
  have hinner_grad :
      HasFDerivAt (fun x : E => gradient f (T x + c))
        ((fderiv ℝ (gradient f) (T z + c)).comp T) z := by
    change HasFDerivAt (gradient f ∘ fun x : E => T x + c)
      ((fderiv ℝ (gradient f) (T z + c)).comp T) z
    exact hgrad_diff.hasFDerivAt.comp z (T.hasFDerivAt.add_const c)
  have hcomp_grad :
      HasFDerivAt (fun x : E => adjT (gradient f (T x + c)))
        (adjT.comp ((fderiv ℝ (gradient f) (T z + c)).comp T)) z :=
    adjT.hasFDerivAt.comp z hinner_grad
  rw [hgrad_ev.fderiv_eq, hcomp_grad.fderiv]
  change inner ℝ v (adjT (fderiv ℝ (gradient f) (T z + c) (T u))) = _
  rw [real_inner_comm, hadj, real_inner_comm]

/-! ### 1. Exact `O(2)`-Equivariance & Full-Cone Regularity of `(deepBalancedK m, deepBalancedG m)` -/

/-- Orthogonal conjugation linear map `M ↦ Q M Qᵀ` in orthonormal `sym2Mat` coordinates. -/
noncomputable def conjSym2CLM (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => sym2ToVec (Q * sym2Mat z * Qᵀ)
      map_add' := fun u v => by
        have hadd : sym2Mat (u + v) = sym2Mat u + sym2Mat v := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, add_div]
        rw [hadd, Matrix.mul_add, Matrix.add_mul]
        ext i; fin_cases i
        · simp [sym2ToVec, PiLp.add_apply]
        · simp [sym2ToVec, PiLp.add_apply]
        · simp [sym2ToVec, PiLp.add_apply]; ring
      map_smul' := fun (c : ℝ) u => by
        have hsm : sym2Mat (c • u) = c • sym2Mat u := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, mul_div_assoc]
        rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
        ext i; fin_cases i
        · simp [sym2ToVec, PiLp.smul_apply, smul_eq_mul]
        · simp [sym2ToVec, PiLp.smul_apply, smul_eq_mul]
        · simp [sym2ToVec, PiLp.smul_apply, smul_eq_mul]; ring }

lemma sym2Mat_conjSym2CLM (Q : Matrix (Fin 2) (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat (conjSym2CLM Q z) = Q * sym2Mat z * Qᵀ := by
  apply sym2Mat_sym2ToVec
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, sym2Mat_transpose, Matrix.mul_assoc]

lemma conjSym2CLM_adjoint {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (conjSym2CLM Qᵀ u) v = inner ℝ u (conjSym2CLM Q v) := by
  rw [← sym2Mat_frobInner, ← sym2Mat_frobInner,
    sym2Mat_conjSym2CLM, sym2Mat_conjSym2CLM, Matrix.transpose_transpose]
  change frobInnerN (Qᵀ * sym2Mat u * Q) (sym2Mat v) =
    frobInnerN (sym2Mat u) (Q * sym2Mat v * Qᵀ)
  have h := frobInnerN_conj_orth (A := Qᵀ * sym2Mat u * Q) (B := sym2Mat v) hQ2
  have hsimp : Q * (Qᵀ * sym2Mat u * Q) * Qᵀ = sym2Mat u := by
    calc Q * (Qᵀ * sym2Mat u * Q) * Qᵀ
        = (Q * Qᵀ) * sym2Mat u * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = sym2Mat u := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp] at h
  exact h.symm

lemma conjSym2CLM_inner {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (conjSym2CLM Q u) (conjSym2CLM Q v) = inner ℝ u v := by
  rw [← sym2Mat_frobInner, ← sym2Mat_frobInner, sym2Mat_conjSym2CLM, sym2Mat_conjSym2CLM]
  exact frobInnerN_conj_orth hQ2

lemma conjSym2CLM_comp_transpose {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ1 : Q * Qᵀ = 1)
    (z : EuclideanSpace ℝ (Fin 3)) :
    conjSym2CLM Q (conjSym2CLM Qᵀ z) = z := by
  have h : sym2Mat (conjSym2CLM Q (conjSym2CLM Qᵀ z)) = sym2Mat z := by
    rw [sym2Mat_conjSym2CLM, sym2Mat_conjSym2CLM, Matrix.transpose_transpose]
    calc Q * (Qᵀ * sym2Mat z * Q) * Qᵀ
        = (Q * Qᵀ) * sym2Mat z * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = sym2Mat z := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec h

lemma conjSym2CLM_transpose_comp {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ2 : Qᵀ * Q = 1)
    (z : EuclideanSpace ℝ (Fin 3)) :
    conjSym2CLM Qᵀ (conjSym2CLM Q z) = z := by
  have hQ1' : Qᵀ * Qᵀᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hQ2
  simpa only [Matrix.transpose_transpose] using conjSym2CLM_comp_transpose hQ1' z

lemma isSPD2_iff_isSymPDN (z : EuclideanSpace ℝ (Fin 3)) :
    isSPD2 z ↔ IsSymPDN (sym2Mat z) := by
  constructor
  · intro hz
    refine ⟨sym2Mat_transpose z, fun v hv => ?_⟩
    rcases hz with ⟨h0, _, hΔ⟩
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hquad :
        2 * z 0 * dotProduct v ((sym2Mat z).mulVec v) =
          (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 + (2 * z 0 * z 1 - z 2 ^ 2) * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, sym2Mat, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 =
          Real.sqrt 2 ^ 2 * z 0 ^ 2 * v 0 ^ 2 + 2 * Real.sqrt 2 * z 0 * z 2 * v 0 * v 1 +
            z 2 ^ 2 * v 1 ^ 2 by ring, hs2]
      field_simp [hs0]
      ring_nf
      rw [hs2]
      ring
    have hpos : 0 < (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 +
        (2 * z 0 * z 1 - z 2 ^ 2) * v 1 ^ 2 := by
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0' => hv (by ext i; fin_cases i <;> assumption)
        have ht : Real.sqrt 2 * z 0 * v 0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hs0 (ne_of_gt h0)) hv0
        rw [hv1]
        simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_pos_of_ne_zero ht
      · linarith [mul_pos hΔ (sq_pos_of_ne_zero hv1),
          sq_nonneg (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1)]
    rw [← hquad] at hpos
    exact pos_of_mul_pos_right hpos (by linarith)
  · intro hpd
    simpa only [sym2ToVec_sym2Mat] using isSPD2_of_pos_def hpd.1 hpd.2

lemma isSPD2_conjSym2CLM {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ1 : Q * Qᵀ = 1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    isSPD2 (conjSym2CLM Q z) := by
  rw [isSPD2_iff_isSymPDN, sym2Mat_conjSym2CLM]
  exact isSymPDN_conj_orth hQ1 ((isSPD2_iff_isSymPDN z).mp hz)

/-- Orthogonal matrix representing `conjSym2CLM Q` in the standard basis `stdE` of `ℝ³`. -/
noncomputable def orthRep2 (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s => inner ℝ (stdE r) (conjSym2CLM Q (stdE s))

private lemma conjSym2CLM_eq_mulVec (Q : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    conjSym2CLM Q u = WithLp.toLp 2 ((orthRep2 Q).mulVec u) := by
  have hu : u = ∑ s : Fin 3, u s • stdE s := by
    ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
  ext r
  conv_lhs => rw [hu, Fin.sum_univ_three]
  simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
    inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private lemma orthRep2_transpose {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    (orthRep2 Q)ᵀ = orthRep2 Qᵀ := by
  ext r s
  simp only [orthRep2, Matrix.transpose_apply, Matrix.of_apply]
  rw [show inner ℝ (stdE r) (conjSym2CLM Qᵀ (stdE s)) =
        inner ℝ (conjSym2CLM Qᵀ (stdE s)) (stdE r) from real_inner_comm _ _,
      conjSym2CLM_adjoint hQ1 hQ2]

private lemma orthRep2_orth {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    orthRep2 Q * (orthRep2 Q)ᵀ = 1 ∧ (orthRep2 Q)ᵀ * orthRep2 Q = 1 := by
  rw [orthRep2_transpose hQ1 hQ2]
  constructor
  · ext r s
    have h := conjSym2CLM_comp_transpose hQ1 (stdE s)
    rw [conjSym2CLM_eq_mulVec, conjSym2CLM_eq_mulVec] at h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v r) h
    have hmv : ((orthRep2 Q).mulVec ((orthRep2 Qᵀ).mulVec (stdE s))) r =
        (orthRep2 Q * orthRep2 Qᵀ) r s := by
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, stdE]
    dsimp only at hi
    rw [hmv] at hi
    simpa [stdE, Matrix.one_apply] using hi
  · ext r s
    have h := conjSym2CLM_transpose_comp hQ2 (stdE s)
    rw [conjSym2CLM_eq_mulVec, conjSym2CLM_eq_mulVec] at h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v r) h
    have hmv : ((orthRep2 Qᵀ).mulVec ((orthRep2 Q).mulVec (stdE s))) r =
        (orthRep2 Qᵀ * orthRep2 Q) r s := by
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, stdE]
    dsimp only at hi
    rw [hmv] at hi
    simpa [stdE, Matrix.one_apply] using hi

/-- Exact `O(2)` equivariance of `deepBalancedK m` on all of `SPD(2)`. -/
theorem deepBalancedK_conj_orth (m : ℕ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    deepBalancedK m (conjSym2CLM Q z) =
      orthRep2 Q * deepBalancedK m z * (orthRep2 Q)ᵀ := by
  rcases exists_unique_spd_sym2PowMap m hz with ⟨w, ⟨hw_spd, hw_map⟩, _⟩
  set S : Matrix (Fin 2) (Fin 2) ℝ := sym2Mat w
  have hS_sym : Sᵀ = S := sym2Mat_transpose w
  have hS_pow : S ^ (m + 1) = sym2Mat z := by
    rw [← sym2Mat_sym2PowMap m w, hw_map]
  have hS'_sym : (Q * S * Qᵀ)ᵀ = Q * S * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_sym, Matrix.mul_assoc]
  have hS'_pow : (Q * S * Qᵀ) ^ (m + 1) = sym2Mat (conjSym2CLM Q z) := by
    rw [e15_conj_orth_pow hQ1 hQ2, hS_pow, sym2Mat_conjSym2CLM]
  ext r s
  have h1 := deepBalancedK_eq_deepSymNTK m (Q * S * Qᵀ) (conjSym2CLM Q z)
    hS'_sym hS'_pow (stdE r) (stdE s)
  have hdot1 : dotProduct (stdE r) ((deepBalancedK m (conjSym2CLM Q z)).mulVec (stdE s)) =
      deepBalancedK m (conjSym2CLM Q z) r s := by simp [dotProduct, Matrix.mulVec, stdE]
  rw [hdot1] at h1
  have hR_t : (orthRep2 Q)ᵀ = orthRep2 Qᵀ := orthRep2_transpose hQ1 hQ2
  have h2 := deepBalancedK_eq_deepSymNTK m S z hS_sym hS_pow
    (conjSym2CLM Qᵀ (stdE r)) (conjSym2CLM Qᵀ (stdE s))
  have hntk_eq :
      deepSymNTK m (Q * S * Qᵀ) (sym2Mat (stdE r)) (sym2Mat (stdE s)) =
      deepSymNTK m S (sym2Mat (conjSym2CLM Qᵀ (stdE r))) (sym2Mat (conjSym2CLM Qᵀ (stdE s))) := by
    have hinv := deepSymNTK_conj_orth m hQ2 S
      (sym2Mat (conjSym2CLM Qᵀ (stdE r))) (sym2Mat (conjSym2CLM Qᵀ (stdE s)))
    have hconj_id : ∀ u : EuclideanSpace ℝ (Fin 3),
        Q * sym2Mat (conjSym2CLM Qᵀ u) * Qᵀ = sym2Mat u := fun u => by
      rw [← sym2Mat_conjSym2CLM, conjSym2CLM_comp_transpose hQ1]
    rw [hconj_id, hconj_id] at hinv
    exact hinv
  rw [h1, hntk_eq, ← h2]
  rw [conjSym2CLM_eq_mulVec, conjSym2CLM_eq_mulVec]
  change dotProduct ((orthRep2 Qᵀ).mulVec (stdE r))
      ((deepBalancedK m z).mulVec ((orthRep2 Qᵀ).mulVec (stdE s))) = _
  rw [Matrix.dotProduct_mulVec, ← hR_t]
  have hvm : Matrix.vecMul ((orthRep2 Q)ᵀ.mulVec (stdE r).ofLp) (deepBalancedK m z) =
      Matrix.vecMul (stdE r).ofLp (orthRep2 Q * deepBalancedK m z) := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, stdE]
  rw [hvm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp [dotProduct, Matrix.mulVec, stdE]

/-- Exact `O(2)` equivariance of `deepBalancedG m` on all of `SPD(2)`. -/
theorem deepBalancedG_conj_orth (m : ℕ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z)
    (hKg : deepBalancedK m z * deepBalancedG m z = 1)
    (hgK' : deepBalancedG m (conjSym2CLM Q z) * deepBalancedK m (conjSym2CLM Q z) = 1) :
    deepBalancedG m (conjSym2CLM Q z) =
      orthRep2 Q * deepBalancedG m z * (orthRep2 Q)ᵀ := by
  rcases orthRep2_orth hQ1 hQ2 with ⟨hR1, hR2⟩
  have hK' := deepBalancedK_conj_orth m hQ1 hQ2 hz
  have hprod :
      deepBalancedK m (conjSym2CLM Q z) * (orthRep2 Q * deepBalancedG m z * (orthRep2 Q)ᵀ) = 1 := by
    rw [hK']
    calc (orthRep2 Q * deepBalancedK m z * (orthRep2 Q)ᵀ) *
            (orthRep2 Q * deepBalancedG m z * (orthRep2 Q)ᵀ)
        = orthRep2 Q * (deepBalancedK m z * (((orthRep2 Q)ᵀ * orthRep2 Q) * deepBalancedG m z)) *
            (orthRep2 Q)ᵀ := by simp only [Matrix.mul_assoc]
      _ = orthRep2 Q * (deepBalancedK m z * deepBalancedG m z) * (orthRep2 Q)ᵀ := by
            rw [hR2, Matrix.one_mul]
      _ = orthRep2 Q * (orthRep2 Q)ᵀ := by rw [hKg, Matrix.mul_one]
      _ = 1 := hR1
  calc deepBalancedG m (conjSym2CLM Q z)
      = deepBalancedG m (conjSym2CLM Q z) * 1 := (Matrix.mul_one _).symm
    _ = deepBalancedG m (conjSym2CLM Q z) *
          (deepBalancedK m (conjSym2CLM Q z) *
            (orthRep2 Q * deepBalancedG m z * (orthRep2 Q)ᵀ)) := by rw [hprod]
    _ = (deepBalancedG m (conjSym2CLM Q z) * deepBalancedK m (conjSym2CLM Q z)) *
          (orthRep2 Q * deepBalancedG m z * (orthRep2 Q)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = orthRep2 Q * deepBalancedG m z * (orthRep2 Q)ᵀ := by rw [hgK', Matrix.one_mul]

/-- Spectral diagonalization of every `z ∈ SPD(2)` into `(g^L, h^L, 0)` with `g, h > 0`. -/
lemma spd2_spectral_root_decomp (m : ℕ) {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (g h : ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ 0 < g ∧ 0 < h ∧
      z = conjSym2CLM Q (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) ∧
      ((g = h) ↔ ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hpd := (isSPD2_iff_isSymPDN z).mp hz
  rcases real_symm_spectral hpd.1 with ⟨Q, d, hQ1, hQ2, hspec⟩
  have hd0 : 0 < d 0 := isSymPDN_spectral_pos hpd hQ2 hspec 0
  have hd1 : 0 < d 1 := isSymPDN_spectral_pos hpd hQ2 hspec 1
  have hL0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set g : ℝ := (d 0) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  set h : ℝ := (d 1) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hg : 0 < g := Real.rpow_pos_of_pos hd0 _
  have hh : 0 < h := Real.rpow_pos_of_pos hd1 _
  have hg_pow : g ^ (m + 1) = d 0 := by
    calc g ^ (m + 1)
        = (d 0 ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^ ((m + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = d 0 ^ ((((m + 1 : ℕ) : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul (le_of_lt hd0) _ _).symm
      _ = d 0 := by rw [inv_mul_cancel₀ hL0, Real.rpow_one]
  have hh_pow : h ^ (m + 1) = d 1 := by
    calc h ^ (m + 1)
        = (d 1 ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^ ((m + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = d 1 ^ ((((m + 1 : ℕ) : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul (le_of_lt hd1) _ _).symm
      _ = d 1 := by rw [inv_mul_cancel₀ hL0, Real.rpow_one]
  have hz_eq : z = conjSym2CLM Q (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) := by
    have hm : sym2Mat z = Q * sym2Mat (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) * Qᵀ := by
      have hd_mat : sym2Mat (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) = Matrix.diagonal d := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, hg_pow, hh_pow]
      rw [hd_mat]; exact hspec
    rw [← sym2Mat_conjSym2CLM] at hm
    simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
  refine ⟨Q, g, h, hQ1, hQ2, hg, hh, hz_eq, ?_⟩
  constructor
  · intro hgh
    refine ⟨d 0, hd0, ?_⟩
    have hd_eq : Matrix.diagonal d = d 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [← hg_pow, ← hh_pow, hgh]
    rw [hspec, hd_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  · rintro ⟨c, _, hc⟩
    have hpow_eq : g ^ (m + 1) = h ^ (m + 1) := by
      have hd_eq : Matrix.diagonal d = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc Matrix.diagonal d
            = (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
          _ = Qᵀ * (Q * Matrix.diagonal d * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * (c • 1) * Q := by rw [← hspec, hc]
          _ = c • (Qᵀ * Q) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = c • 1 := by rw [hQ2]
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hd_eq
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hd_eq
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h0 h1
      rw [hg_pow, hh_pow, h0, h1]
    rcases lt_trichotomy g h with hlt | heq | hgt
    · exact (ne_of_lt (pow_lt_pow_left₀ hlt (le_of_lt hg) (Nat.succ_ne_zero m)) hpow_eq).elim
    · exact heq
    · exact (ne_of_gt (pow_lt_pow_left₀ hgt (le_of_lt hh) (Nat.succ_ne_zero m)) hpow_eq).elim

private lemma e15_adj3_mul_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : adj3 M * M = det3 M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adj3, det3] <;> ring

private lemma e15_mul_adj3_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : M * adj3 M = det3 M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adj3, det3] <;> ring

private lemma e15_inv3_mul_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : det3 M ≠ 0) :
    inv3 M * M = 1 := by
  unfold inv3
  rw [Matrix.smul_mul, e15_adj3_mul_eq, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma e15_mul_inv3_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : det3 M ≠ 0) :
    M * inv3 M = 1 := by
  unfold inv3
  rw [Matrix.mul_smul, e15_mul_adj3_eq, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma e15_det3_ne_zero_of_inv3_mul {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h : inv3 M * M = 1) : det3 M ≠ 0 := by
  intro hd0
  have h10 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    rw [← h, inv3, hd0, inv_zero, zero_smul, Matrix.zero_mul]
  have h00 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 0) h10
  norm_num at h00

private lemma e15_det3_eq_det (M : Matrix (Fin 3) (Fin 3) ℝ) : det3 M = M.det := by
  rw [Matrix.det_fin_three]; unfold det3; ring

private lemma e15_deepBalancedK_symm (m : ℕ) (z : EuclideanSpace ℝ (Fin 3)) :
    (deepBalancedK m z)ᵀ = deepBalancedK m z := by
  ext r s
  change deepSymNTK m (sym2Mat (deepSymRoot m z)) (sym2Mat (stdE s)) (sym2Mat (stdE r)) =
    deepSymNTK m (sym2Mat (deepSymRoot m z)) (sym2Mat (stdE r)) (sym2Mat (stdE s))
  unfold deepSymNTK
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold frobInner
  set S2 := sym2Mat (deepSymRoot m z) * sym2Mat (deepSymRoot m z)
  have hS2t : S2ᵀ = S2 := by simp only [S2, Matrix.transpose_mul, sym2Mat_transpose]
  calc ((sym2Mat (stdE s))ᵀ * (S2 ^ (m - k.val) * sym2Mat (stdE r) * S2 ^ k.val)).trace
      = (((sym2Mat (stdE s))ᵀ * (S2 ^ (m - k.val) * sym2Mat (stdE r) * S2 ^ k.val))ᵀ).trace :=
          (Matrix.trace_transpose _).symm
    _ = (S2 ^ k.val * (sym2Mat (stdE r) * S2 ^ (m - k.val) * sym2Mat (stdE s))).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_pow,
            hS2t, sym2Mat_transpose, Matrix.mul_assoc]
    _ = ((sym2Mat (stdE r) * S2 ^ (m - k.val) * sym2Mat (stdE s)) * S2 ^ k.val).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((sym2Mat (stdE r))ᵀ * (S2 ^ (m - k.val) * sym2Mat (stdE s) * S2 ^ k.val)).trace := by
          rw [sym2Mat_transpose]; simp only [Matrix.mul_assoc]

private lemma e15_deepBalancedG_symm (m : ℕ) (z : EuclideanSpace ℝ (Fin 3))
    (hgK : deepBalancedG m z * deepBalancedK m z = 1) :
    (deepBalancedG m z)ᵀ = deepBalancedG m z := by
  have hKg : deepBalancedK m z * deepBalancedG m z = 1 :=
    e15_mul_inv3_eq_one (e15_det3_ne_zero_of_inv3_mul hgK)
  have hKsym := e15_deepBalancedK_symm m z
  calc (deepBalancedG m z)ᵀ
      = (deepBalancedG m z)ᵀ * (deepBalancedK m z * deepBalancedG m z) := by
          rw [hKg, Matrix.mul_one]
    _ = (deepBalancedK m z * deepBalancedG m z)ᵀ * deepBalancedG m z := by
          rw [Matrix.transpose_mul, hKsym, Matrix.mul_assoc]
    _ = deepBalancedG m z := by rw [hKg, Matrix.transpose_one, Matrix.one_mul]

/-- **Full-Cone Local Regularity of `(deepBalancedK m, deepBalancedG m)` at EVERY `z ∈ SPD(2)`**. -/
theorem deepBalancedK_regular_on_spd2 (m : ℕ) {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => deepBalancedK m u r s) z) ∧
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => deepBalancedG m u r s) z) ∧
    (∀ᶠ u in nhds z, deepBalancedG m u * deepBalancedK m u = 1) ∧
    (deepBalancedK m z * deepBalancedG m z = 1) := by
  rcases spd2_spectral_root_decomp m hz with ⟨Q, g, h, hQ1, hQ2, hg, hh, hz_eq, _⟩
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
  have hy₀_spd : isSPD2 y₀ := by
    refine ⟨pow_pos hg _, pow_pos hh _, ?_⟩
    simp [y₀]; nlinarith [mul_pos (pow_pos hg (m + 1)) (pow_pos hh (m + 1))]
  rcases deepBalancedK_regular_at_diag m hg hh with ⟨hK_d, hg_d, hgK_d, _⟩
  rcases orthRep2_orth hQ1 hQ2 with ⟨hR1, hR2⟩
  set R := orthRep2 Q
  have hRt : conjSym2CLM Qᵀ z = y₀ := by
    rw [hz_eq, conjSym2CLM_transpose_comp hQ2]
  have hspd_ev : ∀ᶠ u in nhds z, isSPD2 (conjSym2CLM Qᵀ u) :=
    (conjSym2CLM Qᵀ).continuous.continuousAt.eventually
      (isOpen_isSPD2.mem_nhds (by rw [hRt]; exact hy₀_spd))
  have hK_ev :
      (fun u => deepBalancedK m u) =ᶠ[nhds z]
        fun u => R * deepBalancedK m (conjSym2CLM Qᵀ u) * Rᵀ := by
    filter_upwards [hspd_ev] with u hu
    have hc := deepBalancedK_conj_orth m hQ1 hQ2 hu
    rwa [conjSym2CLM_comp_transpose hQ1] at hc
  have hgK_ev_back : ∀ᶠ u in nhds z,
      deepBalancedG m (conjSym2CLM Qᵀ u) * deepBalancedK m (conjSym2CLM Qᵀ u) = 1 :=
    (conjSym2CLM Qᵀ).continuous.continuousAt.eventually (by rwa [hRt])
  have hgK_ev : ∀ᶠ u in nhds z, deepBalancedG m u * deepBalancedK m u = 1 := by
    filter_upwards [hK_ev, hgK_ev_back] with u hKu hgKu
    have hK_det_ev : det3 (deepBalancedK m (conjSym2CLM Qᵀ u)) ≠ 0 :=
      e15_det3_ne_zero_of_inv3_mul hgKu
    have hdet_eq : det3 (deepBalancedK m u) = det3 (deepBalancedK m (conjSym2CLM Qᵀ u)) := by
      rw [hKu, e15_det3_eq_det, e15_det3_eq_det, Matrix.det_mul, Matrix.det_mul,
        mul_comm (R.det), mul_assoc, ← Matrix.det_mul, hR1, Matrix.det_one, mul_one]
    exact e15_inv3_mul_eq_one (by rwa [hdet_eq])
  have hK_diff : ∀ r s : Fin 3, DifferentiableAt ℝ (fun u => deepBalancedK m u r s) z := by
    intro r s
    have hent : (fun u => deepBalancedK m u r s) =ᶠ[nhds z]
        fun u => ∑ p : Fin 3, ∑ q : Fin 3, R r p * deepBalancedK m (conjSym2CLM Qᵀ u) p q * R s q := by
      filter_upwards [hK_ev] with u hKu
      simp only [hKu, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    have hcomp_diff : ∀ p q : Fin 3,
        DifferentiableAt ℝ (fun u => deepBalancedK m (conjSym2CLM Qᵀ u) p q) z := fun p q => by
      have hd : DifferentiableAt ℝ (fun v => deepBalancedK m v p q) y₀ := hK_d p q
      rw [← hRt] at hd
      exact hd.comp z (conjSym2CLM Qᵀ).differentiableAt
    exact (DifferentiableAt.fun_sum fun p _ =>
      DifferentiableAt.fun_sum fun q _ =>
        ((hcomp_diff p q).const_mul (R r p)).mul_const (R s q)).congr_of_eventuallyEq hent
  have hdet_z : det3 (deepBalancedK m z) ≠ 0 :=
    e15_det3_ne_zero_of_inv3_mul hgK_ev.self_of_nhds
  have hg_ev : (fun u => deepBalancedG m u) =ᶠ[nhds z]
      fun u => R * deepBalancedG m (conjSym2CLM Qᵀ u) * Rᵀ := by
    filter_upwards [hK_ev, hgK_ev, hgK_ev_back] with u hKu hgKu hgKbu
    have hKg_ev : deepBalancedK m (conjSym2CLM Qᵀ u) * deepBalancedG m (conjSym2CLM Qᵀ u) = 1 :=
      e15_mul_inv3_eq_one (e15_det3_ne_zero_of_inv3_mul hgKbu)
    have hprod : deepBalancedK m u * (R * deepBalancedG m (conjSym2CLM Qᵀ u) * Rᵀ) = 1 := by
      rw [hKu]
      calc (R * deepBalancedK m (conjSym2CLM Qᵀ u) * Rᵀ) *
              (R * deepBalancedG m (conjSym2CLM Qᵀ u) * Rᵀ)
          = R * (deepBalancedK m (conjSym2CLM Qᵀ u) *
              ((Rᵀ * R) * deepBalancedG m (conjSym2CLM Qᵀ u))) * Rᵀ := by
                simp only [Matrix.mul_assoc]
        _ = R * (deepBalancedK m (conjSym2CLM Qᵀ u) *
              deepBalancedG m (conjSym2CLM Qᵀ u)) * Rᵀ := by rw [hR2, Matrix.one_mul]
        _ = R * Rᵀ := by rw [hKg_ev, Matrix.mul_one]
        _ = 1 := hR1
    calc deepBalancedG m u
        = deepBalancedG m u * (deepBalancedK m u *
            (R * deepBalancedG m (conjSym2CLM Qᵀ u) * Rᵀ)) := by rw [hprod, Matrix.mul_one]
      _ = (deepBalancedG m u * deepBalancedK m u) *
            (R * deepBalancedG m (conjSym2CLM Qᵀ u) * Rᵀ) := by simp only [Matrix.mul_assoc]
      _ = R * deepBalancedG m (conjSym2CLM Qᵀ u) * Rᵀ := by rw [hgKu, Matrix.one_mul]
  have hg_diff : ∀ r s : Fin 3, DifferentiableAt ℝ (fun u => deepBalancedG m u r s) z := by
    intro r s
    have hent : (fun u => deepBalancedG m u r s) =ᶠ[nhds z]
        fun u => ∑ p : Fin 3, ∑ q : Fin 3, R r p * deepBalancedG m (conjSym2CLM Qᵀ u) p q * R s q := by
      filter_upwards [hg_ev] with u hgu
      simp only [hgu, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    have hcomp_diff : ∀ p q : Fin 3,
        DifferentiableAt ℝ (fun u => deepBalancedG m (conjSym2CLM Qᵀ u) p q) z := fun p q => by
      have hd : DifferentiableAt ℝ (fun v => deepBalancedG m v p q) y₀ := hg_d p q
      rw [← hRt] at hd
      exact hd.comp z (conjSym2CLM Qᵀ).differentiableAt
    exact (DifferentiableAt.fun_sum fun p _ =>
      DifferentiableAt.fun_sum fun q _ =>
        ((hcomp_diff p q).const_mul (R r p)).mul_const (R s q)).congr_of_eventuallyEq hent
  exact ⟨hK_diff, hg_diff, hgK_ev, e15_mul_inv3_eq_one hdet_z⟩

/-! ### 2. Complete `SPD(2)` Codazzi Dichotomy (`iff`!) & Nowhere-Mirror-Descent -/

/-- Exact `O(2)` equivariance of the `(0, 3)` Codazzi tensor of `deepBalancedG m` on `SPD(2)`. -/
private lemma deepBalancedG_codazzi_conj_orth (m : ℕ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z)
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    (∑ a : Fin 3, ∑ b : Fin 3, u a * v b *
        fderiv ℝ (fun x => deepBalancedG m x a b) z w) =
    (∑ p : Fin 3, ∑ q : Fin 3,
        (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q *
          fderiv ℝ (fun y => deepBalancedG m y p q) (conjSym2CLM Qᵀ z) (conjSym2CLM Qᵀ w)) := by
  set y₀ := conjSym2CLM Qᵀ z
  have hy₀_spd : isSPD2 y₀ := by
    have hQ1' : Qᵀ * Qᵀᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hQ2
    exact isSPD2_conjSym2CLM hQ1' hz
  rcases deepBalancedK_regular_on_spd2 m hy₀_spd with ⟨_, hg_d, hgK_d, hKg_d⟩
  have hspd_ev : ∀ᶠ x in nhds z, isSPD2 (conjSym2CLM Qᵀ x) :=
    (conjSym2CLM Qᵀ).continuous.continuousAt.eventually (isOpen_isSPD2.mem_nhds hy₀_spd)
  have hKg_ev_back : ∀ᶠ x in nhds z,
      deepBalancedK m (conjSym2CLM Qᵀ x) * deepBalancedG m (conjSym2CLM Qᵀ x) = 1 := by
    filter_upwards [(conjSym2CLM Qᵀ).continuous.continuousAt.eventually hgK_d] with x hgx
    exact e15_mul_inv3_eq_one (e15_det3_ne_zero_of_inv3_mul hgx)
  have hgK_ev_z : ∀ᶠ x in nhds z, deepBalancedG m x * deepBalancedK m x = 1 :=
    (deepBalancedK_regular_on_spd2 m hz).2.2.1
  set R := orthRep2 Q
  have hg_ev : ∀ᶠ x in nhds z,
      deepBalancedG m x = R * deepBalancedG m (conjSym2CLM Qᵀ x) * Rᵀ := by
    filter_upwards [hspd_ev, hKg_ev_back, hgK_ev_z] with x hxs hKgx hgKx
    have h := deepBalancedG_conj_orth m hQ1 hQ2 hxs hKgx (by rwa [conjSym2CLM_comp_transpose hQ1])
    rwa [conjSym2CLM_comp_transpose hQ1] at h
  have hbilin_ev :
      (fun x => ∑ a : Fin 3, ∑ b : Fin 3, u a * v b * deepBalancedG m x a b) =ᶠ[nhds z]
      (fun x => ∑ p : Fin 3, ∑ q : Fin 3,
        (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q *
          deepBalancedG m (conjSym2CLM Qᵀ x) p q) := by
    filter_upwards [hg_ev] with x hgx
    generalize deepBalancedG m (conjSym2CLM Qᵀ x) = G at hgx ⊢
    have h1 : ∑ a : Fin 3, ∑ b : Fin 3, u a * v b * deepBalancedG m x a b =
        dotProduct u.ofLp ((R * G * Rᵀ).mulVec v.ofLp) := by
      rw [hgx]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    have h2 : ∑ p : Fin 3, ∑ q : Fin 3,
        (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q * G p q =
        dotProduct (Rᵀ.mulVec u.ofLp) (G.mulVec (Rᵀ.mulVec v.ofLp)) := by
      have hu' : (conjSym2CLM Qᵀ u).ofLp = Rᵀ.mulVec u.ofLp := by
        rw [conjSym2CLM_eq_mulVec, ← orthRep2_transpose hQ1 hQ2]
      have hv' : (conjSym2CLM Qᵀ v).ofLp = Rᵀ.mulVec v.ofLp := by
        rw [conjSym2CLM_eq_mulVec, ← orthRep2_transpose hQ1 hQ2]
      rw [show (∑ p : Fin 3, ∑ q : Fin 3, (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q * G p q) =
          ∑ p : Fin 3, ∑ q : Fin 3, (conjSym2CLM Qᵀ u).ofLp p * (conjSym2CLM Qᵀ v).ofLp q * G p q
          from rfl, hu', hv']
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [h1, h2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hvu : Matrix.vecMul u.ofLp R = Rᵀ.mulVec u.ofLp := by
      ext p; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvu]
  have hL_diff :
      HasFDerivAt (fun x => ∑ a : Fin 3, ∑ b : Fin 3, u a * v b * deepBalancedG m x a b)
        (∑ a : Fin 3, ∑ b : Fin 3, (u a * v b) • fderiv ℝ (fun x => deepBalancedG m x a b) z) z := by
    have hg_z := (deepBalancedK_regular_on_spd2 m hz).2.1
    refine (HasFDerivAt.sum fun a _ =>
      HasFDerivAt.sum fun b _ =>
        (hg_z a b).hasFDerivAt.const_mul (u a * v b)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp)
  have hR_diff :
      HasFDerivAt
        (fun x => ∑ p : Fin 3, ∑ q : Fin 3,
          (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q *
            deepBalancedG m (conjSym2CLM Qᵀ x) p q)
        (∑ p : Fin 3, ∑ q : Fin 3,
          ((conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q) •
            ((fderiv ℝ (fun y => deepBalancedG m y p q) y₀).comp (conjSym2CLM Qᵀ))) z := by
    refine (HasFDerivAt.sum fun p _ =>
      HasFDerivAt.sum fun q _ =>
        ((hg_d p q).hasFDerivAt.comp z (conjSym2CLM Qᵀ).hasFDerivAt).const_mul
          ((conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp)
  have hfeq := hL_diff.unique (hR_diff.congr_of_eventuallyEq hbilin_ev)
  have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w) hfeq
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul] using hev

/-- **Complete `SPD(2)` Codazzi-Flatness Characterization (`iff`!)**:
For EVERY depth `L = m + 1 ≥ 2` and EVERY `z ∈ SPD(2)`, ALL 27 Codazzi differences
`∂_c g_{ab}(z) - ∂_b g_{ac}(z)` vanish **iff** `sym2Mat z = c • I₂` is a positive scalar matrix! -/
theorem deep_spd2_codazzi_flat_iff_scalar {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    (∀ a b c : Fin 3,
      fderiv ℝ (fun x => deepBalancedG m x a b) z (stdE c) =
        fderiv ℝ (fun x => deepBalancedG m x a c) z (stdE b)) ↔
    ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rcases spd2_spectral_root_decomp m hz with ⟨Q, g, h, hQ1, hQ2, hg, hh, hz_eq, hscalar_iff⟩
  rw [← hscalar_iff]
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
  have hy₀_eq : conjSym2CLM Qᵀ z = y₀ := by rw [hz_eq, conjSym2CLM_transpose_comp hQ2]
  constructor
  · intro hall
    by_contra hne
    have hflat_y₀ : ∀ p q r : Fin 3,
        fderiv ℝ (fun y => deepBalancedG m y p q) y₀ (stdE r) =
          fderiv ℝ (fun y => deepBalancedG m y p r) y₀ (stdE q) := by
      intro p q r
      have h1 := deepBalancedG_codazzi_conj_orth m hQ1 hQ2 hz
        (conjSym2CLM Q (stdE p)) (conjSym2CLM Q (stdE q)) (conjSym2CLM Q (stdE r))
      have h2 := deepBalancedG_codazzi_conj_orth m hQ1 hQ2 hz
        (conjSym2CLM Q (stdE p)) (conjSym2CLM Q (stdE r)) (conjSym2CLM Q (stdE q))
      simp only [conjSym2CLM_transpose_comp hQ2, hy₀_eq] at h1 h2
      have hsum_single : ∀ (p0 q0 r0 : Fin 3),
          ∑ p' : Fin 3, ∑ q' : Fin 3,
            (stdE p0) p' * (stdE q0) q' *
              fderiv ℝ (fun y => deepBalancedG m y p' q') y₀ (stdE r0) =
            fderiv ℝ (fun y => deepBalancedG m y p0 q0) y₀ (stdE r0) := fun p0 q0 r0 => by
        simp [stdE]
      rw [hsum_single] at h1 h2
      have hlin_expand : ∀ (u v w : EuclideanSpace ℝ (Fin 3)),
          (∑ a : Fin 3, ∑ b : Fin 3, u a * v b *
              fderiv ℝ (fun x => deepBalancedG m x a b) z w) =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, u a * v b * w c *
              fderiv ℝ (fun x => deepBalancedG m x a b) z (stdE c) := by
        intro u v w
        have hw : w = ∑ c : Fin 3, w c • stdE c := by
          ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        conv_lhs => rw [hw]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, smul_eq_mul]; ring
      rw [← h1, ← h2, hlin_expand, hlin_expand]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hall a b c]; ring
    have hzero :
        fderiv ℝ (fun y => deepBalancedG m y 2 0) y₀ (stdE 2) -
          fderiv ℝ (fun y => deepBalancedG m y 2 2) y₀ (stdE 0) = 0 :=
      sub_eq_zero.mpr (hflat_y₀ 2 0 2)
    exact (deep_spd2_codazzi_diag_nonzero_and_sign hm hg hh hne).1 hzero
  · intro hgh a b c
    subst hgh
    have hscal : sym2Mat z = g ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hm1 : sym2Mat y₀ = g ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y₀]
      rw [hz_eq, sym2Mat_conjSym2CLM, hm1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
    have hz_is : z = y₀ := by
      have h : sym2Mat z = sym2Mat y₀ := by
        rw [hscal]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y₀]
      simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec h
    rw [hz_is]
    exact deep_spd2_scalar_codazzi_all_zero m hg a b c

/-- **Every Non-Scalar `P ∈ SPD(2)` Has NO Local `C³` Mirror-Descent Potential (`L ≥ 2`)**. -/
theorem deep_spd2_all_nonscalar_no_local_hessian {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z)
    (hns : ¬ ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ z ∧
        ∀ᶠ x in nhds z, ∀ i j : Fin 3,
          deepBalancedG m x i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) x (stdE i)) := by
  rintro ⟨ψ, hψ_cd, hψ_eq⟩
  rcases spd2_spectral_root_decomp m hz with ⟨Q, g, h, hQ1, hQ2, hg, hh, hz_eq, hscalar_iff⟩
  have hne : g ≠ h := fun heq => hns (hscalar_iff.mp heq)
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
  have hy₀_spd : isSPD2 y₀ := by
    refine ⟨pow_pos hg _, pow_pos hh _, ?_⟩
    simp [y₀]; nlinarith [mul_pos (pow_pos hg (m + 1)) (pow_pos hh (m + 1))]
  set ψ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => ψ (conjSym2CLM Q u)
  have hψ_cd' : ContDiffAt ℝ 3 ψ (conjSym2CLM Q y₀) := by rwa [← hz_eq]
  have hψ₀_cd : ContDiffAt ℝ 3 ψ₀ y₀ :=
    hψ_cd'.comp y₀ (conjSym2CLM Q).contDiff.contDiffAt
  have hT_cd_ev : ∀ᶠ u in nhds y₀, ContDiffAt ℝ 2 ψ (conjSym2CLM Q u) := by
    have h2 : ContDiffAt ℝ 2 ψ (conjSym2CLM Q y₀) := by rw [← hz_eq]; exact hψ_cd.of_le (by norm_num)
    exact (conjSym2CLM Q).continuous.continuousAt.eventually
      ((h2.eventually (by norm_num)).mono fun x hx => hx)
  have hψ_eq_ev : ∀ᶠ u in nhds y₀, ∀ i j : Fin 3,
      deepBalancedG m (conjSym2CLM Q u) i j =
        inner ℝ (stdE j) (fderiv ℝ (gradient ψ) (conjSym2CLM Q u) (stdE i)) :=
    (conjSym2CLM Q).continuous.continuousAt.eventually (by rwa [← hz_eq])
  have hspd_ev : ∀ᶠ u in nhds y₀, isSPD2 u := isOpen_isSPD2.mem_nhds hy₀_spd
  have hKg_ev : ∀ᶠ u in nhds y₀, deepBalancedK m u * deepBalancedG m u = 1 := by
    filter_upwards [(deepBalancedK_regular_on_spd2 m hy₀_spd).2.2.1] with u hgu
    exact e15_mul_inv3_eq_one (e15_det3_ne_zero_of_inv3_mul hgu)
  have hgK'_ev : ∀ᶠ u in nhds y₀,
      deepBalancedG m (conjSym2CLM Q u) * deepBalancedK m (conjSym2CLM Q u) = 1 :=
    (conjSym2CLM Q).continuous.continuousAt.eventually
      (by rw [← hz_eq]; exact (deepBalancedK_regular_on_spd2 m hz).2.2.1)
  refine deep_spd2_no_local_hessian_potential hm hg hh hne ⟨ψ₀, hψ₀_cd, ?_⟩
  filter_upwards [hT_cd_ev, hψ_eq_ev, hspd_ev, hKg_ev, hgK'_ev] with u hcd hu hus hKgu hgK'u
  intro i j
  have hpull := inner_fderiv_gradient_comp_affine
    (T := conjSym2CLM Q) (adjT := conjSym2CLM Qᵀ) (conjSym2CLM_adjoint hQ1 hQ2) 0
    (by simpa only [add_zero] using hcd) (stdE i) (stdE j)
  simp only [add_zero] at hpull
  rw [hpull]
  have hbilin :
      inner ℝ (conjSym2CLM Q (stdE j))
        (fderiv ℝ (gradient ψ) (conjSym2CLM Q u) (conjSym2CLM Q (stdE i))) =
      dotProduct (conjSym2CLM Q (stdE j))
        ((deepBalancedG m (conjSym2CLM Q u)).mulVec (conjSym2CLM Q (stdE i))) := by
    have hsi : conjSym2CLM Q (stdE i) = ∑ p : Fin 3, conjSym2CLM Q (stdE i) p • stdE p := by
      ext k; fin_cases k <;> simp [stdE, Fin.sum_univ_three]
    have hsj : conjSym2CLM Q (stdE j) = ∑ q : Fin 3, conjSym2CLM Q (stdE j) q • stdE q := by
      ext k; fin_cases k <;> simp [stdE, Fin.sum_univ_three]
    have hgsym : ∀ p q : Fin 3,
        deepBalancedG m (conjSym2CLM Q u) p q = deepBalancedG m (conjSym2CLM Q u) q p := fun p q =>
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M q p)
        (e15_deepBalancedG_symm m (conjSym2CLM Q u) hgK'u)
    conv_lhs => rw [hsi, hsj]
    rw [map_sum, inner_sum]
    have hstep :
        ∑ p : Fin 3, inner ℝ (∑ q : Fin 3, conjSym2CLM Q (stdE j) q • stdE q)
          (fderiv ℝ (gradient ψ) (conjSym2CLM Q u) (conjSym2CLM Q (stdE i) p • stdE p)) =
        ∑ p : Fin 3, ∑ q : Fin 3,
          conjSym2CLM Q (stdE j) q * conjSym2CLM Q (stdE i) p *
            deepBalancedG m (conjSym2CLM Q u) p q := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, hu p q]; ring
    rw [hstep]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    simp_rw [hgsym]; ring
  rw [hbilin, deepBalancedG_conj_orth m hQ1 hQ2 hus hKgu hgK'u,
    conjSym2CLM_eq_mulVec, conjSym2CLM_eq_mulVec]
  set R := orthRep2 Q
  rcases orthRep2_orth hQ1 hQ2 with ⟨_, hR2⟩
  change deepBalancedG m u i j =
    dotProduct (R.mulVec (stdE j)) ((R * deepBalancedG m u * Rᵀ).mulVec (R.mulVec (stdE i)))
  rw [Matrix.dotProduct_mulVec]
  have hvm : Matrix.vecMul (R.mulVec (stdE j)) (R * deepBalancedG m u * Rᵀ) =
      Matrix.vecMul (stdE j) (deepBalancedG m u * Rᵀ) := by
    ext k
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    have hmul : (Rᵀ * (R * deepBalancedG m u * Rᵀ)) = deepBalancedG m u * Rᵀ := by
      calc Rᵀ * (R * deepBalancedG m u * Rᵀ)
          = (Rᵀ * R) * (deepBalancedG m u * Rᵀ) := by simp only [Matrix.mul_assoc]
        _ = deepBalancedG m u * Rᵀ := by rw [hR2, Matrix.one_mul]
    rw [show ∑ l : Fin 3, (∑ m' : Fin 3, R l m' * stdE j m') * (R * deepBalancedG m u * Rᵀ) l k =
        ∑ m' : Fin 3, stdE j m' * (Rᵀ * (R * deepBalancedG m u * Rᵀ)) m' k by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring]
    rw [hmul]
  rw [hvm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hR2, Matrix.mul_one]
  have hgsym_u : (deepBalancedG m u)ᵀ = deepBalancedG m u :=
    e15_deepBalancedG_symm m u (deepBalancedK_regular_on_spd2 m hus).2.2.1.self_of_nhds
  have heq_ji := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i) hgsym_u
  simp only [Matrix.transpose_apply] at heq_ji
  simp [dotProduct, Matrix.mulVec, stdE, heq_ji]

/-- **Nowhere-Mirror-Descent on ALL of `SPD(2)`**:
For EVERY depth `L = m + 1 ≥ 2` and **EVERY** non-empty open set `U ⊆ SPD(2)` (even an arbitrarily
small ball centered at a scalar matrix `c I₂`!), NO `C³` potential `ψ` satisfies
`deepBalancedG m = ∇² ψ` on `U`! -/
theorem deep_spd2_nowhere_hessian_potential {m : ℕ} (hm : 1 ≤ m)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_spd : U ⊆ {z | isSPD2 z}) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ z ∈ U, ∀ i j : Fin 3,
          deepBalancedG m z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  rintro ⟨ψ, hψ_cd, hψ_eq⟩
  rcases hU_ne with ⟨z₀, hz₀⟩
  have hz₀_spd : isSPD2 z₀ := hU_spd hz₀
  have hex_ns : ∃ z ∈ U, ¬ ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    by_cases hsc : ∃ c : ℝ, 0 < c ∧ sym2Mat z₀ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    · rcases hsc with ⟨c, hc, hmat⟩
      have hz₀_eq : z₀ = WithLp.toLp 2 ![c, c, 0] := by
        have h : sym2Mat z₀ = sym2Mat (WithLp.toLp 2 ![c, c, 0]) := by
          rw [hmat]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat]
        simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec h
      have hcont : Continuous (fun ε : ℝ => z₀ + ε • stdE 0) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : ∀ᶠ ε in nhds (0 : ℝ), z₀ + ε • stdE 0 ∈ U :=
        hcont.continuousAt.eventually (by simpa using hU_open.mem_nhds hz₀)
      rcases Metric.eventually_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ
      have hmem_ε : z₀ + ε • stdE 0 ∈ U := hball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ)
      refine ⟨z₀ + ε • stdE 0, hmem_ε, ?_⟩
      rintro ⟨c', _, hc'⟩
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hc'
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hc'
      simp [sym2Mat, hz₀_eq, stdE] at h00 h11
      linarith
    · exact ⟨z₀, hz₀, hsc⟩
  rcases hex_ns with ⟨z, hzU, hns⟩
  refine deep_spd2_all_nonscalar_no_local_hessian hm (hU_spd hzU) hns ?_
  refine ⟨ψ, hψ_cd.contDiffAt (hU_open.mem_nhds hzU), ?_⟩
  exact Filter.eventually_of_mem (hU_open.mem_nhds hzU) fun x hx => hψ_eq x hx

/-- **Non-Integrable Horizontal Distribution at EVERY Non-Scalar `P ∈ SPD(2)` (`L ≥ 2`)**. -/
theorem deep_spd2_all_nonscalar_horizProj_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z)
    (hns : ¬ ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ) (hθ : Φ θ = z)
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = deepBalancedK m (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0 := by
  intro hall
  rcases deepBalancedK_regular_on_spd2 m hz with ⟨hK_d, hg_d, hgK_d, hKg_d⟩
  rw [← hθ] at hK_d hg_d hgK_d hKg_d
  have hcod := (horizProj_lieBracket_eq_zero_iff_codazzi hΦ hK_d hg_d hclosed hgK_d hKg_d).mp hall
  rw [hθ] at hcod
  exact hns ((deep_spd2_codazzi_flat_iff_scalar hm hz).mp hcod)

/-! ### 3. Arbitrary-Dimension `SPD(n)` (`n ≥ 2`) No-Mirror-Descent (Zero `n × n` IFT!) -/

/-- Upper-triangular index type for real symmetric `n × n` matrices. -/
abbrev UpperIdx (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Orthonormal Frobenius coordinate space for real symmetric `n × n` matrices. -/
abbrev SymCoord (n : ℕ) := EuclideanSpace ℝ (UpperIdx n)

/-- Orthonormal Frobenius embedding `SymCoord n → Sym(n)`. -/
noncomputable def symMatOfCoord {n : ℕ} (u : SymCoord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : i ≤ j then
      if i = j then u ⟨(i, j), h⟩ else u ⟨(i, j), h⟩ / Real.sqrt 2
    else
      u ⟨(j, i), le_of_not_ge h⟩ / Real.sqrt 2

/-- Inverse coordinate map `Matrix n n ℝ → SymCoord n`. -/
noncomputable def coordOfSymMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : SymCoord n :=
  WithLp.toLp 2 fun p =>
    if p.1.1 = p.1.2 then A p.1.1 p.1.2 else Real.sqrt 2 * A p.1.1 p.1.2

lemma symMatOfCoord_transpose {n : ℕ} (u : SymCoord n) :
    (symMatOfCoord u)ᵀ = symMatOfCoord u := by
  ext i j
  simp only [Matrix.transpose_apply, symMatOfCoord, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · have heq : i = j := le_antisymm h2 h1
    subst heq; simp
  · have hne : j ≠ i := fun h => h2 (le_of_eq h.symm)
    simp [h1, h2, hne]
  · have hne : i ≠ j := fun h => h1 (le_of_eq h.symm)
    simp [h1, h2, hne]
  · exact (h1 (le_of_lt (lt_of_not_ge h2))).elim

lemma coordOfSymMat_symMatOfCoord {n : ℕ} (u : SymCoord n) :
    coordOfSymMat (symMatOfCoord u) = u := by
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext ⟨⟨i, j⟩, hij⟩
  simp only [coordOfSymMat, symMatOfCoord, Matrix.of_apply, dif_pos hij]
  by_cases h : i = j
  · simp [h]
  · simp only [if_neg h]; exact mul_div_cancel₀ _ hs0

lemma symMatOfCoord_coordOfSymMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    symMatOfCoord (coordOfSymMat A) = A := by
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j
  simp only [symMatOfCoord, coordOfSymMat, Matrix.of_apply]
  by_cases h : i ≤ j
  · rw [dif_pos h]
    by_cases heq : i = j
    · simp [heq]
    · simp only [if_neg heq]; exact mul_div_cancel_left₀ _ hs0
  · rw [dif_neg h]
    have hne : j ≠ i := ne_of_lt (lt_of_not_ge h)
    have hsym : A j i = A i j := by
      have ht := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hA
      simpa [Matrix.transpose_apply] using ht
    simp only [if_neg hne, hsym]; exact mul_div_cancel_left₀ _ hs0

private lemma symMatOfCoord_add {n : ℕ} (u v : SymCoord n) :
    symMatOfCoord (u + v) = symMatOfCoord u + symMatOfCoord v := by
  ext i j
  simp only [symMatOfCoord, Matrix.of_apply, Matrix.add_apply, PiLp.add_apply]
  split_ifs <;> ring

private lemma symMatOfCoord_smul {n : ℕ} (c : ℝ) (u : SymCoord n) :
    symMatOfCoord (c • u) = c • symMatOfCoord u := by
  ext i j
  simp only [symMatOfCoord, Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Exact orthonormal Frobenius isometry in **any** finite dimension `n`:
`⟨symMatOfCoord u, symMatOfCoord v⟩_F = ⟪u, v⟫`. -/
theorem symMatOfCoord_frobInnerN {n : ℕ} (u v : SymCoord n) :
    frobInnerN (symMatOfCoord u) (symMatOfCoord v) = inner ℝ u v := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ i j : Fin n,
      (symMatOfCoord u) i j * (symMatOfCoord v) i j =
      (if h : i ≤ j then (if i = j then u ⟨(i, j), h⟩ * v ⟨(i, j), h⟩
        else (u ⟨(i, j), h⟩ * v ⟨(i, j), h⟩) / 2) else 0) +
      (if h : j < i then (u ⟨(j, i), le_of_lt h⟩ * v ⟨(j, i), le_of_lt h⟩) / 2 else 0) := by
    intro i j
    simp only [symMatOfCoord, Matrix.of_apply]
    by_cases h : i ≤ j
    · have hnot : ¬ j < i := not_lt_of_ge h
      simp only [dif_pos h, dif_neg hnot, add_zero]
      by_cases heq : i = j
      · simp [heq]
      · simp only [if_neg heq]; rw [div_mul_div_comm, ← sq, hs2]
    · have hlt : j < i := lt_of_not_ge h
      simp only [dif_neg h, dif_pos hlt, zero_add]
      rw [div_mul_div_comm, ← sq, hs2]
  have htrace : frobInnerN (symMatOfCoord u) (symMatOfCoord v) =
      ∑ i : Fin n, ∑ j : Fin n, (symMatOfCoord u) i j * (symMatOfCoord v) i j := by
    unfold frobInnerN
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => by
      have hu := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (symMatOfCoord_transpose u)
      have hv := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (symMatOfCoord_transpose v)
      simp only [Matrix.transpose_apply] at hu hv
      rw [← hu, ← hv]
  rw [htrace]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [PiLp.inner_apply]
  have hsplit_inner :
      ∑ p : UpperIdx n, inner ℝ (u p) (v p) =
      ∑ i : Fin n, ∑ j : Fin n,
        if h : i ≤ j then u ⟨(i, j), h⟩ * v ⟨(i, j), h⟩ else 0 := by
    rw [← Fintype.sum_prod_type']
    have hfilt :
        (∑ x : Fin n × Fin n, if h : x.1 ≤ x.2 then u ⟨x, h⟩ * v ⟨x, h⟩ else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => x.1 ≤ x.2),
          if h : x.1 ≤ x.2 then u ⟨x, h⟩ * v ⟨x, h⟩ else 0 := by
      symm; rw [Finset.sum_subset (Finset.filter_subset _ _)]
      intro x _ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact dif_neg hx
    rw [hfilt]
    refine Finset.sum_bij (fun p _ => p.1)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun ⟨⟨i, j⟩, hij⟩ _ => by simp [dif_pos hij, RCLike.inner_apply, mul_comm])
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n,
        if h : i ≤ j then
          (if i = j then u ⟨(i, j), h⟩ * v ⟨(i, j), h⟩
           else (u ⟨(i, j), h⟩ * v ⟨(i, j), h⟩) / 2)
        else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if h : j < i then (u ⟨(j, i), le_of_lt h⟩ * v ⟨(j, i), le_of_lt h⟩) / 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if h : i ≤ j then u ⟨(i, j), h⟩ * v ⟨(i, j), h⟩ else 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j => if h : j < i then (u ⟨(j, i), le_of_lt h⟩ * v ⟨(j, i), le_of_lt h⟩) / 2 else 0)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j
    · simp only [dif_pos (le_of_lt h1), if_neg (ne_of_lt h1), dif_pos h1]; ring
    · by_cases h2 : i = j
      · subst h2; simp
      · have hnot : ¬ i ≤ j := fun hle => h1 (lt_of_le_of_ne hle h2)
        simp [dif_neg hnot, dif_neg h1]
  rw [hsplit_inner]
  exact hsum_eq

/-- All-depth, all-dimension `L = m + 1` symmetric balanced NTK bilinear form. -/
def deepSymNTKN {n : ℕ} (m : ℕ) (S U V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin (m + 1), frobInnerN U ((S * S) ^ (m - k.val) * V * (S * S) ^ k.val)

/-- Exact identification with `E05.deepNTK2` on `W = ![S, ..., S]` for ALL `n, m`. -/
theorem deepSymNTKN_eq_deepNTK2 {n : ℕ} (m : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S)
    (U V : Matrix (Fin n) (Fin n) ℝ) :
    let dims : ℕ → ℕ := fun _ => n
    let W : DeepWeights (m + 1) dims ℝ := fun _ => S
    (∀ j : Fin m, deepImbalance W j = 0) ∧
    deepNTK2 W U V = deepSymNTKN m S U V := by
  intro dims W
  have hbal : ∀ j : Fin m, deepImbalance W j = 0 := fun j => by
    change S * Sᵀ - Sᵀ * S = 0; rw [hS, sub_self]
  refine ⟨hbal, ?_⟩
  rw [deepNTK2_balanced_eq (m := m) W hbal U V]
  unfold deepSymNTKN frobInnerN
  have hGL : W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ = S * S := by
    change S * Sᵀ = S * S; rw [hS]
  have hGR : (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩ = S * S := by
    change Sᵀ * S = S * S; rw [hS]
  rw [hGL, hGR]
  rfl

/-- `O(n)` conjugation continuous linear map on `SymCoord n`. -/
noncomputable def conjSymNCLM {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    SymCoord n →L[ℝ] SymCoord n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => coordOfSymMat (Q * symMatOfCoord u * Qᵀ)
      map_add' := fun u v => by
        rw [symMatOfCoord_add, Matrix.mul_add, Matrix.add_mul]
        ext p; simp only [coordOfSymMat, Matrix.add_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun (c : ℝ) u => by
        rw [symMatOfCoord_smul, Matrix.mul_smul, Matrix.smul_mul]
        ext p; simp only [coordOfSymMat, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

lemma symMatOfCoord_conjSymNCLM {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (u : SymCoord n) :
    symMatOfCoord (conjSymNCLM Q u) = Q * symMatOfCoord u * Qᵀ := by
  apply symMatOfCoord_coordOfSymMat
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, symMatOfCoord_transpose,
    Matrix.mul_assoc]

lemma conjSymNCLM_adjoint {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (u v : SymCoord n) :
    inner ℝ (conjSymNCLM Qᵀ u) v = inner ℝ u (conjSymNCLM Q v) := by
  rw [← symMatOfCoord_frobInnerN, ← symMatOfCoord_frobInnerN,
    symMatOfCoord_conjSymNCLM, symMatOfCoord_conjSymNCLM, Matrix.transpose_transpose]
  have h := frobInnerN_conj_orth (A := Qᵀ * symMatOfCoord u * Q) (B := symMatOfCoord v) hQ2
  have hsimp : Q * (Qᵀ * symMatOfCoord u * Q) * Qᵀ = symMatOfCoord u := by
    calc Q * (Qᵀ * symMatOfCoord u * Q) * Qᵀ
        = (Q * Qᵀ) * symMatOfCoord u * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = symMatOfCoord u := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp] at h
  exact h.symm

/-- Block-diagonal `n × n` matrix placing `A` in top-left `2 × 2` and `d i` on diagonal `i ≥ 2`. -/
def block2ToN {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then d i else 0

private lemma block2ToN_mul {n : ℕ} (hn : 2 ≤ n)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (d e : Fin n → ℝ) :
    block2ToN hn A d * block2ToN hn B e = block2ToN hn (A * B) (fun i => d i * e i) := by
  have h0 : 0 < n := lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := lt_of_lt_of_le (by decide) hn
  ext i j
  simp only [Matrix.mul_apply, block2ToN, Matrix.of_apply]
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · rw [dif_pos hi, dif_pos hj]
      have hsum :
          ∑ k : Fin n, (if hk : k.val < 2 then A ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < 2 then if _hj' : j.val < 2 then B ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0 else 0) =
          A ⟨i.val, hi⟩ 0 * B 0 ⟨j.val, hj⟩ + A ⟨i.val, hi⟩ 1 * B 1 ⟨j.val, hj⟩ := by
        rw [← Finset.sum_subset (s₁ := ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n))) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
          simp [hj]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hge : ¬ k.val < 2 := by
            have hne0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
            have hne1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
            omega
          simp [hge]
      rw [Fin.sum_univ_two]
      have hcongr :
          ∑ k : Fin n,
            (if hi' : i.val < 2 then if hk : k.val < 2 then A ⟨i.val, hi'⟩ ⟨k.val, hk⟩ else 0
              else if i = k then d i else 0) *
            (if hk : k.val < 2 then if hj' : j.val < 2 then B ⟨k.val, hk⟩ ⟨j.val, hj'⟩ else 0
              else if k = j then e k else 0) =
          ∑ k : Fin n,
            (if hk : k.val < 2 then A ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
            (if hk : k.val < 2 then if _hj' : j.val < 2 then B ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0 else 0) :=
        Finset.sum_congr rfl fun k _ => by by_cases hk : k.val < 2 <;> simp [hi, hj, hk]
      rw [hcongr]; exact hsum
    · rw [dif_pos hi, dif_neg hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < 2
      · simp [hk, hj]
      · rw [dif_pos hi, dif_neg hk, dif_neg hk]
        by_cases hkj : k = j <;> simp [hkj]
  · rw [dif_neg hi]
    rw [Finset.sum_eq_single i]
    · simp only [dif_neg hi, if_true]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hki
      simp [hi, Ne.symm hki]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim

private lemma block2ToN_pow {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin n → ℝ) (k : ℕ) :
    (block2ToN hn A d) ^ k = block2ToN hn (A ^ k) (fun i => d i ^ k) := by
  induction k with
  | zero =>
      simp only [pow_zero]
      ext i j
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · rw [block2ToN, Matrix.of_apply, dif_pos hi, dif_pos hj, Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin 2) ≠ ⟨j.val, hj⟩ :=
            fun h => hij (Fin.ext (congrArg Fin.val h))
          simp [hij, hne]
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        rw [block2ToN, Matrix.of_apply, dif_pos hi, dif_neg hj, Matrix.one_apply, if_neg hne]
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        rw [block2ToN, Matrix.of_apply, dif_neg hi, Matrix.one_apply, if_neg hne, if_neg hne]
      · rw [block2ToN, Matrix.of_apply, dif_neg hi, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
      rw [pow_succ, ih, block2ToN_mul, pow_succ]
      congr 1

private lemma block2ToN_transpose {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin n → ℝ) :
    (block2ToN hn A d)ᵀ = block2ToN hn Aᵀ d := by
  ext i j
  simp only [Matrix.transpose_apply, block2ToN, Matrix.of_apply]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · simp [hi, hj]
  · have hne : j ≠ i := fun h => hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [hi, hj, Ne.symm hne]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hi, hj, hij, Ne.symm hij]

/-- Linear isometric embedding `ℝ³ ↪ SymCoord n` into the top-left `2 × 2` block. -/
noncomputable def linEmbed2ToNCLM {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] SymCoord n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u =>
        WithLp.toLp 2 fun p =>
          if p.1.1.val = 0 ∧ p.1.2.val = 0 then u 0
          else if p.1.1.val = 1 ∧ p.1.2.val = 1 then u 1
          else if p.1.1.val = 0 ∧ p.1.2.val = 1 then u 2
          else 0
      map_add' := fun u v => by ext p; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun (c : ℝ) u => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

/-- Orthogonal projection `SymCoord n → ℝ³` onto the top-left `2 × 2` block. -/
noncomputable def projNTo2CLM {n : ℕ} (hn : 2 ≤ n) :
    SymCoord n →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
  LinearMap.toContinuousLinearMap
    { toFun := fun w =>
        WithLp.toLp 2 ![w ⟨(i0, i0), le_rfl⟩, w ⟨(i1, i1), le_rfl⟩,
          w ⟨(i0, i1), Fin.le_def.mpr (Nat.zero_le 1)⟩]
      map_add' := fun u v => by ext k; fin_cases k <;> simp [PiLp.add_apply]
      map_smul' := fun (c : ℝ) u => by
        ext k; fin_cases k <;> simp [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] }

lemma projNTo2CLM_adjoint {n : ℕ} (hn : 2 ≤ n) (w : SymCoord n) (u : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (projNTo2CLM hn w) u = inner ℝ w (linEmbed2ToNCLM hn u) := by
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by decide) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by decide) hn⟩
  let p00 : UpperIdx n := ⟨(i0, i0), le_rfl⟩
  let p11 : UpperIdx n := ⟨(i1, i1), le_rfl⟩
  let p01 : UpperIdx n := ⟨(i0, i1), Fin.le_def.mpr (Nat.zero_le 1)⟩
  have hne01 : p00 ≠ p11 := by intro h; have := congrArg (fun p => p.1.1.val) h; norm_num [p00, p11, i0, i1] at this
  have hne02 : p00 ≠ p01 := by intro h; have := congrArg (fun p => p.1.2.val) h; norm_num [p00, p01, i0, i1] at this
  have hne12 : p11 ≠ p01 := by intro h; have := congrArg (fun p => p.1.1.val) h; norm_num [p11, p01, i0, i1] at this
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three]
  have hsum :
      ∑ p : UpperIdx n, inner ℝ (w p) (linEmbed2ToNCLM hn u p) =
      inner ℝ (w p00) (linEmbed2ToNCLM hn u p00) +
      inner ℝ (w p11) (linEmbed2ToNCLM hn u p11) +
      inner ℝ (w p01) (linEmbed2ToNCLM hn u p01) := by
    rw [← Finset.sum_subset (s₁ := {p00, p11, p01}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
      ring
    · intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      have h0 : ¬ (p.1.1.val = 0 ∧ p.1.2.val = 0) := fun ⟨ha, hb⟩ =>
        hp.1 (Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb)))
      have h1 : ¬ (p.1.1.val = 1 ∧ p.1.2.val = 1) := fun ⟨ha, hb⟩ =>
        hp.2.1 (Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb)))
      have h2 : ¬ (p.1.1.val = 0 ∧ p.1.2.val = 1) := fun ⟨ha, hb⟩ =>
        hp.2.2 (Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb)))
      simp [linEmbed2ToNCLM, h0, h1, h2]
  rw [hsum]
  simp [projNTo2CLM, linEmbed2ToNCLM, p00, p11, p01, i0, i1, RCLike.inner_apply]

lemma symMatOfCoord_linEmbed2ToN {n : ℕ} (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin 3)) :
    symMatOfCoord (linEmbed2ToNCLM hn u) = block2ToN hn (sym2Mat u) (fun _ => 0) := by
  ext i j
  simp only [symMatOfCoord, linEmbed2ToNCLM, block2ToN, Matrix.of_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · have hi' : i.val = 0 ∨ i.val = 1 := by omega
    have hj' : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi' with hi0 | hi1 <;> rcases hj' with hj0 | hj1
    · have heq : i = j := by ext; omega
      simp [hj0, heq, sym2Mat]
    · have hle : i ≤ j := by simp [Fin.le_def, hi0, hj1]
      have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
      simp [hi0, hj1, hle, hne, sym2Mat]
    · have hnot : ¬ i ≤ j := by simp [Fin.le_def, hi1, hj0]
      simp [hi1, hj0, hnot, sym2Mat]
    · have heq : i = j := by ext; omega
      simp [hj1, heq, sym2Mat]
  · simp [hi]; split_ifs <;> simp_all
  · simp [hi]; split_ifs <;> simp_all
  · simp [hi]; split_ifs <;> simp_all

/-- Diagonal tail vector `diag(0, 0, d_2, ..., d_{n-1})` in `SymCoord n`. -/
noncomputable def tailVec {n : ℕ} (d : Fin n → ℝ) : SymCoord n :=
  WithLp.toLp 2 fun p => if p.1.1 = p.1.2 ∧ 2 ≤ p.1.1.val then d p.1.1 else 0

lemma symMatOfCoord_linEmbed_add_tail {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    symMatOfCoord (linEmbed2ToNCLM hn u + tailVec d) = block2ToN hn (sym2Mat u) d := by
  rw [symMatOfCoord_add, symMatOfCoord_linEmbed2ToN]
  ext i j
  simp only [Matrix.add_apply, block2ToN, symMatOfCoord, tailVec, Matrix.of_apply]
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · have hnot : ¬ 2 ≤ i.val := by omega
      have hnotj : ¬ 2 ≤ j.val := by omega
      simp [hi, hj, hnot, hnotj]
    · have hnot : ¬ 2 ≤ i.val := by omega
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hlt : i ≤ j := Fin.le_def.mpr (by omega)
      simp [hi, hj, hlt, hne, hnot]
  · have hge : 2 ≤ i.val := by omega
    by_cases hij : i = j
    · subst hij; simp [hi, hge]
    · by_cases hle : i ≤ j
      · simp [hi, hij, hle]
      · simp [hi, hij, Ne.symm hij, hle]

/-- Exact block-diagonal NTK splitting:
1. On top-left `2 × 2` tangents, `deepSymNTKN` equals `deepSymNTK`;
2. Between a top-left `2 × 2` tangent and any complement tangent (vanishing on top-left `2 × 2`),
   `deepSymNTKN` vanishes identically! -/
private lemma deepSymNTKN_block_split {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (S₂ U₂ V₂ : Matrix (Fin 2) (Fin 2) ℝ) (s_tail : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW_top : ∀ i j : Fin n, i.val < 2 → j.val < 2 → W i j = 0) :
    deepSymNTKN m (block2ToN hn S₂ s_tail) (block2ToN hn U₂ 0) (block2ToN hn V₂ 0) =
      deepSymNTK m S₂ U₂ V₂ ∧
    deepSymNTKN m (block2ToN hn S₂ s_tail) W (block2ToN hn V₂ 0) = 0 := by
  have h0 : 0 < n := lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := lt_of_lt_of_le (by decide) hn
  have hpow : ∀ p : ℕ, (block2ToN hn S₂ s_tail * block2ToN hn S₂ s_tail) ^ p =
      block2ToN hn ((S₂ * S₂) ^ p) (fun i => (s_tail i * s_tail i) ^ p) := fun p => by
    rw [block2ToN_mul, block2ToN_pow]
  have hmid : ∀ k : Fin (m + 1),
      (block2ToN hn S₂ s_tail * block2ToN hn S₂ s_tail) ^ (m - k.val) *
        block2ToN hn V₂ 0 *
        (block2ToN hn S₂ s_tail * block2ToN hn S₂ s_tail) ^ k.val =
      block2ToN hn ((S₂ * S₂) ^ (m - k.val) * V₂ * (S₂ * S₂) ^ k.val) 0 := fun k => by
    rw [hpow, hpow, block2ToN_mul, block2ToN_mul]
    congr 1; ext i; simp
  constructor
  · unfold deepSymNTKN deepSymNTK
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmid k]
    unfold frobInnerN frobInner
    rw [block2ToN_transpose, block2ToN_mul, Matrix.trace, Matrix.trace]
    rw [← Finset.sum_subset (s₁ := ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n))) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
      simp [block2ToN, Matrix.diag_apply, Fin.sum_univ_two]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hge : ¬ i.val < 2 := by
        have hne0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        have hne1 : i.val ≠ 1 := fun h => hi.2 (Fin.ext h)
        omega
      simp [block2ToN, Matrix.diag_apply, hge]
  · unfold deepSymNTKN
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hmid k]
    unfold frobInnerN
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · rw [hW_top j i hj hi, zero_mul]
    · simp [block2ToN, hj]
    · simp [block2ToN, hi]
    · simp [block2ToN, hi]

/-- **Universal All-Dimension `SPD(n)` (`n ≥ 2`), All-Depth `L ≥ 2` Nowhere-Mirror-Descent Theorem**:
For EVERY dimension `n ≥ 2`, EVERY finite depth `L = m + 1 ≥ 2`, and EVERY open set
`U ⊆ SymCoord n` containing at least one strictly positive-definite matrix `p₀`,
NO `C³` potential `ψ : SymCoord n → ℝ` can satisfy the inverse-NTK Hessian equation
`deepSymNTKN m S (D(∇ψ)(p) u) v = ⟪u, v⟫` on `U`! (Zero `n × n` IFT required!) -/
theorem deep_spdn_no_hessian_potential_on_open {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {U : Set (SymCoord n)} (hU_open : IsOpen U)
    {p₀ : SymCoord n} (hp₀_mem : p₀ ∈ U) (hp₀_spd : IsSymPDN (symMatOfCoord p₀)) :
    ¬ ∃ ψ : SymCoord n → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ p ∈ U, ∀ S : Matrix (Fin n) (Fin n) ℝ,
          Sᵀ = S → IsSymPDN S → S ^ (m + 1) = symMatOfCoord p →
          ∀ u v : SymCoord n,
            deepSymNTKN m S (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
              inner ℝ u v := by
  rintro ⟨ψ, hψ_cd, hψ_inv⟩
  have h0 : 0 < n := lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := lt_of_lt_of_le (by decide) hn
  let i0 : Fin n := ⟨0, h0⟩
  let i1 : Fin n := ⟨1, h1⟩
  -- Step 1: produce a strictly PD point `p ∈ U` with two distinct eigenvalues `d 0 ≠ d 1`
  have hex_ns : ∃ (p : SymCoord n) (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      p ∈ U ∧ Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ (∀ i, 0 < d i) ∧ d i0 ≠ d i1 ∧
      symMatOfCoord p = Q * Matrix.diagonal d * Qᵀ := by
    rcases real_symm_spectral hp₀_spd.1 with ⟨Q, d, hQ1, hQ2, hspec⟩
    have hd_pos : ∀ i, 0 < d i := fun i => isSymPDN_spectral_pos hp₀_spd hQ2 hspec i
    by_cases hall_eq : ∀ i j : Fin n, d i = d j
    · -- Scalar matrix `p₀ = c I_n`: perturb along `E_{00}` inside open `U`
      set c : ℝ := d i0
      have hc_pos : 0 < c := hd_pos i0
      have hp₀_mat : symMatOfCoord p₀ = Matrix.diagonal (fun _ => c) := by
        have hd_eq : Matrix.diagonal d = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; by_cases h : i = j <;> simp [h, c]
          exact hall_eq j i0
        rw [hspec, hd_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
        ext i j; by_cases h : i = j <;> simp [h]
      let e00 : SymCoord n := coordOfSymMat (Matrix.of fun i j => if i = i0 ∧ j = i0 then 1 else 0)
      have hcont : Continuous (fun ε : ℝ => p₀ + ε • e00) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : ∀ᶠ ε in nhds (0 : ℝ), p₀ + ε • e00 ∈ U :=
        hcont.continuousAt.eventually (by simpa using hU_open.mem_nhds hp₀_mem)
      rcases Metric.eventually_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ
      set d' : Fin n → ℝ := fun i => if i = i0 then c + ε else c
      refine ⟨p₀ + ε • e00, 1, d',
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ),
        by simp, by simp, fun i => by by_cases h : i = i0 <;> simp [d', h] <;> linarith,
        by
          have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
          simp [d', hne]; linarith,
        ?_⟩
      rw [symMatOfCoord_add, symMatOfCoord_smul, hp₀_mat,
        symMatOfCoord_coordOfSymMat (by ext i j; simp [and_comm])]
      ext i j
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, d']
      by_cases hij : i = j
      · subst hij; by_cases hi : i = i0 <;> simp [hi]
      · simp [hij]; intro hi hj; exact (hij (hi.trans hj.symm)).elim
    · -- Non-scalar: swap two indices with distinct eigenvalues into `(0, 1)`
      push_neg at hall_eq
      rcases hall_eq with ⟨a, b, hab⟩
      let σ : Equiv.Perm (Fin n) := (Equiv.swap a i0).trans (Equiv.swap (Equiv.swap a i0 b) i1)
      have hσ0 : σ a = i0 := by
        simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
        have hne : i0 ≠ Equiv.swap a i0 b := by
          intro heq
          have := congrArg (Equiv.swap a i0) heq
          simp only [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
          exact hab (by
            have h1' : a = b := this
            exact h1' ▸ rfl)
        have hne' : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
        exact Equiv.swap_apply_of_ne_of_ne hne hne'
      have hσ1 : σ b = i1 := by simp [σ]
      let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = σ.symm j then 1 else 0
      have hP1 : P * Pᵀ = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ i)]
        · simp only [Equiv.symm_apply_apply, if_true, one_mul]
          by_cases hij : i = j <;> simp [hij, eq_comm]
        · intro k _ hki
          have hne : i ≠ σ.symm k := fun h => hki (by rw [h, Equiv.apply_symm_apply])
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hP2 : Pᵀ * P = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp only [if_true, one_mul]
          by_cases hij : i = j <;> simp [hij, σ.symm.injective.eq_iff]
        · intro k _ hki
          simp [hki]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      set Q' := Q * P
      have hQ'1 : Q' * Q'ᵀ = 1 := by
        calc (Q * P) * (Q * P)ᵀ
            = Q * ((P * Pᵀ) * Qᵀ) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hP1, Matrix.one_mul, hQ1]
      have hQ'2 : Q'ᵀ * Q' = 1 := by
        calc (Q * P)ᵀ * (Q * P)
            = Pᵀ * ((Qᵀ * Q) * P) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hQ2, Matrix.one_mul, hP2]
      set d' : Fin n → ℝ := fun j => d (σ.symm j)
      have hdiag : P * Matrix.diagonal d' * Pᵀ = Matrix.diagonal d := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P,
          Matrix.of_apply, d']
        rw [Finset.sum_eq_single (σ i)]
        · rw [Finset.sum_eq_single (σ i)]
          · simp [Equiv.symm_apply_apply]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
          · intro k _ hki
            simp [hki]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro k _ hki
          rw [Finset.sum_eq_zero, zero_mul]
          intro l _
          have hne : i ≠ σ.symm k := fun h => hki (by rw [h, Equiv.apply_symm_apply])
          by_cases hlk : l = k
          · subst hlk; simp [hne]
          · simp [hlk]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      refine ⟨p₀, Q', d', hp₀_mem, hQ'1, hQ'2, fun i => hd_pos _, ?_, ?_⟩
      · have hne : d (σ.symm i0) ≠ d (σ.symm i1) := by
          rw [show σ.symm i0 = a by rw [← hσ0, Equiv.symm_apply_apply],
              show σ.symm i1 = b by rw [← hσ1, Equiv.symm_apply_apply]]
          exact hab
        exact hne
      · rw [hspec, ← hdiag]
        simp only [Q', Matrix.transpose_mul, Matrix.mul_assoc]
  -- Step 2: restrict `ψ` to the `2 × 2` spectral slice and contradict E14!
  rcases hex_ns with ⟨p, Q, d, hpU, hQ1, hQ2, hd_pos, hd_ne, hp_spec⟩
  have hL0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set g : ℝ := (d i0) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  set h : ℝ := (d i1) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hg : 0 < g := Real.rpow_pos_of_pos (hd_pos i0) _
  have hh : 0 < h := Real.rpow_pos_of_pos (hd_pos i1) _
  have hrpow_inv : ∀ i : Fin n, ((d i) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^ (m + 1) = d i := fun i => by
    calc ((d i) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^ (m + 1)
        = ((d i) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^ ((m + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = d i ^ ((((m + 1 : ℕ) : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul (le_of_lt (hd_pos i)) _ _).symm
      _ = d i := by rw [inv_mul_cancel₀ hL0, Real.rpow_one]
  have hne_gh : g ≠ h := fun heq =>
    hd_ne (by rw [← hrpow_inv i0, ← hrpow_inv i1]; exact congrArg (· ^ (m + 1)) heq)
  set s_tail : Fin n → ℝ := fun i => (d i) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] SymCoord n := (conjSymNCLM Q).comp (linEmbed2ToNCLM hn)
  let adjT : SymCoord n →L[ℝ] EuclideanSpace ℝ (Fin 3) := (projNTo2CLM hn).comp (conjSymNCLM Qᵀ)
  let cShift : SymCoord n := conjSymNCLM Q (tailVec d)
  let φ : EuclideanSpace ℝ (Fin 3) → SymCoord n := fun z => T z + cShift
  have hadj : ∀ x y, inner ℝ (adjT x) y = inner ℝ x (T y) := fun x y => by
    change inner ℝ (projNTo2CLM hn (conjSymNCLM Qᵀ x)) y =
      inner ℝ x (conjSymNCLM Q (linEmbed2ToNCLM hn y))
    rw [projNTo2CLM_adjoint hn, conjSymNCLM_adjoint hQ1 hQ2]
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
  have hy₀_spd : isSPD2 y₀ := by
    refine ⟨pow_pos hg _, pow_pos hh _, ?_⟩
    simp [y₀]; nlinarith [mul_pos (pow_pos hg (m + 1)) (pow_pos hh (m + 1))]
  have hφ_y₀ : φ y₀ = p := by
    have hm_eq : symMatOfCoord (φ y₀) = symMatOfCoord p := by
      have hlin : φ y₀ = conjSymNCLM Q (linEmbed2ToNCLM hn y₀ + tailVec d) := by
        simp [φ, T, cShift, map_add]
      rw [hlin, symMatOfCoord_conjSymNCLM, symMatOfCoord_linEmbed_add_tail, hp_spec]
      congr 2; ext i j
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · have hi' : i.val = 0 ∨ i.val = 1 := by omega
        have hj' : j.val = 0 ∨ j.val = 1 := by omega
        rcases hi' with hi0 | hi1 <;> rcases hj' with hj0 | hj1
        · have hi_eq : i = i0 := Fin.ext hi0; have hj_eq : j = i0 := Fin.ext hj0
          rw [hi_eq, hj_eq]; simp [block2ToN, sym2Mat, y₀, i0, Matrix.diagonal_apply_eq]
          exact hrpow_inv i0
        · have hi_eq : i = i0 := Fin.ext hi0; have hj_eq : j = i1 := Fin.ext hj1
          rw [hi_eq, hj_eq]; simp [block2ToN, sym2Mat, y₀, i0, i1, Fin.ext_iff]
        · have hi_eq : i = i1 := Fin.ext hi1; have hj_eq : j = i0 := Fin.ext hj0
          rw [hi_eq, hj_eq]; simp [block2ToN, sym2Mat, y₀, i0, i1, Fin.ext_iff]
        · have hi_eq : i = i1 := Fin.ext hi1; have hj_eq : j = i1 := Fin.ext hj1
          rw [hi_eq, hj_eq]; simp [block2ToN, sym2Mat, y₀, i1, Matrix.diagonal_apply_eq]
          exact hrpow_inv i1
      · have hne : i ≠ j := fun heq => hj (heq ▸ hi)
        simp [block2ToN, hi, hj, hne]
      · have hne : i ≠ j := fun heq => hi (heq ▸ hj)
        simp [block2ToN, hi, hne]
      · by_cases hij : i = j
        · subst hij; simp [block2ToN, hi]
        · simp [block2ToN, hi, hij]
    simpa only [coordOfSymMat_symMatOfCoord] using congrArg coordOfSymMat hm_eq
  set ψ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ψ (φ z)
  have hφ_cont : Continuous φ := T.continuous.add continuous_const
  have hU_ev : ∀ᶠ z in nhds y₀, φ z ∈ U :=
    hφ_cont.continuousAt.eventually (by rw [hφ_y₀]; exact hU_open.mem_nhds hpU)
  have hspd_ev : ∀ᶠ z in nhds y₀, isSPD2 z := isOpen_isSPD2.mem_nhds hy₀_spd
  have hgK_ev : ∀ᶠ z in nhds y₀, deepBalancedG m z * deepBalancedK m z = 1 :=
    (deepBalancedK_regular_at_diag m hg hh).2.2.1
  have hψ₂_cd : ContDiffAt ℝ 3 ψ₂ y₀ :=
    (hψ_cd.contDiffAt (by rw [hφ_y₀]; exact hU_open.mem_nhds hpU)).comp y₀
      (T.contDiff.add contDiff_const).contDiffAt
  refine deep_spd2_no_local_hessian_potential hm hg hh hne_gh ⟨ψ₂, hψ₂_cd, ?_⟩
  filter_upwards [hU_ev, hspd_ev, hgK_ev] with z hzU hz_spd hgKz
  -- Build the strictly PD `(m + 1)`-th root `S = Q block(S₂, s_tail) Qᵀ` of `symMatOfCoord (φ z)`
  rcases exists_unique_spd_sym2PowMap m hz_spd with ⟨w₂, ⟨hw₂_spd, hw₂_map⟩, _⟩
  set S₂ : Matrix (Fin 2) (Fin 2) ℝ := sym2Mat w₂
  have hS₂_pd : IsSymPDN S₂ := (isSPD2_iff_isSymPDN w₂).mp hw₂_spd
  have hS₂_pow : S₂ ^ (m + 1) = sym2Mat z := by rw [← sym2Mat_sym2PowMap m w₂, hw₂_map]
  set Sblk : Matrix (Fin n) (Fin n) ℝ := block2ToN hn S₂ s_tail
  have hSblk_pd : IsSymPDN Sblk := by
    refine ⟨by rw [block2ToN_transpose, hS₂_pd.1], fun v hv => ?_⟩
    set v₂ : Fin 2 → ℝ := ![v i0, v i1]
    have hquad : dotProduct v (Sblk.mulVec v) =
        dotProduct v₂ (S₂.mulVec v₂) +
          ∑ i : Fin n, if i.val < 2 then 0 else s_tail i * v i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Sblk, block2ToN, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [i0, i1, Fin.ext_iff], Finset.mem_univ i1⟩)]
      have htail :
          ∑ i ∈ (Finset.univ.erase i0).erase i1,
            v i * ∑ j : Fin n, (if hi : i.val < 2 then
              if hj : j.val < 2 then S₂ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
              else if i = j then s_tail i else 0) * v j =
          ∑ i : Fin n, if i.val < 2 then 0 else s_tail i * v i ^ 2 := by
        rw [← Finset.sum_subset (s₁ := (Finset.univ.erase i0).erase i1) (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun i hi_mem => ?_
          have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi_mem).1
          have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi_mem).2).1
          have hge : ¬ i.val < 2 := by
            have hv0 : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
            have hv1 : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
            omega
          simp only [if_neg hge, dif_neg hge]
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro i _ hi_not
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hi_not
          rcases hi_not with rfl | rfl <;> simp [i0, i1]
      have htop_sum : ∀ (idx : Fin n) (hidx : idx.val < 2),
          ∑ j : Fin n, (if hj : j.val < 2 then S₂ ⟨idx.val, hidx⟩ ⟨j.val, hj⟩ else 0) * v j =
          S₂ ⟨idx.val, hidx⟩ 0 * v i0 + S₂ ⟨idx.val, hidx⟩ 1 * v i1 := fun idx hidx => by
        rw [← Finset.sum_subset (s₁ := ({i0, i1} : Finset (Fin n))) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [i0, i1, Fin.ext_iff]), Finset.sum_singleton]
          simp [i0, i1]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hge : ¬ j.val < 2 := by
            have hne0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
            have hne1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
            omega
          simp [hge]
      have hi0_lt : i0.val < 2 := by change 0 < 2; decide
      have hi1_lt : i1.val < 2 := by change 1 < 2; decide
      simp only [htail, dif_pos hi0_lt, dif_pos hi1_lt]
      rw [htop_sum i0 hi0_lt, htop_sum i1 hi1_lt]
      simp [v₂, i0, i1, Fin.sum_univ_two]; ring
    rw [hquad]
    have htail_nn : 0 ≤ ∑ i : Fin n, if i.val < 2 then 0 else s_tail i * v i ^ 2 :=
      Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (hd_pos i) _)) (sq_nonneg _)
    by_cases hv2 : v₂ = 0
    · have hex : ∃ i : Fin n, ¬ i.val < 2 ∧ v i ≠ 0 := by
        by_contra hall; push_neg at hall
        apply hv; ext i
        by_cases hi : i.val < 2
        · have hi' : i = i0 ∨ i = i1 := by
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0' | h1'
            · exact Or.inl (Fin.ext h0')
            · exact Or.inr (Fin.ext h1')
          rcases hi' with rfl | rfl
          · exact congrFun hv2 0
          · exact congrFun hv2 1
        · exact hall i (not_lt.mp hi)
      rcases hex with ⟨is, his, hvis⟩
      have ht_pos : 0 < ∑ i : Fin n, if i.val < 2 then 0 else s_tail i * v i ^ 2 :=
        Finset.sum_pos' (fun i _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (hd_pos i) _)) (sq_nonneg _))
          ⟨is, Finset.mem_univ is, by
            rw [if_neg his]
            exact mul_pos (Real.rpow_pos_of_pos (hd_pos is) _) (sq_pos_of_ne_zero hvis)⟩
      rw [hv2, Matrix.mulVec_zero, dotProduct_zero, zero_add]
      exact ht_pos
    · linarith [hS₂_pd.2 v₂ hv2]
  set S : Matrix (Fin n) (Fin n) ℝ := Q * Sblk * Qᵀ
  have hS_pd : IsSymPDN S := isSymPDN_conj_orth hQ1 hSblk_pd
  have hS_pow : S ^ (m + 1) = symMatOfCoord (φ z) := by
    rw [e15_conj_orth_pow hQ1 hQ2, block2ToN_pow, hS₂_pow,
      show (fun i => s_tail i ^ (m + 1)) = d from funext hrpow_inv]
    have hlin : φ z = conjSymNCLM Q (linEmbed2ToNCLM hn z + tailVec d) := by
      simp [φ, T, cShift, map_add]
    rw [hlin, symMatOfCoord_conjSymNCLM, symMatOfCoord_linEmbed_add_tail]
  -- Verify `deepBalancedK m z * H₂ = 1` via block splitting!
  set H₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r s => inner ℝ (stdE r) (fderiv ℝ (gradient ψ₂) z (stdE s))
  have hKH : deepBalancedK m z * H₂ = 1 := by
    ext a b
    have hψ_z : ContDiffAt ℝ 2 ψ (φ z) :=
      (hψ_cd.contDiffAt (hU_open.mem_nhds hzU)).of_le (by norm_num)
    set w : SymCoord n := fderiv ℝ (gradient ψ) (φ z) (T (stdE b))
    have hpull_e : ∀ r : Fin 3,
        H₂ r b = inner ℝ (projNTo2CLM hn (conjSymNCLM Qᵀ w)) (stdE r) := fun r => by
      have hp := inner_fderiv_gradient_comp_affine hadj cShift hψ_z (stdE b) (stdE r)
      change inner ℝ (stdE r) (fderiv ℝ (gradient ψ₂) z (stdE b)) = _
      rw [hp, real_inner_comm, ← hadj]; rfl
    set w₂ : EuclideanSpace ℝ (Fin 3) := projNTo2CLM hn (conjSymNCLM Qᵀ w)
    have hinv_eq := hψ_inv (φ z) hzU S hS_pd.1 hS_pd hS_pow (T (stdE b)) (T (stdE a))
    rw [show inner ℝ (T (stdE b)) (T (stdE a)) = if a = b then 1 else 0 by
      rw [← hadj]
      have hproj_id : adjT (T (stdE b)) = stdE b := by
        change projNTo2CLM hn (conjSymNCLM Qᵀ (conjSymNCLM Q (linEmbed2ToNCLM hn (stdE b)))) = stdE b
        have hc : conjSymNCLM Qᵀ (conjSymNCLM Q (linEmbed2ToNCLM hn (stdE b))) =
            linEmbed2ToNCLM hn (stdE b) := by
          have hm : symMatOfCoord (conjSymNCLM Qᵀ (conjSymNCLM Q (linEmbed2ToNCLM hn (stdE b)))) =
              symMatOfCoord (linEmbed2ToNCLM hn (stdE b)) := by
            rw [symMatOfCoord_conjSymNCLM, symMatOfCoord_conjSymNCLM, Matrix.transpose_transpose]
            calc Qᵀ * (Q * symMatOfCoord (linEmbed2ToNCLM hn (stdE b)) * Qᵀ) * Q
                = (Qᵀ * Q) * symMatOfCoord (linEmbed2ToNCLM hn (stdE b)) * (Qᵀ * Q) := by
                    simp only [Matrix.mul_assoc]
              _ = symMatOfCoord (linEmbed2ToNCLM hn (stdE b)) := by
                    rw [hQ2, Matrix.one_mul, Matrix.mul_one]
          simpa only [coordOfSymMat_symMatOfCoord] using congrArg coordOfSymMat hm
        rw [hc]; ext r; fin_cases r <;> simp [projNTo2CLM, linEmbed2ToNCLM, stdE]
      rw [hproj_id]; simp [stdE, PiLp.inner_apply]
      fin_cases a <;> fin_cases b <;> norm_num] at hinv_eq
    set Wblk : Matrix (Fin n) (Fin n) ℝ :=
      symMatOfCoord (conjSymNCLM Qᵀ w) - block2ToN hn (sym2Mat w₂) 0
    have hW_top : ∀ i j : Fin n, i.val < 2 → j.val < 2 → Wblk i j = 0 := by
      intro i j hi hj
      have hi' : i.val = 0 ∨ i.val = 1 := by omega
      have hj' : j.val = 0 ∨ j.val = 1 := by omega
      have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      rcases hi' with hi0 | hi1 <;> rcases hj' with hj0 | hj1
      · have : i = i0 := Fin.ext hi0; have : j = i0 := Fin.ext hj0; subst_vars
        simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i0]
      · have : i = i0 := Fin.ext hi0; have : j = i1 := Fin.ext hj1; subst_vars
        have hle : i0 ≤ i1 := Fin.le_def.mpr (Nat.zero_le 1)
        have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
        simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i0, i1, hle, hne]
      · have : i = i1 := Fin.ext hi1; have : j = i0 := Fin.ext hj0; subst_vars
        have hnot : ¬ i1 ≤ i0 := by rw [Fin.le_def]; change ¬ (1 ≤ 0); decide
        simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i0, i1, hnot]
      · have : i = i1 := Fin.ext hi1; have : j = i1 := Fin.ext hj1; subst_vars
        simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i1]
    have hntk_orth : ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
        deepSymNTKN m S (Q * A * Qᵀ) (Q * B * Qᵀ) = deepSymNTKN m Sblk A B := fun A B => by
      unfold deepSymNTKN
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS2 : S * S = Q * (Sblk * Sblk) * Qᵀ := by
        calc (Q * Sblk * Qᵀ) * (Q * Sblk * Qᵀ)
            = Q * (Sblk * ((Qᵀ * Q) * Sblk)) * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = Q * (Sblk * Sblk) * Qᵀ := by rw [hQ2, Matrix.one_mul]
      rw [hS2, e15_conj_orth_pow hQ1 hQ2, e15_conj_orth_pow hQ1 hQ2]
      have hprod :
          (Q * (Sblk * Sblk) ^ (m - k.val) * Qᵀ) * (Q * B * Qᵀ) *
            (Q * (Sblk * Sblk) ^ k.val * Qᵀ) =
          Q * ((Sblk * Sblk) ^ (m - k.val) * B * (Sblk * Sblk) ^ k.val) * Qᵀ := by
        calc (Q * (Sblk * Sblk) ^ (m - k.val) * Qᵀ) * (Q * B * Qᵀ) *
              (Q * (Sblk * Sblk) ^ k.val * Qᵀ)
            = Q * ((Sblk * Sblk) ^ (m - k.val) * ((Qᵀ * Q) * (B * ((Qᵀ * Q) *
                (Sblk * Sblk) ^ k.val)))) * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = Q * ((Sblk * Sblk) ^ (m - k.val) * B * (Sblk * Sblk) ^ k.val) * Qᵀ := by
                rw [hQ2]; simp only [Matrix.one_mul, Matrix.mul_assoc]
      rw [hprod, frobInnerN_conj_orth hQ2]
    have hw_eq : symMatOfCoord w = Q * (block2ToN hn (sym2Mat w₂) 0 + Wblk) * Qᵀ := by
      simp only [Wblk, add_sub_cancel, symMatOfCoord_conjSymNCLM, Matrix.transpose_transpose]
      calc symMatOfCoord w
          = (Q * Qᵀ) * symMatOfCoord w * (Q * Qᵀ) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * symMatOfCoord w * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    have hTa_eq : symMatOfCoord (T (stdE a)) = Q * block2ToN hn (sym2Mat (stdE a)) 0 * Qᵀ := by
      change symMatOfCoord (conjSymNCLM Q (linEmbed2ToNCLM hn (stdE a))) = _
      rw [symMatOfCoord_conjSymNCLM, symMatOfCoord_linEmbed2ToN]; rfl
    rw [hw_eq, hTa_eq, hntk_orth] at hinv_eq
    have hadd_ntk :
        deepSymNTKN m Sblk (block2ToN hn (sym2Mat w₂) 0 + Wblk)
          (block2ToN hn (sym2Mat (stdE a)) 0) =
        deepSymNTKN m Sblk (block2ToN hn (sym2Mat w₂) 0) (block2ToN hn (sym2Mat (stdE a)) 0) +
        deepSymNTKN m Sblk Wblk (block2ToN hn (sym2Mat (stdE a)) 0) := by
      unfold deepSymNTKN
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold frobInnerN; rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    rcases deepSymNTKN_block_split hn m S₂ (sym2Mat w₂) (sym2Mat (stdE a)) s_tail Wblk hW_top
      with ⟨hmain, hzero⟩
    rw [hadd_ntk, hmain, hzero, add_zero] at hinv_eq
    have hK_eq := deepBalancedK_eq_deepSymNTK m S₂ z hS₂_pd.1 hS₂_pow w₂ (stdE a)
    rw [← hK_eq] at hinv_eq
    have hw₂_coord : ∀ r : Fin 3, w₂ r = H₂ r b := fun r => by
      rw [hpull_e r, real_inner_comm, inner_stdE_left]
    have hKsym_all : ∀ r : Fin 3, deepBalancedK m z a r = deepBalancedK m z r a := fun r => by
      have ht : deepBalancedK m z r a = deepBalancedK m z a r := by
        simpa only [Matrix.transpose_apply] using
          congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a r) (e15_deepBalancedK_symm m z)
      exact ht.symm
    calc (deepBalancedK m z * H₂) a b
        = ∑ r : Fin 3, deepBalancedK m z a r * H₂ r b := by rw [Matrix.mul_apply]
      _ = ∑ r : Fin 3, w₂ r * deepBalancedK m z r a := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hKsym_all r, ← hw₂_coord r, mul_comm]
      _ = dotProduct w₂.ofLp ((deepBalancedK m z).mulVec (stdE a).ofLp) := by
            fin_cases a <;> simp [dotProduct, Matrix.mulVec, stdE, Fin.sum_univ_three]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
            rw [hinv_eq, Matrix.one_apply]
  have hH_eq : H₂ = deepBalancedG m z := by
    calc H₂ = (deepBalancedG m z * deepBalancedK m z) * H₂ := by rw [hgKz, Matrix.one_mul]
      _ = deepBalancedG m z * (deepBalancedK m z * H₂) := by simp only [Matrix.mul_assoc]
      _ = deepBalancedG m z := by rw [hKH, Matrix.mul_one]
  intro i j
  have hji : deepBalancedG m z j i = H₂ j i :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i) hH_eq.symm
  have hgsym_z : deepBalancedG m z i j = deepBalancedG m z j i :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i) (e15_deepBalancedG_symm m z hgKz)
  rw [hgsym_z, hji]
  simp [H₂]

/-- **Non-Vacuity Check at `L = 1` (`m = 0`)**:
For every dimension `n : ℕ`, the quadratic potential `ψ(p) = ½ ‖p‖²` is globally `C^∞` and
satisfies the exact inverse-NTK Hessian equation of `deep_spdn_no_hessian_potential_on_open`! -/
theorem deep_spdn_l1_hessian_nonvacuity (n : ℕ) :
    let ψ : SymCoord n → ℝ := fun p => (2⁻¹ : ℝ) * inner ℝ p p
    ContDiffOn ℝ 3 ψ Set.univ ∧
    ∀ p ∈ Set.univ, ∀ S : Matrix (Fin n) (Fin n) ℝ,
      Sᵀ = S → IsSymPDN S → S ^ 1 = symMatOfCoord p →
      ∀ u v : SymCoord n,
        deepSymNTKN 0 S (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
          inner ℝ u v := by
  intro ψ
  have hcd : ContDiff ℝ ⊤ ψ :=
    contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  refine ⟨(hcd.of_le (by simp)).contDiffOn, fun p _ S _ _ _ u v => ?_⟩
  have hgrad : gradient ψ = id := by
    funext x
    have hgr : HasGradientAt ψ x x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (2⁻¹ : ℝ)
      refine hfd.congr_fderiv ?_
      ext w
      change (2⁻¹ : ℝ) * (inner ℝ x w + inner ℝ w x) = inner ℝ x w
      rw [real_inner_comm w x]; ring
    exact hgr.gradient
  rw [hgrad, (hasFDerivAt_id p).fderiv, ContinuousLinearMap.id_apply]
  simp [deepSymNTKN, symMatOfCoord_frobInnerN]

end TheoryLab.NNSubRiemannian
