import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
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
import TheoryLab.NNSubRiemannian.E15UniversalSpdNoMirror

/-!
# E16: Scalar-Imbalance `L = 2` Matrix Arcsinh Phase Transition & Global `Sym(n)` Nowhere-Mirror-Descent

Extends `E12`–`E15` beyond balanced (`C = 0`) and positive-definite (`SPD(n)`) regimes to **all of
`Sym(n)`** (including `P = 0` and indefinite matrices!) for scalar-imbalance 2-layer factorizations
`W₁ W₀ = P`, `W₀ W₀ᵀ - W₁ᵀ W₁ = c I_n`:

1. **Exact All-Dimension `L = 2` Scalar-Imbalance NTK Identification & Universal Existence**:
   - `l2_scalar_imbalance_sq_identities`: for any `n : ℕ`, any `c : ℝ` (`c > 0`, `c = 0`, or `c < 0`),
     and any square `W = ![W₀, W₁]` with `deepImbalance W 0 = c • 1` and symmetric `P = W₁ W₀`:
     `(2 G_L + c I)² = 4 P² + c² I`, `(2 G_R - c I)² = 4 P² + c² I`, and both `2 G_L + c I` and
     `2 G_R - c I` are symmetric PSD (zero symmetry or commutativity assumptions on `W₀, W₁`).
   - `unbal_l2_ntk_eq_arcsinhFormN`: via `E14.sym_psd_pow_inj`, `2 G_L + c I = M`, `2 G_R - c I = M`,
     and `deepNTK2 W U V = ½ ⟨U, M V + V M⟩_F` where `M = √(4 P² + c² I)`.
   - `unbal_l2_exists_factorization`: every `P ∈ Sym(n)` (including `P = 0` and indefinite `P`)
     admits an exact `L = 2` scalar-imbalance factorization for every `c ∈ ℝ`.
2. **Global `O(2)`-Equivariant Matrix Arcsinh Metric `(arcsinhK c, arcsinhG c)` on ALL of `Sym(2)`**:
   - `deepSymRoot_differentiableAt_spd2`: upgrades `E14.deepSymRoot_hasFDerivAt_diag` to all of
     `SPD(2)` via `O(2)` equivariance (zero new IFT!).
   - Composing `4 P² + c² I₂ ∈ SPD(2)` with `deepSymRoot 1` yields globally differentiable,
     `O(2)`-equivariant, strictly positive-definite, two-sided invertible `(arcsinhK c, arcsinhG c)`
     on **all** of `ℝ³` for every `c > 0`.
3. **Exact Codazzi Formula, Full `Sym(2)` Dichotomy & Lazy-to-Rich Phase Transition**:
   - `arcsinhG_codazzi_diag_exact`: for all `c > 0` and all `a, b ∈ ℝ` (incl. `0`, `< 0`, `a = -b`),
     `∂₂ g₂₀ - ∂₀ g₂₂ = 4 (a - b) / (s_c(a) (s_c(a) + s_c(b))²)` where `s_c(x) = √(4 x² + c²)`.
   - `arcsinhG_scalar_codazzi_all_zero` & `arcsinhG_codazzi_flat_iff_scalar`: complete `iff` on all
     of `Sym(2)` (all 27 Codazzi differences vanish iff `P = a I₂`).
   - `arcsinh_codazzi_lazy_decay`: `|obs| ≤ |a - b| / c³ → 0` as `c → ∞`.
   - `arcsinh_codazzi_rich_limit`: `obs → (a - b) / (2 a (a + b)²)` as `c → 0⁺` for `a, b > 0`
     (recovering `E12`'s Bures-Wasserstein obstruction).
   - `arcsinh_codazzi_c3_witnesses`: exact Pythagorean witnesses at `c = 3` (`diag(2, 0) → 1/40`,
     isotropic-`K` indefinite `diag(2, -2) → 4/125`, `diag(2, 2) → 0`, `diag(0, 0) → 0`).
4. **Global Nowhere-Mirror-Descent on ALL of `Sym(n)` (`n ≥ 2`, ANY `c ≠ 0`)**:
   - `arcsinh_sym2_nowhere_hessian_potential` & `arcsinh_symn_no_hessian_potential_on_open`:
     NO non-empty open set `U ⊆ SymCoord n` (no SPD requirement — works around `P = 0` and
     indefinite matrices!) admits a `C³` static mirror-descent potential.
   - `unbal_l2_symn_nowhere_mirror_descent`: direct `E05.deepNTK2` factorization corollary for all
     `n ≥ 2` and all `c ≠ 0`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 0. Shared Definitions & Small Matrix Helpers -/

/-- Scalar arcsinh curvature factor `s_c(x) = √(4 x² + c²)`. -/
noncomputable def arcsinhScale (c x : ℝ) : ℝ :=
  Real.sqrt (4 * x ^ 2 + c ^ 2)

/-- Symmetrized Lyapunov / arcsinh bilinear form `½ ⟨U, M V + V M⟩_F` in any dimension `n`. -/
noncomputable def arcsinhFormN {n : ℕ} (M U V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (2⁻¹ : ℝ) * frobInnerN U (M * V + V * M)

lemma arcsinhScale_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < arcsinhScale c x := by
  unfold arcsinhScale
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg x, sq_pos_of_pos hc])

lemma arcsinhScale_ge {c : ℝ} (hc : 0 < c) (x : ℝ) : c ≤ arcsinhScale c x := by
  unfold arcsinhScale
  calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq (le_of_lt hc)).symm
    _ ≤ Real.sqrt (4 * x ^ 2 + c ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

lemma arcsinhScale_sq (c x : ℝ) : (arcsinhScale c x) ^ 2 = 4 * x ^ 2 + c ^ 2 := by
  unfold arcsinhScale
  exact Real.sq_sqrt (by nlinarith [sq_nonneg x, sq_nonneg c])

private lemma e16_conj_orth_mul {n : ℕ} {Q A B : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) :
    (Q * A * Qᵀ) * (Q * B * Qᵀ) = Q * (A * B) * Qᵀ := by
  calc (Q * A * Qᵀ) * (Q * B * Qᵀ)
      = Q * (A * ((Qᵀ * Q) * B)) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (A * B) * Qᵀ := by rw [hQ2, Matrix.one_mul]

private lemma e16_sym2Mat_add (u v : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat (u + v) = sym2Mat u + sym2Mat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, add_div]

private lemma e16_sym2Mat_smul (t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat (t • u) = t • sym2Mat u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, mul_div_assoc]

private lemma e16_frobInnerN_add_right {n : ℕ} (A B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobInnerN A (B₁ + B₂) = frobInnerN A B₁ + frobInnerN A B₂ := by
  unfold frobInnerN; rw [Matrix.mul_add, Matrix.trace_add]

private lemma e16_frobInnerN_smul_right {n : ℕ} (t : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInnerN A (t • B) = t * frobInnerN A B := by
  unfold frobInnerN; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma e16_frobInnerN_conj_orth {n : ℕ} {Q A B : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) :
    frobInnerN (Q * A * Qᵀ) (Q * B * Qᵀ) = frobInnerN A B := by
  unfold frobInnerN
  have ht : (Q * A * Qᵀ)ᵀ = Q * Aᵀ * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [ht, e16_conj_orth_mul hQ2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]

private lemma e16_arcsinhFormN_conj_orth {n : ℕ} {Q M U V : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) :
    arcsinhFormN (Q * M * Qᵀ) (Q * U * Qᵀ) (Q * V * Qᵀ) = arcsinhFormN M U V := by
  unfold arcsinhFormN
  congr 1
  rw [e16_conj_orth_mul hQ2, e16_conj_orth_mul hQ2,
    show Q * (M * V) * Qᵀ + Q * (V * M) * Qᵀ = Q * (M * V + V * M) * Qᵀ by
      rw [Matrix.mul_add, Matrix.add_mul]]
  exact e16_frobInnerN_conj_orth hQ2

private lemma e16_arcsinhFormN_symm {n : ℕ} {M U V : Matrix (Fin n) (Fin n) ℝ}
    (_hM : Mᵀ = M) (hU : Uᵀ = U) (hV : Vᵀ = V) :
    arcsinhFormN M U V = arcsinhFormN M V U := by
  unfold arcsinhFormN frobInnerN
  congr 1
  rw [hU, hV, Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
  have h1 : (U * (M * V)).trace = (V * (U * M)).trace := by
    calc (U * (M * V)).trace
        = ((U * M) * V).trace := by rw [Matrix.mul_assoc]
      _ = (V * (U * M)).trace := Matrix.trace_mul_comm _ _
  have h2 : (U * (V * M)).trace = (V * (M * U)).trace := by
    calc (U * (V * M)).trace
        = ((U * V) * M).trace := by rw [Matrix.mul_assoc]
      _ = (M * (U * V)).trace := Matrix.trace_mul_comm _ _
      _ = ((M * U) * V).trace := by rw [Matrix.mul_assoc]
      _ = (V * (M * U)).trace := Matrix.trace_mul_comm _ _
  rw [h1, h2, add_comm]

private lemma e16_isSymPDN_conj_orth {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hA : IsSymPDN A) : IsSymPDN (Q * A * Qᵀ) := by
  refine ⟨by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.1, Matrix.mul_assoc],
    fun v hv => ?_⟩
  set u : Fin n → ℝ := Qᵀ.mulVec v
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

private lemma e16_isSymPSD_of_isSymPDN {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymPDN A) :
    IsSymPSD A :=
  ⟨hA.1, fun v => if h : v = 0 then by simp [h] else le_of_lt (hA.2 v h)⟩

private lemma e16_isSymPDN_spectral_pos {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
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

private lemma e16_conj_orth_pow {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (k : ℕ) :
    (Q * A * Qᵀ) ^ k = Q * A ^ k * Qᵀ := by
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one]; exact hQ1.symm
  | succ k ih =>
      rw [pow_succ, ih, e16_conj_orth_mul hQ2, ← pow_succ]

private lemma e16_diagonal_pow {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    (Matrix.diagonal d) ^ k = Matrix.diagonal (fun i => d i ^ k) := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; congr 1

private lemma e16_dot_gram_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    dotProduct v ((Aᵀ * A).mulVec v) = dotProduct (A.mulVec v) (A.mulVec v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : Matrix.vecMul v Aᵀ = A.mulVec v := by
    ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [h]

private lemma e16_dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma e16_dot_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hv (funext hall)
  rcases hex with ⟨i0, hi0⟩
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
    ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩

private lemma e16_adj3_mul_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : adj3 M * M = det3 M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adj3, det3] <;> ring

private lemma e16_mul_adj3_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : M * adj3 M = det3 M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adj3, det3] <;> ring

private lemma e16_inv3_mul_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : det3 M ≠ 0) :
    inv3 M * M = 1 := by
  unfold inv3
  rw [Matrix.smul_mul, e16_adj3_mul_eq, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma e16_mul_inv3_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : det3 M ≠ 0) :
    M * inv3 M = 1 := by
  unfold inv3
  rw [Matrix.mul_smul, e16_mul_adj3_eq, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma e16_det3_eq_det (M : Matrix (Fin 3) (Fin 3) ℝ) : det3 M = M.det := by
  rw [Matrix.det_fin_three]; unfold det3; ring

/-! ### 1. Exact All-Dimension `L = 2` Scalar-Imbalance NTK Identification & Universal Existence -/

private lemma e16_gram_shift_psd_of_pos {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 < c) (h : A * Aᵀ - Bᵀ * B = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsSymPSD ((2 : ℝ) • (Aᵀ * A) - c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hsym : ((2 : ℝ) • (Aᵀ * A) - c • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      (2 : ℝ) • (Aᵀ * A) - c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
  refine ⟨hsym, fun u => ?_⟩
  have hAA : A * Aᵀ = Bᵀ * B + c • (1 : Matrix (Fin n) (Fin n) ℝ) := eq_add_of_sub_eq' h
  have hinj : Function.Injective (Aᵀ).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hq : dotProduct v ((A * Aᵀ).mulVec v) = 0 := by
      have h1 : dotProduct v ((A * Aᵀ).mulVec v) = dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) := by
        simpa only [Matrix.transpose_transpose] using e16_dot_gram_self Aᵀ v
      rw [h1]; change dotProduct ((Aᵀ).mulVecLin v) ((Aᵀ).mulVecLin v) = 0
      rw [hv, dotProduct_zero]
    rw [hAA, Matrix.add_mulVec, dotProduct_add, e16_dot_gram_self,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    linarith [e16_dot_self_nonneg (B.mulVec v), mul_pos hc (e16_dot_self_pos hne)]
  have hsurj : Function.Surjective (Aᵀ).mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  rcases hsurj u with ⟨v, hv⟩
  have hu : u = Aᵀ.mulVec v := hv.symm
  set G : Matrix (Fin n) (Fin n) ℝ := Bᵀ * B
  have hGt : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hquad :
      dotProduct u ((Aᵀ * A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec u) =
        dotProduct (G.mulVec v) (G.mulVec v) + c * dotProduct (B.mulVec v) (B.mulVec v) := by
    rw [hu, Matrix.dotProduct_mulVec]
    have hvm : Matrix.vecMul (Aᵀ.mulVec v) (Aᵀ * A - c • 1) =
        Matrix.vecMul v (A * (Aᵀ * A - c • 1)) := by
      ext j
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      calc ∑ i, (∑ k, Aᵀ i k * v k) * (Aᵀ * A - c • 1) i j
          = ∑ k, v k * ∑ i, A k i * (Aᵀ * A - c • 1) i j := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Matrix.transpose_apply]; ring
        _ = ∑ k, v k * (A * (Aᵀ * A - c • 1)) k j := by rfl
    rw [hvm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hmat : A * (Aᵀ * A - c • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = G * G + c • G := by
      calc A * (Aᵀ * A - c • 1) * Aᵀ
          = (A * Aᵀ) * (A * Aᵀ) - c • (A * Aᵀ) := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (G + c • 1) * (G + c • 1) - c • (G + c • 1) := by rw [hAA]
        _ = G * G + c • G := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul]
              abel
    rw [hmat, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    · have := e16_dot_gram_self G v; rwa [hGt] at this
    · rw [e16_dot_gram_self]
  have hsplit :
      dotProduct u (((2 : ℝ) • (Aᵀ * A) - c • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec u) =
        dotProduct (A.mulVec u) (A.mulVec u) +
          dotProduct u ((Aᵀ * A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec u) := by
    rw [show (2 : ℝ) • (Aᵀ * A) - c • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Aᵀ * A + (Aᵀ * A - c • 1) by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    rw [Matrix.add_mulVec, dotProduct_add, e16_dot_gram_self]
  rw [hsplit, hquad]
  have hc_nn : 0 ≤ c * dotProduct (B.mulVec v) (B.mulVec v) :=
    mul_nonneg (le_of_lt hc) (e16_dot_self_nonneg _)
  linarith [e16_dot_self_nonneg (A.mulVec u), e16_dot_self_nonneg (G.mulVec v)]

/-- **Exact All-Dimension `L = 2` Scalar-Imbalance Algebraic & PSD Identities**:
For any `n : ℕ`, any `c : ℝ` (`c > 0`, `c = 0`, or `c < 0`), and any square 2-layer weights
`W = ![W₀, W₁]` with `deepImbalance W 0 = c • 1` and symmetric product `P = W₁ W₀`,
both `2 G_L + c I` and `2 G_R - c I` are symmetric PSD and square to `4 P² + c² I`!
Zero symmetry or commutativity assumptions on `W₀, W₁`. -/
theorem l2_scalar_imbalance_sq_identities {n : ℕ} (c : ℝ)
    (W : DeepWeights 2 (fun _ => n) ℝ)
    (hC : deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hP : (W 1 * W 0)ᵀ = W 1 * W 0) :
    let G_L := W 1 * (W 1)ᵀ
    let G_R := (W 0)ᵀ * W 0
    let P := W 1 * W 0
    ((2 : ℝ) • G_L + c • 1) * ((2 : ℝ) • G_L + c • 1) = (4 : ℝ) • (P * P) + c ^ 2 • 1 ∧
    ((2 : ℝ) • G_R - c • 1) * ((2 : ℝ) • G_R - c • 1) = (4 : ℝ) • (P * P) + c ^ 2 • 1 ∧
    IsSymPSD ((2 : ℝ) • G_L + c • 1) ∧
    IsSymPSD ((2 : ℝ) • G_R - c • 1) := by
  intro G_L G_R P
  have hC' : W 0 * (W 0)ᵀ - (W 1)ᵀ * W 1 = c • (1 : Matrix (Fin n) (Fin n) ℝ) := hC
  have hW0W0t : W 0 * (W 0)ᵀ = (W 1)ᵀ * W 1 + c • 1 := eq_add_of_sub_eq' hC'
  have hW1tW1 : (W 1)ᵀ * W 1 = W 0 * (W 0)ᵀ - c • 1 := by rw [hW0W0t]; abel
  have hPP_L : P * P = G_L * G_L + c • G_L := by
    calc P * P = P * Pᵀ := by rw [hP]
      _ = W 1 * (W 0 * (W 0)ᵀ) * (W 1)ᵀ := by
            simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W 1 * ((W 1)ᵀ * W 1 + c • 1) * (W 1)ᵀ := by rw [hW0W0t]
      _ = G_L * G_L + c • G_L := by
            simp only [G_L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
  have hPP_R : P * P = G_R * G_R - c • G_R := by
    calc P * P = Pᵀ * P := by rw [hP]
      _ = (W 0)ᵀ * ((W 1)ᵀ * W 1) * W 0 := by
            simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (W 0)ᵀ * (W 0 * (W 0)ᵀ - c • 1) * W 0 := by rw [hW1tW1]
      _ = G_R * G_R - c • G_R := by
            simp only [G_R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
  have hsq_L : ((2 : ℝ) • G_L + c • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((2 : ℝ) • G_L + c • 1) =
      (4 : ℝ) • (P * P) + c ^ 2 • 1 := by
    rw [hPP_L]
    ext i j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsq_R : ((2 : ℝ) • G_R - c • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((2 : ℝ) • G_R - c • 1) =
      (4 : ℝ) • (P * P) + c ^ 2 • 1 := by
    rw [hPP_R]
    ext i j
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hpsd_L : IsSymPSD ((2 : ℝ) • G_L + c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · have hswap : (W 1)ᵀ * ((W 1)ᵀ)ᵀ - ((W 0)ᵀ)ᵀ * (W 0)ᵀ = (-c) • 1 := by
        simp only [Matrix.transpose_transpose]
        have := congrArg Neg.neg hC'
        simpa [neg_sub, neg_smul] using this
      have h := e16_gram_shift_psd_of_pos (neg_pos.mpr hneg) hswap
      simpa only [Matrix.transpose_transpose, neg_smul, sub_neg_eq_add, G_L] using h
    · refine ⟨by simp [G_L, Matrix.transpose_mul], fun u => ?_⟩
      simp only [zero_smul, add_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct u (G_L.mulVec u) = dotProduct ((W 1)ᵀ.mulVec u) ((W 1)ᵀ.mulVec u) := by
        simpa only [G_L, Matrix.transpose_transpose] using e16_dot_gram_self (W 1)ᵀ u
      rw [h1]; linarith [e16_dot_self_nonneg ((W 1)ᵀ.mulVec u)]
    · refine ⟨by simp [G_L, Matrix.transpose_mul], fun u => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : dotProduct u (G_L.mulVec u) = dotProduct ((W 1)ᵀ.mulVec u) ((W 1)ᵀ.mulVec u) := by
        simpa only [G_L, Matrix.transpose_transpose] using e16_dot_gram_self (W 1)ᵀ u
      rw [h1]
      linarith [e16_dot_self_nonneg ((W 1)ᵀ.mulVec u),
        mul_nonneg (le_of_lt hpos) (e16_dot_self_nonneg u)]
  have hpsd_R : IsSymPSD ((2 : ℝ) • G_R - c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · refine ⟨by simp [G_R, Matrix.transpose_sub, Matrix.transpose_mul], fun u => ?_⟩
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        e16_dot_gram_self]
      linarith [e16_dot_self_nonneg ((W 0).mulVec u),
        mul_nonneg (le_of_lt (neg_pos.mpr hneg)) (e16_dot_self_nonneg u)]
    · refine ⟨by simp [G_R, Matrix.transpose_mul], fun u => ?_⟩
      simp only [zero_smul, sub_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct u (G_R.mulVec u) = dotProduct ((W 0).mulVec u) ((W 0).mulVec u) :=
        e16_dot_gram_self (W 0) u
      rw [h1]; linarith [e16_dot_self_nonneg ((W 0).mulVec u)]
    · exact e16_gram_shift_psd_of_pos hpos hC'
  exact ⟨hsq_L, hsq_R, hpsd_L, hpsd_R⟩

/-- **Exact All-Dimension `L = 2` Scalar-Imbalance NTK Theorem**:
For any `n : ℕ`, any `c ∈ ℝ`, any square 2-layer weights `W` with `deepImbalance W 0 = c • 1`,
symmetric `P = W₁ W₀`, and symmetric PSD `M` satisfying `M² = 4 P² + c² I`:
`2 G_L + c I = M`, `2 G_R - c I = M`, and `deepNTK2 W U V = ½ ⟨U, M V + V M⟩_F`! -/
theorem unbal_l2_ntk_eq_arcsinhFormN {n : ℕ} (c : ℝ)
    (W : DeepWeights 2 (fun _ => n) ℝ)
    (hC : deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hP : (W 1 * W 0)ᵀ = W 1 * W 0)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM_psd : IsSymPSD M)
    (hM_sq : M * M = (4 : ℝ) • ((W 1 * W 0) * (W 1 * W 0)) + c ^ 2 • 1) :
    let G_L := W 1 * (W 1)ᵀ
    let G_R := (W 0)ᵀ * W 0
    (2 : ℝ) • G_L + c • 1 = M ∧
    (2 : ℝ) • G_R - c • 1 = M ∧
    ∀ U V : Matrix (Fin n) (Fin n) ℝ, deepNTK2 W U V = arcsinhFormN M U V := by
  intro G_L G_R
  rcases l2_scalar_imbalance_sq_identities c W hC hP with ⟨hsq_L, hsq_R, hpsd_L, hpsd_R⟩
  have hL_eq : (2 : ℝ) • G_L + c • 1 = M :=
    sym_psd_pow_inj (by decide : 1 ≤ 2) hpsd_L hM_psd (by rw [sq, sq, hsq_L, hM_sq])
  have hR_eq : (2 : ℝ) • G_R - c • 1 = M :=
    sym_psd_pow_inj (by decide : 1 ≤ 2) hpsd_R hM_psd (by rw [sq, sq, hsq_R, hM_sq])
  refine ⟨hL_eq, hR_eq, fun U V => ?_⟩
  have hGL_eq : G_L = (2⁻¹ : ℝ) • (M - c • 1) := by
    rw [← hL_eq]; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hGR_eq : G_R = (2⁻¹ : ℝ) • (M + c • 1) := by
    rw [← hR_eq]; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hntk : deepNTK2 W U V = frobInnerN U (G_L * V + V * G_R) := by
    unfold deepNTK2 frobInner frobInnerN
    rw [Fin.sum_univ_two]
    have h0 : deepHorizStep W U 0 = (W 1)ᵀ * U := by
      unfold deepHorizStep
      change (suffixProd W 1 (by decide))ᵀ * U * (prefixProd W 0 (by decide))ᵀ = (W 1)ᵀ * U
      rw [suffixProd_step W 1 (by decide), suffixProd_self, Matrix.one_mul,
        prefixProd_zero, Matrix.transpose_one, Matrix.mul_one]; rfl
    have h0v : deepHorizStep W V 0 = (W 1)ᵀ * V := by
      unfold deepHorizStep
      change (suffixProd W 1 (by decide))ᵀ * V * (prefixProd W 0 (by decide))ᵀ = (W 1)ᵀ * V
      rw [suffixProd_step W 1 (by decide), suffixProd_self, Matrix.one_mul,
        prefixProd_zero, Matrix.transpose_one, Matrix.mul_one]; rfl
    have h1 : deepHorizStep W U 1 = U * (W 0)ᵀ := by
      unfold deepHorizStep
      change (suffixProd W 2 (by decide))ᵀ * U * (prefixProd W 1 (by decide))ᵀ = U * (W 0)ᵀ
      rw [suffixProd_self, Matrix.transpose_one, Matrix.one_mul,
        prefixProd_succ W 0 (by decide), prefixProd_zero, Matrix.mul_one]; rfl
    have h1v : deepHorizStep W V 1 = V * (W 0)ᵀ := by
      unfold deepHorizStep
      change (suffixProd W 2 (by decide))ᵀ * V * (prefixProd W 1 (by decide))ᵀ = V * (W 0)ᵀ
      rw [suffixProd_self, Matrix.transpose_one, Matrix.one_mul,
        prefixProd_succ W 0 (by decide), prefixProd_zero, Matrix.mul_one]; rfl
    rw [h0, h0v, h1, h1v]
    have ht0 : (((W 1)ᵀ * U)ᵀ * ((W 1)ᵀ * V)).trace = (Uᵀ * (G_L * V)).trace := by
      simp only [G_L, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have ht1 : ((U * (W 0)ᵀ)ᵀ * (V * (W 0)ᵀ)).trace = (Uᵀ * (V * G_R)).trace := by
      calc ((U * (W 0)ᵀ)ᵀ * (V * (W 0)ᵀ)).trace
          = (W 0 * (Uᵀ * V * (W 0)ᵀ)).trace := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((Uᵀ * V * (W 0)ᵀ) * W 0).trace := Matrix.trace_mul_comm _ _
        _ = (Uᵀ * (V * G_R)).trace := by simp only [G_R, Matrix.mul_assoc]
    rw [ht0, ht1, ← Matrix.trace_add, ← Matrix.mul_add]
  rw [hntk, hGL_eq, hGR_eq]
  unfold arcsinhFormN
  have hsum : (2⁻¹ : ℝ) • (M - c • 1) * V + V * ((2⁻¹ : ℝ) • (M + c • 1)) =
      (2⁻¹ : ℝ) • (M * V + V * M) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, ← smul_add]
    congr 1; abel
  rw [hsum, e16_frobInnerN_smul_right]

/-- **Universal Existence of `L = 2` Scalar-Imbalance Factorizations**:
For ANY `n : ℕ`, ANY `c : ℝ`, and ANY real symmetric `P : Matrix (Fin n) (Fin n) ℝ`
(including `P = 0` and indefinite matrices!), there exist `W : DeepWeights 2 (fun _ => n) ℝ`
and symmetric PSD `M` with `W₁ W₀ = P`, `deepImbalance W 0 = c • 1`, `M² = 4 P² + c² I`,
and `deepNTK2 W U V = arcsinhFormN M U V`! -/
theorem unbal_l2_exists_factorization {n : ℕ} (c : ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) :
    ∃ (W : DeepWeights 2 (fun _ => n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      W 1 * W 0 = P ∧
      deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      IsSymPSD M ∧
      M * M = (4 : ℝ) • (P * P) + c ^ 2 • 1 ∧
      ∀ U V : Matrix (Fin n) (Fin n) ℝ, deepNTK2 W U V = arcsinhFormN M U V := by
  rcases real_symm_spectral hP with ⟨Q, d, hQ1, hQ2, hspec⟩
  set s : Fin n → ℝ := fun i => arcsinhScale c (d i)
  have hs_nn : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hs_sq : ∀ i, s i ^ 2 = 4 * d i ^ 2 + c ^ 2 := fun i => arcsinhScale_sq c (d i)
  have hsc_abs : ∀ i, |c| ≤ s i := fun i => by
    calc |c| = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ ≤ s i := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d i)])
  have hplus_nn : ∀ i, 0 ≤ (s i + c) / 2 := fun i => by
    linarith [neg_le_of_abs_le (hsc_abs i)]
  have hminus_nn : ∀ i, 0 ≤ (s i - c) / 2 := fun i => by
    linarith [le_of_abs_le (hsc_abs i)]
  set a : Fin n → ℝ := fun i => Real.sqrt ((s i + c) / 2)
  set b : Fin n → ℝ := fun i => (if 0 ≤ d i then (1 : ℝ) else -1) * Real.sqrt ((s i - c) / 2)
  set W0 : Matrix (Fin n) (Fin n) ℝ := Q * Matrix.diagonal a * Qᵀ
  set W1 : Matrix (Fin n) (Fin n) ℝ := Q * Matrix.diagonal b * Qᵀ
  set M : Matrix (Fin n) (Fin n) ℝ := Q * Matrix.diagonal s * Qᵀ
  let W : DeepWeights 2 (fun _ => n) ℝ := ![W0, W1]
  have hW0_t : W0ᵀ = W0 := by simp [W0, Matrix.transpose_mul, Matrix.mul_assoc]
  have hW1_t : W1ᵀ = W1 := by simp [W1, Matrix.transpose_mul, Matrix.mul_assoc]
  have hba : ∀ i, b i * a i = d i := fun i => by
    have hprod : Real.sqrt ((s i - c) / 2) * Real.sqrt ((s i + c) / 2) = |d i| := by
      rw [← Real.sqrt_mul (hminus_nn i)]
      have heq : (s i - c) / 2 * ((s i + c) / 2) = d i ^ 2 := by
        nlinarith [hs_sq i]
      rw [heq, Real.sqrt_sq_eq_abs]
    dsimp only [a, b]
    rw [mul_assoc, hprod]
    by_cases hd : 0 ≤ d i
    · simp [hd, abs_of_nonneg hd]
    · simp [hd, abs_of_neg (lt_of_not_ge hd)]
  have hW10 : W 1 * W 0 = P := by
    change W1 * W0 = P
    rw [e16_conj_orth_mul hQ2, Matrix.diagonal_mul_diagonal]
    rw [show (fun i => b i * a i) = d from funext hba]
    exact hspec.symm
  have hC : deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    change W0 * W0ᵀ - W1ᵀ * W1 = c • 1
    rw [hW0_t, hW1_t, e16_conj_orth_mul hQ2, e16_conj_orth_mul hQ2,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiff : ∀ i, a i * a i - b i * b i = c := fun i => by
      have ha2 : a i * a i = (s i + c) / 2 := Real.mul_self_sqrt (hplus_nn i)
      have hb2 : b i * b i = (s i - c) / 2 := by
        dsimp only [b]
        by_cases hd : 0 ≤ d i
        · rw [if_pos hd, one_mul, Real.mul_self_sqrt (hminus_nn i)]
        · rw [if_neg hd, neg_one_mul, neg_mul_neg, Real.mul_self_sqrt (hminus_nn i)]
      rw [ha2, hb2]; ring
    have hsub : Matrix.diagonal (fun i => a i * a i) - Matrix.diagonal (fun i => b i * b i) =
        c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hdiff i]
      · simp [hij]
    calc Q * Matrix.diagonal (fun i => a i * a i) * Qᵀ -
            Q * Matrix.diagonal (fun i => b i * b i) * Qᵀ
        = Q * (Matrix.diagonal (fun i => a i * a i) -
            Matrix.diagonal (fun i => b i * b i)) * Qᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = Q * (c • 1) * Qᵀ := by rw [hsub]
      _ = c • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  have hM_psd : IsSymPSD M := by
    refine ⟨by simp [M, Matrix.transpose_mul, Matrix.mul_assoc], fun v => ?_⟩
    set u := Qᵀ.mulVec v
    have hq : dotProduct v (M.mulVec v) = ∑ i : Fin n, s i * (u i) ^ 2 := by
      rw [show M = Q * Matrix.diagonal s * Qᵀ from rfl, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvu : Matrix.vecMul v Q = u := by
        ext i; simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvu]; simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hs_nn i) (sq_nonneg _)
  have hM_sq : M * M = (4 : ℝ) • (P * P) + c ^ 2 • 1 := by
    rw [show M = Q * Matrix.diagonal s * Qᵀ from rfl, e16_conj_orth_mul hQ2,
      Matrix.diagonal_mul_diagonal, hspec, e16_conj_orth_mul hQ2, Matrix.diagonal_mul_diagonal]
    have hd_mat : Matrix.diagonal (fun i => s i * s i) =
        (4 : ℝ) • Matrix.diagonal (fun i => d i * d i) + c ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        nlinarith [hs_sq i]
      · simp [hij]
    rw [hd_mat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  have hntk := (unbal_l2_ntk_eq_arcsinhFormN c W hC (hW10.symm ▸ hP) hM_psd (hW10.symm ▸ hM_sq)).2.2
  exact ⟨W, M, hW10, hC, hM_psd, hM_sq, hntk⟩

/-! ### 2. Global `O(2)`-Equivariant Matrix Arcsinh Metric on ALL of `Sym(2)` -/

/-- Global map `P ↦ 4 P² + c² I₂` in orthonormal Frobenius `sym2Mat` coordinates. -/
noncomputable def sqShift2 (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  sym2ToVec ((4 : ℝ) • (sym2Mat z * sym2Mat z) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))

lemma sym2Mat_sqShift2 (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat (sqShift2 c z) = (4 : ℝ) • (sym2Mat z * sym2Mat z) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply sym2Mat_sym2ToVec
  simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, sym2Mat_transpose]

lemma sqShift2_isSPD2 {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    isSPD2 (sqShift2 c z) := by
  rw [isSPD2_iff_isSymPDN, sym2Mat_sqShift2]
  refine ⟨by simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      sym2Mat_transpose], fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : dotProduct v ((sym2Mat z * sym2Mat z).mulVec v) =
      dotProduct ((sym2Mat z).mulVec v) ((sym2Mat z).mulVec v) := by
    have := e16_dot_gram_self (sym2Mat z) v; rwa [sym2Mat_transpose] at this
  rw [h1]
  linarith [e16_dot_self_nonneg ((sym2Mat z).mulVec v), mul_pos (sq_pos_of_pos hc) (e16_dot_self_pos hv)]

lemma sqShift2_conj_orth (c : ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (z : EuclideanSpace ℝ (Fin 3)) :
    sqShift2 c (conjSym2CLM Q z) = conjSym2CLM Q (sqShift2 c z) := by
  have hm : sym2Mat (sqShift2 c (conjSym2CLM Q z)) = sym2Mat (conjSym2CLM Q (sqShift2 c z)) := by
    rw [sym2Mat_sqShift2, sym2Mat_conjSym2CLM, sym2Mat_conjSym2CLM, sym2Mat_sqShift2,
      e16_conj_orth_mul hQ2, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm

/-- Unique symmetric PSD square root `M_c(P) = √(4 P² + c² I₂)`. -/
noncomputable def arcsinhM (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  sym2Mat (deepSymRoot 1 (sqShift2 c z))

lemma arcsinhM_eq_of_isSymPSD {c : ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsSymPSD M)
    (hsq : M * M = (4 : ℝ) • (sym2Mat z * sym2Mat z) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    arcsinhM c z = M := by
  unfold arcsinhM
  have hpow : M ^ 2 = sym2Mat (sqShift2 c z) := by rw [sq, hsq, sym2Mat_sqShift2]
  have hmap : sym2PowMap 1 (sym2ToVec M) = sqShift2 c z := by
    unfold sym2PowMap; rw [sym2Mat_sym2ToVec hM.1, hpow, sym2ToVec_sym2Mat]
  rw [← hmap, deepSymRoot_sym2PowMap_of_isSymPSD (by rwa [sym2Mat_sym2ToVec hM.1]),
    sym2Mat_sym2ToVec hM.1]

lemma arcsinhM_spec {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    IsSymPDN (arcsinhM c z) ∧
    arcsinhM c z * arcsinhM c z = (4 : ℝ) • (sym2Mat z * sym2Mat z) + c ^ 2 • 1 := by
  rcases exists_unique_spd_sym2PowMap 1 (sqShift2_isSPD2 hc z) with ⟨w, ⟨hw_spd, hw_map⟩, _⟩
  have hw_pd : IsSymPDN (sym2Mat w) := (isSPD2_iff_isSymPDN w).mp hw_spd
  have hsq : sym2Mat w * sym2Mat w =
      (4 : ℝ) • (sym2Mat z * sym2Mat z) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← sq, ← sym2Mat_sym2PowMap 1 w, hw_map, sym2Mat_sqShift2]
  rw [arcsinhM_eq_of_isSymPSD (e16_isSymPSD_of_isSymPDN hw_pd) hsq]
  exact ⟨hw_pd, hsq⟩

lemma arcsinhM_diag (c a b : ℝ) :
    arcsinhM c (WithLp.toLp 2 ![a, b, 0]) =
      Matrix.of ![![arcsinhScale c a, 0], ![0, arcsinhScale c b]] := by
  set D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![arcsinhScale c a, 0], ![0, arcsinhScale c b]]
  refine arcsinhM_eq_of_isSymPSD ?_ ?_
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v => ?_⟩
    simp only [D, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha : 0 ≤ arcsinhScale c a := Real.sqrt_nonneg _
    have hb : 0 ≤ arcsinhScale c b := Real.sqrt_nonneg _
    nlinarith [mul_nonneg ha (sq_nonneg (v 0)), mul_nonneg hb (sq_nonneg (v 1))]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, sym2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · nlinarith [arcsinhScale_sq c a]
    · nlinarith [arcsinhScale_sq c b]

lemma arcsinhM_conj_orth {c : ℝ} (hc : 0 < c) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (z : EuclideanSpace ℝ (Fin 3)) :
    arcsinhM c (conjSym2CLM Q z) = Q * arcsinhM c z * Qᵀ := by
  rcases arcsinhM_spec hc z with ⟨hM_pd, hM_sq⟩
  refine arcsinhM_eq_of_isSymPSD
    (e16_isSymPSD_of_isSymPDN (e16_isSymPDN_conj_orth hQ1 hM_pd)) ?_
  rw [e16_conj_orth_mul hQ2, hM_sq, ← sym2Mat_sqShift2, ← sym2Mat_conjSym2CLM,
    ← sqShift2_conj_orth c hQ1 hQ2 z, sym2Mat_sqShift2]

private lemma deepSymRoot_conj_orth (m : ℕ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) {y : EuclideanSpace ℝ (Fin 3)} (hy : isSPD2 y) :
    deepSymRoot m (conjSym2CLM Q y) = conjSym2CLM Q (deepSymRoot m y) := by
  rcases exists_unique_spd_sym2PowMap m hy with ⟨w, ⟨hw_spd, hw_map⟩, _⟩
  have hS_psd : IsSymPSD (sym2Mat w) := sym2Mat_isSymPSD_of_isSPD2 hw_spd
  have hroot_y : deepSymRoot m y = w := by
    rw [← hw_map]; exact deepSymRoot_sym2PowMap_of_isSymPSD hS_psd
  rw [hroot_y]
  have hw'_spd : isSPD2 (conjSym2CLM Q w) := isSPD2_conjSym2CLM hQ1 hw_spd
  have hmap' : sym2PowMap m (conjSym2CLM Q w) = conjSym2CLM Q y := by
    have hm : sym2Mat (sym2PowMap m (conjSym2CLM Q w)) = sym2Mat (conjSym2CLM Q y) := by
      rw [sym2Mat_sym2PowMap, sym2Mat_conjSym2CLM, e16_conj_orth_pow hQ1 hQ2,
        ← sym2Mat_sym2PowMap, hw_map, sym2Mat_conjSym2CLM]
    simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
  rw [← hmap']
  exact deepSymRoot_sym2PowMap_of_isSymPSD (sym2Mat_isSymPSD_of_isSPD2 hw'_spd)

/-- Full-cone differentiability of `deepSymRoot m` on ALL of `SPD(2)` (via `O(2)` equivariance
from `E14.deepSymRoot_hasFDerivAt_diag`, zero new IFT!). -/
theorem deepSymRoot_differentiableAt_spd2 (m : ℕ) {y : EuclideanSpace ℝ (Fin 3)} (hy : isSPD2 y) :
    DifferentiableAt ℝ (deepSymRoot m) y := by
  rcases spd2_spectral_root_decomp m hy with ⟨Q, g, h, hQ1, hQ2, hg, hh, hy_eq, _⟩
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
  have hRt : conjSym2CLM Qᵀ y = y₀ := by rw [hy_eq, conjSym2CLM_transpose_comp hQ2]
  have hy₀_spd : isSPD2 y₀ := ⟨pow_pos hg _, pow_pos hh _, by
    simp [y₀]; nlinarith [mul_pos (pow_pos hg (m + 1)) (pow_pos hh (m + 1))]⟩
  have hspd_ev : ∀ᶠ u in nhds y, isSPD2 (conjSym2CLM Qᵀ u) :=
    (conjSym2CLM Qᵀ).continuous.continuousAt.eventually
      (isOpen_isSPD2.mem_nhds (by rw [hRt]; exact hy₀_spd))
  have hev : deepSymRoot m =ᶠ[nhds y]
      fun u => conjSym2CLM Q (deepSymRoot m (conjSym2CLM Qᵀ u)) := by
    filter_upwards [hspd_ev] with u hu
    have hc := deepSymRoot_conj_orth m hQ1 hQ2 hu
    rwa [conjSym2CLM_comp_transpose hQ1] at hc
  have hd0 : DifferentiableAt ℝ (deepSymRoot m) (conjSym2CLM Qᵀ y) := by
    rw [hRt]; exact (deepSymRoot_hasFDerivAt_diag m hg hh).differentiableAt
  exact ((conjSym2CLM Q).differentiableAt.comp y
    (hd0.comp y (conjSym2CLM Qᵀ).differentiableAt)).congr_of_eventuallyEq hev

/-- Auxiliary matrix arcsinh NTK linear in `M`. -/
noncomputable def arcsinhKMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s => arcsinhFormN M (sym2Mat (stdE r)) (sym2Mat (stdE s))

private lemma arcsinhKMat_expand (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    dotProduct u.ofLp ((arcsinhKMat M).mulVec v.ofLp) =
      arcsinhFormN M (sym2Mat u) (sym2Mat v) := by
  have hsym_eq : ∀ w : EuclideanSpace ℝ (Fin 3),
      sym2Mat w = ∑ r : Fin 3, w r • sym2Mat (stdE r) := fun w => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sym2Mat, stdE, Fin.sum_univ_three, div_eq_mul_inv]
  have hL : ∀ V, arcsinhFormN M (sym2Mat u) V =
      ∑ r : Fin 3, u r * arcsinhFormN M (sym2Mat (stdE r)) V := fun V => by
    unfold arcsinhFormN frobInnerN
    rw [hsym_eq u, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  have hR : ∀ r, arcsinhFormN M (sym2Mat (stdE r)) (sym2Mat v) =
      ∑ s : Fin 3, v s * arcsinhFormN M (sym2Mat (stdE r)) (sym2Mat (stdE s)) := fun r => by
    unfold arcsinhFormN
    rw [hsym_eq v, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [show v 0 • (M * sym2Mat (stdE 0)) + v 1 • (M * sym2Mat (stdE 1)) +
          v 2 • (M * sym2Mat (stdE 2)) +
          (v 0 • (sym2Mat (stdE 0) * M) + v 1 • (sym2Mat (stdE 1) * M) +
            v 2 • (sym2Mat (stdE 2) * M)) =
        v 0 • (M * sym2Mat (stdE 0) + sym2Mat (stdE 0) * M) +
        (v 1 • (M * sym2Mat (stdE 1) + sym2Mat (stdE 1) * M) +
        v 2 • (M * sym2Mat (stdE 2) + sym2Mat (stdE 2) * M)) by
      simp only [smul_add]; abel]
    rw [e16_frobInnerN_add_right, e16_frobInnerN_add_right,
      e16_frobInnerN_smul_right, e16_frobInnerN_smul_right, e16_frobInnerN_smul_right]
    ring
  rw [hL]
  simp_rw [hR]
  simp only [dotProduct, Matrix.mulVec, arcsinhKMat, Matrix.of_apply, Fin.sum_univ_three]
  ring

private lemma arcsinhKMat_diag (s₀ s₁ : ℝ) :
    arcsinhKMat (Matrix.of ![![s₀, 0], ![0, s₁]]) =
      Matrix.of ![![s₀, 0, 0], ![0, s₁, 0], ![0, 0, (s₀ + s₁) / 2]] := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [arcsinhKMat, arcsinhFormN, frobInnerN, sym2Mat, stdE,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, inv_pow, hs2]
  all_goals ring

private lemma arcsinhKMat_conj_orth {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    arcsinhKMat (Q * M * Qᵀ) = orthRep2 Q * arcsinhKMat M * (orthRep2 Q)ᵀ := by
  have horth_eq : ∀ u : EuclideanSpace ℝ (Fin 3),
      conjSym2CLM Q u = WithLp.toLp 2 ((orthRep2 Q).mulVec u) := fun u => by
    have hu : u = ∑ s : Fin 3, u s • stdE s := by
      ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
    ext r; conv_lhs => rw [hu, Fin.sum_univ_three]
    simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
      inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hRt : (orthRep2 Q)ᵀ = orthRep2 Qᵀ := by
    ext r s; simp only [orthRep2, Matrix.transpose_apply, Matrix.of_apply]
    rw [show inner ℝ (stdE r) (conjSym2CLM Qᵀ (stdE s)) =
          inner ℝ (conjSym2CLM Qᵀ (stdE s)) (stdE r) from real_inner_comm _ _,
        conjSym2CLM_adjoint hQ1 hQ2]
  ext r s
  have h1 : arcsinhKMat (Q * M * Qᵀ) r s =
      arcsinhFormN (Q * M * Qᵀ) (sym2Mat (stdE r)) (sym2Mat (stdE s)) := rfl
  have hinv := e16_arcsinhFormN_conj_orth (Q := Q) (M := M)
    (U := sym2Mat (conjSym2CLM Qᵀ (stdE r))) (V := sym2Mat (conjSym2CLM Qᵀ (stdE s))) hQ2
  have hcid : ∀ u, Q * sym2Mat (conjSym2CLM Qᵀ u) * Qᵀ = sym2Mat u := fun u => by
    rw [← sym2Mat_conjSym2CLM, conjSym2CLM_comp_transpose hQ1]
  rw [hcid, hcid] at hinv
  have horth_eq_t : ∀ u : EuclideanSpace ℝ (Fin 3),
      conjSym2CLM Qᵀ u = WithLp.toLp 2 ((orthRep2 Qᵀ).mulVec u) := fun u => by
    have hu : u = ∑ s : Fin 3, u s • stdE s := by
      ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
    ext r; conv_lhs => rw [hu, Fin.sum_univ_three]
    simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
      inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  rw [h1, hinv, ← arcsinhKMat_expand, horth_eq_t, horth_eq_t]
  change dotProduct ((orthRep2 Qᵀ).mulVec (stdE r).ofLp)
      ((arcsinhKMat M).mulVec ((orthRep2 Qᵀ).mulVec (stdE s).ofLp)) = _
  rw [Matrix.dotProduct_mulVec, ← hRt]
  have hvm : Matrix.vecMul ((orthRep2 Q)ᵀ.mulVec (stdE r).ofLp) (arcsinhKMat M) =
      Matrix.vecMul (stdE r).ofLp (orthRep2 Q * arcsinhKMat M) := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, stdE]
  rw [hvm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp [dotProduct, Matrix.mulVec, stdE]

private lemma e16_orthRep2_orth {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    orthRep2 Q * (orthRep2 Q)ᵀ = 1 ∧ (orthRep2 Q)ᵀ * orthRep2 Q = 1 := by
  have horth_eq : ∀ u : EuclideanSpace ℝ (Fin 3),
      conjSym2CLM Q u = WithLp.toLp 2 ((orthRep2 Q).mulVec u) := fun u => by
    have hu : u = ∑ s : Fin 3, u s • stdE s := by
      ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
    ext r; conv_lhs => rw [hu, Fin.sum_univ_three]
    simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
      inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have horth_eq_t : ∀ u : EuclideanSpace ℝ (Fin 3),
      conjSym2CLM Qᵀ u = WithLp.toLp 2 ((orthRep2 Qᵀ).mulVec u) := fun u => by
    have hu : u = ∑ s : Fin 3, u s • stdE s := by
      ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
    ext r; conv_lhs => rw [hu, Fin.sum_univ_three]
    simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
      inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hRt : (orthRep2 Q)ᵀ = orthRep2 Qᵀ := by
    ext r s; simp only [orthRep2, Matrix.transpose_apply, Matrix.of_apply]
    rw [show inner ℝ (stdE r) (conjSym2CLM Qᵀ (stdE s)) =
          inner ℝ (conjSym2CLM Qᵀ (stdE s)) (stdE r) from real_inner_comm _ _,
        conjSym2CLM_adjoint hQ1 hQ2]
  rw [hRt]
  constructor
  · ext r s
    have h := conjSym2CLM_comp_transpose hQ1 (stdE s)
    rw [horth_eq, horth_eq_t] at h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v r) h
    have hmv : ((orthRep2 Q).mulVec ((orthRep2 Qᵀ).mulVec (stdE s))) r =
        (orthRep2 Q * orthRep2 Qᵀ) r s := by
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, stdE]
    dsimp only at hi; rw [hmv] at hi; simpa [stdE, Matrix.one_apply] using hi
  · ext r s
    have h := conjSym2CLM_transpose_comp hQ2 (stdE s)
    rw [horth_eq_t, horth_eq] at h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v r) h
    have hmv : ((orthRep2 Qᵀ).mulVec ((orthRep2 Q).mulVec (stdE s))) r =
        (orthRep2 Qᵀ * orthRep2 Q) r s := by
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, stdE]
    dsimp only at hi; rw [hmv] at hi; simpa [stdE, Matrix.one_apply] using hi

/-- **Global Matrix Arcsinh NTK Metric `K_c` on ALL of `Sym(2)` (`ℝ³`)**. -/
noncomputable def arcsinhK (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  arcsinhKMat (arcsinhM c z)

/-- **Global Inverse Matrix Arcsinh Metric `g_c = K_c⁻¹` on ALL of `Sym(2)` (`ℝ³`)**. -/
noncomputable def arcsinhG (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  inv3 (arcsinhK c z)

lemma arcsinhK_symm {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    (arcsinhK c z)ᵀ = arcsinhK c z := by
  ext r s
  exact e16_arcsinhFormN_symm (arcsinhM_spec hc z).1.1 (sym2Mat_transpose _) (sym2Mat_transpose _)

lemma arcsinhK_eq_arcsinhFormN (c : ℝ) (z u v : EuclideanSpace ℝ (Fin 3)) :
    dotProduct u.ofLp ((arcsinhK c z).mulVec v.ofLp) =
      arcsinhFormN (arcsinhM c z) (sym2Mat u) (sym2Mat v) :=
  arcsinhKMat_expand (arcsinhM c z) u v

lemma arcsinhK_diag_eq (c a b : ℝ) :
    arcsinhK c (WithLp.toLp 2 ![a, b, 0]) =
      Matrix.of ![![arcsinhScale c a, 0, 0], ![0, arcsinhScale c b, 0],
                  ![0, 0, (arcsinhScale c a + arcsinhScale c b) / 2]] := by
  unfold arcsinhK; rw [arcsinhM_diag, arcsinhKMat_diag]

lemma arcsinhG_diag_eq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    arcsinhG c (WithLp.toLp 2 ![a, b, 0]) =
      Matrix.of ![![(arcsinhScale c a)⁻¹, 0, 0], ![0, (arcsinhScale c b)⁻¹, 0],
                  ![0, 0, 2 / (arcsinhScale c a + arcsinhScale c b)]] := by
  unfold arcsinhG
  rw [arcsinhK_diag_eq]
  have hsa : arcsinhScale c a ≠ 0 := ne_of_gt (arcsinhScale_pos hc a)
  have hsb : arcsinhScale c b ≠ 0 := ne_of_gt (arcsinhScale_pos hc b)
  have hsab : arcsinhScale c a + arcsinhScale c b ≠ 0 :=
    ne_of_gt (add_pos (arcsinhScale_pos hc a) (arcsinhScale_pos hc b))
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [inv3, adj3, det3]
  all_goals field_simp [hsa, hsb, hsab]

lemma arcsinhK_conj_orth {c : ℝ} (hc : 0 < c) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (z : EuclideanSpace ℝ (Fin 3)) :
    arcsinhK c (conjSym2CLM Q z) = orthRep2 Q * arcsinhK c z * (orthRep2 Q)ᵀ := by
  unfold arcsinhK; rw [arcsinhM_conj_orth hc hQ1 hQ2, arcsinhKMat_conj_orth hQ1 hQ2]

private lemma arcsinhK_det3_pos {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    0 < det3 (arcsinhK c z) := by
  have hM_pd := (arcsinhM_spec hc z).1
  rcases real_symm_spectral hM_pd.1 with ⟨Q, μ, hQ1, hQ2, hspec⟩
  have hμ0 : 0 < μ 0 := e16_isSymPDN_spectral_pos hM_pd hQ2 hspec 0
  have hμ1 : 0 < μ 1 := e16_isSymPDN_spectral_pos hM_pd hQ2 hspec 1
  have hD : Matrix.diagonal μ = Matrix.of ![![μ 0, 0], ![0, μ 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rcases e16_orthRep2_orth hQ1 hQ2 with ⟨hR1, _⟩
  have hK : arcsinhK c z = orthRep2 Q *
      Matrix.of ![![μ 0, 0, 0], ![0, μ 1, 0], ![0, 0, (μ 0 + μ 1) / 2]] * (orthRep2 Q)ᵀ := by
    unfold arcsinhK; rw [hspec, hD, arcsinhKMat_conj_orth hQ1 hQ2, arcsinhKMat_diag]
  rw [hK, e16_det3_eq_det, Matrix.det_mul, Matrix.det_mul,
    mul_comm ((orthRep2 Q).det), mul_assoc, ← Matrix.det_mul, hR1, Matrix.det_one, mul_one,
    ← e16_det3_eq_det]
  simp [det3, Fin.isValue]
  exact mul_pos hμ0 (mul_pos hμ1 (half_pos (add_pos hμ0 hμ1)))

lemma arcsinhG_mul_arcsinhK {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    arcsinhG c z * arcsinhK c z = 1 :=
  e16_inv3_mul_eq_one (ne_of_gt (arcsinhK_det3_pos hc z))

lemma arcsinhK_mul_arcsinhG {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    arcsinhK c z * arcsinhG c z = 1 :=
  e16_mul_inv3_eq_one (ne_of_gt (arcsinhK_det3_pos hc z))

lemma arcsinhG_symm {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    (arcsinhG c z)ᵀ = arcsinhG c z := by
  have hKg := arcsinhK_mul_arcsinhG hc z
  calc (arcsinhG c z)ᵀ
      = (arcsinhG c z)ᵀ * (arcsinhK c z * arcsinhG c z) := by rw [hKg, Matrix.mul_one]
    _ = (arcsinhK c z * arcsinhG c z)ᵀ * arcsinhG c z := by
          rw [Matrix.transpose_mul, arcsinhK_symm hc z, Matrix.mul_assoc]
    _ = arcsinhG c z := by rw [hKg, Matrix.transpose_one, Matrix.one_mul]

lemma arcsinhG_conj_orth {c : ℝ} (hc : 0 < c) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (z : EuclideanSpace ℝ (Fin 3)) :
    arcsinhG c (conjSym2CLM Q z) = orthRep2 Q * arcsinhG c z * (orthRep2 Q)ᵀ := by
  rcases e16_orthRep2_orth hQ1 hQ2 with ⟨hR1, hR2⟩
  have hprod : arcsinhK c (conjSym2CLM Q z) *
      (orthRep2 Q * arcsinhG c z * (orthRep2 Q)ᵀ) = 1 := by
    rw [arcsinhK_conj_orth hc hQ1 hQ2, e16_conj_orth_mul hR2,
      arcsinhK_mul_arcsinhG hc z, Matrix.mul_one, hR1]
  calc arcsinhG c (conjSym2CLM Q z)
      = arcsinhG c (conjSym2CLM Q z) *
          (arcsinhK c (conjSym2CLM Q z) * (orthRep2 Q * arcsinhG c z * (orthRep2 Q)ᵀ)) := by
            rw [hprod, Matrix.mul_one]
    _ = (arcsinhG c (conjSym2CLM Q z) * arcsinhK c (conjSym2CLM Q z)) *
          (orthRep2 Q * arcsinhG c z * (orthRep2 Q)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = orthRep2 Q * arcsinhG c z * (orthRep2 Q)ᵀ := by
          rw [arcsinhG_mul_arcsinhK hc, Matrix.one_mul]

private lemma arcsinhM_differentiableAt {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 2) :
    DifferentiableAt ℝ (fun u => arcsinhM c u i j) z := by
  have hsq_diff : DifferentiableAt ℝ (sqShift2 c) z := by
    have hent : ∀ a b : Fin 2, DifferentiableAt ℝ
        (fun u : EuclideanSpace ℝ (Fin 3) => sym2Mat u a b) z := fun a b =>
      (LinearMap.toContinuousLinearMap
        { toFun := fun u => sym2Mat u a b
          map_add' := fun u v => by rw [e16_sym2Mat_add]; rfl
          map_smul' := fun (t : ℝ) u => by rw [e16_sym2Mat_smul]; rfl }).differentiableAt
    have hP2 : ∀ a b : Fin 2, DifferentiableAt ℝ
        (fun u : EuclideanSpace ℝ (Fin 3) =>
          ((4 : ℝ) • (sym2Mat u * sym2Mat u) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b) z :=
      fun a b => by
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          smul_eq_mul]
        exact ((((hent a 0).mul (hent 0 b)).add ((hent a 1).mul (hent 1 b))).const_mul (4 : ℝ)).add_const _
    have hpi : DifferentiableAt ℝ
        (fun u : EuclideanSpace ℝ (Fin 3) =>
          ![((4 : ℝ) • (sym2Mat u * sym2Mat u) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0,
            ((4 : ℝ) • (sym2Mat u * sym2Mat u) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1,
            Real.sqrt 2 *
              ((4 : ℝ) • (sym2Mat u * sym2Mat u) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1]) z := by
      rw [differentiableAt_pi]
      intro k; fin_cases k
      · exact hP2 0 0
      · exact hP2 1 1
      · exact (hP2 0 1).const_mul (Real.sqrt 2)
    let toE : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact toE.differentiableAt.comp z hpi
  have hroot_diff : DifferentiableAt ℝ (fun u => deepSymRoot 1 (sqShift2 c u)) z :=
    (deepSymRoot_differentiableAt_spd2 1 (sqShift2_isSPD2 hc z)).comp z hsq_diff
  let eCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => sym2Mat w i j
        map_add' := fun u v => by rw [e16_sym2Mat_add]; rfl
        map_smul' := fun (t : ℝ) u => by rw [e16_sym2Mat_smul]; rfl }
  exact eCLM.differentiableAt.comp z hroot_diff

/-- **Global Regularity, Positive-Definiteness & Two-Sided Invertibility of `(arcsinhK c, arcsinhG c)`
on ALL of `Sym(2)` (`ℝ³`) for EVERY `c > 0`**! -/
theorem arcsinhK_global_regular {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => arcsinhK c u r s) z) ∧
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => arcsinhG c u r s) z) ∧
    (arcsinhG c z * arcsinhK c z = 1) ∧
    (arcsinhK c z * arcsinhG c z = 1) ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v ((arcsinhK c z).mulVec v)) := by
  have hM := arcsinhM_differentiableAt hc z
  have hK_diff : ∀ r s : Fin 3, DifferentiableAt ℝ (fun u => arcsinhK c u r s) z := fun r s => by
    have heq : (fun u => arcsinhK c u r s) = fun u =>
        (2⁻¹ : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          (sym2Mat (stdE r))ᵀ i j *
            ∑ k : Fin 2, (arcsinhM c u j k * sym2Mat (stdE s) k i +
              sym2Mat (stdE s) j k * arcsinhM c u k i) := by
      funext u; unfold arcsinhK arcsinhKMat arcsinhFormN frobInnerN
      simp only [Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.add_apply, Finset.sum_add_distrib, Finset.mul_sum]
    rw [heq]
    exact (DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun j _ =>
        (DifferentiableAt.fun_sum fun k _ =>
          ((hM j k).mul_const _).add ((hM k i).const_mul _)).const_mul _).const_mul _
  have hdet_ne : det3 (arcsinhK c z) ≠ 0 := ne_of_gt (arcsinhK_det3_pos hc z)
  have hdet_diff : DifferentiableAt ℝ (fun u => det3 (arcsinhK c u)) z := by
    unfold det3
    exact (((hK_diff 0 0).mul (((hK_diff 1 1).mul (hK_diff 2 2)).sub
      ((hK_diff 1 2).mul (hK_diff 2 1)))).sub
      ((hK_diff 0 1).mul (((hK_diff 1 0).mul (hK_diff 2 2)).sub
        ((hK_diff 1 2).mul (hK_diff 2 0))))).add
      ((hK_diff 0 2).mul (((hK_diff 1 0).mul (hK_diff 2 1)).sub
        ((hK_diff 1 1).mul (hK_diff 2 0))))
  have hg_diff : ∀ r s : Fin 3, DifferentiableAt ℝ (fun u => arcsinhG c u r s) z := fun r s => by
    unfold arcsinhG inv3
    simp only [Matrix.smul_apply, smul_eq_mul]
    refine (hdet_diff.inv hdet_ne).mul ?_
    unfold adj3
    fin_cases r <;> fin_cases s <;> dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    · exact ((hK_diff 1 1).mul (hK_diff 2 2)).sub ((hK_diff 1 2).mul (hK_diff 2 1))
    · exact (((hK_diff 0 1).mul (hK_diff 2 2)).sub ((hK_diff 0 2).mul (hK_diff 2 1))).neg
    · exact ((hK_diff 0 1).mul (hK_diff 1 2)).sub ((hK_diff 0 2).mul (hK_diff 1 1))
    · exact (((hK_diff 1 0).mul (hK_diff 2 2)).sub ((hK_diff 1 2).mul (hK_diff 2 0))).neg
    · exact ((hK_diff 0 0).mul (hK_diff 2 2)).sub ((hK_diff 0 2).mul (hK_diff 2 0))
    · exact (((hK_diff 0 0).mul (hK_diff 1 2)).sub ((hK_diff 0 2).mul (hK_diff 1 0))).neg
    · exact ((hK_diff 1 0).mul (hK_diff 2 1)).sub ((hK_diff 1 1).mul (hK_diff 2 0))
    · exact (((hK_diff 0 0).mul (hK_diff 2 1)).sub ((hK_diff 0 1).mul (hK_diff 2 0))).neg
    · exact ((hK_diff 0 0).mul (hK_diff 1 1)).sub ((hK_diff 0 1).mul (hK_diff 1 0))
  have hpd : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v ((arcsinhK c z).mulVec v) := by
    intro v hv
    have hM_pd := (arcsinhM_spec hc z).1
    rcases real_symm_spectral hM_pd.1 with ⟨Q, μ, hQ1, hQ2, hspec⟩
    have hμ0 : 0 < μ 0 := e16_isSymPDN_spectral_pos hM_pd hQ2 hspec 0
    have hμ1 : 0 < μ 1 := e16_isSymPDN_spectral_pos hM_pd hQ2 hspec 1
    have hD : Matrix.diagonal μ = Matrix.of ![![μ 0, 0], ![0, μ 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rcases e16_orthRep2_orth hQ1 hQ2 with ⟨hR1, _⟩
    set R := orthRep2 Q
    have hK : arcsinhK c z = R *
        Matrix.of ![![μ 0, 0, 0], ![0, μ 1, 0], ![0, 0, (μ 0 + μ 1) / 2]] * Rᵀ := by
      unfold arcsinhK; rw [hspec, hD, arcsinhKMat_conj_orth hQ1 hQ2, arcsinhKMat_diag]
    set w := Rᵀ.mulVec v
    have hw_ne : w ≠ 0 := by
      intro h0; apply hv
      calc v = (R * Rᵀ).mulVec v := by rw [hR1, Matrix.one_mulVec]
        _ = R.mulVec w := (Matrix.mulVec_mulVec v R Rᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hq : dotProduct v ((arcsinhK c z).mulVec v) =
        μ 0 * w 0 ^ 2 + μ 1 * w 1 ^ 2 + ((μ 0 + μ 1) / 2) * w 2 ^ 2 := by
      rw [hK, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hvw : Matrix.vecMul v R = w := by
        ext i; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      have hD : ∀ u : Fin 3 → ℝ,
          dotProduct u ((Matrix.of ![![μ 0, 0, 0], ![0, μ 1, 0], ![0, 0, (μ 0 + μ 1) / 2]]).mulVec u) =
            μ 0 * u 0 ^ 2 + μ 1 * u 1 ^ 2 + ((μ 0 + μ 1) / 2) * u 2 ^ 2 := fun u => by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      rw [hvw, hD w]
    rw [hq]
    have hex : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hw_ne; ext i; fin_cases i <;> tauto
    rcases hex with h0 | h1 | h2
    · nlinarith [mul_pos hμ0 (sq_pos_of_ne_zero h0), mul_nonneg (le_of_lt hμ1) (sq_nonneg (w 1)),
        mul_nonneg (le_of_lt (half_pos (add_pos hμ0 hμ1))) (sq_nonneg (w 2))]
    · nlinarith [mul_nonneg (le_of_lt hμ0) (sq_nonneg (w 0)), mul_pos hμ1 (sq_pos_of_ne_zero h1),
        mul_nonneg (le_of_lt (half_pos (add_pos hμ0 hμ1))) (sq_nonneg (w 2))]
    · nlinarith [mul_nonneg (le_of_lt hμ0) (sq_nonneg (w 0)),
        mul_nonneg (le_of_lt hμ1) (sq_nonneg (w 1)),
        mul_pos (half_pos (add_pos hμ0 hμ1)) (sq_pos_of_ne_zero h2)]
  exact ⟨hK_diff, hg_diff, arcsinhG_mul_arcsinhK hc z, arcsinhK_mul_arcsinhG hc z, hpd⟩

/-! ### 3. Exact Codazzi Formula, Full `Sym(2)` Dichotomy & Lazy-to-Rich Phase Transition -/

/-- Exact scalar-point first derivative of `arcsinhK c` at `P = a I₂` (works for ALL `a ∈ ℝ`!). -/
theorem arcsinhK_scalar_dg_and_dK {c : ℝ} (hc : 0 < c) (a : ℝ) (p q r : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, a, 0]
    let s : ℝ := arcsinhScale c a
    fderiv ℝ (fun z => arcsinhK c z p q) y (stdE r) =
      (2 * a / s) * frobInnerN (sym2Mat (stdE p))
        (sym2Mat (stdE r) * sym2Mat (stdE q) + sym2Mat (stdE q) * sym2Mat (stdE r)) ∧
    fderiv ℝ (fun z => arcsinhG c z p q) y (stdE r) =
      -(s⁻¹ ^ 2 * ((2 * a / s) * frobInnerN (sym2Mat (stdE p))
        (sym2Mat (stdE r) * sym2Mat (stdE q) + sym2Mat (stdE q) * sym2Mat (stdE r)))) := by
  intro y s
  have hs_pos : 0 < s := arcsinhScale_pos hc a
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hsq_y : sqShift2 c y = WithLp.toLp 2 ![s ^ 2, s ^ 2, 0] := by
    have hm : sym2Mat (sqShift2 c y) = sym2Mat (WithLp.toLp 2 ![s ^ 2, s ^ 2, 0]) := by
      rw [sym2Mat_sqShift2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y]
      · nlinarith [arcsinhScale_sq c a]
      · nlinarith [arcsinhScale_sq c a]
    simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
  -- Directional derivative of `sqShift2 c` at `y = a I₂` along `stdE r` is `(8 a) • stdE r`
  have hsq_der : HasDerivAt (fun t : ℝ => sqShift2 c (y + t • stdE r)) ((8 * a) • stdE r) 0 := by
    have heq : ∀ t : ℝ, sqShift2 c (y + t • stdE r) =
        WithLp.toLp 2 ![s ^ 2, s ^ 2, 0] + (8 * a * t) • stdE r +
          (4 * t ^ 2) • sym2ToVec (sym2Mat (stdE r) * sym2Mat (stdE r)) := by
      intro t
      have hm : sym2Mat (sqShift2 c (y + t • stdE r)) =
          sym2Mat (WithLp.toLp 2 ![s ^ 2, s ^ 2, 0] + (8 * a * t) • stdE r +
            (4 * t ^ 2) • sym2ToVec (sym2Mat (stdE r) * sym2Mat (stdE r))) := by
        have hEr_sym : (sym2Mat (stdE r) * sym2Mat (stdE r))ᵀ =
            sym2Mat (stdE r) * sym2Mat (stdE r) := by
          rw [Matrix.transpose_mul, sym2Mat_transpose]
        rw [sym2Mat_sqShift2]
        simp only [e16_sym2Mat_add, e16_sym2Mat_smul]
        rw [sym2Mat_sym2ToVec hEr_sym]
        have hy_mat : sym2Mat y = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y]
        have hs_mat : sym2Mat (WithLp.toLp 2 ![s ^ 2, s ^ 2, 0]) =
            (4 * a ^ 2 + c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          have hsq : s ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
          ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, hsq]
        rw [hy_mat, hs_mat]
        ext i j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
    have h1 : HasDerivAt (fun t : ℝ => (8 * a * t) • stdE r) ((8 * a) • stdE r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (8 * a)).smul_const (stdE r)
    have h2 : HasDerivAt (fun t : ℝ => (4 * t ^ 2) • sym2ToVec (sym2Mat (stdE r) * sym2Mat (stdE r)))
        0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).smul_const
        (sym2ToVec (sym2Mat (stdE r) * sym2Mat (stdE r)))
    exact ((((hasDerivAt_const (0 : ℝ) _).add h1).add h2).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall heq)
  -- Compose with `deepSymRoot_hasFDerivAt_diag 1 hs_pos hs_pos`
  have hroot_fd := deepSymRoot_hasFDerivAt_diag 1 hs_pos hs_pos
  have hd_eq : deepDiagDeriv2 1 s s = 2 * s := by
    simp [deepDiagDeriv2, Fin.sum_univ_two]; ring
  have hroot_der : HasDerivAt (fun t : ℝ => deepSymRoot 1 (sqShift2 c (y + t • stdE r)))
      ((4 * a / s) • stdE r) 0 := by
    have hpt : sqShift2 c (y + (0 : ℝ) • stdE r) = WithLp.toLp 2 ![s ^ (1 + 1), s ^ (1 + 1), 0] := by
      simp [hsq_y]
    rw [← hpt] at hroot_fd
    have hc' := HasFDerivAt.comp_hasDerivAt 0 hroot_fd hsq_der
    refine hc'.congr_deriv ?_
    ext i
    fin_cases r <;> fin_cases i <;> simp [diagCLE, stdE, hd_eq]
    all_goals (field_simp [hs_ne]; ring)
  -- Evaluate `∂_r K_{pq}(y)` via directional derivative
  have hdK : fderiv ℝ (fun z => arcsinhK c z p q) y (stdE r) =
      (2 * a / s) * frobInnerN (sym2Mat (stdE p))
        (sym2Mat (stdE r) * sym2Mat (stdE q) + sym2Mat (stdE q) * sym2Mat (stdE r)) := by
    have hline_der : HasDerivAt (fun t : ℝ => y + t • stdE r) (stdE r) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (stdE r)).const_add y).congr_deriv (one_smul ℝ _)
    have hLHS : HasDerivAt (fun t : ℝ => arcsinhK c (y + t • stdE r) p q)
        (fderiv ℝ (fun z => arcsinhK c z p q) y (stdE r)) 0 := by
      have hf : HasFDerivAt (fun z => arcsinhK c z p q)
          (fderiv ℝ (fun z => arcsinhK c z p q) y) (y + (0 : ℝ) • stdE r) := by
        simp only [zero_smul, add_zero]
        exact ((arcsinhK_global_regular hc y).1 p q).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hline_der
    let linF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => arcsinhFormN (sym2Mat w) (sym2Mat (stdE p)) (sym2Mat (stdE q))
          map_add' := fun u v => by
            unfold arcsinhFormN
            rw [e16_sym2Mat_add, Matrix.add_mul, Matrix.mul_add,
              show sym2Mat u * sym2Mat (stdE q) + sym2Mat v * sym2Mat (stdE q) +
                  (sym2Mat (stdE q) * sym2Mat u + sym2Mat (stdE q) * sym2Mat v) =
                (sym2Mat u * sym2Mat (stdE q) + sym2Mat (stdE q) * sym2Mat u) +
                (sym2Mat v * sym2Mat (stdE q) + sym2Mat (stdE q) * sym2Mat v) by abel,
              e16_frobInnerN_add_right, mul_add]
          map_smul' := fun (t : ℝ) u => by
            unfold arcsinhFormN
            rw [e16_sym2Mat_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
              e16_frobInnerN_smul_right, RingHom.id_apply]
            change _ = t * _; ring }
    have hRHS : HasDerivAt (fun t : ℝ => arcsinhK c (y + t • stdE r) p q)
        (linF ((4 * a / s) • stdE r)) 0 :=
      linF.hasFDerivAt.comp_hasDerivAt 0 hroot_der
    rw [hLHS.unique hRHS]
    change (2⁻¹ : ℝ) * frobInnerN (sym2Mat (stdE p))
        (sym2Mat ((4 * a / s) • stdE r) * sym2Mat (stdE q) +
          sym2Mat (stdE q) * sym2Mat ((4 * a / s) • stdE r)) = _
    rw [e16_sym2Mat_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      e16_frobInnerN_smul_right]
    ring
  refine ⟨hdK, ?_⟩
  rcases arcsinhK_global_regular hc y with ⟨hK_diff, hg_diff, _, hKg, _⟩
  have hgK_ev : ∀ᶠ z in nhds y, arcsinhG c z * arcsinhK c z = 1 :=
    Filter.Eventually.of_forall (arcsinhG_mul_arcsinhK hc)
  have hgy : ∀ i j : Fin 3, arcsinhG c y i j = if i = j then s⁻¹ else 0 := fun i j => by
    rw [arcsinhG_diag_eq hc a a]
    fin_cases i <;> fin_cases j <;> simp [s]
    field_simp [hs_ne]; ring
  have hd := sum_g_deriv_K_g_eq_neg_deriv_g hK_diff hg_diff hgK_ev hKg p r q
  rw [Finset.sum_eq_single p] at hd
  · rw [Finset.sum_eq_single q] at hd
    · change arcsinhG c y p p * fderiv ℝ (fun z => arcsinhK c z p q) y (stdE r) *
          arcsinhG c y q q = -fderiv ℝ (fun z => arcsinhG c z p q) y (stdE r) at hd
      rw [hgy p p, hgy q q, if_pos rfl, if_pos rfl, hdK] at hd
      linarith
    · intro v _ hvq; rw [hgy v q, if_neg hvq, mul_zero]
    · intro hq'; exact (hq' (Finset.mem_univ q)).elim
  · intro u _ hup
    exact Finset.sum_eq_zero fun v _ => by rw [hgy p u, if_neg hup.symm, zero_mul, zero_mul]
  · intro hp'; exact (hp' (Finset.mem_univ p)).elim

/-- **Scalar-Point Codazzi Flatness (All 27 Triples Vanish for ALL `a ∈ ℝ`, incl. `0` & `< 0`!)**. -/
theorem arcsinhG_scalar_codazzi_all_zero {c : ℝ} (hc : 0 < c) (a : ℝ) (p q r : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, a, 0]
    fderiv ℝ (fun z => arcsinhG c z p q) y (stdE r) =
      fderiv ℝ (fun z => arcsinhG c z p r) y (stdE q) := by
  intro y
  rw [(arcsinhK_scalar_dg_and_dK hc a p q r).2, (arcsinhK_scalar_dg_and_dK hc a p r q).2,
    add_comm (sym2Mat (stdE r) * sym2Mat (stdE q))]

/-- Local rotation matrix `R(θ) ∈ SO(2)`. -/
private noncomputable def e16_rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

private lemma e16_rot2_orth (θ : ℝ) :
    e16_rot2 θ * (e16_rot2 θ)ᵀ = 1 ∧ (e16_rot2 θ)ᵀ * e16_rot2 θ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [e16_rot2, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

set_option maxHeartbeats 400000 in
/-- **Exact Matrix Arcsinh Codazzi Formula on ALL of `Sym(2)` (Diagonal Form)**:
For EVERY `c > 0` and ALL `a, b ∈ ℝ` (positive, zero, negative, or `a = -b`!):
`∂₂ g₂₀ - ∂₀ g₂₂ = 4 (a - b) / (s_c(a) · (s_c(a) + s_c(b))²)`. -/
theorem arcsinhG_codazzi_diag_exact {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => arcsinhG c z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => arcsinhG c z 2 2) y (stdE 0) =
      4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2) := by
  intro y
  by_cases hab : a = b
  · subst hab
    have h0 := arcsinhG_scalar_codazzi_all_zero hc a 2 0 2
    dsimp only at h0
    simpa [y] using sub_eq_zero.mpr h0
  set sa := arcsinhScale c a
  set sb := arcsinhScale c b
  have hsa_pos : 0 < sa := arcsinhScale_pos hc a
  have hsb_pos : 0 < sb := arcsinhScale_pos hc b
  have hsa_ne : sa ≠ 0 := ne_of_gt hsa_pos
  have hsb_ne : sb ≠ 0 := ne_of_gt hsb_pos
  have hsab_ne : sa + sb ≠ 0 := ne_of_gt (add_pos hsa_pos hsb_pos)
  rcases arcsinhK_global_regular hc y with ⟨hK_diff, hg_diff, _, hKg, _⟩
  have hgK_ev : ∀ᶠ z in nhds y, arcsinhG c z * arcsinhK c z = 1 :=
    Filter.Eventually.of_forall (arcsinhG_mul_arcsinhK hc)
  have hgy := arcsinhG_diag_eq hc a b
  have hd1 := sum_g_deriv_K_g_eq_neg_deriv_g hK_diff hg_diff hgK_ev hKg 2 2 0
  have hd2 := sum_g_deriv_K_g_eq_neg_deriv_g hK_diff hg_diff hgK_ev hKg 2 0 2
  rw [Finset.sum_eq_single 2] at hd1 hd2
  · rw [Finset.sum_eq_single 0] at hd1
    · rw [Finset.sum_eq_single 2] at hd2
      · change arcsinhG c y 2 2 * fderiv ℝ (fun z => arcsinhK c z 2 0) y (stdE 2) *
            arcsinhG c y 0 0 = -fderiv ℝ (fun z => arcsinhG c z 2 0) y (stdE 2) at hd1
        change arcsinhG c y 2 2 * fderiv ℝ (fun z => arcsinhK c z 2 2) y (stdE 0) *
            arcsinhG c y 2 2 = -fderiv ℝ (fun z => arcsinhG c z 2 2) y (stdE 0) at hd2
        rw [hgy] at hd1 hd2
        -- Derivative `∂₀ K₂₂(a, b, 0) = 2 a / s_a`
        have hdK22 : fderiv ℝ (fun z => arcsinhK c z 2 2) y (stdE 0) = 2 * a / sa := by
          have hline : HasDerivAt (fun t : ℝ => y + t • stdE 0) (stdE 0) 0 :=
            (((hasDerivAt_id (0 : ℝ)).smul_const (stdE 0)).const_add y).congr_deriv (one_smul ℝ _)
          have hL : HasDerivAt (fun t : ℝ => arcsinhK c (y + t • stdE 0) 2 2)
              (fderiv ℝ (fun z => arcsinhK c z 2 2) y (stdE 0)) 0 := by
            have hf : HasFDerivAt (fun z => arcsinhK c z 2 2)
                (fderiv ℝ (fun z => arcsinhK c z 2 2) y) (y + (0 : ℝ) • stdE 0) := by
              simp only [zero_smul, add_zero]; exact (hK_diff 2 2).hasFDerivAt
            exact hf.comp_hasDerivAt 0 hline
          have harg : ∀ t : ℝ, y + t • stdE 0 = WithLp.toLp 2 ![a + t, b, 0] := fun t => by
            ext i; fin_cases i <;> simp [y, stdE]
          have hs_der : HasDerivAt (fun t : ℝ => arcsinhScale c (a + t)) (4 * a / sa) 0 := by
            have hlin : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).const_add a
            have hpoly : HasDerivAt (fun t : ℝ => 4 * (a + t) ^ 2 + c ^ 2) (8 * a) 0 :=
              (((hlin.pow 2).const_mul 4).add_const (c ^ 2)).congr_deriv (by ring)
            have hpos0 : 4 * (a + (0 : ℝ)) ^ 2 + c ^ 2 ≠ 0 := by
              nlinarith [sq_nonneg a, sq_pos_of_pos hc]
            exact (hpoly.sqrt hpos0).congr_deriv (by
              simp only [add_zero]
              rw [show Real.sqrt (4 * a ^ 2 + c ^ 2) = sa from rfl]
              field_simp [hsa_ne]; ring)
          have hR : HasDerivAt (fun t : ℝ => arcsinhK c (y + t • stdE 0) 2 2) (2 * a / sa) 0 :=
            ((hs_der.add_const sb).div_const 2).congr_deriv (by field_simp [hsa_ne]; ring)
              |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
                change arcsinhK c (y + t • stdE 0) 2 2 = (arcsinhScale c (a + t) + sb) / 2
                rw [harg t, arcsinhK_diag_eq]; rfl)
          exact hL.unique hR
        -- Derivative `∂₂ K₂₀(a, b, 0) = 2 (a + b) / (s_a + s_b)` via `SO(2)` rotation
        have hdK20 : fderiv ℝ (fun z => arcsinhK c z 2 0) y (stdE 2) =
            2 * (a + b) / (sa + sb) := by
          let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ =>
            WithLp.toLp 2
              ![a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2,
                a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2,
                Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ]
          have hγ0 : γ 0 = y := by ext i; fin_cases i <;> simp [γ, y]
          have hγ_eq : ∀ θ : ℝ, γ θ = conjSym2CLM (e16_rot2 θ) y := fun θ => by
            have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
            have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 :=
              (mul_eq_one_iff_inv_eq₀ hs0).mp (by nlinarith [hs2])
            have hm : sym2Mat (γ θ) = e16_rot2 θ * sym2Mat y * (e16_rot2 θ)ᵀ := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [sym2Mat, γ, y, e16_rot2, Matrix.mul_apply, Fin.sum_univ_two, hinv]
              all_goals ring_nf
              all_goals simp only [hs2]
              all_goals ring
            rw [← sym2Mat_conjSym2CLM] at hm
            simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
          have hγ_der : HasDerivAt γ ((Real.sqrt 2 * (a - b)) • stdE 2) 0 := by
            have hcos := Real.hasDerivAt_cos (0 : ℝ)
            have hsin := Real.hasDerivAt_sin (0 : ℝ)
            have hpi : HasDerivAt (fun θ : ℝ =>
                ![a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2,
                  a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2,
                  Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ])
                ![0, 0, Real.sqrt 2 * (a - b)] 0 := by
              rw [hasDerivAt_pi]; intro i; fin_cases i
              · exact (((hcos.pow 2).const_mul a).add ((hsin.pow 2).const_mul b)).congr_deriv (by simp)
              · exact (((hsin.pow 2).const_mul a).add ((hcos.pow 2).const_mul b)).congr_deriv (by simp)
              · exact ((hsin.const_mul (Real.sqrt 2 * (a - b))).mul hcos).congr_deriv (by simp)
            let toE : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
              (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
            exact (toE.hasFDerivAt.comp_hasDerivAt 0 hpi).congr_deriv (by
              ext i; fin_cases i <;> simp [toE, stdE])
          have hL : HasDerivAt (fun θ => arcsinhK c (γ θ) 2 0)
              (Real.sqrt 2 * (a - b) * fderiv ℝ (fun z => arcsinhK c z 2 0) y (stdE 2)) 0 := by
            have hf : HasFDerivAt (fun z => arcsinhK c z 2 0)
                (fderiv ℝ (fun z => arcsinhK c z 2 0) y) (γ 0) := by
              rw [hγ0]; exact (hK_diff 2 0).hasFDerivAt
            simpa only [map_smul, smul_eq_mul] using hf.comp_hasDerivAt 0 hγ_der
          have hval : ∀ θ : ℝ, arcsinhK c (γ θ) 2 0 =
              sa * Real.cos θ ^ 2 * (Real.sqrt 2 * Real.sin θ * Real.cos θ) +
              sb * Real.sin θ ^ 2 * (-Real.sqrt 2 * Real.sin θ * Real.cos θ) +
              ((sa + sb) / 2) * (-Real.sqrt 2 * Real.sin θ * Real.cos θ) *
                (Real.cos θ ^ 2 - Real.sin θ ^ 2) := fun θ => by
            rcases e16_rot2_orth θ with ⟨hQ1, hQ2⟩
            have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
            have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 :=
              (mul_eq_one_iff_inv_eq₀ hs0).mp (by nlinarith [hs2])
            have hMθ : arcsinhK c (γ θ) 2 0 =
                arcsinhFormN (arcsinhM c y)
                  (sym2Mat (conjSym2CLM (e16_rot2 θ)ᵀ (stdE 2)))
                  (sym2Mat (conjSym2CLM (e16_rot2 θ)ᵀ (stdE 0))) := by
              change arcsinhFormN (arcsinhM c (γ θ)) (sym2Mat (stdE 2)) (sym2Mat (stdE 0)) = _
              rw [hγ_eq θ, arcsinhM_conj_orth hc hQ1 hQ2 y]
              have hinv := e16_arcsinhFormN_conj_orth (Q := e16_rot2 θ) (M := arcsinhM c y)
                (U := sym2Mat (conjSym2CLM (e16_rot2 θ)ᵀ (stdE 2)))
                (V := sym2Mat (conjSym2CLM (e16_rot2 θ)ᵀ (stdE 0))) hQ2
              have hcid : ∀ u, e16_rot2 θ * sym2Mat (conjSym2CLM (e16_rot2 θ)ᵀ u) *
                  (e16_rot2 θ)ᵀ = sym2Mat u := fun u => by
                rw [← sym2Mat_conjSym2CLM, conjSym2CLM_comp_transpose hQ1]
              rw [hcid, hcid] at hinv
              exact hinv
            rw [hMθ, ← arcsinhK_eq_arcsinhFormN, arcsinhK_diag_eq]
            have hconj2 : conjSym2CLM (e16_rot2 θ)ᵀ (stdE 2) =
                WithLp.toLp 2
                  ![Real.sqrt 2 * Real.sin θ * Real.cos θ,
                    -Real.sqrt 2 * Real.sin θ * Real.cos θ,
                    Real.cos θ ^ 2 - Real.sin θ ^ 2] := by
              have hm : sym2Mat (conjSym2CLM (e16_rot2 θ)ᵀ (stdE 2)) =
                  sym2Mat (WithLp.toLp 2
                    ![Real.sqrt 2 * Real.sin θ * Real.cos θ,
                      -Real.sqrt 2 * Real.sin θ * Real.cos θ,
                      Real.cos θ ^ 2 - Real.sin θ ^ 2]) := by
                rw [sym2Mat_conjSym2CLM, Matrix.transpose_transpose]
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [sym2Mat, stdE, e16_rot2, Matrix.mul_apply, Fin.sum_univ_two, hinv]
                all_goals ring_nf
                all_goals simp only [hs2]
                all_goals ring
              simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
            have hconj0 : conjSym2CLM (e16_rot2 θ)ᵀ (stdE 0) =
                WithLp.toLp 2
                  ![Real.cos θ ^ 2, Real.sin θ ^ 2, -Real.sqrt 2 * Real.sin θ * Real.cos θ] := by
              have hm : sym2Mat (conjSym2CLM (e16_rot2 θ)ᵀ (stdE 0)) =
                  sym2Mat (WithLp.toLp 2
                    ![Real.cos θ ^ 2, Real.sin θ ^ 2, -Real.sqrt 2 * Real.sin θ * Real.cos θ]) := by
                rw [sym2Mat_conjSym2CLM, Matrix.transpose_transpose]
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [sym2Mat, stdE, e16_rot2, Matrix.mul_apply, Fin.sum_univ_two, hinv]
                all_goals ring_nf
                all_goals simp only [hs2]
                all_goals ring
              simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
            rw [hconj2, hconj0]
            simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, sa, sb]
            ring
          have hR : HasDerivAt (fun θ => arcsinhK c (γ θ) 2 0)
              (Real.sqrt 2 * ((sa - sb) / 2)) 0 := by
            have hcos := Real.hasDerivAt_cos (0 : ℝ)
            have hsin := Real.hasDerivAt_sin (0 : ℝ)
            have ht1 := ((hcos.pow 2).const_mul sa).mul ((hsin.const_mul (Real.sqrt 2)).mul hcos)
            have ht2 := ((hsin.pow 2).const_mul sb).mul ((hsin.const_mul (-Real.sqrt 2)).mul hcos)
            have ht3 := (((hsin.const_mul (-Real.sqrt 2)).mul hcos).const_mul ((sa + sb) / 2)).mul
              ((hcos.pow 2).sub (hsin.pow 2))
            exact (((ht1.add ht2).add ht3).congr_deriv (by simp; ring)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall hval)
          have heq := hL.unique hR
          have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          have hlin : (a - b) * fderiv ℝ (fun z => arcsinhK c z 2 0) y (stdE 2) = (sa - sb) / 2 :=
            mul_left_cancel₀ hs0 (by linarith)
          have hrat : (sa + sb) * (sa - sb) = 4 * (a - b) * (a + b) := by
            nlinarith [arcsinhScale_sq c a, arcsinhScale_sq c b]
          have hmul : (a - b) * ((sa + sb) * fderiv ℝ (fun z => arcsinhK c z 2 0) y (stdE 2)) =
              (a - b) * (2 * (a + b)) := by
            calc (a - b) * ((sa + sb) * fderiv ℝ (fun z => arcsinhK c z 2 0) y (stdE 2))
                = (sa + sb) * ((a - b) * fderiv ℝ (fun z => arcsinhK c z 2 0) y (stdE 2)) := by ring
              _ = (sa + sb) * ((sa - sb) / 2) := by rw [hlin]
              _ = (sa + sb) * (sa - sb) / 2 := by ring
              _ = 4 * (a - b) * (a + b) / 2 := by rw [hrat]
              _ = (a - b) * (2 * (a + b)) := by ring
          have hred := mul_left_cancel₀ (sub_ne_zero.mpr hab) hmul
          exact eq_div_of_mul_eq hsab_ne (by linarith)
        rw [hdK20] at hd1
        rw [hdK22] at hd2
        simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, sa, sb] at hd1 hd2
        have hdg20 : fderiv ℝ (fun z => arcsinhG c z 2 0) y (stdE 2) =
            -(4 * (a + b) / (sa * (sa + sb) ^ 2)) := by
          have : -(2 / (sa + sb) * (2 * (a + b) / (sa + sb)) * sa⁻¹) =
              -(4 * (a + b) / (sa * (sa + sb) ^ 2)) := by
            field_simp [hsa_ne, hsab_ne]; ring
          linarith
        have hdg22 : fderiv ℝ (fun z => arcsinhG c z 2 2) y (stdE 0) =
            -(8 * a / (sa * (sa + sb) ^ 2)) := by
          have : -(2 / (sa + sb) * (2 * a / sa) * (2 / (sa + sb))) =
              -(8 * a / (sa * (sa + sb) ^ 2)) := by
            field_simp [hsa_ne, hsab_ne]; ring
          linarith
        rw [hdg20, hdg22]
        field_simp [hsa_ne, hsab_ne]; ring
      · intro v _ hv2; rw [hgy]; fin_cases v <;> simp at hv2 ⊢
      · intro h2; exact (h2 (Finset.mem_univ _)).elim
    · intro v _ hv0; rw [hgy]; fin_cases v <;> simp at hv0 ⊢
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro u _ hu2; exact Finset.sum_eq_zero fun v _ => by rw [hgy]; fin_cases u <;> simp at hu2 ⊢
  · intro h2; exact (h2 (Finset.mem_univ _)).elim
  · intro u _ hu2; exact Finset.sum_eq_zero fun v _ => by rw [hgy]; fin_cases u <;> simp at hu2 ⊢
  · intro h2; exact (h2 (Finset.mem_univ _)).elim

/-- Exact `O(2)` equivariance of the `(0, 3)` Codazzi tensor of `arcsinhG c` on ALL of `Sym(2)`. -/
private lemma arcsinhG_codazzi_conj_orth {c : ℝ} (hc : 0 < c) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (z u v w : EuclideanSpace ℝ (Fin 3)) :
    (∑ p : Fin 3, ∑ q : Fin 3, u p * v q *
        fderiv ℝ (fun x => arcsinhG c x p q) z w) =
    (∑ p : Fin 3, ∑ q : Fin 3,
        (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q *
          fderiv ℝ (fun y => arcsinhG c y p q) (conjSym2CLM Qᵀ z) (conjSym2CLM Qᵀ w)) := by
  set y₀ := conjSym2CLM Qᵀ z
  set R := orthRep2 Q
  have hRt : Rᵀ = orthRep2 Qᵀ := by
    ext r s; simp only [R, orthRep2, Matrix.transpose_apply, Matrix.of_apply]
    rw [show inner ℝ (stdE r) (conjSym2CLM Qᵀ (stdE s)) =
          inner ℝ (conjSym2CLM Qᵀ (stdE s)) (stdE r) from real_inner_comm _ _,
        conjSym2CLM_adjoint hQ1 hQ2]
  have horth_eq_t : ∀ t : EuclideanSpace ℝ (Fin 3),
      conjSym2CLM Qᵀ t = WithLp.toLp 2 (Rᵀ.mulVec t) := fun t => by
    rw [hRt]
    have ht : t = ∑ s : Fin 3, t s • stdE s := by
      ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
    ext r; conv_lhs => rw [ht, Fin.sum_univ_three]
    simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
      inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hbilin : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∑ p : Fin 3, ∑ q : Fin 3, u p * v q * arcsinhG c x p q) =
      (∑ p : Fin 3, ∑ q : Fin 3,
        (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q *
          arcsinhG c (conjSym2CLM Qᵀ x) p q) := fun x => by
    have hgx : arcsinhG c x = R * arcsinhG c (conjSym2CLM Qᵀ x) * Rᵀ := by
      have h := arcsinhG_conj_orth hc hQ1 hQ2 (conjSym2CLM Qᵀ x)
      rwa [conjSym2CLM_comp_transpose hQ1] at h
    generalize arcsinhG c (conjSym2CLM Qᵀ x) = G at hgx ⊢
    have h1 : ∑ p : Fin 3, ∑ q : Fin 3, u p * v q * arcsinhG c x p q =
        dotProduct u.ofLp ((R * G * Rᵀ).mulVec v.ofLp) := by
      rw [hgx]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    have h2 : ∑ p : Fin 3, ∑ q : Fin 3,
        (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q * G p q =
        dotProduct (Rᵀ.mulVec u.ofLp) (G.mulVec (Rᵀ.mulVec v.ofLp)) := by
      have hu' : (conjSym2CLM Qᵀ u).ofLp = Rᵀ.mulVec u.ofLp := by rw [horth_eq_t]
      have hv' : (conjSym2CLM Qᵀ v).ofLp = Rᵀ.mulVec v.ofLp := by rw [horth_eq_t]
      change ∑ p : Fin 3, ∑ q : Fin 3,
          (conjSym2CLM Qᵀ u).ofLp p * (conjSym2CLM Qᵀ v).ofLp q * G p q = _
      rw [hu', hv']; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [h1, h2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hvu : Matrix.vecMul u.ofLp R = Rᵀ.mulVec u.ofLp := by
      ext p; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvu]
  have hL_diff :
      HasFDerivAt (fun x => ∑ p : Fin 3, ∑ q : Fin 3, u p * v q * arcsinhG c x p q)
        (∑ p : Fin 3, ∑ q : Fin 3, (u p * v q) • fderiv ℝ (fun x => arcsinhG c x p q) z) z :=
    (HasFDerivAt.sum fun p _ => HasFDerivAt.sum fun q _ =>
      ((arcsinhK_global_regular hc z).2.1 p q).hasFDerivAt.const_mul (u p * v q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp)
  have hR_diff :
      HasFDerivAt
        (fun x => ∑ p : Fin 3, ∑ q : Fin 3,
          (conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q *
            arcsinhG c (conjSym2CLM Qᵀ x) p q)
        (∑ p : Fin 3, ∑ q : Fin 3,
          ((conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q) •
            ((fderiv ℝ (fun y => arcsinhG c y p q) y₀).comp (conjSym2CLM Qᵀ))) z :=
    (HasFDerivAt.sum fun p _ => HasFDerivAt.sum fun q _ =>
      (((arcsinhK_global_regular hc y₀).2.1 p q).hasFDerivAt.comp z
        (conjSym2CLM Qᵀ).hasFDerivAt).const_mul
          ((conjSym2CLM Qᵀ u) p * (conjSym2CLM Qᵀ v) q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp)
  have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w)
    (hL_diff.unique (hR_diff.congr_of_eventuallyEq (Filter.Eventually.of_forall hbilin)))
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul] using hev

/-- Spectral diagonalization of any `z ∈ Sym(2)` (no SPD assumption!). -/
lemma sym2_spectral_decomp (z : EuclideanSpace ℝ (Fin 3)) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
      z = conjSym2CLM Q (WithLp.toLp 2 ![a, b, 0]) ∧
      ((a = b) ↔ ∃ t : ℝ, sym2Mat z = t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rcases real_symm_spectral (sym2Mat_transpose z) with ⟨Q, d, hQ1, hQ2, hspec⟩
  have hz_eq : z = conjSym2CLM Q (WithLp.toLp 2 ![d 0, d 1, 0]) := by
    have hm : sym2Mat z = sym2Mat (conjSym2CLM Q (WithLp.toLp 2 ![d 0, d 1, 0])) := by
      rw [sym2Mat_conjSym2CLM, hspec]
      congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat]
    simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
  refine ⟨Q, d 0, d 1, hQ1, hQ2, hz_eq, ?_⟩
  constructor
  · intro hab; refine ⟨d 0, ?_⟩
    have hD : Matrix.diagonal d = d 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hab]
    rw [hspec, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  · rintro ⟨t, ht⟩
    have hD : Matrix.diagonal d = t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc Matrix.diagonal d
          = (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Q * Matrix.diagonal d * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (t • 1) * Q := by rw [← hspec, ht]
        _ = t • (Qᵀ * Q) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = t • 1 := by rw [hQ2]
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hD
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hD
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h0 h1
    rw [h0, h1]

/-- **Complete `Sym(2)` Codazzi Dichotomy (`iff`!) for `arcsinhG c` (`c > 0`)**:
At EVERY `P ∈ Sym(2)` (positive-definite, singular, zero, or indefinite!), ALL 27 Codazzi
differences vanish **iff** `P = a I₂` is a scalar matrix! -/
theorem arcsinhG_codazzi_flat_iff_scalar {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    (∀ p q r : Fin 3,
      fderiv ℝ (fun x => arcsinhG c x p q) z (stdE r) =
        fderiv ℝ (fun x => arcsinhG c x p r) z (stdE q)) ↔
    ∃ a : ℝ, sym2Mat z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rcases sym2_spectral_decomp z with ⟨Q, a, b, hQ1, hQ2, hz_eq, hsc_iff⟩
  rw [← hsc_iff]
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
  have hy₀_eq : conjSym2CLM Qᵀ z = y₀ := by rw [hz_eq, conjSym2CLM_transpose_comp hQ2]
  constructor
  · intro hall
    by_contra hne
    have h1 := arcsinhG_codazzi_conj_orth hc hQ1 hQ2 z
      (conjSym2CLM Q (stdE 2)) (conjSym2CLM Q (stdE 0)) (conjSym2CLM Q (stdE 2))
    have h2 := arcsinhG_codazzi_conj_orth hc hQ1 hQ2 z
      (conjSym2CLM Q (stdE 2)) (conjSym2CLM Q (stdE 2)) (conjSym2CLM Q (stdE 0))
    simp only [conjSym2CLM_transpose_comp hQ2, hy₀_eq] at h1 h2
    have hsum_single : ∀ p0 q0 r0 : Fin 3,
        ∑ p' : Fin 3, ∑ q' : Fin 3,
          (stdE p0) p' * (stdE q0) q' * fderiv ℝ (fun y => arcsinhG c y p' q') y₀ (stdE r0) =
        fderiv ℝ (fun y => arcsinhG c y p0 q0) y₀ (stdE r0) := fun p0 q0 r0 => by simp [stdE]
    rw [hsum_single] at h1 h2
    have hlin : ∀ u v w : EuclideanSpace ℝ (Fin 3),
        (∑ p : Fin 3, ∑ q : Fin 3, u p * v q * fderiv ℝ (fun x => arcsinhG c x p q) z w) =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, u p * v q * w r *
          fderiv ℝ (fun x => arcsinhG c x p q) z (stdE r) := fun u v w => by
      have hw : w = ∑ r : Fin 3, w r • stdE r := by
        ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      conv_lhs => rw [hw]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]; ring
    have heq : fderiv ℝ (fun y => arcsinhG c y 2 0) y₀ (stdE 2) =
        fderiv ℝ (fun y => arcsinhG c y 2 2) y₀ (stdE 0) := by
      rw [← h1, ← h2, hlin, hlin]
      refine Finset.sum_congr rfl fun p _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
        rw [hall p q r]; ring
    have hobs := arcsinhG_codazzi_diag_exact hc a b
    dsimp only at hobs
    have hnz : 4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
        (ne_of_gt (mul_pos (arcsinhScale_pos hc a)
          (sq_pos_of_pos (add_pos (arcsinhScale_pos hc a) (arcsinhScale_pos hc b)))))
    exact hnz (by rw [← hobs, sub_eq_zero.mpr heq])
  · intro hab p q r
    subst hab
    have hz_is : z = y₀ := by
      have hm : sym2Mat z = sym2Mat y₀ := by
        rw [hz_eq, sym2Mat_conjSym2CLM]
        have hy : sym2Mat y₀ = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y₀]
        rw [hy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
      simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm
    rw [hz_is]
    exact arcsinhG_scalar_codazzi_all_zero hc a p q r

/-- **Lazy-Regime `O(1/c³)` Decay Bound & Limit (`c → ∞`)**. -/
theorem arcsinh_codazzi_lazy_decay (a b : ℝ) :
    (∀ {c : ℝ}, 0 < c →
      |4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2)| ≤
        |a - b| / c ^ 3) ∧
    Filter.Tendsto
      (fun c : ℝ => 4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ {c : ℝ}, 0 < c →
      |4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2)| ≤
        |a - b| / c ^ 3 := fun {c} hc => by
    have hsa := arcsinhScale_ge hc a
    have hsb := arcsinhScale_ge hc b
    have hden_ge : 4 * c ^ 3 ≤ arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2 := by
      have hsq : 4 * c ^ 2 ≤ (arcsinhScale c a + arcsinhScale c b) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hc]
    have hden_pos : 0 < arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2 := by
      nlinarith [pow_pos hc 3]
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 * |a - b| / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2) ≤
        4 * |a - b| / (4 * c ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    calc 4 * |a - b| / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2)
        ≤ 4 * |a - b| / (4 * c ^ 3) := h1
      _ = |a - b| / c ^ 3 := by field_simp
  refine ⟨hbound, ?_⟩
  have hupper : Filter.Tendsto (fun c : ℝ => |a - b| / c ^ 3) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (|a - b| / ε + 1), fun c hc => ?_⟩
    have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
    have hc2 : |a - b| / ε < c := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hc)
    have hcp : 0 < c := by linarith
    have hpow : c ≤ c ^ 3 := by
      have hc2 : 1 ≤ c ^ 2 := by nlinarith
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hcp) 3))]
    calc |a - b| / c ^ 3 ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hcp hpow
      _ < ε := (div_lt_iff₀ hcp).mpr (by linarith [(div_lt_iff₀ hε).mp hc2])
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
  simpa only [Real.norm_eq_abs] using hbound hc

/-- **Rich-Regime `c → 0⁺` Limit (Recovering `E12`'s Bures-Wasserstein Obstruction!)**. -/
theorem arcsinh_codazzi_rich_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun c : ℝ => 4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((a - b) / (2 * a * (a + b) ^ 2))) := by
  have hsa_lim : Filter.Tendsto (fun c : ℝ => arcsinhScale c a) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * a)) := by
    have hcont : Continuous (fun c : ℝ => arcsinhScale c a) :=
      show Continuous (fun c : ℝ => Real.sqrt (4 * a ^ 2 + c ^ 2)) from
        Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    have ht := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hval : arcsinhScale 0 a = 2 * a := by
      unfold arcsinhScale
      have : 4 * a ^ 2 + 0 ^ 2 = (2 * a) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    simpa only [hval] using ht
  have hsb_lim : Filter.Tendsto (fun c : ℝ => arcsinhScale c b) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * b)) := by
    have hcont : Continuous (fun c : ℝ => arcsinhScale c b) :=
      show Continuous (fun c : ℝ => Real.sqrt (4 * b ^ 2 + c ^ 2)) from
        Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    have ht := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hval : arcsinhScale 0 b = 2 * b := by
      unfold arcsinhScale
      have : 4 * b ^ 2 + 0 ^ 2 = (2 * b) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    simpa only [hval] using ht
  have hden_ne : (2 * a) * (2 * a + 2 * b) ^ 2 ≠ 0 := by positivity
  have ht := (tendsto_const_nhds (x := 4 * (a - b))).div
    (hsa_lim.mul ((hsa_lim.add hsb_lim).pow 2)) hden_ne
  have hsimp : 4 * (a - b) / ((2 * a) * (2 * a + 2 * b) ^ 2) = (a - b) / (2 * a * (a + b) ^ 2) := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hab0 : a + b ≠ 0 := by linarith
    field_simp [ha0, hab0]; ring
  rwa [hsimp] at ht

/-- **Exact Pythagorean Witnesses at `c = 3` (`s_3(2) = s_3(-2) = 5`, `s_3(0) = 3`)**:
1. `diag(2, 0)`: `∂₂ g₂₀ - ∂₀ g₂₂ = 1 / 40`;
2. Indefinite `diag(2, -2)`: **`K_3 = 5 I₃` (isotropic NTK!)**, yet `∂₂ g₂₀ - ∂₀ g₂₂ = 4 / 125 ≠ 0`!;
3. `diag(2, 2)`: all 27 Codazzi differences vanish;
4. `diag(0, 0)`: all 27 Codazzi differences vanish. -/
theorem arcsinh_codazzi_c3_witnesses :
    let y20 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let y2m2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -2, 0]
    let y22 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 0]
    let y00 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    (fderiv ℝ (fun z => arcsinhG 3 z 2 0) y20 (stdE 2) -
      fderiv ℝ (fun z => arcsinhG 3 z 2 2) y20 (stdE 0) = (1 : ℝ) / 40) ∧
    (arcsinhK 3 y2m2 = (5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (fderiv ℝ (fun z => arcsinhG 3 z 2 0) y2m2 (stdE 2) -
      fderiv ℝ (fun z => arcsinhG 3 z 2 2) y2m2 (stdE 0) = (4 : ℝ) / 125) ∧
    (∀ p q r : Fin 3,
      fderiv ℝ (fun z => arcsinhG 3 z p q) y22 (stdE r) =
        fderiv ℝ (fun z => arcsinhG 3 z p r) y22 (stdE q)) ∧
    (∀ p q r : Fin 3,
      fderiv ℝ (fun z => arcsinhG 3 z p q) y00 (stdE r) =
        fderiv ℝ (fun z => arcsinhG 3 z p r) y00 (stdE q)) := by
  intro y20 y2m2 y22 y00
  have hs2 : arcsinhScale 3 2 = 5 := by
    unfold arcsinhScale; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsm2 : arcsinhScale 3 (-2) = 5 := by
    unfold arcsinhScale; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs0 : arcsinhScale 3 0 = 3 := by
    unfold arcsinhScale; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := arcsinhG_codazzi_diag_exact (by norm_num : (0 : ℝ) < 3) 2 0
    dsimp only at h; rw [show y20 = WithLp.toLp 2 ![2, 0, 0] from rfl, h, hs2, hs0]; norm_num
  · rw [show y2m2 = WithLp.toLp 2 ![2, -2, 0] from rfl, arcsinhK_diag_eq, hs2, hsm2]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · have h := arcsinhG_codazzi_diag_exact (by norm_num : (0 : ℝ) < 3) 2 (-2)
    dsimp only at h; rw [show y2m2 = WithLp.toLp 2 ![2, -2, 0] from rfl, h, hs2, hsm2]; norm_num
  · exact arcsinhG_scalar_codazzi_all_zero (by norm_num : (0 : ℝ) < 3) 2
  · exact arcsinhG_scalar_codazzi_all_zero (by norm_num : (0 : ℝ) < 3) 0

/-! ### 4. Global Nowhere-Mirror-Descent on ALL of `Sym(2)` and `Sym(n)` (`n ≥ 2`, ANY `c ≠ 0`) -/

/-- **No Local `C³` Mirror-Descent Potential Near ANY Non-Scalar `P ∈ Sym(2)` (`c > 0`)**. -/
theorem arcsinh_all_nonscalar_no_local_hessian {c : ℝ} (hc : 0 < c)
    {z : EuclideanSpace ℝ (Fin 3)}
    (hns : ¬ ∃ a : ℝ, sym2Mat z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ z ∧
        ∀ᶠ x in nhds z, ∀ i j : Fin 3,
          arcsinhG c x i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) x (stdE i)) := by
  rintro ⟨ψ, hψ_cd, hψ_eq⟩
  rcases sym2_spectral_decomp z with ⟨Q, a, b, hQ1, hQ2, hz_eq, hsc_iff⟩
  have hne : a ≠ b := fun heq => hns (hsc_iff.mp heq)
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
  set ψ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => ψ (conjSym2CLM Q u)
  have hψ_cd' : ContDiffAt ℝ 3 ψ (conjSym2CLM Q y₀) := by rwa [← hz_eq]
  have hψ₀_cd : ContDiffAt ℝ 3 ψ₀ y₀ := hψ_cd'.comp y₀ (conjSym2CLM Q).contDiff.contDiffAt
  have hT_cd_ev : ∀ᶠ u in nhds y₀, ContDiffAt ℝ 2 ψ (conjSym2CLM Q u) :=
    (conjSym2CLM Q).continuous.continuousAt.eventually
      ((hψ_cd'.of_le (by norm_num)).eventually (by norm_num))
  have hψ_eq_ev : ∀ᶠ u in nhds y₀, ∀ i j : Fin 3,
      arcsinhG c (conjSym2CLM Q u) i j =
        inner ℝ (stdE j) (fderiv ℝ (gradient ψ) (conjSym2CLM Q u) (stdE i)) :=
    (conjSym2CLM Q).continuous.continuousAt.eventually (by rwa [← hz_eq])
  have hψ₀_eq : ∀ᶠ u in nhds y₀, ∀ i j : Fin 3,
      arcsinhG c u i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ₀) u (stdE i)) := by
    filter_upwards [hT_cd_ev, hψ_eq_ev] with u hcd hu i j
    have hpull := inner_fderiv_gradient_comp_affine
      (T := conjSym2CLM Q) (adjT := conjSym2CLM Qᵀ) (conjSym2CLM_adjoint hQ1 hQ2) 0
      (by simpa only [add_zero] using hcd) (stdE i) (stdE j)
    simp only [add_zero] at hpull
    rw [hpull]
    have hbilin :
        inner ℝ (conjSym2CLM Q (stdE j))
          (fderiv ℝ (gradient ψ) (conjSym2CLM Q u) (conjSym2CLM Q (stdE i))) =
        dotProduct (conjSym2CLM Q (stdE j))
          ((arcsinhG c (conjSym2CLM Q u)).mulVec (conjSym2CLM Q (stdE i))) := by
      have hsi : conjSym2CLM Q (stdE i) = ∑ p : Fin 3, conjSym2CLM Q (stdE i) p • stdE p := by
        ext k; fin_cases k <;> simp [stdE, Fin.sum_univ_three]
      have hsj : conjSym2CLM Q (stdE j) = ∑ q : Fin 3, conjSym2CLM Q (stdE j) q • stdE q := by
        ext k; fin_cases k <;> simp [stdE, Fin.sum_univ_three]
      have hgsym : ∀ p q : Fin 3,
          arcsinhG c (conjSym2CLM Q u) p q = arcsinhG c (conjSym2CLM Q u) q p := fun p q =>
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M q p) (arcsinhG_symm hc _)
      conv_lhs => rw [hsi, hsj]
      rw [map_sum, inner_sum]
      have hstep :
          ∑ p : Fin 3, inner ℝ (∑ q : Fin 3, conjSym2CLM Q (stdE j) q • stdE q)
            (fderiv ℝ (gradient ψ) (conjSym2CLM Q u) (conjSym2CLM Q (stdE i) p • stdE p)) =
          ∑ p : Fin 3, ∑ q : Fin 3,
            conjSym2CLM Q (stdE j) q * conjSym2CLM Q (stdE i) p *
              arcsinhG c (conjSym2CLM Q u) p q :=
        Finset.sum_congr rfl fun p _ => by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun q _ => by
            rw [map_smul, real_inner_smul_left, real_inner_smul_right, hu p q]; ring
      rw [hstep]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      simp_rw [hgsym]; ring
    have horth_eq : ∀ t : EuclideanSpace ℝ (Fin 3),
        conjSym2CLM Q t = WithLp.toLp 2 ((orthRep2 Q).mulVec t) := fun t => by
      have ht : t = ∑ s : Fin 3, t s • stdE s := by
        ext k; fin_cases k <;> simp [stdE, Fin.sum_univ_three]
      ext r; conv_lhs => rw [ht, Fin.sum_univ_three]
      simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
        inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hbilin, arcsinhG_conj_orth hc hQ1 hQ2 u, horth_eq, horth_eq]
    set R := orthRep2 Q
    rcases e16_orthRep2_orth hQ1 hQ2 with ⟨_, hR2⟩
    change arcsinhG c u i j =
      dotProduct (R.mulVec (stdE j)) ((R * arcsinhG c u * Rᵀ).mulVec (R.mulVec (stdE i)))
    rw [Matrix.dotProduct_mulVec]
    have hvm : Matrix.vecMul (R.mulVec (stdE j)) (R * arcsinhG c u * Rᵀ) =
        Matrix.vecMul (stdE j) (arcsinhG c u * Rᵀ) := by
      ext k
      have hmul : Rᵀ * (R * arcsinhG c u * Rᵀ) = arcsinhG c u * Rᵀ := by
        calc Rᵀ * (R * arcsinhG c u * Rᵀ)
            = (Rᵀ * R) * (arcsinhG c u * Rᵀ) := by simp only [Matrix.mul_assoc]
          _ = arcsinhG c u * Rᵀ := by rw [hR2, Matrix.one_mul]
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      rw [show ∑ l : Fin 3, (∑ m' : Fin 3, R l m' * stdE j m') * (R * arcsinhG c u * Rᵀ) l k =
          ∑ m' : Fin 3, stdE j m' * (Rᵀ * (R * arcsinhG c u * Rᵀ)) m' k by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring, hmul]
    rw [hvm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hR2, Matrix.mul_one]
    have hji : arcsinhG c u j i = arcsinhG c u i j :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (arcsinhG_symm hc u)
    simp [dotProduct, Matrix.mulVec, stdE, hji]
  have hcod := hessian_satisfies_codazzi hψ₀_cd 2 0 2
  dsimp only at hcod
  have h20 : (fun x => arcsinhG c x 2 0) =ᶠ[nhds y₀]
      fun x => inner ℝ (stdE 0) (fderiv ℝ (gradient ψ₀) x (stdE 2)) :=
    hψ₀_eq.mono fun x hx => hx 2 0
  have h22 : (fun x => arcsinhG c x 2 2) =ᶠ[nhds y₀]
      fun x => inner ℝ (stdE 2) (fderiv ℝ (gradient ψ₀) x (stdE 2)) :=
    hψ₀_eq.mono fun x hx => hx 2 2
  rw [← h20.fderiv_eq, ← h22.fderiv_eq] at hcod
  have hobs := arcsinhG_codazzi_diag_exact hc a b
  dsimp only at hobs
  have hnz : 4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
      (ne_of_gt (mul_pos (arcsinhScale_pos hc a)
        (sq_pos_of_pos (add_pos (arcsinhScale_pos hc a) (arcsinhScale_pos hc b)))))
  exact hnz (by rw [← hobs]; linarith)

/-- **Global Nowhere-Mirror-Descent on ALL of `Sym(2)` (No SPD Assumption!)**. -/
theorem arcsinh_sym2_nowhere_hessian_potential {c : ℝ} (hc : 0 < c)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ z ∈ U, ∀ i j : Fin 3,
          arcsinhG c z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  rintro ⟨ψ, hψ_cd, hψ_eq⟩
  rcases hU_ne with ⟨z₀, hz₀⟩
  have hex_ns : ∃ z ∈ U, ¬ ∃ a : ℝ, sym2Mat z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    by_cases hsc : ∃ a : ℝ, sym2Mat z₀ = a • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    · rcases hsc with ⟨a, hmat⟩
      have hz₀_eq : z₀ = WithLp.toLp 2 ![a, a, 0] := by
        have h : sym2Mat z₀ = sym2Mat (WithLp.toLp 2 ![a, a, 0]) := by
          rw [hmat]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat]
        simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec h
      have hmem : ∀ᶠ ε in nhds (0 : ℝ), z₀ + ε • stdE 0 ∈ U :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hU_open.mem_nhds hz₀)
      rcases Metric.eventually_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ
      refine ⟨z₀ + ε • stdE 0,
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ),
        ?_⟩
      rintro ⟨a', ha'⟩
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) ha'
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) ha'
      simp [sym2Mat, hz₀_eq, stdE] at h00 h11
      linarith
    · exact ⟨z₀, hz₀, hsc⟩
  rcases hex_ns with ⟨z, hzU, hns⟩
  refine arcsinh_all_nonscalar_no_local_hessian hc hns
    ⟨ψ, hψ_cd.contDiffAt (hU_open.mem_nhds hzU),
      Filter.eventually_of_mem (hU_open.mem_nhds hzU) hψ_eq⟩

/-- **Non-Integrable Horizontal Distribution at EVERY Non-Scalar `P ∈ Sym(2)` (`c > 0`)**. -/
theorem arcsinh_all_nonscalar_horizProj_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c : ℝ} (hc : 0 < c) {z : EuclideanSpace ℝ (Fin 3)}
    (hns : ¬ ∃ a : ℝ, sym2Mat z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ) (hθ : Φ θ = z)
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = arcsinhK c (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0 := by
  intro hall
  rcases arcsinhK_global_regular hc z with ⟨hK_d, hg_d, _, hKg_d, _⟩
  rw [← hθ] at hK_d hg_d hKg_d
  have hgK_ev : ∀ᶠ u in nhds (Φ θ), arcsinhG c u * arcsinhK c u = 1 :=
    Filter.Eventually.of_forall (arcsinhG_mul_arcsinhK hc)
  have hcod := (horizProj_lieBracket_eq_zero_iff_codazzi hΦ hK_d hg_d hclosed hgK_ev hKg_d).mp hall
  rw [hθ] at hcod
  exact hns ((arcsinhG_codazzi_flat_iff_scalar hc z).mp hcod)

/-- Exact block-diagonal splitting of `arcsinhFormN` on `block2ToN`. -/
private lemma arcsinhFormN_block_split {n : ℕ} (hn : 2 ≤ n)
    (M₂ U₂ V₂ : Matrix (Fin 2) (Fin 2) ℝ) (m_tail : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW_top : ∀ i j : Fin n, i.val < 2 → j.val < 2 → W i j = 0) :
    arcsinhFormN (block2ToN hn M₂ m_tail) (block2ToN hn U₂ 0) (block2ToN hn V₂ 0) =
      arcsinhFormN M₂ U₂ V₂ ∧
    arcsinhFormN (block2ToN hn M₂ m_tail) W (block2ToN hn V₂ 0) = 0 := by
  have h0 : 0 < n := lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := lt_of_lt_of_le (by decide) hn
  have hbmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, ∀ d e : Fin n → ℝ,
      block2ToN hn A d * block2ToN hn B e = block2ToN hn (A * B) (fun i => d i * e i) := by
    intro A B d e; ext i j
    simp only [Matrix.mul_apply, block2ToN, Matrix.of_apply]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · rw [dif_pos hi, dif_pos hj, Fin.sum_univ_two]
        rw [← Finset.sum_subset (s₁ := ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n))) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]; simp [hi, hj]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hge : ¬ k.val < 2 := by
            have hne0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
            have hne1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
            omega
          simp [hi, hge]
      · rw [dif_pos hi, dif_neg hj]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val < 2 <;> simp [hi, hj, hk]
    · rw [dif_neg hi, Finset.sum_eq_single i]
      · simp only [dif_neg hi, if_true]; by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [hi, Ne.symm hki]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hbt : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, ∀ d : Fin n → ℝ,
      (block2ToN hn A d)ᵀ = block2ToN hn Aᵀ d := fun A d => by
    ext i j; simp only [Matrix.transpose_apply, block2ToN, Matrix.of_apply]
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · simp [hi, hj]
    · simp [hi, hj, show j ≠ i from fun h => hj (h ▸ hi)]
    · simp [hi, hj, show i ≠ j from fun h => hi (h ▸ hj)]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hj, hij, Ne.symm hij]
  have hmid :
      block2ToN hn M₂ m_tail * block2ToN hn V₂ 0 + block2ToN hn V₂ 0 * block2ToN hn M₂ m_tail =
        block2ToN hn (M₂ * V₂ + V₂ * M₂) 0 := by
    rw [hbmul, hbmul]; ext i j
    simp only [Matrix.add_apply, block2ToN, Matrix.of_apply, Pi.zero_apply, mul_zero, zero_mul]
    split_ifs <;> simp
  constructor
  · unfold arcsinhFormN frobInnerN; congr 1
    rw [hmid, hbt, hbmul, Matrix.trace, Matrix.trace]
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
  · unfold arcsinhFormN frobInnerN; rw [hmid]
    have htr : (Wᵀ * block2ToN hn (M₂ * V₂ + V₂ * M₂) 0).trace = 0 := by
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · rw [hW_top j i hj hi, zero_mul]
      · simp [block2ToN, hj]
      · simp [block2ToN, hi]
      · simp [block2ToN, hi]
    rw [htr, mul_zero]

/-- **Global Nowhere-Mirror-Descent on ALL of `Sym(n)` (`n ≥ 2`, ANY `c > 0`, NO SPD Assumption!)**:
For EVERY dimension `n ≥ 2`, EVERY `c > 0`, and EVERY non-empty open set `U ⊆ SymCoord n`
(even around `P = 0` or an indefinite matrix!), NO `C³` potential `ψ` satisfies
`arcsinhFormN M (D(∇ψ)(p) u) v = ⟪u, v⟫` on `U`! -/
theorem arcsinh_symn_no_hessian_potential_on_open {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {U : Set (SymCoord n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ∃ ψ : SymCoord n → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ p ∈ U, ∀ M : Matrix (Fin n) (Fin n) ℝ,
          IsSymPSD M →
          M * M = (4 : ℝ) • (symMatOfCoord p * symMatOfCoord p) + c ^ 2 • 1 →
          ∀ u v : SymCoord n,
            arcsinhFormN M (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
              inner ℝ u v := by
  rintro ⟨ψ, hψ_cd, hψ_inv⟩
  rcases hU_ne with ⟨p₀, hp₀_mem⟩
  have h0 : 0 < n := lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := lt_of_lt_of_le (by decide) hn
  let i0 : Fin n := ⟨0, h0⟩
  let i1 : Fin n := ⟨1, h1⟩
  -- Step 1: produce `p ∈ U` with two distinct real eigenvalues `d i0 ≠ d i1`
  have hex_ns : ∃ (p : SymCoord n) (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      p ∈ U ∧ Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ d i0 ≠ d i1 ∧
      symMatOfCoord p = Q * Matrix.diagonal d * Qᵀ := by
    rcases real_symm_spectral (symMatOfCoord_transpose p₀) with ⟨Q, d, hQ1, hQ2, hspec⟩
    by_cases hall_eq : ∀ i j : Fin n, d i = d j
    · set t : ℝ := d i0
      have hp₀_mat : symMatOfCoord p₀ = Matrix.diagonal (fun _ => t) := by
        have hd_eq : Matrix.diagonal d = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; by_cases h : i = j <;> simp [h, t]; exact hall_eq j i0
        rw [hspec, hd_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
        ext i j; by_cases h : i = j <;> simp [h]
      let e00 : SymCoord n := coordOfSymMat (Matrix.of fun i j => if i = i0 ∧ j = i0 then 1 else 0)
      have hmem : ∀ᶠ ε in nhds (0 : ℝ), p₀ + ε • e00 ∈ U :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hU_open.mem_nhds hp₀_mem)
      rcases Metric.eventually_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ
      set d' : Fin n → ℝ := fun i => if i = i0 then t + ε else t
      refine ⟨p₀ + ε • e00, 1, d',
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ),
        by simp, by simp,
        by
          have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
          simp [d', hne]; linarith,
        ?_⟩
      have he00_sym : (Matrix.of fun i j : Fin n => if i = i0 ∧ j = i0 then (1 : ℝ) else 0)ᵀ =
          Matrix.of fun i j : Fin n => if i = i0 ∧ j = i0 then 1 else 0 := by
        ext i j; simp [and_comm]
      have hadd_m : symMatOfCoord (p₀ + ε • e00) = symMatOfCoord p₀ + ε • symMatOfCoord e00 := by
        ext i j; simp only [symMatOfCoord, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring
      rw [hadd_m, hp₀_mat, symMatOfCoord_coordOfSymMat he00_sym]
      ext i j
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, d']
      by_cases hij : i = j
      · subst hij; by_cases hi : i = i0 <;> simp [hi]
      · simp [hij]; intro hi hj; exact (hij (hi.trans hj.symm)).elim
    · push_neg at hall_eq
      rcases hall_eq with ⟨a, b, hab⟩
      let σ : Equiv.Perm (Fin n) := (Equiv.swap a i0).trans (Equiv.swap (Equiv.swap a i0 b) i1)
      have hσ0 : σ a = i0 := by
        simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
        have hne : i0 ≠ Equiv.swap a i0 b := by
          intro heq
          have := congrArg (Equiv.swap a i0) heq
          simp only [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
          exact hab (by have h1' : a = b := this; exact h1' ▸ rfl)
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
          simp [show i ≠ σ.symm k from fun h => hki (by rw [h, Equiv.apply_symm_apply])]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hP2 : Pᵀ * P = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp only [if_true, one_mul]
          by_cases hij : i = j <;> simp [hij, σ.symm.injective.eq_iff]
        · intro k _ hki; simp [hki]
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
          · intro k _ hki; simp [hki]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro k _ hki
          rw [Finset.sum_eq_zero, zero_mul]; intro l _
          have hne : i ≠ σ.symm k := fun h => hki (by rw [h, Equiv.apply_symm_apply])
          by_cases hlk : l = k
          · subst hlk; simp [hne]
          · simp [hlk]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      refine ⟨p₀, Q', d', hp₀_mem, hQ'1, hQ'2, ?_, ?_⟩
      · change d (σ.symm i0) ≠ d (σ.symm i1)
        rw [show σ.symm i0 = a by rw [← hσ0, Equiv.symm_apply_apply],
            show σ.symm i1 = b by rw [← hσ1, Equiv.symm_apply_apply]]
        exact hab
      · rw [hspec, ← hdiag]; simp only [Q', Matrix.transpose_mul, Matrix.mul_assoc]
  -- Step 2: restrict `ψ` to the `2 × 2` spectral slice and contradict `arcsinh_all_nonscalar_no_local_hessian`
  rcases hex_ns with ⟨p, Q, d, hpU, hQ1, hQ2, hd_ne, hp_spec⟩
  set m_tail : Fin n → ℝ := fun i => arcsinhScale c (d i)
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] SymCoord n := (conjSymNCLM Q).comp (linEmbed2ToNCLM hn)
  let adjT : SymCoord n →L[ℝ] EuclideanSpace ℝ (Fin 3) := (projNTo2CLM hn).comp (conjSymNCLM Qᵀ)
  let cShift : SymCoord n := conjSymNCLM Q (tailVec d)
  let φ : EuclideanSpace ℝ (Fin 3) → SymCoord n := fun z => T z + cShift
  have hadj : ∀ x y, inner ℝ (adjT x) y = inner ℝ x (T y) := fun x y => by
    change inner ℝ (projNTo2CLM hn (conjSymNCLM Qᵀ x)) y =
      inner ℝ x (conjSymNCLM Q (linEmbed2ToNCLM hn y))
    rw [projNTo2CLM_adjoint hn, conjSymNCLM_adjoint hQ1 hQ2]
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![d i0, d i1, 0]
  have hns_y₀ : ¬ ∃ a : ℝ, sym2Mat y₀ = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rintro ⟨a, ha⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) ha
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) ha
    simp [sym2Mat, y₀] at h00 h11
    exact hd_ne (h00.trans h11.symm)
  have hφ_y₀ : φ y₀ = p := by
    have hm_eq : symMatOfCoord (φ y₀) = symMatOfCoord p := by
      have hlin : φ y₀ = conjSymNCLM Q (linEmbed2ToNCLM hn y₀ + tailVec d) := by
        simp [φ, T, cShift, map_add]
      rw [hlin, symMatOfCoord_conjSymNCLM, symMatOfCoord_linEmbed_add_tail, hp_spec]
      congr 2; ext i j
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1 <;>
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
        · have hi' : i = i0 := Fin.ext hi0; have hj' : j = i0 := Fin.ext hj0
          rw [hi', hj']; simp [block2ToN, sym2Mat, y₀, i0]
        · have hi' : i = i0 := Fin.ext hi0; have hj' : j = i1 := Fin.ext hj1
          rw [hi', hj']; simp [block2ToN, sym2Mat, y₀, i0, i1, Fin.ext_iff]
        · have hi' : i = i1 := Fin.ext hi1; have hj' : j = i0 := Fin.ext hj0
          rw [hi', hj']; simp [block2ToN, sym2Mat, y₀, i0, i1, Fin.ext_iff]
        · have hi' : i = i1 := Fin.ext hi1; have hj' : j = i1 := Fin.ext hj1
          rw [hi', hj']; simp [block2ToN, sym2Mat, y₀, i1]
      · simp [block2ToN, hi, hj, show i ≠ j from fun heq => hj (heq ▸ hi)]
      · simp [block2ToN, hi, show i ≠ j from fun heq => hi (heq ▸ hj)]
      · by_cases hij : i = j
        · subst hij; simp [block2ToN, hi]
        · simp [block2ToN, hi, hij]
    simpa only [coordOfSymMat_symMatOfCoord] using congrArg coordOfSymMat hm_eq
  set ψ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ψ (φ z)
  have hU_ev : ∀ᶠ z in nhds y₀, φ z ∈ U :=
    (T.continuous.add continuous_const).continuousAt.eventually
      (by change ∀ᶠ y in nhds (φ y₀), y ∈ U; rw [hφ_y₀]; exact hU_open.mem_nhds hpU)
  have hψ₂_cd : ContDiffAt ℝ 3 ψ₂ y₀ :=
    (hψ_cd.contDiffAt (by rw [hφ_y₀]; exact hU_open.mem_nhds hpU)).comp y₀
      (T.contDiff.add contDiff_const).contDiffAt
  refine arcsinh_all_nonscalar_no_local_hessian hc hns_y₀ ⟨ψ₂, hψ₂_cd, ?_⟩
  filter_upwards [hU_ev] with z hzU
  have hbmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, ∀ d1 d2 : Fin n → ℝ,
      block2ToN hn A d1 * block2ToN hn B d2 = block2ToN hn (A * B) (fun i => d1 i * d2 i) := by
    intro A B d1 d2; ext i j
    simp only [Matrix.mul_apply, block2ToN, Matrix.of_apply]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · rw [dif_pos hi, dif_pos hj, Fin.sum_univ_two]
        rw [← Finset.sum_subset (s₁ := ({i0, i1} : Finset (Fin n))) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [i0, i1, Fin.ext_iff]), Finset.sum_singleton]
          simp [i0, i1, hi, hj]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hge : ¬ k.val < 2 := by
            have hne0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
            have hne1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
            omega
          simp [hi, hge]
      · rw [dif_pos hi, dif_neg hj]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val < 2 <;> simp [hi, hj, hk]
    · rw [dif_neg hi, Finset.sum_eq_single i]
      · simp only [dif_neg hi, if_true]; by_cases hij : i = j <;> simp [hij]
      · intro k _ hki; simp [hi, Ne.symm hki]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hbt : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, ∀ d1 : Fin n → ℝ,
      (block2ToN hn A d1)ᵀ = block2ToN hn Aᵀ d1 := fun A d1 => by
    ext i j; simp only [Matrix.transpose_apply, block2ToN, Matrix.of_apply]
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · simp [hi, hj]
    · simp [hi, hj, show j ≠ i from fun h => hj (h ▸ hi)]
    · simp [hi, hj, show i ≠ j from fun h => hi (h ▸ hj)]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hj, hij, Ne.symm hij]
  -- Build the global symmetric PSD square root `M = Q block(arcsinhM c z, m_tail) Qᵀ`
  set M₂ : Matrix (Fin 2) (Fin 2) ℝ := arcsinhM c z
  have hM₂_spec := arcsinhM_spec hc z
  have hM₂_pd : IsSymPDN M₂ := hM₂_spec.1
  set Mblk : Matrix (Fin n) (Fin n) ℝ := block2ToN hn M₂ m_tail
  have hMblk_psd : IsSymPSD Mblk := by
    refine ⟨by rw [hbt, hM₂_pd.1], fun v => ?_⟩
    set v₂ : Fin 2 → ℝ := ![v i0, v i1]
    have hquad : dotProduct v (Mblk.mulVec v) =
        dotProduct v₂ (M₂.mulVec v₂) +
          ∑ i : Fin n, if i.val < 2 then 0 else m_tail i * v i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Mblk, block2ToN, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨by simp [i0, i1, Fin.ext_iff], Finset.mem_univ i1⟩)]
      have htail :
          ∑ i ∈ (Finset.univ.erase i0).erase i1,
            v i * ∑ j : Fin n, (if hi : i.val < 2 then
              if hj : j.val < 2 then M₂ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
              else if i = j then m_tail i else 0) * v j =
          ∑ i : Fin n, if i.val < 2 then 0 else m_tail i * v i ^ 2 := by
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
      have htop : ∀ (idx : Fin n) (hidx : idx.val < 2),
          ∑ j : Fin n, (if hj : j.val < 2 then M₂ ⟨idx.val, hidx⟩ ⟨j.val, hj⟩ else 0) * v j =
          M₂ ⟨idx.val, hidx⟩ 0 * v i0 + M₂ ⟨idx.val, hidx⟩ 1 * v i1 := fun idx hidx => by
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
      rw [htop i0 hi0_lt, htop i1 hi1_lt]
      simp [v₂, i0, i1, Fin.sum_univ_two]; ring
    rw [hquad]
    have h1_nn : 0 ≤ dotProduct v₂ (M₂.mulVec v₂) :=
      if h : v₂ = 0 then by simp [h] else le_of_lt (hM₂_pd.2 v₂ h)
    have h2_nn : 0 ≤ ∑ i : Fin n, if i.val < 2 then 0 else m_tail i * v i ^ 2 :=
      Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (le_of_lt (arcsinhScale_pos hc (d i))) (sq_nonneg _)
    linarith
  set M : Matrix (Fin n) (Fin n) ℝ := Q * Mblk * Qᵀ
  have hM_psd : IsSymPSD M := by
    refine ⟨by simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hMblk_psd.1,
        Matrix.mul_assoc], fun v => ?_⟩
    set u := Qᵀ.mulVec v
    have hq : dotProduct v (M.mulVec v) = dotProduct u (Mblk.mulVec u) := by
      rw [show M = Q * Mblk * Qᵀ from rfl, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvu : Matrix.vecMul v Q = u := by
        ext i; simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvu]
    rw [hq]; exact hMblk_psd.2 u
  have hM_sq : M * M = (4 : ℝ) • (symMatOfCoord (φ z) * symMatOfCoord (φ z)) + c ^ 2 • 1 := by
    have hlin : φ z = conjSymNCLM Q (linEmbed2ToNCLM hn z + tailVec d) := by
      simp [φ, T, cShift, map_add]
    rw [show M = Q * Mblk * Qᵀ from rfl, e16_conj_orth_mul hQ2, hlin,
      symMatOfCoord_conjSymNCLM, symMatOfCoord_linEmbed_add_tail, e16_conj_orth_mul hQ2]
    have hblk_sq : Mblk * Mblk =
        (4 : ℝ) • (block2ToN hn (sym2Mat z) d * block2ToN hn (sym2Mat z) d) + c ^ 2 • 1 := by
      rw [hbmul, hbmul, hM₂_spec.2]
      ext i j; by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · simp [block2ToN, hi, hj, Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
      · simp [block2ToN, hi, hj, Matrix.one_apply, show i ≠ j from fun h => hj (h ▸ hi)]
      · simp [block2ToN, hi, Matrix.one_apply, show i ≠ j from fun h => hi (h ▸ hj)]
      · by_cases hij : i = j
        · subst hij; simp only [block2ToN, Matrix.of_apply, dif_neg hi, if_true,
            Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, m_tail]
          nlinarith [arcsinhScale_sq c (d i)]
        · simp [block2ToN, hi, hij]
    rw [hblk_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  -- Verify `arcsinhK c z * H₂ = 1` via block splitting!
  set H₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r s => inner ℝ (stdE r) (fderiv ℝ (gradient ψ₂) z (stdE s))
  have hKH : arcsinhK c z * H₂ = 1 := by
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
    have hinv_eq := hψ_inv (φ z) hzU M hM_psd hM_sq (T (stdE b)) (T (stdE a))
    rw [show inner ℝ (T (stdE b)) (T (stdE a)) = if a = b then 1 else 0 by
      rw [← hadj]
      have hproj_id : adjT (T (stdE b)) = stdE b := by
        change projNTo2CLM hn (conjSymNCLM Qᵀ (conjSymNCLM Q (linEmbed2ToNCLM hn (stdE b)))) = stdE b
        have hc' : conjSymNCLM Qᵀ (conjSymNCLM Q (linEmbed2ToNCLM hn (stdE b))) =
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
        rw [hc']; ext r; fin_cases r <;> simp [projNTo2CLM, linEmbed2ToNCLM, stdE]
      rw [hproj_id]; simp [stdE, PiLp.inner_apply]
      fin_cases a <;> fin_cases b <;> norm_num] at hinv_eq
    set Wblk : Matrix (Fin n) (Fin n) ℝ :=
      symMatOfCoord (conjSymNCLM Qᵀ w) - block2ToN hn (sym2Mat w₂) 0
    have hW_top : ∀ i j : Fin n, i.val < 2 → j.val < 2 → Wblk i j = 0 := by
      intro i j hi hj
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1 <;>
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
      · have hi' : i = i0 := Fin.ext hi0; have hj' : j = i0 := Fin.ext hj0
        rw [hi', hj']; simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i0]
      · have hi' : i = i0 := Fin.ext hi0; have hj' : j = i1 := Fin.ext hj1
        rw [hi', hj']
        have hle : i0 ≤ i1 := Fin.le_def.mpr (Nat.zero_le 1)
        have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
        simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i0, i1, hle, hne]
      · have hi' : i = i1 := Fin.ext hi1; have hj' : j = i0 := Fin.ext hj0
        rw [hi', hj']
        have hnot : ¬ i1 ≤ i0 := by rw [Fin.le_def]; change ¬ (1 ≤ 0); decide
        simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i0, i1, hnot]
      · have hi' : i = i1 := Fin.ext hi1; have hj' : j = i1 := Fin.ext hj1
        rw [hi', hj']; simp [Wblk, block2ToN, sym2Mat, w₂, projNTo2CLM, symMatOfCoord, i1]
    have hw_eq : symMatOfCoord w = Q * (block2ToN hn (sym2Mat w₂) 0 + Wblk) * Qᵀ := by
      simp only [Wblk, add_sub_cancel, symMatOfCoord_conjSymNCLM, Matrix.transpose_transpose]
      calc symMatOfCoord w
          = (Q * Qᵀ) * symMatOfCoord w * (Q * Qᵀ) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * symMatOfCoord w * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    have hTa_eq : symMatOfCoord (T (stdE a)) = Q * block2ToN hn (sym2Mat (stdE a)) 0 * Qᵀ := by
      change symMatOfCoord (conjSymNCLM Q (linEmbed2ToNCLM hn (stdE a))) = _
      rw [symMatOfCoord_conjSymNCLM, symMatOfCoord_linEmbed2ToN]; rfl
    rw [hw_eq, hTa_eq, e16_arcsinhFormN_conj_orth hQ2] at hinv_eq
    have hadd : arcsinhFormN Mblk (block2ToN hn (sym2Mat w₂) 0 + Wblk)
          (block2ToN hn (sym2Mat (stdE a)) 0) =
        arcsinhFormN Mblk (block2ToN hn (sym2Mat w₂) 0) (block2ToN hn (sym2Mat (stdE a)) 0) +
        arcsinhFormN Mblk Wblk (block2ToN hn (sym2Mat (stdE a)) 0) := by
      unfold arcsinhFormN frobInnerN
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, mul_add]
    rcases arcsinhFormN_block_split hn M₂ (sym2Mat w₂) (sym2Mat (stdE a)) m_tail Wblk hW_top
      with ⟨hmain, hzero⟩
    rw [hadd, hmain, hzero, add_zero] at hinv_eq
    have hK_eq := arcsinhK_eq_arcsinhFormN c z w₂ (stdE a)
    rw [← hK_eq] at hinv_eq
    have hw₂_coord : ∀ r : Fin 3, w₂ r = H₂ r b := fun r => by
      rw [hpull_e r, real_inner_comm, inner_stdE_left]
    have hKsym_all : ∀ r : Fin 3, arcsinhK c z a r = arcsinhK c z r a := fun r => by
      have ht : arcsinhK c z r a = arcsinhK c z a r := by
        simpa only [Matrix.transpose_apply] using
          congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X a r) (arcsinhK_symm hc z)
      exact ht.symm
    calc (arcsinhK c z * H₂) a b
        = ∑ r : Fin 3, arcsinhK c z a r * H₂ r b := by rw [Matrix.mul_apply]
      _ = ∑ r : Fin 3, w₂ r * arcsinhK c z r a :=
            Finset.sum_congr rfl fun r _ => by rw [hKsym_all r, ← hw₂_coord r, mul_comm]
      _ = dotProduct w₂.ofLp ((arcsinhK c z).mulVec (stdE a).ofLp) := by
            fin_cases a <;> simp [dotProduct, Matrix.mulVec, stdE, Fin.sum_univ_three]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by rw [hinv_eq, Matrix.one_apply]
  have hH_eq : H₂ = arcsinhG c z := by
    calc H₂ = (arcsinhG c z * arcsinhK c z) * H₂ := by rw [arcsinhG_mul_arcsinhK hc z, Matrix.one_mul]
      _ = arcsinhG c z * (arcsinhK c z * H₂) := by simp only [Matrix.mul_assoc]
      _ = arcsinhG c z := by rw [hKH, Matrix.mul_one]
  intro i j
  have hji : arcsinhG c z j i = H₂ j i :=
    congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X j i) hH_eq.symm
  have hgsym_z : arcsinhG c z i j = arcsinhG c z j i :=
    congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X j i) (arcsinhG_symm hc z)
  rw [hgsym_z, hji]; simp [H₂]

/-- **Direct `E05.deepNTK2` Factorization Corollary (ALL `n ≥ 2`, ALL `c ≠ 0`, ALL Open `U ⊆ Sym(n)`)**:
No non-empty open set `U ⊆ SymCoord n` (including around `P = 0` or indefinite matrices!) admits a
`C³` static mirror-descent potential whose Hessian is inverse to the `L = 2`, scalar-imbalance
`C = c I_n` neural tangent kernel `E05.deepNTK2`! -/
theorem unbal_l2_symn_nowhere_mirror_descent {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0)
    {U : Set (SymCoord n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ∃ ψ : SymCoord n → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ p ∈ U, ∀ W : DeepWeights 2 (fun _ => n) ℝ,
          W 1 * W 0 = symMatOfCoord p →
          deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ) →
          ∀ u v : SymCoord n,
            deepNTK2 W (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
              inner ℝ u v := by
  rintro ⟨ψ, hψ_cd, hψ_inv⟩
  refine arcsinh_symn_no_hessian_potential_on_open hn (abs_pos.mpr hc) hU_open hU_ne
    ⟨ψ, hψ_cd, fun p hp M hM_psd hM_sq u v => ?_⟩
  rcases unbal_l2_exists_factorization c (symMatOfCoord_transpose p) with
    ⟨W, M', hW10, hC, hM'_psd, hM'_sq, hntk⟩
  have hM_eq : M' = M := by
    have hsq_eq : M' ^ 2 = M ^ 2 := by
      rw [sq, sq, hM'_sq, hM_sq, sq_abs]
    exact sym_psd_pow_inj (by decide : 1 ≤ 2) hM'_psd hM_psd hsq_eq
  rw [← hM_eq, ← hntk]
  exact hψ_inv p hp W hW10 hC u v

end TheoryLab.NNSubRiemannian
