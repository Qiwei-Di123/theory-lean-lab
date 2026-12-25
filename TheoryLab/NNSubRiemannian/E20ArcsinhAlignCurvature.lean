import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.E05DeepLinear
import TheoryLab.NNSubRiemannian.E12FactorizationMirrorTrichotomy
import TheoryLab.NNSubRiemannian.E13DeepBuresCodazzi
import TheoryLab.NNSubRiemannian.E14DeepSymRootAndScalar
import TheoryLab.NNSubRiemannian.E15UniversalSpdNoMirror
import TheoryLab.NNSubRiemannian.E16MatrixArcsinh
import TheoryLab.NNSubRiemannian.E17DiagonalQPotential
import TheoryLab.NNSubRiemannian.E18AllDepthDaleckiiKrein
import TheoryLab.NNSubRiemannian.E19LoewnerDepthSpeedup

/-!
# E20: Complete `Sym(n)` Arcsinh Loewner Sandwich, Global Isospectral Alignment-Time Speedup & Exact `L ≥ 1` Spectral-Cone Curvature

Closes all three minor transparency notes from `E19` and establishes the exact Riemannian
sectional curvature of deep balanced linear networks in `2×2` spectral-cone coordinates:

1. **Complete `Sym(n)` (`n ≥ 1`, `c > 0`) `L = 2` Arcsinh Loewner Sandwich & Phase Transition**:
   - Upgrades `E19.cothScaled_deriv_strictMonoOn_Ioi` to `StrictConvexOn ℝ (Set.Ici 0) cothScaled`.
   - Defines `arcsinhNtkOp M V := ½ (M V + V M)` and `qPotNtkOp c Q d V`, proves exact eigenbasis
     diagonalization of `arcsinhNtkOp`, exact two-sided operator invertibility with
     `E19.arcsinhMetricOp`, and exact identification with `E16.arcsinhFormN M V V`.
   - Proves the universal mode identity `2 / (s_c(a) + s_c(b)) = ρ_2(δ_c(a, b)) · qPotDKEntry c a b`
     for **all** `(a, b) ∈ ℝ²` and `c > 0`, where `δ_c(a, b) = (arsinh(2a/c) - arsinh(2b/c)) / 2`.
   - Proves the sharp two-sided Loewner sandwich on **all** of `Sym(n)` (including `P = 0` and
     indefinite matrices): `ρ_2(δ_max) · H_c^{spec} ≼ g_c^{mat} ≼ H_c^{spec}` and
     `K_c^{spec} ≼ K_c^{mat} ≼ ρ_2(δ_max)⁻¹ · K_c^{spec}`, with exact attainment on the symmetric
     `(argmax, argmin)` rotation mode, scalar equality `iff` `∃ a, P = a • 1`, and complete
     `c → ∞` / `c → 0⁺` phase transition (`1` / `0` / `ρ_2(½ log(|d_max|/|d_min|))`).
2. **Global Isospectral Eigenvector-Alignment ODE & Exact Convergence-Time Speedup**:
   - Defines `alignAngle φ₀ γ t = arctan(tan φ₀ · exp(-γ t))`, proves the exact global ODE
     `φ'(t) = -(γ / 2) sin(2 φ(t))` on all of `ℝ`, monotonicity, decay to `0`, and unique hitting
     time `T = log(tan φ₀ / tan ε) / γ > 0`.
   - Proves the exact global orbit tangent derivative
     `d/dθ (R(θ) diag(a, b) R(θ)ᵀ) = √2 (a - b) E₂(θ)` and verifies the Riemannian gradient-flow
     projection identity `⟨P'(t), E₂(θ(t))⟩_F = -K₂₂ ⟨P(t) - diag(a, b), E₂(θ(t))⟩_F` for all `t ∈ ℝ`.
   - Proves exact hitting-time ratios `T_mat / T_spec = ρ_L(½ log(a/b)) < 1` (all balanced `L ≥ 2`,
     strictly shrinking with `L` and bounded below by `ρ_∞`) and `ρ_2(δ_c(a, b)) < 1` (unbalanced
     `L = 2`, all `c > 0, b < a`), plus the exact `κ = 64` hitting-time table.
3. **Exact `SO(2)`-Symmetric Metric-Cone Pullback & Sectional Curvature (`L = 1, 2, 3, 4, ..., ∞`)**:
   - For `S(r, φ, θ) = R(θ) diag(r cos φ, r sin φ) R(θ)ᵀ`, `P = S^L` (`L = m + 1`), proves the exact
     orthogonal metric-cone pullback `L (dr² + r² (dφ² + f_L(φ)² dθ²))` with
     `f_L(φ)² = (2/L) (cos^L φ - sin^L φ)² / K₂₂(m, cos φ, sin φ) = (2/L) cos(2φ) (cos^L φ - sin^L φ)/(cos^L φ + sin^L φ)`.
   - Proves exact link curvature `K_link = -f''/f` and ambient cone sectional curvature
     `K_cone = (K_link - 1) / (L r²)`:
     - `L = 1`: `f₁(φ) = 2 sin(π/4 - φ)`, `K_link ≡ 1`, `K_cone ≡ 0` (flat Euclidean);
     - `L = 2`: `f₂(φ) = cos(2φ)`, `K_link ≡ 4`, `K_cone ≡ 3 / (2 r²) = 3 / (2 Tr P)` (Takatsu / BW);
     - `L = 3`: `f₃(φ)² = (2/3)(1-t)(2+t)/(2-t)`, `K_link = (32+48t+t⁴)/(4-t²)²` (`t = sin 2φ`),
       strictly increasing `2 → 9` (**8×** concentration of `K_link - 1`);
     - `L = 4`: `f₄(φ)² = (1-t²)/(2-t²)`, `K_link = 8(1+t²)/(2-t²)²`, strictly increasing `2 → 16`
       (**15×** concentration of `K_link - 1`).
   - Proves the exact all-depth scalar limit `6 (1 - f_L(π/4 - ε)/(2ε)) / ε² → L²` as `ε → 0⁺`,
     yielding `K_L(c I₂) = (L² - 1) / (2 L c^{2/L})` (`0, 3/4, 4/3, 15/8, 35/12` at `c = 1`).
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `cothScaled` Strict Convexity & Complete `Sym(n)` Arcsinh Loewner Sandwich -/

private lemma e20_hasDerivAt_cothScaled_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt cothScaled ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := by
  have hsh_pos : 0 < Real.sinh t := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -t < t by linarith)]
  have hsh_ne : Real.sinh t ≠ 0 := ne_of_gt hsh_pos
  have hd_sinh : HasDerivAt Real.sinh (Real.cosh t) t := by
    have h := ((Real.hasDerivAt_exp t).sub
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      change Real.sinh x = (Real.exp x - Real.exp (-x)) / 2; exact Real.sinh_eq x)).congr_deriv ?_
    rw [Real.cosh_eq]; ring
  have hd_cosh : HasDerivAt Real.cosh (Real.sinh t) t := by
    have h := ((Real.hasDerivAt_exp t).add
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      change Real.cosh x = (Real.exp x + Real.exp (-x)) / 2; exact Real.cosh_eq x)).congr_deriv ?_
    rw [Real.sinh_eq]; ring
  have hnum : HasDerivAt (fun x : ℝ => x * Real.cosh x)
      (Real.cosh t + t * Real.sinh t) t := by
    simpa [id, one_mul] using (hasDerivAt_id t).mul hd_cosh
  have hquot : HasDerivAt (fun x : ℝ => x * Real.cosh x / Real.sinh x)
      ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := by
    refine (hnum.div hd_sinh hsh_ne).congr_deriv ?_
    have hpyth : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [hsh_ne]; nlinarith [hpyth]
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  exact cothScaled_of_ne (ne_of_gt hx)

/-- Bundled strict convexity of `cothScaled` on `[0, ∞)` (closing E19 Minor Diff (a)). -/
theorem cothScaled_strictConvexOn_Ici : StrictConvexOn ℝ (Set.Ici 0) cothScaled := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) continuous_cothScaled.continuousOn ?_
  intro x hx y hy hlt
  have hxp : 0 < x := by simpa [interior_Ici] using hx
  have hyp : 0 < y := by simpa [interior_Ici] using hy
  rw [(e20_hasDerivAt_cothScaled_of_pos hxp).deriv, (e20_hasDerivAt_cothScaled_of_pos hyp).deriv]
  exact cothScaled_deriv_strictMonoOn_Ioi hxp hyp hlt

/-- Exact `arsinhFun` derivative `(√(u² + 1))⁻¹` on all of `ℝ`. -/
lemma hasDerivAt_arsinhFun (u : ℝ) :
    HasDerivAt arsinhFun (Real.sqrt (u ^ 2 + 1))⁻¹ u := by
  have hsq_pos : 0 < u ^ 2 + 1 := by nlinarith [sq_nonneg u]
  have hr_pos : 0 < Real.sqrt (u ^ 2 + 1) := Real.sqrt_pos.mpr hsq_pos
  have harg_pos : 0 < u + Real.sqrt (u ^ 2 + 1) := by
    have : |u| < Real.sqrt (u ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    linarith [neg_abs_le u]
  have hinner : HasDerivAt (fun x : ℝ => x + Real.sqrt (x ^ 2 + 1))
      (1 + u / Real.sqrt (u ^ 2 + 1)) u := by
    have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).add_const 1)
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + 1))
        (2 * u / (2 * Real.sqrt (u ^ 2 + 1))) u :=
      (Real.hasDerivAt_sqrt (ne_of_gt hsq_pos)).comp u hpoly |>.congr_deriv (by ring)
    exact ((hasDerivAt_id u).add hsqrt).congr_deriv (by field_simp [ne_of_gt hr_pos])
  refine (hinner.log (ne_of_gt harg_pos)).congr_deriv ?_
  field_simp [ne_of_gt hr_pos, ne_of_gt harg_pos]; ring

/-- `arsinhFun` is strictly increasing on all of `ℝ`. -/
lemma arsinhFun_strictMono : StrictMono arsinhFun :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_arsinhFun u).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u]))

/-- Symmetrized Lyapunov / matrix-arcsinh NTK operator `K_c^{mat}(V) = ½ (M V + V M)`. -/
noncomputable def arcsinhNtkOp {n : ℕ} (M V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2⁻¹ : ℝ) • (M * V + V * M)

/-- Inverse spectral `Q_c` NTK operator `K_c^{spec} = (H_c^{spec})⁻¹`. -/
noncomputable def qPotNtkOp {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => (qPotDKEntry c (d i) (d j))⁻¹ * (Qᵀ * V * Q) i j) * Qᵀ

private lemma e20_conj_diag_op {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ2 : Qᵀ * Q = 1)
    (w : Fin n → Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    Qᵀ * (Q * Matrix.of (fun i j => w i j * W i j) * Qᵀ) * Q =
      Matrix.of (fun i j => w i j * W i j) := by
  calc Qᵀ * (Q * Matrix.of (fun i j => w i j * W i j) * Qᵀ) * Q
      = (Qᵀ * Q) * Matrix.of (fun i j => w i j * W i j) * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = Matrix.of (fun i j => w i j * W i j) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]

private lemma e20_frobInnerN_conj_orth' {n : ℕ} {Q A B : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) :
    frobInnerN (Qᵀ * A * Q) (Qᵀ * B * Q) = frobInnerN A B := by
  unfold frobInnerN
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : Qᵀ * (Aᵀ * Q) * (Qᵀ * B * Q) = Qᵀ * (Aᵀ * B) * Q := by
    calc Qᵀ * (Aᵀ * Q) * (Qᵀ * B * Q)
        = Qᵀ * Aᵀ * (Q * Qᵀ) * B * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (Aᵀ * B) * Q := by rw [hQ1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hQ1, Matrix.one_mul]

private lemma e20_frob_quad_eigen {n : ℕ} {Q V : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (w : Fin n → Fin n → ℝ) :
    frobInnerN V (Q * Matrix.of (fun i j => w i j * (Qᵀ * V * Q) i j) * Qᵀ) =
      ∑ i : Fin n, ∑ j : Fin n, w i j * (Qᵀ * V * Q) i j ^ 2 := by
  rw [← e20_frobInnerN_conj_orth' hQ1 (A := V), e20_conj_diag_op hQ2]
  unfold frobInnerN Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact eigenbasis diagonalization of `arcsinhNtkOp`. -/
theorem arcsinhNtkOp_eigen_diag {n : ℕ} {c : ℝ} {M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ2 : Qᵀ * Q = 1)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    Qᵀ * arcsinhNtkOp M V * Q =
      Matrix.of (fun i j =>
        ((arcsinhScale c (d i) + arcsinhScale c (d j)) / 2) * (Qᵀ * V * Q) i j) := by
  ext i j
  unfold arcsinhNtkOp
  rw [hMspec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have h1 : Qᵀ * (Q * Matrix.diagonal (fun a => arcsinhScale c (d a)) * Qᵀ * V) * Q =
      Matrix.diagonal (fun a => arcsinhScale c (d a)) * (Qᵀ * V * Q) := by
    calc Qᵀ * (Q * Matrix.diagonal (fun a => arcsinhScale c (d a)) * Qᵀ * V) * Q
        = (Qᵀ * Q) * Matrix.diagonal (fun a => arcsinhScale c (d a)) * (Qᵀ * V * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => arcsinhScale c (d a)) * (Qᵀ * V * Q) := by
            rw [hQ2, Matrix.one_mul]
  have h2 : Qᵀ * (V * (Q * Matrix.diagonal (fun a => arcsinhScale c (d a)) * Qᵀ)) * Q =
      (Qᵀ * V * Q) * Matrix.diagonal (fun a => arcsinhScale c (d a)) := by
    calc Qᵀ * (V * (Q * Matrix.diagonal (fun a => arcsinhScale c (d a)) * Qᵀ)) * Q
        = (Qᵀ * V * Q) * Matrix.diagonal (fun a => arcsinhScale c (d a)) * (Qᵀ * Q) := by
            simp only [Matrix.mul_assoc]
      _ = (Qᵀ * V * Q) * Matrix.diagonal (fun a => arcsinhScale c (d a)) := by
            rw [hQ2, Matrix.mul_one]
  rw [h1, h2]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.of_apply]
  ring

/-- Exact two-sided operator invertibility between `arcsinhNtkOp M` and `arcsinhMetricOp c Q d`. -/
theorem arcsinhMetricOp_two_sided_inverse {n : ℕ} {c : ℝ} (hc : 0 < c)
    {M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    arcsinhNtkOp M (arcsinhMetricOp c Q d V) = V ∧
    arcsinhMetricOp c Q d (arcsinhNtkOp M V) = V := by
  have hs_ne : ∀ i j, arcsinhScale c (d i) + arcsinhScale c (d j) ≠ 0 := fun i j =>
    ne_of_gt (add_pos (arcsinhScale_pos hc (d i)) (arcsinhScale_pos hc (d j)))
  constructor
  · have h := arcsinhNtkOp_eigen_diag hQ2 hMspec (arcsinhMetricOp c Q d V)
    unfold arcsinhMetricOp at h
    rw [e20_conj_diag_op hQ2] at h
    have heq : Qᵀ * arcsinhNtkOp M (arcsinhMetricOp c Q d V) * Q = Qᵀ * V * Q := by
      unfold arcsinhMetricOp
      rw [h]; ext i j; simp only [Matrix.of_apply]; field_simp [hs_ne i j]
    calc arcsinhNtkOp M (arcsinhMetricOp c Q d V)
        = (Q * Qᵀ) * arcsinhNtkOp M (arcsinhMetricOp c Q d V) * (Q * Qᵀ) := by
            rw [hQ1, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * arcsinhNtkOp M (arcsinhMetricOp c Q d V) * Q) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Qᵀ * V * Q) * Qᵀ := by rw [heq]
      _ = (Q * Qᵀ) * V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  · unfold arcsinhMetricOp
    rw [arcsinhNtkOp_eigen_diag hQ2 hMspec V]
    have heq : Matrix.of (fun i j =>
        (2 / (arcsinhScale c (d i) + arcsinhScale c (d j))) *
          (Matrix.of fun i j =>
            ((arcsinhScale c (d i) + arcsinhScale c (d j)) / 2) * (Qᵀ * V * Q) i j) i j) =
        Qᵀ * V * Q := by
      ext i j; simp only [Matrix.of_apply]; field_simp [hs_ne i j]
    rw [heq]
    calc Q * (Qᵀ * V * Q) * Qᵀ = (Q * Qᵀ) * V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]

/-- Exact identification of `E16.arcsinhFormN M V V` with `⟨V, arcsinhNtkOp M V⟩_F` and its
eigenbasis quadratic form. -/
lemma arcsinhFormN_eq_eigen {n : ℕ} {c : ℝ} {M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    arcsinhFormN M V V = frobInnerN V (arcsinhNtkOp M V) ∧
    frobInnerN V (arcsinhNtkOp M V) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((arcsinhScale c (d i) + arcsinhScale c (d j)) / 2) * (Qᵀ * V * Q) i j ^ 2 := by
  have h1 : arcsinhFormN M V V = frobInnerN V (arcsinhNtkOp M V) := by
    unfold arcsinhFormN arcsinhNtkOp frobInnerN
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨h1, ?_⟩
  have heig : arcsinhNtkOp M V =
      Q * Matrix.of (fun i j =>
        ((arcsinhScale c (d i) + arcsinhScale c (d j)) / 2) * (Qᵀ * V * Q) i j) * Qᵀ := by
    rw [← arcsinhNtkOp_eigen_diag hQ2 hMspec V]
    symm
    calc Q * (Qᵀ * arcsinhNtkOp M V * Q) * Qᵀ
        = (Q * Qᵀ) * arcsinhNtkOp M V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = arcsinhNtkOp M V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  rw [heig, e20_frob_quad_eigen hQ1 hQ2]

/-- **Universal `L = 2` Arcsinh Mode Identity (All `c > 0`, All `a, b ∈ ℝ`)**:
`2 / (s_c(a) + s_c(b)) = ρ_2(δ_c(a, b)) · qPotDKEntry c a b` where
`δ_c(a, b) = (arsinh(2a/c) - arsinh(2b/c)) / 2` (holds on both `a ≠ b` and `a = b`). -/
theorem arcsinh_mode_eq_rhoDepth_two_mul_qPotDKEntry {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let δ : ℝ := (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    2 / (arcsinhScale c a + arcsinhScale c b) = rhoDepth 2 δ * qPotDKEntry c a b := by
  intro δ
  by_cases hab : a = b
  · subst hab
    have hδ0 : δ = 0 := by dsimp only [δ]; ring
    rw [hδ0, rhoDepth_zero, one_mul, qPotDKEntry, if_pos rfl]
    have hpos : 0 < arcsinhScale c a := arcsinhScale_pos hc a
    unfold qPot'' arcsinhScalar'' arcsinhScale
    rw [show Real.sqrt (4 * a ^ 2 + c ^ 2) + Real.sqrt (4 * a ^ 2 + c ^ 2) =
        2 * Real.sqrt (4 * a ^ 2 + c ^ 2) by ring]
    field_simp [ne_of_gt hpos]
  · rcases arcsinhG_rot_eq_tanh_div_mul_dk hc hab with ⟨hδ_ne, heq⟩
    rw [arcsinhG_diag_eq hc a b] at heq
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at heq
    rw [rhoDepth_two hδ_ne, qPotDKEntry, if_neg hab]
    exact heq

/-- **Complete `Sym(n)` (`n ≥ 1`, `c > 0`) `L = 2` Arcsinh Loewner Sandwich, Sharpness & Scalar `iff`**
(closing E19 Minor Diff (b)): works on **all** of `Sym(n)`, including `P = 0` and indefinite matrices! -/
theorem arcsinh_symn_loewner_sandwich_and_sharpness {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {P M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hPspec : P = Q * Matrix.diagonal d * Qᵀ)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ) :
    let d_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ d
    let d_min := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ d
    let δ_max := (arsinhFun (2 * d_max / c) - arsinhFun (2 * d_min / c)) / 2
    (∀ V : Matrix (Fin n) (Fin n) ℝ,
      arcsinhNtkOp M (arcsinhMetricOp c Q d V) = V ∧
      arcsinhMetricOp c Q d (arcsinhNtkOp M V) = V ∧
      rhoDepth 2 δ_max * frobInnerN V (qPotHessOp c Q d V) ≤
        frobInnerN V (arcsinhMetricOp c Q d V) ∧
      frobInnerN V (arcsinhMetricOp c Q d V) ≤ frobInnerN V (qPotHessOp c Q d V) ∧
      frobInnerN V (qPotNtkOp c Q d V) ≤ arcsinhFormN M V V ∧
      arcsinhFormN M V V ≤ (rhoDepth 2 δ_max)⁻¹ * frobInnerN V (qPotNtkOp c Q d V)) ∧
    (∃ Vstar : Matrix (Fin n) (Fin n) ℝ, Vstarᵀ = Vstar ∧ Vstar ≠ 0 ∧
      frobInnerN Vstar (arcsinhMetricOp c Q d Vstar) =
        rhoDepth 2 δ_max * frobInnerN Vstar (qPotHessOp c Q d Vstar) ∧
      arcsinhFormN M Vstar Vstar =
        (rhoDepth 2 δ_max)⁻¹ * frobInnerN Vstar (qPotNtkOp c Q d Vstar)) ∧
    ((∀ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ = V →
        frobInnerN V (arcsinhMetricOp c Q d V) = frobInnerN V (qPotHessOp c Q d V)) ↔
      ∃ a : ℝ, P = a • 1) := by
  intro d_max d_min δ_max
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne_univ d
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne_univ d
  have hδ_le : ∀ i j : Fin n,
      |(arsinhFun (2 * d i / c) - arsinhFun (2 * d j / c)) / 2| ≤ δ_max := by
    intro i j
    have hmono : ∀ x y : ℝ, x ≤ y → arsinhFun (2 * x / c) ≤ arsinhFun (2 * y / c) := fun x y hxy =>
      arsinhFun_strictMono.monotone (div_le_div_of_nonneg_right (by linarith) (le_of_lt hc))
    have hi1 : arsinhFun (2 * d_min / c) ≤ arsinhFun (2 * d i / c) :=
      hmono _ _ (Finset.inf'_le d (Finset.mem_univ i))
    have hi2 : arsinhFun (2 * d i / c) ≤ arsinhFun (2 * d_max / c) :=
      hmono _ _ (Finset.le_sup' d (Finset.mem_univ i))
    have hj1 : arsinhFun (2 * d_min / c) ≤ arsinhFun (2 * d j / c) :=
      hmono _ _ (Finset.inf'_le d (Finset.mem_univ j))
    have hj2 : arsinhFun (2 * d j / c) ≤ arsinhFun (2 * d_max / c) :=
      hmono _ _ (Finset.le_sup' d (Finset.mem_univ j))
    rw [abs_le]; constructor <;> dsimp only [δ_max] <;> linarith
  have hrho_bd : ∀ i j : Fin n,
      rhoDepth 2 δ_max ≤ rhoDepth 2 ((arsinhFun (2 * d i / c) - arsinhFun (2 * d j / c)) / 2) ∧
      rhoDepth 2 ((arsinhFun (2 * d i / c) - arsinhFun (2 * d j / c)) / 2) ≤ 1 := by
    intro i j
    set δij := (arsinhFun (2 * d i / c) - arsinhFun (2 * d j / c)) / 2
    have hanti := (rhoDepth_strictAntiOn_Ici (le_refl (2 : ℝ))).antitoneOn
    have habs : |δij| ≤ δ_max := hδ_le i j
    constructor
    · rw [← rhoDepth_abs 2 δij]
      exact hanti (abs_nonneg δij) (le_trans (abs_nonneg δij) habs) habs
    · rw [← rhoDepth_abs 2 δij, ← rhoDepth_zero 2]
      exact hanti Set.left_mem_Ici (abs_nonneg δij) (abs_nonneg δij)
  have hmode_g : ∀ i j : Fin n,
      rhoDepth 2 δ_max * qPotDKEntry c (d i) (d j) ≤
        2 / (arcsinhScale c (d i) + arcsinhScale c (d j)) ∧
      2 / (arcsinhScale c (d i) + arcsinhScale c (d j)) ≤ qPotDKEntry c (d i) (d j) := by
    intro i j
    rw [arcsinh_mode_eq_rhoDepth_two_mul_qPotDKEntry hc (d i) (d j)]
    have hdk_pos := qPotDKEntry_pos hc (d i) (d j)
    rcases hrho_bd i j with ⟨hl, hh⟩
    exact ⟨mul_le_mul_of_nonneg_right hl (le_of_lt hdk_pos),
      by simpa using mul_le_mul_of_nonneg_right hh (le_of_lt hdk_pos)⟩
  have hmode_k : ∀ i j : Fin n,
      (qPotDKEntry c (d i) (d j))⁻¹ ≤ (arcsinhScale c (d i) + arcsinhScale c (d j)) / 2 ∧
      (arcsinhScale c (d i) + arcsinhScale c (d j)) / 2 ≤
        (rhoDepth 2 δ_max)⁻¹ * (qPotDKEntry c (d i) (d j))⁻¹ := by
    intro i j
    have hinv_eq : (2 / (arcsinhScale c (d i) + arcsinhScale c (d j)))⁻¹ =
        (arcsinhScale c (d i) + arcsinhScale c (d j)) / 2 := by rw [inv_div]
    have h2_pos : 0 < 2 / (arcsinhScale c (d i) + arcsinhScale c (d j)) :=
      div_pos (by norm_num) (add_pos (arcsinhScale_pos hc _) (arcsinhScale_pos hc _))
    have hdk_pos := qPotDKEntry_pos hc (d i) (d j)
    have hρ_pos : 0 < rhoDepth 2 δ_max := rhoDepth_pos 2 δ_max
    rcases hmode_g i j with ⟨hl, hh⟩
    constructor
    · have := (inv_le_inv₀ hdk_pos h2_pos).mpr hh; rwa [hinv_eq] at this
    · have := (inv_le_inv₀ h2_pos (mul_pos hρ_pos hdk_pos)).mpr hl
      rwa [hinv_eq, mul_inv_rev, mul_comm] at this
  have hpart1 : ∀ V : Matrix (Fin n) (Fin n) ℝ,
      arcsinhNtkOp M (arcsinhMetricOp c Q d V) = V ∧
      arcsinhMetricOp c Q d (arcsinhNtkOp M V) = V ∧
      rhoDepth 2 δ_max * frobInnerN V (qPotHessOp c Q d V) ≤
        frobInnerN V (arcsinhMetricOp c Q d V) ∧
      frobInnerN V (arcsinhMetricOp c Q d V) ≤ frobInnerN V (qPotHessOp c Q d V) ∧
      frobInnerN V (qPotNtkOp c Q d V) ≤ arcsinhFormN M V V ∧
      arcsinhFormN M V V ≤ (rhoDepth 2 δ_max)⁻¹ * frobInnerN V (qPotNtkOp c Q d V) := by
    intro V
    rcases arcsinhMetricOp_two_sided_inverse hc hQ1 hQ2 hMspec V with ⟨hinv1, hinv2⟩
    have hF := (arcsinhFormN_eq_eigen hQ1 hQ2 hMspec V).1.trans
      (arcsinhFormN_eq_eigen hQ1 hQ2 hMspec V).2
    refine ⟨hinv1, hinv2, ?_, ?_, ?_, ?_⟩
    · unfold arcsinhMetricOp qPotHessOp
      rw [e20_frob_quad_eigen hQ1 hQ2, e20_frob_quad_eigen hQ1 hQ2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hmode_g i j).1 (sq_nonneg _)
    · exact (arcsinh_symn_loewner_and_scalar_iff hn hc hQ1 hQ2 hPspec hMspec).1 V |>.1
    · unfold qPotNtkOp
      rw [e20_frob_quad_eigen hQ1 hQ2, hF]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hmode_k i j).1 (sq_nonneg _)
    · unfold qPotNtkOp
      rw [e20_frob_quad_eigen hQ1 hQ2, hF, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hmode_k i j).2 (sq_nonneg _)
  have hpart2 : ∃ Vstar : Matrix (Fin n) (Fin n) ℝ, Vstarᵀ = Vstar ∧ Vstar ≠ 0 ∧
      frobInnerN Vstar (arcsinhMetricOp c Q d Vstar) =
        rhoDepth 2 δ_max * frobInnerN Vstar (qPotHessOp c Q d Vstar) ∧
      arcsinhFormN M Vstar Vstar =
        (rhoDepth 2 δ_max)⁻¹ * frobInnerN Vstar (qPotNtkOp c Q d Vstar) := by
    set W0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      (if i = imax ∧ j = imin then (1 : ℝ) else 0) +
      (if i = imin ∧ j = imax then (1 : ℝ) else 0)
    have hW0_sym : W0ᵀ = W0 := by
      ext i j; simp only [Matrix.transpose_apply, W0, Matrix.of_apply]
      have h1 : (j = imax ∧ i = imin) ↔ (i = imin ∧ j = imax) := and_comm
      have h2 : (j = imin ∧ i = imax) ↔ (i = imax ∧ j = imin) := and_comm
      simp only [h1, h2, add_comm]
    have hW0_ne : W0 ≠ 0 := by
      intro h0
      have := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A imax imin) h0
      simp only [W0, Matrix.of_apply, Matrix.zero_apply, and_self, ↓reduceIte] at this
      by_cases heq : imax = imin <;> simp [heq] at this
    set Vstar := Q * W0 * Qᵀ
    have hVs_sym : Vstarᵀ = Vstar := by
      dsimp only [Vstar]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW0_sym, Matrix.mul_assoc]
    have hW_back : Qᵀ * Vstar * Q = W0 := by
      dsimp only [Vstar]
      calc Qᵀ * (Q * W0 * Qᵀ) * Q = (Qᵀ * Q) * W0 * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = W0 := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    have hVs_ne : Vstar ≠ 0 := fun h0 => hW0_ne (by rw [← hW_back, h0]; simp)
    have hρ_mode : ∀ i j : Fin n,
        (i = imax ∧ j = imin) ∨ (i = imin ∧ j = imax) →
        rhoDepth 2 ((arsinhFun (2 * d i / c) - arsinhFun (2 * d j / c)) / 2) =
          rhoDepth 2 δ_max := by
      rintro i j (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rw [hi, hj]; dsimp only [δ_max, d_max, d_min]; rw [himax, himin]
      · rw [hi, hj]
        have hneg : (arsinhFun (2 * d imin / c) - arsinhFun (2 * d imax / c)) / 2 = -δ_max := by
          dsimp only [δ_max, d_max, d_min]; rw [himax, himin]; ring
        rw [hneg, rhoDepth_neg]
    have hW0_zero : ∀ i j : Fin n,
        ¬((i = imax ∧ j = imin) ∨ (i = imin ∧ j = imax)) → W0 i j = 0 := by
      intro i j hij
      dsimp only [W0, Matrix.of_apply]
      simp only [show ¬(i = imax ∧ j = imin) from fun h => hij (Or.inl h),
        show ¬(i = imin ∧ j = imax) from fun h => hij (Or.inr h), ↓reduceIte, add_zero]
    refine ⟨Vstar, hVs_sym, hVs_ne, ?_, ?_⟩
    · unfold arcsinhMetricOp qPotHessOp
      rw [e20_frob_quad_eigen hQ1 hQ2, e20_frob_quad_eigen hQ1 hQ2, hW_back, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : (i = imax ∧ j = imin) ∨ (i = imin ∧ j = imax)
      · rw [arcsinh_mode_eq_rhoDepth_two_mul_qPotDKEntry hc (d i) (d j), hρ_mode i j hij]; ring
      · rw [hW0_zero i j hij]; ring
    · have hF := (arcsinhFormN_eq_eigen hQ1 hQ2 hMspec Vstar).1.trans
        (arcsinhFormN_eq_eigen hQ1 hQ2 hMspec Vstar).2
      unfold qPotNtkOp
      rw [hF, e20_frob_quad_eigen hQ1 hQ2, hW_back, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : (i = imax ∧ j = imin) ∨ (i = imin ∧ j = imax)
      · have hmode := arcsinh_mode_eq_rhoDepth_two_mul_qPotDKEntry hc (d i) (d j)
        dsimp only at hmode
        rw [hρ_mode i j hij] at hmode
        have hinv := congrArg Inv.inv hmode
        rw [inv_div, mul_inv_rev, mul_comm] at hinv
        rw [hinv]; ring
      · rw [hW0_zero i j hij]; ring
  exact ⟨hpart1, hpart2, (arcsinh_symn_loewner_and_scalar_iff hn hc hQ1 hQ2 hPspec hMspec).2⟩

/-- **Complete `c`-Phase Transition of the Sharp `Sym(n)` Arcsinh Loewner Factor `ρ_2(δ_max(c))`**:
For any non-scalar spectrum (`d_min < d_max`):
1. Lazy limit (`c → ∞`): `ρ_2(δ_max(c)) → 1`;
2. Rich limit (`c → 0⁺`), singular/indefinite (`d_max * d_min ≤ 0`): `→ 0`;
3. Rich limit (`c → 0⁺`), definite (`0 < d_max * d_min`): `→ ρ_2(½ log(|d_max|/|d_min|))`. -/
theorem arcsinh_symn_sandwich_phase_transition {d_max d_min : ℝ} (hlt : d_min < d_max) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * d_max / c) - arsinhFun (2 * d_min / c)) / 2
    Filter.Tendsto (fun c : ℝ => rhoDepth 2 (δ c)) Filter.atTop (nhds 1) ∧
    (d_max * d_min ≤ 0 → Filter.Tendsto (fun c : ℝ => rhoDepth 2 (δ c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (0 < d_max * d_min → Filter.Tendsto (fun c : ℝ => rhoDepth 2 (δ c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoDepth 2 (Real.log (|d_max| / |d_min|) / 2)))) := by
  intro δ
  have hne : d_max ≠ d_min := ne_of_gt hlt
  have hev_top : (fun c : ℝ => rhoDepth 2 (δ c)) =ᶠ[Filter.atTop]
      fun c => Real.tanh (δ c) / δ c := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    exact rhoDepth_two (arcsinhG_rot_eq_tanh_div_mul_dk hc hne).1
  have hev_zero : (fun c : ℝ => rhoDepth 2 (δ c)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun c => Real.tanh (δ c) / δ c := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact rhoDepth_two (arcsinhG_rot_eq_tanh_div_mul_dk hc hne).1
  rcases arcsinhG_rot_ratio_complete_classification hne with ⟨h1, h2, h3⟩
  exact ⟨h1.congr' hev_top.symm, fun h => (h2 h).congr' hev_zero.symm,
    fun h => (h3 h).congr' hev_zero.symm⟩

/-- Exact `c = 3` indefinite `Sym(2)` Loewner sandwich witness (`diag(2, -2)` and `diag(2, 0)`):
exact softening factors `4 / (5 log 3)` and `(log 3)⁻¹`. -/
theorem arcsinh_sym2_c3_sandwich_witness :
    let δ2m2 : ℝ := (arsinhFun (4 / 3) - arsinhFun (-(4 / 3))) / 2
    let δ20 : ℝ := (arsinhFun (4 / 3) - arsinhFun 0) / 2
    rhoDepth 2 δ2m2 = 4 / (5 * Real.log 3) ∧
    rhoDepth 2 δ20 = (Real.log 3)⁻¹ ∧
    0 < rhoDepth 2 δ2m2 ∧ rhoDepth 2 δ2m2 < rhoDepth 2 δ20 ∧ rhoDepth 2 δ20 < 1 := by
  intro δ2m2 δ20
  have hars : arsinhFun (4 / 3) = Real.log 3 := by
    unfold arsinhFun
    have hsq : Real.sqrt ((4 / 3 : ℝ) ^ 2 + 1) = 5 / 3 := by
      rw [show (4 / 3 : ℝ) ^ 2 + 1 = (5 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_gt1 : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hδ2m2 : δ2m2 = Real.log 3 := by dsimp only [δ2m2]; rw [arsinhFun_neg, hars]; ring
  have hδ20 : δ20 = Real.log 3 / 2 := by dsimp only [δ20]; rw [arsinhFun_zero, hars]; ring
  have hr1 : rhoDepth 2 δ2m2 = 4 / (5 * Real.log 3) := by
    rw [hδ2m2, rhoDepth_two (ne_of_gt hlog3_pos), Real.tanh_eq_sinh_div_cosh,
      Real.sinh_eq, Real.cosh_eq, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    field_simp [ne_of_gt hlog3_pos]; ring
  have hr2 : rhoDepth 2 δ20 = (Real.log 3)⁻¹ := by
    rw [hδ20, rhoDepth_two (ne_of_gt (half_pos hlog3_pos)), Real.tanh_eq_sinh_div_cosh,
      Real.sinh_eq, Real.cosh_eq]
    have hs3 : Real.exp (Real.log 3 / 2) = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (le_of_lt (Real.exp_pos _)), ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (Real.log 3 / 2) = Real.log 3 by push_cast; ring,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hsm3 : Real.exp (-(Real.log 3 / 2)) = (Real.sqrt 3)⁻¹ := by
      rw [Real.exp_neg, hs3]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsr_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [hs3, hsm3]
    field_simp [hsr_ne, ne_of_gt hlog3_pos]
    nlinarith [hsq3]
  refine ⟨hr1, hr2, by rw [hr1]; positivity, ?_, ?_⟩
  · rw [hr1, hr2, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hlog3_pos]; linarith
  · rw [hr2]; exact inv_lt_one_of_one_lt₀ hlog3_gt1

/-! ### 2. Global Isospectral Eigenvector-Alignment ODE & Exact Convergence-Time Speedup -/

/-- Exact global solution of the isospectral eigenvector-alignment ODE
`φ'(t) = -(γ / 2) sin(2 φ(t))` with `φ(0) = φ₀ ∈ (0, π/2)`. -/
noncomputable def alignAngle (φ₀ γ t : ℝ) : ℝ :=
  Real.arctan (Real.tan φ₀ * Real.exp (-γ * t))

lemma alignAngle_zero {φ₀ : ℝ} (h0 : 0 < φ₀) (hpi : φ₀ < Real.pi / 2) (γ : ℝ) :
    alignAngle φ₀ γ 0 = φ₀ := by
  unfold alignAngle
  simp only [mul_zero, Real.exp_zero, mul_one]
  exact Real.arctan_tan (by linarith) hpi

lemma alignAngle_mem_Ioo {φ₀ : ℝ} (h0 : 0 < φ₀) (hpi : φ₀ < Real.pi / 2) (γ t : ℝ) :
    alignAngle φ₀ γ t ∈ Set.Ioo 0 (Real.pi / 2) := by
  unfold alignAngle
  have htan : 0 < Real.tan φ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 hpi
  exact ⟨Real.arctan_pos.mpr (mul_pos htan (Real.exp_pos _)), Real.arctan_lt_pi_div_two _⟩

/-- **Global Exact ODE**: `d/dt (alignAngle φ₀ γ t) = -(γ / 2) * sin(2 * alignAngle φ₀ γ t)`
for ALL `t ∈ ℝ`! -/
theorem hasDerivAt_alignAngle (φ₀ γ t : ℝ) :
    HasDerivAt (alignAngle φ₀ γ) (-(γ / 2) * Real.sin (2 * alignAngle φ₀ γ t)) t := by
  set s : ℝ := Real.tan φ₀ * Real.exp (-γ * t)
  have hlin : HasDerivAt (fun x : ℝ => -γ * x) (-γ) t := by
    simpa [id, mul_one] using (hasDerivAt_id t).const_mul (-γ)
  have hexp : HasDerivAt (fun x : ℝ => Real.tan φ₀ * Real.exp (-γ * x)) (-γ * s) t := by
    refine ((Real.hasDerivAt_exp (-γ * t)).comp t hlin |>.const_mul (Real.tan φ₀)).congr_deriv ?_
    dsimp only [s]; ring
  have hd : HasDerivAt (alignAngle φ₀ γ) ((-γ * s) / (1 + s ^ 2)) t := by
    have h := (Real.hasDerivAt_arctan s).comp t hexp
    refine h.congr_deriv ?_; field_simp [show (1 + s ^ 2 : ℝ) ≠ 0 by positivity]
  refine hd.congr_deriv ?_
  have hsin2 : Real.sin (2 * Real.arctan s) = 2 * s / (1 + s ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hne]; rw [hsq]
  change -γ * s / (1 + s ^ 2) = -(γ / 2) * Real.sin (2 * Real.arctan s)
  rw [hsin2]; ring

/-- `alignAngle φ₀ γ` is strictly decreasing on `ℝ` and converges to `0` as `t → ∞`. -/
lemma alignAngle_strictAnti_and_tendsto {φ₀ γ : ℝ} (h0 : 0 < φ₀) (hpi : φ₀ < Real.pi / 2)
    (hγ : 0 < γ) :
    StrictAnti (alignAngle φ₀ γ) ∧
    Filter.Tendsto (alignAngle φ₀ γ) Filter.atTop (nhds 0) := by
  have htan : 0 < Real.tan φ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 hpi
  refine ⟨fun t₁ t₂ hlt => ?_, ?_⟩
  · unfold alignAngle
    exact Real.arctan_strictMono (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by nlinarith)) htan)
  · have hlin : Filter.Tendsto (fun t : ℝ => -γ * t) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hγ Filter.tendsto_id)).congr
        (fun t => by dsimp only [Function.comp_apply, id]; ring)
    have harg : Filter.Tendsto (fun t : ℝ => Real.tan φ₀ * Real.exp (-γ * t))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (Real.tan φ₀)
    have hcomp := (Real.continuous_arctan.continuousAt (x := (0 : ℝ))).tendsto.comp harg
    simpa [Real.arctan_zero] using hcomp.congr (fun t => by rfl)

/-- Unique exact hitting time: `alignAngle φ₀ γ t = ε ↔ t = log(tan φ₀ / tan ε) / γ`. -/
theorem alignAngle_eq_iff_hitTime {φ₀ ε γ t : ℝ}
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) (hγ : 0 < γ) :
    let T := Real.log (Real.tan φ₀ / Real.tan ε) / γ
    0 < T ∧ (alignAngle φ₀ γ t = ε ↔ t = T) := by
  intro T
  have htan_ε : 0 < Real.tan ε := Real.tan_pos_of_pos_of_lt_pi_div_two hε0 (lt_trans hεφ hφpi)
  have htan_φ : 0 < Real.tan φ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two (lt_trans hε0 hεφ) hφpi
  have htan_lt : Real.tan ε < Real.tan φ₀ :=
    Real.strictMonoOn_tan ⟨by linarith, lt_trans hεφ hφpi⟩ ⟨by linarith, hφpi⟩ hεφ
  have hT_pos : 0 < T :=
    div_pos (Real.log_pos ((one_lt_div htan_ε).mpr htan_lt)) hγ
  refine ⟨hT_pos, ?_⟩
  constructor
  · intro heq
    have htan_eq : Real.tan φ₀ * Real.exp (-γ * t) = Real.tan ε := by
      have := congrArg Real.tan heq
      rw [alignAngle, Real.tan_arctan] at this; exact this
    have hexp_eq : Real.exp (γ * t) = Real.tan φ₀ / Real.tan ε := by
      rw [eq_div_iff (ne_of_gt htan_ε)]
      have hmul := congrArg (fun x => x * Real.exp (γ * t)) htan_eq
      have hcancel : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
        rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero]
      have h1 : Real.tan φ₀ * (Real.exp (-γ * t) * Real.exp (γ * t)) =
          Real.tan ε * Real.exp (γ * t) := by linarith
      rw [hcancel, mul_one] at h1; linarith
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp] at hlog
    dsimp only [T]; field_simp [ne_of_gt hγ]; linarith
  · rintro rfl
    unfold alignAngle
    have hneg : -γ * T = -Real.log (Real.tan φ₀ / Real.tan ε) := by
      dsimp only [T]; field_simp [ne_of_gt hγ]
    rw [hneg, Real.exp_neg, Real.exp_log (div_pos htan_φ htan_ε), inv_div,
      show Real.tan φ₀ * (Real.tan ε / Real.tan φ₀) = Real.tan ε by field_simp [ne_of_gt htan_φ]]
    exact Real.arctan_tan (by linarith) (lt_trans hεφ hφpi)

/-- Helper: `rot2Mat θ` is orthogonal for every `θ : ℝ`. -/
lemma rot2Mat_orth (θ : ℝ) :
    rot2Mat θ * (rot2Mat θ)ᵀ = 1 ∧ (rot2Mat θ)ᵀ * rot2Mat θ = 1 := by
  have hpyth : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  constructor <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hpyth]

/-- Global rotated symmetric matrix `P(θ) = R(θ) diag(a, b) R(θ)ᵀ` derivative for ALL `θ ∈ ℝ`,
and exact projected Riemannian gradient-flow identity along `alignAngle φ₀ K₂₂ t`. -/
theorem hasDerivAt_rot_diag_and_flow_match (a b φ₀ K22 t : ℝ) :
    let E2 : Matrix (Fin 2) (Fin 2) ℝ := sym2Mat (WithLp.toLp 2 ![0, 0, 1])
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun θ => rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ
    let E2rot : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ => rot2Mat θ * E2 * (rot2Mat θ)ᵀ
    let θ := alignAngle φ₀ K22
    (∀ θ₀ : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun x => P x i j) ((Real.sqrt 2 * (a - b)) * E2rot θ₀ i j) θ₀) ∧
    frobInnerN ((deriv θ t * (Real.sqrt 2 * (a - b))) • E2rot (θ t)) (E2rot (θ t)) =
      -K22 * frobInnerN (P (θ t) - Matrix.of ![![a, 0], ![0, b]]) (E2rot (θ t)) := by
  intro E2 P E2rot θ
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE2_val : E2 = (Real.sqrt 2)⁻¹ • Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E2, sym2Mat, one_div]
  have hE2_rot : ∀ θ₀ : ℝ, E2rot θ₀ =
      (Real.sqrt 2)⁻¹ • Matrix.of ![![-Real.sin (2 * θ₀), Real.cos (2 * θ₀)],
                                    ![Real.cos (2 * θ₀), Real.sin (2 * θ₀)]] := by
    intro θ₀
    have hsin2 : Real.sin (2 * θ₀) = 2 * Real.sin θ₀ * Real.cos θ₀ := Real.sin_two_mul θ₀
    have hcos2 : Real.cos (2 * θ₀) = Real.cos θ₀ ^ 2 - Real.sin θ₀ ^ 2 := Real.cos_two_mul' θ₀
    change rot2Mat θ₀ * E2 * (rot2Mat θ₀)ᵀ = _
    rw [hE2_val, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two, hsin2, hcos2] <;> ring
  have hdP : ∀ θ₀ : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun x => P x i j) ((Real.sqrt 2 * (a - b)) * E2rot θ₀ i j) θ₀ := by
    intro θ₀ i j
    have hsin2_d : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x) (Real.cos (2 * θ₀)) θ₀ := by
      refine ((Real.hasDerivAt_sin θ₀).mul (Real.hasDerivAt_cos θ₀)).congr_deriv ?_
      rw [Real.cos_two_mul']; ring
    have hP00 : (fun x : ℝ => P x 0 0) = fun x => a * Real.cos x ^ 2 + b * Real.sin x ^ 2 := by
      ext x; simp only [P, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hP01 : (fun x : ℝ => P x 0 1) = fun x => (a - b) * (Real.sin x * Real.cos x) := by
      ext x; simp only [P, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hP10 : (fun x : ℝ => P x 1 0) = fun x => (a - b) * (Real.sin x * Real.cos x) := by
      ext x; simp only [P, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hP11 : (fun x : ℝ => P x 1 1) = fun x => a * Real.sin x ^ 2 + b * Real.cos x ^ 2 := by
      ext x; simp only [P, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hE2_rot θ₀]
    fin_cases i <;> fin_cases j
    · change HasDerivAt (fun x => P x 0 0) _ θ₀
      rw [hP00]
      refine ((((Real.hasDerivAt_cos θ₀).pow 2).const_mul a).add
        (((Real.hasDerivAt_sin θ₀).pow 2).const_mul b)).congr_deriv ?_
      change _ = (Real.sqrt 2 * (a - b)) * ((Real.sqrt 2)⁻¹ * (-Real.sin (2 * θ₀)))
      rw [Real.sin_two_mul]; field_simp [hs0]; ring
    · change HasDerivAt (fun x => P x 0 1) _ θ₀
      rw [hP01]
      refine (hsin2_d.const_mul (a - b)).congr_deriv ?_
      change _ = (Real.sqrt 2 * (a - b)) * ((Real.sqrt 2)⁻¹ * Real.cos (2 * θ₀))
      field_simp [hs0]
    · change HasDerivAt (fun x => P x 1 0) _ θ₀
      rw [hP10]
      refine (hsin2_d.const_mul (a - b)).congr_deriv ?_
      change _ = (Real.sqrt 2 * (a - b)) * ((Real.sqrt 2)⁻¹ * Real.cos (2 * θ₀))
      field_simp [hs0]
    · change HasDerivAt (fun x => P x 1 1) _ θ₀
      rw [hP11]
      refine ((((Real.hasDerivAt_sin θ₀).pow 2).const_mul a).add
        (((Real.hasDerivAt_cos θ₀).pow 2).const_mul b)).congr_deriv ?_
      change _ = (Real.sqrt 2 * (a - b)) * ((Real.sqrt 2)⁻¹ * Real.sin (2 * θ₀))
      rw [Real.sin_two_mul]; field_simp [hs0]; ring
  refine ⟨hdP, ?_⟩
  have hnorm_E2 : frobInnerN (E2rot (θ t)) (E2rot (θ t)) = 1 := by
    rw [hE2_rot (θ t)]
    unfold frobInnerN Matrix.trace Matrix.diag
    have hpyth := Real.cos_sq_add_sin_sq (2 * θ t)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs0]; nlinarith [hs2, hpyth]
  have hdiag_ip : frobInnerN (P (θ t) - Matrix.of ![![a, 0], ![0, b]]) (E2rot (θ t)) =
      (a - b) * Real.sin (2 * θ t) / Real.sqrt 2 := by
    rw [hE2_rot (θ t)]
    unfold frobInnerN Matrix.trace Matrix.diag
    have hsin2 := Real.sin_two_mul (θ t)
    have hcos2 := Real.cos_two_mul' (θ t)
    have hpyth := Real.cos_sq_add_sin_sq (θ t)
    simp only [P, rot2Mat, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs0]
    rw [hsin2, hcos2]
    nlinarith [hpyth]
  have hLHS : frobInnerN ((deriv θ t * (Real.sqrt 2 * (a - b))) • E2rot (θ t)) (E2rot (θ t)) =
      deriv θ t * (Real.sqrt 2 * (a - b)) := by
    unfold frobInnerN at hnorm_E2 ⊢
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hnorm_E2, mul_one]
  rw [hLHS, (hasDerivAt_alignAngle φ₀ K22 t).deriv, hdiag_ip]
  field_simp [hs0]; rw [hs2]; ring

/-- **Exact Balanced Global Alignment-Time Speedup (All Depths `L = m + 1 ≥ 2`)**:
For any `a > b > 0` and any `0 < ε < φ₀ < π/2`, the exact hitting-time ratio satisfies
`T_mat / T_spec = ρ_L(log(a/b)/2) < 1`, strictly decreasing with depth `L` and staying above `ρ_∞`. -/
theorem balanced_alignment_time_speedup {m : ℕ} (hm : 1 ≤ m) {a b φ₀ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) :
    let L := m + 1
    let g := a ^ ((1 : ℝ) / (L : ℝ))
    let h := b ^ ((1 : ℝ) / (L : ℝ))
    let γ_mat := deepK22 m g h
    let γ_spec := (tsallisDK m a b)⁻¹
    let T_mat := Real.log (Real.tan φ₀ / Real.tan ε) / γ_mat
    let T_spec := Real.log (Real.tan φ₀ / Real.tan ε) / γ_spec
    let u := Real.log (a / b) / 2
    0 < T_mat ∧ 0 < T_spec ∧ alignAngle φ₀ γ_mat T_mat = ε ∧ alignAngle φ₀ γ_spec T_spec = ε ∧
    T_mat / T_spec = rhoDepth (L : ℝ) u ∧ T_mat < T_spec ∧ rhoInf u < T_mat / T_spec := by
  intro L g h γ_mat γ_spec T_mat T_spec u
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hg_pos : 0 < g := Real.rpow_pos_of_pos ha _
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hb _
  have hgL : g ^ L = a := by
    dsimp only [g]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha),
      one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
  have hhL : h ^ L = b := by
    dsimp only [h]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb),
      one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
  have hgh_ne : g ≠ h := fun heq => (ne_of_gt hba) (by rw [← hgL, ← hhL, heq])
  have hγm_pos : 0 < γ_mat := deepK22_pos m hg_pos hh_pos
  have hdk_pos : 0 < tsallisDK m a b := by
    simpa [tsallisDKEntry, ne_of_gt hba] using tsallisDKEntry_pos hm ha hb
  have hγs_pos : 0 < γ_spec := inv_pos.mpr hdk_pos
  rcases alignAngle_eq_iff_hitTime hε0 hεφ hφpi hγm_pos with ⟨hTm_pos, hTm_iff⟩
  rcases alignAngle_eq_iff_hitTime hε0 hεφ hφpi hγs_pos with ⟨hTs_pos, hTs_iff⟩
  have hlog_pos : 0 < Real.log (Real.tan φ₀ / Real.tan ε) := by
    have h1 := mul_pos hTm_pos hγm_pos
    change 0 < (Real.log (Real.tan φ₀ / Real.tan ε) / γ_mat) * γ_mat at h1
    rwa [div_mul_cancel₀ _ (ne_of_gt hγm_pos)] at h1
  rcases deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK hm hg_pos hh_pos hgh_ne with ⟨hu_ne, heq⟩
  dsimp only at heq
  rw [deepBalancedG_diag_eq m hg_pos hh_pos 2 2] at heq
  rw [hgL, hhL] at heq
  have hrat : T_mat / T_spec = rhoDepth (L : ℝ) u := by
    dsimp only [T_mat, T_spec, γ_mat, γ_spec]
    have hmaster : (deepK22 m g h)⁻¹ = rhoDepth (L : ℝ) u * tsallisDK m a b := heq
    have hγm_ne : deepK22 m g h ≠ 0 := ne_of_gt hγm_pos
    have hdk_ne : tsallisDK m a b ≠ 0 := ne_of_gt hdk_pos
    have h' : (tsallisDK m a b)⁻¹ / deepK22 m g h = rhoDepth (L : ℝ) u := by
      have hmul := congrArg (fun x => x * (tsallisDK m a b)⁻¹) hmaster
      field_simp [hγm_ne, hdk_ne] at hmul ⊢
      linarith
    calc Real.log (Real.tan φ₀ / Real.tan ε) / deepK22 m g h /
            (Real.log (Real.tan φ₀ / Real.tan ε) / (tsallisDK m a b)⁻¹)
        = (tsallisDK m a b)⁻¹ / deepK22 m g h := by
            field_simp [ne_of_gt hlog_pos, hγm_ne, hdk_ne]
      _ = rhoDepth (L : ℝ) u := h'
  have hu_ne' : u ≠ 0 := by
    change Real.log (g ^ (m + 1) / h ^ (m + 1)) / 2 ≠ 0 at hu_ne
    change Real.log (a / b) / 2 ≠ 0
    have hgL' : g ^ (m + 1) = a := hgL
    have hhL' : h ^ (m + 1) = b := hhL
    rwa [hgL', hhL'] at hu_ne
  have hρ_lt1 : rhoDepth (L : ℝ) u < 1 := by
    by_cases hm1 : m = 1
    · have hL2 : (L : ℝ) = 2 := by dsimp only [L]; rw [hm1]; norm_num
      rw [hL2]
      exact (rhoDepth_bounds_and_hierarchy hu_ne' (by norm_num : (2 : ℝ) < 3)).2.2.2
    · have hLgt2 : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
      have hb := rhoDepth_bounds_and_hierarchy hu_ne' hLgt2
      exact lt_trans hb.2.2.1 hb.2.2.2
  have hρ_gt_inf : rhoInf u < rhoDepth (L : ℝ) u := by
    by_cases hm1 : m = 1
    · have hL2 : (L : ℝ) = 2 := by dsimp only [L]; rw [hm1]; norm_num
      rw [hL2]
      have hb := rhoDepth_bounds_and_hierarchy hu_ne' (by norm_num : (2 : ℝ) < 3)
      exact lt_trans hb.2.1 hb.2.2.1
    · have hLgt2 : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
      exact (rhoDepth_bounds_and_hierarchy hu_ne' hLgt2).2.1
  exact ⟨hTm_pos, hTs_pos, hTm_iff.mpr rfl, hTs_iff.mpr rfl, hrat,
    by rw [← div_lt_one hTs_pos, hrat]; exact hρ_lt1,
    by rw [hrat]; exact hρ_gt_inf⟩

/-- **Exact Unbalanced `L = 2` Arcsinh Alignment-Time Speedup** (all `c > 0`, all `b < a` in `ℝ`). -/
theorem unbalanced_l2_alignment_time_speedup {c a b φ₀ ε : ℝ}
    (hc : 0 < c) (hba : b < a)
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) :
    let γ_mat := (arcsinhScale c a + arcsinhScale c b) / 2
    let γ_spec := (dkRatio c a b)⁻¹
    let T_mat := Real.log (Real.tan φ₀ / Real.tan ε) / γ_mat
    let T_spec := Real.log (Real.tan φ₀ / Real.tan ε) / γ_spec
    let δ := (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    0 < T_mat ∧ 0 < T_spec ∧ T_mat / T_spec = rhoDepth 2 δ ∧ T_mat < T_spec := by
  intro γ_mat γ_spec T_mat T_spec δ
  have hγm_pos : 0 < γ_mat :=
    div_pos (add_pos (arcsinhScale_pos hc a) (arcsinhScale_pos hc b)) (by norm_num)
  have hdk_pos : 0 < dkRatio c a b := by
    simpa [qPotDKEntry, ne_of_gt hba] using qPotDKEntry_pos hc a b
  have hγs_pos : 0 < γ_spec := inv_pos.mpr hdk_pos
  have hTm_pos := (alignAngle_eq_iff_hitTime (t := 0) hε0 hεφ hφpi hγm_pos).1
  have hTs_pos := (alignAngle_eq_iff_hitTime (t := 0) hε0 hεφ hφpi hγs_pos).1
  have hlog_pos : 0 < Real.log (Real.tan φ₀ / Real.tan ε) := by
    have h1 := mul_pos hTm_pos hγm_pos
    change 0 < (Real.log (Real.tan φ₀ / Real.tan ε) / γ_mat) * γ_mat at h1
    rwa [div_mul_cancel₀ _ (ne_of_gt hγm_pos)] at h1
  have hmode := arcsinh_mode_eq_rhoDepth_two_mul_qPotDKEntry hc a b
  rw [qPotDKEntry, if_neg (ne_of_gt hba)] at hmode
  have hδ_ne : δ ≠ 0 := (arcsinhG_rot_eq_tanh_div_mul_dk hc (ne_of_gt hba)).1
  have hrat : T_mat / T_spec = rhoDepth 2 δ := by
    dsimp only [T_mat, T_spec, γ_mat, γ_spec]
    have h' : (dkRatio c a b)⁻¹ / ((arcsinhScale c a + arcsinhScale c b) / 2) = rhoDepth 2 δ := by
      have hmul := congrArg (fun x => x * (dkRatio c a b)⁻¹) hmode
      field_simp [ne_of_gt hγm_pos, ne_of_gt hdk_pos] at hmul ⊢
      linarith
    calc Real.log (Real.tan φ₀ / Real.tan ε) / ((arcsinhScale c a + arcsinhScale c b) / 2) /
            (Real.log (Real.tan φ₀ / Real.tan ε) / (dkRatio c a b)⁻¹)
        = (dkRatio c a b)⁻¹ / ((arcsinhScale c a + arcsinhScale c b) / 2) := by
            field_simp [ne_of_gt hlog_pos, ne_of_gt hγm_pos, ne_of_gt hdk_pos]
      _ = rhoDepth 2 δ := h'
  have hρ_lt1 : rhoDepth 2 δ < 1 := by
    rw [rhoDepth_two hδ_ne]; exact (tanh_div_bounds hδ_ne).2.1
  exact ⟨hTm_pos, hTs_pos, hrat, by rw [← div_lt_one hTs_pos, hrat]; exact hρ_lt1⟩

/-- Concrete `κ = 64` (`a = 64, b = 1`) hitting-time ratio witness:
`L = 2 → 21/(65 log 2)`, `L = 3 → 4/13`, `L = 4 → 16/65`, `L = 6 → 64/325` (strictly decreasing!). -/
theorem alignment_time_witness_kappa_64 {φ₀ ε : ℝ}
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) :
    let hitRatio := fun m : ℕ =>
      (Real.log (Real.tan φ₀ / Real.tan ε) /
        deepK22 m ((64 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) 1) /
      (Real.log (Real.tan φ₀ / Real.tan ε) / (tsallisDK m 64 1)⁻¹)
    hitRatio 1 = 21 / (65 * Real.log 2) ∧
    hitRatio 2 = 4 / 13 ∧
    hitRatio 3 = 16 / 65 ∧
    hitRatio 5 = 64 / 325 ∧
    hitRatio 5 < hitRatio 3 ∧ hitRatio 3 < hitRatio 2 ∧ hitRatio 2 < hitRatio 1 ∧ hitRatio 1 < 1 := by
  intro hitRatio
  have h1 : ∀ m : ℕ, 1 ≤ m → hitRatio m = rhoDepth ((m + 1 : ℕ) : ℝ) (3 * Real.log 2) := by
    intro m hm
    have h := (balanced_alignment_time_speedup hm (a := 64) (b := 1) (by norm_num) (by norm_num)
      (by norm_num) hε0 hεφ hφpi).2.2.2.2.1
    have hu : Real.log ((64 : ℝ) / 1) / 2 = 3 * Real.log 2 := by
      rw [div_one, show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]; push_cast; ring
    have h1p : (1 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 := Real.one_rpow _
    have h' := h
    rw [h1p, hu] at h'
    exact h'
  rcases conjugate_depth_3_6_witness_64_1 with ⟨r2, _, r3, r4, _, r6, _, _, _, _, h64, h43, h32, h21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1 1 (by omega)]; exact r2
  · rw [h1 2 (by omega)]; exact r3
  · rw [h1 3 (by omega)]; exact r4
  · rw [h1 5 (by omega)]; exact r6
  · rw [h1 5 (by omega), h1 3 (by omega)]; exact h64
  · rw [h1 3 (by omega), h1 2 (by omega)]; exact h43
  · rw [h1 2 (by omega), h1 1 (by omega)]; exact h32
  · rw [h1 1 (by omega)]; exact h21

/-! ### 3. Exact `SO(2)`-Symmetric Metric-Cone Pullback & Sectional Curvature (`L = 1, 2, 3, 4, ..., ∞`) -/

/-- Squared warping function `f_L(φ)² = (2 / L) (cos^L φ - sin^L φ)² / K₂₂(m, cos φ, sin φ)` (`L = m + 1`). -/
noncomputable def coneWarpSq (m : ℕ) (φ : ℝ) : ℝ :=
  (2 / ((m + 1 : ℕ) : ℝ)) * (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) ^ 2 /
    deepK22 m (Real.cos φ) (Real.sin φ)

/-- Metric-cone link warping function `f_L(φ) = √(coneWarpSq m φ)`. -/
noncomputable def coneWarp (m : ℕ) (φ : ℝ) : ℝ :=
  Real.sqrt (coneWarpSq m φ)

/-- Simplified algebraic form via `E13.deep_k22_geom_mul`:
`f_L(φ)² = (2 / L) cos(2φ) (cos^L φ - sin^L φ) / (cos^L φ + sin^L φ)`. -/
theorem coneWarpSq_eq_cos_two_mul (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarpSq m φ =
      (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ) *
        (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) /
        (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) := by
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hcos2_pos : 0 < Real.cos (2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos2_eq : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
  have hgeom := deep_k22_geom_mul m (Real.cos φ) (Real.sin φ)
  have hpow2 : Real.cos φ ^ (2 * (m + 1)) - Real.sin φ ^ (2 * (m + 1)) =
      (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) *
        (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) := by
    rw [show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul, pow_mul]; ring
  rw [← hcos2_eq, hpow2] at hgeom
  have hk_pos : 0 < deepK22 m (Real.cos φ) (Real.sin φ) := deepK22_pos m hc_pos hs_pos
  have hsum_pos : 0 < Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) := by positivity
  unfold coneWarpSq
  rw [div_eq_div_iff (ne_of_gt hk_pos) (ne_of_gt hsum_pos)]
  calc 2 / ((m + 1 : ℕ) : ℝ) * (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) ^ 2 *
          (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1))
      = 2 / ((m + 1 : ℕ) : ℝ) * (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) *
          ((Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) *
            (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1))) := by ring
    _ = 2 / ((m + 1 : ℕ) : ℝ) * (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) *
          (Real.cos (2 * φ) * deepK22 m (Real.cos φ) (Real.sin φ)) := by rw [← hgeom]
    _ = 2 / ((m + 1 : ℕ) : ℝ) * Real.cos (2 * φ) *
          (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) *
          deepK22 m (Real.cos φ) (Real.sin φ) := by ring

lemma coneWarpSq_pos (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    0 < coneWarpSq m φ := by
  rw [coneWarpSq_eq_cos_two_mul m hφ0 hφpi]
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hcos2_pos : 0 < Real.cos (2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlt : Real.sin φ < Real.cos φ := by
    have : 0 < Real.cos φ ^ 2 - Real.sin φ ^ 2 := by rwa [← Real.cos_two_mul']
    nlinarith
  have hdiff_pos : 0 < Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hlt (le_of_lt hs_pos) (by omega))
  exact div_pos (mul_pos (mul_pos (by positivity) hcos2_pos) hdiff_pos) (by positivity)

/-- **Exact `SO(2)`-Symmetric Metric-Cone Pullback (All Depths `L = m + 1 ≥ 1`)**:
In spectral polar coordinates `P(r, φ, θ) = R(θ) diag((r cos φ)^L, (r sin φ)^L) R(θ)ᵀ`
(`r > 0`, `φ ∈ (0, π/4)`), the pullback of `g_L^{mat} = balancedMetricOp m (R θ) ![r cos φ, r sin φ]`
is the exact orthogonal warped metric cone `L (dr² + r² (dφ² + coneWarpSq m φ · dθ²))`! -/
theorem balanced_metric_cone_pullback (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L := m + 1
    let g := fun i : Fin 2 => if i = 0 then r * Real.cos φ else r * Real.sin φ
    let dR := rot2Mat θ * Matrix.of ![![(L : ℝ) * r ^ m * Real.cos φ ^ L, 0],
                                       ![0, (L : ℝ) * r ^ m * Real.sin φ ^ L]] * (rot2Mat θ)ᵀ
    let dΦ := rot2Mat θ * Matrix.of ![![-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ, 0],
                                       ![0, (L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ]] * (rot2Mat θ)ᵀ
    let dΘ := rot2Mat θ * Matrix.of ![![0, r ^ L * (Real.cos φ ^ L - Real.sin φ ^ L)],
                                       ![r ^ L * (Real.cos φ ^ L - Real.sin φ ^ L), 0]] * (rot2Mat θ)ᵀ
    let P := fun (r' φ' θ' : ℝ) =>
      rot2Mat θ' * Matrix.of ![![(r' * Real.cos φ') ^ L, 0], ![0, (r' * Real.sin φ') ^ L]] * (rot2Mat θ')ᵀ
    (∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r) ∧
    (∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ) ∧
    (∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dR) = (L : ℝ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΦ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΦ) = (L : ℝ) * r ^ 2 ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΘ (balancedMetricOp m (rot2Mat θ) g dΘ) = (L : ℝ) * r ^ 2 * coneWarpSq m φ := by
  intro L g dR dΦ dΘ P
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  rcases rot2Mat_orth θ with ⟨hQ1, hQ2⟩
  -- Derivatives of P
  have hP_expand : ∀ r' φ' θ' i j, P r' φ' θ' i j =
      (r' * Real.cos φ') ^ L * (rot2Mat θ' i 0 * rot2Mat θ' j 0) +
      (r' * Real.sin φ') ^ L * (rot2Mat θ' i 1 * rot2Mat θ' j 1) := by
    intro r' φ' θ' i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    ring
  have hd_r : ∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r := by
    intro i j
    have h1 : HasDerivAt (fun x => (x * Real.cos φ) ^ L) ((L : ℝ) * r ^ m * Real.cos φ ^ L) r := by
      have ha : HasDerivAt (fun x => x ^ L) ((L : ℝ) * r ^ m) r := by
        simpa [L] using hasDerivAt_pow L r
      refine (ha.mul_const (Real.cos φ ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow x (Real.cos φ) L)
    have h2 : HasDerivAt (fun x => (x * Real.sin φ) ^ L) ((L : ℝ) * r ^ m * Real.sin φ ^ L) r := by
      have ha : HasDerivAt (fun x => x ^ L) ((L : ℝ) * r ^ m) r := by
        simpa [L] using hasDerivAt_pow L r
      refine (ha.mul_const (Real.sin φ ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow x (Real.sin φ) L)
    have hd := (h1.mul_const (rot2Mat θ i 0 * rot2Mat θ j 0)).add
      (h2.mul_const (rot2Mat θ i 1 * rot2Mat θ j 1))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hP_expand x φ θ i j)).congr_deriv ?_
    simp only [dR, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    ring
  have hd_φ : ∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ := by
    intro i j
    have h1 : HasDerivAt (fun x => (r * Real.cos x) ^ L)
        (-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ) φ := by
      have ha : HasDerivAt (fun x => Real.cos x ^ L) ((L : ℝ) * Real.cos φ ^ m * (-Real.sin φ)) φ := by
        simpa [L] using (Real.hasDerivAt_cos φ).pow L
      refine ((ha.const_mul (r ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow r (Real.cos x) L)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => (r * Real.sin x) ^ L)
        ((L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ) φ := by
      have ha : HasDerivAt (fun x => Real.sin x ^ L) ((L : ℝ) * Real.sin φ ^ m * Real.cos φ) φ := by
        simpa [L] using (Real.hasDerivAt_sin φ).pow L
      refine ((ha.const_mul (r ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow r (Real.sin x) L)).congr_deriv (by ring)
    have hd := (h1.mul_const (rot2Mat θ i 0 * rot2Mat θ j 0)).add
      (h2.mul_const (rot2Mat θ i 1 * rot2Mat θ j 1))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hP_expand r x θ i j)).congr_deriv ?_
    simp only [dΦ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    ring
  have hd_θ : ∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ := by
    intro i j
    set a := (r * Real.cos φ) ^ L
    set b := (r * Real.sin φ) ^ L
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hbase := (hasDerivAt_rot_diag_and_flow_match a b 0 1 0).1 θ i j
    refine (hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)).congr_deriv ?_
    have hab : a - b = r ^ L * (Real.cos φ ^ L - Real.sin φ ^ L) := by
      dsimp only [a, b]; rw [mul_pow, mul_pow]; ring
    have heq_m : (Real.sqrt 2 * (a - b)) • (rot2Mat θ * sym2Mat (WithLp.toLp 2 ![0, 0, 1]) * (rot2Mat θ)ᵀ) = dΘ := by
      dsimp only [dΘ]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext p q
      fin_cases p <;> fin_cases q <;>
        change (Real.sqrt 2 * (a - b)) * sym2Mat (WithLp.toLp 2 ![0, 0, 1]) _ _ = _
      · simp [sym2Mat]
      · change (Real.sqrt 2 * (a - b)) * (1 / Real.sqrt 2) = r ^ L * (Real.cos φ ^ L - Real.sin φ ^ L)
        rw [hab]; field_simp [hs0]
      · change (Real.sqrt 2 * (a - b)) * (1 / Real.sqrt 2) = r ^ L * (Real.cos φ ^ L - Real.sin φ ^ L)
        rw [hab]; field_simp [hs0]
      · simp [sym2Mat]
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) heq_m
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  -- Metric pullback via eigenbasis
  have hpair : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      frobInnerN (rot2Mat θ * A * (rot2Mat θ)ᵀ)
        (balancedMetricOp m (rot2Mat θ) g (rot2Mat θ * B * (rot2Mat θ)ᵀ)) =
      ∑ i : Fin 2, ∑ j : Fin 2, (deepK22 m (g i) (g j))⁻¹ * (A i j * B i j) := by
    intro A B
    unfold balancedMetricOp
    have hback : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
        (rot2Mat θ)ᵀ * (rot2Mat θ * X * (rot2Mat θ)ᵀ) * rot2Mat θ = X := fun X => by
      calc (rot2Mat θ)ᵀ * (rot2Mat θ * X * (rot2Mat θ)ᵀ) * rot2Mat θ
          = ((rot2Mat θ)ᵀ * rot2Mat θ) * X * ((rot2Mat θ)ᵀ * rot2Mat θ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    rw [← e20_frobInnerN_conj_orth' hQ1, hback A, hback B, e20_conj_diag_op hQ2]
    unfold frobInnerN Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hk00 : deepK22 m (g 0) (g 0) = (L : ℝ) * r ^ (2 * m) * Real.cos φ ^ (2 * m) := by
    simp only [g, ↓reduceIte, deepK22_self, L, mul_pow]; ring
  have hk11 : deepK22 m (g 1) (g 1) = (L : ℝ) * r ^ (2 * m) * Real.sin φ ^ (2 * m) := by
    simp only [g, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte, deepK22_self, L, mul_pow]
    norm_num; ring
  have hk01 : deepK22 m (g 0) (g 1) = r ^ (2 * m) * deepK22 m (Real.cos φ) (Real.sin φ) := by
    simp only [g, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, deepK22, Finset.mul_sum]
    have h21 : ¬((2 : Fin 2) = 1) := by decide
    refine Finset.sum_congr rfl fun k _ => ?_
    change (r * Real.cos φ) ^ (2 * k.val) * (r * Real.sin φ) ^ (2 * (m - k.val)) = _
    rw [mul_pow, mul_pow]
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
    have h1 : Real.cos φ ^ L * Real.cos φ ^ m * Real.sin φ * Real.sin φ ^ (2 * m) =
        Real.sin φ ^ L * Real.sin φ ^ m * Real.cos φ * Real.cos φ ^ (2 * m) := by
      rw [hc2, hs2]; ring
    have h1' : Real.cos φ ^ (2 * m) * Real.sin φ ^ L * Real.sin φ ^ m * Real.cos φ =
        Real.cos φ ^ L * Real.cos φ ^ m * Real.sin φ * Real.sin φ ^ (2 * m) := by
      have ha : Real.cos φ ^ (2 * m) * Real.sin φ ^ L * Real.sin φ ^ m * Real.cos φ =
          Real.cos φ ^ (2 * m) * (Real.sin φ ^ L * Real.sin φ ^ m) * Real.cos φ := by ring
      rw [ha, hs2]
      have hb : Real.cos φ ^ L * Real.cos φ ^ m * Real.sin φ * Real.sin φ ^ (2 * m) =
          (Real.cos φ ^ L * Real.cos φ ^ m) * Real.sin φ * Real.sin φ ^ (2 * m) := by ring
      rw [hb, hc2]; ring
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
      hk00, hk11, hk01, hk10, add_zero, zero_add]
    unfold coneWarpSq
    have hr2 : (r ^ L) ^ 2 = r ^ (2 * m) * r ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    field_simp [hL_ne, hr_ne, hK_ne]
    rw [hr2]; dsimp only [L]; ring

/-- Metric-cone link Gaussian curvature `K_link(f, φ) = -f''(φ) / f(φ)`. -/
noncomputable def linkCurv (f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  -(deriv (deriv f) φ) / f φ

/-- Ambient cone sectional curvature `K_cone = (K_link - 1) / (L r²)`. -/
noncomputable def coneSecCurv (m : ℕ) (r φ : ℝ) : ℝ :=
  (linkCurv (coneWarp m) φ - 1) / (((m + 1 : ℕ) : ℝ) * r ^ 2)

/-- Chain-rule identity relating `K_link(√h) = ((h')² - 2 h h'') / (4 h²)`. -/
lemma linkCurv_sqrt_eq {h : ℝ → ℝ} {φ h' h'' : ℝ}
    (hh_pos : 0 < h φ)
    (hd1 : ∀ᶠ x in nhds φ, HasDerivAt h (deriv h x) x ∧ 0 < h x)
    (hh1 : deriv h φ = h')
    (hd2 : HasDerivAt (deriv h) h'' φ) :
    linkCurv (fun x => Real.sqrt (h x)) φ = (h' ^ 2 - 2 * h φ * h'') / (4 * h φ ^ 2) := by
  have hev_f' : deriv (fun x => Real.sqrt (h x)) =ᶠ[nhds φ]
      fun x => deriv h x / (2 * Real.sqrt (h x)) := by
    filter_upwards [hd1] with x hx
    exact ((Real.hasDerivAt_sqrt (ne_of_gt hx.2)).comp x hx.1).congr_deriv (by ring) |>.deriv
  have h1_phi : HasDerivAt h h' φ := by
    have := hd1.self_of_nhds.1; rwa [hh1] at this
  have hsq_d : HasDerivAt (fun x => 2 * Real.sqrt (h x)) (h' / Real.sqrt (h φ)) φ := by
    have hr := (Real.hasDerivAt_sqrt (ne_of_gt hh_pos)).comp φ h1_phi
    refine (hr.const_mul 2).congr_deriv ?_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hh_pos)]
  have hf'' : HasDerivAt (deriv (fun x => Real.sqrt (h x)))
      ((h'' * (2 * Real.sqrt (h φ)) - h' * (h' / Real.sqrt (h φ))) /
        (2 * Real.sqrt (h φ)) ^ 2) φ := by
    have hd_q := hd2.div hsq_d (by positivity)
    rw [hh1] at hd_q
    exact hd_q.congr_of_eventuallyEq hev_f'
  unfold linkCurv
  rw [hf''.deriv]
  have hsr_ne : Real.sqrt (h φ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh_pos)
  have hsq : Real.sqrt (h φ) ^ 2 = h φ := Real.sq_sqrt (le_of_lt hh_pos)
  field_simp [hsr_ne, ne_of_gt hh_pos]
  rw [show Real.sqrt (h φ) ^ 4 = (Real.sqrt (h φ) ^ 2) ^ 2 by ring, hsq]; ring

/-- Helper expressing `linkCurv (fun φ => √(g (sin 2φ)))` directly in terms of `t = sin(2φ)`. -/
private lemma e20_linkCurv_of_sin2 {g g' g'' : ℝ → ℝ} {φ : ℝ}
    (hg_pos : 0 < g (Real.sin (2 * φ)))
    (hd1 : ∀ᶠ t in nhds (Real.sin (2 * φ)), HasDerivAt g (g' t) t ∧ 0 < g t)
    (hd2 : HasDerivAt g' (g'' (Real.sin (2 * φ))) (Real.sin (2 * φ))) :
    let t := Real.sin (2 * φ)
    linkCurv (fun x => Real.sqrt (g (Real.sin (2 * x)))) φ =
      ((1 - t ^ 2) * g' t ^ 2 - 2 * (1 - t ^ 2) * g t * g'' t + 2 * t * g t * g' t) / g t ^ 2 := by
  intro t
  set h : ℝ → ℝ := fun x => g (Real.sin (2 * x))
  have hsin_cont : Continuous (fun x : ℝ => Real.sin (2 * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hev_x : ∀ᶠ x in nhds φ, HasDerivAt g (g' (Real.sin (2 * x))) (Real.sin (2 * x)) ∧
      0 < g (Real.sin (2 * x)) :=
    hsin_cont.continuousAt.tendsto.eventually hd1
  have hsin_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.sin (2 * y)) (2 * Real.cos (2 * x)) x := fun x => by
    have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa [id, mul_one] using (hasDerivAt_id x).const_mul 2
    exact ((Real.hasDerivAt_sin (2 * x)).comp x hl).congr_deriv (by ring)
  have hh_d_ev : ∀ᶠ x in nhds φ, HasDerivAt h (g' (Real.sin (2 * x)) * (2 * Real.cos (2 * x))) x ∧ 0 < h x := by
    filter_upwards [hev_x] with x hx
    exact ⟨hx.1.comp x (hsin_d x), hx.2⟩
  have hh_deriv_ev : deriv h =ᶠ[nhds φ] fun x => g' (Real.sin (2 * x)) * (2 * Real.cos (2 * x)) :=
    hh_d_ev.mono fun x hx => hx.1.deriv
  have hcos_d : HasDerivAt (fun x : ℝ => 2 * Real.cos (2 * x)) (-4 * Real.sin (2 * φ)) φ := by
    have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 φ := by simpa [id, mul_one] using (hasDerivAt_id φ).const_mul 2
    exact (((Real.hasDerivAt_cos (2 * φ)).comp φ hl).const_mul 2).congr_deriv (by ring)
  have hg'_d : HasDerivAt (fun x : ℝ => g' (Real.sin (2 * x))) (g'' t * (2 * Real.cos (2 * φ))) φ :=
    hd2.comp φ (hsin_d φ)
  have hh2_d : HasDerivAt (deriv h)
      (4 * Real.cos (2 * φ) ^ 2 * g'' t - 4 * t * g' t) φ :=
    ((hg'_d.mul hcos_d).congr_of_eventuallyEq hh_deriv_ev).congr_deriv (by dsimp only [t]; ring)
  have hres := linkCurv_sqrt_eq (h := h) (φ := φ) hg_pos
    (hh_d_ev.mono fun x hx => ⟨by rw [hx.1.deriv]; exact hx.1, hx.2⟩)
    hh_deriv_ev.self_of_nhds hh2_d
  have hpyth : Real.cos (2 * φ) ^ 2 = 1 - t ^ 2 := by
    dsimp only [t]; linarith [Real.cos_sq_add_sin_sq (2 * φ)]
  rw [hres]
  change ((g' t * (2 * Real.cos (2 * φ))) ^ 2 -
      2 * g t * (4 * Real.cos (2 * φ) ^ 2 * g'' t - 4 * t * g' t)) / (4 * g t ^ 2) = _
  rw [show (g' t * (2 * Real.cos (2 * φ))) ^ 2 = 4 * Real.cos (2 * φ) ^ 2 * g' t ^ 2 by ring, hpyth]
  field_simp [ne_of_gt hg_pos]; ring

/-- **Exact `L = 1` Flat Euclidean Cone**: `f₁(φ) = 2 sin(π/4 - φ)`, `K_link ≡ 1`, `K_cone ≡ 0`. -/
theorem cone_curv_l1 {r φ : ℝ} (_hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarp 0 φ = 2 * Real.sin (Real.pi / 4 - φ) ∧
    linkCurv (coneWarp 0) φ = 1 ∧
    coneSecCurv 0 r φ = 0 := by
  have heq_all : ∀ x : ℝ, 0 < x → x < Real.pi / 4 →
      coneWarp 0 x = 2 * Real.sin (Real.pi / 4 - x) := by
    intro x hx0 hxpi
    unfold coneWarp
    rw [coneWarpSq_eq_cos_two_mul 0 hx0 hxpi]
    have hcos2 : Real.cos (2 * x) = (Real.cos x - Real.sin x) * (Real.cos x + Real.sin x) := by
      rw [Real.cos_two_mul']; ring
    have hs_pos : 0 < Real.sin x + Real.cos x := by
      linarith [Real.cos_pos_of_mem_Ioo ⟨show -(Real.pi / 2) < x by linarith [Real.pi_pos], show x < Real.pi / 2 by linarith [Real.pi_pos]⟩,
        Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])]
    have hsin_eq : Real.cos x - Real.sin x = Real.sqrt 2 * Real.sin (Real.pi / 4 - x) := by
      rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      ring_nf; rw [hs2]; ring
    have hsimp : 2 / ((0 + 1 : ℕ) : ℝ) * Real.cos (2 * x) *
          (Real.cos x ^ 1 - Real.sin x ^ 1) / (Real.cos x ^ 1 + Real.sin x ^ 1) =
        (2 * Real.sin (Real.pi / 4 - x)) ^ 2 := by
      rw [show (2 : ℝ) / ((0 + 1 : ℕ) : ℝ) = 2 by norm_num]
      rw [hcos2]
      have h1 : Real.cos x + Real.sin x ≠ 0 := by linarith
      field_simp [h1]
      rw [hsin_eq]; ring_nf; rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]; ring
    rw [hsimp, Real.sqrt_sq (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))]
  have hval := heq_all φ hφ0 hφpi
  have hsin_pos : 0 < Real.sin (Real.pi / 4 - φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hev : coneWarp 0 =ᶠ[nhds φ] fun x => 2 * Real.sin (Real.pi / 4 - x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩] with x hx
    exact heq_all x hx.1 hx.2
  have hd1_ev : deriv (coneWarp 0) =ᶠ[nhds φ] fun x => -2 * Real.cos (Real.pi / 4 - x) := by
    have hd_all : ∀ x : ℝ, HasDerivAt (fun y => 2 * Real.sin (Real.pi / 4 - y))
        (-2 * Real.cos (Real.pi / 4 - x)) x := fun x => by
      have hl : HasDerivAt (fun y : ℝ => Real.pi / 4 - y) (-1) x := by
        simpa using (hasDerivAt_const x (Real.pi / 4)).sub (hasDerivAt_id x)
      exact (((Real.hasDerivAt_sin (Real.pi / 4 - x)).comp x hl).const_mul 2).congr_deriv (by ring)
    exact (hev.deriv).trans (Filter.Eventually.of_forall fun x => (hd_all x).deriv)
  have hd2 : HasDerivAt (deriv (coneWarp 0)) (-2 * Real.sin (Real.pi / 4 - φ)) φ := by
    have hl : HasDerivAt (fun y : ℝ => Real.pi / 4 - y) (-1) φ := by
      simpa using (hasDerivAt_const φ (Real.pi / 4)).sub (hasDerivAt_id φ)
    have hd := (((Real.hasDerivAt_cos (Real.pi / 4 - φ)).comp φ hl).const_mul (-2)).congr_of_eventuallyEq hd1_ev
    exact hd.congr_deriv (by ring)
  have hklink : linkCurv (coneWarp 0) φ = 1 := by
    unfold linkCurv; rw [hd2.deriv, hval]; field_simp [ne_of_gt hsin_pos]
    exact div_self (ne_of_gt (by rwa [show (Real.pi - 4 * φ) / 4 = Real.pi / 4 - φ by ring]))
  exact ⟨hval, hklink, by unfold coneSecCurv; rw [hklink]; simp⟩

/-- **Exact `L = 2` Takatsu / Bures-Wasserstein Constant Curvature**:
`f₂(φ) = cos(2φ)`, `K_link ≡ 4`, and `K_cone = 3 / (2 r²) = 3 / (2 Tr P)`! -/
theorem cone_curv_l2 {r φ : ℝ} (_hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarp 1 φ = Real.cos (2 * φ) ∧
    linkCurv (coneWarp 1) φ = 4 ∧
    coneSecCurv 1 r φ = 3 / (2 * r ^ 2) ∧
    coneSecCurv 1 r φ = 3 / (2 * ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2)) := by
  have heq_all : ∀ x : ℝ, 0 < x → x < Real.pi / 4 → coneWarp 1 x = Real.cos (2 * x) := by
    intro x hx0 hxpi
    unfold coneWarp
    rw [coneWarpSq_eq_cos_two_mul 1 hx0 hxpi]
    have hcos2_pos : 0 < Real.cos (2 * x) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hpyth := Real.cos_sq_add_sin_sq x
    have hcos2 := Real.cos_two_mul' x
    have hsimp : 2 / ((1 + 1 : ℕ) : ℝ) * Real.cos (2 * x) *
          (Real.cos x ^ 2 - Real.sin x ^ 2) / (Real.cos x ^ 2 + Real.sin x ^ 2) =
        Real.cos (2 * x) ^ 2 := by
      rw [hpyth, ← hcos2]; norm_num; ring
    rw [hsimp, Real.sqrt_sq (le_of_lt hcos2_pos)]
  have hval := heq_all φ hφ0 hφpi
  have hcos2_pos : 0 < Real.cos (2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hev : coneWarp 1 =ᶠ[nhds φ] fun x => Real.cos (2 * x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩] with x hx
    exact heq_all x hx.1 hx.2
  have hd1_ev : deriv (coneWarp 1) =ᶠ[nhds φ] fun x => -2 * Real.sin (2 * x) := by
    have hd_all : ∀ x : ℝ, HasDerivAt (fun y => Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x := fun x => by
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa [id, mul_one] using (hasDerivAt_id x).const_mul 2
      exact ((Real.hasDerivAt_cos (2 * x)).comp x hl).congr_deriv (by ring)
    exact (hev.deriv).trans (Filter.Eventually.of_forall fun x => (hd_all x).deriv)
  have hd2 : HasDerivAt (deriv (coneWarp 1)) (-4 * Real.cos (2 * φ)) φ := by
    have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 φ := by simpa [id, mul_one] using (hasDerivAt_id φ).const_mul 2
    exact ((((Real.hasDerivAt_sin (2 * φ)).comp φ hl).const_mul (-2)).congr_of_eventuallyEq
      hd1_ev).congr_deriv (by ring)
  have hklink : linkCurv (coneWarp 1) φ = 4 := by
    unfold linkCurv; rw [hd2.deriv, hval]; field_simp [ne_of_gt hcos2_pos]
  have hkcone : coneSecCurv 1 r φ = 3 / (2 * r ^ 2) := by
    unfold coneSecCurv; rw [hklink]; norm_num
  have htr : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  exact ⟨hval, hklink, hkcone, by rw [hkcone, htr]⟩

/-- **Exact `L = 3` Curvature & 8× Concentration**:
With `t = sin(2φ) ∈ (0, 1)`, `f₃(φ)² = (2/3)(1-t)(2+t)/(2-t)`,
`K_link(3, φ) = (32 + 48t + t⁴) / (4 - t²)²`, strictly increasing from `2` (`t → 0⁺`) to `9` (`t → 1⁻`). -/
theorem cone_curv_l3 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k3 := fun s : ℝ => (32 + 48 * s + s ^ 4) / (4 - s ^ 2) ^ 2
    coneWarpSq 2 φ = (2 / 3 : ℝ) * (1 - t) * (2 + t) / (2 - t) ∧
    linkCurv (coneWarp 2) φ = k3 t ∧
    StrictMonoOn k3 (Set.Ico 0 1) ∧
    k3 0 = 2 ∧ k3 1 = 9 := by
  intro t k3
  have hwarp : ∀ x : ℝ, 0 < x → x < Real.pi / 4 →
      coneWarpSq 2 x = (2 / 3 : ℝ) * (1 - Real.sin (2 * x)) * (2 + Real.sin (2 * x)) /
        (2 - Real.sin (2 * x)) := by
    intro x hx0 hxpi
    rw [coneWarpSq_eq_cos_two_mul 2 hx0 hxpi]
    have hpyth := Real.cos_sq_add_sin_sq x
    have hsin2 := Real.sin_two_mul x
    have hcos2 := Real.cos_two_mul' x
    have hsum_pos : 0 < Real.cos x + Real.sin x := by
      linarith [Real.cos_pos_of_mem_Ioo ⟨show -(Real.pi / 2) < x by linarith [Real.pi_pos], show x < Real.pi / 2 by linarith [Real.pi_pos]⟩,
        Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])]
    have h2mt_pos : 0 < 2 - Real.sin (2 * x) := by linarith [Real.sin_le_one (2 * x)]
    have hsum3_pos : 0 < Real.cos x ^ 3 + Real.sin x ^ 3 := by
      have hc := Real.cos_pos_of_mem_Ioo ⟨show -(Real.pi / 2) < x by linarith [Real.pi_pos], show x < Real.pi / 2 by linarith [Real.pi_pos]⟩
      have hs := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
      positivity
    have hdiff3 : Real.cos x ^ 3 - Real.sin x ^ 3 =
        (Real.cos x - Real.sin x) * (2 + Real.sin (2 * x)) / 2 := by rw [hsin2]; nlinarith [hpyth]
    have hsum3 : Real.cos x ^ 3 + Real.sin x ^ 3 =
        (Real.cos x + Real.sin x) * (2 - Real.sin (2 * x)) / 2 := by rw [hsin2]; nlinarith [hpyth]
    have hsq_m : (Real.cos x - Real.sin x) ^ 2 = 1 - Real.sin (2 * x) := by rw [hsin2]; nlinarith [hpyth]
    norm_num
    rw [hdiff3, hsum3, hcos2]
    field_simp [ne_of_gt hsum_pos, ne_of_gt h2mt_pos]
    nlinarith [hsq_m]
  set g : ℝ → ℝ := fun s => (2 / 3 : ℝ) * (1 - s) * (2 + s) / (2 - s)
  set g' : ℝ → ℝ := fun s => (2 / 3 : ℝ) * (-s * (4 - s) / (2 - s) ^ 2)
  set g'' : ℝ → ℝ := fun s => (2 / 3 : ℝ) * (-8 / (2 - s) ^ 3)
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]),
      by
        have h := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
          ⟨by linarith [Real.pi_pos], le_refl _⟩ (by linarith : 2 * φ < Real.pi / 2)
        simpa [Real.sin_pi_div_two] using h⟩
  have hev_g : ∀ᶠ s in nhds t, HasDerivAt g (g' s) s ∧ 0 < g s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
    have h2ms : 2 - s ≠ 0 := by linarith [hs.2]
    have hnum : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * (1 - u) * (2 + u))
        ((2 / 3 : ℝ) * (-1 - 2 * s)) s := by
      have ha : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * (1 - u)) (-(2 / 3 : ℝ)) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (2 / 3)
      have hb : HasDerivAt (fun u : ℝ => 2 + u) 1 s := by simpa using (hasDerivAt_const s (2 : ℝ)).add (hasDerivAt_id s)
      exact (ha.mul hb).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ => 2 - u) (-1) s := by
      simpa using (hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)
    refine ⟨(hnum.div hden h2ms).congr_deriv (by dsimp only [g']; field_simp [h2ms]; ring), ?_⟩
    dsimp only [g]
    exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith [hs.2])) (by linarith [hs.1]))
      (by linarith [hs.2])
  have hd2 : HasDerivAt g' (g'' t) t := by
    have h2mt : 2 - t ≠ 0 := by linarith [ht_mem.2]
    have hnum : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * (-u * (4 - u)))
        ((2 / 3 : ℝ) * (-4 + 2 * t)) t := by
      have ha : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).neg
      have hb : HasDerivAt (fun u : ℝ => 4 - u) (-1) t := by simpa using (hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id t)
      exact ((ha.mul hb).const_mul (2 / 3)).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ => (2 - u) ^ 2) (-2 * (2 - t)) t := by
      have ha : HasDerivAt (fun u : ℝ => 2 - u) (-1) t := by simpa using (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)
      exact (ha.pow 2).congr_deriv (by ring)
    have hdiv := hnum.div hden (pow_ne_zero 2 h2mt)
    have heqg : (fun u : ℝ => (2 / 3 : ℝ) * (-u * (4 - u))) / (fun u : ℝ => (2 - u) ^ 2) = g' := by
      ext u; dsimp only [Pi.div_apply, g']; ring
    rw [heqg] at hdiv
    refine hdiv.congr_deriv ?_
    dsimp only [g'']; field_simp [h2mt]; ring
  have hev_warp : coneWarp 2 =ᶠ[nhds φ] fun x => Real.sqrt (g (Real.sin (2 * x))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩] with x hx
    unfold coneWarp; rw [hwarp x hx.1 hx.2]
  have hklink : linkCurv (coneWarp 2) φ = k3 t := by
    have hcongr : linkCurv (coneWarp 2) φ = linkCurv (fun x => Real.sqrt (g (Real.sin (2 * x)))) φ := by
      unfold linkCurv; rw [hev_warp.self_of_nhds, hev_warp.deriv.deriv_eq]
    rw [hcongr, e20_linkCurv_of_sin2 hev_g.self_of_nhds.2 hev_g hd2]
    change ((1 - t ^ 2) * g' t ^ 2 - 2 * (1 - t ^ 2) * g t * g'' t + 2 * t * g t * g' t) / g t ^ 2 = k3 t
    dsimp only [g, g', g'', k3]
    have h1mt : 1 - t ≠ 0 := by linarith [ht_mem.2]
    have h2pt : 2 + t ≠ 0 := by linarith [ht_mem.1]
    have h2mt : 2 - t ≠ 0 := by linarith [ht_mem.2]
    have h4t : 4 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
    field_simp [h1mt, h2pt, h2mt, h4t]; ring
  have hk3_mono : StrictMonoOn k3 (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
    · intro s hs
      have hne : (4 - s ^ 2) ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      exact (((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_id.pow 4)).continuousAt.div
        (((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousAt) hne).continuousWithinAt
    · intro s hs
      have hs0 : 0 < s := (by simpa [interior_Ico] using hs : s ∈ Set.Ioo 0 1).1
      have hs1 : s < 1 := (by simpa [interior_Ico] using hs : s ∈ Set.Ioo 0 1).2
      have h4s : 0 < 4 - s ^ 2 := by nlinarith
      have hnum : HasDerivAt (fun u : ℝ => 32 + 48 * u + u ^ 4) (48 + 4 * s ^ 3) s := by
        have h1 : HasDerivAt (fun u : ℝ => 48 * u) 48 s := by simpa [id, mul_one] using (hasDerivAt_id s).const_mul 48
        exact (((hasDerivAt_const s (32 : ℝ)).add h1).add (hasDerivAt_pow 4 s)).congr_deriv (by ring)
      have hden : HasDerivAt (fun u : ℝ => (4 - u ^ 2) ^ 2) (-4 * s * (4 - s ^ 2)) s := by
        have h1 : HasDerivAt (fun u : ℝ => 4 - u ^ 2) (-2 * s) s := by
          simpa using (hasDerivAt_const s (4 : ℝ)).sub (hasDerivAt_pow 2 s)
        exact (h1.pow 2).congr_deriv (by ring)
      have hd_k3 : HasDerivAt k3 _ s := hnum.div hden (pow_ne_zero 2 (ne_of_gt h4s))
      rw [hd_k3.deriv]
      have hsimp : ((48 + 4 * s ^ 3) * (4 - s ^ 2) ^ 2 -
            (32 + 48 * s + s ^ 4) * (-4 * s * (4 - s ^ 2))) / ((4 - s ^ 2) ^ 2) ^ 2 =
          16 * (12 + 8 * s + 9 * s ^ 2 + s ^ 3) / (4 - s ^ 2) ^ 3 := by
        field_simp [ne_of_gt h4s]; ring
      rw [hsimp]; positivity
  exact ⟨hwarp φ hφ0 hφpi, hklink, hk3_mono, by norm_num [k3], by norm_num [k3]⟩

/-- **Exact `L = 4` Curvature & 15× Concentration**:
With `t = sin(2φ) ∈ (0, 1)`, `f₄(φ)² = (1 - t²) / (2 - t²)`,
`K_link(4, φ) = 8 (1 + t²) / (2 - t²)²`, strictly increasing from `2` (`t → 0⁺`) to `16` (`t → 1⁻`). -/
theorem cone_curv_l4 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k4 := fun s : ℝ => 8 * (1 + s ^ 2) / (2 - s ^ 2) ^ 2
    coneWarpSq 3 φ = (1 - t ^ 2) / (2 - t ^ 2) ∧
    linkCurv (coneWarp 3) φ = k4 t ∧
    StrictMonoOn k4 (Set.Ico 0 1) ∧
    k4 0 = 2 ∧ k4 1 = 16 := by
  intro t k4
  have hwarp : ∀ x : ℝ, 0 < x → x < Real.pi / 4 →
      coneWarpSq 3 x = (1 - Real.sin (2 * x) ^ 2) / (2 - Real.sin (2 * x) ^ 2) := by
    intro x hx0 hxpi
    rw [coneWarpSq_eq_cos_two_mul 3 hx0 hxpi]
    have hpyth := Real.cos_sq_add_sin_sq x
    have hsin2 := Real.sin_two_mul x
    have hcos2 := Real.cos_two_mul' x
    have hdiff4 : Real.cos x ^ 4 - Real.sin x ^ 4 = Real.cos (2 * x) := by
      rw [hcos2]; nlinarith [hpyth]
    have hsum4 : Real.cos x ^ 4 + Real.sin x ^ 4 = (2 - Real.sin (2 * x) ^ 2) / 2 := by
      rw [hsin2]; nlinarith [hpyth]
    have hcs2 : Real.cos (2 * x) ^ 2 = 1 - Real.sin (2 * x) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (2 * x)]
    have h2mt : 2 - Real.sin (2 * x) ^ 2 ≠ 0 := by nlinarith [Real.sin_le_one (2 * x), Real.neg_one_le_sin (2 * x)]
    norm_num
    rw [hdiff4, hsum4]
    field_simp [h2mt]; nlinarith [hcs2]
  set g : ℝ → ℝ := fun s => (1 - s ^ 2) / (2 - s ^ 2)
  set g' : ℝ → ℝ := fun s => -2 * s / (2 - s ^ 2) ^ 2
  set g'' : ℝ → ℝ := fun s => -(4 + 6 * s ^ 2) / (2 - s ^ 2) ^ 3
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]),
      by
        have h := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
          ⟨by linarith [Real.pi_pos], le_refl _⟩ (by linarith : 2 * φ < Real.pi / 2)
        simpa [Real.sin_pi_div_two] using h⟩
  have hev_g : ∀ᶠ s in nhds t, HasDerivAt g (g' s) s ∧ 0 < g s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
    have h2ms : 0 < 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hnum : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * s) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
    have hden : HasDerivAt (fun u : ℝ => 2 - u ^ 2) (-2 * s) s := by
      simpa using (hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_pow 2 s)
    refine ⟨(hnum.div hden (ne_of_gt h2ms)).congr_deriv (by dsimp only [g']; field_simp [ne_of_gt h2ms]; ring),
      div_pos (by nlinarith [hs.1, hs.2]) h2ms⟩
  have hd2 : HasDerivAt g' (g'' t) t := by
    have h2mt : 0 < 2 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
    have hnum : HasDerivAt (fun u : ℝ => -2 * u) (-2) t := by
      simpa [id, mul_one] using (hasDerivAt_id t).const_mul (-2)
    have hden : HasDerivAt (fun u : ℝ => (2 - u ^ 2) ^ 2) (-4 * t * (2 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ => 2 - u ^ 2) (-2 * t) t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_pow 2 t)
      exact (h1.pow 2).congr_deriv (by ring)
    refine (hnum.div hden (pow_ne_zero 2 (ne_of_gt h2mt))).congr_deriv ?_
    dsimp only [g'']; field_simp [ne_of_gt h2mt]; ring
  have hev_warp : coneWarp 3 =ᶠ[nhds φ] fun x => Real.sqrt (g (Real.sin (2 * x))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩] with x hx
    unfold coneWarp; rw [hwarp x hx.1 hx.2]
  have hklink : linkCurv (coneWarp 3) φ = k4 t := by
    have hcongr : linkCurv (coneWarp 3) φ = linkCurv (fun x => Real.sqrt (g (Real.sin (2 * x)))) φ := by
      unfold linkCurv; rw [hev_warp.self_of_nhds, hev_warp.deriv.deriv_eq]
    rw [hcongr, e20_linkCurv_of_sin2 hev_g.self_of_nhds.2 hev_g hd2]
    change ((1 - t ^ 2) * g' t ^ 2 - 2 * (1 - t ^ 2) * g t * g'' t + 2 * t * g t * g' t) / g t ^ 2 = k4 t
    dsimp only [g, g', g'', k4]
    have h1mt : 1 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
    have h2mt : 2 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
    field_simp [h1mt, h2mt]; ring
  have hk4_mono : StrictMonoOn k4 (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
    · intro s hs
      have hne : (2 - s ^ 2) ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      exact ((continuous_const.mul (continuous_const.add (continuous_id.pow 2))).continuousAt.div
        (((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousAt) hne).continuousWithinAt
    · intro s hs
      have hs0 : 0 < s := (by simpa [interior_Ico] using hs : s ∈ Set.Ioo 0 1).1
      have hs1 : s < 1 := (by simpa [interior_Ico] using hs : s ∈ Set.Ioo 0 1).2
      have h2ms : 0 < 2 - s ^ 2 := by nlinarith
      have hnum : HasDerivAt (fun u : ℝ => 8 * (1 + u ^ 2)) (16 * s) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)).const_mul 8 |>.congr_deriv (by ring)
      have hden : HasDerivAt (fun u : ℝ => (2 - u ^ 2) ^ 2) (-4 * s * (2 - s ^ 2)) s := by
        have h1 : HasDerivAt (fun u : ℝ => 2 - u ^ 2) (-2 * s) s := by
          simpa using (hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_pow 2 s)
        exact (h1.pow 2).congr_deriv (by ring)
      have hd_k4 : HasDerivAt k4 _ s := hnum.div hden (pow_ne_zero 2 (ne_of_gt h2ms))
      rw [hd_k4.deriv]
      have hsimp : (16 * s * (2 - s ^ 2) ^ 2 - 8 * (1 + s ^ 2) * (-4 * s * (2 - s ^ 2))) /
            ((2 - s ^ 2) ^ 2) ^ 2 = 16 * s * (4 + s ^ 2) / (2 - s ^ 2) ^ 3 := by
        field_simp [ne_of_gt h2ms]; ring
      rw [hsimp]; positivity
  exact ⟨hwarp φ hφ0 hφpi, hklink, hk4_mono, by norm_num [k4], by norm_num [k4]⟩

private lemma e20_sin_taylor_limit :
    Filter.Tendsto (fun ε : ℝ => (1 - Real.sin (2 * ε) / (2 * ε)) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
  have hlo : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := fun x hx => by
    have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
      have hm : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
          (fun s _ => ((Real.hasDerivAt_cos s).sub
            ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hsp : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs : 0 < s)
            have hd : HasDerivAt (fun r => Real.cos r - (1 - r ^ 2 / 2)) _ s :=
              (Real.hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))
            rw [hd.deriv]
            have : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu => by
              have hms : MonotoneOn (fun v => v - Real.sin v) (Set.Ici 0) :=
                monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_id.sub Real.continuous_sin).continuousOn
                  (fun v _ => ((hasDerivAt_id v).sub (Real.hasDerivAt_sin v)).differentiableAt.differentiableWithinAt)
                  (fun v _ => by
                    have hdv : HasDerivAt (fun r => r - Real.sin r) _ v := (hasDerivAt_id v).sub (Real.hasDerivAt_sin v)
                    rw [hdv.deriv]; linarith [Real.cos_le_one v])
              have := hms Set.left_mem_Ici hu hu; simp at this; linarith
            linarith [this s hsp])
      have := hm Set.left_mem_Ici ht ht; simp at this; linarith
    have hm : MonotoneOn (fun s => Real.sin s - (s - s ^ 3 / 6)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sin.sub (continuous_id.sub ((continuous_id.pow 3).div_const 6))).continuousOn
        (fun s _ => ((Real.hasDerivAt_sin s).sub
          ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hsp : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs : 0 < s)
          have hd : HasDerivAt (fun r => Real.sin r - (r - r ^ 3 / 6)) _ s :=
            (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))
          rw [hd.deriv]; linarith [h1 s hsp])
    have := hm Set.left_mem_Ici hx hx; simp at this; linarith
  have hhi : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx => by
    have hcos_hi : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht => by
      have hm : MonotoneOn (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (((continuous_const.sub ((continuous_id.pow 2).div_const 2)).add
            ((continuous_id.pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
          (fun s _ => ((((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hsp : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs : 0 < s)
            have hd : HasDerivAt (fun r => 1 - r ^ 2 / 2 + r ^ 4 / 24 - Real.cos r) _ s :=
              (((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
                ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
            rw [hd.deriv]; linarith [hlo s hsp])
      have := hm Set.left_mem_Ici ht ht; simp at this; linarith
    have hm : MonotoneOn (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((((continuous_id.sub ((continuous_id.pow 3).div_const 6)).add
          ((continuous_id.pow 5).div_const 120))).sub Real.continuous_sin).continuousOn
        (fun s _ => ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hsp : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs : 0 < s)
          have hd : HasDerivAt (fun r => r - r ^ 3 / 6 + r ^ 5 / 120 - Real.sin r) _ s :=
            (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
              ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
          rw [hd.deriv]; linarith [hcos_hi s hsp])
    have := hm Set.left_mem_Ici hx hx; simp at this; linarith
  have hlow_lim : Filter.Tendsto (fun ε : ℝ => (2 / 3 : ℝ) - (2 / 15 : ℝ) * ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
    have hcont : Continuous (fun ε : ℝ => (2 / 3 : ℝ) - (2 / 15 : ℝ) * ε ^ 2) :=
      continuous_const.sub (continuous_const.mul (continuous_id.pow 2))
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := hε
    have h := hhi (2 * ε) (by linarith)
    have hdiv := div_le_div_of_nonneg_right h (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hεp))
    field_simp [ne_of_gt hεp] at hdiv ⊢
    nlinarith [sq_pos_of_pos hεp]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := hε
    have h := hlo (2 * ε) (by linarith)
    have hdiv := div_le_div_of_nonneg_right h (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hεp))
    field_simp [ne_of_gt hεp] at hdiv ⊢
    nlinarith [sq_pos_of_pos hεp]

private lemma e20_tanh_taylor_limit :
    Filter.Tendsto (fun u : ℝ => (1 - Real.tanh u / u) / u ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 3 : ℝ)) := by
  have hhd_sh : ∀ x : ℝ, HasDerivAt Real.sinh (Real.cosh x) x := fun x => by
    have h := ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      change Real.sinh y = (Real.exp y - Real.exp (-y)) / 2; exact Real.sinh_eq y)).congr_deriv ?_
    rw [Real.cosh_eq]; ring
  have hhd_ch : ∀ x : ℝ, HasDerivAt Real.cosh (Real.sinh x) x := fun x => by
    have h := ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      change Real.cosh y = (Real.exp y + Real.exp (-y)) / 2; exact Real.cosh_eq y)).congr_deriv ?_
    rw [Real.sinh_eq]; ring
  have hsh_ge : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x := fun x hx => by
    have hm : MonotoneOn (fun t => Real.sinh t - t) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun t _ => ((hhd_sh t).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
        (fun t _ => by
          have hd : HasDerivAt (fun r => Real.sinh r - r) _ t := (hhd_sh t).sub (hasDerivAt_id t)
          rw [hd.deriv]
          have h1 : 1 ≤ Real.cosh t := by
            rw [Real.cosh_eq]
            have hp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            nlinarith [sq_nonneg (Real.exp t - Real.exp (-t)), Real.exp_pos t, Real.exp_pos (-t)]
          linarith)
    have := hm Set.left_mem_Ici hx hx; simp at this; linarith
  have hch_ge : ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 / 2 ≤ Real.cosh x := fun x hx => by
    have hm : MonotoneOn (fun t => Real.cosh t - (1 + t ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_cosh.sub (continuous_const.add ((continuous_id.pow 2).div_const 2))).continuousOn
        (fun t _ => ((hhd_ch t).sub ((hasDerivAt_const t 1).add ((hasDerivAt_pow 2 t).div_const 2))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htp : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht : 0 < t)
          have hd : HasDerivAt (fun r => Real.cosh r - (1 + r ^ 2 / 2)) _ t :=
            (hhd_ch t).sub ((hasDerivAt_const t 1).add ((hasDerivAt_pow 2 t).div_const 2))
          rw [hd.deriv]
          linarith [hsh_ge t htp])
    have := hm Set.left_mem_Ici hx hx; simp at this; linarith
  have hsh_ge3 : ∀ x : ℝ, 0 ≤ x → x + x ^ 3 / 6 ≤ Real.sinh x := fun x hx => by
    have hm : MonotoneOn (fun t => Real.sinh t - (t + t ^ 3 / 6)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub (continuous_id.add ((continuous_id.pow 3).div_const 6))).continuousOn
        (fun t _ => ((hhd_sh t).sub ((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 6))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htp : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht : 0 < t)
          have hd : HasDerivAt (fun r => Real.sinh r - (r + r ^ 3 / 6)) _ t :=
            (hhd_sh t).sub ((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 6))
          rw [hd.deriv]
          linarith [hch_ge t htp])
    have := hm Set.left_mem_Ici hx hx; simp at this; linarith
  -- Upper bound on `u cosh u - sinh u`: `≤ (u^3 / 3) * cosh u`!
  have hdiff_hi : ∀ x : ℝ, 0 ≤ x → x * Real.cosh x - Real.sinh x ≤ x ^ 3 / 3 * Real.cosh x := fun x hx => by
    have hm : MonotoneOn (fun t => t ^ 3 / 3 * Real.cosh t - (t * Real.cosh t - Real.sinh t)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((((continuous_id.pow 3).div_const 3).mul Real.continuous_cosh).sub
          ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh)).continuousOn
        (fun t _ => ((((hasDerivAt_pow 3 t).div_const 3).mul (hhd_ch t)).sub
          (((hasDerivAt_id t).mul (hhd_ch t)).sub (hhd_sh t))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htp : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht : 0 < t)
          have hd : HasDerivAt (fun r => r ^ 3 / 3 * Real.cosh r - (r * Real.cosh r - Real.sinh r)) _ t :=
            (((hasDerivAt_pow 3 t).div_const 3).mul (hhd_ch t)).sub
              (((hasDerivAt_id t).mul (hhd_ch t)).sub (hhd_sh t))
          rw [hd.deriv]; simp only [id]
          have hsh_le : Real.sinh t ≤ t * Real.cosh t := by
            have hm2 : MonotoneOn (fun s => s * Real.cosh s - Real.sinh s) (Set.Ici 0) :=
              monotoneOn_of_deriv_nonneg (convex_Ici 0)
                ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
                (fun s _ => (((hasDerivAt_id s).mul (hhd_ch s)).sub (hhd_sh s)).differentiableAt.differentiableWithinAt)
                (fun s hs => by
                  have hsp : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs : 0 < s)
                  have hds : HasDerivAt (fun r => r * Real.cosh r - Real.sinh r) _ s := ((hasDerivAt_id s).mul (hhd_ch s)).sub (hhd_sh s)
                  rw [hds.deriv]; simp only [id]
                  nlinarith [mul_nonneg hsp (le_trans hsp (hsh_ge s hsp))])
            have := hm2 Set.left_mem_Ici htp htp; simp at this; linarith
          -- derivative simplifies to t^2 cosh t + t (t^2/3 - 1) sinh t = t (t cosh t - sinh t) + (t^3/3) sinh t >= 0!
          have hsh_nn : 0 ≤ Real.sinh t := le_trans htp (hsh_ge t htp)
          have : t * (t * Real.cosh t - Real.sinh t) + t ^ 3 / 3 * Real.sinh t ≥ 0 := by
            nlinarith [mul_nonneg htp (sub_nonneg.mpr hsh_le), mul_nonneg (pow_nonneg htp 3) hsh_nn]
          linarith)
    have := hm Set.left_mem_Ici hx hx; simp at this; linarith
  -- Lower bound on `u cosh u - sinh u`: `≥ u^3 / 3`!
  have hdiff_lo : ∀ x : ℝ, 0 ≤ x → x ^ 3 / 3 ≤ x * Real.cosh x - Real.sinh x := fun x hx => by
    have hm : MonotoneOn (fun t => (t * Real.cosh t - Real.sinh t) - t ^ 3 / 3) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).sub
          ((continuous_id.pow 3).div_const 3)).continuousOn
        (fun t _ => ((((hasDerivAt_id t).mul (hhd_ch t)).sub (hhd_sh t)).sub
          ((hasDerivAt_pow 3 t).div_const 3)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htp : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht : 0 < t)
          have hd : HasDerivAt (fun r => r * Real.cosh r - Real.sinh r - r ^ 3 / 3) _ t :=
            (((hasDerivAt_id t).mul (hhd_ch t)).sub (hhd_sh t)).sub
              ((hasDerivAt_pow 3 t).div_const 3)
          rw [hd.deriv]; simp only [id]
          have h1 : t * (t + t ^ 3 / 6) ≤ t * Real.sinh t := mul_le_mul_of_nonneg_left (hsh_ge3 t htp) htp
          nlinarith [pow_nonneg htp 4])
    have := hm Set.left_mem_Ici hx hx; simp at this; linarith
  have hlow_lim : Filter.Tendsto (fun u : ℝ => (1 / 3 : ℝ) / Real.cosh u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 3 : ℝ)) := by
    have hcont : Continuous (fun u : ℝ => (1 / 3 : ℝ) / Real.cosh u) :=
      continuous_const.div Real.continuous_cosh (fun x => ne_of_gt (Real.cosh_pos x))
    simpa [Real.cosh_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hup : 0 < u := hu
    have hch : 0 < Real.cosh u := Real.cosh_pos u
    rw [Real.tanh_eq_sinh_div_cosh]
    have hEq : (1 - Real.sinh u / Real.cosh u / u) / u ^ 2 =
        (u * Real.cosh u - Real.sinh u) / (u ^ 3 * Real.cosh u) := by
      field_simp [ne_of_gt hup, ne_of_gt hch]
    rw [hEq, div_le_div_iff₀ hch (mul_pos (pow_pos hup 3) hch)]
    nlinarith [hdiff_lo u (le_of_lt hup)]
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hup : 0 < u := hu
    have hch : 0 < Real.cosh u := Real.cosh_pos u
    rw [Real.tanh_eq_sinh_div_cosh]
    have hEq : (1 - Real.sinh u / Real.cosh u / u) / u ^ 2 =
        (u * Real.cosh u - Real.sinh u) / (u ^ 3 * Real.cosh u) := by
      field_simp [ne_of_gt hup, ne_of_gt hch]
    rw [hEq, div_le_iff₀ (mul_pos (pow_pos hup 3) hch)]
    linarith [hdiff_hi u (le_of_lt hup)]

/-- **Exact All-Depth Scalar Link-Curvature Limit (`L = m + 1 ≥ 1`)**:
`6 (1 - f_L(π/4 - ε) / (2 ε)) / ε² → L²` as `ε → 0⁺`, yielding the exact scalar cone sectional
curvature `K_L(c I₂) = (L² - 1) / (2 L c^{2/L})`! -/
theorem coneWarp_scalar_limit (m : ℕ) :
    Filter.Tendsto (fun ε : ℝ => 6 * (1 - coneWarp m (Real.pi / 4 - ε) / (2 * ε)) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((m + 1 : ℕ) : ℝ) ^ 2)) := by
  set L : ℕ := m + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  set w : ℝ → ℝ := fun ε => (1 / 2 : ℝ) * Real.log ((Real.cos ε + Real.sin ε) / (Real.cos ε - Real.sin ε))
  have hIoo : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4))
  have hw_deriv : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), HasDerivAt w (Real.cos (2 * ε))⁻¹ ε := by
    intro ε hε
    have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩
    have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
    have hcos2 : 0 < Real.cos (2 * ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2]⟩
    have hsub_pos : 0 < Real.cos ε - Real.sin ε := by
      have : 0 < Real.cos ε ^ 2 - Real.sin ε ^ 2 := by rwa [← Real.cos_two_mul']
      nlinarith
    have hnum : HasDerivAt (fun x => Real.cos x + Real.sin x) (-Real.sin ε + Real.cos ε) ε :=
      (Real.hasDerivAt_cos ε).add (Real.hasDerivAt_sin ε)
    have hden : HasDerivAt (fun x => Real.cos x - Real.sin x) (-Real.sin ε - Real.cos ε) ε :=
      (Real.hasDerivAt_cos ε).sub (Real.hasDerivAt_sin ε)
    have hq := hnum.div hden (ne_of_gt hsub_pos)
    have hlog := hq.log (ne_of_gt (div_pos (by linarith) hsub_pos))
    refine (hlog.const_mul (1 / 2)).congr_deriv ?_
    have hpyth := Real.cos_sq_add_sin_sq ε
    have hcos2_eq := Real.cos_two_mul' ε
    change (1 / 2 : ℝ) * (((-Real.sin ε + Real.cos ε) * (Real.cos ε - Real.sin ε) - (Real.cos ε + Real.sin ε) * (-Real.sin ε - Real.cos ε)) / (Real.cos ε - Real.sin ε) ^ 2 / ((Real.cos ε + Real.sin ε) / (Real.cos ε - Real.sin ε))) = (Real.cos (2 * ε))⁻¹
    field_simp [ne_of_gt hsub_pos, ne_of_gt (show 0 < Real.cos ε + Real.sin ε by linarith), ne_of_gt hcos2]
    rw [hcos2_eq]
    have hs2 : Real.sin ε ^ 2 = 1 - Real.cos ε ^ 2 := by linarith [hpyth]
    have hs4 : Real.sin ε ^ 4 = (1 - Real.cos ε ^ 2) ^ 2 := by rw [show Real.sin ε ^ 4 = (Real.sin ε ^ 2) ^ 2 by ring, hs2]
    ring_nf; rw [hs4, hs2]; ring
  have hw0 : w 0 = 0 := by simp [w, Real.cos_zero, Real.sin_zero]
  have hw_cont : ContinuousOn w (Set.Ico 0 (Real.pi / 4)) := by
    intro ε hε
    have hsub_pos : 0 < Real.cos ε - Real.sin ε := by
      have hcos2 : 0 < Real.cos (2 * ε) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hε.1], by linarith [hε.2]⟩
      have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hε.1], by linarith [Real.pi_pos, hε.2]⟩
      have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε.1 (by linarith [Real.pi_pos, hε.2])
      rw [Real.cos_two_mul'] at hcos2; nlinarith
    have hsum_pos : 0 < Real.cos ε + Real.sin ε := by
      have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hε.1], by linarith [Real.pi_pos, hε.2]⟩
      have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε.1 (by linarith [Real.pi_pos, hε.2])
      linarith
    have hca : ContinuousAt w ε :=
      ((((Real.continuous_cos.add Real.continuous_sin).continuousAt.div
        (Real.continuous_cos.sub Real.continuous_sin).continuousAt (ne_of_gt hsub_pos)).log
        (ne_of_gt (div_pos hsum_pos hsub_pos))).const_mul (1 / 2))
    exact hca.continuousWithinAt
  have hcos_bounds : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      1 + 2 * ε ^ 2 ≤ (Real.cos (2 * ε))⁻¹ ∧ (Real.cos (2 * ε))⁻¹ ≤ 1 + 2 * ε ^ 2 / Real.cos (2 * ε) := by
    intro ε hε
    have hcos2 : 0 < Real.cos (2 * ε) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2]⟩
    have hcs_lo : 1 - 2 * ε ^ 2 ≤ Real.cos (2 * ε) := by
      have hm : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
          (fun s _ => ((Real.hasDerivAt_cos s).sub
            ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hsp : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs : 0 < s)
            have hd : HasDerivAt (fun r => Real.cos r - (1 - r ^ 2 / 2)) _ s :=
              (Real.hasDerivAt_cos s).sub ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))
            rw [hd.deriv]
            have hsin : Real.sin s ≤ s := by
              have hms : MonotoneOn (fun v => v - Real.sin v) (Set.Ici 0) :=
                monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_id.sub Real.continuous_sin).continuousOn
                  (fun v _ => ((hasDerivAt_id v).sub (Real.hasDerivAt_sin v)).differentiableAt.differentiableWithinAt)
                  (fun v _ => by
                    have hdv : HasDerivAt (fun r => r - Real.sin r) _ v := (hasDerivAt_id v).sub (Real.hasDerivAt_sin v)
                    rw [hdv.deriv]; linarith [Real.cos_le_one v])
              have := hms Set.left_mem_Ici hsp hsp; simp at this; linarith
            linarith)
      have := hm Set.left_mem_Ici (show 0 ≤ 2 * ε by linarith [hε.1]) (show 0 ≤ 2 * ε by linarith [hε.1])
      simp at this; linarith
    have hcs_hi : Real.cos (2 * ε) ≤ 1 - 2 * ε ^ 2 + (2 * ε) ^ 4 / 24 := by
      have hsin_lo : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ Real.sin s := fun s hs => by
        have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
          have hm : MonotoneOn (fun v => Real.cos v - (1 - v ^ 2 / 2)) (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousOn
              (fun v _ => ((Real.hasDerivAt_cos v).sub
                ((hasDerivAt_const v 1).sub ((hasDerivAt_pow 2 v).div_const 2))).differentiableAt.differentiableWithinAt)
              (fun v hv => by
                have hvp : 0 ≤ v := le_of_lt (by simpa [interior_Ici] using hv : 0 < v)
                have hd : HasDerivAt (fun r => Real.cos r - (1 - r ^ 2 / 2)) _ v :=
                  (Real.hasDerivAt_cos v).sub ((hasDerivAt_const v 1).sub ((hasDerivAt_pow 2 v).div_const 2))
                rw [hd.deriv]
                have hsin : Real.sin v ≤ v := by
                  have hms : MonotoneOn (fun q => q - Real.sin q) (Set.Ici 0) :=
                    monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_id.sub Real.continuous_sin).continuousOn
                      (fun q _ => ((hasDerivAt_id q).sub (Real.hasDerivAt_sin q)).differentiableAt.differentiableWithinAt)
                      (fun q _ => by
                        have hdq : HasDerivAt (fun r => r - Real.sin r) _ q := (hasDerivAt_id q).sub (Real.hasDerivAt_sin q)
                        rw [hdq.deriv]; linarith [Real.cos_le_one q])
                  have := hms Set.left_mem_Ici hvp hvp; simp at this; linarith
                linarith)
          have := hm Set.left_mem_Ici ht ht; simp at this; linarith
        have hm : MonotoneOn (fun v => Real.sin v - (v - v ^ 3 / 6)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (Real.continuous_sin.sub (continuous_id.sub ((continuous_id.pow 3).div_const 6))).continuousOn
            (fun v _ => ((Real.hasDerivAt_sin v).sub
              ((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 6))).differentiableAt.differentiableWithinAt)
            (fun v hv => by
              have hvp : 0 ≤ v := le_of_lt (by simpa [interior_Ici] using hv : 0 < v)
              have hd : HasDerivAt (fun r => Real.sin r - (r - r ^ 3 / 6)) _ v :=
                (Real.hasDerivAt_sin v).sub ((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 6))
              rw [hd.deriv]
              linarith [h1 v hvp])
        have := hm Set.left_mem_Ici hs hs; simp at this; linarith
      have hm : MonotoneOn (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (((continuous_const.sub ((continuous_id.pow 2).div_const 2)).add
            ((continuous_id.pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
          (fun s _ => ((((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hsp : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs : 0 < s)
            have hd : HasDerivAt (fun r => 1 - r ^ 2 / 2 + r ^ 4 / 24 - Real.cos r) _ s :=
              (((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
                ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
            rw [hd.deriv]
            linarith [hsin_lo s hsp])
      have := hm Set.left_mem_Ici (show 0 ≤ 2 * ε by linarith [hε.1]) (show 0 ≤ 2 * ε by linarith [hε.1])
      simp at this; linarith
    constructor
    · rw [← one_div, le_div_iff₀ hcos2]
      have hε1 : ε < 1 := by linarith [hε.2, Real.pi_le_four]
      have hmul : (1 + 2 * ε ^ 2) * (1 - 2 * ε ^ 2 + (2 * ε) ^ 4 / 24) ≤ 1 := by
        have : 1 - (1 + 2 * ε ^ 2) * (1 - 2 * ε ^ 2 + (2 * ε) ^ 4 / 24) =
            (2 / 3 : ℝ) * ε ^ 4 * (5 - 2 * ε ^ 2) := by ring
        have h5 : 0 ≤ 5 - 2 * ε ^ 2 := by nlinarith [hε1, hε.1]
        nlinarith [mul_nonneg (pow_nonneg (le_of_lt hε.1) 4) h5]
      nlinarith [hcs_hi, hε.1]
    · rw [inv_le_iff_one_le_mul₀ hcos2]
      have : (1 + 2 * ε ^ 2 / Real.cos (2 * ε)) * Real.cos (2 * ε) = Real.cos (2 * ε) + 2 * ε ^ 2 := by
        field_simp [ne_of_gt hcos2]
      rw [this]; linarith
  -- Squeeze `w(ε) / ε` via MVT monotonicity on `[0, π/4)`!
  have hw_lo : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ε + (2 / 3 : ℝ) * ε ^ 3 ≤ w ε := by
    intro ε hε
    have hm : MonotoneOn (fun s => w s - (s + (2 / 3 : ℝ) * s ^ 3)) (Set.Ico 0 (Real.pi / 4)) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 4))
        (hw_cont.sub (continuous_id.add (continuous_const.mul (continuous_id.pow 3))).continuousOn)
        (fun s hs => by
          have hs' : s ∈ Set.Ioo 0 (Real.pi / 4) := by simpa [interior_Ico] using hs
          exact ((hw_deriv s hs').sub ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).const_mul (2 / 3)))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Set.Ioo 0 (Real.pi / 4) := by simpa [interior_Ico] using hs
          have hd : HasDerivAt (fun r => w r - (r + (2 / 3 : ℝ) * r ^ 3)) _ s :=
            (hw_deriv s hs').sub ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).const_mul (2 / 3)))
          rw [hd.deriv]
          linarith [(hcos_bounds s hs').1])
    have := hm (Set.left_mem_Ico.mpr (by positivity : (0 : ℝ) < Real.pi / 4)) ⟨le_of_lt hε.1, hε.2⟩ (le_of_lt hε.1)
    dsimp only at this; rw [hw0] at this; norm_num at this; linarith
  have hw_hi : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      w ε ≤ ε + (2 / 3 : ℝ) * ε ^ 3 / Real.cos (2 * ε) := by
    intro ε hε
    have hc_pos : 0 < Real.cos (2 * ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2]⟩
    have hm : MonotoneOn (fun s => (s + (2 / 3 : ℝ) * s ^ 3 / Real.cos (2 * ε)) - w s) (Set.Icc 0 ε) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
        ((continuous_id.add ((continuous_const.mul (continuous_id.pow 3)).div_const _)).continuousOn.sub
          (hw_cont.mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hε.2⟩)))
        (fun s hs => by
          have hs' : s ∈ Set.Ioo 0 (Real.pi / 4) := by
            have hi : s ∈ Set.Ioo 0 ε := by simpa [interior_Icc] using hs
            exact ⟨hi.1, lt_trans hi.2 hε.2⟩
          exact (((hasDerivAt_id s).add (((hasDerivAt_pow 3 s).const_mul (2 / 3)).div_const _)).sub
            (hw_deriv s hs')).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hi : s ∈ Set.Ioo 0 ε := by simpa [interior_Icc] using hs
          have hs' : s ∈ Set.Ioo 0 (Real.pi / 4) := ⟨hi.1, lt_trans hi.2 hε.2⟩
          have hd : HasDerivAt (fun r => (r + (2 / 3 : ℝ) * r ^ 3 / Real.cos (2 * ε)) - w r) _ s :=
            ((hasDerivAt_id s).add (((hasDerivAt_pow 3 s).const_mul (2 / 3)).div_const _)).sub (hw_deriv s hs')
          rw [hd.deriv]
          have hcos_mono : Real.cos (2 * ε) ≤ Real.cos (2 * s) :=
            Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hi.1], by linarith [hi.2, hε.2, Real.pi_pos]⟩
              ⟨by linarith [hε.1], by linarith [hε.2, Real.pi_pos]⟩ (by linarith [hi.2])
          have h2 := (hcos_bounds s hs').2
          have h3 : 2 * s ^ 2 / Real.cos (2 * s) ≤ 2 * s ^ 2 / Real.cos (2 * ε) :=
            div_le_div_of_nonneg_left (by positivity) hc_pos hcos_mono
          have hcoeff : (2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * s ^ (3 - 1)) = 2 * s ^ 2 := by push_cast; ring
          rw [hcoeff]; linarith)
    have := hm (Set.left_mem_Icc.mpr (le_of_lt hε.1)) ⟨le_of_lt hε.1, le_refl ε⟩ (le_of_lt hε.1)
    dsimp only at this; rw [hw0] at this; norm_num at this; linarith
  have hw_ratio_lim : Filter.Tendsto (fun ε : ℝ => (w ε / ε - 1) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
    have hhi_lim : Filter.Tendsto (fun ε : ℝ => (2 / 3 : ℝ) / Real.cos (2 * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 : ℝ)) := by
      have hc : ContinuousAt (fun ε : ℝ => (2 / 3 : ℝ) / Real.cos (2 * ε)) 0 :=
        continuousAt_const.div
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt (x := (0 : ℝ)))
          (by simp [Real.cos_zero])
      simpa [Real.cos_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
    · filter_upwards [hIoo] with ε hε
      have h := hw_lo ε hε
      have hεp : 0 < ε := hε.1
      rw [le_div_iff₀ (sq_pos_of_pos hεp)]
      have h1 : ε + (2 / 3 : ℝ) * ε ^ 3 ≤ w ε := h
      have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (le_of_lt hεp)) (le_of_lt (show (0 : ℝ) < 1 by norm_num))
      rw [add_div, mul_div_assoc, div_self (ne_of_gt hεp), show ε ^ 3 / ε = ε ^ 2 by field_simp [ne_of_gt hεp]] at h2
      linarith
    · filter_upwards [hIoo] with ε hε
      have h := hw_hi ε hε
      have hεp : 0 < ε := hε.1
      rw [div_le_iff₀ (sq_pos_of_pos hεp)]
      have hcos_p : 0 < Real.cos (2 * ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2]⟩
      have h2 : w ε / ε ≤ 1 + (2 / 3 : ℝ) * ε ^ 2 / Real.cos (2 * ε) := by
        have hdiv := div_le_div_of_nonneg_right h (le_of_lt hεp)
        have hrhs : (ε + (2 / 3 : ℝ) * ε ^ 3 / Real.cos (2 * ε)) / ε =
            1 + (2 / 3 : ℝ) * ε ^ 2 / Real.cos (2 * ε) := by
          field_simp [ne_of_gt hεp, ne_of_gt hcos_p]
        linarith
      have hrhs2 : (2 / 3 : ℝ) / Real.cos (2 * ε) * ε ^ 2 = (2 / 3 : ℝ) * ε ^ 2 / Real.cos (2 * ε) := by ring
      linarith
  have hw_lim : Filter.Tendsto (fun ε : ℝ => w ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 := hw_ratio_lim.mul (by
      simpa using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds :
        Filter.Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    have h2 : Filter.Tendsto (fun ε : ℝ => (w ε / ε - 1) / ε ^ 2 * ε ^ 2 + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using h1.add_const 1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt (show 0 < ε from hε)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε0)]; ring
  have hLw_at0 : Filter.Tendsto (fun ε : ℝ => (L : ℝ) * w ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 := (hw_lim.mul ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)).const_mul (L : ℝ)
      have h1 : Filter.Tendsto (fun ε : ℝ => (L : ℝ) * (w ε / ε * ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using h0
      exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; rw [div_mul_cancel₀ _ (ne_of_gt (show 0 < ε from hε))])
    · filter_upwards [hIoo] with ε hε
      have : 0 < w ε := by linarith [hw_lo ε hε, hε.1, pow_pos hε.1 3]
      exact mul_pos hL_pos this
  -- Exact identity: `(cos(π/4-ε)^L - sin(π/4-ε)^L) / (cos(π/4-ε)^L + sin(π/4-ε)^L) = tanh(L w ε)`
  have hfrac_eq_tanh : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      (Real.cos (Real.pi / 4 - ε) ^ L - Real.sin (Real.pi / 4 - ε) ^ L) /
        (Real.cos (Real.pi / 4 - ε) ^ L + Real.sin (Real.pi / 4 - ε) ^ L) =
      Real.tanh ((L : ℝ) * w ε) := by
    intro ε hε
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc_eq : Real.cos (Real.pi / 4 - ε) = (Real.cos ε + Real.sin ε) / Real.sqrt 2 := by
      rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; field_simp [hs0]; rw [hs2]
    have hs_eq : Real.sin (Real.pi / 4 - ε) = (Real.cos ε - Real.sin ε) / Real.sqrt 2 := by
      rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; field_simp [hs0]; rw [hs2]
    have hcos2 : 0 < Real.cos (2 * ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2]⟩
    have hc_p : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩
    have hs_p : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_pos])
    have hsub_p : 0 < Real.cos ε - Real.sin ε := by rw [Real.cos_two_mul'] at hcos2; nlinarith
    have hsum_p : 0 < Real.cos ε + Real.sin ε := by linarith
    have hexp_2Lw : Real.exp (2 * ((L : ℝ) * w ε)) =
        ((Real.cos ε + Real.sin ε) / (Real.cos ε - Real.sin ε)) ^ L := by
      rw [show 2 * ((L : ℝ) * w ε) = (L : ℝ) * Real.log ((Real.cos ε + Real.sin ε) / (Real.cos ε - Real.sin ε)) by
          dsimp only [w]; ring, Real.exp_nat_mul, Real.exp_log (div_pos hsum_p hsub_p)]
    rw [hc_eq, hs_eq, div_pow, div_pow]
    have hsr_ne : Real.sqrt 2 ^ L ≠ 0 := pow_ne_zero L (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    rw [show ((Real.cos ε + Real.sin ε) ^ L / Real.sqrt 2 ^ L - (Real.cos ε - Real.sin ε) ^ L / Real.sqrt 2 ^ L) /
          ((Real.cos ε + Real.sin ε) ^ L / Real.sqrt 2 ^ L + (Real.cos ε - Real.sin ε) ^ L / Real.sqrt 2 ^ L) =
          (((Real.cos ε + Real.sin ε) / (Real.cos ε - Real.sin ε)) ^ L - 1) /
          (((Real.cos ε + Real.sin ε) / (Real.cos ε - Real.sin ε)) ^ L + 1) by
        rw [div_pow]; field_simp [hsr_ne, ne_of_gt (pow_pos hsub_p L)]]
    rw [← hexp_2Lw, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    set u := (L : ℝ) * w ε
    have hsq : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hsq]; field_simp [ne_of_gt (Real.exp_pos u), ne_of_gt (show 0 < Real.exp u + Real.exp (-u) by positivity)]
    calc (Real.exp u ^ 2 - 1) * (Real.exp u + Real.exp (-u))
        = Real.exp u ^ 3 + Real.exp u * (Real.exp (-u) * Real.exp u) - Real.exp u - Real.exp (-u) := by ring
      _ = Real.exp u ^ 3 - Real.exp (-u) := by rw [hinv]; ring
      _ = Real.exp u ^ 3 - Real.exp u * (Real.exp (-u) * Real.exp u) + Real.exp u - Real.exp (-u) := by rw [hinv]; ring
      _ = (Real.exp u ^ 2 + 1) * (Real.exp u - Real.exp (-u)) := by ring
  have hsq_lim : Filter.Tendsto (fun ε : ℝ => (1 - (coneWarp m (Real.pi / 4 - ε) / (2 * ε)) ^ 2) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((L : ℝ) ^ 2 / 3)) := by
    have hsin_lim : Filter.Tendsto (fun ε : ℝ => Real.sin (2 * ε) / (2 * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := e20_sin_taylor_limit.mul (by
        simpa using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds :
          Filter.Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
      have h2 : Filter.Tendsto (fun ε : ℝ => 1 - (1 - Real.sin (2 * ε) / (2 * ε)) / ε ^ 2 * ε ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using tendsto_const_nhds.sub h1
      exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; rw [div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (show 0 < ε from hε)))]; ring)
    have hth_t := e20_tanh_taylor_limit.comp hLw_at0
    have hth_rat : Filter.Tendsto (fun ε : ℝ => Real.tanh ((L : ℝ) * w ε) / ((L : ℝ) * w ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := e20_tanh_taylor_limit.mul (by
        simpa using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds :
          Filter.Tendsto (fun u : ℝ => u ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
      have h2 : Filter.Tendsto (fun u : ℝ => 1 - (1 - Real.tanh u / u) / u ^ 2 * u ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using tendsto_const_nhds.sub h1
      have h3 := h2.comp hLw_at0
      refine h3.congr' ?_
      filter_upwards [hIoo] with ε hε
      have hwp : 0 < (L : ℝ) * w ε := mul_pos hL_pos (by linarith [hw_lo ε hε, hε.1, pow_pos hε.1 3])
      dsimp only [Function.comp_apply]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hwp))]; ring
    have htermB : Filter.Tendsto
        (fun ε : ℝ => (1 - Real.tanh ((L : ℝ) * w ε) / ((L : ℝ) * w ε)) / ((L : ℝ) * w ε) ^ 2 *
          ((L : ℝ) * (w ε / ε)) ^ 2 -
          Real.tanh ((L : ℝ) * w ε) / ((L : ℝ) * w ε) * ((w ε / ε - 1) / ε ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((L : ℝ) ^ 2 / 3 - 2 / 3)) := by
      have hp1 := hth_t.mul ((hw_lim.const_mul (L : ℝ)).pow 2)
      have hp2 := hth_rat.mul hw_ratio_lim
      have hsub := hp1.sub hp2
      have hval : (1 / 3 : ℝ) * ((L : ℝ) * 1) ^ 2 - 1 * (2 / 3 : ℝ) = (L : ℝ) ^ 2 / 3 - 2 / 3 := by ring
      rwa [hval] at hsub
    have hcomb := e20_sin_taylor_limit.add (hsin_lim.mul htermB)
    have hval : (2 / 3 : ℝ) + 1 * ((L : ℝ) ^ 2 / 3 - 2 / 3) = (L : ℝ) ^ 2 / 3 := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hIoo] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε.1
    have hwp : w ε ≠ 0 := ne_of_gt (by linarith [hw_lo ε hε, hε.1, pow_pos hε.1 3])
    have hφ_mem : 0 < Real.pi / 4 - ε ∧ Real.pi / 4 - ε < Real.pi / 4 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hw_nn : 0 ≤ coneWarpSq m (Real.pi / 4 - ε) := le_of_lt (coneWarpSq_pos m hφ_mem.1 hφ_mem.2)
    have hsq_eq : (coneWarp m (Real.pi / 4 - ε) / (2 * ε)) ^ 2 =
        Real.sin (2 * ε) / (2 * ε) * (Real.tanh ((L : ℝ) * w ε) / ((L : ℝ) * ε)) := by
      unfold coneWarp
      rw [div_pow, Real.sq_sqrt hw_nn, coneWarpSq_eq_cos_two_mul m hφ_mem.1 hφ_mem.2,
        show Real.cos (2 * (Real.pi / 4 - ε)) = Real.sin (2 * ε) by
          rw [show 2 * (Real.pi / 4 - ε) = Real.pi / 2 - 2 * ε by ring, Real.cos_pi_div_two_sub],
        mul_div_assoc, hfrac_eq_tanh ε hε]
      dsimp only [L]; field_simp [ne_of_gt (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity), hε0]
    rw [hsq_eq]
    field_simp [ne_of_gt hL_pos, hε0, hwp]
    ring
  have hf_lim : Filter.Tendsto (fun ε : ℝ => coneWarp m (Real.pi / 4 - ε) / (2 * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 := hsq_lim.mul (by
      simpa using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds :
        Filter.Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    have h2 : Filter.Tendsto (fun ε : ℝ => Real.sqrt (1 - (1 - (coneWarp m (Real.pi / 4 - ε) / (2 * ε)) ^ 2) / ε ^ 2 * ε ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp
        (show Filter.Tendsto (fun ε : ℝ => 1 - (1 - (coneWarp m (Real.pi / 4 - ε) / (2 * ε)) ^ 2) / ε ^ 2 * ε ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) by simpa using tendsto_const_nhds.sub h1)
      simpa [Real.sqrt_one] using hc
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := hε
    have hnn : 0 ≤ coneWarp m (Real.pi / 4 - ε) / (2 * ε) :=
      div_nonneg (Real.sqrt_nonneg _) (by linarith)
    rw [show 1 - (1 - (coneWarp m (Real.pi / 4 - ε) / (2 * ε)) ^ 2) / ε ^ 2 * ε ^ 2 =
        (coneWarp m (Real.pi / 4 - ε) / (2 * ε)) ^ 2 by field_simp [ne_of_gt hεp]; ring,
      Real.sqrt_sq hnn]
  have hfinal := ((tendsto_const_nhds (x := (6 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add hf_lim) (by norm_num)).mul hsq_lim
  have hval : (6 : ℝ) / (1 + 1) * ((L : ℝ) ^ 2 / 3) = (L : ℝ) ^ 2 := by ring
  rw [hval] at hfinal
  change Filter.Tendsto _ _ (nhds ((L : ℝ) ^ 2))
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεp : 0 < ε := hε
  have hpos : 0 < 1 + coneWarp m (Real.pi / 4 - ε) / (2 * ε) := by
    have : 0 ≤ coneWarp m (Real.pi / 4 - ε) / (2 * ε) :=
      div_nonneg (Real.sqrt_nonneg _) (by linarith)
    linarith
  set y := coneWarp m (Real.pi / 4 - ε) / (2 * ε)
  change 6 / (1 + y) * ((1 - y ^ 2) / ε ^ 2) = 6 * (1 - y) / ε ^ 2
  rw [show 1 - y ^ 2 = (1 + y) * (1 - y) by ring]
  field_simp [ne_of_gt hpos, ne_of_gt hεp]

/-- **All-Depth Scalar-Point Cone Sectional Curvature Formula & `c = 1` Witness Table**:
At `P = c I₂` (`c > 0`, `r = √2 c^{1/L}` so `(r / √2)^L = c`),
`K_L(c I₂) = (L² - 1) / (L r²) = (L² - 1) / (2 L c^{2/L})`:
- `L = 1 → 0`, `L = 2 → 3/4`, `L = 3 → 4/3`, `L = 4 → 15/8`, `L = 6 → 35/12` at `c = 1`! -/
theorem scalar_cone_curv_formula_and_table {m : ℕ} {c : ℝ} (hc : 0 < c) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    let r : ℝ := Real.sqrt 2 * c ^ ((1 : ℝ) / L)
    (r / Real.sqrt 2) ^ (m + 1) = c ∧
    (L ^ 2 - 1) / (L * r ^ 2) = (L ^ 2 - 1) / (2 * L * c ^ ((2 : ℝ) / L)) ∧
    Filter.Tendsto
      (fun ε : ℝ => (6 * (1 - coneWarp m (Real.pi / 4 - ε) / (2 * ε)) / ε ^ 2 - 1) / (L * r ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((L ^ 2 - 1) / (2 * L * c ^ ((2 : ℝ) / L)))) := by
  intro L r
  have hL_pos : 0 < L := by positivity
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow : (r / Real.sqrt 2) ^ (m + 1) = c := by
    dsimp only [r]
    rw [mul_div_cancel_left₀ _ hs0, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc),
      show (1 : ℝ) / L * ((m + 1 : ℕ) : ℝ) = 1 by dsimp only [L]; field_simp [ne_of_gt hL_pos],
      Real.rpow_one]
  have hr2 : r ^ 2 = 2 * c ^ ((2 : ℝ) / L) := by
    dsimp only [r]
    rw [mul_pow, hs2, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc),
      show (1 : ℝ) / L * ((2 : ℕ) : ℝ) = 2 / L by push_cast; ring]
  have heq : (L ^ 2 - 1) / (L * r ^ 2) = (L ^ 2 - 1) / (2 * L * c ^ ((2 : ℝ) / L)) := by
    rw [hr2]; ring
  refine ⟨hpow, heq, ?_⟩
  rw [← heq]
  exact ((coneWarp_scalar_limit m).sub_const 1).div_const (L * r ^ 2)

/-- Exact `c = 1` scalar curvature witness table (`L = 1, 2, 3, 4, 6`):
`0, 3/4, 4/3, 15/8, 35/12` (strictly increasing, and `L = 2` matches `3 / (2 Tr I₂) = 3/4`)! -/
theorem scalar_cone_curv_c1_table :
    let K := fun L : ℝ => (L ^ 2 - 1) / (2 * L)
    K 1 = 0 ∧ K 2 = 3 / 4 ∧ K 3 = 4 / 3 ∧ K 4 = 15 / 8 ∧ K 6 = 35 / 12 ∧
    K 1 < K 2 ∧ K 2 < K 3 ∧ K 3 < K 4 ∧ K 4 < K 6 := by
  intro K; norm_num [K]

end TheoryLab.NNSubRiemannian
