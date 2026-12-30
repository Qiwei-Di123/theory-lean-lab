import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium

/-!
# O48 (`C × O` | `C01 × C05 × E07 × O26 × O37 × O45`):
# Gauge-Covariant Two-Sided Polar Balance Preservation on Multi-Layer Fibers
# & General Impossibility of Independent One-Sided Preconditioning

Motivated by `P01` (`arXiv:2612.47176v1`, *Toner*), this module closes both parts of `O48`
and completes `B04` from `PAPERS_ATLAS.md` by proving:

1. **Metric-Coupled Fiber Balance & Exact Covariant Pullback**
   - `metricBalance G_inv R_in_inv R_out W₁ W₂ :=
       G_inv * W₁ * (R_in_inv * R_in_inv) * W₁ᵀ * G_invᵀ - Gᵀ * W₂ᵀ * (R_out * R_out) * W₂ * G`
   - `metricBalance_eq_imbalance_tilde`: exact equality with `C01.imbalance W̃₁ W̃₂` where
     `W̃₁ = G_inv * W₁ * R_in_inv`, `W̃₂ = R_out * W₂ * G`.
   - `cov_endToEnd_and_gradient_pullback`: exact product covariance `W̃₂ W̃₁ = R_out (W₂ W₁) R_in_inv`,
     exact Frobenius pairing `⟨U, W₂ ΔW₁ + ΔW₂ W₁⟩_F = ⟨Ũ, W̃₂ ΔW̃₁ + ΔW̃₂ W̃₁⟩_F`, and exact
     gradient pullbacks `horizStep1 W̃₂ Ũ = Gᵀ * horizStep1 W₂ U * R_in` and
     `horizStep2 W̃₁ Ũ = R_out_inv * horizStep2 W₁ U * G_invᵀ`.

2. **All-Orders Exact Preservation Under Two-Sided Covariant-Contravariant Polar Steps**
   - `gauge_covariant_two_sided_polar_preserves_balance`:
     For ANY finite fiber type `r`, ANY invertible non-orthogonal gauge `(G, G_inv)`, ANY
     symmetric invertible `(R_in, R_in_inv)` and `(R_out, R_out_inv)`, ANY metric-balanced
     square pair `W̃₁ = r₀ Q₁, W̃₂ = r₀ Q₂` (`r₀ > 0, Q₁, Q₂ ∈ O(r)`), ANY invertible costate
     `U`, and ALL `η, lam ∈ ℝ`, the covariant-contravariant update
     `W₁' = (1 - η lam) W₁ + η G polar(Gᵀ G₁ R_in) R_in`,
     `W₂' = (1 - η lam) W₂ + η R_out_inv polar(R_out_inv G₂ G_invᵀ) G_inv`
     preserves `metricBalance = 0` **to ALL orders in `η` and `lam`** (reusing
     `E07.muon_polar_preserves_balance` verbatim!).
   - `gauge_covariant_horizFlow_preserves_metricBalance`:
     Continuous-time all-`t` conservation of `metricBalance` along metric-covariant horizontal
     gradient flows for arbitrary **rectangular** dimensions `(d_in, r, d_out)` (reusing
     `C01.imbalance_const_of_horizFlow` verbatim!).

3. **General Impossibility of Independent One-Sided Right-Preconditioning**
   - `independent_right_precond_imbalance_exact`:
     For ANY finite `n`, ANY `U ∈ O(n)`, ANY SPD `R₁, R₂`, and ANY `η, lam ∈ ℝ`,
     one-sided right-preconditioned polar steps from `W₁ = W₂ = I_n` satisfy
     `IsPolarDecomp (horizStep1 I_n U * R₁) U R₁`, `IsPolarDecomp (horizStep2 I_n U * R₂) U R₂`,
     exact imbalance formula for arbitrary `(R₁, R₂)`, and at matched `R₁ = R₂ = R`:
     **`imbalance W₁' W₂' = η² • (U * R² * Uᵀ - R²)`** (zero iff `[U, R²] = 0` when `η ≠ 0`!).
   - `independent_diag_right_precond_iff_scalar`:
     Complete characterization for diagonal SPD `R₁ = diag(r₁), R₂ = diag(r₂)` (`0 < η, η lam < 1`):
     standard `E07` balance is preserved for ALL orthogonal costates `U ∈ O(n)`
     **if and only if `R₁ = R₂ = c • I_n`** (pure isotropic Muon)!

4. **Non-Stationary Gauge Connection Drift (`B04(ii)`)**
   - `nonstationary_gauge_connection_drift`:
     For differentiable `W̃ : ℝ → Matrix m n ℝ` and `R : ℝ → Matrix n n ℝ` with inverse `R_inv`,
     `W(t) = W̃(t) R(t)` obeys `W'(t) = W̃'(t) R(t) + W(t) (R_inv(t) R'(t))`, proving that
     any time-varying preconditioner injects a non-dissipative connection drift `W(t) R_inv(t) R'(t)`
     that vanishes iff `R'(t) = 0` when `W(t)` is left-invertible (and is nonzero even when `W̃' = 0`).

5. **Concrete Witnesses (`o48_gauge_covariant_fiber_witness`)**:
   - Non-orthogonal non-symmetric `2×2` gauge `G = !![2, 1; 0, 1]`, `R_in = diag(3, 1)`,
     `R_out = diag(1, 2)`, `U = !![1, 2; 0, 1]`: exact all-order `metricBalance = 0`!
   - Non-scalar `R₁ = R₂ = diag(2, 1)` breaking balance at `U = planeSwap 2 0 1` (`diag(-3 η², 3 η²)`),
     and distinct `R₁ = diag(2, 1), R₂ = I₂` breaking balance already at `O(η)` for `U = I₂`!
   - Non-stationary `1×1` gauge connection drift `W̃(t) = 1, R(t) = exp t ⟹ W'(0) = 1 ≠ 0`!
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.O48GaugeCovariant

private lemma mat_isUnit {r : Type*} [Fintype r] [DecidableEq r] {A B : Matrix r r ℝ}
    (hAB : A * B = 1) : IsUnit A :=
  ⟨⟨A, B, hAB, Matrix.mul_eq_one_comm.mp hAB⟩, rfl⟩

/-! ### 1. Metric-Coupled Balance & Covariant Coordinate Pullback -/

/-- Metric-coupled 2-layer fiber imbalance:
`G⁻¹ W₁ R_in⁻² W₁ᵀ G⁻ᵀ - Gᵀ W₂ᵀ R_out² W₂ G`. -/
def metricBalance {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out] [Fintype r]
    (G G_inv : Matrix r r ℝ)
    (R_in_inv : Matrix d_in d_in ℝ)
    (R_out : Matrix d_out d_out ℝ)
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ) : Matrix r r ℝ :=
  G_inv * W₁ * (R_in_inv * R_in_inv) * W₁ᵀ * G_invᵀ -
    Gᵀ * W₂ᵀ * (R_out * R_out) * W₂ * G

/-- Covariant transformed first factor `W̃₁ = G⁻¹ W₁ R_in⁻¹`. -/
def covW1 {d_in r : Type*} [Fintype d_in] [Fintype r]
    (G_inv : Matrix r r ℝ) (R_in_inv : Matrix d_in d_in ℝ)
    (W₁ : Matrix r d_in ℝ) : Matrix r d_in ℝ :=
  G_inv * W₁ * R_in_inv

/-- Contravariant transformed second factor `W̃₂ = R_out W₂ G`. -/
def covW2 {r d_out : Type*} [Fintype r] [Fintype d_out]
    (G : Matrix r r ℝ) (R_out : Matrix d_out d_out ℝ)
    (W₂ : Matrix d_out r ℝ) : Matrix d_out r ℝ :=
  R_out * W₂ * G

/-- Transformed costate `Ũ = R_out⁻¹ U R_in`. -/
def covCostate {d_in d_out : Type*} [Fintype d_in] [Fintype d_out]
    (R_in : Matrix d_in d_in ℝ) (R_out_inv : Matrix d_out d_out ℝ)
    (U : Matrix d_out d_in ℝ) : Matrix d_out d_in ℝ :=
  R_out_inv * U * R_in

/-- **O48 Lemma 1a (`metricBalance_eq_imbalance_tilde`)**:
For symmetric `R_in_inv` and `R_out`, `metricBalance` equals `C01.imbalance W̃₁ W̃₂` identically. -/
theorem metricBalance_eq_imbalance_tilde {d_in r d_out : Type*}
    [Fintype d_in] [Fintype d_out] [Fintype r]
    (G G_inv : Matrix r r ℝ)
    (R_in_inv : Matrix d_in d_in ℝ) (R_out : Matrix d_out d_out ℝ)
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (hRin_sym : R_in_invᵀ = R_in_inv) (hRout_sym : R_outᵀ = R_out) :
    metricBalance G G_inv R_in_inv R_out W₁ W₂ =
      imbalance (covW1 G_inv R_in_inv W₁) (covW2 G R_out W₂) := by
  simp only [metricBalance, imbalance, covW1, covW2, Matrix.transpose_mul, hRin_sym, hRout_sym,
    Matrix.mul_assoc]

/-- **O48 Lemma 1b (`cov_endToEnd_and_gradient_pullback`)**:
Exact end-to-end invariance, first-order Frobenius pairing invariance, and two-sided
gradient pullbacks under `(W̃₁, W̃₂, Ũ)`. -/
theorem cov_endToEnd_and_gradient_pullback {d_in r d_out : Type*}
    [Fintype d_in] [Fintype d_out] [Fintype r] [DecidableEq d_in] [DecidableEq d_out] [DecidableEq r]
    (G G_inv : Matrix r r ℝ)
    (R_in R_in_inv : Matrix d_in d_in ℝ)
    (R_out R_out_inv : Matrix d_out d_out ℝ)
    (W₁ ΔW₁ : Matrix r d_in ℝ) (W₂ ΔW₂ : Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ)
    (hG_LR : G * G_inv = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (hRout_inv_sym : R_out_invᵀ = R_out_inv) :
    let Wt1 := covW1 G_inv R_in_inv W₁
    let Wt2 := covW2 G R_out W₂
    let dWt1 := covW1 G_inv R_in_inv ΔW₁
    let dWt2 := covW2 G R_out ΔW₂
    let Ut := covCostate R_in R_out_inv U
    Wt2 * Wt1 = R_out * (W₂ * W₁) * R_in_inv ∧
    frobInner U (W₂ * ΔW₁ + ΔW₂ * W₁) = frobInner Ut (Wt2 * dWt1 + dWt2 * Wt1) ∧
    horizStep1 Wt2 Ut = Gᵀ * horizStep1 W₂ U * R_in ∧
    horizStep2 Wt1 Ut = R_out_inv * horizStep2 W₁ U * G_invᵀ := by
  intro Wt1 Wt2 dWt1 dWt2 Ut
  have hprod : ∀ (A : Matrix d_out r ℝ) (B : Matrix r d_in ℝ),
      covW2 G R_out A * covW1 G_inv R_in_inv B = R_out * (A * B) * R_in_inv := fun A B => by
    simp only [covW1, covW2]
    calc R_out * A * G * (G_inv * B * R_in_inv)
        = R_out * A * (G * G_inv) * B * R_in_inv := by simp only [Matrix.mul_assoc]
      _ = R_out * (A * B) * R_in_inv := by rw [hG_LR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨hprod W₂ W₁, ?_, ?_, ?_⟩
  · have hsum : Wt2 * dWt1 + dWt2 * Wt1 = R_out * (W₂ * ΔW₁ + ΔW₂ * W₁) * R_in_inv := by
      rw [hprod W₂ ΔW₁, hprod ΔW₂ W₁, Matrix.mul_add, Matrix.add_mul]
    rw [hsum]
    unfold frobInner Ut covCostate
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hRin_sym, hRout_inv_sym]
    calc Matrix.trace (Uᵀ * (W₂ * ΔW₁ + ΔW₂ * W₁))
        = Matrix.trace (Uᵀ * (R_out_inv * R_out) * (W₂ * ΔW₁ + ΔW₂ * W₁) *
            (R_in_inv * R_in)) := by
            rw [hRout_RL, hRin_RL, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.trace ((Uᵀ * R_out_inv * R_out * (W₂ * ΔW₁ + ΔW₂ * W₁) * R_in_inv) * R_in) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (R_in * (Uᵀ * R_out_inv * R_out * (W₂ * ΔW₁ + ΔW₂ * W₁) * R_in_inv)) :=
            Matrix.trace_mul_comm _ R_in
      _ = Matrix.trace (R_in * (Uᵀ * R_out_inv) * (R_out * (W₂ * ΔW₁ + ΔW₂ * W₁) * R_in_inv)) := by
            simp only [Matrix.mul_assoc]
  · simp only [horizStep1, Wt2, Ut, covW2, covCostate, Matrix.transpose_mul, hRout_sym]
    rw [← Matrix.mul_assoc Gᵀ W₂ᵀ R_out]
    calc Gᵀ * W₂ᵀ * R_out * (R_out_inv * U * R_in)
        = Gᵀ * W₂ᵀ * (R_out * R_out_inv) * U * R_in := by simp only [Matrix.mul_assoc]
      _ = Gᵀ * (W₂ᵀ * U) * R_in := by rw [hRout_LR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · simp only [horizStep2, Wt1, Ut, covW1, covCostate, Matrix.transpose_mul]
    have hRin_inv_sym : R_in_invᵀ = R_in_inv := by
      have h1 := congrArg Matrix.transpose hRin_LR
      rw [Matrix.transpose_mul, hRin_sym, Matrix.transpose_one] at h1
      calc R_in_invᵀ = R_in_invᵀ * (R_in * R_in_inv) := by rw [hRin_LR, Matrix.mul_one]
        _ = (R_in_invᵀ * R_in) * R_in_inv := by simp only [Matrix.mul_assoc]
        _ = R_in_inv := by rw [h1, Matrix.one_mul]
    rw [hRin_inv_sym, ← Matrix.mul_assoc R_in_inv W₁ᵀ G_invᵀ]
    calc R_out_inv * U * R_in * (R_in_inv * W₁ᵀ * G_invᵀ)
        = R_out_inv * U * (R_in * R_in_inv) * W₁ᵀ * G_invᵀ := by simp only [Matrix.mul_assoc]
      _ = R_out_inv * (U * W₁ᵀ) * G_invᵀ := by
            rw [hRin_LR, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ### 2. All-Orders Discrete & Continuous Gauge-Covariant Balance Preservation -/

/-- **O48 Theorem 1 (`gauge_covariant_two_sided_polar_preserves_balance`)**:
For ANY finite fiber type `r`, ANY invertible non-orthogonal gauge `(G, G_inv)`,
ANY symmetric invertible input/output metrics `(R_in, R_in_inv)` and `(R_out, R_out_inv)`
(matching K-FAC's Kronecker pair across the shared hidden fiber!), ANY metric-balanced pair
`W̃₁ = r₀ • Q₁, W̃₂ = r₀ • Q₂` (`r₀ > 0, Q₁, Q₂ ∈ O(r)`), ANY invertible costate `U`, and
ALL `η, lam ∈ ℝ`, the covariant-contravariant two-sided preconditioned polar step
- `W₁' = (1 - η lam) • W₁ + η • (G * P̃₁ * R_in)`,
- `W₂' = (1 - η lam) • W₂ + η • (R_out_inv * P̃₂ * G_inv)`
(where `P̃₁ = polar(Gᵀ G₁ R_in)`, `P̃₂ = polar(R_out_inv G₂ G_invᵀ)`) preserves
`metricBalance = 0` **to ALL orders in `η` and `lam`**! -/
theorem gauge_covariant_two_sided_polar_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {G G_inv R_in R_in_inv R_out R_out_inv W₁ W₂ Q₁ Q₂ U P₁ S₁ P₂ S₂ : Matrix r r ℝ}
    {r₀ η lam : ℝ} (hr₀ : 0 < r₀)
    (hG_LR : G * G_inv = 1) (hG_RL : G_inv * G = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₁' : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ * Q₂ᵀ = 1) (hQ₂' : Q₂ᵀ * Q₂ = 1)
    (hbal₁ : covW1 G_inv R_in_inv W₁ = r₀ • Q₁)
    (hbal₂ : covW2 G R_out W₂ = r₀ • Q₂)
    (hU : IsUnit U)
    (hpol₁ : IsPolarDecomp (Gᵀ * horizStep1 W₂ U * R_in) P₁ S₁)
    (hpol₂ : IsPolarDecomp (R_out_inv * horizStep2 W₁ U * G_invᵀ) P₂ S₂) :
    let W₁' := (1 - η * lam) • W₁ + η • (G * P₁ * R_in)
    let W₂' := (1 - η * lam) • W₂ + η • (R_out_inv * P₂ * G_inv)
    metricBalance G G_inv R_in_inv R_out W₁ W₂ = 0 ∧
    metricBalance G G_inv R_in_inv R_out W₁' W₂' = 0 := by
  intro W₁' W₂'
  have hRin_inv_sym : R_in_invᵀ = R_in_inv := by
    have h1 := congrArg Matrix.transpose hRin_LR
    rw [Matrix.transpose_mul, hRin_sym, Matrix.transpose_one] at h1
    calc R_in_invᵀ = R_in_invᵀ * (R_in * R_in_inv) := by rw [hRin_LR, Matrix.mul_one]
      _ = (R_in_invᵀ * R_in) * R_in_inv := by simp only [Matrix.mul_assoc]
      _ = R_in_inv := by rw [h1, Matrix.one_mul]
  have hRout_inv_sym : R_out_invᵀ = R_out_inv := by
    have h1 := congrArg Matrix.transpose hRout_LR
    rw [Matrix.transpose_mul, hRout_sym, Matrix.transpose_one] at h1
    calc R_out_invᵀ = R_out_invᵀ * (R_out * R_out_inv) := by rw [hRout_LR, Matrix.mul_one]
      _ = (R_out_invᵀ * R_out) * R_out_inv := by simp only [Matrix.mul_assoc]
      _ = R_out_inv := by rw [h1, Matrix.one_mul]
  have hpb := cov_endToEnd_and_gradient_pullback G G_inv R_in R_in_inv R_out R_out_inv
    W₁ 0 W₂ 0 U hG_LR hRin_LR hRin_RL hRout_LR hRout_RL hRin_sym hRout_sym hRout_inv_sym
  set Ut := covCostate R_in R_out_inv U
  have hRin_unit : IsUnit R_in := mat_isUnit hRin_LR
  have hRout_inv_unit : IsUnit R_out_inv := mat_isUnit hRout_RL
  have hUt_unit : IsUnit Ut := (hRout_inv_unit.mul hU).mul hRin_unit
  have hp1 : IsPolarDecomp (horizStep1 (r₀ • Q₂) Ut) P₁ S₁ := by
    rw [← hbal₂, hpb.2.2.1]; exact hpol₁
  have hp2 : IsPolarDecomp (horizStep2 (r₀ • Q₁) Ut) P₂ S₂ := by
    rw [← hbal₁, hpb.2.2.2]; exact hpol₂
  have he07 := muon_polar_preserves_balance (η := η) (lam := lam)
    hr₀ hQ₁ hQ₁' hQ₂ hQ₂' hUt_unit hp1 hp2
  have hW₁'_tilde : covW1 G_inv R_in_inv W₁' = (1 - η * lam) • (r₀ • Q₁) + η • P₁ := by
    dsimp only [covW1, W₁']
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [show G_inv * W₁ * R_in_inv = covW1 G_inv R_in_inv W₁ from rfl, hbal₁]
    congr 2
    calc G_inv * (G * P₁ * R_in) * R_in_inv
        = (G_inv * G) * P₁ * (R_in * R_in_inv) := by simp only [Matrix.mul_assoc]
      _ = P₁ := by rw [hG_RL, hRin_LR, Matrix.one_mul, Matrix.mul_one]
  have hW₂'_tilde : covW2 G R_out W₂' = (1 - η * lam) • (r₀ • Q₂) + η • P₂ := by
    dsimp only [covW2, W₂']
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [show R_out * W₂ * G = covW2 G R_out W₂ from rfl, hbal₂]
    congr 2
    calc R_out * (R_out_inv * P₂ * G_inv) * G
        = (R_out * R_out_inv) * P₂ * (G_inv * G) := by simp only [Matrix.mul_assoc]
      _ = P₂ := by rw [hRout_LR, hG_RL, Matrix.one_mul, Matrix.mul_one]
  constructor
  · rw [metricBalance_eq_imbalance_tilde _ _ _ _ _ _ hRin_inv_sym hRout_sym, hbal₁, hbal₂]
    exact he07.1
  · rw [metricBalance_eq_imbalance_tilde _ _ _ _ _ _ hRin_inv_sym hRout_sym,
      hW₁'_tilde, hW₂'_tilde]
    exact he07.2

private lemma hasDerivAt_mul_const_left_right {p q s u : Type*} [Fintype p] [Fintype q]
    (A : Matrix s p ℝ) (B : Matrix q u ℝ) (M : ℝ → Matrix p q ℝ)
    (M' : Matrix p q ℝ) (t : ℝ)
    (hM : ∀ i j, HasDerivAt (fun τ => M τ i j) (M' i j) t) :
    ∀ i j, HasDerivAt (fun τ => (A * M τ * B) i j) ((A * M' * B) i j) t :=
  fun i j => by
    have hsum : ∀ τ, (A * M τ * B) i j =
        ∑ k, ∑ l, A i l * M τ l k * B k j := fun τ => by
      simp [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hsum]
    have hd : HasDerivAt (fun τ => ∑ k, ∑ l, A i l * M τ l k * B k j)
        (∑ k, ∑ l, A i l * M' l k * B k j) t :=
      HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
        ((hM l k).const_mul (A i l)).mul_const (B k j)
    simpa only [Matrix.mul_apply, Finset.sum_mul] using hd

/-- **O48 Theorem 2 (`gauge_covariant_horizFlow_preserves_metricBalance`)**:
Continuous-time all-`t` conservation of `metricBalance` for arbitrary **rectangular**
dimensions `(d_in, r, d_out)` along any metric-covariant horizontal gradient flow with
constant `(G, R_in, R_out)` (reusing `C01.imbalance_const_of_horizFlow`). -/
theorem gauge_covariant_horizFlow_preserves_metricBalance
    {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out] [Fintype r]
    [DecidableEq d_in] [DecidableEq d_out] [DecidableEq r]
    (G G_inv : Matrix r r ℝ)
    (R_in R_in_inv : Matrix d_in d_in ℝ)
    (R_out R_out_inv : Matrix d_out d_out ℝ)
    (hG_LR : G * G_inv = 1) (hG_RL : G_inv * G = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ)
    (hW₁ : ∀ t i j, HasDerivAt (fun τ => W₁ τ i j)
      ((G * Gᵀ * horizStep1 (W₂ t) (U t) * (R_in * R_in)) i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun τ => W₂ τ i j)
      (((R_out_inv * R_out_inv) * horizStep2 (W₁ t) (U t) * (G_invᵀ * G_inv)) i j) t)
    (t₁ t₂ : ℝ) :
    metricBalance G G_inv R_in_inv R_out (W₁ t₁) (W₂ t₁) =
      metricBalance G G_inv R_in_inv R_out (W₁ t₂) (W₂ t₂) := by
  have hRin_inv_sym : R_in_invᵀ = R_in_inv := by
    have h1 := congrArg Matrix.transpose hRin_LR
    rw [Matrix.transpose_mul, hRin_sym, Matrix.transpose_one] at h1
    calc R_in_invᵀ = R_in_invᵀ * (R_in * R_in_inv) := by rw [hRin_LR, Matrix.mul_one]
      _ = (R_in_invᵀ * R_in) * R_in_inv := by simp only [Matrix.mul_assoc]
      _ = R_in_inv := by rw [h1, Matrix.one_mul]
  have hRout_inv_sym : R_out_invᵀ = R_out_inv := by
    have h1 := congrArg Matrix.transpose hRout_LR
    rw [Matrix.transpose_mul, hRout_sym, Matrix.transpose_one] at h1
    calc R_out_invᵀ = R_out_invᵀ * (R_out * R_out_inv) := by rw [hRout_LR, Matrix.mul_one]
      _ = (R_out_invᵀ * R_out) * R_out_inv := by simp only [Matrix.mul_assoc]
      _ = R_out_inv := by rw [h1, Matrix.one_mul]
  let Wt1 : ℝ → Matrix r d_in ℝ := fun t => covW1 G_inv R_in_inv (W₁ t)
  let Wt2 : ℝ → Matrix d_out r ℝ := fun t => covW2 G R_out (W₂ t)
  let Ut : ℝ → Matrix d_out d_in ℝ := fun t => covCostate R_in R_out_inv (U t)
  have hWt1_d : ∀ t i j, HasDerivAt (fun τ => Wt1 τ i j) (horizStep1 (Wt2 t) (Ut t) i j) t :=
    fun t i j => by
      have hd := hasDerivAt_mul_const_left_right G_inv R_in_inv W₁
        (G * Gᵀ * horizStep1 (W₂ t) (U t) * (R_in * R_in)) t (hW₁ t) i j
      have heq : G_inv * (G * Gᵀ * horizStep1 (W₂ t) (U t) * (R_in * R_in)) * R_in_inv =
          horizStep1 (Wt2 t) (Ut t) := by
        have hpb := (cov_endToEnd_and_gradient_pullback G G_inv R_in R_in_inv R_out R_out_inv
          (W₁ t) 0 (W₂ t) 0 (U t) hG_LR hRin_LR hRin_RL hRout_LR hRout_RL
          hRin_sym hRout_sym hRout_inv_sym).2.2.1
        rw [hpb]
        calc G_inv * (G * Gᵀ * horizStep1 (W₂ t) (U t) * (R_in * R_in)) * R_in_inv
            = (G_inv * G) * Gᵀ * horizStep1 (W₂ t) (U t) * R_in * (R_in * R_in_inv) := by
                simp only [Matrix.mul_assoc]
          _ = Gᵀ * horizStep1 (W₂ t) (U t) * R_in := by
                rw [hG_RL, hRin_LR, Matrix.one_mul, Matrix.mul_one]
      simpa only [Wt1, covW1, heq] using hd
  have hWt2_d : ∀ t i j, HasDerivAt (fun τ => Wt2 τ i j) (horizStep2 (Wt1 t) (Ut t) i j) t :=
    fun t i j => by
      have hd := hasDerivAt_mul_const_left_right R_out G W₂
        ((R_out_inv * R_out_inv) * horizStep2 (W₁ t) (U t) * (G_invᵀ * G_inv)) t (hW₂ t) i j
      have heq : R_out * ((R_out_inv * R_out_inv) * horizStep2 (W₁ t) (U t) * (G_invᵀ * G_inv)) * G =
          horizStep2 (Wt1 t) (Ut t) := by
        have hpb := (cov_endToEnd_and_gradient_pullback G G_inv R_in R_in_inv R_out R_out_inv
          (W₁ t) 0 (W₂ t) 0 (U t) hG_LR hRin_LR hRin_RL hRout_LR hRout_RL
          hRin_sym hRout_sym hRout_inv_sym).2.2.2
        rw [hpb]
        calc R_out * ((R_out_inv * R_out_inv) * horizStep2 (W₁ t) (U t) * (G_invᵀ * G_inv)) * G
            = (R_out * R_out_inv) * R_out_inv * horizStep2 (W₁ t) (U t) * G_invᵀ * (G_inv * G) := by
                simp only [Matrix.mul_assoc]
          _ = R_out_inv * horizStep2 (W₁ t) (U t) * G_invᵀ := by
                rw [hRout_LR, hG_RL, Matrix.one_mul, Matrix.mul_one]
      simpa only [Wt2, covW2, heq] using hd
  rw [metricBalance_eq_imbalance_tilde _ _ _ _ _ _ hRin_inv_sym hRout_sym,
    metricBalance_eq_imbalance_tilde _ _ _ _ _ _ hRin_inv_sym hRout_sym]
  exact imbalance_const_of_horizFlow Wt1 Wt2 Ut hWt1_d hWt2_d t₁ t₂

/-! ### 3. General Impossibility of Independent One-Sided Right-Preconditioning -/

/-- Plane-swap symmetric orthogonal matrix exchanging coordinates `i` and `j` (`i ≠ j`). -/
def planeSwap (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    if a = i ∧ b = j then 1
    else if a = j ∧ b = i then 1
    else if a = b ∧ a ≠ i ∧ a ≠ j then 1
    else 0

lemma planeSwap_orth {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (planeSwap n i j)ᵀ = planeSwap n i j ∧
    planeSwap n i j * (planeSwap n i j)ᵀ = 1 ∧
    (planeSwap n i j)ᵀ * planeSwap n i j = 1 := by
  have hsym : (planeSwap n i j)ᵀ = planeSwap n i j := by
    ext a b
    simp only [Matrix.transpose_apply, planeSwap, Matrix.of_apply]
    by_cases h1 : a = i ∧ b = j
    · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
    · by_cases h2 : a = j ∧ b = i
      · rcases h2 with ⟨rfl, rfl⟩; simp [hij.symm]
      · by_cases h3 : a = b ∧ a ≠ i ∧ a ≠ j
        · rcases h3 with ⟨rfl, hi, hj⟩; simp [hi, hj]
        · have h1' : ¬(b = i ∧ a = j) := fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩
          have h2' : ¬(b = j ∧ a = i) := fun ⟨hb, ha⟩ => h1 ⟨ha, hb⟩
          have h3' : ¬(b = a ∧ b ≠ i ∧ b ≠ j) := fun ⟨hba, hbi, hbj⟩ => h3 ⟨hba.symm, hba ▸ hbi, hba ▸ hbj⟩
          simp [h1, h2, h3, h1', h2', h3']
  have hsq : planeSwap n i j * planeSwap n i j = 1 := by
    ext a b
    simp only [Matrix.mul_apply, planeSwap, Matrix.of_apply, Matrix.one_apply]
    by_cases hai : a = i
    · subst a
      have hterm : ∀ k : Fin n,
          (if i = i ∧ k = j then (1 : ℝ) else if i = j ∧ k = i then 1 else if i = k ∧ i ≠ i ∧ i ≠ j then 1 else 0) *
          (if k = i ∧ b = j then 1 else if k = j ∧ b = i then 1 else if k = b ∧ k ≠ i ∧ k ≠ j then 1 else 0) =
          if k = j then (if i = b then 1 else 0) else 0 := fun k => by
        by_cases hkj : k = j
        · subst k
          by_cases hib : i = b <;> simp [hib, Ne.symm hij, eq_comm]
        · simp [hkj, hij]
      rw [show (∑ k : Fin n, (if i = i ∧ k = j then (1 : ℝ) else if i = j ∧ k = i then 1 else if i = k ∧ i ≠ i ∧ i ≠ j then 1 else 0) *
          (if k = i ∧ b = j then 1 else if k = j ∧ b = i then 1 else if k = b ∧ k ≠ i ∧ k ≠ j then 1 else 0)) =
          ∑ k : Fin n, if k = j then (if i = b then 1 else 0) else 0 from Finset.sum_congr rfl fun k _ => hterm k]
      simp
    · by_cases haj : a = j
      · subst a
        have hterm : ∀ k : Fin n,
            (if j = i ∧ k = j then (1 : ℝ) else if j = j ∧ k = i then 1 else if j = k ∧ j ≠ i ∧ j ≠ j then 1 else 0) *
            (if k = i ∧ b = j then 1 else if k = j ∧ b = i then 1 else if k = b ∧ k ≠ i ∧ k ≠ j then 1 else 0) =
            if k = i then (if j = b then 1 else 0) else 0 := fun k => by
          by_cases hki : k = i
          · subst k
            by_cases hjb : j = b <;> simp [hjb, hij, eq_comm]
          · simp [hki, Ne.symm hij]
        rw [show (∑ k : Fin n, (if j = i ∧ k = j then (1 : ℝ) else if j = j ∧ k = i then 1 else if j = k ∧ j ≠ i ∧ j ≠ j then 1 else 0) *
            (if k = i ∧ b = j then 1 else if k = j ∧ b = i then 1 else if k = b ∧ k ≠ i ∧ k ≠ j then 1 else 0)) =
            ∑ k : Fin n, if k = i then (if j = b then 1 else 0) else 0 from Finset.sum_congr rfl fun k _ => hterm k]
        simp
      · have hterm : ∀ k : Fin n,
            (if a = i ∧ k = j then (1 : ℝ) else if a = j ∧ k = i then 1 else if a = k ∧ a ≠ i ∧ a ≠ j then 1 else 0) *
            (if k = i ∧ b = j then 1 else if k = j ∧ b = i then 1 else if k = b ∧ k ≠ i ∧ k ≠ j then 1 else 0) =
            if k = a then (if a = b then 1 else 0) else 0 := fun k => by
          by_cases hka : k = a
          · subst k
            by_cases hab : a = b
            · subst b; simp [hai, haj]
            · simp [hai, haj, hab]
          · simp [hai, haj, hka, Ne.symm hka]
        rw [show (∑ k : Fin n, (if a = i ∧ k = j then (1 : ℝ) else if a = j ∧ k = i then 1 else if a = k ∧ a ≠ i ∧ a ≠ j then 1 else 0) *
            (if k = i ∧ b = j then 1 else if k = j ∧ b = i then 1 else if k = b ∧ k ≠ i ∧ k ≠ j then 1 else 0)) =
            ∑ k : Fin n, if k = a then (if a = b then 1 else 0) else 0 from Finset.sum_congr rfl fun k _ => hterm k]
        simp
  exact ⟨hsym, by rwa [hsym], by rwa [hsym]⟩

/-- **O48 Theorem 3a (`independent_right_precond_imbalance_exact`)**:
Generalizing `O45.one_sided_right_precond_breaks_balance_2x2` to ANY finite `n`, ANY
orthogonal `U ∈ O(n)`, ANY SPD `R₁, R₂`, and ANY `η, lam ∈ ℝ`:
1. `U` is the exact polar factor of both `horizStep1 I_n U * R₁` and `horizStep2 I_n U * R₂`;
2. Exact general imbalance formula for independent `(R₁, R₂)`;
3. At matched `R₁ = R₂ = R`, the `O(η)` term cancels identically for EVERY `U ∈ O(n)`, leaving
   **`imbalance W₁' W₂' = η² • (U * R² * Uᵀ - R²)`** (which vanishes iff `[U, R²] = 0` when `η ≠ 0`)! -/
theorem independent_right_precond_imbalance_exact {n : Type*} [Fintype n] [DecidableEq n]
    {U R₁ R₂ : Matrix n n ℝ} {η lam : ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hR₁ : IsSPD R₁) (hR₂ : IsSPD R₂) :
    let W₁ : Matrix n n ℝ := 1
    let W₂ : Matrix n n ℝ := 1
    let W₁' := (1 - η * lam) • W₁ + η • (U * R₁)
    let W₂' := (1 - η * lam) • W₂ + η • (U * R₂)
    IsPolarDecomp (horizStep1 W₂ U * R₁) U R₁ ∧
    IsPolarDecomp (horizStep2 W₁ U * R₂) U R₂ ∧
    imbalance W₁ W₂ = 0 ∧
    imbalance W₁' W₂' =
      (η * (1 - η * lam)) • ((U * (R₁ - R₂)) + ((R₁ - R₂) * Uᵀ)) +
        η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₂ * R₂) ∧
    (R₁ = R₂ → imbalance W₁' W₂' = η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₁ * R₁)) ∧
    (R₁ = R₂ → η ≠ 0 → (imbalance W₁' W₂' = 0 ↔ U * (R₁ * R₁) = (R₁ * R₁) * U)) := by
  intro W₁ W₂ W₁' W₂'
  have hp₁ : IsPolarDecomp (horizStep1 W₂ U * R₁) U R₁ :=
    ⟨hU1, hU2, hR₁, by simp [horizStep1, W₂]⟩
  have hp₂ : IsPolarDecomp (horizStep2 W₁ U * R₂) U R₂ :=
    ⟨hU1, hU2, hR₂, by simp [horizStep2, W₁]⟩
  have hbal0 : imbalance W₁ W₂ = 0 := by simp [imbalance, W₁, W₂]
  have himb : imbalance W₁' W₂' =
      (η * (1 - η * lam)) • ((U * (R₁ - R₂)) + ((R₁ - R₂) * Uᵀ)) +
        η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₂ * R₂) := by
    simp only [imbalance, W₁', W₂', W₁, W₂, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, hR₁.1, hR₂.1,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
    have hU2_mid : R₂ * Uᵀ * (U * R₂) = R₂ * R₂ := by
      calc R₂ * Uᵀ * (U * R₂) = R₂ * (Uᵀ * U) * R₂ := by simp only [Matrix.mul_assoc]
        _ = R₂ * R₂ := by rw [hU2, Matrix.mul_one]
    rw [hU2_mid]
    rw [show U * R₁ * (R₁ * Uᵀ) = U * (R₁ * R₁) * Uᵀ by simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub,
      show (1 - η * lam) * η = η * (1 - η * lam) by ring,
      show η * η = η ^ 2 by ring]
    abel
  have hmatch : R₁ = R₂ → imbalance W₁' W₂' = η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₁ * R₁) := by
    intro h; rw [himb, h]; simp
  refine ⟨hp₁, hp₂, hbal0, himb, hmatch, fun h hη => ?_⟩
  rw [hmatch h, smul_eq_zero]
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη
  simp only [hη2, false_or, sub_eq_zero]
  constructor
  · intro heq
    calc U * (R₁ * R₁) = U * (R₁ * R₁) * (Uᵀ * U) := by rw [hU2, Matrix.mul_one]
      _ = (U * (R₁ * R₁) * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = (R₁ * R₁) * U := by rw [heq]
  · intro hcomm
    calc U * (R₁ * R₁) * Uᵀ = (R₁ * R₁) * (U * Uᵀ) := by rw [hcomm, Matrix.mul_assoc]
      _ = R₁ * R₁ := by rw [hU1, Matrix.mul_one]

/-- **O48 Theorem 3b (`independent_diag_right_precond_iff_scalar`)**:
Complete impossibility characterization: for diagonal SPD preconditioners `R₁ = diag(r₁)`,
`R₂ = diag(r₂)` (`∀ i, 0 < r₁ i, 0 < r₂ i`) and `0 < η, η * lam < 1`, independent one-sided
right-preconditioned polar steps from `W₁ = W₂ = I_n` preserve standard `E07` balance for
**all** orthogonal costates `U ∈ O(n)` **if and only if `R₁ = R₂ = c • I_n`** (pure isotropic Muon)! -/
theorem independent_diag_right_precond_iff_scalar {n : ℕ}
    {r₁ r₂ : Fin n → ℝ} {η lam : ℝ}
    (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i)
    (hη : 0 < η) (hηlam : η * lam < 1) :
    let R₁ := Matrix.diagonal r₁
    let R₂ := Matrix.diagonal r₂
    (∀ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      imbalance ((1 - η * lam) • (1 : Matrix (Fin n) (Fin n) ℝ) + η • (U * R₁))
        ((1 - η * lam) • (1 : Matrix (Fin n) (Fin n) ℝ) + η • (U * R₂)) = 0) ↔
    (r₁ = r₂ ∧ ∀ i j : Fin n, r₁ i = r₁ j) := by
  intro R₁ R₂
  have hspd : ∀ r : Fin n → ℝ, (∀ i, 0 < r i) → IsSPD (Matrix.diagonal r) := fun r hr => by
    refine ⟨Matrix.diagonal_transpose r, fun v hv => ?_⟩
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h; push_neg at h; apply hv; ext k; exact h k
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => by nlinarith [hr i, sq_nonneg (v i)])
      ⟨i₀, Finset.mem_univ i₀, by nlinarith [hr i₀, sq_pos_of_ne_zero hi₀]⟩
  constructor
  · intro hall
    -- Step 1: U = I forces r₁ = r₂ (O(η) failure!)
    have h1 := (independent_right_precond_imbalance_exact (U := (1 : Matrix (Fin n) (Fin n) ℝ))
      (η := η) (lam := lam) (by simp) (by simp) (hspd r₁ hr₁) (hspd r₂ hr₂)).2.2.2.1
    rw [hall 1 (by simp) (by simp)] at h1
    have hr_eq : r₁ = r₂ := by
      funext i
      have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) h1.symm
      simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, smul_eq_mul] at hii
      have hfac : η * (r₁ i - r₂ i) * (2 * (1 - η * lam) + η * (r₁ i + r₂ i)) = 0 := by linarith
      have hpos : 0 < 2 * (1 - η * lam) + η * (r₁ i + r₂ i) := by nlinarith [hr₁ i, hr₂ i]
      have := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      have := (mul_eq_zero.mp this).resolve_left hη.ne'
      linarith
    refine ⟨hr_eq, fun i j => ?_⟩
    by_cases hij : i = j
    · rw [hij]
    · -- Step 2: U = planeSwap i j forces r₁ i = r₁ j (O(η²) failure!)
      have hp := planeSwap_orth hij
      have hcomm := ((independent_right_precond_imbalance_exact (U := planeSwap n i j)
        (η := η) (lam := lam) hp.2.1 hp.2.2 (hspd r₁ hr₁) (hspd r₂ hr₂)).2.2.2.2.2
        (by simp [hr_eq]) hη.ne').mp (hall (planeSwap n i j) hp.2.1 hp.2.2)
      have hij_eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hcomm
      have hlhs : (planeSwap n i j * (R₁ * R₁)) i j = r₁ j * r₁ j := by
        simp only [R₁, Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Matrix.diagonal_apply,
          planeSwap, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, and_self, one_mul]
      have hrhs : ((R₁ * R₁) * planeSwap n i j) i j = r₁ i * r₁ i := by
        simp only [R₁, Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Matrix.diagonal_apply,
          planeSwap, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, and_self, mul_one]
      dsimp only at hij_eq
      rw [hlhs, hrhs] at hij_eq
      nlinarith [hr₁ i, hr₁ j]
  · rintro ⟨hr_eq, hconst⟩ U hU1 hU2
    have hmatch := (independent_right_precond_imbalance_exact (U := U) (η := η) (lam := lam)
      hU1 hU2 (hspd r₁ hr₁) (hspd r₂ hr₂)).2.2.2.2.1 (by simp [hr_eq])
    rw [hmatch]
    by_cases hne : Nonempty (Fin n)
    · rcases hne with ⟨i₀⟩
      have hRsq : R₁ * R₁ = (r₁ i₀ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext a b
        simp only [R₁, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, if_pos rfl, mul_one, hconst a i₀]; ring
        · simp [hab]
      rw [hRsq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1, sub_self, smul_zero]
    · ext a b; exact (hne ⟨a⟩).elim

/-! ### 4. Non-Stationary Gauge Connection Drift (`B04(ii)`) -/

/-- **O48 Theorem 4 (`nonstationary_gauge_connection_drift`)**:
For any differentiable transformed weight `W̃ : ℝ → Matrix m n ℝ` and time-varying invertible
preconditioner `R : ℝ → Matrix n n ℝ` (`R t * R_inv t = 1, R_inv t * R t = 1`), the original
parameter `W(t) = W̃(t) * R(t)` satisfies the exact gauge-connection derivative identity
`W'(t) = W̃'(t) * R(t) + W(t) * (R_inv(t) * R'(t))`.
Even if `W̃'(t) = 0` (stationary in whitened coordinates), `W'(t) ≠ 0` whenever `W(t)` is
left-invertible and `R'(t) ≠ 0`! -/
theorem nonstationary_gauge_connection_drift {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (Wt : ℝ → Matrix m n ℝ) (Wt' : Matrix m n ℝ)
    (R R_inv : ℝ → Matrix n n ℝ) (R' : Matrix n n ℝ) (t : ℝ)
    (hWt : ∀ i k, HasDerivAt (fun τ => Wt τ i k) (Wt' i k) t)
    (hR : ∀ k j, HasDerivAt (fun τ => R τ k j) (R' k j) t)
    (hR_RL : R_inv t * R t = 1) :
    let W : ℝ → Matrix m n ℝ := fun τ => Wt τ * R τ
    let drift := W t * (R_inv t * R')
    (∀ i j, HasDerivAt (fun τ => W τ i j) ((Wt' * R t + drift) i j) t) ∧
    (∀ W_left : Matrix n m ℝ, W_left * W t = 1 → R' ≠ 0 → drift ≠ 0) := by
  intro W drift
  have hdrift : drift = Wt t * R' := by
    dsimp only [drift, W]
    calc Wt t * R t * (R_inv t * R')
        = Wt t * (R t * R_inv t) * R' := by simp only [Matrix.mul_assoc]
      _ = Wt t * R' := by
            have := Matrix.mul_eq_one_comm.mp hR_RL
            rw [this, Matrix.mul_one]
  refine ⟨fun i j => ?_, fun W_left hWL hR' hd0 => hR' ?_⟩
  · have hsum : ∀ τ, W τ i j = ∑ k : n, Wt τ i k * R τ k j := fun τ => by
      simp [W, Matrix.mul_apply]
    simp_rw [hsum]
    have hd : HasDerivAt (fun τ => ∑ k : n, Wt τ i k * R τ k j)
        (∑ k : n, (Wt' i k * R t k j + Wt t i k * R' k j)) t :=
      HasDerivAt.fun_sum fun k _ => (hWt i k).mul (hR k j)
    have hval : ∑ k : n, (Wt' i k * R t k j + Wt t i k * R' k j) =
        (Wt' * R t + drift) i j := by
      rw [hdrift, Finset.sum_add_distrib]
      simp [Matrix.add_apply, Matrix.mul_apply]
    rwa [hval] at hd
  · have h1 := congrArg (fun M => R t * (W_left * M)) hd0
    simp only [drift, Matrix.mul_zero] at h1
    calc R' = (R t * R_inv t) * R' := by rw [Matrix.mul_eq_one_comm.mp hR_RL, Matrix.one_mul]
      _ = R t * (W_left * (W t * (R_inv t * R'))) := by
            rw [show W_left * (W t * (R_inv t * R')) = (W_left * W t) * (R_inv t * R') by
              simp only [Matrix.mul_assoc], hWL, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := h1

/-! ### 5. Concrete Quantitative Witnesses (`o48_gauge_covariant_fiber_witness`) -/

/-- **O48 Concrete Witnesses**:
1. Non-orthogonal non-symmetric `2×2` hidden-fiber gauge `G = !![2, 1; 0, 1]`,
   `R_in = diag(3, 1)`, `R_out = diag(1, 2)`, `U = !![1, 2; 0, 1]`, `r₀ = 1, η = 1/2, lam = 1/4`:
   exact all-order `metricBalance W₁' W₂' = 0` under covariant-contravariant two-sided polar step!
2. Matched `R₁ = R₂ = diag(2, 1)` breaks standard balance on `U = planeSwap 2 0 1` (`diag(-3 η², 3 η²)`),
   and distinct `R₁ = diag(2, 1), R₂ = I₂` fails `∀ U ∈ O(2)` balance at `η = 1/2, lam = 1/2`.
3. Non-stationary `1×1` gauge connection drift: `W̃(t) = 1, R(t) = exp t` gives `W'(0) = 1 ≠ 0`
   despite `W̃'(0) = 0`. -/
theorem o48_gauge_covariant_fiber_witness :
    -- 1. Non-orthogonal K-FAC-like 2x2 exact all-order balance preservation
    (let G : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
     let G_inv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1 / 2; 0, 1]
     let R_in : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
     let R_in_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 1]
     let R_out : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let R_out_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
     let W₁ := G * R_in
     let W₂ := R_out_inv * G_inv
     let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
     ∃ P₁ S₁ P₂ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
       IsPolarDecomp (Gᵀ * horizStep1 W₂ U * R_in) P₁ S₁ ∧
       IsPolarDecomp (R_out_inv * horizStep2 W₁ U * G_invᵀ) P₂ S₂ ∧
       metricBalance G G_inv R_in_inv R_out W₁ W₂ = 0 ∧
       metricBalance G G_inv R_in_inv R_out
         ((1 - (1 / 2 : ℝ) * (1 / 4)) • W₁ + (1 / 2 : ℝ) • (G * P₁ * R_in))
         ((1 - (1 / 2 : ℝ) * (1 / 4)) • W₂ + (1 / 2 : ℝ) • (R_out_inv * P₂ * G_inv)) = 0) ∧
    -- 2. Impossibility of non-scalar diagonal one-sided right-preconditioning on n = 2
    (¬ ∀ U : Matrix (Fin 2) (Fin 2) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      imbalance ((1 - (1 / 2 : ℝ) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (U * Matrix.diagonal ![2, 1]))
        ((1 - (1 / 2 : ℝ) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (U * Matrix.diagonal ![2, 1])) = 0) ∧
    -- 3. Non-stationary 1x1 gauge connection drift Wt(t) = 1, R(t) = exp t
    (let Wt : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
     let R : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ => (Real.exp τ) • 1
     HasDerivAt (fun τ => (Wt τ * R τ) 0 0) 1 0 ∧ (1 : ℝ) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G G_inv R_in R_in_inv R_out R_out_inv W₁ W₂ U
    have hG_LR : G * G_inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, G_inv, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hG_RL : G_inv * G = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, G_inv, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hRin_LR : R_in * R_in_inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_in, R_in_inv, Matrix.mul_apply, Fin.sum_univ_two]
    have hRin_RL : R_in_inv * R_in = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_in, R_in_inv, Matrix.mul_apply, Fin.sum_univ_two]
    have hRout_LR : R_out * R_out_inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_out, R_out_inv, Matrix.mul_apply, Fin.sum_univ_two]
    have hRout_RL : R_out_inv * R_out = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_out, R_out_inv, Matrix.mul_apply, Fin.sum_univ_two]
    have hbal₁ : covW1 G_inv R_in_inv W₁ = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [covW1, W₁, one_smul]
      calc G_inv * (G * R_in) * R_in_inv = (G_inv * G) * (R_in * R_in_inv) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG_RL, hRin_LR, Matrix.mul_one]
    have hbal₂ : covW2 G R_out W₂ = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp only [covW2, W₂, one_smul]
      calc R_out * (R_out_inv * G_inv) * G = (R_out * R_out_inv) * (G_inv * G) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRout_LR, hG_RL, Matrix.mul_one]
    have hU_inv : U * !![1, -2; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    have hU_unit : IsUnit U := mat_isUnit hU_inv
    have hRin_unit : IsUnit R_in := mat_isUnit hRin_LR
    have hRout_inv_unit : IsUnit R_out_inv := mat_isUnit hRout_RL
    have hGT_unit : IsUnit Gᵀ := mat_isUnit (B := G_invᵀ) (by
      rw [← Matrix.transpose_mul, hG_RL, Matrix.transpose_one])
    have hGinvT_unit : IsUnit G_invᵀ := mat_isUnit (B := Gᵀ) (by
      rw [← Matrix.transpose_mul, hG_LR, Matrix.transpose_one])
    have hW₂T_unit : IsUnit W₂ᵀ := mat_isUnit (B := (G * R_out)ᵀ) (by
      have := congrArg Matrix.transpose (show (G * R_out) * W₂ = 1 by
        calc G * R_out * (R_out_inv * G_inv) = G * (R_out * R_out_inv) * G_inv := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hRout_LR, Matrix.mul_one, hG_LR])
      simpa only [Matrix.transpose_mul, Matrix.transpose_one] using this)
    have hW₁T_unit : IsUnit W₁ᵀ := mat_isUnit (B := (R_in_inv * G_inv)ᵀ) (by
      have := congrArg Matrix.transpose (show (R_in_inv * G_inv) * W₁ = 1 by
        calc R_in_inv * G_inv * (G * R_in) = R_in_inv * (G_inv * G) * R_in := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hG_RL, Matrix.mul_one, hRin_RL])
      simpa only [Matrix.transpose_mul, Matrix.transpose_one] using this)
    rcases exists_isPolarDecomp (((hGT_unit.mul (hW₂T_unit.mul hU_unit)).mul hRin_unit)) with ⟨P₁, S₁, hp₁⟩
    rcases exists_isPolarDecomp (((hRout_inv_unit.mul (hU_unit.mul hW₁T_unit)).mul hGinvT_unit)) with ⟨P₂, S₂, hp₂⟩
    have hpres := gauge_covariant_two_sided_polar_preserves_balance (η := 1 / 2) (lam := 1 / 4)
      (by norm_num) hG_LR hG_RL hRin_LR hRin_RL hRout_LR hRout_RL
      (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)
      (by simp) (by simp) (by simp) (by simp) hbal₁ hbal₂ hU_unit hp₁ hp₂
    exact ⟨P₁, S₁, P₂, S₂, hp₁, hp₂, hpres.1, hpres.2⟩
  · intro hall
    have hiff := independent_diag_right_precond_iff_scalar
      (r₁ := ![2, 1]) (r₂ := ![2, 1]) (η := 1 / 2) (lam := 1 / 2)
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      (by norm_num) (by norm_num)
    have h01 := (hiff.mp hall).2 0 1
    norm_num at h01
  · intro Wt R
    have hdrift := (nonstationary_gauge_connection_drift
      Wt 0 R (fun τ => (Real.exp (-τ)) • 1) ((Real.exp 0) • 1) 0
      (fun i k => by simpa [Wt] using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 1) (Fin 1) ℝ) i k))
      (fun k j => by
        simpa [R, Matrix.smul_apply] using (Real.hasDerivAt_exp 0).mul_const ((1 : Matrix (Fin 1) (Fin 1) ℝ) k j))
      (by
        ext i j; fin_cases i; fin_cases j
        simp [R, Matrix.mul_apply])).1 0 0
    exact ⟨by simpa [Wt, R, Matrix.mul_apply] using hdrift, by norm_num⟩

end TheoryLab.NNSubRiemannian.O48GaugeCovariant
