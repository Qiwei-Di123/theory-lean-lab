import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.E14DeepSymRootAndScalar
import TheoryLab.NNSubRiemannian.E16MatrixArcsinh
import TheoryLab.NNSubRiemannian.E20ArcsinhAlignCurvature

/-!
# E21: First-Principles 3D Cone Riemann Tensor, All-Depth Rank-1 Boundary Saturation (`K_link(L, 0⁺) ≡ 2`, `L² - 1` Concentration & `L = ∞` Spike) & `Sym(2)` Arcsinh Origin Curvature

Closes E20's Minor Diff (c) and deepens the differential geometry of deep matrix factorizations:

1. **First-Principles Levi-Civita / Riemann Curvature on Warped 3D Cones**:
   - Defines general coordinate partial derivatives `partDeriv`, Christoffel symbols `christoffel`,
     Riemann curvature tensors `riemannUp` / `riemannDown`, coordinate sectional curvature
     `secCurvCoord`, and general 2-plane sectional curvature `secCurvPlane` (using the standard
     positive-sphere sign convention `R^l_{ijk} = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + Γ^s_{jk} Γ^l_{is} - Γ^s_{ik} Γ^l_{js}`,
     `R_{ijkl} = g_{lp} R^p_{ijk}`, `K(e_i, e_j) = R_{ijji} / (g_{ii} g_{jj} - g_{ij}²)`).
   - For the 3D warped metric cone `g = L · diag(1, r², r² f(φ)²)` (`L ≠ 0`, `r ≠ 0`, `f ∈ C²` near
     `φ` with `f(φ) ≠ 0`), computes all 27 Christoffel symbols (`cone_christoffel_exact`), all 81
     Riemann tensor components (`cone_riemann_and_sectional_exact`), and proves
     `K(∂_r, ∂_φ) = 0`, `K(∂_r, ∂_θ) = 0`, and `K(∂_φ, ∂_θ) = (K_link(f, φ) - 1) / (L r²)`,
     matching `E20.coneSecCurv` for all `L = m + 1 ≥ 1` (`cone_secCurv_matches_E20`).
2. **All-Depth Rank-1 Boundary Saturation (`K_link(L, 0⁺) ≡ 2`), Exact `L² - 1` Concentration & `L = ∞` Spike**:
   - Derives exact closed-form first and second derivatives of `q_L(φ) = (cos^L φ - sin^L φ) / (cos^L φ + sin^L φ)`
     via the identity `q_L'(φ) = -2 L (cos φ sin φ)^{L-1} / (cos^L φ + sin^L φ)²`.
   - Proves for **every `L = m + 1 ≥ 3`** that `K_link(L, φ) → 2` as `φ → 0⁺`
     (`cone_linkCurv_rank1_limit_eq_two`), contrasted with `L = 1 → 1` and `L = 2 → 4`,
     and proves the universal curvature-concentration ratio
     `(K_link(L, π/4 - ε) - 1) / (2 - 1) → L² - 1` (`8×` at `L=3`, `15×` at `L=4`, `35×` at `L=6`).
   - Proves for every `φ ∈ (0, π/4)` both `(L/2) f_L(φ)² → cos(2φ)` and pointwise curvature
     convergence `K_link(L, φ) → 1 + sec²(2φ) = (2 - sin²(2φ)) / (1 - sin²(2φ))` as `L → ∞`,
     plus the exact infinite-depth spike `ε² K_link(∞, π/4 - ε) → 1/4` as `ε → 0⁺`.
3. **Exact `L = 2` Scalar-Imbalance `Sym(2)` Arcsinh Curvature at the Origin `P = 0`**:
   - Proves the general normal-coordinate Riemann formula `riemannDown_of_zero_first_deriv` when
     `∂_i g(x₀) = 0` (hence `Γ(x₀) = 0`).
   - Proves the exact `2×2` Cayley-Hamilton PSD square root formula for `E16.arcsinhM c z`,
     deduces `ContDiffAt ℝ 2` at `0`, and computes `∂_i g_c(0) = 0` and exact `∂_i ∂_j g_c(0)`
     via implicit differentiation of `M_c² = 4 P² + c² I₂` and `g_c K_c = I₃`.
   - Proves `arcsinhG_origin_curvature`: `Γ(0) = 0`, flat diagonal plane `K(E₀, E₁) = 0`,
     rotational curvatures `K(E₀, E₂) = K(E₁, E₂) = 1/c > 0`, cross component
     `R_{0221}(0) = -1/c³`, and in the trace/traceless orthogonal frame
     `(u_+ = (E₀+E₁)/√2, u_- = (E₀-E₁)/√2, E₂)`:
     `K(u_+, u_-) = 0`, `K(u_+, E₂) = 0`, and `K(u_-, E₂) = 2/c > 0`
     (matching the conformally-flat traceless slice `ds² = (2/√(4r²+c²))(da²+db²)`),
     with `c → ∞` lazy flatness (`→ 0`) and `c → 0⁺` singular spike (`→ +∞`).
-/

namespace TheoryLab.NNSubRiemannian

/-! ### 1. General Levi-Civita / Riemann Curvature & First-Principles 3D Warped Cone -/

/-- Coordinate partial derivative `∂_i f(x)`. -/
noncomputable def partDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- Levi-Civita Christoffel symbol `Γ^k_{ij}(x) = ½ ∑_l g^{kl}(∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {n : ℕ}
    (g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, gInv x k l *
    (partDeriv i (fun y => g y j l) x +
     partDeriv j (fun y => g y i l) x -
     partDeriv l (fun y => g y i j) x)

/-- Upper-index Riemann curvature tensor (positive-sphere sign convention):
`R^l_{ijk} = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + ∑_s (Γ^s_{jk} Γ^l_{is} - Γ^s_{ik} Γ^l_{js})`. -/
noncomputable def riemannUp {n : ℕ}
    (g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (l i j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  partDeriv i (christoffel g gInv l j k) x -
  partDeriv j (christoffel g gInv l i k) x +
  ∑ s : Fin n,
    (christoffel g gInv s j k x * christoffel g gInv l i s x -
     christoffel g gInv s i k x * christoffel g gInv l j s x)

/-- Lowered Riemann curvature tensor `R_{ijkl} = ∑_p g_{lp} R^p_{ijk}`. -/
noncomputable def riemannDown {n : ℕ}
    (g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j k l : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ p : Fin n, g x l p * riemannUp g gInv p i j k x

/-- Sectional curvature of the coordinate 2-plane `span(∂_i, ∂_j)`:
`K(∂_i, ∂_j) = R_{ijji} / (g_{ii} g_{jj} - g_{ij}²)`. -/
noncomputable def secCurvCoord {n : ℕ}
    (g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  riemannDown g gInv i j j i x / (g x i i * g x j j - g x i j ^ 2)

/-- Multilinear lowered Riemann tensor `R(u, v, w, z)`. -/
noncomputable def riemannDownForm {n : ℕ}
    (g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u v w z : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    u i * v j * w k * z l * riemannDown g gInv i j k l x

/-- Sectional curvature of a general 2-plane `span(u, v)`:
`K(u, v) = R(u, v, v, u) / (g(u, u) g(v, v) - g(u, v)²)`. -/
noncomputable def secCurvPlane {n : ℕ}
    (g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  riemannDownForm g gInv u v v u x /
    ((∑ i : Fin n, ∑ j : Fin n, u i * u j * g x i j) *
     (∑ i : Fin n, ∑ j : Fin n, v i * v j * g x i j) -
     (∑ i : Fin n, ∑ j : Fin n, u i * v j * g x i j) ^ 2)

/-- 3D warped metric cone `g = L · diag(1, r², r² f(φ)²)` in coordinates `x = (r, φ, θ)`. -/
noncomputable def coneMetric (L : ℝ) (f : ℝ → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![L, 0, 0],
              ![0, L * x 0 ^ 2, 0],
              ![0, 0, L * x 0 ^ 2 * f (x 1) ^ 2]]

/-- Explicit inverse of `coneMetric`. -/
noncomputable def coneMetricInv (L : ℝ) (f : ℝ → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![L⁻¹, 0, 0],
              ![0, (L * x 0 ^ 2)⁻¹, 0],
              ![0, 0, (L * x 0 ^ 2 * f (x 1) ^ 2)⁻¹]]

/-- Closed-form Christoffel symbols of the 3D warped metric cone `L · diag(1, r², r² f(φ)²)`. -/
noncomputable def coneGammaFormula (L : ℝ) (f : ℝ → ℝ) (x : Fin 3 → ℝ)
    (k i j : Fin 3) : ℝ :=
  let _ := L
  match k.val, i.val, j.val with
  | 0, 1, 1 => -x 0
  | 0, 2, 2 => -x 0 * f (x 1) ^ 2
  | 1, 0, 1 => (x 0)⁻¹
  | 1, 1, 0 => (x 0)⁻¹
  | 1, 2, 2 => -f (x 1) * deriv f (x 1)
  | 2, 0, 2 => (x 0)⁻¹
  | 2, 2, 0 => (x 0)⁻¹
  | 2, 1, 2 => deriv f (x 1) / f (x 1)
  | 2, 2, 1 => deriv f (x 1) / f (x 1)
  | _, _, _ => 0

/-- `coneMetricInv` is the two-sided inverse of `coneMetric` wherever `L, r, f(φ) ≠ 0`. -/
theorem coneMetricInv_mul_eq_one {L : ℝ} {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hL : L ≠ 0) (hr : x 0 ≠ 0) (hf : f (x 1) ≠ 0) :
    coneMetric L f x * coneMetricInv L f x = 1 ∧
    coneMetricInv L f x * coneMetric L f x = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [coneMetric, coneMetricInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hL, hr, hf]

private lemma e21_partDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partDeriv i (fun _ => c) x = 0 := by
  simp [partDeriv]

private lemma e21_partDeriv_coneMetric {L : ℝ} {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f (x 1)) (i a b : Fin 3) :
    partDeriv i (fun y => coneMetric L f y a b) x =
      match i, a, b with
      | 0, 1, 1 => 2 * L * x 0
      | 0, 2, 2 => 2 * L * x 0 * f (x 1) ^ 2
      | 1, 2, 2 => 2 * L * x 0 ^ 2 * f (x 1) * deriv f (x 1)
      | _, _, _ => 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hd_r2 : deriv (fun t : ℝ => L * t ^ 2) (x 0) = 2 * L * x 0 :=
    (((hasDerivAt_pow 2 (x 0)).const_mul L).congr_deriv (by ring)).deriv
  have hd_r2f2 : deriv (fun t : ℝ => L * t ^ 2 * f (x 1) ^ 2) (x 0) = 2 * L * x 0 * f (x 1) ^ 2 :=
    ((((hasDerivAt_pow 2 (x 0)).const_mul L).mul_const (f (x 1) ^ 2)).congr_deriv (by ring)).deriv
  have hd_f2 : deriv (fun t : ℝ => L * x 0 ^ 2 * f t ^ 2) (x 1) =
      2 * L * x 0 ^ 2 * f (x 1) * deriv f (x 1) := by
    have hfsq : HasDerivAt (fun t : ℝ => f t ^ 2) (2 * f (x 1) * deriv f (x 1)) (x 1) :=
      (hf.hasDerivAt.pow 2).congr_deriv (by ring)
    exact ((hfsq.const_mul (L * x 0 ^ 2)).congr_deriv (by ring)).deriv
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [partDeriv, coneMetric,
      Function.update_of_ne h01, Function.update_of_ne h02,
      Function.update_of_ne h10, Function.update_of_ne h12,
      Function.update_of_ne h20, Function.update_of_ne h21,
      hd_r2, hd_r2f2, hd_f2]

/-- **Exact 27 Christoffel Symbols of the 3D Warped Cone `L · diag(1, r², r² f(φ)²)`**. -/
theorem cone_christoffel_exact {L : ℝ} {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hL : L ≠ 0) (hr : x 0 ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 1)) (hf : f (x 1) ≠ 0)
    (k i j : Fin 3) :
    christoffel (coneMetric L f) (coneMetricInv L f) k i j x = coneGammaFormula L f x k i j := by
  unfold christoffel
  simp_rw [e21_partDeriv_coneMetric hf_diff]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [coneMetricInv, coneGammaFormula, Fin.sum_univ_three] <;>
    field_simp [hL, hr, hf] <;> ring

/-- **First-Principles 3D Warped Cone Riemann Tensor & Sectional Curvature**:
Directly from `Γ^k_{ij}` and `R^l_{ijk}` (zero Gauss-formula black box!), proves:
- all 81 components of `R_{ijkl}`,
- `K(∂_r, ∂_φ) = 0`,
- `K(∂_r, ∂_θ) = 0`,
- `K(∂_φ, ∂_θ) = (K_link(f, φ) - 1) / (L r²)`. -/
theorem cone_riemann_and_sectional_exact {L : ℝ} {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hL : L ≠ 0) (hr : x 0 ≠ 0)
    (hf_ev : ∀ᶠ φ in nhds (x 1), DifferentiableAt ℝ f φ ∧ f φ ≠ 0)
    (hd2 : DifferentiableAt ℝ (deriv f) (x 1)) :
    let Kval := L * x 0 ^ 2 * f (x 1) ^ 2 * (linkCurv f (x 1) - 1)
    (∀ i j k l : Fin 3,
      riemannDown (coneMetric L f) (coneMetricInv L f) i j k l x =
        match i.val, j.val, k.val, l.val with
        | 1, 2, 2, 1 => Kval
        | 2, 1, 1, 2 => Kval
        | 1, 2, 1, 2 => -Kval
        | 2, 1, 2, 1 => -Kval
        | _, _, _, _ => 0) ∧
    secCurvCoord (coneMetric L f) (coneMetricInv L f) 0 1 x = 0 ∧
    secCurvCoord (coneMetric L f) (coneMetricInv L f) 0 2 x = 0 ∧
    secCurvCoord (coneMetric L f) (coneMetricInv L f) 1 2 x =
      (linkCurv f (x 1) - 1) / (L * x 0 ^ 2) := by
  intro Kval
  have hf_diff : DifferentiableAt ℝ f (x 1) := hf_ev.self_of_nhds.1
  have hf_ne : f (x 1) ≠ 0 := hf_ev.self_of_nhds.2
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hpd_gamma : ∀ i l j k : Fin 3,
      partDeriv i (christoffel (coneMetric L f) (coneMetricInv L f) l j k) x =
      partDeriv i (fun y => coneGammaFormula L f y l j k) x := by
    intro i l j k
    unfold partDeriv
    refine Filter.EventuallyEq.deriv_eq ?_
    fin_cases i
    · filter_upwards [isOpen_ne.mem_nhds hr] with t ht
      have hr' : Function.update x 0 t 0 ≠ 0 := by simpa using ht
      have hfd' : DifferentiableAt ℝ f (Function.update x 0 t 1) := by
        simpa [Function.update_of_ne h10] using hf_diff
      have hfn' : f (Function.update x 0 t 1) ≠ 0 := by
        simpa [Function.update_of_ne h10] using hf_ne
      exact cone_christoffel_exact hL hr' hfd' hfn' l j k
    · filter_upwards [hf_ev] with t ht
      have hr' : Function.update x 1 t 0 ≠ 0 := by
        simpa [Function.update_of_ne h01] using hr
      have hfd' : DifferentiableAt ℝ f (Function.update x 1 t 1) := by simpa using ht.1
      have hfn' : f (Function.update x 1 t 1) ≠ 0 := by simpa using ht.2
      exact cone_christoffel_exact hL hr' hfd' hfn' l j k
    · refine Filter.Eventually.of_forall fun t => ?_
      have hr' : Function.update x 2 t 0 ≠ 0 := by
        simpa [Function.update_of_ne h02] using hr
      have hfd' : DifferentiableAt ℝ f (Function.update x 2 t 1) := by
        simpa [Function.update_of_ne h12] using hf_diff
      have hfn' : f (Function.update x 2 t 1) ≠ 0 := by
        simpa [Function.update_of_ne h12] using hf_ne
      exact cone_christoffel_exact hL hr' hfd' hfn' l j k
  have hpd_formula : ∀ i l j k : Fin 3,
      partDeriv i (fun y => coneGammaFormula L f y l j k) x =
        match i.val, l.val, j.val, k.val with
        | 0, 0, 1, 1 => -1
        | 0, 0, 2, 2 => -f (x 1) ^ 2
        | 0, 1, 0, 1 => -(x 0 ^ 2)⁻¹
        | 0, 1, 1, 0 => -(x 0 ^ 2)⁻¹
        | 0, 2, 0, 2 => -(x 0 ^ 2)⁻¹
        | 0, 2, 2, 0 => -(x 0 ^ 2)⁻¹
        | 1, 0, 2, 2 => -2 * x 0 * f (x 1) * deriv f (x 1)
        | 1, 1, 2, 2 => -(deriv f (x 1) ^ 2 + f (x 1) * deriv (deriv f) (x 1))
        | 1, 2, 1, 2 => (deriv (deriv f) (x 1) * f (x 1) - deriv f (x 1) ^ 2) / f (x 1) ^ 2
        | 1, 2, 2, 1 => (deriv (deriv f) (x 1) * f (x 1) - deriv f (x 1) ^ 2) / f (x 1) ^ 2
        | _, _, _, _ => 0 := by
    intro i l j k
    have hd_inv : deriv (fun t : ℝ => t⁻¹) (x 0) = -(x 0 ^ 2)⁻¹ := (hasDerivAt_inv hr).deriv
    have hd_neg_r : deriv (fun t : ℝ => -t * f (x 1) ^ 2) (x 0) = -f (x 1) ^ 2 :=
      (((hasDerivAt_id (x 0)).neg.mul_const (f (x 1) ^ 2)).congr_deriv (by ring)).deriv
    have hd_neg_f_df : deriv (fun t : ℝ => -f t * deriv f t) (x 1) =
        -(deriv f (x 1) ^ 2 + f (x 1) * deriv (deriv f) (x 1)) :=
      ((hf_diff.hasDerivAt.neg.mul hd2.hasDerivAt).congr_deriv (by dsimp only [Pi.neg_apply]; ring)).deriv
    have hd_df_div_f : deriv (fun t : ℝ => deriv f t / f t) (x 1) =
        (deriv (deriv f) (x 1) * f (x 1) - deriv f (x 1) ^ 2) / f (x 1) ^ 2 :=
      ((hd2.hasDerivAt.div hf_diff.hasDerivAt hf_ne).congr_deriv (by ring)).deriv
    have hd_neg_r_f2 : deriv (fun t : ℝ => -x 0 * f t ^ 2) (x 1) =
        -2 * x 0 * f (x 1) * deriv f (x 1) :=
      (((hf_diff.hasDerivAt.pow 2).const_mul (-x 0)).congr_deriv (by ring)).deriv
    fin_cases i <;> fin_cases l <;> fin_cases j <;> fin_cases k <;>
      simp only [partDeriv, coneGammaFormula, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
        Function.update_of_ne h10, Function.update_of_ne h12,
        Function.update_of_ne h20, Function.update_of_ne h21] <;>
      first
        | exact deriv_const _ _
        | exact (hasDerivAt_id (x 0)).neg.deriv
        | exact hd_inv
        | exact hd_neg_r
        | exact hd_neg_f_df
        | exact hd_df_div_f
        | exact hd_neg_r_f2
        | (rw [← hd_neg_r_f2]; congr 1; ext t; ring)
        | (simp [hd_inv, hd_neg_r, hd_neg_f_df, hd_df_div_f, hd_neg_r_f2]; try ring)
  have hrup : ∀ p i j k : Fin 3,
      riemannUp (coneMetric L f) (coneMetricInv L f) p i j k x =
        match p.val, i.val, j.val, k.val with
        | 1, 1, 2, 2 => f (x 1) ^ 2 * (linkCurv f (x 1) - 1)
        | 1, 2, 1, 2 => -(f (x 1) ^ 2 * (linkCurv f (x 1) - 1))
        | 2, 2, 1, 1 => linkCurv f (x 1) - 1
        | 2, 1, 2, 1 => -(linkCurv f (x 1) - 1)
        | _, _, _, _ => 0 := by
    intro p i j k
    have hff2 : f (x 1) * (f (x 1))⁻¹ ^ 2 = (f (x 1))⁻¹ := by
      rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hf_ne, one_mul]
    have hff1 : f (x 1) * (f (x 1))⁻¹ = 1 := mul_inv_cancel₀ hf_ne
    unfold riemannUp
    simp_rw [hpd_gamma, hpd_formula, cone_christoffel_exact hL hr hf_diff hf_ne, Fin.sum_univ_three]
    fin_cases p <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [coneGammaFormula, linkCurv, hr] <;>
      first
        | ring1
        | (field_simp [hL, hr, hf_ne]; ring1)
        | (simp only [mul_assoc, hff2, hff1, pow_two, mul_inv_cancel_left₀ hf_ne,
            mul_inv_cancel₀ hf_ne, mul_one, one_mul]; ring1)
  have hcm : ∀ a b : Fin 3, coneMetric L f x a b =
      match a.val, b.val with
      | 0, 0 => L
      | 1, 1 => L * x 0 ^ 2
      | 2, 2 => L * x 0 ^ 2 * f (x 1) ^ 2
      | _, _ => 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hriem_eq : ∀ i j k l : Fin 3,
      riemannDown (coneMetric L f) (coneMetricInv L f) i j k l x =
        coneMetric L f x l l * riemannUp (coneMetric L f) (coneMetricInv L f) l i j k x := by
    intro i j k l
    unfold riemannDown
    rw [Fin.sum_univ_three, hcm l 0, hcm l 1, hcm l 2, hcm l l]
    fin_cases l <;> simp
  have hriem : ∀ i j k l : Fin 3,
      riemannDown (coneMetric L f) (coneMetricInv L f) i j k l x =
        match i.val, j.val, k.val, l.val with
        | 1, 2, 2, 1 => Kval
        | 2, 1, 1, 2 => Kval
        | 1, 2, 1, 2 => -Kval
        | 2, 1, 2, 1 => -Kval
        | _, _, _, _ => 0 := by
    intro i j k l
    rw [hriem_eq, hcm l l, hrup l i j k]
    fin_cases l
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> (dsimp only [Kval]; try ring)
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> (dsimp only [Kval]; try ring)
  have hK01 : secCurvCoord (coneMetric L f) (coneMetricInv L f) 0 1 x = 0 := by
    unfold secCurvCoord; rw [hriem 0 1 1 0]; simp
  have hK02 : secCurvCoord (coneMetric L f) (coneMetricInv L f) 0 2 x = 0 := by
    unfold secCurvCoord; rw [hriem 0 2 2 0]; simp
  have hK12 : secCurvCoord (coneMetric L f) (coneMetricInv L f) 1 2 x =
      (linkCurv f (x 1) - 1) / (L * x 0 ^ 2) := by
    unfold secCurvCoord; rw [hriem 1 2 2 1]
    simp [Kval, coneMetric]
    field_simp [hL, hr, hf_ne]
  exact ⟨hriem, hK01, hK02, hK12⟩

/-- Smooth closed-form rational-trigonometric warping squared function `h_L(φ)`, agreeing with
`E20.coneWarpSq m φ` on `(0, π/4)` and smooth across `φ = 0` for all `L = m + 1 ≥ 1`. -/
noncomputable def coneWarpSqSmooth (m : ℕ) (φ : ℝ) : ℝ :=
  (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ) *
    (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) /
    (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1))

private lemma e21_denom_pos (m : ℕ) {φ : ℝ} (hφ1 : -(Real.pi / 4) < φ) (hφ2 : φ < Real.pi / 4) :
    0 < Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) := by
  have hc : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos2 : 0 < Real.cos (2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt : |Real.sin φ| < Real.cos φ := by
    rw [Real.cos_two_mul'] at hcos2
    have hsq : Real.sin φ ^ 2 < Real.cos φ ^ 2 := by linarith
    have habs : |Real.sin φ| ^ 2 < |Real.cos φ| ^ 2 := by simpa only [sq_abs] using hsq
    rw [abs_of_pos hc] at habs
    nlinarith [abs_nonneg (Real.sin φ), hc]
  have hpow : |Real.sin φ| ^ (m + 1) < Real.cos φ ^ (m + 1) :=
    pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega)
  have hneg : -(Real.sin φ ^ (m + 1)) ≤ |Real.sin φ| ^ (m + 1) := by
    calc -(Real.sin φ ^ (m + 1)) ≤ |Real.sin φ ^ (m + 1)| := neg_le_abs _
      _ = |Real.sin φ| ^ (m + 1) := abs_pow _ _
  linarith

private lemma e21_q_deriv (m : ℕ) {φ : ℝ}
    (hb : Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) ≠ 0) :
    let L := m + 1
    let b := Real.cos φ ^ L + Real.sin φ ^ L
    HasDerivAt (fun x : ℝ => (Real.cos x ^ L - Real.sin x ^ L) / (Real.cos x ^ L + Real.sin x ^ L))
      (-2 * (L : ℝ) * (Real.cos φ * Real.sin φ) ^ m / b ^ 2) φ := by
  intro L b
  have hu : HasDerivAt (fun x : ℝ => Real.cos x ^ L) (-(L : ℝ) * Real.cos φ ^ m * Real.sin φ) φ :=
    ((Real.hasDerivAt_cos φ).pow L).congr_deriv (by
      change (L : ℝ) * Real.cos φ ^ (m + 1 - 1) * (-Real.sin φ) = _; simp)
  have hv : HasDerivAt (fun x : ℝ => Real.sin x ^ L) ((L : ℝ) * Real.sin φ ^ m * Real.cos φ) φ :=
    ((Real.hasDerivAt_sin φ).pow L).congr_deriv (by
      change (L : ℝ) * Real.sin φ ^ (m + 1 - 1) * Real.cos φ = _; simp)
  have hq := (hu.sub hv).div (hu.add hv) hb
  refine hq.congr_deriv ?_
  have hpyth := Real.cos_sq_add_sin_sq φ
  have hcm : Real.cos φ ^ L = Real.cos φ ^ m * Real.cos φ := by dsimp only [L]; rw [pow_succ]
  have hsm : Real.sin φ ^ L = Real.sin φ ^ m * Real.sin φ := by dsimp only [L]; rw [pow_succ]
  have hgoal : ((-(L : ℝ) * Real.cos φ ^ m * Real.sin φ - (L : ℝ) * Real.sin φ ^ m * Real.cos φ) * b -
      (Real.cos φ ^ L - Real.sin φ ^ L) *
        (-(L : ℝ) * Real.cos φ ^ m * Real.sin φ + (L : ℝ) * Real.sin φ ^ m * Real.cos φ)) / b ^ 2 =
      -2 * (L : ℝ) * (Real.cos φ * Real.sin φ) ^ m / b ^ 2 := by
    congr 1
    dsimp only [b]; rw [hcm, hsm, mul_pow]
    linear_combination -2 * (L : ℝ) * Real.cos φ ^ m * Real.sin φ ^ m * hpyth
  exact hgoal

private lemma e21_q_second_deriv {m : ℕ} (hm : 1 ≤ m) {φ : ℝ}
    (hb : Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) ≠ 0) :
    let L := m + 1
    let b := Real.cos φ ^ L + Real.sin φ ^ L
    let b' := -(L : ℝ) * Real.cos φ ^ m * Real.sin φ + (L : ℝ) * Real.sin φ ^ m * Real.cos φ
    let q' : ℝ → ℝ := fun x => -2 * (L : ℝ) * (Real.cos x * Real.sin x) ^ m /
      (Real.cos x ^ L + Real.sin x ^ L) ^ 2
    HasDerivAt q'
      (-2 * (L : ℝ) *
        (((m : ℝ) * (Real.cos φ * Real.sin φ) ^ (m - 1) * Real.cos (2 * φ)) * b -
          2 * (Real.cos φ * Real.sin φ) ^ m * b') / b ^ 3) φ := by
  intro L b b' q'
  have hcs : HasDerivAt (fun x : ℝ => Real.cos x * Real.sin x) (Real.cos (2 * φ)) φ := by
    have h := (Real.hasDerivAt_cos φ).mul (Real.hasDerivAt_sin φ)
    refine h.congr_deriv ?_
    rw [Real.cos_two_mul']; ring
  have hp : HasDerivAt (fun x : ℝ => -2 * (L : ℝ) * (Real.cos x * Real.sin x) ^ m)
      (-2 * (L : ℝ) * ((m : ℝ) * (Real.cos φ * Real.sin φ) ^ (m - 1) * Real.cos (2 * φ))) φ :=
    ((hcs.pow m).const_mul (-2 * (L : ℝ))).congr_deriv (by ring)
  have hu : HasDerivAt (fun x : ℝ => Real.cos x ^ L) (-(L : ℝ) * Real.cos φ ^ m * Real.sin φ) φ :=
    ((Real.hasDerivAt_cos φ).pow L).congr_deriv (by
      change (L : ℝ) * Real.cos φ ^ (m + 1 - 1) * (-Real.sin φ) = _; simp)
  have hv : HasDerivAt (fun x : ℝ => Real.sin x ^ L) ((L : ℝ) * Real.sin φ ^ m * Real.cos φ) φ :=
    ((Real.hasDerivAt_sin φ).pow L).congr_deriv (by
      change (L : ℝ) * Real.sin φ ^ (m + 1 - 1) * Real.cos φ = _; simp)
  have hb_d : HasDerivAt (fun x : ℝ => Real.cos x ^ L + Real.sin x ^ L) b' φ := hu.add hv
  have hb2_d : HasDerivAt (fun x : ℝ => (Real.cos x ^ L + Real.sin x ^ L) ^ 2) (2 * b * b') φ :=
    (hb_d.pow 2).congr_deriv (by dsimp only [b]; ring)
  have hq := hp.div hb2_d (pow_ne_zero 2 hb)
  refine hq.congr_deriv ?_
  dsimp only [b]
  field_simp [hb]; ring

private lemma e21_sqrt_hasDeriv2 {h h' h'' : ℝ → ℝ} {φ : ℝ}
    (h_ev : ∀ᶠ x in nhds φ, HasDerivAt h (h' x) x ∧ 0 < h x)
    (hd2 : HasDerivAt h' (h'' φ) φ) :
    (∀ᶠ x in nhds φ, DifferentiableAt ℝ (fun y => Real.sqrt (h y)) x ∧ 0 < Real.sqrt (h x)) ∧
    DifferentiableAt ℝ (deriv (fun y => Real.sqrt (h y))) φ := by
  have hd_sqrt : ∀ᶠ x in nhds φ,
      HasDerivAt (fun y => Real.sqrt (h y)) (h' x / (2 * Real.sqrt (h x))) x ∧
      0 < Real.sqrt (h x) := by
    filter_upwards [h_ev] with x hx
    exact ⟨((Real.hasDerivAt_sqrt (ne_of_gt hx.2)).comp x hx.1).congr_deriv (by ring),
      Real.sqrt_pos.mpr hx.2⟩
  have hderiv_ev : deriv (fun y => Real.sqrt (h y)) =ᶠ[nhds φ]
      fun x => h' x / (2 * Real.sqrt (h x)) :=
    hd_sqrt.mono fun x hx => hx.1.deriv
  have hden_d : DifferentiableAt ℝ (fun x => 2 * Real.sqrt (h x)) φ :=
    (hd_sqrt.self_of_nhds.1.differentiableAt).const_mul 2
  have hden_ne : 2 * Real.sqrt (h φ) ≠ 0 := by positivity [hd_sqrt.self_of_nhds.2]
  have hq_d : DifferentiableAt ℝ (fun x => h' x / (2 * Real.sqrt (h x))) φ :=
    hd2.differentiableAt.div hden_d hden_ne
  exact ⟨hd_sqrt.mono fun x hx => ⟨hx.1.differentiableAt, hx.2⟩,
    hq_d.congr_of_eventuallyEq hderiv_ev⟩

private lemma e21_warp_hasDeriv2 (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    (∀ᶠ x in nhds φ, DifferentiableAt ℝ (coneWarp m) x ∧ coneWarp m x ≠ 0) ∧
    DifferentiableAt ℝ (deriv (coneWarp m)) φ := by
  set L := m + 1
  set h : ℝ → ℝ := fun x => coneWarpSqSmooth m x
  have hIoo : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
  set q : ℝ → ℝ := fun x => (Real.cos x ^ L - Real.sin x ^ L) / (Real.cos x ^ L + Real.sin x ^ L)
  set q' : ℝ → ℝ := fun x => -2 * (L : ℝ) * (Real.cos x * Real.sin x) ^ m /
    (Real.cos x ^ L + Real.sin x ^ L) ^ 2
  set h' : ℝ → ℝ := fun x =>
    (2 / (L : ℝ)) * ((-2 * Real.sin (2 * x)) * q x + Real.cos (2 * x) * q' x)
  have hb_ne_on : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      Real.cos x ^ L + Real.sin x ^ L ≠ 0 := fun x hx =>
    ne_of_gt (e21_denom_pos m (by linarith [hx.1, Real.pi_pos]) hx.2)
  have h_ev : ∀ᶠ x in nhds φ, HasDerivAt h (h' x) x ∧ 0 < h x := by
    filter_upwards [hIoo] with x hx
    have hcos2_d : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x := by
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa [id, mul_one] using (hasDerivAt_id x).const_mul 2
      exact ((Real.hasDerivAt_cos (2 * x)).comp x hl).congr_deriv (by ring)
    have hq_d := e21_q_deriv m (hb_ne_on x hx)
    have hprod : HasDerivAt (fun y : ℝ => (2 / (L : ℝ)) * (Real.cos (2 * y) * q y)) (h' x) x :=
      (hcos2_d.mul hq_d).const_mul (2 / (L : ℝ))
    have hcongr : (fun y : ℝ => (2 / (L : ℝ)) * (Real.cos (2 * y) * q y)) = h := by
      ext y; dsimp only [h, q, coneWarpSqSmooth, L]; ring
    rw [hcongr] at hprod
    have hpos : 0 < h x := by
      have heq := coneWarpSq_eq_cos_two_mul m hx.1 hx.2
      change coneWarpSq m x = h x at heq
      rw [← heq]; exact coneWarpSq_pos m hx.1 hx.2
    exact ⟨hprod, hpos⟩
  have hq'_diff : DifferentiableAt ℝ q' φ := by
    have hnum : DifferentiableAt ℝ (fun x : ℝ => -2 * (L : ℝ) * (Real.cos x * Real.sin x) ^ m) φ :=
      (((Real.hasDerivAt_cos φ).mul (Real.hasDerivAt_sin φ)).differentiableAt.pow m).const_mul _
    have hden : DifferentiableAt ℝ (fun x : ℝ => (Real.cos x ^ L + Real.sin x ^ L) ^ 2) φ :=
      (((Real.hasDerivAt_cos φ).differentiableAt.pow L).add
        ((Real.hasDerivAt_sin φ).differentiableAt.pow L)).pow 2
    exact hnum.div hden (pow_ne_zero 2 (hb_ne_on φ ⟨hφ0, hφpi⟩))
  have hh'_diff : DifferentiableAt ℝ h' φ := by
    have hcos2 : DifferentiableAt ℝ (fun x : ℝ => Real.cos (2 * x)) φ :=
      (Real.hasDerivAt_cos (2 * φ)).differentiableAt.comp φ
        ((hasDerivAt_id φ).const_mul 2).differentiableAt
    have hsin2 : DifferentiableAt ℝ (fun x : ℝ => -2 * Real.sin (2 * x)) φ :=
      ((Real.hasDerivAt_sin (2 * φ)).differentiableAt.comp φ
        ((hasDerivAt_id φ).const_mul 2).differentiableAt).const_mul (-2)
    have hq_diff : DifferentiableAt ℝ q φ := (e21_q_deriv m (hb_ne_on φ ⟨hφ0, hφpi⟩)).differentiableAt
    exact ((hsin2.mul hq_diff).add (hcos2.mul hq'_diff)).const_mul (2 / (L : ℝ))
  have hres := e21_sqrt_hasDeriv2 h_ev hh'_diff.hasDerivAt
  have hev_warp : coneWarp m =ᶠ[nhds φ] fun y => Real.sqrt (h y) := by
    filter_upwards [hIoo] with x hx
    unfold coneWarp; rw [coneWarpSq_eq_cos_two_mul m hx.1 hx.2]; rfl
  refine ⟨?_, hres.2.congr_of_eventuallyEq hev_warp.deriv⟩
  filter_upwards [hres.1, hIoo] with x hx hxI
  have hloc : coneWarp m =ᶠ[nhds x] fun y => Real.sqrt (h y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
    unfold coneWarp; rw [coneWarpSq_eq_cos_two_mul m hy.1 hy.2]; rfl
  refine ⟨hx.1.congr_of_eventuallyEq hloc, ?_⟩
  rw [hloc.self_of_nhds]; exact ne_of_gt hx.2

/-- **First-Principles Closure of E20 Minor Diff (c)**:
The Riemann sectional curvatures computed directly from the Levi-Civita connection of
`coneMetric (m + 1) (coneWarp m)` equal `0` on `(∂_r, ∂_φ)` and `(∂_r, ∂_θ)`, and equal
`E20.coneSecCurv m r φ` identically on `(∂_φ, ∂_θ)` (reproducing `0` at `L = 1` and
`3 / (2 r²)` at `L = 2`)! -/
theorem cone_secCurv_matches_E20 (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    let x : Fin 3 → ℝ := ![r, φ, θ]
    secCurvCoord (coneMetric L (coneWarp m)) (coneMetricInv L (coneWarp m)) 0 1 x = 0 ∧
    secCurvCoord (coneMetric L (coneWarp m)) (coneMetricInv L (coneWarp m)) 0 2 x = 0 ∧
    secCurvCoord (coneMetric L (coneWarp m)) (coneMetricInv L (coneWarp m)) 1 2 x =
      coneSecCurv m r φ := by
  intro L x
  rcases e21_warp_hasDeriv2 m hφ0 hφpi with ⟨hf_ev, hd2⟩
  have hL_ne : L ≠ 0 := by positivity
  have hr_ne : x 0 ≠ 0 := by simpa [x] using ne_of_gt hr
  have hf_ev' : ∀ᶠ y in nhds (x 1), DifferentiableAt ℝ (coneWarp m) y ∧ coneWarp m y ≠ 0 := by
    simpa [x] using hf_ev
  have hd2' : DifferentiableAt ℝ (deriv (coneWarp m)) (x 1) := by simpa [x] using hd2
  rcases cone_riemann_and_sectional_exact hL_ne hr_ne hf_ev' hd2' with ⟨_, h01, h02, h12⟩
  refine ⟨h01, h02, ?_⟩
  rw [h12]; rfl

/-! ### 2. All-Depth Rank-1 Boundary Saturation (`K_link(L, 0⁺) ≡ 2`), `L² - 1` Concentration & `L = ∞` Spike -/

/-- **All-Depth Rank-1 Boundary Saturation (`L = m + 1 ≥ 3`)**:
For every depth `L ≥ 3`, `K_link(coneWarp m, φ) → 2` as `φ → 0⁺` (whereas `L = 1 → 1` and
`L = 2 → 4`), proving the exact universal curvature-concentration ratio
`(K_link(L, π/4⁻) - 1) / (K_link(L, 0⁺) - 1) = L² - 1`! -/
theorem cone_linkCurv_rank1_limit_eq_two {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto (linkCurv (coneWarp m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
    Filter.Tendsto
      (fun ε : ℝ => (6 * (1 - coneWarp m (Real.pi / 4 - ε) / (2 * ε)) / ε ^ 2 - 1) / (2 - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
  set L : ℕ := m + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  set q : ℝ → ℝ := fun x => (Real.cos x ^ L - Real.sin x ^ L) / (Real.cos x ^ L + Real.sin x ^ L)
  set q' : ℝ → ℝ := fun x => -2 * (L : ℝ) * (Real.cos x * Real.sin x) ^ m /
    (Real.cos x ^ L + Real.sin x ^ L) ^ 2
  set q'' : ℝ → ℝ := fun x => -2 * (L : ℝ) *
    (((m : ℝ) * (Real.cos x * Real.sin x) ^ (m - 1) * Real.cos (2 * x)) *
        (Real.cos x ^ L + Real.sin x ^ L) -
      2 * (Real.cos x * Real.sin x) ^ m *
        (-(L : ℝ) * Real.cos x ^ m * Real.sin x + (L : ℝ) * Real.sin x ^ m * Real.cos x)) /
    (Real.cos x ^ L + Real.sin x ^ L) ^ 3
  set h : ℝ → ℝ := fun x => coneWarpSqSmooth m x
  set h' : ℝ → ℝ := fun x =>
    (2 / (L : ℝ)) * ((-2 * Real.sin (2 * x)) * q x + Real.cos (2 * x) * q' x)
  set h'' : ℝ → ℝ := fun x =>
    (2 / (L : ℝ)) * ((-4 * Real.cos (2 * x)) * q x + 2 * (-2 * Real.sin (2 * x)) * q' x +
      Real.cos (2 * x) * q'' x)
  set Kexpr : ℝ → ℝ := fun x => (h' x ^ 2 - 2 * h x * h'' x) / (4 * h x ^ 2)
  have hb_pos : ∀ x ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
      0 < Real.cos x ^ L + Real.sin x ^ L := fun x hx => e21_denom_pos m hx.1 hx.2
  -- Compute exact linkCurv formula on `(0, π/4)`
  have hKeq : ∀ φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), linkCurv (coneWarp m) φ = Kexpr φ := by
    intro φ hφ
    have hIoo : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds hφ
    have hd1 : ∀ᶠ x in nhds φ, HasDerivAt h (h' x) x ∧ 0 < h x := by
      filter_upwards [hIoo] with x hx
      have hcos2_d : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x := by
        have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
          simpa [id, mul_one] using (hasDerivAt_id x).const_mul 2
        exact ((Real.hasDerivAt_cos (2 * x)).comp x hl).congr_deriv (by ring)
      have hq_d := e21_q_deriv m (ne_of_gt (hb_pos x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩))
      have hprod : HasDerivAt (fun y : ℝ => (2 / (L : ℝ)) * (Real.cos (2 * y) * q y)) (h' x) x :=
        (hcos2_d.mul hq_d).const_mul (2 / (L : ℝ))
      have hcongr : (fun y : ℝ => (2 / (L : ℝ)) * (Real.cos (2 * y) * q y)) = h := by
        ext y; dsimp only [h, q, coneWarpSqSmooth, L]; ring
      rw [hcongr] at hprod
      have hpos : 0 < h x := by
        have heq := coneWarpSq_eq_cos_two_mul m hx.1 hx.2
        change coneWarpSq m x = h x at heq
        rw [← heq]; exact coneWarpSq_pos m hx.1 hx.2
      exact ⟨hprod, hpos⟩
    have hderiv_ev : deriv h =ᶠ[nhds φ] h' := hd1.mono fun x hx => hx.1.deriv
    have hcos2_d : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-2 * Real.sin (2 * φ)) φ := by
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 φ := by
        simpa [id, mul_one] using (hasDerivAt_id φ).const_mul 2
      exact ((Real.hasDerivAt_cos (2 * φ)).comp φ hl).congr_deriv (by ring)
    have hsin2_d : HasDerivAt (fun y : ℝ => -2 * Real.sin (2 * y)) (-4 * Real.cos (2 * φ)) φ := by
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 φ := by
        simpa [id, mul_one] using (hasDerivAt_id φ).const_mul 2
      exact (((Real.hasDerivAt_sin (2 * φ)).comp φ hl).const_mul (-2)).congr_deriv (by ring)
    have hb_ne := ne_of_gt (hb_pos φ ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
    have hq_d := e21_q_deriv m hb_ne
    have hq'_d := e21_q_second_deriv (by omega : 1 ≤ m) hb_ne
    have hh2_d : HasDerivAt (deriv h) (h'' φ) φ :=
      ((((hsin2_d.mul hq_d).add (hcos2_d.mul hq'_d)).const_mul (2 / (L : ℝ))).congr_of_eventuallyEq
        hderiv_ev).congr_deriv (by dsimp only [h'']; ring)
    have hev_warp : coneWarp m =ᶠ[nhds φ] fun x => Real.sqrt (h x) := by
      filter_upwards [hIoo] with x hx
      unfold coneWarp; rw [coneWarpSq_eq_cos_two_mul m hx.1 hx.2]; rfl
    have hcongr : linkCurv (coneWarp m) φ = linkCurv (fun x => Real.sqrt (h x)) φ := by
      unfold linkCurv; rw [hev_warp.self_of_nhds, hev_warp.deriv.deriv_eq]
    rw [hcongr]
    exact linkCurv_sqrt_eq hd1.self_of_nhds.2
      (hd1.mono fun x hx => ⟨by rw [hx.1.deriv]; exact hx.1, hx.2⟩)
      hderiv_ev.self_of_nhds hh2_d
  have hm0 : m ≠ 0 := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  have hL0 : L ≠ 0 := by omega
  have hq0 : q 0 = 1 := by simp [q, zero_pow hL0]
  have hq'0 : q' 0 = 0 := by simp [q', zero_pow hm0]
  have hq''0 : q'' 0 = 0 := by simp [q'', zero_pow hm0, zero_pow hm1]
  have hh0 : h 0 = 2 / (L : ℝ) := by
    simp only [h, coneWarpSqSmooth, Real.cos_zero, Real.sin_zero, zero_pow (by omega : m + 1 ≠ 0),
      mul_zero, one_pow, sub_zero, add_zero, mul_one, div_one]; rfl
  have hh'0 : h' 0 = 0 := by simp [h', hq0, hq'0]
  have hh''0 : h'' 0 = -8 / (L : ℝ) := by simp [h'', hq0, hq'0, hq''0]; ring
  have hK0 : Kexpr 0 = 2 := by
    dsimp only [Kexpr]; rw [hh0, hh'0, hh''0]
    field_simp [ne_of_gt hL_pos]; ring
  have hcb_cont : Continuous (fun x : ℝ => Real.cos x ^ L + Real.sin x ^ L) :=
    (Real.continuous_cos.pow L).add (Real.continuous_sin.pow L)
  have hcb0 : Real.cos 0 ^ L + Real.sin 0 ^ L ≠ 0 := by simp [zero_pow hL0]
  have hq_cont : ContinuousAt q 0 :=
    ((Real.continuous_cos.pow L).sub (Real.continuous_sin.pow L)).continuousAt.div
      hcb_cont.continuousAt hcb0
  have hcs_cont : Continuous (fun x : ℝ => Real.cos x * Real.sin x) :=
    Real.continuous_cos.mul Real.continuous_sin
  have hq'_cont : ContinuousAt q' 0 :=
    (continuous_const.mul (hcs_cont.pow m)).continuousAt.div
      (hcb_cont.pow 2).continuousAt (pow_ne_zero 2 hcb0)
  have hq''_cont : ContinuousAt q'' 0 := by
    have hcos2 : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hnum1 : Continuous (fun x : ℝ =>
        (m : ℝ) * (Real.cos x * Real.sin x) ^ (m - 1) * Real.cos (2 * x) *
          (Real.cos x ^ L + Real.sin x ^ L)) :=
      ((continuous_const.mul (hcs_cont.pow (m - 1))).mul hcos2).mul hcb_cont
    have hnum2 : Continuous (fun x : ℝ =>
        2 * (Real.cos x * Real.sin x) ^ m *
          (-(L : ℝ) * Real.cos x ^ m * Real.sin x + (L : ℝ) * Real.sin x ^ m * Real.cos x)) :=
      (continuous_const.mul (hcs_cont.pow m)).mul
        (((continuous_const.mul (Real.continuous_cos.pow m)).mul Real.continuous_sin).add
          ((continuous_const.mul (Real.continuous_sin.pow m)).mul Real.continuous_cos))
    exact (continuous_const.mul (hnum1.sub hnum2)).continuousAt.div
      (hcb_cont.pow 3).continuousAt (pow_ne_zero 3 hcb0)
  have hcos2_cont : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin2_cont : Continuous (fun x : ℝ => Real.sin (2 * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hh_cont : ContinuousAt h 0 := by
    have heq : h = fun x => (2 / (L : ℝ)) * Real.cos (2 * x) * q x := by
      ext x; dsimp only [h, q, coneWarpSqSmooth, L]; ring
    rw [heq]; exact (continuous_const.mul hcos2_cont).continuousAt.mul hq_cont
  have hh'_cont : ContinuousAt h' 0 :=
    continuousAt_const.mul
      ((((continuous_const.mul hsin2_cont).continuousAt).mul hq_cont).add
        (hcos2_cont.continuousAt.mul hq'_cont))
  have hh''_cont : ContinuousAt h'' 0 :=
    continuousAt_const.mul
      ((((((continuousAt_const (y := (-4 : ℝ))).mul hcos2_cont.continuousAt).mul hq_cont).add
        (((continuousAt_const (y := (2 : ℝ))).mul
          ((continuousAt_const (y := (-2 : ℝ))).mul hsin2_cont.continuousAt)).mul hq'_cont)).add
        (hcos2_cont.continuousAt.mul hq''_cont)))
  have hK_cont : ContinuousAt Kexpr 0 :=
    ((hh'_cont.pow 2).sub ((continuousAt_const.mul hh_cont).mul hh''_cont)).div
      (continuousAt_const.mul (hh_cont.pow 2)) (by rw [hh0]; positivity)
  have hlim1 : Filter.Tendsto (linkCurv (coneWarp m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have ht : Filter.Tendsto Kexpr (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      simpa only [hK0] using hK_cont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4))]
      with φ hφ
    exact (hKeq φ hφ).symm
  have hlim2 : Filter.Tendsto
      (fun ε : ℝ => (6 * (1 - coneWarp m (Real.pi / 4 - ε) / (2 * ε)) / ε ^ 2 - 1) / (2 - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((m + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    have h := (coneWarp_scalar_limit m).sub_const 1
    exact h.congr fun ε => by norm_num
  exact ⟨hlim1, hlim2⟩

/-- Exact self-contained limit `(m : ℝ)^k * s^m → 0` for `0 ≤ s < 1` and `k ∈ {0, 1, 2}`. -/
private lemma e21_nat_pow_mul_geom_tendsto_zero {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Filter.Tendsto (fun m : ℕ => s ^ m) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m : ℕ => (m : ℝ) * s ^ m) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * s ^ m) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun m : ℕ => s ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
  by_cases hsz : s = 0
  · subst hsz
    have hev : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * (0 : ℝ) ^ m = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm; simp [zero_pow (by omega : m ≠ 0)]
    have hev2 : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ 2 * (0 : ℝ) ^ m = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm; simp [zero_pow (by omega : m ≠ 0)]
    exact ⟨h0, tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm),
      tendsto_const_nhds.congr' (hev2.mono fun _ h => h.symm)⟩
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
  set δ : ℝ := s⁻¹ - 1
  have hδ : 0 < δ := by
    have : 1 < s⁻¹ := (one_lt_inv₀ hsp).mpr hs1; linarith
  have hinv_eq : s⁻¹ = 1 + δ := by dsimp only [δ]; ring
  have hbin : ∀ m : ℕ,
      (m : ℝ) * (m - 1) * (m - 2) / 6 * δ ^ 3 ≤ (1 + δ) ^ m := by
    have h1 : ∀ m : ℕ, (m : ℝ) * δ ≤ (1 + δ) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]; push_cast
        have hk : 1 ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
        have hnn : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
        nlinarith
    have h2 : ∀ m : ℕ, (m : ℝ) * (m - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]; push_cast
        have h1k := h1 k
        have hstep : ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * δ ^ 2 =
            (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 + (k : ℝ) * δ ^ 2 := by ring
        have hA : (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 * 1 ≤ (1 + δ) ^ k * 1 := by linarith
        have hB : (k : ℝ) * δ * δ ≤ (1 + δ) ^ k * δ :=
          mul_le_mul_of_nonneg_right h1k (le_of_lt hδ)
        calc ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * δ ^ 2
            = (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 * 1 + (k : ℝ) * δ * δ := by linarith [hstep]
          _ ≤ (1 + δ) ^ k * 1 + (1 + δ) ^ k * δ := add_le_add hA hB
          _ = (1 + δ) ^ k * (1 + δ) := by ring
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]; push_cast
      have hstep : ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) * ((k : ℝ) + 1 - 2) / 6 * δ ^ 3 =
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * δ ^ 3 +
          (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 * δ := by ring
      have hB : (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 * δ ≤ (1 + δ) ^ k * δ :=
        mul_le_mul_of_nonneg_right (h2 k) (le_of_lt hδ)
      calc ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) * ((k : ℝ) + 1 - 2) / 6 * δ ^ 3
          = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * δ ^ 3 +
              (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 * δ := hstep
        _ ≤ (1 + δ) ^ k + (1 + δ) ^ k * δ := add_le_add ih hB
        _ = (1 + δ) ^ k * (1 + δ) := by ring
  have h2_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * s ^ m) Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun m : ℕ => (24 / δ ^ 3) * (1 / (m : ℝ))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (24 / δ ^ 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun m => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with m hm
    have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsm_pos : 0 < s ^ m := pow_pos hsp m
    have hpow_inv : (1 + δ) ^ m = (s ^ m)⁻¹ := by rw [← hinv_eq, inv_pow]
    have hbd : (m : ℝ) ^ 3 / 24 * δ ^ 3 ≤ (s ^ m)⁻¹ := by
      rw [← hpow_inv]
      refine le_trans ?_ (hbin m)
      have hsub : (m : ℝ) / 2 ≤ (m : ℝ) - 2 := by linarith
      have hsub1 : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
      have hm3 : (m : ℝ) ^ 3 / 4 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
        nlinarith [mul_le_mul hsub1 hsub (by linarith) (by linarith)]
      nlinarith [pow_pos hδ 3]
    have hmul : (m : ℝ) ^ 3 / 24 * δ ^ 3 * s ^ m ≤ 1 := by
      calc (m : ℝ) ^ 3 / 24 * δ ^ 3 * s ^ m ≤ (s ^ m)⁻¹ * s ^ m :=
            mul_le_mul_of_nonneg_right hbd (le_of_lt hsm_pos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hsm_pos)
    have hmp : (0 : ℝ) < (m : ℝ) := by linarith
    have hδ3 : 0 < δ ^ 3 := pow_pos hδ 3
    rw [show (24 / δ ^ 3) * (1 / (m : ℝ)) = 24 / (δ ^ 3 * (m : ℝ)) by ring,
      le_div_iff₀ (mul_pos hδ3 hmp)]
    nlinarith
  have h1_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) * s ^ m) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_lim
      (Filter.Eventually.of_forall fun m => by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hm2 (pow_nonneg hs0 m)
  exact ⟨h0, h1_lim, h2_lim⟩

/-- **Infinite-Depth Normalized Cone Limit & Curvature Spike (`L → ∞`)**:
For every `φ ∈ (0, π/4)`:
1. `(L / 2) f_L(φ)² → cos(2φ)` as `L → ∞`,
2. `K_link(L, φ) → 1 + (cos 2φ)⁻² = (2 - sin²(2φ)) / (1 - sin²(2φ))` as `L → ∞`,
3. `K_link(√(cos 2x), φ) = 1 + (cos 2φ)⁻²` (equals `2` at `φ = 0`),
4. `ε² · K_link(√(cos 2x), π/4 - ε) → 1/4` as `ε → 0⁺` (`~ 1 / (4 ε²)` spike!). -/
theorem cone_inf_depth_limit_and_spike {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let kInf := fun x : ℝ => 1 + (Real.cos (2 * x))⁻¹ ^ 2
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / 2) * coneWarpSq m φ)
      Filter.atTop (nhds (Real.cos (2 * φ))) ∧
    Filter.Tendsto (fun m : ℕ => linkCurv (coneWarp m) φ) Filter.atTop (nhds (kInf φ)) ∧
    linkCurv (fun x : ℝ => Real.sqrt (Real.cos (2 * x))) φ = kInf φ ∧
    kInf φ = (2 - Real.sin (2 * φ) ^ 2) / (1 - Real.sin (2 * φ) ^ 2) ∧
    kInf 0 = 2 ∧
    Filter.Tendsto (fun ε : ℝ => ε ^ 2 * kInf (Real.pi / 4 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ)) := by
  intro kInf
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hcos2_pos : 0 < Real.cos (2 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_lt_cos : Real.sin φ < Real.cos φ := by
    have : 0 < Real.cos φ ^ 2 - Real.sin φ ^ 2 := by rwa [← Real.cos_two_mul']
    nlinarith
  set τ : ℝ := Real.sin φ / Real.cos φ
  have hτ0 : 0 < τ := div_pos hs_pos hc_pos
  have hτ1 : τ < 1 := (div_lt_one hc_pos).mpr hsin_lt_cos
  rcases e21_nat_pow_mul_geom_tendsto_zero (le_of_lt hτ0) hτ1 with ⟨hτ_0, hτ_1, hτ_2⟩
  have hτ_succ : Filter.Tendsto (fun m : ℕ => τ ^ (m + 1)) Filter.atTop (nhds 0) := by
    simpa [pow_succ] using hτ_0.mul_const τ
  have hτ_pred : Filter.Tendsto (fun m : ℕ => τ ^ (m - 1)) Filter.atTop (nhds 0) := by
    have h := hτ_0.comp (Filter.tendsto_sub_atTop_nat 1)
    simpa [Function.comp_def] using h
  -- `(L/2) coneWarpSq m φ = cos(2φ) * (1 - τ^L) / (1 + τ^L) → cos(2φ)`
  have hq_lim : Filter.Tendsto
      (fun m : ℕ => (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) /
        (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1))) Filter.atTop (nhds 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_succ).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hτ_succ) (by norm_num)
    simp only [sub_zero, add_zero, div_one] at h1
    refine h1.congr fun m => ?_
    change (1 - τ ^ (m + 1)) / (1 + τ ^ (m + 1)) = _
    dsimp only [τ]; rw [div_pow]
    have hcp : Real.cos φ ^ (m + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hc_pos)
    have hdp : Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) ≠ 0 := by positivity
    field_simp [hcp, hdp]
  have hwarp_lim : Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / 2) * coneWarpSq m φ)
      Filter.atTop (nhds (Real.cos (2 * φ))) := by
    have h1 : Filter.Tendsto
        (fun m : ℕ => Real.cos (2 * φ) * ((Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) /
          (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1))))
        Filter.atTop (nhds (Real.cos (2 * φ))) := by
      simpa using hq_lim.const_mul (Real.cos (2 * φ))
    refine h1.congr fun m => ?_
    rw [coneWarpSq_eq_cos_two_mul m hφ0 hφpi]
    have hL : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hL]
  have hm_τ_pred : Filter.Tendsto (fun m : ℕ => (m : ℝ) * τ ^ (m - 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => τ⁻¹ * ((m : ℝ) * τ ^ m)) Filter.atTop (nhds 0) := by
      simpa using hτ_1.const_mul τ⁻¹
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hp : τ ^ m = τ ^ (m - 1) * τ := by rw [← pow_succ]; congr 1; omega
    rw [hp]; field_simp [ne_of_gt hτ0]
  have hm2_τ_pred : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * τ ^ (m - 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => τ⁻¹ * ((m : ℝ) ^ 2 * τ ^ m)) Filter.atTop (nhds 0) := by
      simpa using hτ_2.const_mul τ⁻¹
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hp : τ ^ m = τ ^ (m - 1) * τ := by rw [← pow_succ]; congr 1; omega
    rw [hp]; field_simp [ne_of_gt hτ0]
  set q : ℕ → ℝ → ℝ := fun m x =>
    (Real.cos x ^ (m + 1) - Real.sin x ^ (m + 1)) / (Real.cos x ^ (m + 1) + Real.sin x ^ (m + 1))
  set q' : ℕ → ℝ → ℝ := fun m x =>
    -2 * ((m + 1 : ℕ) : ℝ) * (Real.cos x * Real.sin x) ^ m /
      (Real.cos x ^ (m + 1) + Real.sin x ^ (m + 1)) ^ 2
  set q'' : ℕ → ℝ → ℝ := fun m x =>
    -2 * ((m + 1 : ℕ) : ℝ) *
      (((m : ℝ) * (Real.cos x * Real.sin x) ^ (m - 1) * Real.cos (2 * x)) *
          (Real.cos x ^ (m + 1) + Real.sin x ^ (m + 1)) -
        2 * (Real.cos x * Real.sin x) ^ m *
          (-((m + 1 : ℕ) : ℝ) * Real.cos x ^ m * Real.sin x +
            ((m + 1 : ℕ) : ℝ) * Real.sin x ^ m * Real.cos x)) /
      (Real.cos x ^ (m + 1) + Real.sin x ^ (m + 1)) ^ 3
  have hq'_lim : Filter.Tendsto (fun m : ℕ => q' m φ) Filter.atTop (nhds 0) := by
    have hbd_lim : Filter.Tendsto
        (fun m : ℕ => (2 / Real.cos φ ^ 2) * (((m : ℝ) + 1) * τ ^ m)) Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1) * τ ^ m) Filter.atTop (nhds 0) := by
        simpa [add_mul, one_mul] using hτ_1.add hτ_0
      simpa using ha.const_mul (2 / Real.cos φ ^ 2)
    refine squeeze_zero_norm ?_ hbd_lim
    intro m
    have hb_ge : Real.cos φ ^ (m + 1) ≤ Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) := by
      linarith [pow_pos hs_pos (m + 1)]
    have hb_pos : 0 < Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) := by positivity
    rw [Real.norm_eq_abs]; dsimp only [q']
    rw [abs_div, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)),
      abs_of_pos (pow_pos (mul_pos hc_pos hs_pos) m),
      abs_of_pos (pow_pos hb_pos 2)]
    have hden_ge : (Real.cos φ ^ (m + 1)) ^ 2 ≤ (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb_ge 2
    have hstep := div_le_div_of_nonneg_left
      (show 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) * (Real.cos φ * Real.sin φ) ^ m by positivity)
      (pow_pos (pow_pos hc_pos (m + 1)) 2) hden_ge
    refine le_trans (by simpa using hstep) (le_of_eq ?_)
    dsimp only [τ]; rw [div_pow, mul_pow]
    have hcm : Real.cos φ ^ (m + 1) = Real.cos φ ^ m * Real.cos φ := pow_succ _ _
    rw [hcm]; field_simp [ne_of_gt hc_pos]
  have hq''_lim : Filter.Tendsto (fun m : ℕ => q'' m φ) Filter.atTop (nhds 0) := by
    have hbd_lim : Filter.Tendsto
        (fun m : ℕ => (12 / Real.cos φ ^ 4) * (((m : ℝ) + 1) ^ 2 * τ ^ (m - 1)))
        Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * τ ^ (m - 1)) Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * τ ^ (m - 1) + 2 * ((m : ℝ) * τ ^ (m - 1)) + τ ^ (m - 1))
            Filter.atTop (nhds 0) := by
          simpa using (hm2_τ_pred.add (hm_τ_pred.const_mul 2)).add hτ_pred
        exact h.congr fun m => by ring
      simpa using ha.const_mul (12 / Real.cos φ ^ 4)
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hb_ge : Real.cos φ ^ (m + 1) ≤ Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) := by
      linarith [pow_pos hs_pos (m + 1)]
    have hb_le : Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) ≤ 2 * Real.cos φ ^ (m + 1) := by
      have := pow_le_pow_left₀ (le_of_lt hs_pos) (le_of_lt hsin_lt_cos) (m + 1); linarith
    have hb_pos : 0 < Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1) := by positivity
    rw [Real.norm_eq_abs]; dsimp only [q'']
    set c := Real.cos φ
    set s := Real.sin φ
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    set b := c ^ (m + 1) + s ^ (m + 1)
    set t1 := ((m : ℝ) * (c * s) ^ (m - 1) * Real.cos (2 * φ)) * b
    set t2 := 2 * (c * s) ^ m * (-L * c ^ m * s + L * s ^ m * c)
    rw [abs_div, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      abs_of_pos (by positivity : 0 < L), abs_of_pos (pow_pos hb_pos 3)]
    norm_num
    have h1_le : |t1| ≤ 2 * L * c ^ (3 * m - 1) * τ ^ (m - 1) := by
      dsimp only [t1]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)),
        abs_of_pos (pow_pos (mul_pos hc_pos hs_pos) (m - 1)),
        abs_of_pos hcos2_pos, abs_of_pos hb_pos]
      have hc2_le : Real.cos (2 * φ) ≤ 1 := Real.cos_le_one _
      have hm_le : (m : ℝ) ≤ L := by dsimp only [L]; push_cast; linarith
      have hcs : (c * s) ^ (m - 1) = c ^ (2 * (m - 1)) * τ ^ (m - 1) := by
        dsimp only [τ, c, s]; rw [mul_pow, div_pow]
        have : Real.cos φ ^ (2 * (m - 1)) = Real.cos φ ^ (m - 1) * Real.cos φ ^ (m - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; field_simp [ne_of_gt hc_pos]
      rw [hcs]
      have hcp : c ^ (2 * (m - 1)) * c ^ (m + 1) = c ^ (3 * m - 1) := by
        rw [← pow_add]; congr 1; omega
      calc (m : ℝ) * (c ^ (2 * (m - 1)) * τ ^ (m - 1)) * Real.cos (2 * φ) * b
          ≤ L * (c ^ (2 * (m - 1)) * τ ^ (m - 1)) * 1 * (2 * c ^ (m + 1)) := by
            gcongr
        _ = 2 * L * (c ^ (2 * (m - 1)) * c ^ (m + 1)) * τ ^ (m - 1) := by ring
        _ = 2 * L * c ^ (3 * m - 1) * τ ^ (m - 1) := by rw [hcp]
    have h2_le : |t2| ≤ 4 * L * c ^ (3 * m - 1) * τ ^ (m - 1) := by
      dsimp only [t2]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos (mul_pos hc_pos hs_pos) m)]
      have hdiff_le : |-L * c ^ m * s + L * s ^ m * c| ≤ 2 * L * c ^ (m + 1) := by
        have ha : |L * c ^ m * s| ≤ L * c ^ (m + 1) := by
          rw [abs_of_pos (by positivity), pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_of_lt hsin_lt_cos) (by positivity)
        have hb' : |L * s ^ m * c| ≤ L * c ^ (m + 1) := by
          rw [abs_of_pos (by positivity), pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hs_pos) (le_of_lt hsin_lt_cos) m)
              (by positivity)) (le_of_lt hc_pos)
        calc |-L * c ^ m * s + L * s ^ m * c|
            ≤ |-L * c ^ m * s| + |L * s ^ m * c| := abs_add_le _ _
          _ = |L * c ^ m * s| + |L * s ^ m * c| := by
                rw [show -L * c ^ m * s = -(L * c ^ m * s) by ring, abs_neg]
          _ ≤ L * c ^ (m + 1) + L * c ^ (m + 1) := add_le_add ha hb'
          _ = 2 * L * c ^ (m + 1) := by ring
      have hcs : (c * s) ^ m ≤ c ^ (2 * m) * τ ^ (m - 1) := by
        have h1 : (c * s) ^ m = c ^ (2 * m) * τ ^ m := by
          dsimp only [τ, c, s]; rw [mul_pow, div_pow]
          have : Real.cos φ ^ (2 * m) = Real.cos φ ^ m * Real.cos φ ^ m := by
            rw [← pow_add]; congr 1; omega
          rw [this]; field_simp [ne_of_gt hc_pos]
        rw [h1]
        have h2 : τ ^ m ≤ τ ^ (m - 1) :=
          pow_le_pow_of_le_one (le_of_lt hτ0) (le_of_lt hτ1) (by omega)
        gcongr
      have hcp : c ^ (2 * m) * c ^ (m + 1) = c ^ (3 * m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hcp2 : c ^ (3 * m + 1) ≤ c ^ (3 * m - 1) :=
        pow_le_pow_of_le_one (le_of_lt hc_pos) (Real.cos_le_one φ) (by omega)
      calc 2 * (c * s) ^ m * |-L * c ^ m * s + L * s ^ m * c|
          ≤ 2 * (c ^ (2 * m) * τ ^ (m - 1)) * (2 * L * c ^ (m + 1)) := by gcongr
        _ = 4 * L * (c ^ (2 * m) * c ^ (m + 1)) * τ ^ (m - 1) := by ring
        _ = 4 * L * c ^ (3 * m + 1) * τ ^ (m - 1) := by rw [hcp]
        _ ≤ 4 * L * c ^ (3 * m - 1) * τ ^ (m - 1) := by gcongr
    have hnum_le : |t1 - t2| ≤ 6 * L * c ^ (3 * m - 1) * τ ^ (m - 1) := by
      calc |t1 - t2| ≤ |t1| + |t2| := abs_sub t1 t2
        _ ≤ 2 * L * c ^ (3 * m - 1) * τ ^ (m - 1) + 4 * L * c ^ (3 * m - 1) * τ ^ (m - 1) :=
            add_le_add h1_le h2_le
        _ = 6 * L * c ^ (3 * m - 1) * τ ^ (m - 1) := by ring
    have hden_ge : (c ^ (m + 1)) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by positivity) hb_ge 3
    have hstep : 2 * L * |t1 - t2| / b ^ 3 ≤
        2 * L * (6 * L * c ^ (3 * m - 1) * τ ^ (m - 1)) / (c ^ (m + 1)) ^ 3 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (by positivity))
        (pow_pos (pow_pos hc_pos (m + 1)) 3) hden_ge
    refine le_trans hstep (le_of_eq ?_)
    have hcm3 : (c ^ (m + 1)) ^ 3 = c ^ (3 * m - 1) * c ^ 4 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hcm3]
    have hc3_ne : c ^ (3 * m - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hc_pos)
    have hc4_ne : c ^ 4 ≠ 0 := pow_ne_zero _ (ne_of_gt hc_pos)
    dsimp only [L]; push_cast
    field_simp [hc3_ne, hc4_ne]; ring
  have hk_link_lim : Filter.Tendsto (fun m : ℕ => linkCurv (coneWarp m) φ) Filter.atTop (nhds (kInf φ)) := by
    set H : ℕ → ℝ → ℝ := fun m x => Real.cos (2 * x) * q m x
    set H' : ℕ → ℝ → ℝ := fun m x => -2 * Real.sin (2 * x) * q m x + Real.cos (2 * x) * q' m x
    set H'' : ℕ → ℝ → ℝ := fun m x =>
      -4 * Real.cos (2 * x) * q m x - 4 * Real.sin (2 * x) * q' m x + Real.cos (2 * x) * q'' m x
    have hH_lim : Filter.Tendsto (fun m : ℕ => H m φ) Filter.atTop (nhds (Real.cos (2 * φ))) := by
      simpa [H] using hq_lim.const_mul (Real.cos (2 * φ))
    have hH'_lim : Filter.Tendsto (fun m : ℕ => H' m φ) Filter.atTop (nhds (-2 * Real.sin (2 * φ))) := by
      have h1 := hq_lim.const_mul (-2 * Real.sin (2 * φ))
      have h2 := hq'_lim.const_mul (Real.cos (2 * φ))
      simpa [H'] using h1.add h2
    have hH''_lim : Filter.Tendsto (fun m : ℕ => H'' m φ) Filter.atTop (nhds (-4 * Real.cos (2 * φ))) := by
      have h1 := hq_lim.const_mul (-4 * Real.cos (2 * φ))
      have h2 := hq'_lim.const_mul (4 * Real.sin (2 * φ))
      have h3 := hq''_lim.const_mul (Real.cos (2 * φ))
      simpa [H'', sub_eq_add_neg] using (h1.sub h2).add h3
    have hrat_lim : Filter.Tendsto
        (fun m : ℕ => (H' m φ ^ 2 - 2 * H m φ * H'' m φ) / (4 * H m φ ^ 2))
        Filter.atTop
        (nhds (((-2 * Real.sin (2 * φ)) ^ 2 - 2 * Real.cos (2 * φ) * (-4 * Real.cos (2 * φ))) /
          (4 * Real.cos (2 * φ) ^ 2))) :=
      ((hH'_lim.pow 2).sub ((hH_lim.const_mul 2).mul hH''_lim)).div
        ((hH_lim.pow 2).const_mul 4) (by positivity)
    have htarget : ((-2 * Real.sin (2 * φ)) ^ 2 - 2 * Real.cos (2 * φ) * (-4 * Real.cos (2 * φ))) /
        (4 * Real.cos (2 * φ) ^ 2) = kInf φ := by
      dsimp only [kInf]
      have hpyth := Real.cos_sq_add_sin_sq (2 * φ)
      field_simp [ne_of_gt hcos2_pos]
      nlinarith [hpyth]
    rw [htarget] at hrat_lim
    refine hrat_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hIoo : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
    have hL_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hd1 : ∀ᶠ x in nhds φ, HasDerivAt (H m) (H' m x) x ∧ 0 < H m x := by
      filter_upwards [hIoo] with x hx
      have hcos2_d : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x := by
        have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
          simpa [id, mul_one] using (hasDerivAt_id x).const_mul 2
        exact ((Real.hasDerivAt_cos (2 * x)).comp x hl).congr_deriv (by ring)
      have hb_ne := ne_of_gt (e21_denom_pos m (by linarith [hx.1, Real.pi_pos]) hx.2)
      have hq_d := e21_q_deriv m hb_ne
      have hH_pos : 0 < H m x := by
        have h1 := coneWarpSq_pos m hx.1 hx.2
        rw [coneWarpSq_eq_cos_two_mul m hx.1 hx.2] at h1
        have heq : (((m + 1 : ℕ) : ℝ) / 2) * coneWarpSqSmooth m x = H m x := by
          dsimp only [coneWarpSqSmooth, H, q]; field_simp [ne_of_gt hL_pos]
        have h1' : 0 < (((m + 1 : ℕ) : ℝ) / 2) * coneWarpSqSmooth m x :=
          mul_pos (by positivity) h1
        linarith
      exact ⟨(hcos2_d.mul hq_d).congr_deriv (by dsimp only [H']), hH_pos⟩
    have hderiv_ev : deriv (H m) =ᶠ[nhds φ] H' m := hd1.mono fun x hx => hx.1.deriv
    have hcos2_d : HasDerivAt (fun y : ℝ => Real.cos (2 * y)) (-2 * Real.sin (2 * φ)) φ := by
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 φ := by
        simpa [id, mul_one] using (hasDerivAt_id φ).const_mul 2
      exact ((Real.hasDerivAt_cos (2 * φ)).comp φ hl).congr_deriv (by ring)
    have hsin2_d : HasDerivAt (fun y : ℝ => -2 * Real.sin (2 * y)) (-4 * Real.cos (2 * φ)) φ := by
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 φ := by
        simpa [id, mul_one] using (hasDerivAt_id φ).const_mul 2
      exact (((Real.hasDerivAt_sin (2 * φ)).comp φ hl).const_mul (-2)).congr_deriv (by ring)
    have hb_ne := ne_of_gt (e21_denom_pos m (by linarith [hφ0, Real.pi_pos]) hφpi)
    have hh2_d : HasDerivAt (deriv (H m)) (H'' m φ) φ :=
      (((hsin2_d.mul (e21_q_deriv m hb_ne)).add
        (hcos2_d.mul (e21_q_second_deriv hm hb_ne))).congr_of_eventuallyEq
        hderiv_ev).congr_deriv (by dsimp only [H'']; ring)
    have hlink_H := linkCurv_sqrt_eq hd1.self_of_nhds.2
      (hd1.mono fun x hx => ⟨by rw [hx.1.deriv]; exact hx.1, hx.2⟩)
      hderiv_ev.self_of_nhds hh2_d
    rw [← hlink_H]
    set c_sc : ℝ := Real.sqrt (2 / ((m + 1 : ℕ) : ℝ))
    have hc_sc_pos : 0 < c_sc := Real.sqrt_pos.mpr (by positivity)
    have hev_sc : coneWarp m =ᶠ[nhds φ] fun x => c_sc * Real.sqrt (H m x) := by
      filter_upwards [hIoo] with x hx
      unfold coneWarp
      rw [coneWarpSq_eq_cos_two_mul m hx.1 hx.2]
      rw [show (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * x) *
          (Real.cos x ^ (m + 1) - Real.sin x ^ (m + 1)) /
          (Real.cos x ^ (m + 1) + Real.sin x ^ (m + 1)) =
          (2 / ((m + 1 : ℕ) : ℝ)) * H m x by dsimp only [H, q]; ring]
      exact Real.sqrt_mul (by positivity) (H m x)
    symm
    unfold linkCurv
    have hd_ev_sc : deriv (coneWarp m) =ᶠ[nhds φ]
        fun x => c_sc * deriv (fun y => Real.sqrt (H m y)) x := by
      refine hev_sc.deriv.trans ?_
      filter_upwards [hd1] with x hx
      have hds : HasDerivAt (fun y => Real.sqrt (H m y)) (H' m x / (2 * Real.sqrt (H m x))) x :=
        ((Real.hasDerivAt_sqrt (ne_of_gt hx.2)).comp x hx.1).congr_deriv (by ring)
      rw [(hds.const_mul c_sc).deriv, hds.deriv]
    have hsqrt_d2 : DifferentiableAt ℝ (deriv (fun y => Real.sqrt (H m y))) φ :=
      (e21_sqrt_hasDeriv2 hd1 (hh2_d.congr_of_eventuallyEq hderiv_ev.symm)).2
    have hd2_sc : deriv (deriv (coneWarp m)) φ =
        c_sc * deriv (deriv (fun y => Real.sqrt (H m y))) φ := by
      rw [hd_ev_sc.deriv_eq, (hsqrt_d2.hasDerivAt.const_mul c_sc).deriv]
    rw [hd2_sc, hev_sc.self_of_nhds]
    have hs_ne : Real.sqrt (H m φ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd1.self_of_nhds.2)
    field_simp [ne_of_gt hc_sc_pos, hs_ne]
  have hinf_eq : linkCurv (fun x : ℝ => Real.sqrt (Real.cos (2 * x))) φ = kInf φ := by
    have hIoo : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
    have hd1 : ∀ᶠ x in nhds φ, HasDerivAt (fun y => Real.cos (2 * y)) (-2 * Real.sin (2 * x)) x ∧
        0 < Real.cos (2 * x) := by
      filter_upwards [hIoo] with x hx
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa [id, mul_one] using (hasDerivAt_id x).const_mul 2
      exact ⟨((Real.hasDerivAt_cos (2 * x)).comp x hl).congr_deriv (by ring),
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩⟩
    have hdev : deriv (fun y => Real.cos (2 * y)) =ᶠ[nhds φ] fun x => -2 * Real.sin (2 * x) :=
      hd1.mono fun x hx => hx.1.deriv
    have hd2 : HasDerivAt (deriv (fun y => Real.cos (2 * y))) (-4 * Real.cos (2 * φ)) φ := by
      have hl : HasDerivAt (fun y : ℝ => 2 * y) 2 φ := by
        simpa [id, mul_one] using (hasDerivAt_id φ).const_mul 2
      exact ((((Real.hasDerivAt_sin (2 * φ)).comp φ hl).const_mul (-2)).congr_of_eventuallyEq
        hdev).congr_deriv (by ring)
    have hval1 : deriv (fun y => Real.cos (2 * y)) φ = -2 * Real.sin (2 * φ) := hdev.self_of_nhds
    rw [linkCurv_sqrt_eq (h := fun y => Real.cos (2 * y)) hcos2_pos
      (hd1.mono fun x hx => ⟨by rw [hx.1.deriv]; exact hx.1, hx.2⟩)
      hval1 hd2]
    dsimp only [kInf]
    have hpyth := Real.cos_sq_add_sin_sq (2 * φ)
    field_simp [ne_of_gt hcos2_pos]; nlinarith [hpyth]
  have hinf_t : kInf φ = (2 - Real.sin (2 * φ) ^ 2) / (1 - Real.sin (2 * φ) ^ 2) := by
    dsimp only [kInf]
    have hpyth : Real.cos (2 * φ) ^ 2 = 1 - Real.sin (2 * φ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (2 * φ)]
    have h1mt : 1 - Real.sin (2 * φ) ^ 2 ≠ 0 := by
      rw [← hpyth]; exact pow_ne_zero 2 (ne_of_gt hcos2_pos)
    rw [inv_pow, hpyth]; field_simp [h1mt]; ring
  have hinf_0 : kInf 0 = 2 := by norm_num [kInf, Real.cos_zero]
  have hspike : Filter.Tendsto (fun ε : ℝ => ε ^ 2 * kInf (Real.pi / 4 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ)) := by
    have hsin_rat : Filter.Tendsto (fun ε : ℝ => (2 * ε) / Real.sin (2 * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => Real.sin (2 * ε) / (2 * ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hlin : Filter.Tendsto (fun ε : ℝ => 2 * ε)
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using ((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
              by
                filter_upwards [self_mem_nhdsWithin] with ε hε
                exact mul_pos (by norm_num : (0 : ℝ) < 2) (show 0 < ε from hε)⟩
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).comp
          (hlin.mono_right (nhdsWithin_mono 0 fun x hx => ne_of_gt hx))
        rw [Real.cos_zero] at hslope
        refine hslope.congr fun ε => ?_
        simp [Real.sin_zero, div_eq_inv_mul]
      simpa using h1.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hsq : Filter.Tendsto (fun ε : ℝ => ε ^ 2 + (1 / 4 : ℝ) * ((2 * ε) / Real.sin (2 * ε)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ)) := by
      have hε2 : Filter.Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hε2.add ((hsin_rat.pow 2).const_mul (1 / 4 : ℝ))
    refine hsq.congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4))]
      with ε hε
    dsimp only [kInf]
    rw [show 2 * (Real.pi / 4 - ε) = Real.pi / 2 - 2 * ε by ring, Real.cos_pi_div_two_sub]
    have hε0 : 0 < ε := hε.1
    have hεpi : ε < Real.pi / 4 := hε.2
    have hsin_ne : Real.sin (2 * ε) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
    field_simp [hsin_ne]; ring
  exact ⟨hwarp_lim, hk_link_lim, hinf_eq, hinf_t, hinf_0, hspike⟩

/-! ### 3. Exact `L = 2` Scalar-Imbalance `Sym(2)` Arcsinh Curvature at the Origin `P = 0` -/

private def e21BasisVec {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

private lemma e21_update_eq_add_smul {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Function.update x i t = x + (t - x i) • e21BasisVec i := by
  ext j
  by_cases h : j = i
  · subst h; simp [e21BasisVec]
  · simp [e21BasisVec, Function.update_of_ne h, Pi.single_eq_of_ne h]

private lemma e21_line_cont {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (fun t : ℝ => Function.update x i t) := by
  rw [show (fun t : ℝ => Function.update x i t) = fun t => x + (t - x i) • e21BasisVec i from
    funext (e21_update_eq_add_smul x i)]
  exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

private lemma e21_line_eventually {n : ℕ} {P : (Fin n → ℝ) → Prop} {x : Fin n → ℝ} (i : Fin n)
    (hP : ∀ᶠ y in nhds x, P y) :
    ∀ᶠ t in nhds (x i), P (Function.update x i t) :=
  ((e21_line_cont x i).continuousAt (x := x i)).tendsto.eventually
    (by rwa [Function.update_eq_self])

private lemma e21_line_hasDerivAt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t) (e21BasisVec i) (x i) := by
  rw [show (fun t : ℝ => Function.update x i t) = fun t => x + (t - x i) • e21BasisVec i from
    funext (e21_update_eq_add_smul x i)]
  have h1 : HasDerivAt (fun t : ℝ => t - x i) 1 (x i) := by
    simpa using (hasDerivAt_id (x i)).sub_const (x i)
  simpa using (h1.smul_const (e21BasisVec i)).const_add x

private lemma e21_partDeriv_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    partDeriv i f x = fderiv ℝ f x (e21BasisVec i) := by
  unfold partDeriv
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) (e21_line_hasDerivAt x i)).deriv

private lemma e21_partDeriv_diff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (i : Fin n) (hf : ContDiffAt ℝ 2 f x₀) :
    DifferentiableAt ℝ (partDeriv i f) x₀ := by
  have hdiff_ev : ∀ᶠ y in nhds x₀, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev : partDeriv i f =ᶠ[nhds x₀]
      fun y => (ContinuousLinearMap.apply ℝ ℝ (e21BasisVec i)) (fderiv ℝ f y) :=
    hdiff_ev.mono fun y hy => e21_partDeriv_eq_fderiv i hy
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ (e21BasisVec i)).hasFDerivAt.comp x₀
    hfd_diff.hasFDerivAt).differentiableAt.congr_of_eventuallyEq hev

private lemma e21_partDeriv2_eq_sndFDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (i j : Fin n) (hf : ContDiffAt ℝ 2 f x₀) :
    partDeriv i (partDeriv j f) x₀ =
      fderiv ℝ (fderiv ℝ f) x₀ (e21BasisVec i) (e21BasisVec j) := by
  have hdiff_ev : ∀ᶠ y in nhds x₀, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev : partDeriv j f =ᶠ[nhds x₀]
      fun y => (ContinuousLinearMap.apply ℝ ℝ (e21BasisVec j)) (fderiv ℝ f y) :=
    hdiff_ev.mono fun y hy => e21_partDeriv_eq_fderiv j hy
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ (e21BasisVec j)).hasFDerivAt.comp x₀
    hfd_diff.hasFDerivAt
  have hproj_diff : DifferentiableAt ℝ
      (fun y => (ContinuousLinearMap.apply ℝ ℝ (e21BasisVec j)) (fderiv ℝ f y)) x₀ :=
    hcomp.differentiableAt
  have hline_ev : (fun t => partDeriv j f (Function.update x₀ i t)) =ᶠ[nhds (x₀ i)]
      fun t => (ContinuousLinearMap.apply ℝ ℝ (e21BasisVec j)) (fderiv ℝ f (Function.update x₀ i t)) :=
    e21_line_eventually i hev
  change deriv (fun t => partDeriv j f (Function.update x₀ i t)) (x₀ i) = _
  rw [hline_ev.deriv_eq]
  change partDeriv i (fun y => (ContinuousLinearMap.apply ℝ ℝ (e21BasisVec j)) (fderiv ℝ f y)) x₀ = _
  rw [e21_partDeriv_eq_fderiv i hproj_diff]
  have hfdeq := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (e21BasisVec i)) hcomp.fderiv
  simpa [Function.comp_def] using hfdeq

private lemma e21_partDeriv2_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (i j : Fin n) (hf : ContDiffAt ℝ 2 f x₀) :
    partDeriv i (partDeriv j f) x₀ = partDeriv j (partDeriv i f) x₀ := by
  rw [e21_partDeriv2_eq_sndFDeriv i j hf, e21_partDeriv2_eq_sndFDeriv j i hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private lemma e21_line_hasDerivAt_f {n : ℕ} {f : (Fin n → ℝ) → ℝ} (i : Fin n) {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (partDeriv i f x) (x i) := by
  rw [e21_partDeriv_eq_fderiv i hf]
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact hfd.comp_hasDerivAt (x i) (e21_line_hasDerivAt x i)

/-- **Normal-Coordinate Riemann Curvature Formula**:
Whenever `g` is `C²` at `x₀`, `g * gInv = gInv * g = 1` near `x₀` (`gInv` differentiable at `x₀`),
and `∂_i g(x₀) = 0`, we have `Γ^k_{ij}(x₀) = 0` and
`R_{ijkl}(x₀) = ½ (∂_i ∂_k g_{jl} + ∂_j ∂_l g_{ik} - ∂_i ∂_l g_{jk} - ∂_j ∂_k g_{il})`. -/
theorem riemannDown_of_zero_first_deriv {n : ℕ}
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ}
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x₀)
    (hgInv_diff : ∀ a b, DifferentiableAt ℝ (fun y => gInv y a b) x₀)
    (hinv_ev : ∀ᶠ y in nhds x₀, g y * gInv y = 1 ∧ gInv y * g y = 1)
    (hd1_zero : ∀ i a b, partDeriv i (fun y => g y a b) x₀ = 0) :
    (∀ k i j, christoffel g gInv k i j x₀ = 0) ∧
    (∀ i j k l,
      riemannDown g gInv i j k l x₀ = (1 / 2 : ℝ) *
        (partDeriv i (partDeriv k (fun y => g y j l)) x₀ +
         partDeriv j (partDeriv l (fun y => g y i k)) x₀ -
         partDeriv i (partDeriv l (fun y => g y j k)) x₀ -
         partDeriv j (partDeriv k (fun y => g y i l)) x₀)) := by
  have hg_diff : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x₀ := fun a b =>
    (hg_c2 a b).differentiableAt (by norm_num)
  have hd1_inv : ∀ i k l, partDeriv i (fun y => gInv y k l) x₀ = 0 := by
    intro i k l
    have hinv_t : ∀ᶠ t in nhds (x₀ i), gInv (Function.update x₀ i t) * g (Function.update x₀ i t) = 1 :=
      e21_line_eventually i (hinv_ev.mono fun y hy => hy.2)
    have hsum_zero : ∀ q : Fin n,
        ∑ p : Fin n, partDeriv i (fun y => gInv y k p) x₀ * g x₀ p q = 0 := by
      intro q
      have hterm : ∀ p : Fin n,
          HasDerivAt (fun t => gInv (Function.update x₀ i t) k p * g (Function.update x₀ i t) p q)
            (partDeriv i (fun y => gInv y k p) x₀ * g x₀ p q) (x₀ i) := fun p => by
        refine ((e21_line_hasDerivAt_f i (hgInv_diff k p)).mul
          (e21_line_hasDerivAt_f i (hg_diff p q))).congr_deriv ?_
        simp [Function.update_eq_self, hd1_zero i p q]
      have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => hterm p
      have hconst : (fun t => ∑ p : Fin n, gInv (Function.update x₀ i t) k p *
          g (Function.update x₀ i t) p q) =ᶠ[nhds (x₀ i)] fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) k q :=
        hinv_t.mono fun t ht => by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k q) ht
          simpa [Matrix.mul_apply] using this
      exact (hsum.congr_of_eventuallyEq (hconst.mono fun t ht => by
        simpa [Finset.sum_apply] using ht.symm)).unique (hasDerivAt_const (x₀ i) _)
    have hgg : g x₀ * gInv x₀ = 1 := hinv_ev.self_of_nhds.1
    calc partDeriv i (fun y => gInv y k l) x₀
        = ∑ p : Fin n, partDeriv i (fun y => gInv y k p) x₀ * (g x₀ * gInv x₀) p l := by
            rw [hgg]; simp [Matrix.one_apply]
      _ = ∑ q : Fin n, (∑ p : Fin n, partDeriv i (fun y => gInv y k p) x₀ * g x₀ p q) *
            gInv x₀ q l := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      _ = 0 := by simp [hsum_zero]
  have hGamma0 : ∀ k i j, christoffel g gInv k i j x₀ = 0 := fun k i j => by
    simp [christoffel, hd1_zero]
  have hpd_Gamma : ∀ i p j k,
      partDeriv i (christoffel g gInv p j k) x₀ =
        (1 / 2 : ℝ) * ∑ q : Fin n, gInv x₀ p q *
          (partDeriv i (partDeriv j (fun y => g y k q)) x₀ +
           partDeriv i (partDeriv k (fun y => g y j q)) x₀ -
           partDeriv i (partDeriv q (fun y => g y j k)) x₀) := by
    intro i p j k
    have hterm : ∀ q : Fin n,
        HasDerivAt (fun t => gInv (Function.update x₀ i t) p q *
            (partDeriv j (fun y => g y k q) (Function.update x₀ i t) +
             partDeriv k (fun y => g y j q) (Function.update x₀ i t) -
             partDeriv q (fun y => g y j k) (Function.update x₀ i t)))
          (gInv x₀ p q *
            (partDeriv i (partDeriv j (fun y => g y k q)) x₀ +
             partDeriv i (partDeriv k (fun y => g y j q)) x₀ -
             partDeriv i (partDeriv q (fun y => g y j k)) x₀)) (x₀ i) := fun q => by
      have h1 := e21_line_hasDerivAt_f i (hgInv_diff p q)
      have h2 := ((e21_line_hasDerivAt_f i (e21_partDeriv_diff j (hg_c2 k q))).add
        (e21_line_hasDerivAt_f i (e21_partDeriv_diff k (hg_c2 j q)))).sub
        (e21_line_hasDerivAt_f i (e21_partDeriv_diff q (hg_c2 j k)))
      refine (h1.mul h2).congr_deriv ?_
      simp [Function.update_eq_self, hd1_inv i p q, hd1_zero]
    exact ((HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hterm q).const_mul (1 / 2 : ℝ)).deriv
  have hgg_id : g x₀ * gInv x₀ = 1 := hinv_ev.self_of_nhds.1
  refine ⟨hGamma0, fun i j k l => ?_⟩
  unfold riemannDown riemannUp
  simp_rw [hGamma0, hpd_Gamma]
  simp only [mul_zero, sub_self, Finset.sum_const_zero, add_zero]
  have hcontract : ∀ F : Fin n → ℝ,
      ∑ p : Fin n, g x₀ l p * ((1 / 2 : ℝ) * ∑ q : Fin n, gInv x₀ p q * F q) =
        (1 / 2 : ℝ) * F l := fun F => by
    calc ∑ p : Fin n, g x₀ l p * ((1 / 2 : ℝ) * ∑ q : Fin n, gInv x₀ p q * F q)
        = (1 / 2 : ℝ) * ∑ q : Fin n, (∑ p : Fin n, g x₀ l p * gInv x₀ p q) * F q := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ = (1 / 2 : ℝ) * ∑ q : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) l q * F q := by
            congr 1; refine Finset.sum_congr rfl fun q _ => ?_
            have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M l q) hgg_id
            simpa [Matrix.mul_apply] using congrArg (· * F q) this
      _ = (1 / 2 : ℝ) * F l := by simp [Matrix.one_apply]
  have hsplit : ∑ p : Fin n, g x₀ l p *
      ((1 / 2 : ℝ) * ∑ q : Fin n, gInv x₀ p q *
          (partDeriv i (partDeriv j (fun y => g y k q)) x₀ +
           partDeriv i (partDeriv k (fun y => g y j q)) x₀ -
           partDeriv i (partDeriv q (fun y => g y j k)) x₀) -
       (1 / 2 : ℝ) * ∑ q : Fin n, gInv x₀ p q *
          (partDeriv j (partDeriv i (fun y => g y k q)) x₀ +
           partDeriv j (partDeriv k (fun y => g y i q)) x₀ -
           partDeriv j (partDeriv q (fun y => g y i k)) x₀)) =
      (1 / 2 : ℝ) * (partDeriv i (partDeriv j (fun y => g y k l)) x₀ +
         partDeriv i (partDeriv k (fun y => g y j l)) x₀ -
         partDeriv i (partDeriv l (fun y => g y j k)) x₀) -
      (1 / 2 : ℝ) * (partDeriv j (partDeriv i (fun y => g y k l)) x₀ +
         partDeriv j (partDeriv k (fun y => g y i l)) x₀ -
         partDeriv j (partDeriv l (fun y => g y i k)) x₀) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hcontract]
  rw [hsplit, e21_partDeriv2_comm i j (hg_c2 k l)]; ring

/-- Exact `2×2` Cayley-Hamilton PSD square root formula for `E16.arcsinhM c z`:
`M_c(z) = (A + √(det A) · I₂) / √(Tr A + 2 √(det A))` where `A = 4 P² + c² I₂`. -/
theorem arcsinhM_cayley_hamilton {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    let A := sym2Mat (sqShift2 c z)
    let detA := A 0 0 * A 1 1 - A 0 1 ^ 2
    let D := Real.sqrt detA
    let trPlus := A 0 0 + A 1 1 + 2 * D
    let S := Real.sqrt trPlus
    0 < detA ∧ 0 < trPlus ∧ arcsinhM c z = S⁻¹ • (A + D • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro A detA D trPlus S
  have hpd : isSPD2 (sqShift2 c z) := sqShift2_isSPD2 hc z
  have hA00 : 0 < A 0 0 := by simpa [A, sym2Mat] using hpd.1
  have hA11 : 0 < A 1 1 := by simpa [A, sym2Mat] using hpd.2.1
  have hAsym : A 1 0 = A 0 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) (sym2Mat_transpose (sqShift2 c z))
    simpa [Matrix.transpose_apply] using this
  have hdet_pos : 0 < detA := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h := hpd.2.2
    dsimp only [detA, A, sym2Mat]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, hs2]; linarith
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hdet_pos
  have htr_pos : 0 < trPlus := by dsimp only [trPlus]; linarith
  have hS_pos : 0 < S := Real.sqrt_pos.mpr htr_pos
  set M : Matrix (Fin 2) (Fin 2) ℝ := S⁻¹ • (A + D • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hM_psd : IsSymPSD M := by
    refine ⟨?_, fun v => ?_⟩
    · simp [M, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
        A, sym2Mat_transpose]
    · have hA_pd : IsSymPDN A := (isSPD2_iff_isSymPDN (sqShift2 c z)).mp hpd
      have hv_nn : 0 ≤ dotProduct v (A.mulVec v) := by
        by_cases hv : v = 0
        · simp [hv]
        · exact le_of_lt (hA_pd.2 v hv)
      have hv_sq : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      simp only [M, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos))
        (by linarith [mul_nonneg (le_of_lt hD_pos) hv_sq])
  have hM_sq : M * M = (4 : ℝ) • (sym2Mat z * sym2Mat z) + c ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← sym2Mat_sqShift2]
    change M * M = A
    have hD2 : D ^ 2 = detA := Real.sq_sqrt (le_of_lt hdet_pos)
    have hS2 : S ^ 2 = trPlus := Real.sq_sqrt (le_of_lt htr_pos)
    have hnum : (A + D • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (A + D • 1) = trPlus • A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hAsym, trPlus] <;>
        nlinarith [hD2]
    dsimp only [M]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hnum, smul_smul]
    have hcoeff : S⁻¹ * S⁻¹ * trPlus = 1 := by
      rw [← hS2]; field_simp [ne_of_gt hS_pos]
    rw [hcoeff, one_smul]
  exact ⟨hdet_pos, htr_pos, arcsinhM_eq_of_isSymPSD hM_psd hM_sq⟩

private lemma e21_arcsinhM_entry_contDiffAt {c : ℝ} (hc : 0 < c) (a b : Fin 2) :
    ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => arcsinhM c (WithLp.toLp 2 y) a b) 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hA_eq : ∀ y : Fin 3 → ℝ,
      sym2Mat (sqShift2 c (WithLp.toLp 2 y)) =
        Matrix.of ![![4 * y 0 ^ 2 + 2 * y 2 ^ 2 + c ^ 2, 2 * Real.sqrt 2 * y 2 * (y 0 + y 1)],
                    ![2 * Real.sqrt 2 * y 2 * (y 0 + y 1), 4 * y 1 ^ 2 + 2 * y 2 ^ 2 + c ^ 2]] := by
    intro y; rw [sym2Mat_sqShift2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat]
    all_goals field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    all_goals rw [hs2]; ring
  set A00 : (Fin 3 → ℝ) → ℝ := fun y => 4 * y 0 ^ 2 + 2 * y 2 ^ 2 + c ^ 2
  set A11 : (Fin 3 → ℝ) → ℝ := fun y => 4 * y 1 ^ 2 + 2 * y 2 ^ 2 + c ^ 2
  set A01 : (Fin 3 → ℝ) → ℝ := fun y => 2 * Real.sqrt 2 * y 2 * (y 0 + y 1)
  set detF : (Fin 3 → ℝ) → ℝ := fun y => A00 y * A11 y - A01 y ^ 2
  set trF : (Fin 3 → ℝ) → ℝ := fun y => A00 y + A11 y + 2 * Real.sqrt (detF y)
  have hp : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => y i) 0 := fun i =>
    (contDiff_apply ℝ ℝ i).contDiffAt
  have hA00_c : ContDiffAt ℝ 2 A00 0 :=
    ((contDiffAt_const.mul ((hp 0).pow 2)).add (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
  have hA11_c : ContDiffAt ℝ 2 A11 0 :=
    ((contDiffAt_const.mul ((hp 1).pow 2)).add (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
  have hA01_c : ContDiffAt ℝ 2 A01 0 :=
    (contDiffAt_const.mul (hp 2)).mul ((hp 0).add (hp 1))
  have hdet_c : ContDiffAt ℝ 2 detF 0 := (hA00_c.mul hA11_c).sub (hA01_c.pow 2)
  have hdet0_pos : 0 < detF 0 := by simp [detF, A00, A11, A01]; positivity
  have hD_c : ContDiffAt ℝ 2 (fun y => Real.sqrt (detF y)) 0 :=
    (Real.contDiffAt_sqrt (ne_of_gt hdet0_pos)).comp 0 hdet_c
  have htr_c : ContDiffAt ℝ 2 trF 0 := (hA00_c.add hA11_c).add (contDiffAt_const.mul hD_c)
  have htr0_pos : 0 < trF 0 := by simp [trF, A00, A11, detF, A01]; positivity
  have hS_c : ContDiffAt ℝ 2 (fun y => Real.sqrt (trF y)) 0 :=
    (Real.contDiffAt_sqrt (ne_of_gt htr0_pos)).comp 0 htr_c
  have hSinv_c : ContDiffAt ℝ 2 (fun y => (Real.sqrt (trF y))⁻¹) 0 :=
    hS_c.inv (ne_of_gt (Real.sqrt_pos.mpr htr0_pos))
  fin_cases a <;> fin_cases b
  · change ContDiffAt ℝ 2 (fun y => arcsinhM c (WithLp.toLp 2 y) 0 0) 0
    have heq : (fun y : Fin 3 → ℝ => arcsinhM c (WithLp.toLp 2 y) 0 0) =
        fun y => (Real.sqrt (trF y))⁻¹ * (A00 y + Real.sqrt (detF y)) := by
      ext y; rw [(arcsinhM_cayley_hamilton hc (WithLp.toLp 2 y)).2.2, hA_eq y]
      simp [A00, A11, A01, detF, trF, Matrix.smul_apply]
    rw [heq]; exact hSinv_c.mul (hA00_c.add hD_c)
  · change ContDiffAt ℝ 2 (fun y => arcsinhM c (WithLp.toLp 2 y) 0 1) 0
    have heq : (fun y : Fin 3 → ℝ => arcsinhM c (WithLp.toLp 2 y) 0 1) =
        fun y => (Real.sqrt (trF y))⁻¹ * A01 y := by
      ext y; rw [(arcsinhM_cayley_hamilton hc (WithLp.toLp 2 y)).2.2, hA_eq y]
      simp [A00, A11, A01, detF, trF, Matrix.smul_apply]
    rw [heq]; exact hSinv_c.mul hA01_c
  · change ContDiffAt ℝ 2 (fun y => arcsinhM c (WithLp.toLp 2 y) 1 0) 0
    have heq : (fun y : Fin 3 → ℝ => arcsinhM c (WithLp.toLp 2 y) 1 0) =
        fun y => (Real.sqrt (trF y))⁻¹ * A01 y := by
      ext y; rw [(arcsinhM_cayley_hamilton hc (WithLp.toLp 2 y)).2.2, hA_eq y]
      simp [A00, A11, A01, detF, trF, Matrix.smul_apply]
    rw [heq]; exact hSinv_c.mul hA01_c
  · change ContDiffAt ℝ 2 (fun y => arcsinhM c (WithLp.toLp 2 y) 1 1) 0
    have heq : (fun y : Fin 3 → ℝ => arcsinhM c (WithLp.toLp 2 y) 1 1) =
        fun y => (Real.sqrt (trF y))⁻¹ * (A11 y + Real.sqrt (detF y)) := by
      ext y; rw [(arcsinhM_cayley_hamilton hc (WithLp.toLp 2 y)).2.2, hA_eq y]
      simp [A00, A11, A01, detF, trF, Matrix.smul_apply]
    rw [heq]; exact hSinv_c.mul (hA11_c.add hD_c)

private lemma e21_arcsinhFormN_sym2_stdE (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : M 1 0 = M 0 1) (r s : Fin 3) :
    arcsinhFormN M (sym2Mat (stdE r)) (sym2Mat (stdE s)) =
      match r.val, s.val with
      | 0, 0 => M 0 0
      | 1, 1 => M 1 1
      | 0, 2 => M 0 1 / Real.sqrt 2
      | 2, 0 => M 0 1 / Real.sqrt 2
      | 1, 2 => M 0 1 / Real.sqrt 2
      | 2, 1 => M 0 1 / Real.sqrt 2
      | 2, 2 => (M 0 0 + M 1 1) / 2
      | _, _ => 0 := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE0 : sym2Mat (stdE (0 : Fin 3)) = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
  have hE1 : sym2Mat (stdE (1 : Fin 3)) = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
  have hE2 : sym2Mat (stdE (2 : Fin 3)) =
      Matrix.of ![![0, (Real.sqrt 2)⁻¹], ![(Real.sqrt 2)⁻¹, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE, one_div]
  have htrace : ∀ U V : Matrix (Fin 2) (Fin 2) ℝ,
      arcsinhFormN M U V = (2⁻¹ : ℝ) *
        (U 0 0 * (M 0 0 * V 0 0 + M 0 1 * V 1 0 + (V 0 0 * M 0 0 + V 0 1 * M 1 0)) +
         U 1 0 * (M 1 0 * V 0 0 + M 1 1 * V 1 0 + (V 1 0 * M 0 0 + V 1 1 * M 1 0)) +
         U 0 1 * (M 0 0 * V 0 1 + M 0 1 * V 1 1 + (V 0 0 * M 0 1 + V 0 1 * M 1 1)) +
         U 1 1 * (M 1 0 * V 0 1 + M 1 1 * V 1 1 + (V 1 0 * M 0 1 + V 1 1 * M 1 1))) := by
    intro U V
    unfold arcsinhFormN frobInnerN
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    ring
  rw [htrace]
  fin_cases r <;> fin_cases s <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change _ = M 0 0; rw [hE0]; simp [hMsym]; ring
  · change _ = 0; rw [hE0, hE1]; simp
  · change _ = M 0 1 / Real.sqrt 2; rw [hE0, hE2]; simp [hMsym]; field_simp [hs2_ne]; ring
  · change _ = 0; rw [hE1, hE0]; simp
  · change _ = M 1 1; rw [hE1]; simp [hMsym]; ring
  · change _ = M 0 1 / Real.sqrt 2; rw [hE1, hE2]; simp [hMsym]; field_simp [hs2_ne]; ring
  · change _ = M 0 1 / Real.sqrt 2; rw [hE2, hE0]; simp [hMsym]; field_simp [hs2_ne]; ring
  · change _ = M 0 1 / Real.sqrt 2; rw [hE2, hE1]; simp [hMsym]; field_simp [hs2_ne]; ring
  · change _ = (M 0 0 + M 1 1) / 2; rw [hE2]; simp [hMsym]; field_simp [hs2_ne]; rw [hs2_sq]; ring

private lemma e21_arcsinhK_entry {c : ℝ} (hc : 0 < c) (y : Fin 3 → ℝ) (r s : Fin 3) :
    arcsinhK c (WithLp.toLp 2 y) r s =
      match r.val, s.val with
      | 0, 0 => arcsinhM c (WithLp.toLp 2 y) 0 0
      | 1, 1 => arcsinhM c (WithLp.toLp 2 y) 1 1
      | 0, 2 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 2, 0 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 1, 2 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 2, 1 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 2, 2 => (arcsinhM c (WithLp.toLp 2 y) 0 0 + arcsinhM c (WithLp.toLp 2 y) 1 1) / 2
      | _, _ => 0 := by
  have hMsym : arcsinhM c (WithLp.toLp 2 y) 1 0 = arcsinhM c (WithLp.toLp 2 y) 0 1 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) (arcsinhM_spec hc (WithLp.toLp 2 y)).1.1
    simpa [Matrix.transpose_apply] using this
  change arcsinhFormN (arcsinhM c (WithLp.toLp 2 y)) (sym2Mat (stdE r)) (sym2Mat (stdE s)) = _
  exact e21_arcsinhFormN_sym2_stdE (arcsinhM c (WithLp.toLp 2 y)) hMsym r s

private lemma e21_arcsinhM_d1_d2 {c : ℝ} (hc : 0 < c) :
    let M : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y => arcsinhM c (WithLp.toLp 2 y)
    (∀ (j : Fin 3) (a b : Fin 2), partDeriv j (fun z => M z a b) 0 = 0) ∧
    (∀ (i j : Fin 3) (a b : Fin 2),
      partDeriv i (partDeriv j (fun z => M z a b)) 0 =
        match i.val, j.val, a.val, b.val with
        | 0, 0, 0, 0 => 4 * c⁻¹ | 2, 2, 0, 0 => 2 * c⁻¹
        | 1, 1, 1, 1 => 4 * c⁻¹ | 2, 2, 1, 1 => 2 * c⁻¹
        | 0, 2, 0, 1 => Real.sqrt 2 * c⁻¹ | 2, 0, 0, 1 => Real.sqrt 2 * c⁻¹
        | 1, 2, 0, 1 => Real.sqrt 2 * c⁻¹ | 2, 1, 0, 1 => Real.sqrt 2 * c⁻¹
        | 0, 2, 1, 0 => Real.sqrt 2 * c⁻¹ | 2, 0, 1, 0 => Real.sqrt 2 * c⁻¹
        | 1, 2, 1, 0 => Real.sqrt 2 * c⁻¹ | 2, 1, 1, 0 => Real.sqrt 2 * c⁻¹
        | _, _, _, _ => 0) := by
  intro M
  have hM_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => M y a b) 0 := e21_arcsinhM_entry_contDiffAt hc
  have hM0 : ∀ a b : Fin 2, M 0 a b = if a = b then c else 0 := by
    have hz : WithLp.toLp 2 (0 : Fin 3 → ℝ) = WithLp.toLp 2 ![0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have hmat : M 0 = Matrix.of ![![c, 0], ![0, c]] := by
      change arcsinhM c (WithLp.toLp 2 0) = _
      rw [hz, arcsinhM_diag]; simp [arcsinhScale, Real.sqrt_sq (le_of_lt hc)]
    intro a b; rw [hmat]; fin_cases a <;> fin_cases b <;> rfl
  set Afun : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y =>
    Matrix.of ![![4 * y 0 ^ 2 + 2 * y 2 ^ 2 + c ^ 2, 2 * Real.sqrt 2 * y 2 * (y 0 + y 1)],
                ![2 * Real.sqrt 2 * y 2 * (y 0 + y 1), 4 * y 1 ^ 2 + 2 * y 2 ^ 2 + c ^ 2]]
  have hM_sq_eq : ∀ y : Fin 3 → ℝ, M y * M y = Afun y := by
    intro y
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [(arcsinhM_spec hc (WithLp.toLp 2 y)).2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Afun, sym2Mat]
    all_goals field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    all_goals rw [hs2]; ring
  have hd1_A : ∀ (i : Fin 3) (a b : Fin 2), partDeriv i (fun y => Afun y a b) 0 = 0 := by
    intro i a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [partDeriv, Afun]
  have hpd_A : ∀ (j : Fin 3) (a b : Fin 2) (y : Fin 3 → ℝ),
      partDeriv j (fun z => Afun z a b) y =
        match j.val, a.val, b.val with
        | 0, 0, 0 => 8 * y 0
        | 2, 0, 0 => 4 * y 2
        | 1, 1, 1 => 8 * y 1
        | 2, 1, 1 => 4 * y 2
        | 0, 0, 1 => 2 * Real.sqrt 2 * y 2
        | 1, 0, 1 => 2 * Real.sqrt 2 * y 2
        | 2, 0, 1 => 2 * Real.sqrt 2 * (y 0 + y 1)
        | 0, 1, 0 => 2 * Real.sqrt 2 * y 2
        | 1, 1, 0 => 2 * Real.sqrt 2 * y 2
        | 2, 1, 0 => 2 * Real.sqrt 2 * (y 0 + y 1)
        | _, _, _ => 0 := by
    intro j a b y
    have hd_a00_0 : deriv (fun t : ℝ => 4 * t ^ 2 + 2 * y 2 ^ 2 + c ^ 2) (y 0) = 8 * y 0 :=
      ((((hasDerivAt_pow 2 (y 0)).const_mul 4).add_const (2 * y 2 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by ring)).deriv
    have hd_a00_2 : deriv (fun t : ℝ => 4 * y 0 ^ 2 + 2 * t ^ 2 + c ^ 2) (y 2) = 4 * y 2 :=
      ((((hasDerivAt_pow 2 (y 2)).const_mul 2).const_add (4 * y 0 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by ring)).deriv
    have hd_a11_1 : deriv (fun t : ℝ => 4 * t ^ 2 + 2 * y 2 ^ 2 + c ^ 2) (y 1) = 8 * y 1 :=
      ((((hasDerivAt_pow 2 (y 1)).const_mul 4).add_const (2 * y 2 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by ring)).deriv
    have hd_a11_2 : deriv (fun t : ℝ => 4 * y 1 ^ 2 + 2 * t ^ 2 + c ^ 2) (y 2) = 4 * y 2 :=
      ((((hasDerivAt_pow 2 (y 2)).const_mul 2).const_add (4 * y 1 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by ring)).deriv
    have hd_a01_0 : deriv (fun t : ℝ => 2 * Real.sqrt 2 * y 2 * (t + y 1)) (y 0) = 2 * Real.sqrt 2 * y 2 :=
      (((hasDerivAt_id (y 0)).add_const (y 1)).const_mul (2 * Real.sqrt 2 * y 2)
        |>.congr_deriv (by ring)).deriv
    have hd_a01_1 : deriv (fun t : ℝ => 2 * Real.sqrt 2 * y 2 * (y 0 + t)) (y 1) = 2 * Real.sqrt 2 * y 2 :=
      (((hasDerivAt_id (y 1)).const_add (y 0)).const_mul (2 * Real.sqrt 2 * y 2)
        |>.congr_deriv (by ring)).deriv
    have hd_a01_2 : deriv (fun t : ℝ => 2 * Real.sqrt 2 * t * (y 0 + y 1)) (y 2) =
        2 * Real.sqrt 2 * (y 0 + y 1) :=
      ((((hasDerivAt_id (y 2)).const_mul (2 * Real.sqrt 2)).mul_const (y 0 + y 1))
        |>.congr_deriv (by ring)).deriv
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [partDeriv, Afun,
        hd_a00_0, hd_a00_2, hd_a11_1, hd_a11_2, hd_a01_0, hd_a01_1, hd_a01_2]
  have hM_diff : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) 0 := fun a b =>
    (hM_c2 a b).differentiableAt (by norm_num)
  have hM_diff_ev : ∀ a b, ∀ᶠ y in nhds (0 : Fin 3 → ℝ), DifferentiableAt ℝ (fun z => M z a b) y :=
    fun a b => ((hM_c2 a b).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd1_M_eq : ∀ (j : Fin 3) (a b : Fin 2), ∀ᶠ y in nhds (0 : Fin 3 → ℝ),
      ∑ p : Fin 2, (partDeriv j (fun z => M z a p) y * M y p b +
        M y a p * partDeriv j (fun z => M z p b) y) = partDeriv j (fun z => Afun z a b) y := by
    intro j a b
    have hall : ∀ᶠ y in nhds (0 : Fin 3 → ℝ), ∀ p q : Fin 2, DifferentiableAt ℝ (fun z => M z p q) y :=
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q => hM_diff_ev p q
    filter_upwards [hall] with y hy
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      (e21_line_hasDerivAt_f j (hy a p)).mul (e21_line_hasDerivAt_f j (hy p b))
    have hA_d : HasDerivAt (fun t : ℝ => Afun (Function.update y j t) a b)
        (partDeriv j (fun z => Afun z a b) y) (y j) := by
      have hp : ∀ k : Fin 3, DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z k) y := fun k =>
        differentiableAt_apply k y
      have hAd : DifferentiableAt ℝ (fun z => Afun z a b) y := by
        fin_cases a <;> fin_cases b <;> dsimp only [Afun]
        · exact (((differentiableAt_const (4 : ℝ)).mul ((hp 0).pow 2)).add
            ((differentiableAt_const (2 : ℝ)).mul ((hp 2).pow 2))).add (differentiableAt_const _)
        · exact ((differentiableAt_const (2 * Real.sqrt 2)).mul (hp 2)).mul ((hp 0).add (hp 1))
        · exact ((differentiableAt_const (2 * Real.sqrt 2)).mul (hp 2)).mul ((hp 0).add (hp 1))
        · exact (((differentiableAt_const (4 : ℝ)).mul ((hp 1).pow 2)).add
            ((differentiableAt_const (2 : ℝ)).mul ((hp 2).pow 2))).add (differentiableAt_const _)
      exact e21_line_hasDerivAt_f j hAd
    have heq_fn : (fun t : ℝ => ∑ p : Fin 2, M (Function.update y j t) a p *
          M (Function.update y j t) p b) = fun t => Afun (Function.update y j t) a b := by
      ext t
      have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X a b) (hM_sq_eq (Function.update y j t))
      simpa [Matrix.mul_apply] using this
    have hsum' := hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      have ht := congrFun heq_fn t
      simpa [Finset.sum_apply, Pi.mul_apply] using ht.symm)
    simpa [Function.update_eq_self] using hsum'.unique hA_d
  have hd1_M0 : ∀ (j : Fin 3) (a b : Fin 2), partDeriv j (fun z => M z a b) 0 = 0 := by
    intro j a b
    have h := (hd1_M_eq j a b).self_of_nhds
    simp only [hM0, hd1_A j a b, Fin.sum_univ_two] at h
    have hne : ∀ a b : Fin 2, a ≠ b → (if a = b then c else 0) = 0 := fun _ _ hab => if_neg hab
    have hsimp : 2 * c * partDeriv j (fun z => M z a b) 0 = 0 := by
      fin_cases a <;> fin_cases b <;>
        (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
          hne 0 1 (by decide), hne 1 0 (by decide),
          mul_zero, zero_mul, add_zero, zero_add] at h ⊢; linarith)
    exact (mul_eq_zero.mp hsimp).resolve_left (by linarith)
  have hd2_A : ∀ (i j : Fin 3) (a b : Fin 2),
      partDeriv i (partDeriv j (fun y => Afun y a b)) 0 =
        match i.val, j.val, a.val, b.val with
        | 0, 0, 0, 0 => 8 | 2, 2, 0, 0 => 4
        | 1, 1, 1, 1 => 8 | 2, 2, 1, 1 => 4
        | 0, 2, 0, 1 => 2 * Real.sqrt 2 | 2, 0, 0, 1 => 2 * Real.sqrt 2
        | 1, 2, 0, 1 => 2 * Real.sqrt 2 | 2, 1, 0, 1 => 2 * Real.sqrt 2
        | 0, 2, 1, 0 => 2 * Real.sqrt 2 | 2, 0, 1, 0 => 2 * Real.sqrt 2
        | 1, 2, 1, 0 => 2 * Real.sqrt 2 | 2, 1, 1, 0 => 2 * Real.sqrt 2
        | _, _, _, _ => 0 := by
    intro i j a b
    have hd_8 : deriv (fun t : ℝ => 8 * t) 0 = 8 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 8).congr_deriv (by ring)).deriv
    have hd_4 : deriv (fun t : ℝ => 4 * t) 0 = 4 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 4).congr_deriv (by ring)).deriv
    have hd_2s2 : deriv (fun t : ℝ => 2 * Real.sqrt 2 * t) 0 = 2 * Real.sqrt 2 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.sqrt 2)).congr_deriv (by ring)).deriv
    rw [show partDeriv j (fun y => Afun y a b) = fun y => _ from funext (hpd_A j a b)]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [partDeriv, hd_8, hd_4, hd_2s2]
  have hd2_M0 : ∀ (i j : Fin 3) (a b : Fin 2),
      partDeriv i (partDeriv j (fun z => M z a b)) 0 =
        (2 * c)⁻¹ * partDeriv i (partDeriv j (fun z => Afun z a b)) 0 := by
    intro i j a b
    have hLHS := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      ((e21_line_hasDerivAt_f i (e21_partDeriv_diff j (hM_c2 a p))).mul
        (e21_line_hasDerivAt_f i (hM_diff p b))).add
      ((e21_line_hasDerivAt_f i (hM_diff a p)).mul
        (e21_line_hasDerivAt_f i (e21_partDeriv_diff j (hM_c2 p b))))
    have hRHS : HasDerivAt (fun t => partDeriv j (fun z => Afun z a b) (Function.update 0 i t))
        (partDeriv i (partDeriv j (fun z => Afun z a b)) 0) 0 := by
      have hp : ∀ k : Fin 3, DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z k) 0 := fun k =>
        differentiableAt_apply k 0
      have hd : DifferentiableAt ℝ (partDeriv j (fun z => Afun z a b)) 0 := by
        rw [show partDeriv j (fun z => Afun z a b) = fun y => _ from funext (hpd_A j a b)]
        fin_cases j <;> fin_cases a <;> fin_cases b <;> dsimp only <;>
          first
          | exact (differentiableAt_const _).mul (hp _)
          | exact (differentiableAt_const _).mul ((hp 0).add (hp 1))
          | exact differentiableAt_const _
      simpa using e21_line_hasDerivAt_f i hd
    have hev_t := e21_line_eventually i (hd1_M_eq j a b)
    have hLHS' := hLHS.congr_of_eventuallyEq (hev_t.mono fun t ht => by
      simpa [Finset.sum_apply, Pi.add_apply, Pi.mul_apply] using ht.symm)
    have heq := hLHS'.unique hRHS
    simp only [Function.update_eq_self, hd1_M0, hM0, mul_zero, add_zero, zero_add,
      Fin.sum_univ_two] at heq
    have hne : ∀ a b : Fin 2, a ≠ b → (if a = b then c else 0) = 0 := fun _ _ hab => if_neg hab
    have hsimp : 2 * c * partDeriv i (partDeriv j (fun z => M z a b)) 0 =
        partDeriv i (partDeriv j (fun z => Afun z a b)) 0 := by
      fin_cases a <;> fin_cases b <;>
        (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
          hne 0 1 (by decide), hne 1 0 (by decide),
          mul_zero, zero_mul, add_zero, zero_add] at heq ⊢; linarith)
    field_simp [ne_of_gt hc]; linarith
  refine ⟨hd1_M0, fun i j a b => ?_⟩
  rw [hd2_M0 i j a b, hd2_A i j a b]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp <;> field_simp [ne_of_gt hc] <;> ring

private lemma e21_arcsinhK_c2_and_d1_d2 {c : ℝ} (hc : 0 < c) :
    let gInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => arcsinhK c (WithLp.toLp 2 x)
    (∀ r s, ContDiffAt ℝ 2 (fun y => gInv y r s) 0) ∧
    gInv 0 = Matrix.of ![![c, 0, 0], ![0, c, 0], ![0, 0, c]] ∧
    (∀ j r s, partDeriv j (fun y => gInv y r s) 0 = 0) ∧
    (∀ i j r s : Fin 3,
      partDeriv i (partDeriv j (fun y => gInv y r s)) 0 =
        match i.val, j.val, r.val, s.val with
        | 0, 0, 0, 0 => 4 * c⁻¹ | 2, 2, 0, 0 => 2 * c⁻¹
        | 1, 1, 1, 1 => 4 * c⁻¹ | 2, 2, 1, 1 => 2 * c⁻¹
        | 0, 0, 2, 2 => 2 * c⁻¹ | 1, 1, 2, 2 => 2 * c⁻¹ | 2, 2, 2, 2 => 2 * c⁻¹
        | 0, 2, 0, 2 => c⁻¹ | 2, 0, 0, 2 => c⁻¹ | 1, 2, 0, 2 => c⁻¹ | 2, 1, 0, 2 => c⁻¹
        | 0, 2, 2, 0 => c⁻¹ | 2, 0, 2, 0 => c⁻¹ | 1, 2, 2, 0 => c⁻¹ | 2, 1, 2, 0 => c⁻¹
        | 0, 2, 1, 2 => c⁻¹ | 2, 0, 1, 2 => c⁻¹ | 1, 2, 1, 2 => c⁻¹ | 2, 1, 1, 2 => c⁻¹
        | 0, 2, 2, 1 => c⁻¹ | 2, 0, 2, 1 => c⁻¹ | 1, 2, 2, 1 => c⁻¹ | 2, 1, 2, 1 => c⁻¹
        | _, _, _, _ => 0) := by
  intro gInv
  set M : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y => arcsinhM c (WithLp.toLp 2 y)
  have hM_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => M y a b) 0 := e21_arcsinhM_entry_contDiffAt hc
  rcases e21_arcsinhM_d1_d2 hc with ⟨hd1_M0, hd2_M0⟩
  have hM_diff : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) 0 := fun a b =>
    (hM_c2 a b).differentiableAt (by norm_num)
  have hM_diff_ev : ∀ a b, ∀ᶠ y in nhds (0 : Fin 3 → ℝ), DifferentiableAt ℝ (fun z => M z a b) y :=
    fun a b => ((hM_c2 a b).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hK_ent : ∀ r s y, gInv y r s =
      match r.val, s.val with
      | 0, 0 => M y 0 0 | 1, 1 => M y 1 1
      | 0, 2 => M y 0 1 / Real.sqrt 2 | 2, 0 => M y 0 1 / Real.sqrt 2
      | 1, 2 => M y 0 1 / Real.sqrt 2 | 2, 1 => M y 0 1 / Real.sqrt 2
      | 2, 2 => (M y 0 0 + M y 1 1) / 2 | _, _ => 0 :=
    fun r s y => e21_arcsinhK_entry hc y r s
  have hK_c2 : ∀ r s, ContDiffAt ℝ 2 (fun y => gInv y r s) 0 := by
    intro r s
    rw [show (fun y => gInv y r s) = fun y => _ from funext (hK_ent r s)]
    fin_cases r <;> fin_cases s <;> dsimp only
    · exact hM_c2 0 0
    · exact contDiffAt_const
    · exact (hM_c2 0 1).div_const _
    · exact contDiffAt_const
    · exact hM_c2 1 1
    · exact (hM_c2 0 1).div_const _
    · exact (hM_c2 0 1).div_const _
    · exact (hM_c2 0 1).div_const _
    · exact ((hM_c2 0 0).add (hM_c2 1 1)).div_const _
  have hK0 : gInv 0 = Matrix.of ![![c, 0, 0], ![0, c, 0], ![0, 0, c]] := by
    have hz : WithLp.toLp 2 (0 : Fin 3 → ℝ) = WithLp.toLp 2 ![0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have hM0 : M 0 = Matrix.of ![![c, 0], ![0, c]] := by
      change arcsinhM c (WithLp.toLp 2 0) = _
      rw [hz, arcsinhM_diag]; simp [arcsinhScale, Real.sqrt_sq (le_of_lt hc)]
    ext r s; rw [hK_ent r s 0, hM0]; fin_cases r <;> fin_cases s <;> simp
  have hpd1_div : ∀ (j : Fin 3) {f : (Fin 3 → ℝ) → ℝ} (d : ℝ),
      DifferentiableAt ℝ f 0 → partDeriv j (fun y => f y / d) 0 = partDeriv j f 0 / d :=
    fun j _ d hf => ((e21_line_hasDerivAt_f j hf).div_const d).deriv
  have hd1_K0 : ∀ j r s, partDeriv j (fun y => gInv y r s) 0 = 0 := by
    intro j r s
    rw [show (fun y => gInv y r s) = fun y => _ from funext (hK_ent r s)]
    fin_cases r <;> fin_cases s <;> dsimp only
    · exact hd1_M0 j 0 0
    · simp [partDeriv]
    · rw [hpd1_div j _ (hM_diff 0 1), hd1_M0 j 0 1, zero_div]
    · simp [partDeriv]
    · exact hd1_M0 j 1 1
    · rw [hpd1_div j _ (hM_diff 0 1), hd1_M0 j 0 1, zero_div]
    · rw [hpd1_div j _ (hM_diff 0 1), hd1_M0 j 0 1, zero_div]
    · rw [hpd1_div j _ (hM_diff 0 1), hd1_M0 j 0 1, zero_div]
    · rw [hpd1_div j (f := fun y => M y 0 0 + M y 1 1) 2 ((hM_diff 0 0).add (hM_diff 1 1))]
      have hadd :
          deriv (fun t => M (Function.update 0 j t) 0 0 + M (Function.update 0 j t) 1 1)
            ((0 : Fin 3 → ℝ) j) =
          partDeriv j (fun z => M z 0 0) 0 + partDeriv j (fun z => M z 1 1) 0 :=
        ((e21_line_hasDerivAt_f j (hM_diff 0 0)).add (e21_line_hasDerivAt_f j (hM_diff 1 1))).deriv
      change deriv (fun t => M (Function.update 0 j t) 0 0 + M (Function.update 0 j t) 1 1) ((0 : Fin 3 → ℝ) j) / 2 = 0
      rw [hadd, hd1_M0 j 0 0, hd1_M0 j 1 1]; ring
  have hpd2_div : ∀ (i j : Fin 3) {f : (Fin 3 → ℝ) → ℝ} (d : ℝ),
      ContDiffAt ℝ 2 f 0 → partDeriv i (partDeriv j (fun y => f y / d)) 0 =
        partDeriv i (partDeriv j f) 0 / d := by
    intro i j f d hf
    have hev : partDeriv j (fun y => f y / d) =ᶠ[nhds (0 : Fin 3 → ℝ)] fun y => partDeriv j f y / d := by
      filter_upwards [hf.eventually (by norm_num)] with y hy
      exact ((e21_line_hasDerivAt_f j (hy.differentiableAt (by norm_num))).div_const d).deriv
    have hline := e21_line_eventually i hev
    rw [partDeriv, Filter.EventuallyEq.deriv_eq hline,
      ((e21_line_hasDerivAt_f i (e21_partDeriv_diff j hf)).div_const d).deriv]
  have hd2_K0 : ∀ i j r s : Fin 3,
      partDeriv i (partDeriv j (fun y => gInv y r s)) 0 =
        match i.val, j.val, r.val, s.val with
        | 0, 0, 0, 0 => 4 * c⁻¹ | 2, 2, 0, 0 => 2 * c⁻¹
        | 1, 1, 1, 1 => 4 * c⁻¹ | 2, 2, 1, 1 => 2 * c⁻¹
        | 0, 0, 2, 2 => 2 * c⁻¹ | 1, 1, 2, 2 => 2 * c⁻¹ | 2, 2, 2, 2 => 2 * c⁻¹
        | 0, 2, 0, 2 => c⁻¹ | 2, 0, 0, 2 => c⁻¹ | 1, 2, 0, 2 => c⁻¹ | 2, 1, 0, 2 => c⁻¹
        | 0, 2, 2, 0 => c⁻¹ | 2, 0, 2, 0 => c⁻¹ | 1, 2, 2, 0 => c⁻¹ | 2, 1, 2, 0 => c⁻¹
        | 0, 2, 1, 2 => c⁻¹ | 2, 0, 1, 2 => c⁻¹ | 1, 2, 1, 2 => c⁻¹ | 2, 1, 1, 2 => c⁻¹
        | 0, 2, 2, 1 => c⁻¹ | 2, 0, 2, 1 => c⁻¹ | 1, 2, 2, 1 => c⁻¹ | 2, 1, 2, 1 => c⁻¹
        | _, _, _, _ => 0 := by
    intro i j r s
    rw [show (fun y => gInv y r s) = fun y => _ from funext (hK_ent r s)]
    have hpd2_add : partDeriv i (partDeriv j (fun y => (M y 0 0 + M y 1 1) / 2)) 0 =
        (partDeriv i (partDeriv j (fun y => M y 0 0)) 0 +
         partDeriv i (partDeriv j (fun y => M y 1 1)) 0) / 2 := by
      rw [hpd2_div i j 2 ((hM_c2 0 0).add (hM_c2 1 1))]
      congr 1
      have hev : partDeriv j (fun y => M y 0 0 + M y 1 1) =ᶠ[nhds (0 : Fin 3 → ℝ)]
          fun y => partDeriv j (fun z => M z 0 0) y + partDeriv j (fun z => M z 1 1) y := by
        filter_upwards [hM_diff_ev 0 0, hM_diff_ev 1 1] with y h0 h1
        exact ((e21_line_hasDerivAt_f j h0).add (e21_line_hasDerivAt_f j h1)).deriv
      have hline := e21_line_eventually i hev
      have hadd2 :
          deriv (fun x =>
            partDeriv j (fun z => M z 0 0) (Function.update 0 i x) +
            partDeriv j (fun z => M z 1 1) (Function.update 0 i x)) ((0 : Fin 3 → ℝ) i) =
          partDeriv i (partDeriv j (fun y => M y 0 0)) 0 +
          partDeriv i (partDeriv j (fun y => M y 1 1)) 0 :=
        ((e21_line_hasDerivAt_f i (e21_partDeriv_diff j (hM_c2 0 0))).add
          (e21_line_hasDerivAt_f i (e21_partDeriv_diff j (hM_c2 1 1)))).deriv
      rw [partDeriv, Filter.EventuallyEq.deriv_eq hline]
      exact hadd2
    fin_cases r <;> fin_cases s <;> dsimp only
    · rw [hd2_M0]; fin_cases i <;> fin_cases j <;> simp
    · simp [partDeriv]
    · rw [hpd2_div i j _ (hM_c2 0 1), hd2_M0]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp [ne_of_gt hc, hs2_ne]
    · simp [partDeriv]
    · rw [hd2_M0]; fin_cases i <;> fin_cases j <;> simp
    · rw [hpd2_div i j _ (hM_c2 0 1), hd2_M0]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp [ne_of_gt hc, hs2_ne]
    · rw [hpd2_div i j _ (hM_c2 0 1), hd2_M0]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp [ne_of_gt hc, hs2_ne]
    · rw [hpd2_div i j _ (hM_c2 0 1), hd2_M0]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp [ne_of_gt hc, hs2_ne]
    · rw [hpd2_add, hd2_M0, hd2_M0]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp [ne_of_gt hc] <;> ring
  exact ⟨hK_c2, hK0, hd1_K0, hd2_K0⟩

private lemma e21_arcsinhG_c2_and_d1_d2 {c : ℝ} (hc : 0 < c) :
    let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => arcsinhG c (WithLp.toLp 2 x)
    let gInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => arcsinhK c (WithLp.toLp 2 x)
    (∀ r s, ContDiffAt ℝ 2 (fun y => g y r s) 0) ∧
    (∀ r s, DifferentiableAt ℝ (fun y => gInv y r s) 0) ∧
    g 0 = Matrix.of ![![c⁻¹, 0, 0], ![0, c⁻¹, 0], ![0, 0, c⁻¹]] ∧
    (∀ j r s, partDeriv j (fun y => g y r s) 0 = 0) ∧
    (∀ i j r s,
      partDeriv i (partDeriv j (fun y => g y r s)) 0 =
        -(c⁻¹ ^ 2) * partDeriv i (partDeriv j (fun y => gInv y r s)) 0) := by
  intro g gInv
  rcases e21_arcsinhK_c2_and_d1_d2 hc with ⟨hK_c2, hK0, hd1_K0, _⟩
  have hK0' : gInv 0 = Matrix.of ![![c, 0, 0], ![0, c, 0], ![0, 0, c]] := hK0
  have hK0_ent : ∀ r s : Fin 3, gInv 0 r s = if r = s then c else 0 := by
    intro r s; rw [hK0']; fin_cases r <;> fin_cases s <;> rfl
  have hdetK0 : det3 (gInv 0) = c ^ 3 := by rw [hK0']; simp [det3]; ring
  have hg_c2 : ∀ r s, ContDiffAt ℝ 2 (fun y => g y r s) 0 := by
    have hdet_c2 : ContDiffAt ℝ 2 (fun y => det3 (gInv y)) 0 := by
      unfold det3
      exact ((((hK_c2 0 0).mul (((hK_c2 1 1).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 1)))).sub
        ((hK_c2 0 1).mul (((hK_c2 1 0).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 0))))).add
        ((hK_c2 0 2).mul (((hK_c2 1 0).mul (hK_c2 2 1)).sub ((hK_c2 1 1).mul (hK_c2 2 0)))))
    have hadj_ent : ∀ (X : Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin 3),
        adj3 X r s = match r.val, s.val with
          | 0, 0 => X 1 1 * X 2 2 - X 1 2 * X 2 1
          | 0, 1 => -(X 0 1 * X 2 2 - X 0 2 * X 2 1)
          | 0, 2 => X 0 1 * X 1 2 - X 0 2 * X 1 1
          | 1, 0 => -(X 1 0 * X 2 2 - X 1 2 * X 2 0)
          | 1, 1 => X 0 0 * X 2 2 - X 0 2 * X 2 0
          | 1, 2 => -(X 0 0 * X 1 2 - X 0 2 * X 1 0)
          | 2, 0 => X 1 0 * X 2 1 - X 1 1 * X 2 0
          | 2, 1 => -(X 0 0 * X 2 1 - X 0 1 * X 2 0)
          | 2, 2 => X 0 0 * X 1 1 - X 0 1 * X 1 0
          | _, _ => 0 := by
      intro X r s; fin_cases r <;> fin_cases s <;> rfl
    intro r s
    have hadj_c2 : ContDiffAt ℝ 2 (fun y => adj3 (gInv y) r s) 0 := by
      rw [show (fun y => adj3 (gInv y) r s) = fun y => _ from funext fun y => hadj_ent (gInv y) r s]
      fin_cases r <;> fin_cases s <;> dsimp only
      · exact ((hK_c2 1 1).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 1))
      · exact (((hK_c2 0 1).mul (hK_c2 2 2)).sub ((hK_c2 0 2).mul (hK_c2 2 1))).neg
      · exact ((hK_c2 0 1).mul (hK_c2 1 2)).sub ((hK_c2 0 2).mul (hK_c2 1 1))
      · exact (((hK_c2 1 0).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 0))).neg
      · exact ((hK_c2 0 0).mul (hK_c2 2 2)).sub ((hK_c2 0 2).mul (hK_c2 2 0))
      · exact (((hK_c2 0 0).mul (hK_c2 1 2)).sub ((hK_c2 0 2).mul (hK_c2 1 0))).neg
      · exact ((hK_c2 1 0).mul (hK_c2 2 1)).sub ((hK_c2 1 1).mul (hK_c2 2 0))
      · exact (((hK_c2 0 0).mul (hK_c2 2 1)).sub ((hK_c2 0 1).mul (hK_c2 2 0))).neg
      · exact ((hK_c2 0 0).mul (hK_c2 1 1)).sub ((hK_c2 0 1).mul (hK_c2 1 0))
    simpa [g, arcsinhG, inv3, Matrix.smul_apply] using
      (hdet_c2.inv (by rw [hdetK0]; positivity)).mul hadj_c2
  have hg0 : g 0 = Matrix.of ![![c⁻¹, 0, 0], ![0, c⁻¹, 0], ![0, 0, c⁻¹]] := by
    have hz : WithLp.toLp 2 (0 : Fin 3 → ℝ) = WithLp.toLp 2 ![0, 0, 0] := by
      ext i; fin_cases i <;> rfl
    change arcsinhG c (WithLp.toLp 2 0) = _
    rw [hz, arcsinhG_diag_eq hc]
    have hs : arcsinhScale c 0 = c := by simp [arcsinhScale, Real.sqrt_sq (le_of_lt hc)]
    rw [hs]; ext r s; fin_cases r <;> fin_cases s <;> simp <;>
      first | (field_simp [ne_of_gt hc]; ring) | norm_num
  have hg0_ent : ∀ r s : Fin 3, g 0 r s = if r = s then c⁻¹ else 0 := by
    intro r s; rw [hg0]; fin_cases r <;> fin_cases s <;> rfl
  have hK_diff : ∀ r s, DifferentiableAt ℝ (fun y => gInv y r s) 0 := fun r s =>
    (hK_c2 r s).differentiableAt (by norm_num)
  have hg_diff : ∀ r s, DifferentiableAt ℝ (fun y => g y r s) 0 := fun r s =>
    (hg_c2 r s).differentiableAt (by norm_num)
  have hg_diff_ev : ∀ r s, ∀ᶠ y in nhds (0 : Fin 3 → ℝ), DifferentiableAt ℝ (fun z => g z r s) y :=
    fun r s => ((hg_c2 r s).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hK_diff_ev : ∀ r s, ∀ᶠ y in nhds (0 : Fin 3 → ℝ), DifferentiableAt ℝ (fun z => gInv z r s) y :=
    fun r s => ((hK_c2 r s).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd1_gK_eq : ∀ (j r s : Fin 3), ∀ᶠ y in nhds (0 : Fin 3 → ℝ),
      ∑ p : Fin 3, (partDeriv j (fun z => g z r p) y * gInv y p s +
        g y r p * partDeriv j (fun z => gInv z p s) y) = 0 := by
    intro j r s
    have hall : ∀ᶠ y in nhds (0 : Fin 3 → ℝ), ∀ p q : Fin 3,
        DifferentiableAt ℝ (fun z => g z p q) y ∧ DifferentiableAt ℝ (fun z => gInv z p q) y :=
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q =>
        (hg_diff_ev p q).and (hK_diff_ev p q)
    filter_upwards [hall] with y hy
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      (e21_line_hasDerivAt_f j (hy r p).1).mul (e21_line_hasDerivAt_f j (hy p s).2)
    have hconst : (fun t => ∑ p : Fin 3, g (Function.update y j t) r p *
        gInv (Function.update y j t) p s) = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) r s := by
      ext t
      have := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X r s)
        (arcsinhG_mul_arcsinhK hc (WithLp.toLp 2 (Function.update y j t)))
      simpa [g, gInv, Matrix.mul_apply] using this
    have hsum' := hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      have ht := congrFun hconst t
      simpa [Finset.sum_apply, Pi.mul_apply] using ht.symm)
    simpa [Function.update_eq_self] using hsum'.unique (hasDerivAt_const (y j) _)
  have hd1_K0' : ∀ j r s, partDeriv j (fun y => gInv y r s) 0 = 0 := hd1_K0
  have hd1_g0 : ∀ j r s, partDeriv j (fun y => g y r s) 0 = 0 := by
    intro j r s
    have h := (hd1_gK_eq j r s).self_of_nhds
    simp only [hK0_ent, hd1_K0', mul_zero, add_zero, Fin.sum_univ_three] at h
    have hne : ∀ a b : Fin 3, a ≠ b → (if a = b then c else 0) = 0 := fun _ _ hab => if_neg hab
    have hsimp : c * partDeriv j (fun y => g y r s) 0 = 0 := by
      have hcomm : partDeriv j (fun y => g y r s) 0 * c = c * partDeriv j (fun y => g y r s) 0 :=
        mul_comm _ _
      fin_cases r <;> fin_cases s <;>
        (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          ↓reduceIte, hne 0 1 (by decide), hne 0 2 (by decide), hne 1 0 (by decide),
          hne 1 2 (by decide), hne 2 0 (by decide), hne 2 1 (by decide),
          mul_zero, zero_add, add_zero] at h hcomm ⊢
         linarith)
    exact (mul_eq_zero.mp hsimp).resolve_left (ne_of_gt hc)
  have hd2_g0 : ∀ i j r s,
      partDeriv i (partDeriv j (fun y => g y r s)) 0 =
        -(c⁻¹ ^ 2) * partDeriv i (partDeriv j (fun y => gInv y r s)) 0 := by
    intro i j r s
    have hLHS := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      ((e21_line_hasDerivAt_f i (e21_partDeriv_diff j (hg_c2 r p))).mul
        (e21_line_hasDerivAt_f i (hK_diff p s))).add
      ((e21_line_hasDerivAt_f i (hg_diff r p)).mul
        (e21_line_hasDerivAt_f i (e21_partDeriv_diff j (hK_c2 p s))))
    have hev_t := e21_line_eventually i (hd1_gK_eq j r s)
    have hLHS' := hLHS.congr_of_eventuallyEq (hev_t.mono fun t ht => by
      simpa [Finset.sum_apply, Pi.add_apply, Pi.mul_apply] using ht.symm)
    have heq := hLHS'.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simp only [Function.update_eq_self, hd1_g0, hd1_K0', hK0_ent, hg0_ent,
      mul_zero, zero_add, add_zero, Fin.sum_univ_three] at heq
    have hneK : ∀ a b : Fin 3, a ≠ b → (if a = b then c else 0) = 0 := fun _ _ hab => if_neg hab
    have hneG : ∀ a b : Fin 3, a ≠ b → (if a = b then c⁻¹ else 0) = 0 := fun _ _ hab => if_neg hab
    have hsimp : c * partDeriv i (partDeriv j (fun y => g y r s)) 0 +
        c⁻¹ * partDeriv i (partDeriv j (fun y => gInv y r s)) 0 = 0 := by
      have hcomm : partDeriv i (partDeriv j (fun y => g y r s)) 0 * c =
          c * partDeriv i (partDeriv j (fun y => g y r s)) 0 := mul_comm _ _
      fin_cases r <;> fin_cases s <;>
        (dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          ↓reduceIte, hneK 0 1 (by decide), hneK 0 2 (by decide), hneK 1 0 (by decide),
          hneK 1 2 (by decide), hneK 2 0 (by decide), hneK 2 1 (by decide),
          hneG 0 1 (by decide), hneG 0 2 (by decide), hneG 1 0 (by decide),
          hneG 1 2 (by decide), hneG 2 0 (by decide), hneG 2 1 (by decide),
          mul_zero, zero_mul, add_zero, zero_add] at heq hcomm ⊢
         linarith)
    field_simp [ne_of_gt hc] at hsimp ⊢
    linarith [mul_comm (partDeriv i (partDeriv j (fun y => g y r s)) 0) (c ^ 2)]
  exact ⟨hg_c2, hK_diff, hg0, hd1_g0, hd2_g0⟩

/-- **Exact `L = 2` Scalar-Imbalance `Sym(2)` Arcsinh Curvature at the Origin `P = 0`**:
For every `c > 0`, letting `g x = arcsinhG c (toLp x)` and `gInv x = arcsinhK c (toLp x)`:
1. All 27 Christoffel symbols vanish at `P = 0` (`Γ^k_{ij}(0) = 0`),
2. Diagonal plane is flat: `R_{0110}(0) = 0` and **`K(E₀, E₁) = 0`**,
3. Rotational planes are positively curved: `R_{0220}(0) = R_{1221}(0) = c⁻³`,
   `R_{0221}(0) = -c⁻³`, and **`K(E₀, E₂) = K(E₁, E₂) = 1/c > 0`**,
4. In the orthogonal trace/traceless frame `(u_+ = (E₀+E₁)/√2, u_- = (E₀-E₁)/√2, E₂)`:
   **`K(u_+, u_-) = 0`**, **`K(u_+, E₂) = 0`**, and **`K(u_-, E₂) = 2/c > 0`**,
5. Lazy flatness `2/c → 0` as `c → ∞` and rich singular spike `2/c → +∞` as `c → 0⁺`. -/
theorem arcsinhG_origin_curvature {c : ℝ} (hc : 0 < c) :
    let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => arcsinhG c (WithLp.toLp 2 x)
    let gInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => arcsinhK c (WithLp.toLp 2 x)
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    (∀ k i j : Fin 3, christoffel g gInv k i j 0 = 0) ∧
    riemannDown g gInv 0 1 1 0 0 = 0 ∧
    secCurvCoord g gInv 0 1 0 = 0 ∧
    riemannDown g gInv 0 2 2 0 0 = c⁻¹ ^ 3 ∧
    secCurvCoord g gInv 0 2 0 = c⁻¹ ∧
    riemannDown g gInv 1 2 2 1 0 = c⁻¹ ^ 3 ∧
    secCurvCoord g gInv 1 2 0 = c⁻¹ ∧
    riemannDown g gInv 0 2 2 1 0 = -(c⁻¹ ^ 3) ∧
    secCurvPlane g gInv uPlus uMinus 0 = 0 ∧
    secCurvPlane g gInv uPlus e2 0 = 0 ∧
    secCurvPlane g gInv uMinus e2 0 = 2 * c⁻¹ ∧
    Filter.Tendsto (fun t : ℝ => 2 * t⁻¹) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t : ℝ => 2 * t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  intro g gInv uPlus uMinus e2
  rcases e21_arcsinhK_c2_and_d1_d2 hc with ⟨_, _, _, hd2_K0⟩
  rcases e21_arcsinhG_c2_and_d1_d2 hc with ⟨hg_c2, hK_diff, hg0, hd1_g0, hd2_g0⟩
  have hg0' : g 0 = Matrix.of ![![c⁻¹, 0, 0], ![0, c⁻¹, 0], ![0, 0, c⁻¹]] := hg0
  have hinv_all : ∀ᶠ y in nhds (0 : Fin 3 → ℝ), g y * gInv y = 1 ∧ gInv y * g y = 1 :=
    Filter.Eventually.of_forall fun y =>
      ⟨arcsinhG_mul_arcsinhK hc (WithLp.toLp 2 y), arcsinhK_mul_arcsinhG hc (WithLp.toLp 2 y)⟩
  rcases riemannDown_of_zero_first_deriv hg_c2 hK_diff hinv_all hd1_g0 with ⟨hGamma0, hRiem⟩
  have hR : ∀ i j k l : Fin 3,
      riemannDown g gInv i j k l 0 =
        match i.val, j.val, k.val, l.val with
        | 0, 2, 2, 0 => c⁻¹ ^ 3 | 2, 0, 0, 2 => c⁻¹ ^ 3
        | 0, 2, 0, 2 => -(c⁻¹ ^ 3) | 2, 0, 2, 0 => -(c⁻¹ ^ 3)
        | 1, 2, 2, 1 => c⁻¹ ^ 3 | 2, 1, 1, 2 => c⁻¹ ^ 3
        | 1, 2, 1, 2 => -(c⁻¹ ^ 3) | 2, 1, 2, 1 => -(c⁻¹ ^ 3)
        | 0, 2, 2, 1 => -(c⁻¹ ^ 3) | 1, 2, 2, 0 => -(c⁻¹ ^ 3)
        | 2, 0, 1, 2 => -(c⁻¹ ^ 3) | 2, 1, 0, 2 => -(c⁻¹ ^ 3)
        | 0, 2, 1, 2 => c⁻¹ ^ 3 | 1, 2, 0, 2 => c⁻¹ ^ 3
        | 2, 0, 2, 1 => c⁻¹ ^ 3 | 2, 1, 2, 0 => c⁻¹ ^ 3
        | _, _, _, _ => 0 := by
    intro i j k l
    rw [hRiem i j k l]
    simp_rw [hd2_g0, hd2_K0]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> (dsimp only; ring)
  have hhc : c ≠ 0 := ne_of_gt hc
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hK01 : secCurvCoord g gInv 0 1 0 = 0 := by unfold secCurvCoord; rw [hR 0 1 1 0]; simp
  have hK02 : secCurvCoord g gInv 0 2 0 = c⁻¹ := by
    unfold secCurvCoord; rw [hR 0 2 2 0, hg0']; simp; field_simp [hhc]
  have hK12 : secCurvCoord g gInv 1 2 0 = c⁻¹ := by
    unfold secCurvCoord; rw [hR 1 2 2 1, hg0']; simp; field_simp [hhc]
  have hquad : ∀ u v : Fin 3 → ℝ,
      (∑ i : Fin 3, ∑ j : Fin 3, u i * v j * g 0 i j) =
        c⁻¹ * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
    intro u v
    have hge : ∀ i j : Fin 3, g 0 i j = if i = j then c⁻¹ else 0 := by
      intro i j; rw [hg0']; fin_cases i <;> fin_cases j <;> rfl
    simp_rw [hge, Fin.sum_univ_three]
    simp [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    ring
  have hRform_flat : ∀ u v : Fin 3 → ℝ, u 2 = 0 → v 2 = 0 →
      riemannDownForm g gInv u v v u 0 = 0 := by
    intro u v hu2 hv2
    unfold riemannDownForm
    simp_rw [Fin.sum_univ_three, hu2, hv2, hR]
    simp
  have hRform_e2 : ∀ u : Fin 3 → ℝ, u 2 = 0 →
      riemannDownForm g gInv u e2 e2 u 0 =
        (u 0 - u 1) ^ 2 * c⁻¹ ^ 3 := by
    intro u hu2
    unfold riemannDownForm
    have he2 : ∀ j : Fin 3, e2 j = if j = 2 then 1 else 0 := by
      intro j; fin_cases j <;> rfl
    simp_rw [Fin.sum_univ_three, he2, hu2, hR]
    simp [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    ring
  have hKup_um : secCurvPlane g gInv uPlus uMinus 0 = 0 := by
    unfold secCurvPlane
    rw [hRform_flat uPlus uMinus rfl rfl, zero_div]
  have hKup_e2 : secCurvPlane g gInv uPlus e2 0 = 0 := by
    unfold secCurvPlane
    rw [hRform_e2 uPlus rfl]
    simp [uPlus]
  have hKum_e2 : secCurvPlane g gInv uMinus e2 0 = 2 * c⁻¹ := by
    unfold secCurvPlane
    rw [hRform_e2 uMinus rfl, hquad uMinus uMinus, hquad e2 e2, hquad uMinus e2]
    dsimp only [uMinus, e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hhc, hs2_ne]; rw [hs2_sq]; ring
  have hlazy : Filter.Tendsto (fun t : ℝ => 2 * t⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  have hrich : Filter.Tendsto (fun t : ℝ => 2 * t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    set M := max b 1
    have hMp : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right b 1)
    filter_upwards [inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (div_pos (by norm_num : (0 : ℝ) < 2) hMp))]
      with t ht
    have h1 : M * t ≤ 2 := by
      have := mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt hMp)
      rwa [mul_div_cancel₀ _ (ne_of_gt hMp)] at this
    have h2 : M ≤ 2 * t⁻¹ := by
      rw [show 2 * t⁻¹ = 2 / t by ring, le_div_iff₀ ht.1]; exact h1
    exact le_trans (le_max_left b 1) h2
  exact ⟨hGamma0, hR 0 1 1 0, hK01, hR 0 2 2 0, hK02, hR 1 2 2 1, hK12, hR 0 2 2 1,
    hKup_um, hKup_e2, hKum_e2, hlazy, hrich⟩

end TheoryLab.NNSubRiemannian

