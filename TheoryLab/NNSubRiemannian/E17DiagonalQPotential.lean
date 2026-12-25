import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.E12FactorizationMirrorTrichotomy
import TheoryLab.NNSubRiemannian.E16MatrixArcsinh

/-!
# E17: Diagonal `L = 2` Arcsinh Q-Potential Implicit Bias (`ℓ₂ ↔ ℓ₁` Phase Transition) & Exact Matrix-vs-Spectral Daleckii-Krein `tanh δ / δ` Gap

Connects `E12` (diagonal unbalanced `L = 2` arcsinh mirror potential `arcsinhScalar`) and `E16`
(matrix `L = 2` scalar-imbalance `C = c I_n` arcsinh metric `arcsinhG c`) to the Woodworth et al.
(2020) kernel-to-rich implicit-bias phase transition and isolates the **exact** analytic reason
matrix factorization fails to be a spectral mirror descent for every finite `c > 0`:

1. **Normalized Arcsinh Q-Potential, Strict Convexity & Bregman KKT Uniqueness**:
   - `qPot c x := arcsinhScalar c x - arcsinhScalar c 0 - arcsinhScalar' c 0 * x` (normalized
     Bregman divergence of `E12.arcsinhScalar` from `0`), with `qPot c 0 = 0`, evenness
     `qPot c (-x) = qPot c x`, exact derivative `qPot' c x = (1/2) arsinhFun (2 x / c)`,
     and strictly positive curvature `qPot'' c x = (arcsinhScale c x)⁻¹ > 0`.
   - `qPot_bregman_nonneg_and_eq_zero_iff` & `qPot_strictConvex`: global strict convexity on `ℝ`.
   - `qBregman_pythagorean`, `bregman_kkt_unique_minimizer`, `bregman_flow_unique_minimizer`, and
     `diag2_flow_kkt_unique_minimizer`: any feasible interpolator (`X p* = y`) with dual certificate
     `∇ Q_c(p*) - ∇ Q_c(p₀) = Xᵀ ν` (in particular, any `diag2Net` unbalanced gradient-flow solution)
     is the **unique global minimizer** of `D_{Q_c}(p, p₀)` over `{p | X p = y}`.
2. **Exact Sharp `ℓ₂` (Lazy) ↔ `ℓ₁` (Rich) Phase Transition**:
   - Global lazy sandwich `c / √(4R² + c²) · (x²/2) ≤ c · qPot c x ≤ x²/2` on `|x| ≤ R`, giving
     uniform convergence on every bounded box `[-R, R]^d` as `c → ∞`, and general constrained
     minimizer convergence `c · Q_c(p*(c)) → ½ ‖p₂‖₂²` and `½ ‖p*(c)‖₂² → ½ ‖p₂‖₂²`.
   - Global rich lower bound `qPot c x ≥ (1/2) |x| log(1/c) - 1/8` (ALL `c > 0, x ∈ ℝ`!) and
     bounded-box upper bound, giving uniform convergence `(2 / log(1/c)) · Q_c(p) → ‖p‖₁` on every
     `[-R, R]^d` as `c → 0⁺`, and general constrained minimizer convergence
     `(2 / log(1/c)) · Q_c(p*(c)) → ‖p₁‖₁` and `‖p*(c)‖₁ → ‖p₁‖₁`.
3. **Exact Closed-Form 2D Sparse-vs-Dense Interpolator Witness (`p₀ + 2 p₁ = 2`)**:
   - Unique global `Q_c`-minimizer `p*(c)` exists for every `c > 0`, is strictly dense
     (`p₀*(c) > 0, p₁*(c) > 0`), satisfies the exact algebraic `sinh(2 arsinh)` equation
     `2 p₁/c = 2 (2 p₀/c) √((2 p₀/c)² + 1)`, converges to the dense `ℓ₂` optimum `(2/5, 4/5)`
     as `c → ∞`, and converges at explicit rate `p₀*(c) ≤ √(c/4)` to the sparse `ℓ₁` optimum
     `(0, 1)` as `c → 0⁺`.
4. **Exact Matrix-vs-Spectral Daleckii-Krein `tanh δ / δ` Gap (Unifying E12 & E16)**:
   - On diagonal `P = diag(a, b)`, `arcsinhG c` matches `diag(qPot'' c a, qPot'' c b)` on entries
     `(0, 0)` and `(1, 1)`.
   - On the rotational entry `(2, 2)`, putting `α = arsinhFun (2a/c)`, `β = arsinhFun (2b/c)`,
     `δ = (α - β)/2`, proves the exact identity
     `arcsinhG c diag(a,b) 2 2 = (tanh δ / δ) · ((qPot' c a - qPot' c b) / (a - b))`
     for ALL `c > 0` and ALL `a ≠ b` in `ℝ`!
   - Deduces universal strict softening `0 < arcsinhG 2 2 < DK` (since `tanh δ < δ` for `δ > 0`),
     lazy reconciliation `tanh δ / δ → 1` (`c → ∞`), rich logarithmic softening `tanh δ / δ → 0`
     (`c → 0⁺` for `a ≠ b, a · b ≤ 0`), and exact `c = 3` witnesses (`diag(2, 0)` ratio `1/log 3`,
     isotropic-NTK `diag(2, -2)` ratio `4/(5 log 3)`).
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Normalized Arcsinh Q-Potential, Strict Convexity & Bregman KKT Uniqueness -/

/-- Self-contained inverse hyperbolic sine `arsinh(u) = log(u + √(u² + 1))`. -/
noncomputable def arsinhFun (u : ℝ) : ℝ :=
  Real.log (u + Real.sqrt (u ^ 2 + 1))

private lemma e17_u_add_sqrt_pos (u : ℝ) : 0 < u + Real.sqrt (u ^ 2 + 1) := by
  have hsq : u ^ 2 < u ^ 2 + 1 := by linarith
  have hlt : |u| < Real.sqrt (u ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) hsq
  linarith [neg_abs_le u]

lemma sinh_arsinhFun (u : ℝ) : Real.sinh (arsinhFun u) = u := by
  have hpos : 0 < u + Real.sqrt (u ^ 2 + 1) := e17_u_add_sqrt_pos u
  have hprod : (u + Real.sqrt (u ^ 2 + 1)) * (Real.sqrt (u ^ 2 + 1) - u) = 1 := by
    have hsq : Real.sqrt (u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by nlinarith [sq_nonneg u])
    nlinarith
  have hinv : (u + Real.sqrt (u ^ 2 + 1))⁻¹ = Real.sqrt (u ^ 2 + 1) - u := by
    exact inv_eq_of_mul_eq_one_right hprod
  rw [Real.sinh_eq, arsinhFun, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

lemma cosh_arsinhFun (u : ℝ) : Real.cosh (arsinhFun u) = Real.sqrt (u ^ 2 + 1) := by
  have hpos : 0 < u + Real.sqrt (u ^ 2 + 1) := e17_u_add_sqrt_pos u
  have hprod : (u + Real.sqrt (u ^ 2 + 1)) * (Real.sqrt (u ^ 2 + 1) - u) = 1 := by
    have hsq : Real.sqrt (u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by nlinarith [sq_nonneg u])
    nlinarith
  have hinv : (u + Real.sqrt (u ^ 2 + 1))⁻¹ = Real.sqrt (u ^ 2 + 1) - u :=
    inv_eq_of_mul_eq_one_right hprod
  rw [Real.cosh_eq, arsinhFun, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

lemma arsinhFun_zero : arsinhFun 0 = 0 := by
  simp [arsinhFun]

lemma arsinhFun_neg (u : ℝ) : arsinhFun (-u) = -arsinhFun u := by
  have hpos : 0 < u + Real.sqrt (u ^ 2 + 1) := e17_u_add_sqrt_pos u
  have hprod : (u + Real.sqrt (u ^ 2 + 1)) * (-u + Real.sqrt (u ^ 2 + 1)) = 1 := by
    have hsq : Real.sqrt (u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by nlinarith [sq_nonneg u])
    nlinarith
  unfold arsinhFun
  rw [show (-u) ^ 2 = u ^ 2 by ring,
    show -u + Real.sqrt (u ^ 2 + 1) = (u + Real.sqrt (u ^ 2 + 1))⁻¹ from
      inv_eq_of_mul_eq_one_right hprod |>.symm,
    Real.log_inv]

/-- Normalized arcsinh Q-potential `q_c(x) = D_{arcsinhScalar c}(x, 0)`, so `q_c(0) = q_c'(0) = 0`. -/
noncomputable def qPot (c x : ℝ) : ℝ :=
  arcsinhScalar c x - arcsinhScalar c 0 - arcsinhScalar' c 0 * x

/-- First derivative `q_c'(x) = arcsinhScalar' c x - arcsinhScalar' c 0 = ½ arsinh(2x/c)`. -/
noncomputable def qPot' (c x : ℝ) : ℝ :=
  arcsinhScalar' c x - arcsinhScalar' c 0

/-- Second derivative `q_c''(x) = arcsinhScalar'' c x = 1 / √(4x² + c²)`. -/
noncomputable def qPot'' (c x : ℝ) : ℝ :=
  arcsinhScalar'' c x

lemma qPot_zero (c : ℝ) : qPot c 0 = 0 := by
  unfold qPot; ring

lemma qPot'_zero (c : ℝ) : qPot' c 0 = 0 := by
  unfold qPot'; ring

lemma qPot'_eq_half_arsinh {c : ℝ} (hc : 0 < c) (x : ℝ) :
    qPot' c x = (1 / 2 : ℝ) * arsinhFun (2 * x / c) := by
  unfold qPot' arcsinhScalar' arsinhFun
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hsqrt0 : Real.sqrt (4 * (0 : ℝ) ^ 2 + c ^ 2) = c := by
    simp [Real.sqrt_sq (le_of_lt hc)]
  have harg_pos : 0 < 2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2) := by
    have hsq : (2 * x) ^ 2 < 4 * x ^ 2 + c ^ 2 := by nlinarith [sq_pos_of_pos hc]
    have hlt : |2 * x| < Real.sqrt (4 * x ^ 2 + c ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith [neg_abs_le (2 * x)]
  have hsqrt_div : Real.sqrt ((2 * x / c) ^ 2 + 1) = Real.sqrt (4 * x ^ 2 + c ^ 2) / c := by
    have heq : (2 * x / c) ^ 2 + 1 = (4 * x ^ 2 + c ^ 2) / c ^ 2 := by
      field_simp [hc0]; ring
    rw [heq, Real.sqrt_div (by nlinarith [sq_nonneg x, sq_pos_of_pos hc]),
      Real.sqrt_sq (le_of_lt hc)]
  rw [hsqrt0, mul_zero, zero_add, hsqrt_div,
    show 2 * x / c + Real.sqrt (4 * x ^ 2 + c ^ 2) / c =
      (2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) / c by ring,
    Real.log_div (ne_of_gt harg_pos) hc0]
  ring

lemma qPot_eq_explicit {c : ℝ} (hc : 0 < c) (x : ℝ) :
    qPot c x =
      (1 / 2 : ℝ) * x * arsinhFun (2 * x / c) -
        (1 / 4 : ℝ) * (arcsinhScale c x - c) := by
  have h1 := qPot'_eq_half_arsinh hc x
  unfold qPot' at h1
  unfold qPot
  unfold arcsinhScalar arcsinhScale
  have hsqrt0 : Real.sqrt (4 * (0 : ℝ) ^ 2 + c ^ 2) = c := by
    simp [Real.sqrt_sq (le_of_lt hc)]
  rw [hsqrt0]
  have hlog : (1 / 2 : ℝ) * x * Real.log (2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) -
      arcsinhScalar' c 0 * x = x * (arcsinhScalar' c x - arcsinhScalar' c 0) := by
    unfold arcsinhScalar'; ring
  linarith [congrArg (fun t => x * t) h1]

lemma hasDerivAt_qPot {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (qPot c) (qPot' c x) x := by
  unfold qPot qPot'
  have h := ((hasDerivAt_arcsinhScalar hc x).sub_const (arcsinhScalar c 0)).sub
    ((hasDerivAt_id x).const_mul (arcsinhScalar' c 0))
  exact h.congr_deriv (by ring)

lemma hasDerivAt_qPot' {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (qPot' c) (qPot'' c x) x := by
  unfold qPot' qPot''
  exact (hasDerivAt_arcsinhScalar' hc x).sub_const (arcsinhScalar' c 0)

lemma qPot''_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < qPot'' c x := by
  unfold qPot'' arcsinhScalar''
  exact inv_pos.mpr (arcsinhScale_pos hc x)

lemma qPot'_strictMono {c : ℝ} (hc : 0 < c) : StrictMono (qPot' c) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_qPot' hc x).deriv]
    exact qPot''_pos hc x

lemma qPot'_neg {c : ℝ} (hc : 0 < c) (x : ℝ) : qPot' c (-x) = -qPot' c x := by
  rw [qPot'_eq_half_arsinh hc (-x), qPot'_eq_half_arsinh hc x,
    show 2 * -x / c = -(2 * x / c) by ring, arsinhFun_neg]
  ring

lemma qPot_neg {c : ℝ} (hc : 0 < c) (x : ℝ) : qPot c (-x) = qPot c x := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => qPot c (-s) - qPot c s) 0 t := fun t => by
    have h1 : HasDerivAt (fun s => qPot c (-s)) (-qPot' c (-t)) t := by
      have := (hasDerivAt_qPot hc (-t)).comp t (hasDerivAt_neg t)
      exact this.congr_deriv (by ring)
    exact (h1.sub (hasDerivAt_qPot hc t)).congr_deriv (by rw [qPot'_neg hc t]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) x 0
  simp only [neg_zero, sub_self] at hconst
  linarith

lemma qPot_eq_abs {c : ℝ} (hc : 0 < c) (x : ℝ) : qPot c x = qPot c |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, qPot_neg hc x]

/-- Exact 1D Bregman divergence nonnegativity and uniqueness characterization. -/
theorem qPot_bregman_nonneg_and_eq_zero_iff {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    0 ≤ qPot c y - qPot c x - qPot' c x * (y - x) ∧
    (qPot c y - qPot c x - qPot' c x * (y - x) = 0 ↔ y = x) := by
  set h : ℝ → ℝ := fun t => qPot c t - qPot c x - qPot' c x * (t - x)
  have h0 : h x = 0 := by simp [h]
  have hd : ∀ t : ℝ, HasDerivAt h (qPot' c t - qPot' c x) t := fun t => by
    have h1 := (hasDerivAt_qPot hc t).sub_const (qPot c x)
    have h2 := ((hasDerivAt_id t).sub_const x).const_mul (qPot' c x)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : StrictMonoOn h (Set.Ici x) :=
    strictMonoOn_of_deriv_pos (convex_Ici x)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        have htx : x < t := by simpa [interior_Ici] using ht
        linarith [qPot'_strictMono hc htx])
  have hanti : StrictAntiOn h (Set.Iic x) :=
    strictAntiOn_of_deriv_neg (convex_Iic x)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        have htx : t < x := by simpa [interior_Iic] using ht
        linarith [qPot'_strictMono hc htx])
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hpos : 0 < h y := by
      have := hanti (le_of_lt hlt) (le_refl x) hlt; linarith
    exact ⟨le_of_lt hpos, ⟨fun heq => by linarith, fun heq => absurd heq (ne_of_lt hlt)⟩⟩
  · exact ⟨by linarith, ⟨fun _ => rfl, fun _ => by ring⟩⟩
  · have hpos : 0 < h y := by
      have := hmono (le_refl x) (le_of_lt hgt) hgt; linarith
    exact ⟨le_of_lt hpos, ⟨fun heq => by linarith, fun heq => absurd heq (ne_of_gt hgt)⟩⟩

/-- Global strict convexity of `qPot c` on `ℝ` for every `c > 0`. -/
theorem qPot_strictConvex {c : ℝ} (hc : 0 < c) {x y t : ℝ}
    (hxy : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    qPot c ((1 - t) * x + t * y) < (1 - t) * qPot c x + t * qPot c y := by
  set z := (1 - t) * x + t * y
  have hxz : x ≠ z := fun heq => hxy (by nlinarith)
  have hyz : y ≠ z := fun heq => hxy (by nlinarith)
  have hx_pos : 0 < qPot c x - qPot c z - qPot' c z * (x - z) :=
    lt_of_le_of_ne (qPot_bregman_nonneg_and_eq_zero_iff hc z x).1
      (fun heq => hxz ((qPot_bregman_nonneg_and_eq_zero_iff hc z x).2.mp heq.symm))
  have hy_pos : 0 < qPot c y - qPot c z - qPot' c z * (y - z) :=
    lt_of_le_of_ne (qPot_bregman_nonneg_and_eq_zero_iff hc z y).1
      (fun heq => hyz ((qPot_bregman_nonneg_and_eq_zero_iff hc z y).2.mp heq.symm))
  have h1mt : 0 < 1 - t := by linarith
  nlinarith

lemma qPot_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ qPot c x := by
  have h := (qPot_bregman_nonneg_and_eq_zero_iff hc 0 x).1
  simpa [qPot_zero, qPot'_zero] using h

/-- Separable vector Q-potential `Q_c(p) = ∑_i q_c(p_i)`. -/
noncomputable def qPotVec {d : ℕ} (c : ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, qPot c (p i)

/-- Separable Bregman divergence `D_{Q_c}(p, p₀)`. -/
noncomputable def qBregman {d : ℕ} (c : ℝ) (p p₀ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (qPot c (p i) - qPot c (p₀ i) - qPot' c (p₀ i) * (p i - p₀ i))

lemma qBregman_zero_right {d : ℕ} (c : ℝ) (p : Fin d → ℝ) :
    qBregman c p 0 = qPotVec c p := by
  unfold qBregman qPotVec
  exact Finset.sum_congr rfl fun i _ => by simp [qPot_zero, qPot'_zero]

/-- **Exact Bregman Pythagorean Identity & KKT Global Minimizer Uniqueness Theorem**:
If `X p* = y` and `∇ Q_c(p*) - ∇ Q_c(p₀) = Xᵀ ν`, then for every feasible `p` (`X p = y`):
1. `D_{Q_c}(p, p₀) = D_{Q_c}(p, p*) + D_{Q_c}(p*, p₀)`;
2. `D_{Q_c}(p*, p₀) ≤ D_{Q_c}(p, p₀)`, with equality iff `p = p*`. -/
theorem bregman_kkt_unique_minimizer {m d : ℕ} {c : ℝ} (hc : 0 < c)
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p₀ pstar : Fin d → ℝ) (ν : Fin m → ℝ)
    (hfeas_star : X.mulVec pstar = y)
    (hkkt : ∀ i : Fin d, qPot' c (pstar i) - qPot' c (p₀ i) = (Xᵀ.mulVec ν) i)
    (p : Fin d → ℝ) (hfeas : X.mulVec p = y) :
    qBregman c p p₀ = qBregman c p pstar + qBregman c pstar p₀ ∧
    qBregman c pstar p₀ ≤ qBregman c p p₀ ∧
    (qBregman c p p₀ = qBregman c pstar p₀ ↔ p = pstar) := by
  have hcross : ∑ i : Fin d, (qPot' c (pstar i) - qPot' c (p₀ i)) * (p i - pstar i) = 0 := by
    calc ∑ i : Fin d, (qPot' c (pstar i) - qPot' c (p₀ i)) * (p i - pstar i)
        = ∑ i : Fin d, (Xᵀ.mulVec ν) i * (p i - pstar i) :=
            Finset.sum_congr rfl fun i _ => by rw [hkkt i]
      _ = ∑ j : Fin m, ν j * (X.mulVec (p - pstar)) j := by
            simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply]
            calc ∑ i : Fin d, (∑ j : Fin m, X j i * ν j) * (p i - pstar i)
                = ∑ j : Fin m, ∑ i : Fin d, ν j * (X j i * (p i - pstar i)) := by
                    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun j _ =>
                      Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ j : Fin m, ν j * ∑ i : Fin d, X j i * (p i - pstar i) :=
                    Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      _ = 0 := by
            have hsub : X.mulVec (p - pstar) = 0 := by
              rw [Matrix.mulVec_sub, hfeas, hfeas_star, sub_self]
            rw [hsub]; simp
  have hpyth : qBregman c p p₀ = qBregman c p pstar + qBregman c pstar p₀ := by
    unfold qBregman
    rw [← Finset.sum_add_distrib]
    have hdiff : ∑ i : Fin d, (qPot c (p i) - qPot c (p₀ i) - qPot' c (p₀ i) * (p i - p₀ i)) -
        ∑ i : Fin d, ((qPot c (p i) - qPot c (pstar i) - qPot' c (pstar i) * (p i - pstar i)) +
          (qPot c (pstar i) - qPot c (p₀ i) - qPot' c (p₀ i) * (pstar i - p₀ i))) =
        ∑ i : Fin d, (qPot' c (pstar i) - qPot' c (p₀ i)) * (p i - pstar i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hterm_nn : ∀ i : Fin d,
      0 ≤ qPot c (p i) - qPot c (pstar i) - qPot' c (pstar i) * (p i - pstar i) :=
    fun i => (qPot_bregman_nonneg_and_eq_zero_iff hc (pstar i) (p i)).1
  have hnn : 0 ≤ qBregman c p pstar := Finset.sum_nonneg fun i _ => hterm_nn i
  refine ⟨hpyth, by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : qBregman c p pstar = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nn i).mp h0
    ext i
    exact (qPot_bregman_nonneg_and_eq_zero_iff hc (pstar i) (p i)).2.mp (hall i (Finset.mem_univ i))
  · rintro rfl; rfl

/-- **Mirror-Descent Flow → Bregman Optimality Bridge (incl. `E12` `diag2Net` Unbalanced Flow)**:
Along any trajectory `p(t)` satisfying `d/dt (arcsinhScalar' c (p t i)) = (Xᵀ r(t)) i` with
`d/dt ν(t) = r(t)` and `X p(T) = y`, the interpolator `p(T)` uniquely minimizes `D_{Q_c}(·, p(0))`
over `{p | X p = y}`! -/
theorem diag2_flow_kkt_unique_minimizer {m d : ℕ} {c : ℝ}
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p : ℝ → Fin d → ℝ) (ν r : ℝ → Fin m → ℝ) (T : ℝ)
    (hc : 0 < c)
    (hν_deriv : ∀ t : ℝ, ∀ j : Fin m, HasDerivAt (fun s => ν s j) (r t j) t)
    (hflow : ∀ t : ℝ, ∀ i : Fin d,
      HasDerivAt (fun s => arcsinhScalar' c (p s i)) ((Xᵀ.mulVec (r t)) i) t)
    (hfeas_T : X.mulVec (p T) = y) :
    ∀ q : Fin d → ℝ, X.mulVec q = y →
      qBregman c (p T) (p 0) ≤ qBregman c q (p 0) ∧
      (qBregman c q (p 0) = qBregman c (p T) (p 0) ↔ q = p T) := by
  have hkkt : ∀ i : Fin d, qPot' c (p T i) - qPot' c (p 0 i) = (Xᵀ.mulVec (ν T - ν 0)) i := by
    intro i
    have hRHS : ∀ t : ℝ, HasDerivAt (fun s => (Xᵀ.mulVec (ν s)) i) ((Xᵀ.mulVec (r t)) i) t := by
      intro t
      have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hν_deriv t j).const_mul (X j i)
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply])
    have hdiff_der : ∀ t : ℝ,
        HasDerivAt (fun s => qPot' c (p s i) - (Xᵀ.mulVec (ν s)) i) 0 t := fun t => by
      have hLHS : HasDerivAt (fun s => qPot' c (p s i)) ((Xᵀ.mulVec (r t)) i) t := by
        unfold qPot'; exact (hflow t i).sub_const _
      exact (hLHS.sub (hRHS t)).congr_deriv (sub_self _)
    have hconst := is_const_of_deriv_eq_zero (fun t => (hdiff_der t).differentiableAt)
      (fun t => (hdiff_der t).deriv) T 0
    have hsub : (Xᵀ.mulVec (ν T - ν 0)) i = (Xᵀ.mulVec (ν T)) i - (Xᵀ.mulVec (ν 0)) i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hsub]
    linarith
  intro q hq
  exact (bregman_kkt_unique_minimizer hc X y (p 0) (p T) (ν T - ν 0) hfeas_T hkkt q hq).2

/-! ### 2. Exact Sharp `ℓ₂` (Lazy) ↔ `ℓ₁` (Rich) Phase Transition -/

/-- **Global Two-Sided Lazy Quadratic Sandwich (`c · q_c(x) ≈ ½ x²`)**:
For all `c > 0`, `R ≥ 0`, and `|x| ≤ R`:
`(c / √(4R² + c²)) · (x²/2) ≤ c · qPot c x ≤ x²/2`. -/
theorem qPot_lazy_sandwich {c R x : ℝ} (hc : 0 < c) (hx : |x| ≤ R) :
    (c / arcsinhScale c R) * (x ^ 2 / 2) ≤ c * qPot c x ∧ c * qPot c x ≤ x ^ 2 / 2 := by
  rw [qPot_eq_abs hc x, ← sq_abs x]
  set u := |x|
  have hu0 : 0 ≤ u := abs_nonneg x
  have huR : u ≤ R := hx
  -- Upper bound: `h₁(t) = t²/2 - c · qPot c t` has `h₁(0) = h₁'(0) = 0`, `h₁''(t) ≥ 0`
  have hup : c * qPot c u ≤ u ^ 2 / 2 := by
    set g1 : ℝ → ℝ := fun t => t - c * qPot' c t
    have hg1_d : ∀ t : ℝ, HasDerivAt g1 (1 - c * qPot'' c t) t := fun t => by
      exact ((hasDerivAt_id t).sub ((hasDerivAt_qPot' hc t).const_mul c))
    have hg1_mono : Monotone g1 := monotone_of_deriv_nonneg
      (fun t => (hg1_d t).differentiableAt)
      (fun t => by
        rw [(hg1_d t).deriv]
        unfold qPot'' arcsinhScalar''
        have hs_pos : 0 < Real.sqrt (4 * t ^ 2 + c ^ 2) := arcsinhScale_pos hc t
        have hs_ge : c ≤ Real.sqrt (4 * t ^ 2 + c ^ 2) := arcsinhScale_ge hc t
        have : c * (Real.sqrt (4 * t ^ 2 + c ^ 2))⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hs_pos]; linarith
        linarith)
    set h1 : ℝ → ℝ := fun t => t ^ 2 / 2 - c * qPot c t
    have hh1_d : ∀ t : ℝ, HasDerivAt h1 (g1 t) t := fun t => by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact hsq.sub ((hasDerivAt_qPot hc t).const_mul c)
    have hh1_mono : MonotoneOn h1 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hh1_d t).continuousAt.continuousWithinAt)
        (fun t _ => (hh1_d t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh1_d t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          have := hg1_mono ht0
          simpa [g1, qPot'_zero] using this)
    have h0 := hh1_mono (Set.left_mem_Ici) hu0 hu0
    simp only [h1, qPot_zero, mul_zero, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at h0
    linarith
  -- Lower bound: `h₂(t) = c · qPot c t - (c / s_c(R)) · (t²/2)` on `[0, R]`
  have hlo : (c / arcsinhScale c R) * (u ^ 2 / 2) ≤ c * qPot c u := by
    set α := c / arcsinhScale c R
    set g2 : ℝ → ℝ := fun t => c * qPot' c t - α * t
    have hg2_d : ∀ t : ℝ, HasDerivAt g2 (c * qPot'' c t - α) t := fun t =>
      ((hasDerivAt_qPot' hc t).const_mul c).sub (((hasDerivAt_id t).const_mul α).congr_deriv (mul_one α))
    have hg2_mono : MonotoneOn g2 (Set.Icc 0 R) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        (fun t _ => (hg2_d t).continuousAt.continuousWithinAt)
        (fun t _ => (hg2_d t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg2_d t).deriv]
          have ht_mem : 0 < t ∧ t < R := by simpa [interior_Icc] using ht
          unfold qPot'' arcsinhScalar''
          have hst_pos : 0 < Real.sqrt (4 * t ^ 2 + c ^ 2) := arcsinhScale_pos hc t
          have hst_le : Real.sqrt (4 * t ^ 2 + c ^ 2) ≤ arcsinhScale c R := by
            unfold arcsinhScale; exact Real.sqrt_le_sqrt (by nlinarith [ht_mem.1, ht_mem.2])
          have hinv : (arcsinhScale c R)⁻¹ ≤ (Real.sqrt (4 * t ^ 2 + c ^ 2))⁻¹ :=
            inv_anti₀ hst_pos hst_le
          have hmul : c / arcsinhScale c R ≤ c * (Real.sqrt (4 * t ^ 2 + c ^ 2))⁻¹ := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (le_of_lt hc)
          linarith)
    set h2 : ℝ → ℝ := fun t => c * qPot c t - α * (t ^ 2 / 2)
    have hh2_d : ∀ t : ℝ, HasDerivAt h2 (g2 t) t := fun t => by
      have hsq : HasDerivAt (fun s : ℝ => α * (s ^ 2 / 2)) (α * t) t := by
        simpa using (((hasDerivAt_pow 2 t).div_const 2).const_mul α).congr_deriv (by ring)
      exact ((hasDerivAt_qPot hc t).const_mul c).sub hsq
    have hh2_mono : MonotoneOn h2 (Set.Icc 0 R) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        (fun t _ => (hh2_d t).continuousAt.continuousWithinAt)
        (fun t _ => (hh2_d t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh2_d t).deriv]
          have ht_mem : 0 < t ∧ t < R := by simpa [interior_Icc] using ht
          have := hg2_mono ⟨le_rfl, le_trans hu0 huR⟩ ⟨le_of_lt ht_mem.1, le_of_lt ht_mem.2⟩
            (le_of_lt ht_mem.1)
          simpa [g2, qPot'_zero] using this)
    have h0 := hh2_mono ⟨le_rfl, le_trans hu0 huR⟩ ⟨hu0, huR⟩ hu0
    simp only [h2, qPot_zero, mul_zero, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at h0
    linarith
  exact ⟨hlo, hup⟩

/-- **Global Rich-Regime `ℓ₁` Lower & Compact-Box Upper Bounds**:
1. Universal lower bound (ALL `c > 0`, ALL `x ∈ ℝ`, NO `R` needed!):
   `qPot c x ≥ (1/2) |x| log(1/c) - 1/8`.
2. Compact-box upper bound (ALL `0 < c ≤ 1`, `R ≥ 0`, `|x| ≤ R`):
   `qPot c x ≤ (1/2) |x| log(1/c) + (1/2) R log(4 R + 1)`. -/
theorem qPot_rich_bounds {c R x : ℝ} (hc : 0 < c) :
    (1 / 2 : ℝ) * |x| * Real.log c⁻¹ - 1 / 8 ≤ qPot c x ∧
    (c ≤ 1 → |x| ≤ R →
      qPot c x ≤ (1 / 2 : ℝ) * |x| * Real.log c⁻¹ + (1 / 2 : ℝ) * R * Real.log (4 * R + 1)) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hlog_rewrite : ∀ u : ℝ, 0 ≤ u →
      qPot c u = (1 / 2 : ℝ) * u * Real.log c⁻¹ +
        ((1 / 2 : ℝ) * u * Real.log (2 * u + arcsinhScale c u) -
          (1 / 4 : ℝ) * (arcsinhScale c u - c)) := fun u _ => by
    rw [qPot_eq_explicit hc u]
    have hs_pos : 0 < arcsinhScale c u := arcsinhScale_pos hc u
    have harg_pos : 0 < 2 * u + arcsinhScale c u := by
      have : 0 ≤ 2 * u := by linarith
      linarith
    have hdiv : arsinhFun (2 * u / c) =
        Real.log (2 * u + arcsinhScale c u) + Real.log c⁻¹ := by
      unfold arsinhFun
      have hsq : Real.sqrt ((2 * u / c) ^ 2 + 1) = arcsinhScale c u / c := by
        unfold arcsinhScale
        have heq : (2 * u / c) ^ 2 + 1 = (4 * u ^ 2 + c ^ 2) / c ^ 2 := by field_simp [hc0]; ring
        rw [heq, Real.sqrt_div (by nlinarith [sq_nonneg u, sq_pos_of_pos hc]),
          Real.sqrt_sq (le_of_lt hc)]
      rw [hsq, show 2 * u / c + arcsinhScale c u / c = (2 * u + arcsinhScale c u) / c by ring,
        Real.log_div (ne_of_gt harg_pos) hc0, Real.log_inv]
      ring
    rw [hdiv]; ring
  rw [qPot_eq_abs hc x]
  set u := |x|
  have hu0 : 0 ≤ u := abs_nonneg x
  rw [hlog_rewrite u hu0]
  have hs_le : arcsinhScale c u ≤ 2 * u + c := by
    unfold arcsinhScale
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg u, sq_nonneg c]⟩
  constructor
  · by_cases huz : u = 0
    · rw [huz]; simp [arcsinhScale, Real.sqrt_sq (le_of_lt hc)]
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
      have hs_ge : 2 * u ≤ arcsinhScale c u := by
        unfold arcsinhScale
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_pos_of_pos hc])
      have hlog_ge : 1 - (4 * u)⁻¹ ≤ Real.log (2 * u + arcsinhScale c u) := by
        have h1 : Real.log (4 * u) ≤ Real.log (2 * u + arcsinhScale c u) :=
          Real.log_le_log (by linarith) (by linarith)
        have h2 : Real.log ((4 * u)⁻¹) ≤ (4 * u)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
        rw [Real.log_inv] at h2
        linarith
      have hmul : (1 / 2 : ℝ) * u * (1 - (4 * u)⁻¹) ≤
          (1 / 2 : ℝ) * u * Real.log (2 * u + arcsinhScale c u) :=
        mul_le_mul_of_nonneg_left hlog_ge (by linarith)
      have hsimp : (1 / 2 : ℝ) * u * (1 - (4 * u)⁻¹) = u / 2 - 1 / 8 := by
        field_simp [huz]; ring
      linarith
  · intro hc1 huR
    have hR0 : 0 ≤ R := le_trans hu0 huR
    have hs_ge_c : c ≤ arcsinhScale c u := arcsinhScale_ge hc u
    have harg_pos : 0 < 2 * u + arcsinhScale c u := by
      linarith [arcsinhScale_pos hc u]
    have harg_le : 2 * u + arcsinhScale c u ≤ 4 * R + 1 := by linarith
    have hlog_le : Real.log (2 * u + arcsinhScale c u) ≤ Real.log (4 * R + 1) :=
      Real.log_le_log harg_pos harg_le
    have hlog_nn : 0 ≤ Real.log (4 * R + 1) := Real.log_nonneg (by linarith)
    have hterm : (1 / 2 : ℝ) * u * Real.log (2 * u + arcsinhScale c u) ≤
        (1 / 2 : ℝ) * R * Real.log (4 * R + 1) := by
      calc (1 / 2 : ℝ) * u * Real.log (2 * u + arcsinhScale c u)
          ≤ (1 / 2 : ℝ) * u * Real.log (4 * R + 1) :=
              mul_le_mul_of_nonneg_left hlog_le (by linarith)
        _ ≤ (1 / 2 : ℝ) * R * Real.log (4 * R + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    linarith

/-- **General Vector `ℓ₂` (Lazy) Constrained-Minimizer Convergence (`c → ∞`)**:
For ANY feasible affine set `{p | X p = y}`, ANY `ℓ₂`-minimizer `p₂`, and ANY `Q_c`-minimizers
`pstar c`, both `c · Q_c(pstar c)` and `½ ‖pstar c‖₂²` converge to `½ ‖p₂‖₂²` as `c → ∞`! -/
theorem qPotVec_min_lazy_tendsto {m d : ℕ}
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p2 : Fin d → ℝ) (hfeas2 : X.mulVec p2 = y)
    (hmin2 : ∀ p : Fin d → ℝ, X.mulVec p = y →
      (∑ i : Fin d, (p2 i) ^ 2) / 2 ≤ (∑ i : Fin d, (p i) ^ 2) / 2)
    (pstar : ℝ → Fin d → ℝ)
    (hfeas_s : ∀ {c : ℝ}, 0 < c → X.mulVec (pstar c) = y)
    (hmin_s : ∀ {c : ℝ}, 0 < c → ∀ p : Fin d → ℝ, X.mulVec p = y →
      qPotVec c (pstar c) ≤ qPotVec c p) :
    let M2 := (∑ i : Fin d, (p2 i) ^ 2) / 2
    Filter.Tendsto (fun c : ℝ => c * qPotVec c (pstar c)) Filter.atTop (nhds M2) ∧
    Filter.Tendsto (fun c : ℝ => (∑ i : Fin d, (pstar c i) ^ 2) / 2) Filter.atTop (nhds M2) := by
  intro M2
  have hM2_nn : 0 ≤ M2 := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  set R : ℝ := Real.sqrt (6 * M2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 6 * M2 := Real.sq_sqrt (by linarith)
  have hup_all : ∀ {c : ℝ}, 0 < c → c * qPotVec c (pstar c) ≤ M2 := fun {c} hc => by
    calc c * qPotVec c (pstar c)
        ≤ c * qPotVec c p2 := mul_le_mul_of_nonneg_left (hmin_s hc p2 hfeas2) (le_of_lt hc)
      _ = ∑ i : Fin d, c * qPot c (p2 i) := by unfold qPotVec; rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin d, (p2 i) ^ 2 / 2 := Finset.sum_le_sum fun i _ =>
            (qPot_lazy_sandwich hc (le_refl |p2 i|)).2
      _ = M2 := by simp only [M2, Finset.sum_div]
  have hcoord_bdd : ∀ {c : ℝ}, max 1 (6 * M2) ≤ c → ∀ i : Fin d, |pstar c i| ≤ R := by
    intro c hc i
    have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
    have hcM : 6 * M2 ≤ c := le_trans (le_max_right _ _) hc
    have hcp : 0 < c := by linarith
    have hi_le : c * qPot c (pstar c i) ≤ M2 := by
      have hsum_le : qPot c (pstar c i) ≤ qPotVec c (pstar c) :=
        Finset.single_le_sum (fun j _ => qPot_nonneg hcp (pstar c j)) (Finset.mem_univ i)
      exact le_trans (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hcp)) (hup_all hcp)
    have hself := (qPot_lazy_sandwich hcp (le_refl |pstar c i|)).1
    have hlow_i : (c / arcsinhScale c |pstar c i|) * ((pstar c i) ^ 2 / 2) ≤ M2 :=
      le_trans hself hi_le
    have hs_pos : 0 < arcsinhScale c |pstar c i| := arcsinhScale_pos hcp _
    have hsq_bound : c * (pstar c i) ^ 2 ≤ 2 * M2 * arcsinhScale c |pstar c i| := by
      have h := mul_le_mul_of_nonneg_right hlow_i (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hs_pos))
      have hlhs : c / arcsinhScale c |pstar c i| * ((pstar c i) ^ 2 / 2) *
          (2 * arcsinhScale c |pstar c i|) = c * (pstar c i) ^ 2 := by
        field_simp [ne_of_gt hs_pos]
      linarith
    have habs_le_c : |pstar c i| ≤ c := by
      by_contra hgt; push_neg at hgt
      have hs_le : arcsinhScale c |pstar c i| ≤ 3 * |pstar c i| := by
        unfold arcsinhScale
        exact Real.sqrt_le_iff.mpr ⟨by linarith [abs_nonneg (pstar c i)],
          by nlinarith [abs_nonneg (pstar c i)]⟩
      have h1 : c * |pstar c i| ^ 2 ≤ 6 * M2 * |pstar c i| := by
        rw [sq_abs]; nlinarith [hsq_bound, hs_le, hM2_nn]
      have h2 : c * |pstar c i| ≤ 6 * M2 := by nlinarith [h1, hgt, hcp]
      nlinarith
    have hs_le_3c : arcsinhScale c |pstar c i| ≤ 3 * c := by
      unfold arcsinhScale
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [abs_nonneg (pstar c i)]⟩
    have hsq_le : (pstar c i) ^ 2 ≤ 6 * M2 := by nlinarith [hsq_bound, hs_le_3c, hM2_nn]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
  have hfac_lim : Filter.Tendsto (fun c : ℝ => c / arcsinhScale c R) Filter.atTop (nhds 1) := by
    have hlo_f' : ∀ {c : ℝ}, 0 < c → 1 - 4 * R ^ 2 / c ^ 2 ≤ c / arcsinhScale c R := fun {c} hc => by
      have hs_pos : 0 < arcsinhScale c R := arcsinhScale_pos hc R
      have hsq : arcsinhScale c R ^ 2 = 4 * R ^ 2 + c ^ 2 := arcsinhScale_sq c R
      have h1 : (c / arcsinhScale c R) ^ 2 = c ^ 2 / (4 * R ^ 2 + c ^ 2) := by rw [div_pow, hsq]
      have hd : 0 < 4 * R ^ 2 + c ^ 2 := by positivity
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have h2 : 1 - 4 * R ^ 2 / c ^ 2 ≤ (c / arcsinhScale c R) ^ 2 := by
        rw [h1, le_div_iff₀ hd]
        have : (1 - 4 * R ^ 2 / c ^ 2) * (4 * R ^ 2 + c ^ 2) =
            c ^ 2 - (4 * R ^ 2) ^ 2 / c ^ 2 := by field_simp [ne_of_gt hc2]; ring
        rw [this]; linarith [div_nonneg (sq_nonneg (4 * R ^ 2)) (le_of_lt hc2)]
      have hrat_nn : 0 ≤ c / arcsinhScale c R := div_nonneg (le_of_lt hc) (le_of_lt hs_pos)
      have hrat_le1 : c / arcsinhScale c R ≤ 1 := by
        rw [div_le_one hs_pos]; exact arcsinhScale_ge hc R
      nlinarith
    have hzero : Filter.Tendsto (fun c : ℝ => 4 * R ^ 2 / c ^ 2) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 1 (4 * R ^ 2 / ε + 1), fun c hc => ?_⟩
      have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
      have hc2 : 4 * R ^ 2 / ε < c := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hc)
      have hcp : 0 < c := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc 4 * R ^ 2 / c ^ 2 ≤ 4 * R ^ 2 / c :=
              div_le_div_of_nonneg_left (by positivity) hcp (by nlinarith)
        _ < ε := (div_lt_iff₀ hcp).mpr (by linarith [(div_lt_iff₀ hε).mp hc2])
    have hlow_lim : Filter.Tendsto (fun c : ℝ => 1 - 4 * R ^ 2 / c ^ 2) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun c hc => hlo_f' hc)
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun c hc =>
        (div_le_one (arcsinhScale_pos hc R)).mpr (arcsinhScale_ge hc R))
  have hQ_lim : Filter.Tendsto (fun c : ℝ => c * qPotVec c (pstar c)) Filter.atTop (nhds M2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hfac_lim.mul_const M2) tendsto_const_nhds ?_
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun c hc => hup_all hc)
    filter_upwards [Filter.eventually_ge_atTop (max 1 (6 * M2))] with c hc
    have hcp : 0 < c := by linarith [le_trans (le_max_left _ _) hc]
    have hfac_nn : 0 ≤ c / arcsinhScale c R :=
      div_nonneg (le_of_lt hcp) (le_of_lt (arcsinhScale_pos hcp R))
    calc (c / arcsinhScale c R) * M2
        ≤ (c / arcsinhScale c R) * ((∑ i : Fin d, (pstar c i) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (hmin2 (pstar c) (hfeas_s hcp)) hfac_nn
      _ = ∑ i : Fin d, (c / arcsinhScale c R) * ((pstar c i) ^ 2 / 2) := by
            simp only [Finset.sum_div, Finset.mul_sum]
      _ ≤ ∑ i : Fin d, c * qPot c (pstar c i) :=
            Finset.sum_le_sum fun i _ => (qPot_lazy_sandwich hcp (hcoord_bdd hc i)).1
      _ = c * qPotVec c (pstar c) := by unfold qPotVec; rw [Finset.mul_sum]
  have hnorm_lim :
      Filter.Tendsto (fun c : ℝ => (∑ i : Fin d, (pstar c i) ^ 2) / 2) Filter.atTop (nhds M2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hQ_lim.div hfac_lim one_ne_zero)
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun c hc => hmin2 (pstar c) (hfeas_s hc)) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 (6 * M2))] with c hc
    have hcp : 0 < c := by linarith [le_trans (le_max_left _ _) hc]
    have hfac_pos : 0 < c / arcsinhScale c R := div_pos hcp (arcsinhScale_pos hcp R)
    change (∑ i : Fin d, (pstar c i) ^ 2) / 2 ≤ (c * qPotVec c (pstar c)) / (c / arcsinhScale c R)
    rw [le_div_iff₀ hfac_pos]
    calc (∑ i : Fin d, (pstar c i) ^ 2) / 2 * (c / arcsinhScale c R)
        = ∑ i : Fin d, (c / arcsinhScale c R) * ((pstar c i) ^ 2 / 2) := by
            rw [Finset.sum_div, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin d, c * qPot c (pstar c i) :=
            Finset.sum_le_sum fun i _ => (qPot_lazy_sandwich hcp (hcoord_bdd hc i)).1
      _ = c * qPotVec c (pstar c) := by unfold qPotVec; rw [Finset.mul_sum]
  exact ⟨hQ_lim, hnorm_lim⟩

/-- **Uniform Compact-Box Convergence (`[-R, R]^d`) in Both Lazy (`c → ∞`) and Rich (`c → 0⁺`)
Regimes**:
1. Lazy: `|c · Q_c(p) - ½ ‖p‖₂²| ≤ (1 - c/s_c(R)) · (d R² / 2) = O(d R⁴ / c²)`;
2. Rich: `|(2 / log c⁻¹) · Q_c(p) - ‖p‖₁| ≤ d · max(1/4, R log(4R + 1)) / log c⁻¹`. -/
theorem qPotVec_uniform_lazy_and_rich {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (∀ {c : ℝ}, 0 < c → ∀ p : Fin d → ℝ, (∀ i : Fin d, |p i| ≤ R) →
      |c * qPotVec c p - (∑ i : Fin d, (p i) ^ 2) / 2| ≤
        (1 - c / arcsinhScale c R) * ((d : ℝ) * R ^ 2 / 2)) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 → ∀ p : Fin d → ℝ, (∀ i : Fin d, |p i| ≤ R) →
      |(2 / Real.log c⁻¹) * qPotVec c p - (∑ i : Fin d, |p i|)| ≤
        (d : ℝ) * max (1 / 4 : ℝ) (R * Real.log (4 * R + 1)) / Real.log c⁻¹) := by
  constructor
  · intro c hc p hp
    have hfac_le1 : c / arcsinhScale c R ≤ 1 :=
      (div_le_one (arcsinhScale_pos hc R)).mpr (arcsinhScale_ge hc R)
    have hup : c * qPotVec c p ≤ (∑ i : Fin d, (p i) ^ 2) / 2 := by
      calc c * qPotVec c p = ∑ i : Fin d, c * qPot c (p i) := by unfold qPotVec; rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin d, (p i) ^ 2 / 2 :=
            Finset.sum_le_sum fun i _ => (qPot_lazy_sandwich hc (hp i)).2
        _ = (∑ i : Fin d, (p i) ^ 2) / 2 := by rw [Finset.sum_div]
    have hlo : (c / arcsinhScale c R) * ((∑ i : Fin d, (p i) ^ 2) / 2) ≤ c * qPotVec c p := by
      calc (c / arcsinhScale c R) * ((∑ i : Fin d, (p i) ^ 2) / 2)
          = ∑ i : Fin d, (c / arcsinhScale c R) * ((p i) ^ 2 / 2) := by
              rw [Finset.sum_div, Finset.mul_sum]
        _ ≤ ∑ i : Fin d, c * qPot c (p i) :=
              Finset.sum_le_sum fun i _ => (qPot_lazy_sandwich hc (hp i)).1
        _ = c * qPotVec c p := by unfold qPotVec; rw [Finset.mul_sum]
    have hnorm_le : (∑ i : Fin d, (p i) ^ 2) / 2 ≤ (d : ℝ) * R ^ 2 / 2 := by
      have hs : ∑ i : Fin d, (p i) ^ 2 ≤ (d : ℝ) * R ^ 2 := by
        calc ∑ i : Fin d, (p i) ^ 2
            ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs (p i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
          _ = (d : ℝ) * R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · intro c hc0 hc1 p hp
    have hlog_pos : 0 < Real.log c⁻¹ := Real.log_pos ((one_lt_inv₀ hc0).mpr hc1)
    have hlo_sum : (1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ - (d : ℝ) / 8 ≤
        qPotVec c p := by
      unfold qPotVec
      calc (1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ - (d : ℝ) / 8
          = ∑ i : Fin d, ((1 / 2 : ℝ) * |p i| * Real.log c⁻¹ - 1 / 8) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ i : Fin d, qPot c (p i) :=
              Finset.sum_le_sum fun i _ => (qPot_rich_bounds (R := R) hc0).1
    have hup_sum : qPotVec c p ≤
        (1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ +
          (d : ℝ) * ((1 / 2 : ℝ) * R * Real.log (4 * R + 1)) := by
      unfold qPotVec
      calc ∑ i : Fin d, qPot c (p i)
          ≤ ∑ i : Fin d, ((1 / 2 : ℝ) * |p i| * Real.log c⁻¹ +
              (1 / 2 : ℝ) * R * Real.log (4 * R + 1)) :=
              Finset.sum_le_sum fun i _ => (qPot_rich_bounds hc0).2 (le_of_lt hc1) (hp i)
        _ = (1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ +
              (d : ℝ) * ((1 / 2 : ℝ) * R * Real.log (4 * R + 1)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hscale_nn : 0 ≤ 2 / Real.log c⁻¹ := div_nonneg (by norm_num) (le_of_lt hlog_pos)
    have h1 := mul_le_mul_of_nonneg_left hlo_sum hscale_nn
    have h2 := mul_le_mul_of_nonneg_left hup_sum hscale_nn
    have heq1 : 2 / Real.log c⁻¹ *
        ((1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ - (d : ℝ) / 8) =
        (∑ i : Fin d, |p i|) - (d : ℝ) * (1 / 4 : ℝ) / Real.log c⁻¹ := by
      have hlg : Real.log c⁻¹ ≠ 0 := ne_of_gt hlog_pos
      calc 2 / Real.log c⁻¹ *
            ((1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ - (d : ℝ) / 8)
          = (Real.log c⁻¹ * (Real.log c⁻¹)⁻¹) * (∑ i : Fin d, |p i|) -
              (d : ℝ) * (1 / 4 : ℝ) / Real.log c⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = (∑ i : Fin d, |p i|) - (d : ℝ) * (1 / 4 : ℝ) / Real.log c⁻¹ := by
              rw [mul_inv_cancel₀ hlg, one_mul]
    have heq2 : 2 / Real.log c⁻¹ *
        ((1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ +
          (d : ℝ) * ((1 / 2 : ℝ) * R * Real.log (4 * R + 1))) =
        (∑ i : Fin d, |p i|) + (d : ℝ) * (R * Real.log (4 * R + 1)) / Real.log c⁻¹ := by
      have hlg : Real.log c⁻¹ ≠ 0 := ne_of_gt hlog_pos
      calc 2 / Real.log c⁻¹ *
            ((1 / 2 : ℝ) * (∑ i : Fin d, |p i|) * Real.log c⁻¹ +
              (d : ℝ) * ((1 / 2 : ℝ) * R * Real.log (4 * R + 1)))
          = (Real.log c⁻¹ * (Real.log c⁻¹)⁻¹) * (∑ i : Fin d, |p i|) +
              (d : ℝ) * (R * Real.log (4 * R + 1)) / Real.log c⁻¹ := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = (∑ i : Fin d, |p i|) + (d : ℝ) * (R * Real.log (4 * R + 1)) / Real.log c⁻¹ := by
              rw [mul_inv_cancel₀ hlg, one_mul]
    have hm1 : (1 / 4 : ℝ) ≤ max (1 / 4 : ℝ) (R * Real.log (4 * R + 1)) := le_max_left _ _
    have hm2 : R * Real.log (4 * R + 1) ≤ max (1 / 4 : ℝ) (R * Real.log (4 * R + 1)) := le_max_right _ _
    have hlog_nn : 0 ≤ Real.log c⁻¹ := le_of_lt hlog_pos
    have hb1 : (d : ℝ) * (1 / 4 : ℝ) / Real.log c⁻¹ ≤
        (d : ℝ) * max (1 / 4 : ℝ) (R * Real.log (4 * R + 1)) / Real.log c⁻¹ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg d)) hlog_nn
    have hb2 : (d : ℝ) * (R * Real.log (4 * R + 1)) / Real.log c⁻¹ ≤
        (d : ℝ) * max (1 / 4 : ℝ) (R * Real.log (4 * R + 1)) / Real.log c⁻¹ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg d)) hlog_nn
    exact abs_le.mpr ⟨by linarith [hR], by linarith⟩

/-- **General Vector `ℓ₁` (Rich) Constrained-Minimizer Convergence (`c → 0⁺`)**:
For ANY feasible affine set `{p | X p = y}`, ANY `ℓ₁`-minimizer `p₁`, and ANY `Q_c`-minimizers
`pstar c`, both `(2 / log c⁻¹) · Q_c(pstar c)` and `‖pstar c‖₁` converge to `‖p₁‖₁` as `c → 0⁺`! -/
theorem qPotVec_min_rich_tendsto {m d : ℕ}
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p1 : Fin d → ℝ) (hfeas1 : X.mulVec p1 = y)
    (hmin1 : ∀ p : Fin d → ℝ, X.mulVec p = y →
      ∑ i : Fin d, |p1 i| ≤ ∑ i : Fin d, |p i|)
    (pstar : ℝ → Fin d → ℝ)
    (hfeas_s : ∀ {c : ℝ}, 0 < c → X.mulVec (pstar c) = y)
    (hmin_s : ∀ {c : ℝ}, 0 < c → ∀ p : Fin d → ℝ, X.mulVec p = y →
      qPotVec c (pstar c) ≤ qPotVec c p) :
    let M1 := ∑ i : Fin d, |p1 i|
    Filter.Tendsto (fun c : ℝ => (2 / Real.log c⁻¹) * qPotVec c (pstar c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) ∧
    Filter.Tendsto (fun c : ℝ => ∑ i : Fin d, |pstar c i|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) := by
  intro M1
  set K1 : ℝ := ∑ i : Fin d, |p1 i| * Real.log (4 * |p1 i| + 1)
  have hinv_log_zero :
      Filter.Tendsto (fun c : ℝ => (Real.log c⁻¹)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 (Real.exp (-ε⁻¹)), lt_min one_pos (Real.exp_pos _), fun c hc_pos hc_dist => ?_⟩
    have hc_mem : 0 < c := hc_pos
    have hc_lt : c < Real.exp (-ε⁻¹) := by
      have : |c| < min 1 (Real.exp (-ε⁻¹)) := by simpa [Real.dist_eq] using hc_dist
      rw [abs_of_pos hc_mem] at this; exact lt_of_lt_of_le this (min_le_right _ _)
    have hlog_gt : ε⁻¹ < Real.log c⁻¹ := by
      have h1 : Real.exp (ε⁻¹) < c⁻¹ := by
        rw [Real.exp_neg] at hc_lt
        exact (lt_inv_comm₀ hc_mem (Real.exp_pos _)).mp hc_lt
      calc ε⁻¹ = Real.log (Real.exp (ε⁻¹)) := (Real.log_exp _).symm
        _ < Real.log c⁻¹ := Real.log_lt_log (Real.exp_pos _) h1
    have hlog_pos : 0 < Real.log c⁻¹ := lt_trans (inv_pos.mpr hε) hlog_gt
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hlog_pos)]
    exact (inv_lt_comm₀ hlog_pos hε).mpr hlog_gt
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlo_all : ∀ {c : ℝ}, c ∈ Set.Ioo (0 : ℝ) 1 →
      (∑ i : Fin d, |pstar c i|) - ((d : ℝ) / 2) * (Real.log c⁻¹)⁻¹ ≤
        (2 / Real.log c⁻¹) * qPotVec c (pstar c) := fun {c} hc => by
    have hlog_pos : 0 < Real.log c⁻¹ := Real.log_pos (one_lt_inv₀ hc.1 |>.mpr hc.2)
    have hsum : (1 / 2 : ℝ) * (∑ i : Fin d, |pstar c i|) * Real.log c⁻¹ - (d : ℝ) / 8 ≤
        qPotVec c (pstar c) := by
      unfold qPotVec
      calc (1 / 2 : ℝ) * (∑ i : Fin d, |pstar c i|) * Real.log c⁻¹ - (d : ℝ) / 8
          = ∑ i : Fin d, ((1 / 2 : ℝ) * |pstar c i| * Real.log c⁻¹ - 1 / 8) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
              simp; ring
        _ ≤ ∑ i : Fin d, qPot c (pstar c i) :=
              Finset.sum_le_sum fun i _ => (qPot_rich_bounds (R := 0) hc.1).1
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hlog_pos))
    have hlhs : 2 / Real.log c⁻¹ * ((1 / 2 : ℝ) * (∑ i : Fin d, |pstar c i|) * Real.log c⁻¹ - (d : ℝ) / 8) =
        (∑ i : Fin d, |pstar c i|) - ((d : ℝ) / 4) * (Real.log c⁻¹)⁻¹ := by
      have hlg : Real.log c⁻¹ ≠ 0 := ne_of_gt hlog_pos
      calc 2 / Real.log c⁻¹ * ((1 / 2 : ℝ) * (∑ i : Fin d, |pstar c i|) * Real.log c⁻¹ - (d : ℝ) / 8)
          = (Real.log c⁻¹ * (Real.log c⁻¹)⁻¹) * (∑ i : Fin d, |pstar c i|) - ((d : ℝ) / 4) * (Real.log c⁻¹)⁻¹ := by
              rw [div_eq_mul_inv]; ring
        _ = (∑ i : Fin d, |pstar c i|) - ((d : ℝ) / 4) * (Real.log c⁻¹)⁻¹ := by
              rw [mul_inv_cancel₀ hlg, one_mul]
    have hd_nn : 0 ≤ (d : ℝ) * (Real.log c⁻¹)⁻¹ := mul_nonneg (Nat.cast_nonneg d) (inv_nonneg.mpr (le_of_lt hlog_pos))
    linarith
  have hup_all : ∀ {c : ℝ}, c ∈ Set.Ioo (0 : ℝ) 1 →
      (2 / Real.log c⁻¹) * qPotVec c (pstar c) ≤ M1 + K1 * (Real.log c⁻¹)⁻¹ := fun {c} hc => by
    have hlog_pos : 0 < Real.log c⁻¹ := Real.log_pos (one_lt_inv₀ hc.1 |>.mpr hc.2)
    have hsum : qPotVec c (pstar c) ≤
        (1 / 2 : ℝ) * M1 * Real.log c⁻¹ + (1 / 2 : ℝ) * K1 := by
      calc qPotVec c (pstar c)
          ≤ qPotVec c p1 := hmin_s hc.1 p1 hfeas1
        _ ≤ ∑ i : Fin d, ((1 / 2 : ℝ) * |p1 i| * Real.log c⁻¹ +
              (1 / 2 : ℝ) * |p1 i| * Real.log (4 * |p1 i| + 1)) :=
              Finset.sum_le_sum fun i _ =>
                (qPot_rich_bounds (R := |p1 i|) hc.1).2 (le_of_lt hc.2) (le_refl _)
        _ = (1 / 2 : ℝ) * M1 * Real.log c⁻¹ + (1 / 2 : ℝ) * K1 := by
              rw [Finset.sum_add_distrib]
              simp only [M1, K1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hlog_pos))
    have hrhs : 2 / Real.log c⁻¹ * ((1 / 2 : ℝ) * M1 * Real.log c⁻¹ + (1 / 2 : ℝ) * K1) =
        M1 + K1 * (Real.log c⁻¹)⁻¹ := by
      have hlg : Real.log c⁻¹ ≠ 0 := ne_of_gt hlog_pos
      calc 2 / Real.log c⁻¹ * ((1 / 2 : ℝ) * M1 * Real.log c⁻¹ + (1 / 2 : ℝ) * K1)
          = (Real.log c⁻¹ * (Real.log c⁻¹)⁻¹) * M1 + K1 * (Real.log c⁻¹)⁻¹ := by
              rw [div_eq_mul_inv]; ring
        _ = M1 + K1 * (Real.log c⁻¹)⁻¹ := by
              rw [mul_inv_cancel₀ hlg, one_mul]
    linarith
  have hlo_lim : Filter.Tendsto (fun c : ℝ => M1 - ((d : ℝ) / 2) * (Real.log c⁻¹)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) := by
    simpa using tendsto_const_nhds.sub (hinv_log_zero.const_mul ((d : ℝ) / 2))
  have hup_lim : Filter.Tendsto (fun c : ℝ => M1 + K1 * (Real.log c⁻¹)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) := by
    simpa using tendsto_const_nhds.add (hinv_log_zero.const_mul K1)
  have hQ_lim : Filter.Tendsto (fun c : ℝ => (2 / Real.log c⁻¹) * qPotVec c (pstar c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim
      (Filter.eventually_of_mem hIoo fun c hc => le_trans (by linarith [hmin1 (pstar c) (hfeas_s hc.1)]) (hlo_all hc))
      (Filter.eventually_of_mem hIoo fun c hc => hup_all hc)
  have hnorm_up : Filter.Tendsto (fun c : ℝ => M1 + (K1 + (d : ℝ) / 2) * (Real.log c⁻¹)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) := by
    simpa using tendsto_const_nhds.add (hinv_log_zero.const_mul (K1 + (d : ℝ) / 2))
  have hnorm_lim : Filter.Tendsto (fun c : ℝ => ∑ i : Fin d, |pstar c i|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_up
      (Filter.eventually_of_mem hIoo fun c hc => hmin1 (pstar c) (hfeas_s hc.1))
      (Filter.eventually_of_mem hIoo fun c hc => by linarith [hlo_all hc, hup_all hc])
  exact ⟨hQ_lim, hnorm_lim⟩

/-! ### 3. Exact Closed-Form 2D Sparse-vs-Dense Witness (`p₀ + 2 p₁ = 2`) -/

private lemma arsinhFun_double (u : ℝ) :
    arsinhFun (2 * u * Real.sqrt (u ^ 2 + 1)) = 2 * arsinhFun u := by
  set s := Real.sqrt (u ^ 2 + 1)
  have hs_sq : s ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by nlinarith [sq_nonneg u])
  have hpos : 0 < u + s := e17_u_add_sqrt_pos u
  have hsqrt2 : Real.sqrt ((2 * u * s) ^ 2 + 1) = 2 * u ^ 2 + 1 := by
    have heq : (2 * u * s) ^ 2 + 1 = (2 * u ^ 2 + 1) ^ 2 := by nlinarith [hs_sq]
    rw [heq, Real.sqrt_sq (by nlinarith [sq_nonneg u])]
  unfold arsinhFun
  rw [hsqrt2, show 2 * u * s + (2 * u ^ 2 + 1) = (u + s) ^ 2 by nlinarith [hs_sq],
    Real.log_pow]
  norm_num; rfl

/-- **Exact 2D Sparse-vs-Dense Interpolator Phase Transition (`p₀ + 2 p₁ = 2`)**:
For every `c > 0`, there is a unique global minimizer `p*(c)` of `Q_c` on `{p | p₀ + 2 p₁ = 2}`:
1. `p*(c)` is strictly dense (`p₀*(c) > 0, p₁*(c) > 0`) for every finite `c > 0`;
2. satisfies the exact `sinh(2 arsinh)` algebraic KKT law `2 p₁/c = 2 (2 p₀/c) √((2 p₀/c)² + 1)`;
3. converges to the dense `ℓ₂` optimum `(2/5, 4/5)` as `c → ∞`;
4. satisfies the sharp quantitative sparsity bound `p₀*(c) ≤ √(c/4)` and converges to the sparse
   `ℓ₁` optimum `(0, 1)` as `c → 0⁺`! -/
theorem sparse_vs_dense_2d_phase_transition :
    ∃ pstar : ℝ → Fin 2 → ℝ,
      (∀ {c : ℝ}, 0 < c →
        pstar c 0 + 2 * pstar c 1 = 2 ∧
        0 < pstar c 0 ∧ 0 < pstar c 1 ∧
        2 * pstar c 1 / c = 2 * (2 * pstar c 0 / c) * Real.sqrt ((2 * pstar c 0 / c) ^ 2 + 1) ∧
        (∀ q : Fin 2 → ℝ, q 0 + 2 * q 1 = 2 →
          qPotVec c (pstar c) ≤ qPotVec c q ∧
          (qPotVec c q = qPotVec c (pstar c) ↔ q = pstar c)) ∧
        pstar c 0 ≤ Real.sqrt (c / 4)) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 0) Filter.atTop (nhds ((2 : ℝ) / 5)) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 1) Filter.atTop (nhds ((4 : ℝ) / 5)) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let f : ℝ → ℝ → ℝ := fun c t => (c / 2) * (t + 4 * t * Real.sqrt (t ^ 2 + 1))
  have hex : ∀ c : ℝ, 0 < c → ∃ t : ℝ, 0 < t ∧ f c t = 2 := by
    intro c hc
    have hcont : ContinuousOn (f c) (Set.Icc 0 (4 / c)) := by
      refine Continuous.continuousOn ?_
      exact continuous_const.mul (continuous_id.add
        ((continuous_const.mul continuous_id).mul
          (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))))
    have hf0 : f c 0 = 0 := by simp [f]
    have hf1 : 2 ≤ f c (4 / c) := by
      have hs_nn : 0 ≤ Real.sqrt ((4 / c) ^ 2 + 1) := Real.sqrt_nonneg _
      have hc0 : c ≠ 0 := ne_of_gt hc
      dsimp only [f]
      have hterm : 0 ≤ 4 * (4 / c) * Real.sqrt ((4 / c) ^ 2 + 1) := by positivity
      have hbase : (c / 2) * (4 / c) = 2 := by field_simp [hc0]; ring
      nlinarith
    have hmem : (2 : ℝ) ∈ Set.Icc (f c 0) (f c (4 / c)) := by rw [hf0]; exact ⟨by norm_num, hf1⟩
    rcases intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 4 / c) hcont hmem with ⟨t, ht_mem, hft⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 (fun h => by rw [← h, hf0] at hft; norm_num at hft)
    exact ⟨t, ht_pos, hft⟩
  let tstar : ℝ → ℝ := fun c => if hc : 0 < c then Classical.choose (hex c hc) else 0
  let pstar : ℝ → Fin 2 → ℝ := fun c =>
    ![(c / 2) * tstar c, c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1)]
  have ht_spec : ∀ {c : ℝ}, 0 < c → 0 < tstar c ∧ f c (tstar c) = 2 := fun {c} hc => by
    simp only [tstar, dif_pos hc]; exact Classical.choose_spec (hex c hc)
  have hpoint : ∀ {c : ℝ}, 0 < c →
      pstar c 0 + 2 * pstar c 1 = 2 ∧
      0 < pstar c 0 ∧ 0 < pstar c 1 ∧
      2 * pstar c 1 / c = 2 * (2 * pstar c 0 / c) * Real.sqrt ((2 * pstar c 0 / c) ^ 2 + 1) ∧
      (∀ q : Fin 2 → ℝ, q 0 + 2 * q 1 = 2 →
        qPotVec c (pstar c) ≤ qPotVec c q ∧
        (qPotVec c q = qPotVec c (pstar c) ↔ q = pstar c)) ∧
      pstar c 0 ≤ Real.sqrt (c / 4) := by
    intro c hc
    rcases ht_spec hc with ⟨ht_pos, hft⟩
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hfeas : pstar c 0 + 2 * pstar c 1 = 2 := by
      change (c / 2) * tstar c + 2 * (c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1)) = 2
      dsimp only [f] at hft; linarith
    have hp0_pos : 0 < pstar c 0 := by change 0 < (c / 2) * tstar c; positivity
    have hp1_pos : 0 < pstar c 1 := by
      change 0 < c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1); positivity
    have halg : 2 * pstar c 1 / c =
        2 * (2 * pstar c 0 / c) * Real.sqrt ((2 * pstar c 0 / c) ^ 2 + 1) := by
      change 2 * (c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1)) / c =
        2 * (2 * ((c / 2) * tstar c) / c) * Real.sqrt ((2 * ((c / 2) * tstar c) / c) ^ 2 + 1)
      have h1 : 2 * ((c / 2) * tstar c) / c = tstar c := by field_simp [hc0]
      rw [h1]; field_simp [hc0]
    have hmin : ∀ q : Fin 2 → ℝ, q 0 + 2 * q 1 = 2 →
        qPotVec c (pstar c) ≤ qPotVec c q ∧
        (qPotVec c q = qPotVec c (pstar c) ↔ q = pstar c) := by
      intro q hq
      let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
      let ν : Fin 1 → ℝ := ![qPot' c (pstar c 0)]
      have hX_star : X.mulVec (pstar c) = ![2] := by
        ext j; fin_cases j; simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hfeas]
      have hX_q : X.mulVec q = ![2] := by
        ext j; fin_cases j; simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq]
      have hkkt : ∀ i : Fin 2, qPot' c (pstar c i) - qPot' c ((0 : Fin 2 → ℝ) i) =
          (Xᵀ.mulVec ν) i := fun i => by
        fin_cases i
        · simp [X, ν, Matrix.mulVec, dotProduct, qPot'_zero]
        · simp only [Pi.zero_apply, qPot'_zero, sub_zero, Matrix.mulVec, Matrix.transpose_apply,
            dotProduct, Fin.sum_univ_one]
          have hX1 : X 0 1 = 2 := rfl
          have hν0 : ν 0 = qPot' c (pstar c 0) := rfl
          change qPot' c (pstar c 1) = X 0 1 * ν 0
          rw [hX1, hν0, qPot'_eq_half_arsinh hc (pstar c 1),
            qPot'_eq_half_arsinh hc (pstar c 0), halg, arsinhFun_double]
          ring
      have h := bregman_kkt_unique_minimizer hc X ![2] 0 (pstar c) ν hX_star hkkt q hX_q
      simpa only [qBregman_zero_right] using h.2
    have hsparse : pstar c 0 ≤ Real.sqrt (c / 4) := by
      have ht_le_sqrt : tstar c ≤ Real.sqrt ((tstar c) ^ 2 + 1) :=
        Real.le_sqrt_of_sq_le (by linarith)
      have h1 : 2 * c * (tstar c) ^ 2 ≤ 2 := by
        have h2 : 2 * c * (tstar c) ^ 2 ≤ 2 * (c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1)) := by
          nlinarith [mul_nonneg (le_of_lt hc) (le_of_lt ht_pos)]
        have hp1_eq : 2 * pstar c 1 = 2 * (c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1)) := rfl
        linarith
      have hsq : (pstar c 0) ^ 2 ≤ c / 4 := by
        change ((c / 2) * tstar c) ^ 2 ≤ c / 4
        nlinarith [h1]
      calc pstar c 0 = Real.sqrt ((pstar c 0) ^ 2) := (Real.sqrt_sq (le_of_lt hp0_pos)).symm
        _ ≤ Real.sqrt (c / 4) := Real.sqrt_le_sqrt hsq
    exact ⟨hfeas, hp0_pos, hp1_pos, halg, hmin, hsparse⟩
  have hlazy_0 : Filter.Tendsto (fun c : ℝ => pstar c 0) Filter.atTop (nhds ((2 : ℝ) / 5)) := by
    have hlo : ∀ {c : ℝ}, 0 < c → 2 / (1 + 4 * Real.sqrt ((4 / c) ^ 2 + 1)) ≤ pstar c 0 := by
      intro c hc
      rcases hpoint hc with ⟨hfeas, hp0_pos, _, _, _, _⟩
      have hc0 : c ≠ 0 := ne_of_gt hc
      have hp0_le2 : pstar c 0 ≤ 2 := by linarith [(hpoint hc).2.2.1]
      have ht_le : tstar c ≤ 4 / c := by
        have : pstar c 0 = (c / 2) * tstar c := rfl
        rw [le_div_iff₀ hc]; linarith
      have hs_le : Real.sqrt ((tstar c) ^ 2 + 1) ≤ Real.sqrt ((4 / c) ^ 2 + 1) :=
        Real.sqrt_le_sqrt (by nlinarith [(ht_spec hc).1])
      have hp1_le : pstar c 1 ≤ 2 * pstar c 0 * Real.sqrt ((4 / c) ^ 2 + 1) := by
        change c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1) ≤
          2 * ((c / 2) * tstar c) * Real.sqrt ((4 / c) ^ 2 + 1)
        have hct : 0 ≤ c * tstar c := mul_nonneg (le_of_lt hc) (le_of_lt (ht_spec hc).1)
        nlinarith
      have hden_pos : 0 < 1 + 4 * Real.sqrt ((4 / c) ^ 2 + 1) := by positivity
      rw [div_le_iff₀ hden_pos]; linarith
    have hup : ∀ {c : ℝ}, 0 < c → pstar c 0 ≤ 2 / 5 := fun {c} hc => by
      rcases hpoint hc with ⟨hfeas, hp0_pos, _, _, _, _⟩
      have hs_ge : 1 ≤ Real.sqrt ((tstar c) ^ 2 + 1) :=
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (tstar c)])
      have hp1_ge : 2 * pstar c 0 ≤ pstar c 1 := by
        change 2 * ((c / 2) * tstar c) ≤ c * tstar c * Real.sqrt ((tstar c) ^ 2 + 1)
        have hct : 0 ≤ c * tstar c := mul_nonneg (le_of_lt hc) (le_of_lt (ht_spec hc).1)
        nlinarith
      linarith
    have hdiv_zero : Filter.Tendsto (fun c : ℝ => 4 / c) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hlo_lim : Filter.Tendsto
        (fun c : ℝ => 2 / (1 + 4 * Real.sqrt ((4 / c) ^ 2 + 1)))
        Filter.atTop (nhds ((2 : ℝ) / 5)) := by
      have hsq : Filter.Tendsto (fun c : ℝ => Real.sqrt ((4 / c) ^ 2 + 1)) Filter.atTop (nhds 1) := by
        have harg : Filter.Tendsto (fun c : ℝ => (4 / c) ^ 2 + 1) Filter.atTop (nhds 1) := by
          simpa using (hdiv_zero.pow 2).add_const (1 : ℝ)
        simpa using (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp harg
      have hden : Filter.Tendsto (fun c : ℝ => 1 + 4 * Real.sqrt ((4 / c) ^ 2 + 1))
          Filter.atTop (nhds 5) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hsq.const_mul (4 : ℝ))
        simpa [show (1 : ℝ) + 4 * 1 = 5 by norm_num] using h
      exact tendsto_const_nhds.div hden (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun c hc => hlo hc)
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun c hc => hup hc)
  have hlazy_1 : Filter.Tendsto (fun c : ℝ => pstar c 1) Filter.atTop (nhds ((4 : ℝ) / 5)) := by
    have hev : (fun c : ℝ => pstar c 1) =ᶠ[Filter.atTop] fun c => 1 - pstar c 0 / 2 :=
      Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun c hc => by linarith [(hpoint hc).1]
    have hlim : Filter.Tendsto (fun c : ℝ => 1 - pstar c 0 / 2) Filter.atTop (nhds ((4 : ℝ) / 5)) := by
      simpa [show (1 : ℝ) - (2 / 5) / 2 = 4 / 5 by norm_num] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hlazy_0.div_const 2)
    exact hlim.congr' hev.symm
  have hrich_0 : Filter.Tendsto (fun c : ℝ => pstar c 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq_lim : Filter.Tendsto (fun c : ℝ => Real.sqrt (c / 4))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun c : ℝ => Real.sqrt (c / 4)) :=
        Real.continuous_sqrt.comp (continuous_id.div_const 4)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_lim
      (eventually_nhdsWithin_of_forall fun c hc => le_of_lt (hpoint hc).2.1)
      (eventually_nhdsWithin_of_forall fun c hc => (hpoint hc).2.2.2.2.2)
  have hrich_1 : Filter.Tendsto (fun c : ℝ => pstar c 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hev : (fun c : ℝ => pstar c 1) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun c => 1 - pstar c 0 / 2 :=
      eventually_nhdsWithin_of_forall fun c hc => by linarith [(hpoint hc).1]
    have hlim : Filter.Tendsto (fun c : ℝ => 1 - pstar c 0 / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hrich_0.div_const 2)
    exact hlim.congr' hev.symm
  exact ⟨pstar, hpoint, hlazy_0, hlazy_1, hrich_0, hrich_1⟩

/-! ### 4. Exact Matrix-vs-Spectral Daleckii-Krein `tanh δ / δ` Gap (Unifying E12 & E16) -/

/-- Exact Daleckii-Krein rotational stiffness `(q_c'(a) - q_c'(b)) / (a - b)` of the spectral
arcsinh potential `Ψ_c(P) = ∑_i q_c(λ_i(P))` at a diagonal matrix `P = diag(a, b)`. -/
noncomputable def dkRatio (c a b : ℝ) : ℝ :=
  (qPot' c a - qPot' c b) / (a - b)

lemma arcsinhG_diag_matches_qPot_hessian {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    arcsinhG c y 0 0 = qPot'' c a ∧ arcsinhG c y 1 1 = qPot'' c b := by
  intro y
  rw [arcsinhG_diag_eq hc a b]
  simp [qPot'', arcsinhScalar'', arcsinhScale]

/-- **Elementary Sharp Inequality `0 < tanh δ / δ < 1` for ALL `δ ≠ 0`**,
plus squeeze lower bound `1 / cosh δ ≤ tanh δ / δ`! -/
theorem tanh_div_bounds {δ : ℝ} (hδ : δ ≠ 0) :
    (Real.cosh δ)⁻¹ ≤ Real.tanh δ / δ ∧ Real.tanh δ / δ < 1 ∧ 0 < Real.tanh δ / δ := by
  have hpos_core : ∀ t : ℝ, 0 < t →
      (Real.cosh t)⁻¹ ≤ Real.tanh t / t ∧ Real.tanh t / t < 1 ∧ 0 < Real.tanh t / t := by
    intro t ht
    have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hd_sh : ∀ s : ℝ, HasDerivAt Real.sinh (Real.cosh s) s := fun s => by
      have h := ((Real.hasDerivAt_exp s).sub ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        change Real.sinh x = (Real.exp x - Real.exp (-x)) / 2; exact Real.sinh_eq x)).congr_deriv ?_
      rw [Real.cosh_eq]; ring
    have hd_ch : ∀ s : ℝ, HasDerivAt Real.cosh (Real.sinh s) s := fun s => by
      have h := ((Real.hasDerivAt_exp s).add ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        change Real.cosh x = (Real.exp x + Real.exp (-x)) / 2; exact Real.cosh_eq x)).congr_deriv ?_
      rw [Real.sinh_eq]; ring
    have h1_ch : ∀ s : ℝ, 1 ≤ Real.cosh s := fun s => by
      rw [Real.cosh_eq]
      have hprod : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp s - Real.exp (-s)), Real.exp_pos s, Real.exp_pos (-s)]
    have hsh_pos_of : ∀ s : ℝ, 0 < s → 0 < Real.sinh s := fun s hs => by
      rw [Real.sinh_eq]
      have hgt : Real.exp (-s) < Real.exp s := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hsh_ge : t ≤ Real.sinh t := by
      set g : ℝ → ℝ := fun s => Real.sinh s - s
      have hd : ∀ s : ℝ, HasDerivAt g (Real.cosh s - 1) s := fun s =>
        (hd_sh s).sub (hasDerivAt_id s)
      have hmono : Monotone g := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
        (fun s => by rw [(hd s).deriv]; linarith [h1_ch s])
      have := hmono (le_of_lt ht); simp [g] at this; linarith
    have hsh_lt : Real.sinh t < t * Real.cosh t := by
      set f : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
      have hd : ∀ s : ℝ, HasDerivAt f (s * Real.sinh s) s := fun s => by
        have h1 := (hasDerivAt_id s).mul (hd_ch s)
        exact (h1.sub (hd_sh s)).congr_deriv (by simp [id]; ring)
      have hmono : StrictMonoOn f (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0)
          (fun s _ => (hd s).continuousAt.continuousWithinAt)
          (fun s hs => by
            rw [(hd s).deriv]
            have hsp : 0 < s := by simpa [interior_Ici] using hs
            exact mul_pos hsp (hsh_pos_of s hsp))
      have := hmono Set.left_mem_Ici (le_of_lt ht) ht
      simp [f] at this; linarith
    have hsh_pos : 0 < Real.sinh t := hsh_pos_of t ht
    rw [Real.tanh_eq_sinh_div_cosh]
    refine ⟨?_, ?_, div_pos (div_pos hsh_pos hch_pos) ht⟩
    · rw [div_div, inv_eq_one_div, div_le_div_iff₀ hch_pos (mul_pos hch_pos ht)]; nlinarith
    · rw [div_div, div_lt_one (mul_pos hch_pos ht)]; linarith
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have h := hpos_core (-δ) (neg_pos.mpr hneg)
    have hch : Real.cosh (-δ) = Real.cosh δ := Real.cosh_neg δ
    have hth : Real.tanh (-δ) = -Real.tanh δ := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]; ring
    have heq : Real.tanh (-δ) / (-δ) = Real.tanh δ / δ := by rw [hth]; ring
    rwa [hch, heq] at h
  · exact hpos_core δ hpos

/-- **Exact Matrix-vs-Spectral Daleckii-Krein Ratio Identity (ALL `c > 0`, ALL `a ≠ b` in `ℝ`)**:
Setting `α = arsinh(2a/c)`, `β = arsinh(2b/c)`, `δ = (α - β)/2 ≠ 0`:
`(arcsinhG c diag(a, b))₂₂ = (tanh δ / δ) · dkRatio c a b`!
The factor `cosh((α + β)/2)` cancels identically! -/
theorem arcsinhG_rot_eq_tanh_div_mul_dk {c a b : ℝ} (hc : 0 < c) (hab : a ≠ b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    let δ : ℝ := (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    δ ≠ 0 ∧ arcsinhG c y 2 2 = (Real.tanh δ / δ) * dkRatio c a b := by
  intro y δ
  set α := arsinhFun (2 * a / c)
  set β := arsinhFun (2 * b / c)
  set σ := (α + β) / 2
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hsh_a : Real.sinh α = 2 * a / c := sinh_arsinhFun _
  have hsh_b : Real.sinh β = 2 * b / c := sinh_arsinhFun _
  have hch_a : Real.cosh α = arcsinhScale c a / c := by
    rw [cosh_arsinhFun]
    unfold arcsinhScale
    have heq : (2 * a / c) ^ 2 + 1 = (4 * a ^ 2 + c ^ 2) / c ^ 2 := by field_simp [hc0]; ring
    rw [heq, Real.sqrt_div (by nlinarith [sq_nonneg a, sq_pos_of_pos hc]), Real.sqrt_sq (le_of_lt hc)]
  have hch_b : Real.cosh β = arcsinhScale c b / c := by
    rw [cosh_arsinhFun]
    unfold arcsinhScale
    have heq : (2 * b / c) ^ 2 + 1 = (4 * b ^ 2 + c ^ 2) / c ^ 2 := by field_simp [hc0]; ring
    rw [heq, Real.sqrt_div (by nlinarith [sq_nonneg b, sq_pos_of_pos hc]), Real.sqrt_sq (le_of_lt hc)]
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hαβ : α = β := by linarith [show δ = (α - β) / 2 from rfl]
    have : 2 * a / c = 2 * b / c := by rw [← hsh_a, ← hsh_b, hαβ]
    exact hab (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (by
      have := congrArg (fun t => c * t) this; field_simp [hc0] at this; linarith))
  have hsum_ch : Real.cosh α + Real.cosh β = 2 * Real.cosh σ * Real.cosh δ := by
    rw [show α = σ + δ by ring, show β = σ - δ by ring, Real.cosh_add, Real.cosh_sub]; ring
  have hdiff_sh : Real.sinh α - Real.sinh β = 2 * Real.cosh σ * Real.sinh δ := by
    rw [show α = σ + δ by ring, show β = σ - δ by ring, Real.sinh_add, Real.sinh_sub]; ring
  refine ⟨hδ_ne, ?_⟩
  rw [arcsinhG_diag_eq hc a b]
  change 2 / (arcsinhScale c a + arcsinhScale c b) = (Real.tanh δ / δ) * dkRatio c a b
  have hdk : dkRatio c a b = δ / (a - b) := by
    unfold dkRatio
    rw [qPot'_eq_half_arsinh hc a, qPot'_eq_half_arsinh hc b]
    dsimp only [δ, α, β]; ring
  rw [hdk, Real.tanh_eq_sinh_div_cosh]
  have hcs_pos : 0 < Real.cosh σ := Real.cosh_pos σ
  have hcd_pos : 0 < Real.cosh δ := Real.cosh_pos δ
  have hden_g : arcsinhScale c a + arcsinhScale c b = c * (2 * Real.cosh σ * Real.cosh δ) := by
    calc arcsinhScale c a + arcsinhScale c b
        = c * (arcsinhScale c a / c + arcsinhScale c b / c) := by field_simp [hc0]
      _ = c * (Real.cosh α + Real.cosh β) := by rw [hch_a, hch_b]
      _ = c * (2 * Real.cosh σ * Real.cosh δ) := by rw [hsum_ch]
  have hab_eq : a - b = c * (Real.cosh σ * Real.sinh δ) := by
    have h1 : 2 * (a - b) / c = Real.sinh α - Real.sinh β := by rw [hsh_a, hsh_b]; ring
    rw [hdiff_sh] at h1
    have h2 := congrArg (fun t => c * t / 2) h1
    field_simp [hc0] at h2; linarith
  have hsd_ne : Real.sinh δ ≠ 0 := fun h0 => by
    rw [Real.sinh_eq] at h0
    have heq : Real.exp δ = Real.exp (-δ) := by linarith
    exact hδ_ne (by linarith [Real.exp_injective heq])
  rw [hden_g, hab_eq]
  field_simp [hc0, hδ_ne, ne_of_gt hcs_pos, ne_of_gt hcd_pos, hsd_ne]

/-- **Universal Strict Rotational Softening (`0 < (arcsinhG c)₂₂ < DK`)**:
For EVERY `c > 0` and ALL `a ≠ b` in `ℝ`, the `L = 2` matrix arcsinh rotational stiffness is
strictly smaller than the spectral arcsinh Daleckii-Krein divided difference! -/
theorem arcsinhG_rot_strictly_softer_than_dk {c a b : ℝ} (hc : 0 < c) (hab : a ≠ b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    0 < arcsinhG c y 2 2 ∧ arcsinhG c y 2 2 < dkRatio c a b := by
  intro y
  rcases arcsinhG_rot_eq_tanh_div_mul_dk hc hab with ⟨hδ_ne, heq⟩
  rcases tanh_div_bounds hδ_ne with ⟨_, hlt1, hpos_r⟩
  have hdk_pos : 0 < dkRatio c a b := by
    unfold dkRatio
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (qPot'_strictMono hc hlt)) (sub_neg.mpr hlt)
    · exact div_pos (sub_pos.mpr (qPot'_strictMono hc hgt)) (sub_pos.mpr hgt)
  rw [heq]
  exact ⟨mul_pos hpos_r hdk_pos, by nlinarith⟩

/-- **Lazy Reconciliation (`c → ∞`)**: the matrix-vs-spectral ratio `tanh δ(c) / δ(c) → 1`! -/
theorem arcsinhG_rot_ratio_lazy_tendsto_one {a b : ℝ} (hab : a ≠ b) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c) Filter.atTop (nhds 1) := by
  intro δ
  have hars_cont : Continuous arsinhFun := by
    unfold arsinhFun
    refine Continuous.log (continuous_id.add
      (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))) ?_
    intro u; exact ne_of_gt (e17_u_add_sqrt_pos u)
  have hδ_zero : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun c : ℝ => arsinhFun (2 * a / c)) Filter.atTop (nhds 0) := by
      simpa [arsinhFun_zero] using (hars_cont.continuousAt (x := (0 : ℝ))).tendsto.comp
        (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have h2 : Filter.Tendsto (fun c : ℝ => arsinhFun (2 * b / c)) Filter.atTop (nhds 0) := by
      simpa [arsinhFun_zero] using (hars_cont.continuousAt (x := (0 : ℝ))).tendsto.comp
        (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    simpa [δ] using (h1.sub h2).div_const 2
  have hinv_cosh : Filter.Tendsto (fun c : ℝ => (Real.cosh (δ c))⁻¹) Filter.atTop (nhds 1) := by
    simpa [Real.cosh_zero] using ((Real.continuous_cosh.continuousAt (x := (0 : ℝ))).tendsto.comp hδ_zero).inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_cosh tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    exact (tanh_div_bounds (arcsinhG_rot_eq_tanh_div_mul_dk hc hab).1).1
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    exact le_of_lt (tanh_div_bounds (arcsinhG_rot_eq_tanh_div_mul_dk hc hab).1).2.1

/-- **Rich Logarithmic Softening (`c → 0⁺`)**: for any `a ≠ b` with `a * b ≤ 0` (e.g., singular
`diag(2, 0)` or indefinite `diag(2, -2)`), the matrix-vs-spectral ratio `tanh δ(c) / δ(c) → 0`! -/
theorem arcsinhG_rot_ratio_rich_tendsto_zero {a b : ℝ} (hab : a ≠ b) (hsign : a * b ≤ 0) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro δ
  set M := max |a| |b|
  have hM_pos : 0 < M := by
    by_contra h0; push_neg at h0
    have ha0 : a = 0 := abs_nonpos_iff.mp (le_trans (le_max_left _ _) h0)
    have hb0 : b = 0 := abs_nonpos_iff.mp (le_trans (le_max_right _ _) h0)
    exact hab (ha0.trans hb0.symm)
  have hδ_lb : ∀ {c : ℝ}, 0 < c → Real.log (4 * M / c) / 2 ≤ |δ c| := fun {c} hc => by
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hars_ge : ∀ x : ℝ, 0 ≤ x → Real.log (2 * x) ≤ arsinhFun x := fun x hx => by
      by_cases hxz : x = 0
      · rw [hxz, mul_zero, Real.log_zero, arsinhFun_zero]
      · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hxz)
        unfold arsinhFun
        have hs : x ≤ Real.sqrt (x ^ 2 + 1) := Real.le_sqrt_of_sq_le (by linarith)
        exact Real.log_le_log (by linarith) (by linarith)
    have hars_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ arsinhFun x := fun x hx => by
      unfold arsinhFun
      exact Real.log_nonneg (by linarith [Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ x ^ 2 + 1 by nlinarith [sq_nonneg x])])
    have hsplit : |arsinhFun (2 * a / c) - arsinhFun (2 * b / c)| =
        arsinhFun (2 * |a| / c) + arsinhFun (2 * |b| / c) := by
      rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
      · have : a = 0 ∨ b = 0 := mul_eq_zero.mp (le_antisymm hsign (mul_nonneg ha hb))
        rcases this with rfl | rfl
        · simp only [mul_zero, zero_div, arsinhFun_zero, zero_sub, abs_neg, abs_zero, zero_add]
          rw [abs_of_nonneg hb]; exact abs_of_nonneg (hars_nn _ (by positivity))
        · simp only [mul_zero, zero_div, arsinhFun_zero, sub_zero, abs_zero, add_zero]
          rw [abs_of_nonneg ha]; exact abs_of_nonneg (hars_nn _ (by positivity))
      · have hnb : 2 * b / c = -(2 * |b| / c) := by rw [abs_of_neg hb]; ring
        rw [abs_of_nonneg ha, hnb, arsinhFun_neg, sub_neg_eq_add,
          abs_of_nonneg (add_nonneg (hars_nn _ (by positivity)) (hars_nn _ (by positivity)))]
      · have hna : 2 * a / c = -(2 * |a| / c) := by rw [abs_of_neg ha]; ring
        rw [abs_of_nonneg hb, hna, arsinhFun_neg,
          show -arsinhFun (2 * |a| / c) - arsinhFun (2 * b / c) =
            -(arsinhFun (2 * |a| / c) + arsinhFun (2 * b / c)) by ring,
          abs_neg, abs_of_nonneg (add_nonneg (hars_nn _ (by positivity)) (hars_nn _ (by positivity)))]
      · exfalso; nlinarith [mul_pos_of_neg_of_neg ha hb]
    have hsum_ge : Real.log (4 * M / c) ≤
        arsinhFun (2 * |a| / c) + arsinhFun (2 * |b| / c) := by
      rcases max_choice |a| |b| with haM | hbM
      · have h1 := hars_ge (2 * |a| / c) (by positivity)
        rw [show 2 * (2 * |a| / c) = 4 * M / c by dsimp only [M]; rw [haM]; ring] at h1
        linarith [hars_nn (2 * |b| / c) (by positivity)]
      · have h1 := hars_ge (2 * |b| / c) (by positivity)
        rw [show 2 * (2 * |b| / c) = 4 * M / c by dsimp only [M]; rw [hbM]; ring] at h1
        linarith [hars_nn (2 * |a| / c) (by positivity)]
    have hδ_abs : |δ c| = |arsinhFun (2 * a / c) - arsinhFun (2 * b / c)| / 2 := by
      dsimp only [δ]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hupper : Filter.Tendsto (fun c : ℝ => 2 / Real.log (4 * M / c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨4 * M * Real.exp (-(2 / ε)), by positivity, fun c hc_pos hc_dist => ?_⟩
    have hcm : 0 < c := hc_pos
    have hc_lt : c < 4 * M * Real.exp (-(2 / ε)) := by
      simpa [Real.dist_eq, abs_of_pos hcm] using hc_dist
    have hlog_gt : 2 / ε < Real.log (4 * M / c) := by
      have h1 : Real.exp (2 / ε) < 4 * M / c := by
        rw [Real.exp_neg] at hc_lt
        rw [lt_div_iff₀ hcm]
        have := mul_lt_mul_of_pos_right hc_lt (Real.exp_pos (2 / ε))
        have hcancel : 4 * M * (Real.exp (2 / ε))⁻¹ * Real.exp (2 / ε) = 4 * M := by
          field_simp [ne_of_gt (Real.exp_pos (2 / ε))]
        linarith
      calc 2 / ε = Real.log (Real.exp (2 / ε)) := (Real.log_exp _).symm
        _ < Real.log (4 * M / c) := Real.log_lt_log (Real.exp_pos _) h1
    have hlog_pos : 0 < Real.log (4 * M / c) := lt_trans (by positivity) hlog_gt
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by norm_num) hlog_pos)]
    exact (div_lt_iff₀ hlog_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hlog_gt])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun c hc =>
      le_of_lt (tanh_div_bounds (arcsinhG_rot_eq_tanh_div_mul_dk hc hab).1).2.2
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 4 * M by linarith)] with c hc_lt hc_pos
    have hlog_pos : 0 < Real.log (4 * M / c) :=
      Real.log_pos ((one_lt_div hc_pos).mpr hc_lt)
    have hδ_pos : 0 < |δ c| := lt_of_lt_of_le (half_pos hlog_pos) (hδ_lb hc_pos)
    have htanh_abs : |Real.tanh (δ c)| ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
        div_le_one (Real.cosh_pos _)]
      exact abs_le.mpr ⟨by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (δ c)],
        by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-δ c)]⟩
    calc Real.tanh (δ c) / δ c
        = |Real.tanh (δ c) / δ c| := (abs_of_pos (tanh_div_bounds
            (arcsinhG_rot_eq_tanh_div_mul_dk hc_pos hab).1).2.2).symm
      _ = |Real.tanh (δ c)| / |δ c| := abs_div _ _
      _ ≤ 1 / |δ c| := div_le_div_of_nonneg_right htanh_abs (le_of_lt hδ_pos)
      _ ≤ 1 / (Real.log (4 * M / c) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (half_pos hlog_pos) (hδ_lb hc_pos)
      _ = 2 / Real.log (4 * M / c) := by field_simp [ne_of_gt hlog_pos]

/-- **Exact `c = 3` Matrix-vs-Spectral Witnesses (`s_3(2) = s_3(-2) = 5`, `s_3(0) = 3`)**:
1. `diag(2, 0)`: `(arcsinhG 3)₂₂ = 1/4`, `dkRatio = (log 3)/4`, ratio `= 1 / log 3`, `1/4 < (log 3)/4`;
2. Isotropic-NTK indefinite `diag(2, -2)`: `(arcsinhG 3)₂₂ = 1/5`, `dkRatio = (log 3)/4`,
   ratio `= 4 / (5 log 3)`, `1/5 < (log 3)/4`! -/
theorem arcsinhG_dk_c3_witnesses :
    let y20 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let y2m2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -2, 0]
    arcsinhG 3 y20 2 2 = (1 : ℝ) / 4 ∧
    dkRatio 3 2 0 = Real.log 3 / 4 ∧
    arcsinhG 3 y20 2 2 / dkRatio 3 2 0 = (Real.log 3)⁻¹ ∧
    arcsinhG 3 y20 2 2 < dkRatio 3 2 0 ∧
    arcsinhG 3 y2m2 2 2 = (1 : ℝ) / 5 ∧
    dkRatio 3 2 (-2) = Real.log 3 / 4 ∧
    arcsinhG 3 y2m2 2 2 / dkRatio 3 2 (-2) = 4 / (5 * Real.log 3) ∧
    arcsinhG 3 y2m2 2 2 < dkRatio 3 2 (-2) := by
  intro y20 y2m2
  have hc : (0 : ℝ) < 3 := by norm_num
  have hs2 : arcsinhScale 3 2 = 5 := by
    unfold arcsinhScale; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsm2 : arcsinhScale 3 (-2) = 5 := by
    unfold arcsinhScale; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs0 : arcsinhScale 3 0 = 3 := by
    unfold arcsinhScale; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hars_pos : arsinhFun (4 / 3) = Real.log 3 := by
    unfold arsinhFun
    have hsq : Real.sqrt ((4 / 3 : ℝ) ^ 2 + 1) = 5 / 3 := by
      rw [show (4 / 3 : ℝ) ^ 2 + 1 = (5 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hlog3_ne : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hg20 : arcsinhG 3 y20 2 2 = (1 : ℝ) / 4 := by
    rw [show y20 = WithLp.toLp 2 ![2, 0, 0] from rfl, arcsinhG_diag_eq hc 2 0]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hs2, hs0]
    norm_num
  have hdk20 : dkRatio 3 2 0 = Real.log 3 / 4 := by
    unfold dkRatio
    rw [qPot'_eq_half_arsinh hc 2, qPot'_eq_half_arsinh hc 0,
      show (2 : ℝ) * 2 / 3 = 4 / 3 by norm_num, show (2 : ℝ) * 0 / 3 = 0 by norm_num,
      hars_pos, arsinhFun_zero]
    ring
  have hg2m2 : arcsinhG 3 y2m2 2 2 = (1 : ℝ) / 5 := by
    rw [show y2m2 = WithLp.toLp 2 ![2, -2, 0] from rfl, arcsinhG_diag_eq hc 2 (-2)]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hs2, hsm2]
    norm_num
  have hdk2m2 : dkRatio 3 2 (-2) = Real.log 3 / 4 := by
    unfold dkRatio
    rw [qPot'_eq_half_arsinh hc 2, qPot'_eq_half_arsinh hc (-2),
      show (2 : ℝ) * 2 / 3 = 4 / 3 by norm_num, show (2 : ℝ) * (-2) / 3 = -(4 / 3) by norm_num,
      arsinhFun_neg, hars_pos]
    ring
  refine ⟨hg20, hdk20, ?_, (arcsinhG_rot_strictly_softer_than_dk hc (by norm_num : (2 : ℝ) ≠ 0)).2,
    hg2m2, hdk2m2, ?_, (arcsinhG_rot_strictly_softer_than_dk hc (by norm_num : (2 : ℝ) ≠ -2)).2⟩
  · rw [hg20, hdk20]; field_simp [hlog3_ne]
  · rw [hg2m2, hdk2m2]; field_simp [hlog3_ne]

end TheoryLab.NNSubRiemannian
