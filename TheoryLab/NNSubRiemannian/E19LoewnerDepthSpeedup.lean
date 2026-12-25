import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.E05DeepLinear
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.E12FactorizationMirrorTrichotomy
import TheoryLab.NNSubRiemannian.E13DeepBuresCodazzi
import TheoryLab.NNSubRiemannian.E14DeepSymRootAndScalar
import TheoryLab.NNSubRiemannian.E15UniversalSpdNoMirror
import TheoryLab.NNSubRiemannian.E16MatrixArcsinh
import TheoryLab.NNSubRiemannian.E17DiagonalQPotential
import TheoryLab.NNSubRiemannian.E18AllDepthDaleckiiKrein

/-!
# E19: Universal `SPD(n)` / `Sym(n)` Loewner Softening, Anisotropy Monotonicity of `ρ_L`, Exact Condition-Number Speedup & Eigenvector-Alignment ODE

Unifies `E05`, `E12`, `E14`, `E15`, `E16`, `E17`, and `E18` into a single global geometric and
dynamical speedup law in arbitrary finite dimension `n ≥ 1` and arbitrary depth `L = m + 1 ≥ 2`:

1. **Strict Monotonicity of `ρ_L(u)` & `ρ_∞(u)` in Anisotropy `u` + Exact `κ`-Speedup Scaling**:
   - Define `cothScaled t := cosh t / sinhc t` (equals `t coth t` for `t ≠ 0`, `1` at `t = 0`),
     prove continuity on `ℝ`, strict monotonicity on `[0, ∞)`, and strict convexity on `[0, ∞)`
     (`cothScaled'' t = 2(t cosh t - sinh t) / sinh³ t > 0`).
   - Prove `rhoInf u = (sinhc (2 u))⁻¹`, hence **`rhoInf_strictAntiOn_Ici`**.
   - Prove **`rhoDepth_strictAntiOn_Ici`**: for **every real `L ≥ 2`**, `u ↦ ρ_L(u)` is strictly
     decreasing on `[0, ∞)` via the exact log-derivative identity
     `(log ρ_L⁻¹)'(x) = (x tanh x + cothScaled (β x) - cothScaled (α x)) / x > 0` (`α = 2/L, β = 1-α`).
   - Prove **exact condition-number speedup asymptotics** (`u = (log κ)/2`, `κ → ∞`):
     - `L = 2`: `(ρ_2(u))⁻¹ / ((log κ)/2) = (1 + κ⁻¹)/(1 - κ⁻¹) → 1`;
     - `L > 2` (every real `L > 2`):
       `(ρ_L(u))⁻¹ / (κ^{1 - 2/L} / (L - 2)) = (1 + κ⁻¹)(1 - κ^{-(1-2/L)}) / (1 - κ^{-2/L}) → 1`;
     - `L = ∞`: `(ρ_∞(u))⁻¹ / (κ / (2 log κ)) = 1 - κ⁻² → 1`.
2. **All-Dimension `SPD(n)` (`n ≥ 1`, `L = m + 1 ≥ 2`) Spectral-vs-Matrix Loewner Order & Sharpness**:
   - For any `S = Q diag(g) Qᵀ ∈ SPD(n)` (`P = S^L ∈ SPD(n)`), prove that `E05.deepNTK2 ![S,...,S]`
     equals `∑_{i,j} deepK22 m (g i) (g j) W_{ij}²` (`W = Qᵀ V Q`), and define the exact two-sided
     inverse metric operator `balancedMetricOp` (`balancedNtkOp ∘ balancedMetricOp = id`).
   - Compare mode-by-mode against the spectral Tsallis Daleckii-Krein Hessian `tsallisHessForm` and
     its inverse `tsallisNtkForm`:
     - **Global Loewner Sandwich**:
       `ρ_L(u_max) · H_L^{spec} ≼ g_L^{mat} ≼ H_L^{spec}` and
       `K_L^{spec} ≼ K_L^{mat} ≼ ρ_L(u_max)⁻¹ · K_L^{spec}`,
       with `u_max = (log(λ_max / λ_min))/2` (`n ≥ 1`, `L ≥ 2`, any `V : Matrix (Fin n) (Fin n) ℝ`)!
     - **Sharpness**: equality in the lower bound on `g` (upper bound on `K`) is attained on the
       symmetric `(argmax, argmin)` rotation mode `V = Q (E_{i_max, i_min} + E_{i_min, i_max}) Qᵀ`.
     - **Scalar Equality `iff`**: `g_L^{mat} = H_L^{spec}` (or `K_L^{mat} = K_L^{spec}`) as
       quadratic forms on `Sym(n)` **iff `∃ c > 0, P = c • 1`**.
3. **All-Dimension `Sym(n)` (`n ≥ 1`, `c > 0`) `L = 2` Scalar-Imbalance Arcsinh Loewner Order**:
   - For any `P = Q diag(d) Qᵀ ∈ Sym(n)` (including indefinite and `P = 0`!), link
     `E16.arcsinhFormN M V V` (`M = √(4 P² + c² I_n)`) to `∑_{i,j} ((s_c(d_i)+s_c(d_j))/2) W_{ij}²`
     and prove two-sided operator invertibility, global Loewner ordering
     `g_c^{mat} ≼ H_c^{spec}` and `K_c^{spec} ≼ K_c^{mat}`, sharp `tanh δ_max / δ_max` lower bound,
     and exact equality **iff `∃ a : ℝ, P = a • 1`**.
4. **Exact `2×2` Eigenvector-Alignment Dynamical Speedup & `κ = 64` Witness**:
   - Along `P(θ) = R(θ) diag(a, b) R(θ)ᵀ` (`a > b > 0`), prove `P'(0) = √2 (a - b) E_2`, and under any
     pure rotational costate `U = α E_2`, the exact angular velocity ratio satisfies
     `θ̇_mat / θ̇_spec = (ρ_L(log(a/b)/2))⁻¹ > 1` (and `δ(c) / tanh δ(c) > 1` for unbalanced `L = 2`).
   - Concrete `κ = 64` (`a = 64, b = 1`) speedup table: `L = 2 → 65 log 2 / 21`,
     `L = 3 → 13/4`, `L = 4 → 65/16`, `L = 6 → 325/64`, `L = ∞ → 1365 / (256 log 2)`.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Anisotropy Monotonicity of `ρ_L` / `ρ_∞` and Exact Condition-Number Speedup Scaling -/

private lemma e19_hasDerivAt_sinh (s : ℝ) : HasDerivAt Real.sinh (Real.cosh s) s := by
  have h := ((Real.hasDerivAt_exp s).sub
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    change Real.sinh x = (Real.exp x - Real.exp (-x)) / 2; exact Real.sinh_eq x)).congr_deriv ?_
  rw [Real.cosh_eq]; ring

private lemma e19_hasDerivAt_cosh (s : ℝ) : HasDerivAt Real.cosh (Real.sinh s) s := by
  have h := ((Real.hasDerivAt_exp s).add
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    change Real.cosh x = (Real.exp x + Real.exp (-x)) / 2; exact Real.cosh_eq x)).congr_deriv ?_
  rw [Real.sinh_eq]; ring

private lemma e19_cosh_gt_one {s : ℝ} (hs : 0 < s) : 1 < Real.cosh s := by
  rw [Real.cosh_eq]
  have hprod : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : Real.exp (-s) < Real.exp s := Real.exp_lt_exp.mpr (by linarith)
  have hsq : 0 < (Real.exp s - Real.exp (-s)) ^ 2 := sq_pos_of_pos (by linarith)
  have hexp_sq : (Real.exp s + Real.exp (-s)) ^ 2 = (Real.exp s - Real.exp (-s)) ^ 2 + 4 := by
    calc (Real.exp s + Real.exp (-s)) ^ 2
        = (Real.exp s - Real.exp (-s)) ^ 2 + 4 * (Real.exp s * Real.exp (-s)) := by ring
      _ = (Real.exp s - Real.exp (-s)) ^ 2 + 4 := by rw [hprod]; ring
  nlinarith [hexp_sq, hsq, Real.exp_pos s, Real.exp_pos (-s)]

private lemma e19_sinh_pos {s : ℝ} (hs : 0 < s) : 0 < Real.sinh s := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -s < s by linarith)]

private lemma e19_self_lt_sinh {s : ℝ} (hs : 0 < s) : s < Real.sinh s := by
  set f : ℝ → ℝ := fun t => Real.sinh t - t
  have hd : ∀ t : ℝ, HasDerivAt f (Real.cosh t - 1) t := fun t =>
    (e19_hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        linarith [e19_cosh_gt_one (by simpa [interior_Ici] using ht : 0 < t)])
  have h := hmono Set.left_mem_Ici (le_of_lt hs) hs
  simp only [f, Real.sinh_zero, sub_self] at h; linarith

private lemma e19_sinh_lt_mul_cosh {s : ℝ} (hs : 0 < s) : Real.sinh s < s * Real.cosh s := by
  set f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hd : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t =>
    (((hasDerivAt_id t).mul (e19_hasDerivAt_cosh t)).sub (e19_hasDerivAt_sinh t)).congr_deriv
      (by simp [id])
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        have htp : 0 < t := by simpa [interior_Ici] using ht
        exact mul_pos htp (e19_sinh_pos htp))
  have h := hmono Set.left_mem_Ici (le_of_lt hs) hs
  simp only [f, zero_mul, Real.sinh_zero, sub_self] at h; linarith

/-- Analytic function `cothScaled t = cosh t / sinhc t` (`= t coth t` for `t ≠ 0`, `1` at `0`). -/
noncomputable def cothScaled (t : ℝ) : ℝ :=
  Real.cosh t / sinhc t

lemma cothScaled_zero : cothScaled 0 = 1 := by
  simp [cothScaled, sinhc_zero, Real.cosh_zero]

lemma cothScaled_of_ne {t : ℝ} (ht : t ≠ 0) :
    cothScaled t = t * Real.cosh t / Real.sinh t := by
  unfold cothScaled
  rw [sinhc_of_ne ht]
  field_simp [ht]

lemma continuous_cothScaled : Continuous cothScaled :=
  Real.continuous_cosh.div continuous_sinhc (fun x => ne_of_gt (sinhc_pos x))

private lemma hasDerivAt_cothScaled {t : ℝ} (ht : 0 < t) :
    HasDerivAt cothScaled ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := by
  have hsh_ne : Real.sinh t ≠ 0 := ne_of_gt (e19_sinh_pos ht)
  have hnum : HasDerivAt (fun x : ℝ => x * Real.cosh x)
      (Real.cosh t + t * Real.sinh t) t := by
    simpa [id, one_mul] using (hasDerivAt_id t).mul (e19_hasDerivAt_cosh t)
  have hquot : HasDerivAt (fun x : ℝ => x * Real.cosh x / Real.sinh x)
      ((Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t := by
    refine (hnum.div (e19_hasDerivAt_sinh t) hsh_ne).congr_deriv ?_
    have hpyth : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [hsh_ne]
    nlinarith [hpyth]
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  exact cothScaled_of_ne (ne_of_gt hx)

private lemma cothScaled_deriv_pos {t : ℝ} (ht : 0 < t) :
    0 < (Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2 := by
  refine div_pos ?_ (sq_pos_of_pos (e19_sinh_pos ht))
  have h1 : t < Real.sinh t := e19_self_lt_sinh ht
  have h2 : 1 < Real.cosh t := e19_cosh_gt_one ht
  nlinarith [e19_sinh_pos ht]

/-- `cothScaled` is strictly increasing on `[0, ∞)`. -/
lemma cothScaled_strictMonoOn_Ici : StrictMonoOn cothScaled (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_cothScaled.continuousOn
    (fun t ht => by
      have htp : 0 < t := by simpa [interior_Ici] using ht
      rw [(hasDerivAt_cothScaled htp).deriv]
      exact cothScaled_deriv_pos htp)

/-- The derivative `t ↦ (sinh t cosh t - t) / sinh² t` is strictly increasing on `(0, ∞)`
(hence `cothScaled` is strictly convex on `[0, ∞)`). -/
lemma cothScaled_deriv_strictMonoOn_Ioi :
    StrictMonoOn (fun t : ℝ => (Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) (Set.Ioi 0) := by
  have hd : ∀ t ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivAt (fun x : ℝ => (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2)
        (2 * (t * Real.cosh t - Real.sinh t) / Real.sinh t ^ 3) t := by
    intro t ht
    have htp : 0 < t := by simpa [interior_Ioi] using ht
    have hsh_ne : Real.sinh t ≠ 0 := ne_of_gt (e19_sinh_pos htp)
    have hnum : HasDerivAt (fun x : ℝ => Real.sinh x * Real.cosh x - x)
        (2 * Real.sinh t ^ 2) t := by
      refine (((e19_hasDerivAt_sinh t).mul (e19_hasDerivAt_cosh t)).sub
        (hasDerivAt_id t)).congr_deriv ?_
      have hpyth : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      nlinarith [hpyth]
    have hden : HasDerivAt (fun x : ℝ => Real.sinh x ^ 2)
        (2 * Real.sinh t * Real.cosh t) t := by
      simpa [mul_assoc] using (e19_hasDerivAt_sinh t).pow 2
    refine (hnum.div hden (pow_ne_zero 2 hsh_ne)).congr_deriv ?_
    have hpyth : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    field_simp [hsh_ne]
    calc Real.sinh t ^ 3 - Real.cosh t * (Real.sinh t * Real.cosh t - t)
        = Real.sinh t * (Real.sinh t ^ 2 - Real.cosh t ^ 2) + Real.cosh t * t := by ring
      _ = Real.sinh t * (-1) + Real.cosh t * t := by rw [hpyth]; ring
      _ = Real.cosh t * t - Real.sinh t := by ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro t ht
    have hsh_ne : Real.sinh t ≠ 0 := ne_of_gt (e19_sinh_pos ht)
    exact (((Real.continuous_sinh.mul Real.continuous_cosh).sub continuous_id).continuousAt.div
      (Real.continuous_sinh.pow 2).continuousAt (pow_ne_zero 2 hsh_ne)).continuousWithinAt
  · intro t ht
    have htp : 0 < t := by simpa [interior_Ioi] using ht
    rw [(hd t ht).deriv]
    exact div_pos (by linarith [e19_sinh_lt_mul_cosh htp]) (pow_pos (e19_sinh_pos htp) 3)

/-- Exact simplified form `ρ_∞(u) = (sinhc (2 u))⁻¹` on all of `ℝ`. -/
lemma rhoInf_eq_inv_sinhc_two (u : ℝ) : rhoInf u = (sinhc (2 * u))⁻¹ := by
  by_cases hu : u = 0
  · subst hu; simp [rhoInf_zero, sinhc_zero]
  · rw [rhoInf_eq_two_u_div_sinh_two_u hu, sinhc_of_ne (mul_ne_zero (by norm_num) hu), inv_div]

/-- `ρ_∞` is strictly decreasing on `[0, ∞)` (1-line corollary of `sinhc_strictMonoOn_Ici`). -/
theorem rhoInf_strictAntiOn_Ici : StrictAntiOn rhoInf (Set.Ici 0) := by
  intro x hx y hy hlt
  rw [rhoInf_eq_inv_sinhc_two x, rhoInf_eq_inv_sinhc_two y]
  change 0 ≤ x at hx; change 0 ≤ y at hy
  exact inv_strictAnti₀ (sinhc_pos _) (sinhc_strictMonoOn_Ici (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith))

/-- **Strict Anisotropy Monotonicity of `ρ_L`**: for **every real depth `L ≥ 2`**, `u ↦ ρ_L(u)`
is strictly decreasing on `[0, ∞)` (larger eigenvalue condition number strictly softens rotation
relative to the spectral Tsallis twin!). -/
theorem rhoDepth_strictAntiOn_Ici {L : ℝ} (hL : 2 ≤ L) :
    StrictAntiOn (rhoDepth L) (Set.Ici 0) := by
  set α : ℝ := 2 / L
  set β : ℝ := 1 - α
  have hL_pos : 0 < L := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by dsimp only [α]; exact (div_le_one hL_pos).mpr hL
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
  set f : ℝ → ℝ := fun x => Real.log (rhoDepth L x)⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.log ?_ (fun x => ne_of_gt (inv_pos.mpr (rhoDepth_pos L x)))
    unfold rhoDepth
    have h1 : Continuous (fun x : ℝ => Real.cosh x) := Real.continuous_cosh
    have h2 : Continuous (fun x : ℝ => sinhc (α * x)) :=
      continuous_sinhc.comp (continuous_const.mul continuous_id)
    have h3 : Continuous (fun x : ℝ => sinhc (β * x)) :=
      continuous_sinhc.comp (continuous_const.mul continuous_id)
    exact (h1.inv₀ (fun x => ne_of_gt (Real.cosh_pos x))).mul
      (h2.div h3 (fun x => ne_of_gt (sinhc_pos _))) |>.inv₀
        (fun x => ne_of_gt (mul_pos (inv_pos.mpr (Real.cosh_pos x))
          (div_pos (sinhc_pos _) (sinhc_pos _))))
  have hlog_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((x * Real.tanh x + cothScaled (β * x) - cothScaled (α * x)) / x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hch_ne : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
    have hαx_pos : 0 < α * x := mul_pos hα_pos hx
    have hshα_ne : Real.sinh (α * x) ≠ 0 := ne_of_gt (e19_sinh_pos hαx_pos)
    have hd_ch : HasDerivAt (fun t : ℝ => Real.log (Real.cosh t)) (Real.sinh x / Real.cosh x) x :=
      (e19_hasDerivAt_cosh x).log hch_ne
    have hd_sα : HasDerivAt (fun t : ℝ => Real.log (Real.sinh (α * t)))
        (α * Real.cosh (α * x) / Real.sinh (α * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => Real.sinh (α * t)) (Real.cosh (α * x) * α) x := by
        simpa using (e19_hasDerivAt_sinh (α * x)).comp x ((hasDerivAt_id x).const_mul α)
      refine (h1.log hshα_ne).congr_deriv ?_; ring
    by_cases hβ0 : β = 0
    · have hα1 : α = 1 := by dsimp only [β] at hβ0; linarith
      have hev : f =ᶠ[nhds x] fun t : ℝ =>
          Real.log (Real.cosh t) + Real.log t - Real.log (Real.sinh t) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
        have htp : 0 < t := ht
        dsimp only [f]; unfold rhoDepth
        rw [show (2 : ℝ) / L = α from rfl, show 1 - α = β from rfl, hα1, hβ0,
          one_mul, zero_mul, sinhc_zero, div_one, sinhc_of_ne (ne_of_gt htp)]
        have hch_p : 0 < Real.cosh t := Real.cosh_pos t
        have hsh_p : 0 < Real.sinh t := e19_sinh_pos htp
        have heq : ((Real.cosh t)⁻¹ * (Real.sinh t / t))⁻¹ = Real.cosh t * t / Real.sinh t := by
          field_simp [ne_of_gt hch_p, ne_of_gt hsh_p, ne_of_gt htp]
        rw [heq, Real.log_div (ne_of_gt (mul_pos hch_p htp)) (ne_of_gt hsh_p),
          Real.log_mul (ne_of_gt hch_p) (ne_of_gt htp)]
      have hd_rhs : HasDerivAt (fun t : ℝ => Real.log (Real.cosh t) + Real.log t - Real.log (Real.sinh t))
          (Real.sinh x / Real.cosh x + x⁻¹ - Real.cosh x / Real.sinh x) x :=
        (hd_ch.add (Real.hasDerivAt_log hx_ne)).sub ((e19_hasDerivAt_sinh x).log (by simpa [hα1] using hshα_ne))
      refine (hd_rhs.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hβ0, hα1, zero_mul, one_mul, cothScaled_zero, cothScaled_of_ne hx_ne,
        Real.tanh_eq_sinh_div_cosh]
      field_simp [hx_ne, hch_ne, by simpa [hα1] using hshα_ne]
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm hβ0)
      have hβx_pos : 0 < β * x := mul_pos hβ_pos hx
      have hshβ_ne : Real.sinh (β * x) ≠ 0 := ne_of_gt (e19_sinh_pos hβx_pos)
      have hev : f =ᶠ[nhds x] fun t : ℝ =>
          Real.log (α / β) + Real.log (Real.cosh t) +
            Real.log (Real.sinh (β * t)) - Real.log (Real.sinh (α * t)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
        have htp : 0 < t := ht
        dsimp only [f]; unfold rhoDepth
        rw [show (2 : ℝ) / L = α from rfl, show 1 - α = β from rfl,
          sinhc_of_ne (ne_of_gt (mul_pos hα_pos htp)),
          sinhc_of_ne (ne_of_gt (mul_pos hβ_pos htp))]
        have hch_p : 0 < Real.cosh t := Real.cosh_pos t
        have hshα_p : 0 < Real.sinh (α * t) := e19_sinh_pos (mul_pos hα_pos htp)
        have hshβ_p : 0 < Real.sinh (β * t) := e19_sinh_pos (mul_pos hβ_pos htp)
        have heq : ((Real.cosh t)⁻¹ * (Real.sinh (α * t) / (α * t) / (Real.sinh (β * t) / (β * t))))⁻¹ =
            (α / β) * Real.cosh t * Real.sinh (β * t) / Real.sinh (α * t) := by
          field_simp [ne_of_gt hch_p, ne_of_gt hshα_p, ne_of_gt hshβ_p,
            ne_of_gt hα_pos, ne_of_gt hβ_pos, ne_of_gt htp]
        rw [heq, Real.log_div (ne_of_gt (mul_pos (mul_pos (div_pos hα_pos hβ_pos) hch_p) hshβ_p))
            (ne_of_gt hshα_p),
          Real.log_mul (ne_of_gt (mul_pos (div_pos hα_pos hβ_pos) hch_p)) (ne_of_gt hshβ_p),
          Real.log_mul (ne_of_gt (div_pos hα_pos hβ_pos)) (ne_of_gt hch_p)]
      have hd_sβ : HasDerivAt (fun t : ℝ => Real.log (Real.sinh (β * t)))
          (β * Real.cosh (β * x) / Real.sinh (β * x)) x := by
        have h1 : HasDerivAt (fun t : ℝ => Real.sinh (β * t)) (Real.cosh (β * x) * β) x := by
          simpa using (e19_hasDerivAt_sinh (β * x)).comp x ((hasDerivAt_id x).const_mul β)
        refine (h1.log hshβ_ne).congr_deriv ?_; ring
      have hd_rhs := (((hasDerivAt_const x (Real.log (α / β))).add hd_ch).add hd_sβ).sub hd_sα
      refine (hd_rhs.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [cothScaled_of_ne (ne_of_gt hβx_pos), cothScaled_of_ne (ne_of_gt hαx_pos),
        Real.tanh_eq_sinh_div_cosh]
      field_simp [hx_ne, hch_ne, hshα_ne, hshβ_ne]
      ring
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont.continuousOn fun x hx => ?_
    have hxp : 0 < x := by simpa [interior_Ici] using hx
    rw [(hlog_deriv x hxp).deriv]
    refine div_pos ?_ hxp
    have hxtanh_pos : 0 < x * Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact mul_pos hxp (div_pos (e19_sinh_pos hxp) (Real.cosh_pos x))
    by_cases hβα : α ≤ β
    · have hmono_c : cothScaled (α * x) ≤ cothScaled (β * x) :=
        cothScaled_strictMonoOn_Ici.monotoneOn
          (mul_nonneg (le_of_lt hα_pos) (le_of_lt hxp))
          (mul_nonneg hβ_nn (le_of_lt hxp))
          (mul_le_mul_of_nonneg_right hβα (le_of_lt hxp))
      linarith
    · push_neg at hβα
      set Δ : ℝ := (α - β) * x
      have hΔ_pos : 0 < Δ := mul_pos (sub_pos.mpr hβα) hxp
      set q : ℝ → ℝ := fun t => cothScaled (t + Δ) - cothScaled t
      have hq_mono : StrictMonoOn q (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0)
          ((continuous_cothScaled.comp (continuous_id.add continuous_const)).sub
            continuous_cothScaled).continuousOn
          (fun t ht => by
            have htp : 0 < t := by simpa [interior_Ici] using ht
            have htΔ : 0 < t + Δ := by linarith
            have hshift : HasDerivAt (fun u : ℝ => u + Δ) 1 t := (hasDerivAt_id t).add_const Δ
            have hcomp : HasDerivAt (fun u : ℝ => cothScaled (u + Δ))
                ((Real.sinh (t + Δ) * Real.cosh (t + Δ) - (t + Δ)) / Real.sinh (t + Δ) ^ 2) t := by
              simpa [Function.comp_def, mul_one] using (hasDerivAt_cothScaled htΔ).comp t hshift
            have hdq : HasDerivAt q
                ((Real.sinh (t + Δ) * Real.cosh (t + Δ) - (t + Δ)) / Real.sinh (t + Δ) ^ 2 -
                  (Real.sinh t * Real.cosh t - t) / Real.sinh t ^ 2) t :=
              hcomp.sub (hasDerivAt_cothScaled htp)
            rw [hdq.deriv]
            exact sub_pos.mpr (cothScaled_deriv_strictMonoOn_Ioi
              (show t ∈ Set.Ioi 0 from htp) (show t + Δ ∈ Set.Ioi 0 from htΔ) (by linarith)))
      have hβx_nn : 0 ≤ β * x := mul_nonneg hβ_nn (le_of_lt hxp)
      have h2βx_nn : 0 ≤ 2 * β * x := by linarith
      have hle_pt : β * x ≤ 2 * β * x := by linarith
      have hstep1 : q (β * x) ≤ q (2 * β * x) :=
        hq_mono.monotoneOn hβx_nn h2βx_nn hle_pt
      have hstep1' : cothScaled (α * x) - cothScaled (β * x) ≤
          cothScaled x - cothScaled (2 * β * x) := by
        simpa [q, show β * x + Δ = α * x by dsimp only [Δ]; ring,
          show 2 * β * x + Δ = x by dsimp only [Δ, β]; ring] using hstep1
      have hstep2 : 1 ≤ cothScaled (2 * β * x) := by
        rw [← cothScaled_zero]
        exact cothScaled_strictMonoOn_Ici.monotoneOn Set.left_mem_Ici h2βx_nn h2βx_nn
      have hgap : 0 < x * Real.tanh x + 1 - cothScaled x := by
        rw [Real.tanh_eq_sinh_div_cosh, cothScaled_of_ne (ne_of_gt hxp)]
        have hsh_p : 0 < Real.sinh x := e19_sinh_pos hxp
        have hch_p : 0 < Real.cosh x := Real.cosh_pos x
        have h2x : 2 * x < Real.sinh (2 * x) := e19_self_lt_sinh (by linarith)
        have hsh2x : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := by
          rw [show 2 * x = x + x by ring, Real.sinh_add]; ring
        have hpyth : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
        have heq : x * (Real.sinh x / Real.cosh x) + 1 - x * Real.cosh x / Real.sinh x =
            (Real.sinh x * Real.cosh x - x) / (Real.sinh x * Real.cosh x) := by
          field_simp [ne_of_gt hsh_p, ne_of_gt hch_p]; nlinarith [hpyth]
        rw [heq]
        exact div_pos (by linarith) (mul_pos hsh_p hch_p)
      linarith
  intro x hx y hy hlt
  have hlog_lt : f x < f y := hf_mono hx hy hlt
  have hinv_lt : (rhoDepth L x)⁻¹ < (rhoDepth L y)⁻¹ := by
    rwa [Real.log_lt_log_iff (inv_pos.mpr (rhoDepth_pos L x)) (inv_pos.mpr (rhoDepth_pos L y))] at hlog_lt
  exact (inv_lt_inv₀ (rhoDepth_pos L x) (rhoDepth_pos L y)).mp hinv_lt

/-- Exact closed-form speedup factor at `L = 2` in terms of condition number `κ > 1`:
`(ρ_2(log κ / 2))⁻¹ / (log κ / 2) = (1 + κ⁻¹) / (1 - κ⁻¹)`. -/
theorem rhoDepth_two_speedup_exact_and_asym :
    (∀ {κ : ℝ}, 1 < κ →
      (rhoDepth 2 (Real.log κ / 2))⁻¹ / (Real.log κ / 2) = (1 + κ⁻¹) / (1 - κ⁻¹)) ∧
    Filter.Tendsto (fun κ : ℝ => (rhoDepth 2 (Real.log κ / 2))⁻¹ / (Real.log κ / 2))
      Filter.atTop (nhds 1) := by
  have hexact : ∀ {κ : ℝ}, 1 < κ →
      (rhoDepth 2 (Real.log κ / 2))⁻¹ / (Real.log κ / 2) = (1 + κ⁻¹) / (1 - κ⁻¹) := by
    intro κ hκ
    set u := Real.log κ / 2
    have hκ_pos : 0 < κ := by linarith
    have hu_pos : 0 < u := div_pos (Real.log_pos hκ) (by norm_num)
    have h2u : Real.exp (2 * u) = κ := by
      rw [show 2 * u = Real.log κ by dsimp only [u]; ring, Real.exp_log hκ_pos]
    have hinv_u : Real.exp (-u) = κ⁻¹ * Real.exp u := by
      rw [← h2u, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have heu_pos : 0 < Real.exp u := Real.exp_pos u
    have hsub_pos : 0 < 1 - κ⁻¹ := by
      have : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
      linarith
    rw [rhoDepth_two (ne_of_gt hu_pos), Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hinv_u]
    field_simp [ne_of_gt hu_pos, ne_of_gt heu_pos, ne_of_gt hsub_pos,
      ne_of_gt (show 0 < 1 + κ⁻¹ by positivity)]
  refine ⟨hexact, ?_⟩
  have hinv0 : Filter.Tendsto (fun κ : ℝ => κ⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hnum : Filter.Tendsto (fun κ : ℝ => 1 + κ⁻¹) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hinv0
  have hden : Filter.Tendsto (fun κ : ℝ => 1 - κ⁻¹) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv0
  have hlim : Filter.Tendsto (fun κ : ℝ => (1 + κ⁻¹) / (1 - κ⁻¹)) Filter.atTop (nhds 1) := by
    simpa using hnum.div hden (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with κ hκ
  exact (hexact hκ).symm

/-- Exact closed-form speedup factor for **every real `L > 2`** in terms of `κ > 1`:
`(ρ_L(log κ / 2))⁻¹ / (κ^{1 - 2/L} / (L - 2)) = (1 + κ⁻¹)(1 - κ^{-(1 - 2/L)}) / (1 - κ^{-2/L}) → 1`. -/
theorem rhoDepth_speedup_exact_and_asym {L : ℝ} (hL : 2 < L) :
    (∀ {κ : ℝ}, 1 < κ →
      (rhoDepth L (Real.log κ / 2))⁻¹ / (κ ^ (1 - 2 / L) / (L - 2)) =
        (1 + κ⁻¹) * (1 - κ ^ (-(1 - 2 / L))) / (1 - κ ^ (-(2 / L)))) ∧
    Filter.Tendsto (fun κ : ℝ => (rhoDepth L (Real.log κ / 2))⁻¹ / (κ ^ (1 - 2 / L) / (L - 2)))
      Filter.atTop (nhds 1) := by
  set α : ℝ := 2 / L
  set β : ℝ := 1 - α
  have hL_pos : 0 < L := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hβ_pos : 0 < β := by dsimp only [β, α]; rw [sub_pos]; exact (div_lt_one hL_pos).mpr hL
  have hLm2_pos : 0 < L - 2 := by linarith
  have hexact : ∀ {κ : ℝ}, 1 < κ →
      (rhoDepth L (Real.log κ / 2))⁻¹ / (κ ^ β / (L - 2)) =
        (1 + κ⁻¹) * (1 - κ ^ (-β)) / (1 - κ ^ (-α)) := by
    intro κ hκ
    set u := Real.log κ / 2
    have hκ_pos : 0 < κ := by linarith
    have hu_pos : 0 < u := div_pos (Real.log_pos hκ) (by norm_num)
    have hκ_pow : ∀ s : ℝ, Real.exp (-(2 * s * u)) = κ ^ (-s) := fun s => by
      rw [Real.rpow_def_of_pos hκ_pos]; congr 1; dsimp only [u]; ring
    have hκ_pow_pos : ∀ s : ℝ, Real.exp (2 * s * u) = κ ^ s := fun s => by
      rw [Real.rpow_def_of_pos hκ_pos]; congr 1; dsimp only [u]; ring
    have hcosh_eq : Real.cosh u = Real.exp u * (1 + κ⁻¹) / 2 := by
      rw [Real.cosh_eq]
      have h : Real.exp (-u) = Real.exp u * κ⁻¹ := by
        have h1 : κ⁻¹ = Real.exp (-2 * u) := by
          rw [← Real.exp_log hκ_pos, ← Real.exp_neg]; congr 1; dsimp only [u]; ring
        rw [h1, ← Real.exp_add]; congr 1; ring
      rw [h]; ring
    have hsinh_eq : ∀ s : ℝ, Real.sinh (s * u) = Real.exp (s * u) * (1 - κ ^ (-s)) / 2 := fun s => by
      rw [Real.sinh_eq]
      have h : Real.exp (-(s * u)) = Real.exp (s * u) * κ ^ (-s) := by
        rw [← hκ_pow s, ← Real.exp_add]; congr 1; ring
      rw [h]; ring
    have hαβ_ratio : α / β = 2 / (L - 2) := by
      dsimp only [α, β]; field_simp [ne_of_gt hL_pos, ne_of_gt hLm2_pos]
    have hexp_comb : Real.exp u * Real.exp (β * u) / Real.exp (α * u) = κ ^ β := by
      rw [← Real.exp_add, ← Real.exp_sub, ← hκ_pow_pos β]
      congr 1; dsimp only [β, α]; ring
    have h1mα_ne : 1 - κ ^ (-α) ≠ 0 := by
      have hlt : κ ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hκ (by linarith)
      linarith
    have hρ_inv : (rhoDepth L u)⁻¹ =
        (α / β) * Real.cosh u * (Real.sinh (β * u) / Real.sinh (α * u)) := by
      unfold rhoDepth
      rw [show (2 : ℝ) / L = α from rfl, show 1 - α = β from rfl,
        sinhc_of_ne (ne_of_gt (mul_pos hα_pos hu_pos)),
        sinhc_of_ne (ne_of_gt (mul_pos hβ_pos hu_pos))]
      field_simp [ne_of_gt (Real.cosh_pos u), ne_of_gt (e19_sinh_pos (mul_pos hα_pos hu_pos)),
        ne_of_gt (e19_sinh_pos (mul_pos hβ_pos hu_pos)),
        ne_of_gt hα_pos, ne_of_gt hβ_pos, ne_of_gt hu_pos]
    rw [hρ_inv, hαβ_ratio, hcosh_eq, hsinh_eq β, hsinh_eq α]
    have hα_exp_ne : Real.exp (α * u) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hκβ_ne : κ ^ β ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hκ_pos _)
    calc 2 / (L - 2) * (Real.exp u * (1 + κ⁻¹) / 2) *
          (Real.exp (β * u) * (1 - κ ^ (-β)) / 2 / (Real.exp (α * u) * (1 - κ ^ (-α)) / 2)) /
          (κ ^ β / (L - 2))
        = (Real.exp u * Real.exp (β * u) / Real.exp (α * u)) / κ ^ β *
            ((1 + κ⁻¹) * (1 - κ ^ (-β)) / (1 - κ ^ (-α))) := by
              field_simp [ne_of_gt hLm2_pos, hα_exp_ne, h1mα_ne, hκβ_ne]
      _ = (1 + κ⁻¹) * (1 - κ ^ (-β)) / (1 - κ ^ (-α)) := by
            rw [hexp_comb, div_self hκβ_ne, one_mul]
  refine ⟨hexact, ?_⟩
  have hrpow0 : ∀ s : ℝ, 0 < s →
      Filter.Tendsto (fun κ : ℝ => κ ^ (-s)) Filter.atTop (nhds 0) := by
    intro s hs
    have hlog : Filter.Tendsto (fun κ : ℝ => Real.log κ * (-s)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun κ : ℝ => s * Real.log κ) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hs Real.tendsto_log_atTop
      have h2 := Filter.tendsto_neg_atTop_atBot.comp h1
      exact h2.congr (fun κ => by dsimp only [Function.comp_apply]; ring)
    have h := Real.tendsto_exp_atBot.comp hlog
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ
    exact (Real.rpow_def_of_pos hκ (-s)).symm
  have h1 : Filter.Tendsto (fun κ : ℝ => 1 + κ⁻¹) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  have h2 : Filter.Tendsto (fun κ : ℝ => 1 - κ ^ (-β)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (hrpow0 β hβ_pos)
  have h3 : Filter.Tendsto (fun κ : ℝ => 1 - κ ^ (-α)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (hrpow0 α hα_pos)
  have hlim : Filter.Tendsto (fun κ : ℝ => (1 + κ⁻¹) * (1 - κ ^ (-β)) / (1 - κ ^ (-α)))
      Filter.atTop (nhds 1) := by
    simpa using (h1.mul h2).div h3 (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with κ hκ
  exact (hexact hκ).symm

/-- Exact closed-form speedup factor at `L = ∞`:
`(ρ_∞(log κ / 2))⁻¹ / (κ / (2 log κ)) = 1 - κ⁻² → 1`. -/
theorem rhoInf_speedup_exact_and_asym :
    (∀ {κ : ℝ}, 1 < κ →
      (rhoInf (Real.log κ / 2))⁻¹ / (κ / (2 * Real.log κ)) = 1 - κ⁻¹ ^ 2) ∧
    Filter.Tendsto (fun κ : ℝ => (rhoInf (Real.log κ / 2))⁻¹ / (κ / (2 * Real.log κ)))
      Filter.atTop (nhds 1) := by
  have hexact : ∀ {κ : ℝ}, 1 < κ →
      (rhoInf (Real.log κ / 2))⁻¹ / (κ / (2 * Real.log κ)) = 1 - κ⁻¹ ^ 2 := by
    intro κ hκ
    have hκ_pos : 0 < κ := by linarith
    have hlog_pos : 0 < Real.log κ := Real.log_pos hκ
    rw [rhoInf_eq_inv_sinhc_two, inv_inv,
      show 2 * (Real.log κ / 2) = Real.log κ by ring,
      sinhc_of_ne (ne_of_gt hlog_pos), Real.sinh_eq, Real.exp_log hκ_pos,
      Real.exp_neg, Real.exp_log hκ_pos]
    field_simp [ne_of_gt hκ_pos, ne_of_gt hlog_pos]
  refine ⟨hexact, ?_⟩
  have hsq0 : Filter.Tendsto (fun κ : ℝ => κ⁻¹ ^ 2) Filter.atTop (nhds (0 ^ 2)) :=
    tendsto_inv_atTop_zero.pow 2
  have hlim : Filter.Tendsto (fun κ : ℝ => 1 - κ⁻¹ ^ 2) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hsq0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with κ hκ
  exact (hexact hκ).symm

/-! ### 2. All-Dimension `SPD(n)` (`L ≥ 2`) Spectral-vs-Matrix Loewner Order & Sharpness -/

private lemma e19_conj_orth_pow {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (k : ℕ) :
    (Q * A * Qᵀ) ^ k = Q * A ^ k * Qᵀ := by
  induction k with
  | zero => simp [hQ1]
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc Q * A ^ k * Qᵀ * (Q * A * Qᵀ)
          = Q * A ^ k * (Qᵀ * Q) * A * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (A ^ k * A) * Qᵀ := by rw [hQ2]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma e19_diag_pow {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    (Matrix.diagonal d) ^ k = Matrix.diagonal (fun i => d i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij, pow_succ]

/-- Clean orthogonal invariance helper using both `Q * Qᵀ = 1` and `Qᵀ * Q = 1`. -/
private lemma e19_frobInnerN_conj_orth' {n : ℕ} {Q A B : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (_hQ2 : Qᵀ * Q = 1) :
    frobInnerN (Qᵀ * A * Q) (Qᵀ * B * Q) = frobInnerN A B := by
  unfold frobInnerN
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : Qᵀ * (Aᵀ * Q) * (Qᵀ * B * Q) = Qᵀ * (Aᵀ * B) * Q := by
    calc Qᵀ * (Aᵀ * Q) * (Qᵀ * B * Q)
        = Qᵀ * Aᵀ * (Q * Qᵀ) * B * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (Aᵀ * B) * Q := by rw [hQ1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hQ1, Matrix.one_mul]

/-- Spectral `deepK22` eigenvalue mode (symmetric in `g, h`). -/
lemma deepK22_comm (m : ℕ) (g h : ℝ) : deepK22 m g h = deepK22 m h g := by
  unfold deepK22
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro k
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rw [show m + 1 - (k.val + 1) = m - k.val by omega,
    show m - (m - k.val) = k.val by omega, mul_comm]

lemma deepK22_self (m : ℕ) (g : ℝ) : deepK22 m g g = ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) := by
  unfold deepK22
  have hterm : ∀ k : Fin (m + 1), g ^ (2 * k.val) * g ^ (2 * (m - k.val)) = g ^ (2 * m) := fun k => by
    rw [← pow_add]; congr 1; omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Spectral Tsallis Daleckii-Krein mode (with diagonal value `tsallisPsi'' m a` when `a = b`). -/
noncomputable def tsallisDKEntry (m : ℕ) (a b : ℝ) : ℝ :=
  if a = b then tsallisPsi'' m a else tsallisDK m a b

lemma tsallisDKEntry_self (m : ℕ) (a : ℝ) : tsallisDKEntry m a a = tsallisPsi'' m a := by
  simp [tsallisDKEntry]

lemma tsallisDKEntry_comm (m : ℕ) (a b : ℝ) : tsallisDKEntry m a b = tsallisDKEntry m b a := by
  unfold tsallisDKEntry
  by_cases hab : a = b
  · simp [hab]
  · have hba : b ≠ a := Ne.symm hab
    simp only [if_neg hab, if_neg hba, tsallisDK]
    have h1 : tsallisPsi' m b - tsallisPsi' m a = -(tsallisPsi' m a - tsallisPsi' m b) := by ring
    have h2 : b - a = -(a - b) := by ring
    rw [h1, h2, neg_div_neg_eq]

lemma tsallisDKEntry_pos {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < tsallisDKEntry m a b := by
  unfold tsallisDKEntry
  by_cases hab : a = b
  · simp only [if_pos hab, tsallisPsi'']
    by_cases hm1 : m = 1
    · simp only [if_pos hm1, klScalar'']; positivity
    · simp only [if_neg hm1, tsallisScalar'']; positivity
  · simp only [if_neg hab, tsallisDK]
    have hmono : ∀ x y : ℝ, 0 < x → x < y → tsallisPsi' m x < tsallisPsi' m y := by
      intro x y hx hxy
      unfold tsallisPsi'
      by_cases hm1 : m = 1
      · simp only [if_pos hm1, klScalar']; linarith [Real.log_lt_log hx hxy]
      · have hL3 : 3 ≤ m + 1 := by omega
        simp only [if_neg hm1]
        exact (strictMonoOn_of_deriv_pos (convex_Ioi 0)
          (fun t ht => (hasDerivAt_tsallisScalar' hL3 ht).continuousAt.continuousWithinAt)
          (fun t ht => by
            have htp : 0 < t := by simpa [interior_Ioi] using ht
            rw [(hasDerivAt_tsallisScalar' hL3 htp).deriv]
            unfold tsallisScalar''; positivity)) hx (lt_trans hx hxy) hxy
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hmono a b ha hlt)) (sub_neg.mpr hlt)
    · exact div_pos (sub_pos.mpr (hmono b a hb hgt)) (sub_pos.mpr hgt)

/-- **Universal Mode-by-Mode All-Depth Master Identity**:
for every `L = m + 1 ≥ 2` and all `g, h > 0`,
`(deepK22 m g h)⁻¹ = rhoDepth L (log(g^L / h^L) / 2) * tsallisDKEntry m (g^L) (h^L)`
(holds both for `g ≠ h` and on the diagonal `g = h` where `rhoDepth L 0 = 1`!). -/
theorem deepK22_inv_eq_rhoDepth_mul_tsallisDKEntry {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) :
    (deepK22 m g h)⁻¹ =
      rhoDepth ((m + 1 : ℕ) : ℝ) (Real.log (g ^ (m + 1) / h ^ (m + 1)) / 2) *
        tsallisDKEntry m (g ^ (m + 1)) (h ^ (m + 1)) := by
  by_cases hgh : g = h
  · subst hgh
    rw [div_self (ne_of_gt (pow_pos hg _)), Real.log_one, zero_div, rhoDepth_zero, one_mul,
      tsallisDKEntry_self, deepK22_self]
    have hdiag := (deepBalancedG_diag_matches_tsallis_hessian m hg hg).1
    rw [deepBalancedG_diag_eq m hg hg 0 0] at hdiag
    exact hdiag
  · have hab_ne : g ^ (m + 1) ≠ h ^ (m + 1) := fun heq =>
      hgh ((pow_left_inj₀ (le_of_lt hg) (le_of_lt hh) (by omega : m + 1 ≠ 0)).mp heq)
    have h := (deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK hm hg hh hgh).2
    rw [deepBalancedG_diag_eq m hg hh 2 2] at h
    simpa [tsallisDKEntry, hab_ne] using h

/-- All-depth `L = m + 1` symmetric balanced NTK linear operator on `n × n` matrices. -/
def balancedNtkOp {n : ℕ} (m : ℕ) (S V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin (m + 1), (S * S) ^ (m - k.val) * V * (S * S) ^ k.val

/-- Exact eigenbasis two-sided inverse operator `g_L^{mat} = (K_L^{mat})⁻¹`. -/
noncomputable def balancedMetricOp {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => (deepK22 m (g i) (g j))⁻¹ * (Qᵀ * V * Q) i j) * Qᵀ

/-- Exact spectral Tsallis Daleckii-Krein Hessian operator `H_L^{spec}`. -/
noncomputable def tsallisHessOp {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => tsallisDKEntry m (g i ^ (m + 1)) (g j ^ (m + 1)) * (Qᵀ * V * Q) i j) * Qᵀ

/-- Exact inverse spectral Tsallis NTK operator `K_L^{spec} = (H_L^{spec})⁻¹`. -/
noncomputable def tsallisNtkOp {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => (tsallisDKEntry m (g i ^ (m + 1)) (g j ^ (m + 1)))⁻¹ * (Qᵀ * V * Q) i j) * Qᵀ

private lemma e19_conj_diag_op {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (c : Fin n → Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    Qᵀ * (Q * Matrix.of (fun i j => c i j * W i j) * Qᵀ) * Q =
      Matrix.of (fun i j => c i j * W i j) := by
  calc Qᵀ * (Q * Matrix.of (fun i j => c i j * W i j) * Qᵀ) * Q
      = (Qᵀ * Q) * Matrix.of (fun i j => c i j * W i j) * (Qᵀ * Q) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.of (fun i j => c i j * W i j) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]

/-- Exact eigenbasis diagonalization of `balancedNtkOp` (and `E05.deepNTK2 ![S, ..., S]`). -/
theorem balancedNtkOp_eigen_diag {n : ℕ} (m : ℕ) {S Q : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hspec : S = Q * Matrix.diagonal g * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    Qᵀ * balancedNtkOp m S V * Q =
      Matrix.of (fun i j => deepK22 m (g i) (g j) * (Qᵀ * V * Q) i j) := by
  have hS2 : S * S = Q * Matrix.diagonal (fun i => g i ^ 2) * Qᵀ := by
    rw [hspec]
    calc Q * Matrix.diagonal g * Qᵀ * (Q * Matrix.diagonal g * Qᵀ)
        = Q * Matrix.diagonal g * (Qᵀ * Q) * Matrix.diagonal g * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal g * Matrix.diagonal g) * Qᵀ := by
            rw [hQ2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => g i ^ 2) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, pow_two]
  ext i j
  unfold balancedNtkOp
  simp only [Matrix.of_apply, Matrix.mul_sum, Matrix.sum_apply, Finset.sum_mul]
  rw [deepK22_comm m (g i) (g j)]
  simp only [deepK22, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hS2, e19_conj_orth_pow hQ1 hQ2, e19_conj_orth_pow hQ1 hQ2, e19_diag_pow, e19_diag_pow]
  have hterm : Qᵀ * (Q * Matrix.diagonal (fun a => (g a ^ 2) ^ (m - k.val)) * Qᵀ * V *
        (Q * Matrix.diagonal (fun a => (g a ^ 2) ^ k.val) * Qᵀ)) * Q =
      Matrix.diagonal (fun a => g a ^ (2 * (m - k.val))) * (Qᵀ * V * Q) *
        Matrix.diagonal (fun a => g a ^ (2 * k.val)) := by
    calc Qᵀ * (Q * Matrix.diagonal (fun a => (g a ^ 2) ^ (m - k.val)) * Qᵀ * V *
            (Q * Matrix.diagonal (fun a => (g a ^ 2) ^ k.val) * Qᵀ)) * Q
        = (Qᵀ * Q) * Matrix.diagonal (fun a => (g a ^ 2) ^ (m - k.val)) * (Qᵀ * V * Q) *
            Matrix.diagonal (fun a => (g a ^ 2) ^ k.val) * (Qᵀ * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => g a ^ (2 * (m - k.val))) * (Qᵀ * V * Q) *
            Matrix.diagonal (fun a => g a ^ (2 * k.val)) := by
            rw [hQ2, Matrix.one_mul, Matrix.mul_one]
            simp only [← pow_mul]
  rw [hterm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Nat.mul_comm _ 2]
  ring

/-- Two-sided operator invertibility: `balancedNtkOp ∘ balancedMetricOp = id` and vice versa! -/
theorem balancedMetricOp_two_sided_inverse {n : ℕ} (m : ℕ) {S Q : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → ℝ} (hg : ∀ i, 0 < g i)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hspec : S = Q * Matrix.diagonal g * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    balancedNtkOp m S (balancedMetricOp m Q g V) = V ∧
    balancedMetricOp m Q g (balancedNtkOp m S V) = V := by
  have hk_ne : ∀ i j, deepK22 m (g i) (g j) ≠ 0 := fun i j =>
    ne_of_gt (deepK22_pos m (hg i) (hg j))
  constructor
  · have h := balancedNtkOp_eigen_diag m hQ1 hQ2 hspec (balancedMetricOp m Q g V)
    rw [balancedMetricOp, e19_conj_diag_op hQ1 hQ2] at h
    have heq : Qᵀ * balancedNtkOp m S (balancedMetricOp m Q g V) * Q = Qᵀ * V * Q := by
      rw [balancedMetricOp, h]; ext i j; simp only [Matrix.of_apply]
      rw [← mul_assoc, mul_inv_cancel₀ (hk_ne i j), one_mul]
    calc balancedNtkOp m S (balancedMetricOp m Q g V)
        = (Q * Qᵀ) * balancedNtkOp m S (balancedMetricOp m Q g V) * (Q * Qᵀ) := by
            rw [hQ1, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * balancedNtkOp m S (balancedMetricOp m Q g V) * Q) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Qᵀ * V * Q) * Qᵀ := by rw [heq]
      _ = V := by
            calc Q * (Qᵀ * V * Q) * Qᵀ = (Q * Qᵀ) * V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
              _ = V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  · unfold balancedMetricOp
    rw [balancedNtkOp_eigen_diag m hQ1 hQ2 hspec V]
    have heq : (Matrix.of fun i j =>
          (deepK22 m (g i) (g j))⁻¹ *
            (Matrix.of fun i j => deepK22 m (g i) (g j) * (Qᵀ * V * Q) i j) i j) =
        Qᵀ * V * Q := by
      ext i j; simp only [Matrix.of_apply]
      rw [← mul_assoc, inv_mul_cancel₀ (hk_ne i j), one_mul]
    rw [heq]
    calc Q * (Qᵀ * V * Q) * Qᵀ = (Q * Qᵀ) * V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]

/-- Helper expressing `frobInnerN V (Q * Matrix.of (c * W) * Qᵀ)` as `∑ i, ∑ j, c i j * W i j ^ 2`. -/
private lemma e19_frob_quad_eigen {n : ℕ} {Q V : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (c : Fin n → Fin n → ℝ) :
    frobInnerN V (Q * Matrix.of (fun i j => c i j * (Qᵀ * V * Q) i j) * Qᵀ) =
      ∑ i : Fin n, ∑ j : Fin n, c i j * (Qᵀ * V * Q) i j ^ 2 := by
  have h1 := (e19_frobInnerN_conj_orth' hQ1 hQ2 (A := V)
    (B := Q * Matrix.of (fun i j => c i j * (Qᵀ * V * Q) i j) * Qᵀ)).symm
  rw [h1, e19_conj_diag_op hQ1 hQ2]
  unfold frobInnerN Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact identification of `⟨V, balancedNtkOp m S V⟩_F` with `E05.deepNTK2 ![S, ..., S] V V`. -/
lemma deepNTK2_eq_balancedNtk_eigen {n : ℕ} (m : ℕ) {S Q : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → ℝ} (hS : Sᵀ = S) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hspec : S = Q * Matrix.diagonal g * Qᵀ) (V : Matrix (Fin n) (Fin n) ℝ) :
    let W := Qᵀ * V * Q
    deepNTK2 (dims := fun _ => n) (fun _ : Fin (m + 1) => S) V V =
      ∑ i : Fin n, ∑ j : Fin n, deepK22 m (g i) (g j) * W i j ^ 2 := by
  intro W
  have h := (deepSymNTKN_eq_deepNTK2 m S hS V V).2
  have hsum : deepSymNTKN m S V V = frobInnerN V (balancedNtkOp m S V) := by
    unfold deepSymNTKN balancedNtkOp frobInnerN
    simp only [Matrix.mul_sum, Matrix.trace_sum]
  rw [h, hsum]
  have heig : balancedNtkOp m S V =
      Q * Matrix.of (fun i j => deepK22 m (g i) (g j) * W i j) * Qᵀ := by
    rw [← balancedNtkOp_eigen_diag m hQ1 hQ2 hspec V]
    symm
    calc Q * (Qᵀ * balancedNtkOp m S V * Q) * Qᵀ
        = (Q * Qᵀ) * balancedNtkOp m S V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = balancedNtkOp m S V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  rw [heig, e19_frob_quad_eigen hQ1 hQ2]

/-- **Universal `SPD(n)` (`n ≥ 1`, `L = m + 1 ≥ 2`) Spectral-vs-Matrix Loewner Sandwich,
Sharpness & Scalar Equality `iff`**:
For ANY positive definite `P = S^L ∈ SPD(n)` with `S = Q diag(g) Qᵀ` (`g i > 0`), letting
`i_max, i_min` attain `max_i g_i, min_i g_i` and `u_max = log(g(i_max)^L / g(i_min)^L) / 2`:
1. `ρ_L(u_max) · ⟨V, H_L^{spec} V⟩ ≤ ⟨V, g_L^{mat} V⟩ ≤ ⟨V, H_L^{spec} V⟩` (all `V`);
2. `⟨V, K_L^{spec} V⟩ ≤ ⟨V, K_L^{mat} V⟩ ≤ ρ_L(u_max)⁻¹ · ⟨V, K_L^{spec} V⟩` (all `V`);
3. **Sharpness**: for `V* = Q (E_{i_max, i_min} + E_{i_min, i_max}) Qᵀ`, the lower bound on `g`
   (and upper bound on `K`) is attained with **exact equality**;
4. **Scalar Equality `iff`**: `(∀ V, Vᵀ = V → g_L^{mat}(V) = H_L^{spec}(V)) ↔ ∃ c > 0, P = c • 1`. -/
theorem deep_spdn_loewner_sandwich_and_sharpness {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    {S Q : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℝ}
    (hg : ∀ i, 0 < g i) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hspec : S = Q * Matrix.diagonal g * Qᵀ) :
    let L := m + 1
    let P := S ^ L
    let g_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ g
    let g_min := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ g
    let u_max := Real.log (g_max ^ L / g_min ^ L) / 2
    (∀ V : Matrix (Fin n) (Fin n) ℝ,
      rhoDepth (L : ℝ) u_max * frobInnerN V (tsallisHessOp m Q g V) ≤
        frobInnerN V (balancedMetricOp m Q g V) ∧
      frobInnerN V (balancedMetricOp m Q g V) ≤ frobInnerN V (tsallisHessOp m Q g V) ∧
      frobInnerN V (tsallisNtkOp m Q g V) ≤ frobInnerN V (balancedNtkOp m S V) ∧
      frobInnerN V (balancedNtkOp m S V) ≤
        (rhoDepth (L : ℝ) u_max)⁻¹ * frobInnerN V (tsallisNtkOp m Q g V)) ∧
    (∃ Vstar : Matrix (Fin n) (Fin n) ℝ, Vstarᵀ = Vstar ∧ Vstar ≠ 0 ∧
      frobInnerN Vstar (balancedMetricOp m Q g Vstar) =
        rhoDepth (L : ℝ) u_max * frobInnerN Vstar (tsallisHessOp m Q g Vstar)) ∧
    ((∀ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ = V →
        frobInnerN V (balancedMetricOp m Q g V) = frobInnerN V (tsallisHessOp m Q g V)) ↔
      ∃ c : ℝ, 0 < c ∧ P = c • 1) := by
  intro L P g_max g_min u_max
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne_univ g
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne_univ g
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
  have hgm_pos : 0 < g_min := by dsimp only [g_min]; rw [himin]; exact hg imin
  have hgM_pos : 0 < g_max := by dsimp only [g_max]; rw [himax]; exact hg imax
  have hu_le : ∀ i j : Fin n,
      |Real.log (g i ^ L / g j ^ L) / 2| ≤ u_max := by
    intro i j
    have hlog_eq : ∀ x y : ℝ, 0 < x → 0 < y →
        Real.log (x ^ L / y ^ L) = (L : ℝ) * (Real.log x - Real.log y) := fun x y hx hy => by
      rw [← div_pow, Real.log_pow, Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
    rw [show u_max = (L : ℝ) * (Real.log g_max - Real.log g_min) / 2 by
      dsimp only [u_max]; rw [hlog_eq g_max g_min hgM_pos hgm_pos]]
    rw [hlog_eq (g i) (g j) (hg i) (hg j)]
    have hli : Real.log g_min ≤ Real.log (g i) ∧ Real.log (g i) ≤ Real.log g_max :=
      ⟨Real.log_le_log hgm_pos (Finset.inf'_le g (Finset.mem_univ i)),
        Real.log_le_log (hg i) (Finset.le_sup' g (Finset.mem_univ i))⟩
    have hlj : Real.log g_min ≤ Real.log (g j) ∧ Real.log (g j) ≤ Real.log g_max :=
      ⟨Real.log_le_log hgm_pos (Finset.inf'_le g (Finset.mem_univ j)),
        Real.log_le_log (hg j) (Finset.le_sup' g (Finset.mem_univ j))⟩
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have hrho_bounds : ∀ i j : Fin n,
      rhoDepth (L : ℝ) u_max ≤
        rhoDepth (L : ℝ) (Real.log (g i ^ L / g j ^ L) / 2) ∧
      rhoDepth (L : ℝ) (Real.log (g i ^ L / g j ^ L) / 2) ≤ 1 := by
    intro i j
    set uij := Real.log (g i ^ L / g j ^ L) / 2
    have hu_abs : |uij| ≤ u_max := hu_le i j
    have hanti := (rhoDepth_strictAntiOn_Ici hL_ge2).antitoneOn
    have hlow : rhoDepth (L : ℝ) u_max ≤ rhoDepth (L : ℝ) uij := by
      rw [← rhoDepth_abs (L : ℝ) uij]
      exact hanti (abs_nonneg uij) (le_trans (abs_nonneg uij) hu_abs) hu_abs
    have hhigh : rhoDepth (L : ℝ) uij ≤ 1 := by
      rw [← rhoDepth_abs (L : ℝ) uij, ← rhoDepth_zero (L : ℝ)]
      exact hanti Set.left_mem_Ici (abs_nonneg uij) (abs_nonneg uij)
    exact ⟨hlow, hhigh⟩
  have hmode_g : ∀ i j : Fin n,
      rhoDepth (L : ℝ) u_max * tsallisDKEntry m (g i ^ L) (g j ^ L) ≤
        (deepK22 m (g i) (g j))⁻¹ ∧
      (deepK22 m (g i) (g j))⁻¹ ≤ tsallisDKEntry m (g i ^ L) (g j ^ L) := by
    intro i j
    rw [deepK22_inv_eq_rhoDepth_mul_tsallisDKEntry hm (hg i) (hg j)]
    have hdk_pos := tsallisDKEntry_pos hm (pow_pos (hg i) L) (pow_pos (hg j) L)
    rcases hrho_bounds i j with ⟨hl, hh⟩
    exact ⟨mul_le_mul_of_nonneg_right hl (le_of_lt hdk_pos),
      by simpa [L, Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_right hh (le_of_lt hdk_pos)⟩
  have hmode_k : ∀ i j : Fin n,
      (tsallisDKEntry m (g i ^ L) (g j ^ L))⁻¹ ≤ deepK22 m (g i) (g j) ∧
      deepK22 m (g i) (g j) ≤
        (rhoDepth (L : ℝ) u_max)⁻¹ * (tsallisDKEntry m (g i ^ L) (g j ^ L))⁻¹ := by
    intro i j
    have hk_pos : 0 < deepK22 m (g i) (g j) := deepK22_pos m (hg i) (hg j)
    have hdk_pos := tsallisDKEntry_pos hm (pow_pos (hg i) L) (pow_pos (hg j) L)
    have hρ_pos : 0 < rhoDepth (L : ℝ) u_max := rhoDepth_pos _ _
    rcases hmode_g i j with ⟨hl, hh⟩
    constructor
    · have := (inv_le_inv₀ hdk_pos (inv_pos.mpr hk_pos)).mpr hh; rwa [inv_inv] at this
    · have := (inv_le_inv₀ (inv_pos.mpr hk_pos) (mul_pos hρ_pos hdk_pos)).mpr hl
      rwa [inv_inv, mul_inv_rev, mul_comm] at this
  have hK_eq : ∀ V : Matrix (Fin n) (Fin n) ℝ,
      frobInnerN V (balancedNtkOp m S V) =
        ∑ i : Fin n, ∑ j : Fin n, deepK22 m (g i) (g j) * (Qᵀ * V * Q) i j ^ 2 := by
    intro V
    have heig : balancedNtkOp m S V =
        Q * Matrix.of (fun i j => deepK22 m (g i) (g j) * (Qᵀ * V * Q) i j) * Qᵀ := by
      rw [← balancedNtkOp_eigen_diag m hQ1 hQ2 hspec V]
      symm
      calc Q * (Qᵀ * balancedNtkOp m S V * Q) * Qᵀ
          = (Q * Qᵀ) * balancedNtkOp m S V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = balancedNtkOp m S V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
    rw [heig, e19_frob_quad_eigen hQ1 hQ2]
  -- Part 1: global Loewner inequalities
  have hpart1 : ∀ V : Matrix (Fin n) (Fin n) ℝ,
      rhoDepth (L : ℝ) u_max * frobInnerN V (tsallisHessOp m Q g V) ≤
        frobInnerN V (balancedMetricOp m Q g V) ∧
      frobInnerN V (balancedMetricOp m Q g V) ≤ frobInnerN V (tsallisHessOp m Q g V) ∧
      frobInnerN V (tsallisNtkOp m Q g V) ≤ frobInnerN V (balancedNtkOp m S V) ∧
      frobInnerN V (balancedNtkOp m S V) ≤
        (rhoDepth (L : ℝ) u_max)⁻¹ * frobInnerN V (tsallisNtkOp m Q g V) := by
    intro V
    unfold balancedMetricOp tsallisHessOp tsallisNtkOp
    rw [e19_frob_quad_eigen hQ1 hQ2, e19_frob_quad_eigen hQ1 hQ2,
      e19_frob_quad_eigen hQ1 hQ2, hK_eq V]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hmode_g i j).1 (sq_nonneg _)
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hmode_g i j).2 (sq_nonneg _)
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hmode_k i j).1 (sq_nonneg _)
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hmode_k i j).2 (sq_nonneg _)
  -- Part 2: sharpness witness on `(imax, imin)` mode
  have hpart2 : ∃ Vstar : Matrix (Fin n) (Fin n) ℝ, Vstarᵀ = Vstar ∧ Vstar ≠ 0 ∧
      frobInnerN Vstar (balancedMetricOp m Q g Vstar) =
        rhoDepth (L : ℝ) u_max * frobInnerN Vstar (tsallisHessOp m Q g Vstar) := by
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
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M imax imin) h0
      simp only [W0, Matrix.of_apply, Matrix.zero_apply, and_self, ↓reduceIte] at this
      by_cases heq : imax = imin
      · simp [heq] at this
      · simp [heq] at this
    set Vstar := Q * W0 * Qᵀ
    have hVs_sym : Vstarᵀ = Vstar := by
      dsimp only [Vstar]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW0_sym, Matrix.mul_assoc]
    have hW_back : Qᵀ * Vstar * Q = W0 := by
      dsimp only [Vstar]
      calc Qᵀ * (Q * W0 * Qᵀ) * Q = (Qᵀ * Q) * W0 * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = W0 := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    have hVs_ne : Vstar ≠ 0 := fun h0 => hW0_ne (by rw [← hW_back, h0]; simp)
    refine ⟨Vstar, hVs_sym, hVs_ne, ?_⟩
    unfold balancedMetricOp tsallisHessOp
    rw [e19_frob_quad_eigen hQ1 hQ2, e19_frob_quad_eigen hQ1 hQ2, hW_back, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : (i = imax ∧ j = imin) ∨ (i = imin ∧ j = imax)
    · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hgM : g_max = g imax := himax
        have hgm : g_min = g imin := himin
        rw [hi, hj, deepK22_inv_eq_rhoDepth_mul_tsallisDKEntry hm (hg imax) (hg imin),
          show Real.log (g imax ^ (m + 1) / g imin ^ (m + 1)) / 2 = u_max by
            dsimp only [u_max, L]; rw [hgM, hgm]]; ring
      · have hgM : g_max = g imax := himax
        have hgm : g_min = g imin := himin
        rw [hi, hj, deepK22_inv_eq_rhoDepth_mul_tsallisDKEntry hm (hg imin) (hg imax),
          show Real.log (g imin ^ (m + 1) / g imax ^ (m + 1)) / 2 = -u_max by
            dsimp only [u_max, L]; rw [hgM, hgm, ← neg_div, ← Real.log_inv, inv_div],
          rhoDepth_neg]; ring
    · have hW0_ij : W0 i j = 0 := by
        dsimp only [W0, Matrix.of_apply]
        simp only [show ¬(i = imax ∧ j = imin) from fun h => hij (Or.inl h),
          show ¬(i = imin ∧ j = imax) from fun h => hij (Or.inr h), ↓reduceIte, add_zero]
      rw [hW0_ij]; ring
  -- Part 3: scalar equality iff
  have hpart3 : (∀ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ = V →
        frobInnerN V (balancedMetricOp m Q g V) = frobInnerN V (tsallisHessOp m Q g V)) ↔
      ∃ c : ℝ, 0 < c ∧ P = c • 1 := by
    constructor
    · intro heq
      have hg_const : ∀ i j : Fin n, g i = g j := by
        intro i j
        by_contra hne
        set Wij : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
          (if a = i ∧ b = j then (1 : ℝ) else 0) + (if a = j ∧ b = i then (1 : ℝ) else 0)
        have hWij_sym : Wijᵀ = Wij := by
          ext a b; simp only [Matrix.transpose_apply, Wij, Matrix.of_apply]
          have h1 : (b = i ∧ a = j) ↔ (a = j ∧ b = i) := and_comm
          have h2 : (b = j ∧ a = i) ↔ (a = i ∧ b = j) := and_comm
          simp only [h1, h2, add_comm]
        set V := Q * Wij * Qᵀ
        have hV_sym : Vᵀ = V := by
          dsimp only [V]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            hWij_sym, Matrix.mul_assoc]
        have hWb : Qᵀ * V * Q = Wij := by
          dsimp only [V]
          calc Qᵀ * (Q * Wij * Qᵀ) * Q = (Qᵀ * Q) * Wij * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
            _ = Wij := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
        have hdiff := heq V hV_sym
        unfold balancedMetricOp tsallisHessOp at hdiff
        rw [e19_frob_quad_eigen hQ1 hQ2, e19_frob_quad_eigen hQ1 hQ2, hWb] at hdiff
        have hsub0 : ∑ a : Fin n, ∑ b : Fin n,
            (tsallisDKEntry m (g a ^ L) (g b ^ L) - (deepK22 m (g a) (g b))⁻¹) *
              Wij a b ^ 2 = 0 := by
          have : ∑ a : Fin n, ∑ b : Fin n,
              (tsallisDKEntry m (g a ^ L) (g b ^ L) - (deepK22 m (g a) (g b))⁻¹) *
                Wij a b ^ 2 =
              (∑ a : Fin n, ∑ b : Fin n, tsallisDKEntry m (g a ^ L) (g b ^ L) * Wij a b ^ 2) -
              (∑ a : Fin n, ∑ b : Fin n, (deepK22 m (g a) (g b))⁻¹ * Wij a b ^ 2) := by
            simp only [sub_mul, Finset.sum_sub_distrib]
          linarith
        have hterm_nn : ∀ a b : Fin n,
            0 ≤ (tsallisDKEntry m (g a ^ L) (g b ^ L) - (deepK22 m (g a) (g b))⁻¹) *
              Wij a b ^ 2 := fun a b =>
          mul_nonneg (sub_nonneg.mpr (hmode_g a b).2) (sq_nonneg _)
        have hrow0 : ∑ b : Fin n,
            (tsallisDKEntry m (g i ^ L) (g b ^ L) - (deepK22 m (g i) (g b))⁻¹) *
              Wij i b ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
            Finset.sum_nonneg fun b _ => hterm_nn a b).mp hsub0 i (Finset.mem_univ i)
        have hij0 : (tsallisDKEntry m (g i ^ L) (g j ^ L) - (deepK22 m (g i) (g j))⁻¹) *
            Wij i j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm_nn i b).mp hrow0 j (Finset.mem_univ j)
        have hWij_val : Wij i j = 1 := by
          have hij_ne : i ≠ j := fun h => hne (by rw [h])
          simp [Wij, hij_ne]
        rw [hWij_val, one_pow, mul_one, sub_eq_zero] at hij0
        have hmaster := (deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK hm (hg i) (hg j) hne)
        have hdk_pos := tsallisDKEntry_pos hm (pow_pos (hg i) L) (pow_pos (hg j) L)
        have hρ_lt1 : rhoDepth (L : ℝ) (Real.log (g i ^ L / g j ^ L) / 2) < 1 := by
          by_cases hm1 : m = 1
          · have hL2 : (L : ℝ) = 2 := by dsimp only [L]; rw [hm1]; norm_num
            rw [hL2]
            exact (rhoDepth_bounds_and_hierarchy hmaster.1 (by norm_num : (2 : ℝ) < 3)).2.2.2
          · have hLgt2 : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
            have hbd := rhoDepth_bounds_and_hierarchy hmaster.1 hLgt2
            exact lt_trans hbd.2.2.1 hbd.2.2.2
        have hlt_inv : (deepK22 m (g i) (g j))⁻¹ < tsallisDKEntry m (g i ^ L) (g j ^ L) := by
          rw [deepK22_inv_eq_rhoDepth_mul_tsallisDKEntry hm (hg i) (hg j)]
          nlinarith
        linarith
      refine ⟨g ⟨0, hn⟩ ^ L, pow_pos (hg ⟨0, hn⟩) L, ?_⟩
      change S ^ L = _
      rw [hspec, e19_conj_orth_pow hQ1 hQ2, e19_diag_pow]
      have hdiag : Matrix.diagonal (fun i => g i ^ L) = g ⟨0, hn⟩ ^ L • 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [hg_const i ⟨0, hn⟩]
        · simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
    · rintro ⟨c, hc_pos, hP⟩ V _
      have hdiag_pow : Matrix.diagonal (fun i => g i ^ L) = Matrix.diagonal (fun _ => c) := by
        have h1 : Q * Matrix.diagonal (fun i => g i ^ L) * Qᵀ = c • 1 := by
          rw [← e19_diag_pow, ← e19_conj_orth_pow hQ1 hQ2, ← hspec]; exact hP
        have h2 : Qᵀ * (Q * Matrix.diagonal (fun i => g i ^ L) * Qᵀ) * Q =
            Qᵀ * (c • 1) * Q := congrArg (fun M => Qᵀ * M * Q) h1
        rw [show Qᵀ * (Q * Matrix.diagonal (fun i => g i ^ L) * Qᵀ) * Q =
              (Qᵀ * Q) * Matrix.diagonal (fun i => g i ^ L) * (Qᵀ * Q) by simp only [Matrix.mul_assoc],
            hQ2, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2] at h2
        rw [h2]; ext i j; by_cases hij : i = j <;> simp [hij]
      have hg_eq : ∀ i j : Fin n, g i = g j := fun i j => by
        have hi : g i ^ L = c := by simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hdiag_pow
        have hj : g j ^ L = c := by simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hdiag_pow
        exact (pow_left_inj₀ (le_of_lt (hg i)) (le_of_lt (hg j)) (by omega : L ≠ 0)).mp (hi.trans hj.symm)
      unfold balancedMetricOp tsallisHessOp
      rw [e19_frob_quad_eigen hQ1 hQ2, e19_frob_quad_eigen hQ1 hQ2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [deepK22_inv_eq_rhoDepth_mul_tsallisDKEntry hm (hg i) (hg j),
        hg_eq i j, div_self (ne_of_gt (pow_pos (hg j) L)), Real.log_one, zero_div,
        rhoDepth_zero, one_mul]
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 3. All-Dimension `Sym(n)` (`c > 0`) `L = 2` Scalar-Imbalance Matrix Arcsinh Loewner Order -/

/-- Spectral `Q_c` Daleckii-Krein mode (equals `qPot'' c a` on the diagonal `a = b`). -/
noncomputable def qPotDKEntry (c a b : ℝ) : ℝ :=
  if a = b then qPot'' c a else dkRatio c a b

lemma qPotDKEntry_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) : 0 < qPotDKEntry c a b := by
  unfold qPotDKEntry
  by_cases hab : a = b
  · simp only [if_pos hab, qPot'', arcsinhScalar'']
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg a, sq_pos_of_pos hc]))
  · simp only [if_neg hab, dkRatio]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (qPot'_strictMono hc hlt)) (sub_neg.mpr hlt)
    · exact div_pos (sub_pos.mpr (qPot'_strictMono hc hgt)) (sub_pos.mpr hgt)

/-- Mode-by-mode `L = 2` arcsinh softening identity:
`2 / (s_c(a) + s_c(b)) ≤ qPotDKEntry c a b` with strict inequality whenever `a ≠ b`. -/
lemma arcsinh_mode_le_qPotDKEntry {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    2 / (arcsinhScale c a + arcsinhScale c b) ≤ qPotDKEntry c a b ∧
    (a ≠ b → 2 / (arcsinhScale c a + arcsinhScale c b) < qPotDKEntry c a b) := by
  by_cases hab : a = b
  · subst hab
    refine ⟨le_of_eq ?_, fun h => (h rfl).elim⟩
    rw [qPotDKEntry, if_pos rfl]
    have hpos : 0 < arcsinhScale c a := arcsinhScale_pos hc a
    unfold qPot'' arcsinhScalar'' arcsinhScale
    rw [show Real.sqrt (4 * a ^ 2 + c ^ 2) + Real.sqrt (4 * a ^ 2 + c ^ 2) =
        2 * Real.sqrt (4 * a ^ 2 + c ^ 2) by ring]
    field_simp [ne_of_gt hpos]
  · have hstrict := (arcsinhG_rot_strictly_softer_than_dk hc hab).2
    rw [arcsinhG_diag_eq hc a b] at hstrict
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hstrict
    rw [qPotDKEntry, if_neg hab]
    exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

/-- Matrix arcsinh metric operator `g_c^{mat} = (K_c^{mat})⁻¹` in eigenbasis `Q` of `P ∈ Sym(n)`. -/
noncomputable def arcsinhMetricOp {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => (2 / (arcsinhScale c (d i) + arcsinhScale c (d j))) * (Qᵀ * V * Q) i j) * Qᵀ

/-- Spectral `Q_c` Hessian operator `H_c^{spec}` in eigenbasis `Q` of `P ∈ Sym(n)`. -/
noncomputable def qPotHessOp {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => qPotDKEntry c (d i) (d j) * (Qᵀ * V * Q) i j) * Qᵀ

/-- **Universal `Sym(n)` (`n ≥ 1`, `c > 0`) `L = 2` Scalar-Imbalance Matrix Arcsinh Loewner Theorem**:
Works on **all** of `Sym(n)` (including `P = 0` and indefinite matrices!):
1. Exact two-sided operator invertibility between `arcsinhFormN M` (`M = √(4 P² + c² I_n)`) and `arcsinhMetricOp`;
2. Global Loewner softening `⟨V, g_c^{mat} V⟩ ≤ ⟨V, ∇² Q_c V⟩` for every `V`;
3. Sharp equality characterization: `(∀ V, Vᵀ = V → g_c^{mat}(V) = ∇² Q_c(V)) ↔ ∃ a : ℝ, P = a • 1`. -/
theorem arcsinh_symn_loewner_and_scalar_iff {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {P M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hPspec : P = Q * Matrix.diagonal d * Qᵀ)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ) :
    (∀ V : Matrix (Fin n) (Fin n) ℝ,
      frobInnerN V (arcsinhMetricOp c Q d V) ≤ frobInnerN V (qPotHessOp c Q d V) ∧
      (2⁻¹ : ℝ) • (M * arcsinhMetricOp c Q d V + arcsinhMetricOp c Q d V * M) = V) ∧
    ((∀ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ = V →
        frobInnerN V (arcsinhMetricOp c Q d V) = frobInnerN V (qPotHessOp c Q d V)) ↔
      ∃ a : ℝ, P = a • 1) := by
  constructor
  · intro V
    constructor
    · unfold arcsinhMetricOp qPotHessOp
      rw [e19_frob_quad_eigen hQ1 hQ2, e19_frob_quad_eigen hQ1 hQ2]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (arcsinh_mode_le_qPotDKEntry hc (d i) (d j)).1 (sq_nonneg _)
    · set A := Matrix.of (fun i j =>
        (2 / (arcsinhScale c (d i) + arcsinhScale c (d j))) * (Qᵀ * V * Q) i j)
      have hmid : (2⁻¹ : ℝ) • (Matrix.diagonal (fun i => arcsinhScale c (d i)) * A +
          A * Matrix.diagonal (fun i => arcsinhScale c (d i))) = Qᵀ * V * Q := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_mul,
          Matrix.mul_diagonal, A, Matrix.of_apply]
        have hs_ne : arcsinhScale c (d i) + arcsinhScale c (d j) ≠ 0 :=
          ne_of_gt (add_pos (arcsinhScale_pos hc (d i)) (arcsinhScale_pos hc (d j)))
        field_simp [hs_ne]
      change (2⁻¹ : ℝ) • (M * (Q * A * Qᵀ) + Q * A * Qᵀ * M) = V
      rw [hMspec]
      calc (2⁻¹ : ℝ) • (Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ * (Q * A * Qᵀ) +
              Q * A * Qᵀ * (Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ))
          = Q * ((2⁻¹ : ℝ) • (Matrix.diagonal (fun i => arcsinhScale c (d i)) * A +
              A * Matrix.diagonal (fun i => arcsinhScale c (d i)))) * Qᵀ := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
                congr 1
                rw [Matrix.mul_add, Matrix.add_mul]
                congr 1
                · calc Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ * (Q * A * Qᵀ)
                      = Q * (Matrix.diagonal (fun i => arcsinhScale c (d i)) * (Qᵀ * Q) * A) * Qᵀ := by
                          simp only [Matrix.mul_assoc]
                    _ = Q * (Matrix.diagonal (fun i => arcsinhScale c (d i)) * A) * Qᵀ := by
                          rw [hQ2, Matrix.mul_one]
                · calc Q * A * Qᵀ * (Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ)
                      = Q * (A * (Qᵀ * Q) * Matrix.diagonal (fun i => arcsinhScale c (d i))) * Qᵀ := by
                          simp only [Matrix.mul_assoc]
                    _ = Q * (A * Matrix.diagonal (fun i => arcsinhScale c (d i))) * Qᵀ := by
                          rw [hQ2, Matrix.mul_one]
        _ = Q * (Qᵀ * V * Q) * Qᵀ := by rw [hmid]
        _ = V := by
              calc Q * (Qᵀ * V * Q) * Qᵀ = (Q * Qᵀ) * V * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
                _ = V := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
  · constructor
    · intro heq
      have hd_const : ∀ i j : Fin n, d i = d j := by
        intro i j
        by_contra hne
        set Wij : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
          (if a = i ∧ b = j then (1 : ℝ) else 0) + (if a = j ∧ b = i then (1 : ℝ) else 0)
        have hWij_sym : Wijᵀ = Wij := by
          ext a b; simp only [Matrix.transpose_apply, Wij, Matrix.of_apply]
          have h1 : (b = i ∧ a = j) ↔ (a = j ∧ b = i) := and_comm
          have h2 : (b = j ∧ a = i) ↔ (a = i ∧ b = j) := and_comm
          simp only [h1, h2, add_comm]
        set V := Q * Wij * Qᵀ
        have hV_sym : Vᵀ = V := by
          dsimp only [V]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            hWij_sym, Matrix.mul_assoc]
        have hWb : Qᵀ * V * Q = Wij := by
          dsimp only [V]
          calc Qᵀ * (Q * Wij * Qᵀ) * Q = (Qᵀ * Q) * Wij * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
            _ = Wij := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
        have hdiff := heq V hV_sym
        unfold arcsinhMetricOp qPotHessOp at hdiff
        rw [e19_frob_quad_eigen hQ1 hQ2, e19_frob_quad_eigen hQ1 hQ2, hWb] at hdiff
        have hsub0 : ∑ a : Fin n, ∑ b : Fin n,
            (qPotDKEntry c (d a) (d b) - 2 / (arcsinhScale c (d a) + arcsinhScale c (d b))) *
              Wij a b ^ 2 = 0 := by
          have : ∑ a : Fin n, ∑ b : Fin n,
              (qPotDKEntry c (d a) (d b) - 2 / (arcsinhScale c (d a) + arcsinhScale c (d b))) *
                Wij a b ^ 2 =
              (∑ a : Fin n, ∑ b : Fin n, qPotDKEntry c (d a) (d b) * Wij a b ^ 2) -
              (∑ a : Fin n, ∑ b : Fin n,
                (2 / (arcsinhScale c (d a) + arcsinhScale c (d b))) * Wij a b ^ 2) := by
            simp only [sub_mul, Finset.sum_sub_distrib]
          linarith
        have hnn : ∀ a b : Fin n,
            0 ≤ (qPotDKEntry c (d a) (d b) - 2 / (arcsinhScale c (d a) + arcsinhScale c (d b))) *
              Wij a b ^ 2 := fun a b =>
          mul_nonneg (sub_nonneg.mpr (arcsinh_mode_le_qPotDKEntry hc (d a) (d b)).1) (sq_nonneg _)
        have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => hnn a b).mp hsub0 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn i b).mp hrow0 j (Finset.mem_univ j)
        have hWij_val : Wij i j = 1 := by
          have hij_ne : i ≠ j := fun h => hne (by rw [h])
          simp [Wij, hij_ne]
        rw [hWij_val, one_pow, mul_one, sub_eq_zero] at hij0
        linarith [(arcsinh_mode_le_qPotDKEntry hc (d i) (d j)).2 hne]
      refine ⟨d ⟨0, hn⟩, ?_⟩
      rw [hPspec]
      have hdiag : Matrix.diagonal d = d ⟨0, hn⟩ • 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [hd_const i ⟨0, hn⟩]
        · simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
    · rintro ⟨a, hP⟩ V _
      have hdiag : Matrix.diagonal d = Matrix.diagonal (fun _ => a) := by
        have h1 : Qᵀ * (Q * Matrix.diagonal d * Qᵀ) * Q = Qᵀ * (a • 1) * Q :=
          congrArg (fun M => Qᵀ * M * Q) (hPspec.symm.trans hP)
        rw [show Qᵀ * (Q * Matrix.diagonal d * Qᵀ) * Q =
              (Qᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) by simp only [Matrix.mul_assoc],
            hQ2, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2] at h1
        rw [h1]; ext i j; by_cases hij : i = j <;> simp [hij]
      have hd_eq : ∀ i j : Fin n, d i = d j := fun i j => by
        have hi : d i = a := by simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hdiag
        have hj : d j = a := by simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hdiag
        exact hi.trans hj.symm
      unfold arcsinhMetricOp qPotHessOp
      rw [e19_frob_quad_eigen hQ1 hQ2, e19_frob_quad_eigen hQ1 hQ2]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hd_eq i j, qPotDKEntry, if_pos rfl]
      unfold qPot'' arcsinhScalar'' arcsinhScale
      have hpos : 0 < Real.sqrt (4 * d j ^ 2 + c ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (d j), sq_pos_of_pos hc])
      rw [show Real.sqrt (4 * d j ^ 2 + c ^ 2) + Real.sqrt (4 * d j ^ 2 + c ^ 2) =
          2 * Real.sqrt (4 * d j ^ 2 + c ^ 2) by ring]
      field_simp [ne_of_gt hpos]

/-! ### 4. Exact `2×2` Eigenvector-Alignment Dynamical Speedup & `κ = 64` Witness -/

/-- Standard `2×2` rotation matrix `R(θ)`. -/
noncomputable def rot2Mat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Instantaneous eigenvector-rotation tangent identity:
`d/dθ (R(θ) diag(a, b) R(θ)ᵀ)|_{θ = 0} = √2 (a - b) E₂`. -/
theorem hasDerivAt_rot_diag_zero (a b : ℝ) :
    let E2 : Matrix (Fin 2) (Fin 2) ℝ := sym2Mat (WithLp.toLp 2 ![0, 0, 1])
    ∀ i j : Fin 2,
      HasDerivAt (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) i j)
        ((Real.sqrt 2 * (a - b)) * E2 i j) 0 := by
  intro E2 i j
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases i <;> fin_cases j <;> dsimp only
  · have heq : (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 0 0) =
        fun θ => a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 := by
      ext θ; simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    change HasDerivAt (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 0 0)
      ((Real.sqrt 2 * (a - b)) * E2 0 0) 0
    rw [heq]
    have hd := (((Real.hasDerivAt_cos 0).pow 2).const_mul a).add
      (((Real.hasDerivAt_sin 0).pow 2).const_mul b)
    refine hd.congr_deriv ?_
    simp [E2, sym2Mat, Real.sin_zero, Real.cos_zero]
  · have heq : (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 0 1) =
        fun θ => (a - b) * (Real.sin θ * Real.cos θ) := by
      ext θ; simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    change HasDerivAt (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 0 1)
      ((Real.sqrt 2 * (a - b)) * E2 0 1) 0
    rw [heq]
    have hd := ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul (a - b)
    refine hd.congr_deriv ?_
    simp only [E2, sym2Mat, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_zero, Real.cos_zero]
    rw [show (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 from rfl]
    field_simp [hs0]; ring
  · have heq : (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 1 0) =
        fun θ => (a - b) * (Real.sin θ * Real.cos θ) := by
      ext θ; simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    change HasDerivAt (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 1 0)
      ((Real.sqrt 2 * (a - b)) * E2 1 0) 0
    rw [heq]
    have hd := ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul (a - b)
    refine hd.congr_deriv ?_
    simp only [E2, sym2Mat, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_zero, Real.cos_zero]
    rw [show (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 from rfl]
    field_simp [hs0]; ring
  · have heq : (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 1 1) =
        fun θ => a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2 := by
      ext θ; simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    change HasDerivAt (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) 1 1)
      ((Real.sqrt 2 * (a - b)) * E2 1 1) 0
    rw [heq]
    have hd := (((Real.hasDerivAt_sin 0).pow 2).const_mul a).add
      (((Real.hasDerivAt_cos 0).pow 2).const_mul b)
    refine hd.congr_deriv ?_
    simp [E2, sym2Mat, Real.sin_zero, Real.cos_zero]

/-- **Exact Eigenvector-Alignment Speedup Law (All Depths `L ≥ 2`)**:
Under a pure rotational costate `U = α E₂` (`α ≠ 0`) at `P = diag(a, b)` (`a > b > 0`), the
instantaneous eigenvector angular velocity ratio satisfies
`θ̇_mat / θ̇_spec = (ρ_L(log(a / b) / 2))⁻¹ > 1`! -/
theorem eigenvector_alignment_speedup_exact {m : ℕ} (hm : 1 ≤ m) {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b < a) (hα : α ≠ 0) :
    let L := m + 1
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    let u : ℝ := Real.log (a / b) / 2
    let θdot_mat : ℝ := (α / (Real.sqrt 2 * (a - b))) * (deepBalancedG m y 2 2)⁻¹
    let θdot_spec : ℝ := (α / (Real.sqrt 2 * (a - b))) * (tsallisDK m a b)⁻¹
    θdot_mat / θdot_spec = (rhoDepth (L : ℝ) u)⁻¹ ∧ 1 < (rhoDepth (L : ℝ) u)⁻¹ := by
  intro L y u θdot_mat θdot_spec
  set g := a ^ ((1 : ℝ) / (L : ℝ))
  set h := b ^ ((1 : ℝ) / (L : ℝ))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hg_pos : 0 < g := Real.rpow_pos_of_pos ha _
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hb _
  have hgL : g ^ L = a := by
    dsimp only [g]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha),
      one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
  have hhL : h ^ L = b := by
    dsimp only [h]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb),
      one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
  have hne : g ≠ h := fun heq => (ne_of_gt hba) (by rw [← hgL, ← hhL, heq])
  rcases deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK hm hg_pos hh_pos hne with ⟨hu_ne, heq⟩
  rw [hgL, hhL] at hu_ne heq
  have hdk_pos : 0 < tsallisDK m a b := by
    have h1 := tsallisDKEntry_pos hm ha hb
    simpa [tsallisDKEntry, ne_of_gt hba] using h1
  have hρ_pos : 0 < rhoDepth (L : ℝ) u := rhoDepth_pos _ _
  have hρ_lt1 : rhoDepth (L : ℝ) u < 1 := by
    by_cases hm1 : m = 1
    · have hL2 : (L : ℝ) = 2 := by dsimp only [L]; rw [hm1]; norm_num
      rw [hL2]
      exact (rhoDepth_bounds_and_hierarchy hu_ne (by norm_num : (2 : ℝ) < 3)).2.2.2
    · have hLgt2 : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
      have hbd := rhoDepth_bounds_and_hierarchy hu_ne hLgt2
      exact lt_trans hbd.2.2.1 hbd.2.2.2
  have hc_ne : α / (Real.sqrt 2 * (a - b)) ≠ 0 :=
    div_ne_zero hα (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (ne_of_gt (sub_pos.mpr hba)))
  refine ⟨?_, one_lt_inv₀ hρ_pos |>.mpr hρ_lt1⟩
  dsimp only [θdot_mat, θdot_spec]
  rw [heq]
  field_simp [hc_ne, ne_of_gt hρ_pos, ne_of_gt hdk_pos]
  dsimp only [L, u]
  exact div_self (mul_ne_zero (ne_of_gt (sub_pos.mpr hba)) (ne_of_gt hρ_pos))

/-- **Concrete `κ = 64` (`a = 64, b = 1`, `u = 3 log 2`) Rotational Speedup Witness**:
`L = 2 → 65 log 2 / 21`, `L = 3 → 13/4`, `L = 4 → 65/16`, `L = 6 → 325/64`,
`L = ∞ → 1365 / (256 log 2)` — strictly increasing with depth! -/
theorem speedup_witness_kappa_64 :
    let u := 3 * Real.log 2
    (rhoDepth 2 u)⁻¹ = 65 * Real.log 2 / 21 ∧
    (rhoDepth 3 u)⁻¹ = 13 / 4 ∧
    (rhoDepth 4 u)⁻¹ = 65 / 16 ∧
    (rhoDepth 6 u)⁻¹ = 325 / 64 ∧
    (rhoInf u)⁻¹ = 1365 / (256 * Real.log 2) ∧
    1 < (rhoDepth 2 u)⁻¹ ∧ (rhoDepth 2 u)⁻¹ < (rhoDepth 3 u)⁻¹ ∧
    (rhoDepth 3 u)⁻¹ < (rhoDepth 4 u)⁻¹ ∧ (rhoDepth 4 u)⁻¹ < (rhoDepth 6 u)⁻¹ ∧
    (rhoDepth 6 u)⁻¹ < (rhoInf u)⁻¹ := by
  intro u
  rcases conjugate_depth_3_6_witness_64_1 with
    ⟨h2, _, h3, h4, _, h6, hinf, _, hpos, hi6, h64, h43, h32, h21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2, inv_div]
  · rw [h3]; norm_num
  · rw [h4]; norm_num
  · rw [h6]; norm_num
  · rw [hinf, inv_div]
  · exact one_lt_inv₀ (by linarith [rhoDepth_pos 2 u]) |>.mpr h21
  · exact (inv_lt_inv₀ (rhoDepth_pos 2 u) (rhoDepth_pos 3 u)).mpr h32
  · exact (inv_lt_inv₀ (rhoDepth_pos 3 u) (rhoDepth_pos 4 u)).mpr h43
  · exact (inv_lt_inv₀ (rhoDepth_pos 4 u) (rhoDepth_pos 6 u)).mpr h64
  · exact (inv_lt_inv₀ (rhoDepth_pos 6 u) (rhoInf_pos u)).mpr hi6

end TheoryLab.NNSubRiemannian
