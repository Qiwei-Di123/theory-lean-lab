import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# M46 (`M-12` | NEW Level-2 Frontier: Causal Inference, Structural Equations, Instrumental Variables & Invariant Prediction)

Formalizes the core mathematical laws of causal identification, confounding bias, instrumental
variables / 2SLS, and Arjovsky–Bottou–Gulrajani–Lopez-Paz (2019) Invariant Risk Minimization
(bridging `D39`/`D43` spurious shortcuts):

1. **Discrete SCM Back-Door, Front-Door & Simpson's Paradox (`discrete_scm_backdoor_frontdoor_and_simpson`)**:
   - Proves exact Pearl back-door adjustment `P(Y | do(X = x)) = ∑_z P(Z = z) P(Y | X = x, Z = z)`
     from structural factorization `p(z, x, y) = p_Z(z) p_X(x | z) p_Y(y | x, z)`, exact
     interventional normalization, unconfoundedness sufficiency (`X ⊥ Z ⇒ naive diff = ACE`), and
     that Simpson's paradox sign reversal necessarily requires `X` and `Z` to be dependent.
   - Proves exact Pearl front-door identification
     `P(Y | do(X = x)) = ∑_m P(M = m | X = x) ∑_{x'} P(Y | M = m, X = x') P(X = x')`,
     eliminating the unobserved confounder `U` completely.

2. **Linear SEM OLS Bias, Wald/IV Recovery, Weak-IV Blowup & Matrix 2SLS (`linear_sem_ols_bias_iv_and_2sls`)**:
   - Exact OLS confounding bias `E[XY] / E[X²] = β + γ E[XU] / E[X²]` (unbiased iff `γ = 0 ∨ E[XU] = 0`).
   - Exact Wald/IV formula `E[ZY] / E[ZX] = β + γ E[ZU] / (π E[Z²])`: exact recovery under exclusion
     `E[ZU] = 0`, weak-instrument `1 / π` amplification of exclusion violations, and exact
     variance-efficiency ratio `Var_OLS / Var_IV = R²_{X~Z} = π² VarZ / VarX ≤ 1`.
   - Arbitrary-dimension just-identified matrix IV `(Zᵀ X)⁻¹ Zᵀ Y = β` and overidentified 2SLS
     `(Xᵀ P_Z X)⁻¹ Xᵀ P_Z Y = β + (Xᵀ P_Z X)⁻¹ Xᵀ P_Z e` (exact recovery when `Zᵀ e = 0`).

3. **Exact 3-Environment IRM Causal Recovery (Arjovsky et al. 2019 Theorem 9, `irm_environment_invariance_and_causal_recovery`)**:
   - On `Y = β x_c + ε`, `x_s = α_e Y + η_e` (`β ≠ 0, v_c, σ_ε, σ_η > 0`):
     - Environment-specific Bayes predictor uses `w_s_opt ≠ 0` and strictly beats causal `(β, 0)` ID;
     - Pooled ERM over any mixture with `∑ p_e α_e ≠ 0` strictly improves on `(β, 0)` via `w_s ≠ 0`;
     - Causal `(β, 0)` achieves constant risk `σ_ε` across ALL `α : ℝ`, whereas any `w_s ≠ 0` has
       unbounded worst-case OOD risk as `|α| → ∞`;
     - Across ANY 3 distinct environments `α₀, α₁, α₂`, **`(0, 0)` and `(β, 0)` are the EXACT ONLY**
       IRM scale-invariant predictors (`∀ e, ∂_s R_e(s w)|_{s=1} = 0`)!

4. **Concrete Quantitative Witnesses (`causal_scm_iv_irm_m46_witness`)**:
   - Exact Simpson's paradox (`ACE = +1/5` vs. naive `-1/25`), front-door recovery, IV (`2`) vs.
     OLS (`7/2`) vs. exclusion violation (`11/4`) & `R² = 1/2`, and 3-env IRM (`α = 0, 1, -1`) vs.
     env-1 ERM (`1/2 < 1` ID, `13/2 > 1` OOD at `α = 5`).
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Discrete SCM Back-Door, Front-Door & Simpson's Paradox -/

/-- Weighted finite expectation `E_p[f] = ∑ ω, p ω * f ω`. -/
def wExp {Ω : Type*} [Fintype Ω] (p f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, p ω * f ω

/-- **M46 Theorem 1 (Discrete SCM Back-Door, Front-Door & Simpson's Paradox)**:
1. Back-door SCM `p(z, x, y) = pZ z * pX x z * pY y x z`: exact observational recovery of
   `pDoBackdoor x y = ∑ z, pZ z * pY y x z`, normalization `∑ y, pDoBackdoor x y = 1`,
   unconfoundedness sufficiency (`X ⊥ Z ⇒ naive diff = ACE`), and necessary dependence for
   Simpson's paradox sign reversal (`(∀ z, μ true z > μ false z) ∧ naive < 0 ⇒ X ⊄ Z`).
2. Front-door SCM `p(u, x, m, y) = pU u * pX x u * pM m x * pY y m u`: exact observational recovery
   of `pDoFrontdoor x y = ∑ u, pU u * ∑ m, pM m x * pY y m u` eliminating unobserved `U`! -/
theorem discrete_scm_backdoor_frontdoor_and_simpson :
    (∀ {Z X Y : Type*} [Fintype Z] [Fintype X] [Fintype Y]
      (pZ : Z → ℝ) (pX : X → Z → ℝ) (pY : Y → X → Z → ℝ),
      (∑ z : Z, pZ z = 1) →
      (∀ z : Z, ∑ x : X, pX x z = 1) →
      (∀ x : X, ∀ z : Z, ∑ y : Y, pY y x z = 1) →
      (∀ z : Z, 0 < pZ z) →
      (∀ x : X, ∀ z : Z, 0 < pX x z) →
      let p : Z → X → Y → ℝ := fun z x y => pZ z * pX x z * pY y x z
      let pDo : X → Y → ℝ := fun x y => ∑ z : Z, pZ z * pY y x z
      (∀ x : X, ∑ y : Y, pDo x y = 1) ∧
      (∀ x : X, ∀ y : Y,
        ∑ z : Z, (∑ x' : X, ∑ y' : Y, p z x' y') * (p z x y / ∑ y' : Y, p z x y') = pDo x y)) ∧
    (∀ {Z Y : Type*} [Fintype Z] [Fintype Y] [Nonempty Z]
      (pZ : Z → ℝ) (pX : Bool → Z → ℝ) (pY : Y → Bool → Z → ℝ) (r : Y → ℝ),
      (∑ z : Z, pZ z = 1) →
      (∀ x : Bool, ∀ z : Z, ∑ y : Y, pY y x z = 1) →
      (∀ z : Z, 0 < pZ z) →
      (∀ x : Bool, ∀ z : Z, 0 < pX x z) →
      let p : Z → Bool → Y → ℝ := fun z x y => pZ z * pX x z * pY y x z
      let μ : Bool → Z → ℝ := fun x z => ∑ y : Y, pY y x z * r y
      let ace : ℝ := ∑ z : Z, pZ z * (μ true z - μ false z)
      let eCond : Bool → ℝ := fun x =>
        (∑ z : Z, ∑ y : Y, p z x y * r y) / (∑ z : Z, ∑ y : Y, p z x y)
      ((∀ x : Bool, ∀ z₁ z₂ : Z, pX x z₁ = pX x z₂) → eCond true - eCond false = ace) ∧
      ((∀ z : Z, μ false z < μ true z) → eCond true < eCond false →
        ¬ (∀ x : Bool, ∀ z₁ z₂ : Z, pX x z₁ = pX x z₂))) ∧
    (∀ {U X M Y : Type*} [Fintype U] [Fintype X] [Fintype M] [Fintype Y]
      (pU : U → ℝ) (pX : X → U → ℝ) (pM : M → X → ℝ) (pY : Y → M → U → ℝ),
      (∀ u : U, ∑ x : X, pX x u = 1) →
      (∀ x : X, ∑ m : M, pM m x = 1) →
      (∀ m : M, ∀ u : U, ∑ y : Y, pY y m u = 1) →
      (∀ x : X, 0 < ∑ u : U, pU u * pX x u) →
      (∀ m : M, ∀ x : X, 0 < pM m x) →
      let p : U → X → M → Y → ℝ := fun u x m y => pU u * pX x u * pM m x * pY y m u
      let pX_m : X → ℝ := fun x => ∑ u : U, ∑ m : M, ∑ y : Y, p u x m y
      let pM_g_X : M → X → ℝ := fun m x => (∑ u : U, ∑ y : Y, p u x m y) / pX_m x
      let pY_g_MX : Y → M → X → ℝ := fun y m x =>
        (∑ u : U, p u x m y) / (∑ u : U, ∑ y' : Y, p u x m y')
      let pDoFD : X → Y → ℝ := fun x y => ∑ u : U, pU u * ∑ m : M, pM m x * pY y m u
      ∀ x : X, ∀ y : Y,
        ∑ m : M, pM_g_X m x * ∑ x' : X, pY_g_MX y m x' * pX_m x' = pDoFD x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z X Y _ _ _ pZ pX pY hZsum hXsum hYsum hZpos hXpos p pDo
    constructor
    · intro x
      dsimp only [pDo]
      rw [Finset.sum_comm]
      have h1 : ∀ z : Z, ∑ y : Y, pZ z * pY y x z = pZ z := fun z => by
        rw [← Finset.mul_sum, hYsum x z, mul_one]
      simp_rw [h1]
      exact hZsum
    · intro x y
      dsimp only [p, pDo]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmarg_z : ∑ x' : X, ∑ y' : Y, pZ z * pX x' z * pY y' x' z = pZ z := by
        have : ∀ x' : X, ∑ y' : Y, pZ z * pX x' z * pY y' x' z = pZ z * pX x' z := fun x' => by
          rw [← Finset.mul_sum, hYsum x' z, mul_one]
        simp_rw [this, ← Finset.mul_sum, hXsum z, mul_one]
      have hmarg_zx : ∑ y' : Y, pZ z * pX x z * pY y' x z = pZ z * pX x z := by
        rw [← Finset.mul_sum, hYsum x z, mul_one]
      rw [hmarg_z, hmarg_zx]
      field_simp [(hZpos z).ne', (hXpos x z).ne']
  · intro Z Y _ _ hneZ pZ pX pY r hZsum hYsum hZpos hXpos p μ ace eCond
    have hunconf : (∀ x : Bool, ∀ z₁ z₂ : Z, pX x z₁ = pX x z₂) →
        eCond true - eCond false = ace := by
      intro hind
      rcases hneZ with ⟨z₀⟩
      have heval : ∀ x : Bool, eCond x = ∑ z : Z, pZ z * μ x z := by
        intro x
        dsimp only [eCond, p, μ]
        have hden : ∑ z : Z, ∑ y : Y, pZ z * pX x z * pY y x z = pX x z₀ := by
          have : ∀ z : Z, ∑ y : Y, pZ z * pX x z * pY y x z = pZ z * pX x z₀ := fun z => by
            rw [← Finset.mul_sum, hYsum x z, mul_one, hind x z z₀]
          simp_rw [this, ← Finset.sum_mul, hZsum, one_mul]
        have hnum : ∑ z : Z, ∑ y : Y, pZ z * pX x z * pY y x z * r y =
            pX x z₀ * ∑ z : Z, pZ z * ∑ y : Y, pY y x z * r y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [hind x z z₀]; ring
        rw [hnum, hden, mul_div_cancel_left₀ _ (hXpos x z₀).ne']
      rw [heval true, heval false]
      dsimp only [ace]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    refine ⟨hunconf, ?_⟩
    intro hpos hrev hind
    have heq := hunconf hind
    have hace_pos : 0 < ace := by
      rcases hneZ with ⟨z₀⟩
      dsimp only [ace]
      refine Finset.sum_pos (fun z _ => mul_pos (hZpos z) (by linarith [hpos z]))
        ⟨z₀, Finset.mem_univ z₀⟩
    linarith
  · intro U X M Y _ _ _ _ pU pX pM pY hXsum hMsum hYsum hXpos hMpos p pX_m pM_g_X pY_g_MX pDoFD x y
    have hpX_eq : ∀ x' : X, pX_m x' = ∑ u : U, pU u * pX x' u := by
      intro x'
      dsimp only [pX_m, p]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ m : M, ∑ y' : Y, pU u * pX x' u * pM m x' * pY y' m u =
          pU u * pX x' u * pM m x' := fun m => by
        rw [← Finset.mul_sum, hYsum m u, mul_one]
      simp_rw [h1, ← Finset.mul_sum, hMsum x', mul_one]
    have hpM_eq : ∀ m : M, pM_g_X m x = pM m x := by
      intro m
      dsimp only [pM_g_X, p]
      rw [hpX_eq x]
      have hnum : ∑ u : U, ∑ y' : Y, pU u * pX x u * pM m x * pY y' m u =
          pM m x * ∑ u : U, pU u * pX x u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum, hYsum m u, mul_one]; ring
      rw [hnum, mul_div_cancel_right₀ _ (hXpos x).ne']
    have hinner_eq : ∀ (m : M) (x' : X),
        pY_g_MX y m x' * pX_m x' = ∑ u : U, pU u * pX x' u * pY y m u := by
      intro m x'
      dsimp only [pY_g_MX, p]
      rw [hpX_eq x']
      have hnum : ∑ u : U, pU u * pX x' u * pM m x' * pY y m u =
          pM m x' * ∑ u : U, pU u * pX x' u * pY y m u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hden : ∑ u : U, ∑ y' : Y, pU u * pX x' u * pM m x' * pY y' m u =
          pM m x' * ∑ u : U, pU u * pX x' u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum, hYsum m u, mul_one]; ring
      rw [hnum, hden]
      have hMne : pM m x' ≠ 0 := (hMpos m x').ne'
      have hXne : ∑ u : U, pU u * pX x' u ≠ 0 := (hXpos x').ne'
      field_simp [hMne, hXne]
    simp_rw [hpM_eq, hinner_eq]
    have hsum_x' : ∀ m : M,
        ∑ x' : X, ∑ u : U, pU u * pX x' u * pY y m u = ∑ u : U, pU u * pY y m u := by
      intro m
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have : ∑ x' : X, pU u * pX x' u * pY y m u = (pU u * pY y m u) * ∑ x' : X, pX x' u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => by ring
      rw [this, hXsum u, mul_one]
    simp_rw [hsum_x']
    dsimp only [pDoFD]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun m _ => by ring

/-! ### 2. Linear SEM Confounding Bias, IV / Weak-IV Blowup & Matrix 2SLS -/

/-- **M46 Theorem 2 (Linear SEM Confounding Bias, Wald/IV Recovery, Weak-IV Variance & Matrix 2SLS)**:
1. Exact OLS bias `E[XY] / E[X²] = β + γ E[XU] / E[X²]` (unbiased iff `γ = 0 ∨ E[XU] = 0`);
2. Exact Wald/IV formula `E[ZY] / E[ZX] = β + γ E[ZU] / (π E[Z²])` (exact recovery when `E[ZU] = 0`),
   plus exact variance-inflation ratio `σ² / VarX = (π² VarZ / VarX) * (σ² / (π² VarZ))`;
3. Arbitrary-dimension just-identified matrix IV `(Zᵀ X)⁻¹ Zᵀ Y = β` and overidentified 2SLS
   `(Xᵀ P_Z X)⁻¹ Xᵀ P_Z Y = β + (Xᵀ P_Z X)⁻¹ Xᵀ P_Z e` (exact recovery when `Zᵀ e = 0`). -/
theorem linear_sem_ols_bias_iv_and_2sls :
    (∀ {Ω : Type*} [Fintype Ω] (p X U ε : Ω → ℝ) (β γ : ℝ),
      let Y : Ω → ℝ := fun ω => β * X ω + γ * U ω + ε ω
      wExp p (fun ω => X ω * ε ω) = 0 →
      0 < wExp p (fun ω => X ω * X ω) →
      let β_ols : ℝ := wExp p (fun ω => X ω * Y ω) / wExp p (fun ω => X ω * X ω)
      β_ols = β + γ * (wExp p (fun ω => X ω * U ω) / wExp p (fun ω => X ω * X ω)) ∧
      (β_ols = β ↔ γ = 0 ∨ wExp p (fun ω => X ω * U ω) = 0)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p Z X U ε η : Ω → ℝ) (β γ π : ℝ),
      let Y : Ω → ℝ := fun ω => β * X ω + γ * U ω + ε ω
      (∀ ω : Ω, X ω = π * Z ω + η ω) →
      wExp p (fun ω => Z ω * η ω) = 0 →
      wExp p (fun ω => Z ω * ε ω) = 0 →
      π ≠ 0 →
      0 < wExp p (fun ω => Z ω * Z ω) →
      let β_iv : ℝ := wExp p (fun ω => Z ω * Y ω) / wExp p (fun ω => Z ω * X ω)
      wExp p (fun ω => Z ω * X ω) = π * wExp p (fun ω => Z ω * Z ω) ∧
      β_iv = β + γ * wExp p (fun ω => Z ω * U ω) / (π * wExp p (fun ω => Z ω * Z ω)) ∧
      (wExp p (fun ω => Z ω * U ω) = 0 → β_iv = β)) ∧
    (∀ (σ VarX VarZ π : ℝ), 0 < σ → 0 < VarX → 0 < VarZ → π ≠ 0 → π ^ 2 * VarZ ≤ VarX →
      let R2 : ℝ := π ^ 2 * VarZ / VarX
      0 < R2 ∧ R2 ≤ 1 ∧
      σ ^ 2 / VarX = R2 * (σ ^ 2 / (π ^ 2 * VarZ)) ∧
      σ ^ 2 / VarX ≤ σ ^ 2 / (π ^ 2 * VarZ)) ∧
    (∀ {n d : ℕ} (X Z : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (e : Fin n → ℝ),
      IsUnit (Zᵀ * X) → Zᵀ.mulVec e = 0 →
      (Zᵀ * X)⁻¹.mulVec (Zᵀ.mulVec (X.mulVec β + e)) = β) ∧
    (∀ {n d m : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Z : Matrix (Fin n) (Fin m) ℝ)
      (β : Fin d → ℝ) (e : Fin n → ℝ),
      let PZ : Matrix (Fin n) (Fin n) ℝ := Z * (Zᵀ * Z)⁻¹ * Zᵀ
      IsUnit (Xᵀ * PZ * X) →
      (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β + e))) =
        β + (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec e)) ∧
      (Zᵀ.mulVec e = 0 →
        (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β + e))) = β)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ p X U ε β γ Y hXε hX2 β_ols
    have hXY : wExp p (fun ω => X ω * Y ω) =
        β * wExp p (fun ω => X ω * X ω) + γ * wExp p (fun ω => X ω * U ω) := by
      unfold wExp Y
      have hsp : ∑ ω : Ω, p ω * (X ω * (β * X ω + γ * U ω + ε ω)) =
          β * ∑ ω : Ω, p ω * (X ω * X ω) + γ * ∑ ω : Ω, p ω * (X ω * U ω) +
          ∑ ω : Ω, p ω * (X ω * ε ω) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [hsp, show ∑ ω : Ω, p ω * (X ω * ε ω) = 0 from hXε, add_zero]
    have hbias : β_ols = β + γ * (wExp p (fun ω => X ω * U ω) / wExp p (fun ω => X ω * X ω)) := by
      dsimp only [β_ols]; rw [hXY, add_div, mul_div_cancel_right₀ _ hX2.ne', mul_div_assoc]
    refine ⟨hbias, ?_⟩
    rw [hbias]
    constructor
    · intro h
      have : γ * (wExp p (fun ω => X ω * U ω) / wExp p (fun ω => X ω * X ω)) = 0 := by linarith
      rcases mul_eq_zero.mp this with hγ0 | hd0
      · exact Or.inl hγ0
      · exact Or.inr ((div_eq_zero_iff.mp hd0).resolve_right hX2.ne')
    · rintro (hγ0 | hXU0)
      · rw [hγ0, zero_mul, add_zero]
      · rw [hXU0, zero_div, mul_zero, add_zero]
  · intro Ω _ p Z X U ε η β γ π Y hfs hZη hZε hπ hZ2 β_iv
    have hZX : wExp p (fun ω => Z ω * X ω) = π * wExp p (fun ω => Z ω * Z ω) := by
      unfold wExp
      have hsp : ∑ ω : Ω, p ω * (Z ω * X ω) =
          π * ∑ ω : Ω, p ω * (Z ω * Z ω) + ∑ ω : Ω, p ω * (Z ω * η ω) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by rw [hfs ω]; ring
      rw [hsp, show ∑ ω : Ω, p ω * (Z ω * η ω) = 0 from hZη, add_zero]
    have hZY : wExp p (fun ω => Z ω * Y ω) =
        β * (π * wExp p (fun ω => Z ω * Z ω)) + γ * wExp p (fun ω => Z ω * U ω) := by
      unfold wExp Y
      have hsp : ∑ ω : Ω, p ω * (Z ω * (β * X ω + γ * U ω + ε ω)) =
          β * ∑ ω : Ω, p ω * (Z ω * X ω) + γ * ∑ ω : Ω, p ω * (Z ω * U ω) +
          ∑ ω : Ω, p ω * (Z ω * ε ω) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [hsp, show ∑ ω : Ω, p ω * (Z ω * X ω) = π * wExp p (fun ω => Z ω * Z ω) from hZX,
        show ∑ ω : Ω, p ω * (Z ω * ε ω) = 0 from hZε, add_zero]
      rfl
    have hbias : β_iv = β + γ * wExp p (fun ω => Z ω * U ω) / (π * wExp p (fun ω => Z ω * Z ω)) := by
      dsimp only [β_iv]; rw [hZY, hZX]
      have hne : π * wExp p (fun ω => Z ω * Z ω) ≠ 0 := mul_ne_zero hπ hZ2.ne'
      rw [add_div, mul_div_cancel_right₀ _ hne]
    exact ⟨hZX, hbias, fun hZU => by rw [hbias, hZU, mul_zero, zero_div, add_zero]⟩
  · intro σ VarX VarZ π hσ hVX hVZ hπ hR2_le R2
    have hden_pos : 0 < π ^ 2 * VarZ := mul_pos (sq_pos_of_ne_zero hπ) hVZ
    refine ⟨div_pos hden_pos hVX, (div_le_one hVX).mpr hR2_le, ?_, ?_⟩
    · dsimp only [R2]; field_simp [hVX.ne', hden_pos.ne']
    · exact div_le_div_of_nonneg_left (sq_nonneg σ) hden_pos hR2_le
  · intro n d X Z β e hunit hZe
    have hleft : (Zᵀ * X)⁻¹ * (Zᵀ * X) = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
    rw [Matrix.mulVec_add, hZe, add_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hleft, Matrix.one_mulVec]
  · intro n d m X Z β e PZ hunit
    have hleft : (Xᵀ * PZ * X)⁻¹ * (Xᵀ * PZ * X) = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
    have hmain : (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β + e))) =
        β + (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec e)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
      congr 1
      calc (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β)))
          = ((Xᵀ * PZ * X)⁻¹ * (Xᵀ * PZ * X)).mulVec β := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = β := by rw [hleft, Matrix.one_mulVec]
    refine ⟨hmain, fun hZe => ?_⟩
    rw [hmain]
    have hPe : PZ.mulVec e = 0 := by
      dsimp only [PZ]
      calc (Z * (Zᵀ * Z)⁻¹ * Zᵀ).mulVec e
          = (Z * (Zᵀ * Z)⁻¹).mulVec (Zᵀ.mulVec e) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hZe, Matrix.mulVec_zero]
    rw [hPe, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-! ### 3. Exact 3-Environment IRM Causal Recovery (Arjovsky et al. 2019 Theorem 9) -/

/-- Exact population MSE risk `E_e[(Y - w_c x_c - w_s x_s)²]` under `Y = β x_c + ε`,
`x_s = α Y + η` with independent zero-mean `(x_c, ε, η)` of variances `(v_c, σ_ε, σ_η)`. -/
def irmRisk (β v_c σ_ε σ_η α w_c w_s : ℝ) : ℝ :=
  v_c * (w_c + α * β * w_s - β) ^ 2 + σ_ε * (α * w_s - 1) ^ 2 + σ_η * w_s ^ 2

/-- IRM scale-stationarity condition: `1 ∈ argmin_s R_e(s w)` (first-order `∂_s R_e(s w)|_{s=1} = 0`). -/
def irmScaleStationary (β v_c σ_ε σ_η α w_c w_s : ℝ) : Prop :=
  HasDerivAt (fun s : ℝ => irmRisk β v_c σ_ε σ_η α (s * w_c) (s * w_s)) 0 1

lemma irmScaleStationary_iff (β v_c σ_ε σ_η α w_c w_s : ℝ) :
    irmScaleStationary β v_c σ_ε σ_η α w_c w_s ↔
      v_c * (w_c + α * β * w_s) * (w_c + α * β * w_s - β) +
      σ_ε * (α * w_s) * (α * w_s - 1) + σ_η * w_s ^ 2 = 0 := by
  have hd : HasDerivAt (fun s : ℝ => irmRisk β v_c σ_ε σ_η α (s * w_c) (s * w_s))
      (2 * (v_c * (w_c + α * β * w_s) * (w_c + α * β * w_s - β) +
            σ_ε * (α * w_s) * (α * w_s - 1) + σ_η * w_s ^ 2)) 1 := by
    unfold irmRisk
    have h1 : HasDerivAt (fun s : ℝ => s * w_c + α * β * (s * w_s) - β)
        (w_c + α * β * w_s) 1 := by
      have ha : HasDerivAt (fun s : ℝ => s * w_c) w_c 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const w_c
      have hb : HasDerivAt (fun s : ℝ => α * β * (s * w_s)) (α * β * w_s) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).mul_const w_s).const_mul (α * β)
      exact (ha.add hb).sub_const β
    have h2 : HasDerivAt (fun s : ℝ => α * (s * w_s) - 1) (α * w_s) 1 := by
      have ha : HasDerivAt (fun s : ℝ => α * (s * w_s)) (α * w_s) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).mul_const w_s).const_mul α
      exact ha.sub_const 1
    have h3 : HasDerivAt (fun s : ℝ => s * w_s) w_s 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const w_s
    have htot := ((h1.pow 2).const_mul v_c).add ((h2.pow 2).const_mul σ_ε) |>.add
      ((h3.pow 2).const_mul σ_η)
    convert htot using 1
    ring
  constructor
  · intro h; linarith [h.unique hd]
  · intro h0; unfold irmScaleStationary; rw [h0, mul_zero] at hd; exact hd

/-- **M46 Theorem 3 (Arjovsky et al. 2019 Theorem 9 — Exact 3-Environment IRM Causal Recovery)**:
For `β ≠ 0` and positive variances `v_c, σ_ε, σ_η > 0`:
1. **In-distribution Bayes predictor uses `x_s`**: for any `α ≠ 0`,
   `w_s_opt = α σ_ε / (α² σ_ε + σ_η) ≠ 0`, `w_c_opt = β (1 - α w_s_opt)` attains strictly lower risk
   `σ_ε σ_η / (α² σ_ε + σ_η) < σ_ε = R(β, 0)`;
2. **Pooled ERM strictly relies on `x_s`**: for any mixture weights `p : Fin E → ℝ` with
   `∑ e, p e α_e ≠ 0`, `∃ w_s ≠ 0, ∑ e, p e R_e(β, w_s) < ∑ e, p e R_e(β, 0)`;
3. **Worst-case OOD separation**: `R_α(β, 0) = σ_ε` is constant in `α`, while ANY `w_s ≠ 0` has
   unbounded OOD risk `∀ M, ∃ α, M < R_α(w_c, w_s)`;
4. **Exact 3-environment IRM uniqueness**: for ANY 3 distinct environments `α₀, α₁, α₂`,
   `(∀ k ∈ {0, 1, 2}, irmScaleStationary α_k w_c w_s) ↔ (w_c = 0 ∧ w_s = 0) ∨ (w_c = β ∧ w_s = 0)`! -/
theorem irm_environment_invariance_and_causal_recovery {β v_c σ_ε σ_η : ℝ}
    (hβ : β ≠ 0) (hv : 0 < v_c) (hε : 0 < σ_ε) (hη : 0 < σ_η) :
    (∀ α : ℝ, irmRisk β v_c σ_ε σ_η α β 0 = σ_ε) ∧
    (∀ α : ℝ, α ≠ 0 →
      let w_s_opt : ℝ := α * σ_ε / (α ^ 2 * σ_ε + σ_η)
      let w_c_opt : ℝ := β * (1 - α * w_s_opt)
      w_s_opt ≠ 0 ∧
      irmRisk β v_c σ_ε σ_η α w_c_opt w_s_opt = σ_ε * σ_η / (α ^ 2 * σ_ε + σ_η) ∧
      irmRisk β v_c σ_ε σ_η α w_c_opt w_s_opt < irmRisk β v_c σ_ε σ_η α β 0) ∧
    (∀ {E : ℕ} (p α : Fin E → ℝ),
      (∀ e : Fin E, 0 ≤ p e) → (∑ e : Fin E, p e * α e) ≠ 0 →
      ∃ w_s : ℝ, w_s ≠ 0 ∧
        ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β w_s <
        ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β 0) ∧
    (∀ w_c w_s : ℝ, w_s ≠ 0 → ∀ M : ℝ, ∃ α : ℝ, M < irmRisk β v_c σ_ε σ_η α w_c w_s) ∧
    (∀ α₀ α₁ α₂ w_c w_s : ℝ, α₀ ≠ α₁ → α₀ ≠ α₂ → α₁ ≠ α₂ →
      ((irmScaleStationary β v_c σ_ε σ_η α₀ w_c w_s ∧
        irmScaleStationary β v_c σ_ε σ_η α₁ w_c w_s ∧
        irmScaleStationary β v_c σ_ε σ_η α₂ w_c w_s) ↔
       ((w_c = 0 ∧ w_s = 0) ∨ (w_c = β ∧ w_s = 0)))) := by
  have hcausal : ∀ α : ℝ, irmRisk β v_c σ_ε σ_η α β 0 = σ_ε := fun α => by
    unfold irmRisk; ring
  refine ⟨hcausal, ?_, ?_, ?_, ?_⟩
  · intro α hα w_s_opt w_c_opt
    have hden : 0 < α ^ 2 * σ_ε + σ_η := by positivity
    have hws_ne : w_s_opt ≠ 0 := div_ne_zero (mul_ne_zero hα hε.ne') hden.ne'
    have hrisk : irmRisk β v_c σ_ε σ_η α w_c_opt w_s_opt = σ_ε * σ_η / (α ^ 2 * σ_ε + σ_η) := by
      unfold irmRisk; dsimp only [w_c_opt, w_s_opt]
      field_simp [hden.ne']; ring
    have hlt : σ_ε * σ_η / (α ^ 2 * σ_ε + σ_η) < σ_ε := by
      rw [div_lt_iff₀ hden]
      nlinarith [mul_pos (sq_pos_of_ne_zero hα) (sq_pos_of_ne_zero hε.ne')]
    exact ⟨hws_ne, hrisk, by rw [hrisk, hcausal]; exact hlt⟩
  · intro E p α hp hmean
    set a1 : ℝ := ∑ e : Fin E, p e * α e
    set a2 : ℝ := ∑ e : Fin E, p e * (α e) ^ 2
    have ha2_nn : 0 ≤ a2 := Finset.sum_nonneg fun e _ => mul_nonneg (hp e) (sq_nonneg _)
    have hp_sum_nn : 0 ≤ ∑ e : Fin E, p e := Finset.sum_nonneg fun e _ => hp e
    set A : ℝ := (v_c * β ^ 2 + σ_ε) * a2 + σ_η * ∑ e : Fin E, p e
    have hA_pos : 0 < A := by
      have ha2_pos : 0 < a2 := by
        by_contra hle
        push_neg at hle
        have h0 : a2 = 0 := le_antisymm hle ha2_nn
        have hall : ∀ e : Fin E, p e * α e = 0 := by
          intro e
          have he0 : p e * (α e) ^ 2 = 0 :=
            le_antisymm (by
              have hle' := Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (sq_nonneg (α j)))
                (Finset.mem_univ e)
              linarith) (mul_nonneg (hp e) (sq_nonneg (α e)))
          rcases mul_eq_zero.mp he0 with hpe | hsq
          · rw [hpe, zero_mul]
          · rw [sq_eq_zero_iff.mp hsq, mul_zero]
        exact hmean (Finset.sum_eq_zero fun e _ => hall e)
      have hterm1 : 0 < (v_c * β ^ 2 + σ_ε) * a2 := mul_pos (by positivity) ha2_pos
      have hterm2 : 0 ≤ σ_η * ∑ e : Fin E, p e := mul_nonneg hη.le hp_sum_nn
      linarith
    let w_s : ℝ := σ_ε * a1 / A
    refine ⟨w_s, div_ne_zero (mul_ne_zero hε.ne' hmean) hA_pos.ne', ?_⟩
    have hdiff : ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β w_s -
        ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β 0 =
        A * w_s ^ 2 - 2 * σ_ε * a1 * w_s := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ e : Fin E,
          p e * irmRisk β v_c σ_ε σ_η (α e) β w_s -
          p e * irmRisk β v_c σ_ε σ_η (α e) β 0 =
          ((v_c * β ^ 2 + σ_ε) * (p e * (α e) ^ 2) + σ_η * p e) * w_s ^ 2 -
          2 * σ_ε * (p e * α e) * w_s := fun e => by unfold irmRisk; ring
      calc ∑ e : Fin E, (p e * irmRisk β v_c σ_ε σ_η (α e) β w_s -
                p e * irmRisk β v_c σ_ε σ_η (α e) β 0)
          = ∑ e : Fin E, (((v_c * β ^ 2 + σ_ε) * (p e * (α e) ^ 2) + σ_η * p e) * w_s ^ 2 -
                2 * σ_ε * (p e * α e) * w_s) := Finset.sum_congr rfl fun e _ => hpt e
        _ = (∑ e : Fin E, ((v_c * β ^ 2 + σ_ε) * (p e * (α e) ^ 2) + σ_η * p e)) * w_s ^ 2 -
              2 * σ_ε * (∑ e : Fin E, p e * α e) * w_s := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = A * w_s ^ 2 - 2 * σ_ε * a1 * w_s := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hval : A * w_s ^ 2 - 2 * σ_ε * a1 * w_s = -((σ_ε * a1) ^ 2 / A) := by
      dsimp only [w_s]; field_simp [hA_pos.ne']; ring
    have hneg : -((σ_ε * a1) ^ 2 / A) < 0 :=
      neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero (mul_ne_zero hε.ne' hmean)) hA_pos)
    linarith
  · intro w_c w_s hws M
    set c2 : ℝ := w_s ^ 2 * (v_c * β ^ 2 + σ_ε)
    set c1 : ℝ := 2 * w_s * (v_c * β * (w_c - β) - σ_ε)
    set c0 : ℝ := v_c * (w_c - β) ^ 2 + σ_ε + σ_η * w_s ^ 2
    have hc2_pos : 0 < c2 := mul_pos (sq_pos_of_ne_zero hws) (by positivity)
    have hpoly : ∀ α : ℝ, irmRisk β v_c σ_ε σ_η α w_c w_s = c2 * α ^ 2 + c1 * α + c0 := by
      intro α; unfold irmRisk; dsimp only [c2, c1, c0]; ring
    let α : ℝ := max 1 ((|M| + |c0| + |c1| + 1) / c2)
    refine ⟨α, ?_⟩
    rw [hpoly α]
    have hα_ge1 : 1 ≤ α := le_max_left _ _
    have hα_ge : (|M| + |c0| + |c1| + 1) / c2 ≤ α := le_max_right _ _
    have hmul : |M| + |c0| + |c1| + 1 ≤ c2 * α := by
      have := (div_le_iff₀ hc2_pos).mp hα_ge; linarith
    have hc2_sq : c2 * α ≤ c2 * α ^ 2 := by
      calc c2 * α = (c2 * α) * 1 := by ring
        _ ≤ (c2 * α) * α := mul_le_mul_of_nonneg_left hα_ge1 (mul_nonneg hc2_pos.le (by linarith))
        _ = c2 * α ^ 2 := by ring
    have hc1_lb : -(|c1| * α) ≤ c1 * α := by nlinarith [neg_abs_le c1]
    have hc0_lb : -|c0| ≤ c0 := neg_abs_le c0
    have hM_ub : M ≤ |M| := le_abs_self M
    have hkey : c2 * α ^ 2 - |c1| * α ≥ (c2 * α - |c1|) * α := by nlinarith
    have hpos_m : 0 ≤ c2 * α - |c1| := by linarith [abs_nonneg M, abs_nonneg c0]
    nlinarith
  · intro α₀ α₁ α₂ w_c w_s h01 h02 h12
    simp_rw [irmScaleStationary_iff]
    constructor
    · rintro ⟨e0, e1, e2⟩
      set A : ℝ := w_s ^ 2 * (v_c * β ^ 2 + σ_ε)
      set B : ℝ := w_s * (2 * v_c * β * w_c - v_c * β ^ 2 - σ_ε)
      set C : ℝ := v_c * w_c * (w_c - β) + σ_η * w_s ^ 2
      have hq : ∀ α : ℝ,
          v_c * (w_c + α * β * w_s) * (w_c + α * β * w_s - β) +
          σ_ε * (α * w_s) * (α * w_s - 1) + σ_η * w_s ^ 2 =
          A * α ^ 2 + B * α + C := by intro α; dsimp only [A, B, C]; ring
      rw [hq α₀] at e0; rw [hq α₁] at e1; rw [hq α₂] at e2
      have hs01 : A * (α₁ + α₀) + B = 0 := by
        have : (α₁ - α₀) * (A * (α₁ + α₀) + B) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h01.symm)
      have hs02 : A * (α₂ + α₀) + B = 0 := by
        have : (α₂ - α₀) * (A * (α₂ + α₀) + B) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h02.symm)
      have hA0 : A = 0 := by
        have : (α₁ - α₂) * A = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
      have hws0 : w_s = 0 := by
        have hpos : 0 < v_c * β ^ 2 + σ_ε := by positivity
        have hsq0 : w_s ^ 2 = 0 := (mul_eq_zero.mp hA0).resolve_right hpos.ne'
        exact sq_eq_zero_iff.mp hsq0
      dsimp only [A, B, C] at e0
      rw [hws0] at e0
      have hwc : v_c * w_c * (w_c - β) = 0 := by linarith
      rcases mul_eq_zero.mp hwc with hvw | hcb
      · exact Or.inl ⟨(mul_eq_zero.mp hvw).resolve_left hv.ne', hws0⟩
      · exact Or.inr ⟨by linarith, hws0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by ring, by ring, by ring⟩

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **M46 Concrete Quantitative Witnesses**:
1. **Simpson's Paradox sign reversal** (`Z, X, Y : Bool`): `ACE = +1/5 > 0`, naive observational
   difference **`= -1/25 < 0`**, while back-door adjustment recovers exact `ACE = 1/5`!
2. **Exact Front-Door recovery** (`U, X, M, Y : Bool`): exact observational formula recovers
   `pDoFD true true = 3/5` (and `false true = 2/5`, effect `+1/5`) with `U` completely unobserved!
3. **Linear SEM / IV / Weak-IV**: `β = 2, γ = 3, E[X²] = 2, E[XU] = 1, π = 1/2, E[Z²] = 4`:
   OLS `= 7/2`, exact IV `= 2`, exclusion violation (`E[ZU] = 1/2`) `= 11/4`, `R² = 1/2`;
4. **3-Environment IRM (`β = 1, v_c = 1, σ_ε = 1, σ_η = 1, α = 0, 1, -1`)**:
   `(1, 0)` and `(0, 0)` are the exact only IRM solutions; env-1 ERM `(1/2, 1/2)` gets ID risk
   `1/2 < 1` at `α = 1`, yet OOD risk **`13/2 > 1`** at `α = 5`! -/
theorem causal_scm_iv_irm_m46_witness (w_c w_s : ℝ) :
    let pZ : Bool → ℝ := fun _ => 1 / 2
    let pX : Bool → Bool → ℝ := fun x z =>
      match x, z with
      | true, false => 1 / 5 | false, false => 4 / 5
      | true, true => 4 / 5 | false, true => 1 / 5
    let pY : Bool → Bool → Bool → ℝ := fun y x z =>
      let prob := match x, z with
        | true, false => (4 / 5 : ℝ) | false, false => 3 / 5
        | true, true => 2 / 5 | false, true => 1 / 5
      if y then prob else 1 - prob
    let p : Bool → Bool → Bool → ℝ := fun z x y => pZ z * pX x z * pY y x z
    let pDo : Bool → Bool → ℝ := fun x y => ∑ z : Bool, pZ z * pY y x z
    let eCond : Bool → ℝ := fun x =>
      (∑ z : Bool, ∑ y : Bool, p z x y * (if y then 1 else 0)) / (∑ z : Bool, ∑ y : Bool, p z x y)
    (pDo true true - pDo false true = 1 / 5 ∧ eCond true - eCond false = -1 / 25) ∧
    (let pU : Bool → ℝ := fun _ => 1 / 2
     let pXf : Bool → Bool → ℝ := fun x u => if x = u then 4 / 5 else 1 / 5
     let pMf : Bool → Bool → ℝ := fun m x => if m = x then 3 / 4 else 1 / 4
     let pYf : Bool → Bool → Bool → ℝ := fun y m u =>
       let pr := match m, u with
         | true, false => (4 / 5 : ℝ) | false, false => 2 / 5
         | true, true => 3 / 5 | false, true => 1 / 5
       if y then pr else 1 - pr
     let pF : Bool → Bool → Bool → Bool → ℝ := fun u x m y => pU u * pXf x u * pMf m x * pYf y m u
     let pX_m : Bool → ℝ := fun x => ∑ u : Bool, ∑ m : Bool, ∑ y : Bool, pF u x m y
     let pM_g_X : Bool → Bool → ℝ := fun m x => (∑ u : Bool, ∑ y : Bool, pF u x m y) / pX_m x
     let pY_g_MX : Bool → Bool → Bool → ℝ := fun y m x =>
       (∑ u : Bool, pF u x m y) / (∑ u : Bool, ∑ y' : Bool, pF u x m y')
     (∑ m : Bool, pM_g_X m true * ∑ x' : Bool, pY_g_MX true m x' * pX_m x') = 3 / 5 ∧
     (∑ m : Bool, pM_g_X m false * ∑ x' : Bool, pY_g_MX true m x' * pX_m x') = 2 / 5) ∧
    ((2 : ℝ) + 3 * (1 / 2) = 7 / 2 ∧
     (2 : ℝ) + 3 * 0 / ((1 / 2) * 4) = 2 ∧
     (2 : ℝ) + 3 * (1 / 2) / ((1 / 2) * 4) = 11 / 4 ∧
     (1 / 2 : ℝ) ^ 2 * 4 / 2 = 1 / 2) ∧
    (((irmScaleStationary 1 1 1 1 0 w_c w_s ∧
       irmScaleStationary 1 1 1 1 1 w_c w_s ∧
       irmScaleStationary 1 1 1 1 (-1) w_c w_s) ↔
      ((w_c = 0 ∧ w_s = 0) ∨ (w_c = 1 ∧ w_s = 0))) ∧
     irmRisk 1 1 1 1 1 (1 / 2) (1 / 2) = 1 / 2 ∧
     irmRisk 1 1 1 1 5 (1 / 2) (1 / 2) = 13 / 2 ∧
     irmRisk 1 1 1 1 5 1 0 = 1) := by
  intro pZ pX pY p pDo eCond
  have hirm := (irm_environment_invariance_and_causal_recovery (β := 1) (v_c := 1)
    (σ_ε := 1) (σ_η := 1) one_ne_zero one_pos one_pos one_pos).2.2.2.2 0 1 (-1) w_c w_s
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨hirm, by unfold irmRisk; norm_num, by unfold irmRisk; norm_num, by unfold irmRisk; norm_num⟩⟩
  · simp [pDo, pZ, pY]; norm_num
  · simp [eCond, p, pZ, pX, pY]; norm_num
  · constructor <;> (simp; norm_num)

end TheoryLab.NNSubRiemannian
