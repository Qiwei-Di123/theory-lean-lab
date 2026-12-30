import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A07GatedCausalMoE
import TheoryLab.NNSubRiemannian.E08MuonGeometry

/-!
# A37 (`A-5` | `A07 × E08`):
# Non-Commuting Selective-SSM (Mamba/DeltaNet) Stability & Learned Softmax MoE Routing Dynamics

Advances `FRAMEWORK.md` **`A-5`** (*"open: learned routing & input-dependent selective-SSM
stability under non-commuting matrices"*), directly reusing `A07` (`causalDecay`, `moeAuxLoss`,
`moeRouter`, `moe_aux_loss_variance_and_bounds`, `moe_aux_loss_grad_and_restoring_force`) and `E08`
(`SpecLe`, `specLe_iff_sqrt`):

1. **Input-Dependent Selective-SSM Stability Under Non-Commuting Matrices**:
   - `selProd` & `selState` + `selSSM_state_expansion`: exact unrolling of
     `h_0 = u_0, h_{t+1} = A_t h_t + u_{t+1}` into ordered non-commuting matrix products
     `h_t = ∑_{j ≤ t} (A_{t-1} ⋯ A_j) u_j`, for ALL dimensions `N`, horizons `t`, and sequences `A`.
   - `selProd_scalar_eq_causalDecay`: exact specialization bridge to `A07.causalDecay` (Mamba-2 SSD).
   - `selSSM_contraction_and_bibo`: under uniform `∀ t, SpecLe (A t) ρ` (`0 ≤ ρ < 1`), proves
     `SpecLe (selProd A j t) (ρ ^ (t - j))`, exponential fading-memory sensitivity
     `‖h_t - h'_t‖₂² ≤ ρ^{2(t - s)} ‖h_s - h'_s‖₂²`, and BIBO stability `‖h_t‖₂ ≤ U / (1 - ρ)`
     with zero commutativity assumption.
   - `deltaNet_specLe_and_action`: exact Gated DeltaNet transition `A = α (I - β k kᵀ)` satisfies
     `SpecLe A α` for ALL `‖k‖₂² ≤ 1` and `β ∈ [0, 2]`, preserves orthogonal memory `A v = α v`,
     and scales key component `A k = α (1 - β) k` (`β = 1` exact erasure, `β = 2` reflection).
   - `selSSM_common_lyapunov_stability`: under any common quadratic Lyapunov metric
     `m ‖v‖² ≤ vᵀ P v ≤ M ‖v‖²` (`0 < m ≤ M`) and `(A_t v)ᵀ P (A_t v) ≤ γ² (vᵀ P v)` (`0 ≤ γ < 1`),
     proves `SpecLe (selProd A j t) (√(M/m) γ^{t-j})` and BIBO stability `‖h_t‖₂ ≤ √(M/m) U / (1 - γ)`,
     covering non-normal transient-growth matrices with `‖A_t‖_op > 1`.
   - `spectral_radius_lt_one_noncommuting_explosion`: explicit nilpotent `2 × 2` pair `A₀, A₁`
     with `A₀² = A₁² = 0` (`ρ(A₀) = ρ(A₁) = 0 < 1`) and `A₀ A₁ ≠ A₁ A₀` whose alternating product
     satisfies `(A₁ A₀)^k e₀ = 4^k e₀` (`‖·‖₂² = 16^k → +∞`).

2. **Learned Softmax MoE Routing Dynamics (Collapse vs. Aux-Loss Global Stability)**:
   - `moeTaskLoss`, `moeRouterStep`, `hasDerivAt_moeTaskLoss_plus_aux`: exact `HasDerivAt`
     verification that `moeRouterStep` is gradient descent on `moeTaskLoss r p + lam * moeAuxLoss (sg p) p`.
   - `moe_no_aux_self_reinforcing_collapse`: for ALL `E ≥ 2`, ALL `η > 0`, and ANY strict unique
     initial leader `∀ e ≠ e₀, s₀ e < s₀ e₀`, self-reinforcing no-aux routing GD (`r = sg p`)
     strictly widens every gap `s(t) e₀ - s(t) e`, drives `min_{e ≠ e₀} (s(t) e₀ - s(t) e) → +∞`,
     collapses `moeRouter (s t) e₀ → 1`, and pushes `moeAuxLoss → E`.
   - `moeKL`, `moeKL_eq_avg_neg_log`, `moeKL_l2_sandwich`: exact `D_KL(unif ‖ p(s))` identity and
     two-sided `L₂` / `χ²` bounds `(2 E)⁻¹ ∑ (p_k - 1/E)² ≤ moeKL s ≤ ∑ (p_k - 1/E)² / p_k`.
   - `moe_aux_global_exp_convergence`: for ALL `E ≥ 1`, ALL `s₀ : Fin E → ℝ`, and ALL
     `0 < η ≤ (4 E)⁻¹`, pure aux-loss GD maintains the universal non-collapse floor
     `∀ k, c₀ ≤ p_k(t)` (`c₀ = E^{-E} exp(-E moeKL s₀) > 0`) and converges geometrically
     `moeKL (s t) ≤ (1 - η E c₀² / 2)^t moeKL s₀` and
     `moeAuxLoss (p t) (p t) - 1 ≤ 2 E² (1 - η E c₀² / 2)^t moeKL s₀`.
   - `moe_aux_starved_expert_revival`: for ALL `E ≥ 2`, bounded task reward range `R ≥ 0`,
     `lam > 2 R`, and `η > 0`, ANY starved expert `p_j ≤ (2 E)⁻¹` strictly increases its logit.
   - `moe_aux_stationary_balance`: at ANY stationary point with reward range `R ≥ 0` and `lam > 0`,
     every expert satisfies `(1 - R / lam) / E ≤ p_e` and `p_i - p_j ≤ R / (lam E)`.

3. **Concrete Quantitative Witnesses (`a37_selective_ssm_witness`, `a37_learned_moe_witness`)**.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.A37

/-! ### Helper Inequalities -/

private lemma specLe_one_aux {n : Type*} [Fintype n] [DecidableEq n] :
    SpecLe (1 : Matrix n n ℝ) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp [Matrix.one_mulVec]

private lemma specLe_mul_aux {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix n p ℝ} {a b : ℝ}
    (hA : SpecLe A a) (hB : SpecLe B b) : SpecLe (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  calc dotProduct ((A * B).mulVec v) ((A * B).mulVec v)
      = dotProduct (A.mulVec (B.mulVec v)) (A.mulVec (B.mulVec v)) := by
          rw [← Matrix.mulVec_mulVec]
    _ ≤ a ^ 2 * dotProduct (B.mulVec v) (B.mulVec v) := hA.2 (B.mulVec v)
    _ ≤ a ^ 2 * (b ^ 2 * dotProduct v v) := mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg a)
    _ = (a * b) ^ 2 * dotProduct v v := by ring

private lemma dotProduct_self_nn {n : Type*} [Fintype n] (v : n → ℝ) :
    0 ≤ dotProduct v v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dotProduct_cauchy_schwarz {n : Type*} [Fintype n] (u v : n → ℝ) :
    (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) u v
  simpa only [dotProduct, sq] using this

private lemma vecNorm_add_le {n : Type*} [Fintype n] (u v : n → ℝ) :
    Real.sqrt (dotProduct (u + v) (u + v)) ≤
      Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v) := by
  have hu : 0 ≤ dotProduct u u := dotProduct_self_nn u
  have hv : 0 ≤ dotProduct v v := dotProduct_self_nn v
  have hcs : dotProduct u v ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
    have hsq := dotProduct_cauchy_schwarz u v
    have hnn : 0 ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by positivity
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hexp : dotProduct (u + v) (u + v) =
      dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
    simp only [dotProduct, Pi.add_apply]
    have h : ∀ i : n, (u i + v i) * (u i + v i) = u i * u i + 2 * (u i * v i) + v i * v i :=
      fun i => by ring
    simp_rw [h]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : dotProduct (u + v) (u + v) ≤
      (Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v)) ^ 2 := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, hexp, hcs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma vecNorm_sum_le {ι n : Type*} [Fintype n] (s : Finset ι) (f : ι → n → ℝ) :
    Real.sqrt (dotProduct (∑ i ∈ s, f i) (∑ i ∈ s, f i)) ≤
      ∑ i ∈ s, Real.sqrt (dotProduct (f i) (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotProduct]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (vecNorm_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private lemma exp_le_quad_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hmul : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 + u + 2 * u ^ 2) * (1 - u) := by nlinarith [sq_nonneg u]
  nlinarith

private lemma neg_log_lower_quad {u B : ℝ} (hu0 : 0 < u) (huB : u ≤ B) (hB : 1 ≤ B) :
    1 - u + (u - 1) ^ 2 / (2 * B ^ 2) ≤ -Real.log u := by
  set f : ℝ → ℝ := fun x => -Real.log x - (1 - x) - (x - 1) ^ 2 / (2 * B ^ 2)
  have hB_pos : 0 < B := by linarith
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((x - 1) * (x⁻¹ - (B ^ 2)⁻¹)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => -Real.log x) (-x⁻¹) x := (Real.hasDerivAt_log hx.ne').neg
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    have h3 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / (2 * B ^ 2))
        ((2 * (x - 1)) / (2 * B ^ 2)) x := by
      have hid : HasDerivAt (fun x : ℝ => x - 1) 1 x :=
        ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)
      have hsq : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x := hid.pow 2
      simpa [pow_one] using hsq.div_const (2 * B ^ 2)
    have htot := (h1.sub h2).sub h3
    refine htot.congr_deriv ?_
    field_simp [hx.ne', hB_pos.ne']
    ring
  have hf1 : f 1 = 0 := by simp [f]
  have hge : 0 ≤ f u := by
    by_cases hle : u ≤ 1
    · have hanti : AntitoneOn f (Set.Icc u 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u 1) ?_ ?_ ?_
        · intro x hx
          exact (hderiv x (lt_of_lt_of_le hu0 hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x (lt_trans hu0 hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hu0 hx.1
          rw [(hderiv x hxpos).deriv]
          have hxm : x - 1 ≤ 0 := by linarith [hx.2]
          have hxB2 : x ≤ B ^ 2 := by nlinarith [hx.2, hB]
          have hinv : 0 ≤ x⁻¹ - (B ^ 2)⁻¹ := by
            have := inv_anti₀ hxpos hxB2
            linarith
          exact mul_nonpos_of_nonpos_of_nonneg hxm hinv
      have := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      linarith [hf1]
    · push_neg at hle
      have hmono : MonotoneOn f (Set.Icc 1 u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 u) ?_ ?_ ?_
        · intro x hx
          exact (hderiv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x (lt_trans zero_lt_one hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans zero_lt_one hx.1
          rw [(hderiv x hxpos).deriv]
          have hxm : 0 ≤ x - 1 := by linarith [hx.1]
          have hxB2 : x ≤ B ^ 2 := by nlinarith [hx.2, huB, hB]
          have hinv : 0 ≤ x⁻¹ - (B ^ 2)⁻¹ := by
            have := inv_anti₀ hxpos hxB2
            linarith
          exact mul_nonneg hxm hinv
      have := hmono ⟨le_rfl, hle.le⟩ ⟨hle.le, le_rfl⟩ hle.le
      linarith [hf1]
  dsimp only [f] at hge
  linarith

/-! ### 1. Input-Dependent Selective-SSM Stability Under Non-Commuting Matrices -/

/-- Ordered non-commuting state-transition product `A_{t-1} ⋯ A_j` for `j ≤ t` (`1` if `j = t`,
`0` if `j > t`). -/
def selProd {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (j : ℕ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => if j = 0 then 1 else 0
  | t + 1 => if j = t + 1 then 1 else if j ≤ t then A t * selProd A j t else 0

lemma selProd_self {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    selProd A t t = 1 := by
  cases t <;> simp [selProd]

lemma selProd_succ_of_le {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ) {j t : ℕ} (hjt : j ≤ t) :
    selProd A j (t + 1) = A t * selProd A j t := by
  have hne : j ≠ t + 1 := by omega
  simp [selProd, hne, hjt]

lemma selProd_eq_zero_of_lt {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ) {j t : ℕ} (htj : t < j) :
    selProd A j t = 0 := by
  cases t with
  | zero =>
      have hne : j ≠ 0 := by omega
      simp [selProd, hne]
  | succ t =>
      have hne : j ≠ t + 1 := by omega
      have hle : ¬ j ≤ t := by omega
      simp [selProd, hne, hle]

lemma selProd_mul_split {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ) {j s t : ℕ}
    (hjs : j ≤ s) (hst : s ≤ t) :
    selProd A j t = selProd A s t * selProd A j s := by
  induction t with
  | zero =>
      have hs0 : s = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hs0; subst hj0
      simp [selProd_self]
  | succ t ih =>
      by_cases hst' : s = t + 1
      · subst hst'; simp [selProd_self]
      · have hsle : s ≤ t := by omega
        have hjle : j ≤ t := le_trans hjs hsle
        rw [selProd_succ_of_le A hjle, selProd_succ_of_le A hsle, ih hsle, Matrix.mul_assoc]

/-- Input-dependent selective-SSM recurrence `h_0 = u_0`, `h_{t+1} = A_t h_t + u_{t+1}`. -/
def selState {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (u : ℕ → Fin N → ℝ) :
    ℕ → Fin N → ℝ
  | 0 => u 0
  | t + 1 => (A t).mulVec (selState A u t) + u (t + 1)

/-- **A37 Theorem 1a (Exact Non-Commuting Selective-SSM Unrolling)**:
For ALL state dimensions `N`, ALL horizons `t`, ALL non-commuting matrix sequences `A`, and ALL
input drives `u`, `h_t = ∑_{j ≤ t} selProd A j t *ᵥ u_j`. -/
theorem selSSM_state_expansion {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (u : ℕ → Fin N → ℝ) (t : ℕ) :
    selState A u t = ∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j) := by
  induction t with
  | zero =>
      have hIic : Finset.Iic 0 = {0} := by ext j; simp
      simp [selState, hIic, selProd_self, Matrix.one_mulVec]
  | succ t ih =>
      have hIic : Finset.Iic (t + 1) = insert (t + 1) (Finset.Iic t) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      have hnot : t + 1 ∉ Finset.Iic t := by simp
      rw [selState, ih, hIic, Finset.sum_insert hnot, selProd_self, Matrix.one_mulVec]
      have hmul_sum : (A t).mulVec (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j)) =
          ∑ j ∈ Finset.Iic t, (selProd A j (t + 1)).mulVec (u j) := by
        ext c
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjt : j ≤ t := Finset.mem_Iic.mp hj
        rw [selProd_succ_of_le A hjt]
        have heq := congrFun (Matrix.mulVec_mulVec (u j) (A t) (selProd A j t)) c
        have hstep : ∑ i, ∑ k, A t c i * (selProd A j t i k * u j k) =
            ∑ i, A t c i * ∑ k, selProd A j t i k * u j k :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        exact hstep.trans (by simpa only [Matrix.mulVec, dotProduct] using heq)
      rw [hmul_sum, add_comm]

/-- **A37 Theorem 1b (Exact Specialization Bridge to `A07.causalDecay` / Mamba-2 SSD)**:
For scalar-gate transition matrices `A_m = a_{m+1} • I_N`, `selProd A j t` equals
`causalDecay a t j • I_N` for all `j ≤ t`. -/
theorem selProd_scalar_eq_causalDecay {N : ℕ} (a : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t) :
    selProd (fun m => a (m + 1) • (1 : Matrix (Fin N) (Fin N) ℝ)) j t =
      causalDecay a t j • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  induction t with
  | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp [selProd_self, causalDecay]
  | succ t ih =>
      by_cases hj : j = t + 1
      · subst hj
        simp [selProd_self, causalDecay]
      · have hle : j ≤ t := by omega
        rw [selProd_succ_of_le _ hle, ih hle]
        have hdec : causalDecay a (t + 1) j = a (t + 1) * causalDecay a t j := by
          unfold causalDecay
          rw [if_pos hjt, if_pos hle]
          have hIoc : Finset.Ioc j (t + 1) = insert (t + 1) (Finset.Ioc j t) := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : t + 1 ∉ Finset.Ioc j t := by simp
          rw [hIoc, Finset.prod_insert hnot]
        rw [hdec, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

/-- **A37 Theorem 1c (Non-Commuting Uniform Contraction, Fading Memory & BIBO Stability)**:
If every input-dependent transition matrix obeys `SpecLe (A t) ρ` with `0 ≤ ρ < 1` (NO commutativity
required):
1. `SpecLe (selProd A j t) (ρ ^ (t - j))` for all `j ≤ t`;
2. Fading-memory sensitivity: if `u_m = u'_m` for all `s < m ≤ t` (`s ≤ t`), then
   `‖h_t - h'_t‖₂² ≤ ρ ^ (2 * (t - s)) * ‖h_s - h'_s‖₂²`;
3. BIBO stability: if `∀ j ≤ t, ‖u_j‖₂ ≤ U`, then `‖h_t‖₂ ≤ U / (1 - ρ)`. -/
theorem selSSM_contraction_and_bibo {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hA : ∀ t, SpecLe (A t) ρ) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (ρ ^ (t - j))) ∧
    (∀ (u u' : ℕ → Fin N → ℝ) (s t : ℕ), s ≤ t →
      (∀ m, s < m → m ≤ t → u m = u' m) →
      dotProduct (selState A u t - selState A u' t) (selState A u t - selState A u' t) ≤
        ρ ^ (2 * (t - s)) *
          dotProduct (selState A u s - selState A u' s) (selState A u s - selState A u' s)) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤ U / (1 - ρ)) := by
  have hprod : ∀ j t, j ≤ t → SpecLe (selProd A j t) (ρ ^ (t - j)) := by
    intro j t hjt
    induction t with
    | zero =>
        have hj0 : j = 0 := by omega
        subst hj0
        simpa [selProd_self] using specLe_one_aux (n := Fin N)
    | succ t ih =>
        by_cases hj : j = t + 1
        · subst hj
          simpa [selProd_self] using specLe_one_aux (n := Fin N)
        · have hle : j ≤ t := by omega
          rw [selProd_succ_of_le A hle]
          have hsub : t + 1 - j = (t - j) + 1 := by omega
          rw [hsub, pow_succ, mul_comm (ρ ^ (t - j)) ρ]
          exact specLe_mul_aux (hA t) (ih hle)
  refine ⟨hprod, ?_, ?_⟩
  · intro u u' s t hst hagree
    induction t with
    | zero =>
        have hs0 : s = 0 := by omega
        subst hs0
        simp
    | succ t ih =>
        by_cases hst' : s = t + 1
        · subst hst'; simp
        · have hle : s ≤ t := by omega
          have hu_eq : u (t + 1) = u' (t + 1) := hagree (t + 1) (by omega) le_rfl
          have hstep : selState A u (t + 1) - selState A u' (t + 1) =
              (A t).mulVec (selState A u t - selState A u' t) := by
            simp only [selState, hu_eq, add_sub_add_right_eq_sub, Matrix.mulVec_sub]
          have ih' := ih hle (fun m hm1 hm2 => hagree m hm1 (by omega))
          rw [hstep]
          calc dotProduct ((A t).mulVec (selState A u t - selState A u' t))
                ((A t).mulVec (selState A u t - selState A u' t))
              ≤ ρ ^ 2 * dotProduct (selState A u t - selState A u' t)
                  (selState A u t - selState A u' t) := (hA t).2 _
            _ ≤ ρ ^ 2 * (ρ ^ (2 * (t - s)) *
                  dotProduct (selState A u s - selState A u' s)
                    (selState A u s - selState A u' s)) :=
                  mul_le_mul_of_nonneg_left ih' (sq_nonneg ρ)
            _ = ρ ^ (2 * (t + 1 - s)) *
                  dotProduct (selState A u s - selState A u' s)
                    (selState A u s - selState A u' s) := by
                  have hexp : 2 * (t + 1 - s) = 2 + 2 * (t - s) := by omega
                  rw [hexp, pow_add]; ring
  · intro u U t hU hu
    rw [selSSM_state_expansion]
    have h1 : Real.sqrt (dotProduct (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j))
        (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j))) ≤
        ∑ j ∈ Finset.Iic t, ρ ^ (t - j) * U := by
      refine (vecNorm_sum_le (Finset.Iic t) _).trans ?_
      refine Finset.sum_le_sum fun j hj => ?_
      have hjt : j ≤ t := Finset.mem_Iic.mp hj
      have hsp := (specLe_iff_sqrt (selProd A j t) (ρ ^ (t - j))).mp (hprod j t hjt)
      calc Real.sqrt (dotProduct ((selProd A j t).mulVec (u j)) ((selProd A j t).mulVec (u j)))
          ≤ ρ ^ (t - j) * Real.sqrt (dotProduct (u j) (u j)) := hsp.2 (u j)
        _ ≤ ρ ^ (t - j) * U := mul_le_mul_of_nonneg_left (hu j hjt) (pow_nonneg hρ_nn _)
    have hgeom : ∑ j ∈ Finset.Iic t, ρ ^ (t - j) ≤ (1 - ρ)⁻¹ := by
      have hbij : ∑ j ∈ Finset.Iic t, ρ ^ (t - j) = ∑ k ∈ Finset.range (t + 1), ρ ^ k := by
        refine Finset.sum_nbij (fun j => t - j) ?_ ?_ ?_ ?_
        · intro j hj
          have hjt : j ≤ t := Finset.mem_Iic.mp hj
          simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1' : j₁ ≤ t := Finset.mem_Iic.mp (Finset.mem_coe.mp hj₁)
          have h2' : j₂ ≤ t := Finset.mem_Iic.mp (Finset.mem_coe.mp hj₂)
          dsimp only at heq; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨t - k, Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)), by dsimp only; omega⟩
        · intro j _; rfl
      rw [hbij]
      have hpos : 0 < 1 - ρ := by linarith
      have hsum : (1 - ρ) * ∑ k ∈ Finset.range (t + 1), ρ ^ k = 1 - ρ ^ (t + 1) := by
        rw [mul_comm]; exact geom_sum_mul_neg ρ (t + 1)
      have hle1 : (1 - ρ) * ∑ k ∈ Finset.range (t + 1), ρ ^ k ≤ 1 := by
        rw [hsum]; linarith [pow_nonneg hρ_nn (t + 1)]
      have hdiv : (∑ k ∈ Finset.range (t + 1), ρ ^ k) ≤ 1 / (1 - ρ) :=
        (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hle1)
      simpa [one_div] using hdiv
    calc Real.sqrt (dotProduct (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j))
          (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j)))
        ≤ ∑ j ∈ Finset.Iic t, ρ ^ (t - j) * U := h1
      _ = (∑ j ∈ Finset.Iic t, ρ ^ (t - j)) * U := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - ρ)⁻¹ * U := mul_le_mul_of_nonneg_right hgeom hU
      _ = U / (1 - ρ) := by rw [div_eq_inv_mul]

/-- Gated DeltaNet rank-1 selective transition matrix `α (I - β k kᵀ)`. -/
def deltaNetMat {N : ℕ} (α β : ℝ) (k : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  α • (1 - β • Matrix.of fun i j => k i * k j)

/-- **A37 Theorem 1d (Gated DeltaNet Contraction, Selective Erasure & Orthogonal Retention)**:
For ALL dimensions `N`, gates `0 ≤ α`, write strengths `0 ≤ β ≤ 2`, and keys `k ⬝ᵥ k ≤ 1`:
1. `SpecLe (deltaNetMat α β k) α` (unconditionally contractive when `α < 1`, non-expansive at `α = 1`);
2. Exact orthogonal memory retention: `k ⬝ᵥ v = 0 → deltaNetMat α β k *ᵥ v = α • v`;
3. Exact key scaling: `k ⬝ᵥ k = 1 → deltaNetMat α β k *ᵥ k = (α * (1 - β)) • k`
   (`β = 1` erases the key component identically; `β = 2` is an orthogonal Householder reflection). -/
theorem deltaNet_specLe_and_action {N : ℕ} {α β : ℝ} (k : Fin N → ℝ)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hk : dotProduct k k ≤ 1) :
    SpecLe (deltaNetMat α β k) α ∧
    (∀ v : Fin N → ℝ, dotProduct k v = 0 → (deltaNetMat α β k).mulVec v = α • v) ∧
    (dotProduct k k = 1 → (deltaNetMat α β k).mulVec k = (α * (1 - β)) • k) := by
  have hact : ∀ v : Fin N → ℝ,
      (deltaNetMat α β k).mulVec v = α • (v - (β * dotProduct k v) • k) := by
    intro v; ext i
    simp only [deltaNetMat, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Pi.smul_apply, Pi.sub_apply]
    have hsum : ∑ j : Fin N, (α * ((if i = j then 1 else 0) - β * (k i * k j))) * v j =
        α * (∑ j : Fin N, (if i = j then v j else 0) - β * k i * ∑ j : Fin N, k j * v j) := by
      have hterm : ∀ j : Fin N,
          (α * ((if i = j then 1 else 0) - β * (k i * k j))) * v j =
            α * ((if i = j then v j else 0) - β * k i * (k j * v j)) := by
        intro j; split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum, Finset.sum_ite_eq Finset.univ i v, if_pos (Finset.mem_univ i)]
    ring
  refine ⟨⟨hα, fun v => ?_⟩, ?_, ?_⟩
  · rw [hact v]
    have hexp : dotProduct (α • (v - (β * dotProduct k v) • k))
        (α • (v - (β * dotProduct k v) • k)) =
        α ^ 2 * (dotProduct v v - β * (2 - β * dotProduct k k) * (dotProduct k v) ^ 2) := by
      simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have h1 : ∀ i : Fin N,
          (α * (v i - β * (∑ j : Fin N, k j * v j) * k i)) *
            (α * (v i - β * (∑ j : Fin N, k j * v j) * k i)) =
          α ^ 2 * (v i * v i - 2 * β * (∑ j : Fin N, k j * v j) * (k i * v i) +
            β ^ 2 * (∑ j : Fin N, k j * v j) ^ 2 * (k i * k i)) := fun i => by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hexp]
    have hcoeff : 0 ≤ β * (2 - β * dotProduct k k) * (dotProduct k v) ^ 2 := by
      have h1 : β * dotProduct k k ≤ 2 := by nlinarith
      exact mul_nonneg (mul_nonneg hβ0 (by linarith)) (sq_nonneg _)
    nlinarith [sq_nonneg α]
  · intro v hkv
    rw [hact v, hkv]
    simp
  · intro hk1
    rw [hact k, hk1]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- **A37 Theorem 1e (Common Quadratic Lyapunov Stability for Non-Normal Selective SSMs)**:
Even when every individual `A_t` has operator norm `SpecLe > 1` (transient non-normal growth),
a common quadratic Lyapunov metric `P` (`m ‖v‖² ≤ vᵀ P v ≤ M ‖v‖²`, `0 < m ≤ M`) contracting
`(A_t v)ᵀ P (A_t v) ≤ γ² (vᵀ P v)` (`0 ≤ γ < 1`) guarantees for ALL non-commuting sequences:
1. `SpecLe (selProd A j t) (√(M/m) * γ ^ (t - j))` for all `j ≤ t`;
2. BIBO stability `‖h_t‖₂ ≤ √(M/m) * U / (1 - γ)`. -/
theorem selSSM_common_lyapunov_stability {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {m M γ : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlo : ∀ v : Fin N → ℝ, m * dotProduct v v ≤ dotProduct v (P.mulVec v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (P.mulVec v) ≤ M * dotProduct v v)
    (hdec : ∀ t (v : Fin N → ℝ),
      dotProduct ((A t).mulVec v) (P.mulVec ((A t).mulVec v)) ≤
        γ ^ 2 * dotProduct v (P.mulVec v)) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (Real.sqrt (M / m) * γ ^ (t - j))) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤
        Real.sqrt (M / m) * U / (1 - γ)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le hm hM
  have hlyap : ∀ j t, j ≤ t → ∀ v : Fin N → ℝ,
      dotProduct ((selProd A j t).mulVec v) (P.mulVec ((selProd A j t).mulVec v)) ≤
        γ ^ (2 * (t - j)) * dotProduct v (P.mulVec v) := by
    intro j t hjt v
    induction t with
    | zero =>
        have hj0 : j = 0 := by omega
        subst hj0
        simp [selProd_self, Matrix.one_mulVec]
    | succ t ih =>
        by_cases hj : j = t + 1
        · subst hj
          simp [selProd_self, Matrix.one_mulVec]
        · have hle : j ≤ t := by omega
          rw [selProd_succ_of_le A hle, ← Matrix.mulVec_mulVec]
          calc dotProduct ((A t).mulVec ((selProd A j t).mulVec v))
                (P.mulVec ((A t).mulVec ((selProd A j t).mulVec v)))
              ≤ γ ^ 2 * dotProduct ((selProd A j t).mulVec v)
                  (P.mulVec ((selProd A j t).mulVec v)) := hdec t _
            _ ≤ γ ^ 2 * (γ ^ (2 * (t - j)) * dotProduct v (P.mulVec v)) :=
                  mul_le_mul_of_nonneg_left (ih hle) (sq_nonneg γ)
            _ = γ ^ (2 * (t + 1 - j)) * dotProduct v (P.mulVec v) := by
                  have hexp : 2 * (t + 1 - j) = 2 + 2 * (t - j) := by omega
                  rw [hexp, pow_add]; ring
  have hprod : ∀ j t, j ≤ t → SpecLe (selProd A j t) (Real.sqrt (M / m) * γ ^ (t - j)) := by
    intro j t hjt
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hγ0 _), fun v => ?_⟩
    have h1 := hlo ((selProd A j t).mulVec v)
    have h2 := hlyap j t hjt v
    have h3 := hhi v
    have hdiv : dotProduct ((selProd A j t).mulVec v) ((selProd A j t).mulVec v) ≤
        (M / m) * γ ^ (2 * (t - j)) * dotProduct v v := by
      have hmul : m * dotProduct ((selProd A j t).mulVec v) ((selProd A j t).mulVec v) ≤
          M * γ ^ (2 * (t - j)) * dotProduct v v := by
        nlinarith [pow_nonneg hγ0 (2 * (t - j))]
      calc dotProduct ((selProd A j t).mulVec v) ((selProd A j t).mulVec v)
          ≤ (M * γ ^ (2 * (t - j)) * dotProduct v v) / m := (le_div_iff₀ hm).mpr (by linarith)
        _ = (M / m) * γ ^ (2 * (t - j)) * dotProduct v v := by ring
    have hsq : (Real.sqrt (M / m) * γ ^ (t - j)) ^ 2 = (M / m) * γ ^ (2 * (t - j)) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hM_pos.le hm.le), ← pow_mul, mul_comm (t - j) 2]
    rwa [hsq]
  refine ⟨hprod, fun u U t hU hu => ?_⟩
  rw [selSSM_state_expansion]
  have h1 : Real.sqrt (dotProduct (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j))
      (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j))) ≤
      Real.sqrt (M / m) * U * ∑ j ∈ Finset.Iic t, γ ^ (t - j) := by
    refine (vecNorm_sum_le (Finset.Iic t) _).trans ?_
    calc ∑ j ∈ Finset.Iic t,
          Real.sqrt (dotProduct ((selProd A j t).mulVec (u j)) ((selProd A j t).mulVec (u j)))
        ≤ ∑ j ∈ Finset.Iic t, Real.sqrt (M / m) * γ ^ (t - j) * U := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjt : j ≤ t := Finset.mem_Iic.mp hj
            have hsp := (specLe_iff_sqrt (selProd A j t)
              (Real.sqrt (M / m) * γ ^ (t - j))).mp (hprod j t hjt)
            exact (hsp.2 (u j)).trans (mul_le_mul_of_nonneg_left (hu j hjt)
              (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hγ0 _)))
      _ = Real.sqrt (M / m) * U * ∑ j ∈ Finset.Iic t, γ ^ (t - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  have hgeom : ∑ j ∈ Finset.Iic t, γ ^ (t - j) ≤ (1 - γ)⁻¹ := by
    have hbij : ∑ j ∈ Finset.Iic t, γ ^ (t - j) = ∑ k ∈ Finset.range (t + 1), γ ^ k := by
      refine Finset.sum_nbij (fun j => t - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range]; have := Finset.mem_Iic.mp hj; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1' : j₁ ≤ t := Finset.mem_Iic.mp (Finset.mem_coe.mp hj₁)
        have h2' : j₂ ≤ t := Finset.mem_Iic.mp (Finset.mem_coe.mp hj₂)
        dsimp only at heq; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨t - k, Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)), by dsimp only; omega⟩
      · intro j _; rfl
    rw [hbij]
    have hpos : 0 < 1 - γ := by linarith
    have hsum : (1 - γ) * ∑ k ∈ Finset.range (t + 1), γ ^ k = 1 - γ ^ (t + 1) := by
      rw [mul_comm]; exact geom_sum_mul_neg γ (t + 1)
    have hle1 : (1 - γ) * ∑ k ∈ Finset.range (t + 1), γ ^ k ≤ 1 := by
      rw [hsum]; linarith [pow_nonneg hγ0 (t + 1)]
    have hdiv : (∑ k ∈ Finset.range (t + 1), γ ^ k) ≤ 1 / (1 - γ) :=
      (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hle1)
    simpa [one_div] using hdiv
  calc Real.sqrt (dotProduct (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j))
        (∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j)))
      ≤ Real.sqrt (M / m) * U * ∑ j ∈ Finset.Iic t, γ ^ (t - j) := h1
    _ ≤ Real.sqrt (M / m) * U * (1 - γ)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg (Real.sqrt_nonneg _) hU)
    _ = Real.sqrt (M / m) * U / (1 - γ) := by simp only [div_eq_mul_inv]

/-- **A37 Theorem 1f (Per-Token Eigenvalue Stability Fails for Non-Commuting Selective SSMs)**:
Both `A₀ = ![![0, 2], ![0, 0]]` and `A₁ = ![![0, 0], ![2, 0]]` are strictly nilpotent
(`A₀² = A₁² = 0`, all eigenvalues `0`, spectral radius `0 < 1`), yet they do not commute and
alternating between them explodes exponentially: `selProd A 0 (2k) *ᵥ ![1, 0] = ![4^k, 0]`. -/
theorem spectral_radius_lt_one_noncommuting_explosion :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![2, 0]]
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t => if Even t then A₁ else A₀
    A₀ * A₀ = 0 ∧ A₁ * A₁ = 0 ∧ A₀ * A₁ ≠ A₁ * A₀ ∧
    ∀ k : ℕ, (selProd A 0 (2 * k)).mulVec ![1, 0] = ![(4 : ℝ) ^ k, 0] ∧
      dotProduct ((selProd A 0 (2 * k)).mulVec ![1, 0])
        ((selProd A 0 (2 * k)).mulVec ![1, 0]) = (16 : ℝ) ^ k := by
  intro A₀ A₁ A
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, Matrix.mul_apply]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A₀, A₁, Matrix.mul_apply] at h00
  · intro k
    have hvec : (selProd A 0 (2 * k)).mulVec ![1, 0] = ![(4 : ℝ) ^ k, 0] := by
      induction k with
      | zero =>
          ext i; fin_cases i <;> simp [selProd_self, Matrix.one_mulVec]
      | succ k ih =>
          have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [heq, selProd_succ_of_le A (Nat.zero_le _), selProd_succ_of_le A (Nat.zero_le _),
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
          have hodd : ¬ Even (2 * k + 1) := by
            intro ⟨m, hm⟩; omega
          have hev : Even (2 * k) := ⟨k, by omega⟩
          simp only [A, if_neg hodd, if_pos hev]
          ext i; fin_cases i
          · simp [A₀, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ]; ring
          · simp [A₀, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ]
    refine ⟨hvec, ?_⟩
    rw [hvec]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul]
    ring

/-! ### 2. Learned Softmax MoE Routing Dynamics: Collapse vs. Aux-Loss Stability -/

/-- Linear expected task loss `-∑_e r_e p_e` for an `E`-expert softmax router. -/
def moeTaskLoss {E : ℕ} (r p : Fin E → ℝ) : ℝ := -(∑ e : Fin E, r e * p e)

/-- One gradient-descent step on `moeTaskLoss r p + lam * moeAuxLoss (sg p) p`. -/
noncomputable def moeRouterStep {E : ℕ} (η lam : ℝ) (r : Fin E → ℝ) (s : Fin E → ℝ) :
    Fin E → ℝ :=
  let p := moeRouter s
  let rBar := ∑ k : Fin E, p k * r k
  let pBar := ∑ k : Fin E, p k * p k
  fun e => s e + η * p e * (r e - rBar) - η * lam * (E : ℝ) * p e * (p e - pBar)

/-- Self-reinforcing no-auxiliary router step (`r = sg p`, i.e., `lam = 0` with feedback reward). -/
noncomputable def moeNoAuxSelfStep {E : ℕ} (η : ℝ) (s : Fin E → ℝ) : Fin E → ℝ :=
  let p := moeRouter s
  let pBar := ∑ k : Fin E, p k * p k
  fun e => s e + η * p e * (p e - pBar)

/-- **A37 Theorem 2a (Exact `HasDerivAt` Gradient Law for `moeRouterStep`)**:
The update `moeRouterStep η lam r s` is exact gradient descent with step size `η` on
`moeTaskLoss r (moeRouter s) + lam * moeAuxLoss (sg (moeRouter s)) (moeRouter s)`. -/
theorem hasDerivAt_moeTaskLoss_plus_aux {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ =>
        moeTaskLoss r (moeRouter (Function.update s e (s e + t))) +
          lam * moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0 := by
  intro p rBar pBar
  have haux := ((moe_aux_loss_grad_and_restoring_force hE s).1 e).const_mul lam
  have hZ_pos : 0 < ∑ k : Fin E, Real.exp (s k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  set Z : ℝ := ∑ k : Fin E, Real.exp (s k)
  have hZ_deriv : HasDerivAt (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e (s e + t) k))
      (Real.exp (s e)) 0 := by
    have heq : (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e (s e + t) k)) =
        fun t => Real.exp (s e + t) + ∑ k ∈ Finset.univ.erase e, Real.exp (s k) := by
      ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
      congr 1; refine Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (s e + t)) (Real.exp (s e)) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (s e)).add (hasDerivAt_id (0 : ℝ))).exp.congr_deriv
        (by simp)
    exact (h1.add (hasDerivAt_const (0 : ℝ)
      (∑ k ∈ Finset.univ.erase e, Real.exp (s k)))).congr_deriv (by ring)
  have hZ_0 : ∑ k : Fin E, Real.exp (Function.update s e (s e + 0) k) = Z := by simp [Z]
  have hnum_deriv : HasDerivAt
      (fun t : ℝ => ∑ k : Fin E, r k * Real.exp (Function.update s e (s e + t) k))
      (r e * Real.exp (s e)) 0 := by
    have heq : (fun t : ℝ => ∑ k : Fin E, r k * Real.exp (Function.update s e (s e + t) k)) =
        fun t => r e * Real.exp (s e + t) + ∑ k ∈ Finset.univ.erase e, r k * Real.exp (s k) := by
      ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
      congr 1; refine Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => r e * Real.exp (s e + t)) (r e * Real.exp (s e)) 0 := by
      simpa using (((hasDerivAt_const (0 : ℝ) (s e)).add (hasDerivAt_id (0 : ℝ))).exp.const_mul
        (r e)).congr_deriv (by simp)
    exact (h1.add (hasDerivAt_const (0 : ℝ)
      (∑ k ∈ Finset.univ.erase e, r k * Real.exp (s k)))).congr_deriv (by ring)
  have hnum_0 : ∑ k : Fin E, r k * Real.exp (Function.update s e (s e + 0) k) = Z * rBar := by
    simp only [add_zero, Function.update_eq_self, rBar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [p, moeRouter, Z]
    symm
    rw [← mul_assoc, mul_div_cancel₀ _ hZ_pos.ne', mul_comm]
  have htask_eq : (fun t : ℝ => moeTaskLoss r (moeRouter (Function.update s e (s e + t)))) =
      fun t => -((∑ k : Fin E, r k * Real.exp (Function.update s e (s e + t) k)) /
        (∑ k : Fin E, Real.exp (Function.update s e (s e + t) k))) := by
    ext t; unfold moeTaskLoss moeRouter; congr 1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => (mul_div_assoc _ _ _).symm
  have htask : HasDerivAt (fun t : ℝ => moeTaskLoss r (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar))) 0 := by
    rw [htask_eq]
    have hd := (hnum_deriv.div hZ_deriv (by rw [hZ_0]; exact hZ_pos.ne')).neg
    rw [hZ_0, hnum_0] at hd
    refine hd.congr_deriv ?_
    have hZne : (∑ k : Fin E, Real.exp (s k)) ≠ 0 := hZ_pos.ne'
    dsimp only [p, moeRouter, Z]; field_simp [hZne]
  exact (htask.add haux).congr_deriv (by ring)

private lemma moeRouter_pos {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) (e : Fin E) :
    0 < moeRouter s e := by
  unfold moeRouter
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩)

private lemma moeRouter_sum {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    ∑ e : Fin E, moeRouter s e = 1 := by
  have hZ : 0 < ∑ k : Fin E, Real.exp (s k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  unfold moeRouter; rw [← Finset.sum_div, div_self hZ.ne']

private lemma moeRouter_le_one {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) (e : Fin E) :
    moeRouter s e ≤ 1 := by
  rw [← moeRouter_sum hE s]
  exact Finset.single_le_sum (fun k _ => (moeRouter_pos hE s k).le) (Finset.mem_univ e)

/-- **A37 Theorem 2b (Self-Reinforcing No-Aux MoE Routing Collapse)**:
For ALL `E ≥ 2`, ALL `η > 0`, and ANY initial logit vector `s₀` with a strict unique leader
`∀ e ≠ e₀, s₀ e < s₀ e₀`, the self-reinforcing no-auxiliary dynamics `s(t+1) = moeNoAuxSelfStep η (s t)`:
1. Strictly preserves and increases every leader gap `s(t) e₀ - s(t) e` for all `t` and `e ≠ e₀`;
2. Drives every gap to `+∞`: `∀ M, ∃ T, ∀ t ≥ T, ∀ e ≠ e₀, M ≤ s(t) e₀ - s(t) e`;
3. Collapses routing probability to `1`: `∀ ε > 0, ∃ T, ∀ t ≥ T, 1 - ε ≤ moeRouter (s t) e₀`;
4. Drives auxiliary load-balance loss to worst-case `E`:
   `∀ ε, 0 < ε → ε ≤ 1 → ∃ T, ∀ t ≥ T, E * (1 - ε)^2 ≤ moeAuxLoss p(t) p(t)`. -/
theorem moe_no_aux_self_reinforcing_collapse {E : ℕ} (hE : 2 ≤ E) {η : ℝ} (hη : 0 < η)
    (s₀ : Fin E → ℝ) (e₀ : Fin E) (hlead : ∀ e : Fin E, e ≠ e₀ → s₀ e < s₀ e₀) :
    let s : ℕ → Fin E → ℝ := fun t => (moeNoAuxSelfStep η)^[t] s₀
    (∀ t e, e ≠ e₀ → s t e < s t e₀ ∧ s t e₀ - s t e < s (t + 1) e₀ - s (t + 1) e) ∧
    (∀ M : ℝ, ∃ T : ℕ, ∀ t ≥ T, ∀ e : Fin E, e ≠ e₀ → M ≤ s t e₀ - s t e) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, 1 - ε ≤ moeRouter (s t) e₀) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T, (E : ℝ) * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter (s t)) (moeRouter (s t))) := by
  intro s
  have hE0 : 0 < E := by omega
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE0
  have hne_erase : (Finset.univ.erase e₀).Nonempty := by
    have hcard : (Finset.univ.erase e₀).card = E - 1 := by
      simp [Finset.card_erase_of_mem]
    exact Finset.card_pos.mp (by omega)
  have hgap_inc : ∀ u : Fin E → ℝ, (∀ e ≠ e₀, u e < u e₀) →
      ∀ e ≠ e₀, u e₀ - u e < moeNoAuxSelfStep η u e₀ - moeNoAuxSelfStep η u e := by
    intro u hu e he
    set p := moeRouter u
    set pBar := ∑ k : Fin E, p k * p k
    have hZ_pos : 0 < ∑ k : Fin E, Real.exp (u k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos (u k)) ⟨e₀, Finset.mem_univ _⟩
    have hp_pos : ∀ k, 0 < p k := moeRouter_pos hE0 u
    have hp_sum : ∑ k, p k = 1 := moeRouter_sum hE0 u
    have hp_max : ∀ k, p k ≤ p e₀ := fun k => by
      by_cases hke : k = e₀
      · subst hke; exact le_rfl
      · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hu k hke).le) hZ_pos.le
    have hp_lt : p e < p e₀ :=
      div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (hu e he)) hZ_pos
    have hpBar_lt : pBar < p e₀ := by
      have hterm : ∀ k : Fin E, p k * p k ≤ p k * p e₀ := fun k =>
        mul_le_mul_of_nonneg_left (hp_max k) (hp_pos k).le
      have hstrict : p e * p e < p e * p e₀ := mul_lt_mul_of_pos_left hp_lt (hp_pos e)
      calc pBar = ∑ k, p k * p k := rfl
        _ < ∑ k, p k * p e₀ := Finset.sum_lt_sum (fun k _ => hterm k) ⟨e, Finset.mem_univ e, hstrict⟩
        _ = (∑ k, p k) * p e₀ := (Finset.sum_mul _ _ _).symm
        _ = p e₀ := by rw [hp_sum, one_mul]
    have hdiff : moeNoAuxSelfStep η u e₀ - moeNoAuxSelfStep η u e =
        (u e₀ - u e) + η * (p e₀ - p e) * (p e₀ + p e - pBar) := by
      dsimp only [moeNoAuxSelfStep, p, pBar]; ring
    rw [hdiff]
    have hpos : 0 < η * (p e₀ - p e) * (p e₀ + p e - pBar) :=
      mul_pos (mul_pos hη (by linarith)) (by linarith [hp_pos e])
    linarith
  have hstep : ∀ t e, e ≠ e₀ → s t e < s t e₀ ∧ s t e₀ - s t e < s (t + 1) e₀ - s (t + 1) e := by
    have hlead_all : ∀ t, ∀ e ≠ e₀, s t e < s t e₀ := by
      intro t
      induction t with
      | zero => exact hlead
      | succ t ih =>
          intro e he
          have hi := hgap_inc (s t) ih e he
          have hs_succ : s (t + 1) = moeNoAuxSelfStep η (s t) := Function.iterate_succ_apply' _ t s₀
          rw [hs_succ]; linarith [ih e he]
    intro t e he
    refine ⟨hlead_all t e he, ?_⟩
    have hs_succ : s (t + 1) = moeNoAuxSelfStep η (s t) := Function.iterate_succ_apply' _ t s₀
    rw [hs_succ]; exact hgap_inc (s t) (hlead_all t) e he
  set Δ : ℕ → ℝ := fun t => (Finset.univ.erase e₀).inf' hne_erase (fun e => s t e₀ - s t e)
  have hd0_pos : 0 < Δ 0 := by
    obtain ⟨e, he_mem, heq⟩ := Finset.exists_mem_eq_inf' hne_erase (fun e => s 0 e₀ - s 0 e)
    have hne : e ≠ e₀ := Finset.ne_of_mem_erase he_mem
    have hs0 : s 0 = s₀ := rfl
    rw [show Δ 0 = s 0 e₀ - s 0 e from heq, hs0]
    linarith [hlead e hne]
  have hΔ_mono : ∀ t, Δ t ≤ Δ (t + 1) := fun t => by
    refine Finset.le_inf' hne_erase _ fun e he => ?_
    have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
    exact (Finset.inf'_le _ he).trans (hstep t e hne).2.le
  have hΔ_ge_d0 : ∀ t, Δ 0 ≤ Δ t := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact ih.trans (hΔ_mono t)
  have hdiv : ∀ M : ℝ, ∃ T : ℕ, ∀ t ≥ T, ∀ e : Fin E, e ≠ e₀ → M ≤ s t e₀ - s t e := by
    intro M
    set M' : ℝ := max M (Δ 0)
    set d₀ : ℝ := Δ 0
    set δ : ℝ := η * ((E : ℝ)⁻¹) ^ 3 * (1 - Real.exp (-d₀)) ^ 2 * Real.exp (-M')
    have h1mexp : 0 < 1 - Real.exp (-d₀) := by
      have : Real.exp (-d₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hδ_pos : 0 < δ := by positivity
    have hjump : ∀ t, Δ t ≤ M' → Δ t + δ ≤ Δ (t + 1) := by
      intro t hleM
      obtain ⟨e_hi, he_hi_mem, he_hi_eq⟩ :=
        Finset.exists_mem_eq_inf' hne_erase (fun e => s t e₀ - s t e)
      have he_hi_ne : e_hi ≠ e₀ := Finset.ne_of_mem_erase he_hi_mem
      have hΔ_eq : Δ t = s t e₀ - s t e_hi := he_hi_eq
      have hhi_min : ∀ k ≠ e₀, s t k ≤ s t e_hi := fun k hk => by
        have hk_mem : k ∈ Finset.univ.erase e₀ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
        have := Finset.inf'_le (f := fun e => s t e₀ - s t e) hk_mem
        linarith [hΔ_eq]
      set p := moeRouter (s t)
      set pBar := ∑ k : Fin E, p k * p k
      have hZ_pos : 0 < ∑ k : Fin E, Real.exp (s t k) :=
        Finset.sum_pos (fun k _ => Real.exp_pos (s t k)) ⟨e₀, Finset.mem_univ _⟩
      have hp_pos : ∀ k, 0 < p k := moeRouter_pos hE0 (s t)
      have hp_sum : ∑ k, p k = 1 := moeRouter_sum hE0 (s t)
      have hp_max : ∀ k, p k ≤ p e₀ := fun k => by
        by_cases hke : k = e₀
        · subst hke; exact le_rfl
        · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hstep t k hke).1.le) hZ_pos.le
      have hp_e0_ge : (E : ℝ)⁻¹ ≤ p e₀ := by
        have hsum_le : (1 : ℝ) ≤ (E : ℝ) * p e₀ := by
          calc (1 : ℝ) = ∑ k : Fin E, p k := hp_sum.symm
            _ ≤ ∑ _k : Fin E, p e₀ := Finset.sum_le_sum fun k _ => hp_max k
            _ = (E : ℝ) * p e₀ := by simp [Finset.sum_const, nsmul_eq_mul]
        exact (inv_le_iff_one_le_mul₀ hE_pos).mpr (by linarith)
      have hp_k_hi : ∀ k ≠ e₀, p k ≤ p e_hi := fun k hk =>
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hhi_min k hk)) hZ_pos.le
      have hp_ratio : ∀ k, p k = Real.exp (s t k - s t e₀) * p e₀ := fun k => by
        dsimp only [p, moeRouter]
        rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
      have hp_hi_le : p e_hi ≤ Real.exp (-d₀) * p e₀ := by
        rw [hp_ratio e_hi]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [hΔ_ge_d0 t, hΔ_eq])) (hp_pos e₀).le
      have hp_hi_ge : Real.exp (-M') * p e₀ ≤ p e_hi := by
        rw [hp_ratio e_hi]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [hleM, hΔ_eq])) (hp_pos e₀).le
      have h1mp_ge : Real.exp (-M') * p e₀ ≤ 1 - p e₀ := by
        have hpair : p e₀ + p e_hi ≤ 1 := by
          rw [← hp_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
          exact add_le_add le_rfl
            (Finset.single_le_sum (fun k _ => (hp_pos k).le) he_hi_mem)
        linarith
      have hpBar_le : pBar ≤ p e₀ * p e₀ + p e_hi * (1 - p e₀) := by
        dsimp only [pBar]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
        refine add_le_add le_rfl ?_
        have hsum_er : ∑ k ∈ Finset.univ.erase e₀, p k = 1 - p e₀ := by
          linarith [hp_sum, Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀)]
        calc ∑ k ∈ Finset.univ.erase e₀, p k * p k
            ≤ ∑ k ∈ Finset.univ.erase e₀, p e_hi * p k :=
                Finset.sum_le_sum fun k hk => by
                  rw [mul_comm (p e_hi)]
                  exact mul_le_mul_of_nonneg_left (hp_k_hi k (Finset.ne_of_mem_erase hk)) (hp_pos k).le
          _ = p e_hi * ∑ k ∈ Finset.univ.erase e₀, p k := (Finset.mul_sum _ _ _).symm
          _ = p e_hi * (1 - p e₀) := by rw [hsum_er]
      have hp0_1m_nn : 0 ≤ p e₀ * (1 - Real.exp (-d₀)) := mul_nonneg (hp_pos e₀).le h1mexp.le
      have hgap_pbar : p e₀ * (1 - Real.exp (-d₀)) * (Real.exp (-M') * p e₀) ≤ p e₀ - pBar := by
        calc p e₀ * (1 - Real.exp (-d₀)) * (Real.exp (-M') * p e₀)
            ≤ (p e₀ - p e_hi) * (1 - p e₀) :=
                mul_le_mul (by linarith [hp_hi_le]) h1mp_ge
                  (mul_nonneg (Real.exp_pos (-M')).le (hp_pos e₀).le)
                  (by linarith [hp_hi_le, hp0_1m_nn])
          _ ≤ p e₀ - pBar := by linarith [hpBar_le]
      refine Finset.le_inf' hne_erase _ fun e he => ?_
      have he_ne : e ≠ e₀ := Finset.ne_of_mem_erase he
      have hs_succ : s (t + 1) = moeNoAuxSelfStep η (s t) := Function.iterate_succ_apply' _ t s₀
      rw [hs_succ]
      have hdiff : moeNoAuxSelfStep η (s t) e₀ - moeNoAuxSelfStep η (s t) e =
          (s t e₀ - s t e) + η * (p e₀ - p e) * (p e₀ + p e - pBar) := by
        dsimp only [moeNoAuxSelfStep, p, pBar]; ring
      rw [hdiff]
      have hp_e_sub : p e₀ * (1 - Real.exp (-d₀)) ≤ p e₀ - p e := by
        linarith [hp_k_hi e he_ne, hp_hi_le]
      have hp_factor : p e₀ ^ 3 * (1 - Real.exp (-d₀)) ^ 2 * Real.exp (-M') ≤
          (p e₀ - p e) * (p e₀ + p e - pBar) := by
        have hmul := mul_le_mul hp_e_sub
          (hgap_pbar.trans (by linarith [hp_pos e] : p e₀ - pBar ≤ p e₀ + p e - pBar))
          (mul_nonneg hp0_1m_nn (mul_nonneg (Real.exp_pos (-M')).le (hp_pos e₀).le))
          (by linarith [hp_e_sub, hp0_1m_nn])
        linarith
      have hpow : ((E : ℝ)⁻¹) ^ 3 ≤ p e₀ ^ 3 := pow_le_pow_left₀ (by positivity) hp_e0_ge 3
      have hstep_δ : δ ≤ η * (p e₀ - p e) * (p e₀ + p e - pBar) := by
        have hc_nn : 0 ≤ (1 - Real.exp (-d₀)) ^ 2 * Real.exp (-M') :=
          mul_nonneg (sq_nonneg _) (Real.exp_pos (-M')).le
        have h1 : η * ((E : ℝ)⁻¹) ^ 3 * ((1 - Real.exp (-d₀)) ^ 2 * Real.exp (-M')) ≤
            η * (p e₀ ^ 3 * ((1 - Real.exp (-d₀)) ^ 2 * Real.exp (-M'))) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hη.le) hc_nn
          linarith
        have h2 := mul_le_mul_of_nonneg_left hp_factor hη.le
        dsimp only [δ]; linarith
      have hgeΔ : Δ t ≤ s t e₀ - s t e := Finset.inf'_le _ he
      linarith
    have hex : ∃ T : ℕ, M' < Δ T := by
      by_contra hno
      push_neg at hno
      have hlin : ∀ t : ℕ, d₀ + (t : ℝ) * δ ≤ Δ t := by
        intro t
        induction t with
        | zero => simp [d₀]
        | succ t ih =>
            have hj := hjump t (hno t)
            push_cast; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt ((M' - d₀) / δ)
      have h1 : M' < d₀ + (N : ℝ) * δ := by
        have := (div_lt_iff₀ hδ_pos).mp hN
        linarith
      linarith [hlin N, hno N]
    obtain ⟨T, hT⟩ := hex
    refine ⟨T, fun t ht e he => ?_⟩
    have hΔT : Δ T ≤ Δ t := by
      clear hT
      induction ht with
      | refl => exact le_rfl
      | @step k _ ih => exact ih.trans (hΔ_mono k)
    have hmem : e ∈ Finset.univ.erase e₀ := Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩
    exact (le_max_left M (Δ 0)).trans (hT.le.trans (hΔT.trans (Finset.inf'_le _ hmem)))
  have hcoll : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, 1 - ε ≤ moeRouter (s t) e₀ := by
    intro ε hε
    obtain ⟨T, hT⟩ := hdiv (Real.log ((E : ℝ) / ε))
    refine ⟨T, fun t ht => ?_⟩
    set p := moeRouter (s t)
    have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum hE0 (s t)
    have hZ_pos : 0 < ∑ k : Fin E, Real.exp (s t k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos (s t k)) ⟨e₀, Finset.mem_univ _⟩
    have hrest : ∑ k ∈ Finset.univ.erase e₀, p k ≤ ε := by
      calc ∑ k ∈ Finset.univ.erase e₀, p k
          ≤ ∑ _k ∈ Finset.univ.erase e₀, (ε / (E : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkne : k ≠ e₀ := Finset.ne_of_mem_erase hk
              have hgap := hT t ht k hkne
              have hr : p k = Real.exp (-(s t e₀ - s t k)) * p e₀ := by
                dsimp only [p, moeRouter]; rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
              rw [hr]
              calc Real.exp (-(s t e₀ - s t k)) * p e₀
                  ≤ Real.exp (-(Real.log ((E : ℝ) / ε))) * 1 :=
                      mul_le_mul (Real.exp_le_exp.mpr (by linarith))
                        (moeRouter_le_one hE0 (s t) e₀) (moeRouter_pos hE0 (s t) e₀).le
                        (Real.exp_pos _).le
                _ = ε / (E : ℝ) := by
                      rw [mul_one, Real.exp_neg, Real.exp_log (div_pos hE_pos hε), inv_div]
        _ = ((Finset.univ.erase e₀).card : ℝ) * (ε / (E : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (E : ℝ) * (ε / (E : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_pos hε hE_pos).le
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin E)
        _ = ε := mul_div_cancel₀ ε hE_pos.ne'
    linarith [hp_sum, Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀)]
  refine ⟨hstep, hdiv, hcoll, fun ε hε0 hε1 => ?_⟩
  obtain ⟨T, hT⟩ := hcoll ε hε0
  refine ⟨T, fun t ht => ?_⟩
  exact (moe_aux_loss_variance_and_bounds hE0 (moeRouter (s t))
    (fun k => (moeRouter_pos hE0 (s t) k).le) (moeRouter_sum hE0 (s t))).2.2.2 e₀ ε hε0.le hε1
    (hT t ht)

/-- Reverse KL divergence `D_KL(unif ‖ moeRouter s) = log(∑ exp s_k) - (1/E) ∑ s_k - log E`. -/
noncomputable def moeKL {E : ℕ} (s : Fin E → ℝ) : ℝ :=
  Real.log (∑ k : Fin E, Real.exp (s k)) - (E : ℝ)⁻¹ * (∑ k : Fin E, s k) - Real.log (E : ℝ)

lemma moeKL_eq_avg_neg_log {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    moeKL s = (E : ℝ)⁻¹ * ∑ k : Fin E, -Real.log ((E : ℝ) * moeRouter s k) := by
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hZ_pos : 0 < ∑ k : Fin E, Real.exp (s k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hterm : ∀ k : Fin E,
      -Real.log ((E : ℝ) * moeRouter s k) =
        Real.log (∑ j : Fin E, Real.exp (s j)) - s k - Real.log (E : ℝ) := by
    intro k
    unfold moeRouter
    rw [Real.log_mul hE_pos.ne' (div_pos (Real.exp_pos _) hZ_pos).ne',
      Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold moeKL
  field_simp [hE_pos.ne']

/-- **A37 Theorem 2c (Two-Sided `L₂` / `χ²` Sandwich for MoE Load-Balance KL)**:
For ALL `E ≥ 1` and ALL logits `s : Fin E → ℝ` (letting `p = moeRouter s`):
`(2 E)⁻¹ ∑_k (p_k - 1/E)² ≤ moeKL s ≤ ∑_k (p_k - 1/E)² / p_k`,
with `0 ≤ moeKL s` and `moeKL s = 0 ↔ ∀ k, p_k = 1/E`. -/
theorem moeKL_l2_sandwich {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    let p := moeRouter s
    (2 * (E : ℝ))⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 ≤ moeKL s ∧
    moeKL s ≤ ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 / p k ∧
    0 ≤ moeKL s ∧
    (moeKL s = 0 ↔ ∀ k : Fin E, p k = (E : ℝ)⁻¹) := by
  intro p
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hE_ge1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos hE s
  have hp_sum : ∑ k, p k = 1 := moeRouter_sum hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one hE s
  have hlo : (2 * (E : ℝ))⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 ≤ moeKL s := by
    rw [moeKL_eq_avg_neg_log hE s]
    have hpt : ∀ k : Fin E,
        1 - (E : ℝ) * p k + ((E : ℝ) * p k - 1) ^ 2 / (2 * (E : ℝ) ^ 2) ≤
          -Real.log ((E : ℝ) * p k) := fun k =>
      neg_log_lower_quad (mul_pos hE_pos (hp_pos k))
        (by nlinarith [hp_le1 k]) hE_ge1
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpt k)
    have hlhs : ∑ k : Fin E, (1 - (E : ℝ) * p k + ((E : ℝ) * p k - 1) ^ 2 / (2 * (E : ℝ) ^ 2)) =
        (2 : ℝ)⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 := by
      have hterm : ∀ k : Fin E,
          ((E : ℝ) * p k - 1) ^ 2 / (2 * (E : ℝ) ^ 2) = (2 : ℝ)⁻¹ * (p k - (E : ℝ)⁻¹) ^ 2 :=
        fun k => by field_simp [hE_pos.ne']
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hp_sum, mul_one,
        sub_self, zero_add]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hlhs] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hE_pos.le)
    calc (2 * (E : ℝ))⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2
        = (E : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2) := by
            field_simp [hE_pos.ne']
      _ ≤ (E : ℝ)⁻¹ * ∑ k : Fin E, -Real.log ((E : ℝ) * p k) := hmul
  have hhi : moeKL s ≤ ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 / p k := by
    rw [moeKL_eq_avg_neg_log hE s]
    have hpt : ∀ k : Fin E, -Real.log ((E : ℝ) * p k) ≤ ((E : ℝ) * p k)⁻¹ - 1 := fun k => by
      have hpos : 0 < ((E : ℝ) * p k)⁻¹ := inv_pos.mpr (mul_pos hE_pos (hp_pos k))
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos hpos
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpt k)) (inv_nonneg.mpr hE_pos.le)
    have hchi : (E : ℝ)⁻¹ * ∑ k : Fin E, (((E : ℝ) * p k)⁻¹ - 1) =
        ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 / p k := by
      have hexp : ∀ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 / p k =
          p k - 2 * (E : ℝ)⁻¹ + (E : ℝ)⁻¹ * ((E : ℝ) * p k)⁻¹ := fun k => by
        field_simp [hE_pos.ne', (hp_pos k).ne']; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hE_pos.ne']; ring
    exact hsum.trans_eq hchi
  have hnn : 0 ≤ moeKL s :=
    (mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun k _ => sq_nonneg _)).trans hlo
  refine ⟨hlo, hhi, hnn, ?_⟩
  constructor
  · intro h0
    have hsq0 : ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 = 0 := by
      have hle0 : (2 * (E : ℝ))⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 ≤ 0 := by linarith
      have hge0 : 0 ≤ ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg _
      have hpos : 0 < (2 * (E : ℝ))⁻¹ := inv_pos.mpr (by positivity)
      nlinarith
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (p j - (E : ℝ)⁻¹)).mp
      hsq0 k (Finset.mem_univ k)
    linarith [sq_eq_zero_iff.mp hk]
  · intro hunif
    rw [moeKL_eq_avg_neg_log hE s]
    have h0 : ∑ k : Fin E, -Real.log ((E : ℝ) * p k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hunif k, mul_inv_cancel₀ hE_pos.ne', Real.log_one, neg_zero]
    rw [h0, mul_zero]

/-- **A37 Theorem 2d (Global Non-Collapse & Geometric Convergence of Aux-Loss MoE Routing)**:
For ALL `E ≥ 1`, ALL initial logits `s₀ : Fin E → ℝ`, and ALL step sizes `0 < η ≤ (4 E)⁻¹`,
pure auxiliary-loss GD `s(t+1) = moeRouterStep η 1 0 (s t)` guarantees:
1. Monotone KL descent `moeKL (s (t+1)) ≤ moeKL (s t) - (η E / 2) ∑ p_k (p_k - p̄)²`;
2. Universal non-collapse probability floor `∀ t k, c₀ ≤ moeRouter (s t) k`, where
   `c₀ := ((E : ℝ)⁻¹) ^ E * Real.exp (-(E : ℝ) * moeKL s₀) > 0`;
3. Global geometric convergence `moeKL (s t) ≤ (1 - η E c₀² / 2)^t moeKL s₀` and
   `moeAuxLoss p(t) p(t) - 1 ≤ 2 E² (1 - η E c₀² / 2)^t moeKL s₀`. -/
theorem moe_aux_global_exp_convergence {E : ℕ} (hE : 0 < E) (s₀ : Fin E → ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη_le : η ≤ (4 * (E : ℝ))⁻¹) :
    let s : ℕ → Fin E → ℝ := fun t => (moeRouterStep η 1 0)^[t] s₀
    let c₀ : ℝ := ((E : ℝ)⁻¹) ^ E * Real.exp (-(E : ℝ) * moeKL s₀)
    0 < c₀ ∧ 0 ≤ 1 - η * (E : ℝ) * c₀ ^ 2 / 2 ∧
    (∀ t, moeKL (s (t + 1)) ≤ moeKL (s t) -
      (η * (E : ℝ) / 2) * ∑ k : Fin E, moeRouter (s t) k *
        (moeRouter (s t) k - ∑ j : Fin E, moeRouter (s t) j * moeRouter (s t) j) ^ 2) ∧
    (∀ t k, c₀ ≤ moeRouter (s t) k) ∧
    (∀ t, moeKL (s t) ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀) ∧
    (∀ t, moeAuxLoss (moeRouter (s t)) (moeRouter (s t)) - 1 ≤
      2 * (E : ℝ) ^ 2 * (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀) := by
  intro s c₀
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hE_ge1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    have h1 : ((E : ℝ)⁻¹) ^ E ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hE_ge1)
    have h2 : Real.exp (-(E : ℝ) * moeKL s₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(moeKL_l2_sandwich hE s₀).2.2.1])
    nlinarith [pow_nonneg (inv_nonneg.mpr hE_pos.le) E, Real.exp_pos (-(E : ℝ) * moeKL s₀)]
  have hrate_nn : 0 ≤ 1 - η * (E : ℝ) * c₀ ^ 2 / 2 := by
    have hηE : η * (E : ℝ) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right hη_le hE_pos.le
      have hsimp : (4 * (E : ℝ))⁻¹ * (E : ℝ) = 1 / 4 := by field_simp [hE_pos.ne']
      linarith
    have hc2 : c₀ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hdrop_one : ∀ u : Fin E → ℝ,
      let p := moeRouter u
      let pBar := ∑ j : Fin E, p j * p j
      moeKL (moeRouterStep η 1 0 u) ≤ moeKL u -
        (η * (E : ℝ) / 2) * ∑ k : Fin E, p k * (p k - pBar) ^ 2 := by
    intro u p pBar
    have hp_pos : ∀ k, 0 < p k := moeRouter_pos hE u
    have hp_sum : ∑ k, p k = 1 := moeRouter_sum hE u
    have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one hE u
    have hpBar_nn : 0 ≤ pBar := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hpBar_le1 : pBar ≤ 1 := by
      calc pBar = ∑ j, p j * p j := rfl
        _ ≤ ∑ j, p j * 1 := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hp_le1 j) (hp_pos j).le
        _ = 1 := by simpa using hp_sum
    set g : Fin E → ℝ := fun k => (E : ℝ) * p k * (p k - pBar)
    have hstep_eq : moeRouterStep η 1 0 u = fun k => u k - η * g k := by
      ext k; simp [moeRouterStep, g, p, pBar]; ring
    have hg_sum0 : ∑ k : Fin E, g k = 0 := by
      dsimp only [g]
      have h1 : ∀ k : Fin E, (E : ℝ) * p k * (p k - pBar) =
          (E : ℝ) * (p k * p k - pBar * p k) := fun k => by ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
      dsimp only [pBar]; ring
    have hvar_id : ∑ k : Fin E, p k * (p k - pBar) ^ 2 =
        ∑ k : Fin E, p k * (p k * (p k - pBar)) := by
      have hl : ∑ k : Fin E, p k * (p k - pBar) ^ 2 =
          (∑ k : Fin E, p k * p k * p k) - 2 * pBar * (∑ k : Fin E, p k * p k) +
            pBar ^ 2 * (∑ k : Fin E, p k) := by
        have h : ∀ k : Fin E, p k * (p k - pBar) ^ 2 =
            p k * p k * p k - 2 * pBar * (p k * p k) + pBar ^ 2 * p k := fun k => by ring
        simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hr : ∑ k : Fin E, p k * (p k * (p k - pBar)) =
          (∑ k : Fin E, p k * p k * p k) - pBar * (∑ k : Fin E, p k * p k) := by
        have h : ∀ k : Fin E, p k * (p k * (p k - pBar)) =
            p k * p k * p k - pBar * (p k * p k) := fun k => by ring
        simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hl, hr, hp_sum]; dsimp only [pBar]; ring
    have hpg : ∑ k : Fin E, p k * g k = (E : ℝ) * ∑ k : Fin E, p k * (p k - pBar) ^ 2 := by
      rw [hvar_id, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [g]; ring
    have hpg2 : ∑ k : Fin E, p k * g k ^ 2 ≤
        (E : ℝ) ^ 2 * ∑ k : Fin E, p k * (p k - pBar) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hp2_le1 : p k ^ 2 ≤ 1 := by nlinarith [hp_pos k, hp_le1 k]
      have heq : p k * g k ^ 2 = (E : ℝ) ^ 2 * p k ^ 2 * (p k * (p k - pBar) ^ 2) := by
        dsimp only [g]; ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_right hp2_le1 (mul_nonneg (hp_pos k).le (sq_nonneg (p k - pBar)))
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (E : ℝ))
      linarith
    have hZ_pos : 0 < ∑ k : Fin E, Real.exp (u k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos (u k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
    have hdiff_kl : moeKL (moeRouterStep η 1 0 u) - moeKL u =
        Real.log (∑ k : Fin E, p k * Real.exp (-η * g k)) := by
      rw [hstep_eq]
      unfold moeKL
      have havg : ∑ k : Fin E, (u k - η * g k) = ∑ k : Fin E, u k := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hg_sum0, mul_zero, sub_zero]
      have hsum_eq : ∑ k : Fin E, p k * Real.exp (-η * g k) =
          (∑ k : Fin E, Real.exp (u k - η * g k)) / (∑ k : Fin E, Real.exp (u k)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [p, moeRouter]
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      have hZ'_pos : 0 < ∑ k : Fin E, Real.exp (u k - η * g k) :=
        Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
      rw [havg, hsum_eq, Real.log_div hZ'_pos.ne' hZ_pos.ne']
      ring
    have hexp_sum_le : ∑ k : Fin E, p k * Real.exp (-η * g k) ≤
        1 - η * (∑ k : Fin E, p k * g k) + 2 * η ^ 2 * (∑ k : Fin E, p k * g k ^ 2) := by
      calc ∑ k : Fin E, p k * Real.exp (-η * g k)
          ≤ ∑ k : Fin E, p k * (1 + (-η * g k) + 2 * (-η * g k) ^ 2) := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp_pos k).le
              refine exp_le_quad_of_le_half ?_
              have hg_lb : -(E : ℝ) ≤ g k := by
                have hpk_m : -1 ≤ p k - pBar := by linarith [hp_pos k, hpBar_le1]
                have hEp_nn : 0 ≤ (E : ℝ) * p k := mul_nonneg hE_pos.le (hp_pos k).le
                have h1 : -((E : ℝ) * p k) ≤ (E : ℝ) * p k * (p k - pBar) := by
                  have := mul_le_mul_of_nonneg_left hpk_m hEp_nn; linarith
                have h2 : (E : ℝ) * p k ≤ (E : ℝ) := by
                  have := mul_le_mul_of_nonneg_left (hp_le1 k) hE_pos.le; linarith
                dsimp only [g]; linarith
              have hηE : η * (E : ℝ) ≤ 1 / 4 := by
                have := mul_le_mul_of_nonneg_right hη_le hE_pos.le
                have hsimp : (4 * (E : ℝ))⁻¹ * (E : ℝ) = 1 / 4 := by field_simp [hE_pos.ne']
                linarith
              have hneg : -η * g k ≤ η * (E : ℝ) := by
                have := mul_le_mul_of_nonneg_left hg_lb hη0.le; linarith
              linarith
        _ = (∑ k, p k) - η * (∑ k, p k * g k) + 2 * η ^ 2 * (∑ k, p k * g k ^ 2) := by
              have h : ∀ k : Fin E, p k * (1 + (-η * g k) + 2 * (-η * g k) ^ 2) =
                  p k - η * (p k * g k) + 2 * η ^ 2 * (p k * g k ^ 2) := fun k => by ring
              simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 1 - η * (∑ k, p k * g k) + 2 * η ^ 2 * (∑ k, p k * g k ^ 2) := by rw [hp_sum]
    have hlog_pos : 0 < ∑ k : Fin E, p k * Real.exp (-η * g k) :=
      Finset.sum_pos (fun k _ => mul_pos (hp_pos k) (Real.exp_pos _)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
    have hlog_le : Real.log (∑ k : Fin E, p k * Real.exp (-η * g k)) ≤
        -η * (∑ k : Fin E, p k * g k) + 2 * η ^ 2 * (∑ k : Fin E, p k * g k ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos, hexp_sum_le]
    have hηE : η * (E : ℝ) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right hη_le hE_pos.le
      have hsimp : (4 * (E : ℝ))⁻¹ * (E : ℝ) = 1 / 4 := by field_simp [hE_pos.ne']
      linarith
    have hvar_nn : 0 ≤ ∑ k : Fin E, p k * (p k - pBar) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hp_pos k).le (sq_nonneg _)
    have hquad_le : 2 * η ^ 2 * (∑ k : Fin E, p k * g k ^ 2) ≤
        2 * η ^ 2 * ((E : ℝ) ^ 2 * ∑ k : Fin E, p k * (p k - pBar) ^ 2) :=
      mul_le_mul_of_nonneg_left hpg2 (by positivity)
    have hcoeff_le : 2 * (η * (E : ℝ)) ^ 2 ≤ η * (E : ℝ) / 2 := by
      have hηE_nn : 0 ≤ η * (E : ℝ) := mul_nonneg hη0.le hE_pos.le
      nlinarith
    have hterm_le : 2 * η ^ 2 * (E : ℝ) ^ 2 * (∑ k : Fin E, p k * (p k - pBar) ^ 2) ≤
        (η * (E : ℝ) / 2) * (∑ k : Fin E, p k * (p k - pBar) ^ 2) := by
      have heq : 2 * η ^ 2 * (E : ℝ) ^ 2 = 2 * (η * (E : ℝ)) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoeff_le hvar_nn
    have hpg_lin : η * (∑ k : Fin E, p k * g k) =
        η * (E : ℝ) * (∑ k : Fin E, p k * (p k - pBar) ^ 2) := by rw [hpg]; ring
    have hquad_lin : 2 * η ^ 2 * (∑ k : Fin E, p k * g k ^ 2) ≤
        2 * η ^ 2 * (E : ℝ) ^ 2 * (∑ k : Fin E, p k * (p k - pBar) ^ 2) := by
      linarith [hquad_le]
    have hsub_le : moeKL (moeRouterStep η 1 0 u) - moeKL u ≤
        -(η * (E : ℝ) / 2) * (∑ k : Fin E, p k * (p k - pBar) ^ 2) := by
      linarith [hdiff_kl, hlog_le, hpg_lin, hquad_lin, hterm_le]
    linarith [hsub_le]
  have hdesc : ∀ t, moeKL (s (t + 1)) ≤ moeKL (s t) -
      (η * (E : ℝ) / 2) * ∑ k : Fin E, moeRouter (s t) k *
        (moeRouter (s t) k - ∑ j : Fin E, moeRouter (s t) j * moeRouter (s t) j) ^ 2 := fun t => by
    have hs_succ : s (t + 1) = moeRouterStep η 1 0 (s t) := Function.iterate_succ_apply' _ t s₀
    rw [hs_succ]; exact hdrop_one (s t)
  have hkl_le_0 : ∀ t, moeKL (s t) ≤ moeKL s₀ := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
        have hnn : 0 ≤ (η * (E : ℝ) / 2) * ∑ k : Fin E, moeRouter (s t) k *
            (moeRouter (s t) k - ∑ j : Fin E, moeRouter (s t) j * moeRouter (s t) j) ^ 2 :=
          mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k _ => mul_nonneg (moeRouter_pos hE (s t) k).le (sq_nonneg _))
        linarith [hdesc t]
  have hfloor : ∀ t k, c₀ ≤ moeRouter (s t) k := by
    intro t k
    have havg := moeKL_eq_avg_neg_log hE (s t)
    have hsum_eq : ∑ j : Fin E, -Real.log ((E : ℝ) * moeRouter (s t) j) = (E : ℝ) * moeKL (s t) := by
      rw [havg]; field_simp [hE_pos.ne']
    have hcard_eq : ((Finset.univ.erase k).card : ℝ) = ((E - 1 : ℕ) : ℝ) := by
      congr 1
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hrest_ge : -(((E - 1 : ℕ) : ℝ) * Real.log (E : ℝ)) ≤
        ∑ j ∈ Finset.univ.erase k, (-Real.log ((E : ℝ) * moeRouter (s t) j)) := by
      calc -(((E - 1 : ℕ) : ℝ) * Real.log (E : ℝ))
          = ∑ _j ∈ Finset.univ.erase k, (-Real.log (E : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]; ring
        _ ≤ ∑ j ∈ Finset.univ.erase k, (-Real.log ((E : ℝ) * moeRouter (s t) j)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hEp_le : (E : ℝ) * moeRouter (s t) j ≤ (E : ℝ) := by
                have := mul_le_mul_of_nonneg_left (moeRouter_le_one hE (s t) j) hE_pos.le
                linarith
              exact neg_le_neg (Real.log_le_log (mul_pos hE_pos (moeRouter_pos hE (s t) j)) hEp_le)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j => -Real.log ((E : ℝ) * moeRouter (s t) j)) (Finset.mem_univ k)
    have hEkl_le : (E : ℝ) * moeKL (s t) ≤ (E : ℝ) * moeKL s₀ :=
      mul_le_mul_of_nonneg_left (hkl_le_0 t) hE_pos.le
    have hlog_ge : -(((E - 1 : ℕ) : ℝ) * Real.log (E : ℝ)) + (-(E : ℝ) * moeKL s₀) ≤
        Real.log ((E : ℝ) * moeRouter (s t) k) := by
      linarith [hEkl_le, hsum_eq, hsplit, hrest_ge]
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (mul_pos hE_pos (moeRouter_pos hE (s t) k)), Real.exp_add] at hexp
    have hpow : Real.exp (-(((E - 1 : ℕ) : ℝ) * Real.log (E : ℝ))) = ((E : ℝ)⁻¹) ^ (E - 1) := by
      rw [show -(((E - 1 : ℕ) : ℝ) * Real.log (E : ℝ)) = ((E - 1 : ℕ) : ℝ) * (-Real.log (E : ℝ))
            by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log hE_pos]
    rw [hpow] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hE_pos.le)
    have hlhs : (E : ℝ)⁻¹ * (((E : ℝ)⁻¹) ^ (E - 1) * Real.exp (-(E : ℝ) * moeKL s₀)) = c₀ := by
      dsimp only [c₀]
      have hEpow : (E : ℝ)⁻¹ * ((E : ℝ)⁻¹) ^ (E - 1) = ((E : ℝ)⁻¹) ^ E := by
        rw [← pow_succ', show E - 1 + 1 = E by omega]
      rw [← mul_assoc, hEpow]
    have hrhs : (E : ℝ)⁻¹ * ((E : ℝ) * moeRouter (s t) k) = moeRouter (s t) k := by
      field_simp [hE_pos.ne']
    linarith
  have hkl_exp : ∀ t, moeKL (s t) ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀ := by
    intro t
    induction t with
    | zero =>
        have hs0 : s 0 = s₀ := rfl
        rw [hs0, pow_zero, one_mul]
    | succ t ih =>
        have hstep_drop : ∀ (u : Fin E → ℝ),
            (∀ k, c₀ ≤ moeRouter u k) →
            moeKL u - (η * (E : ℝ) / 2) * ∑ k : Fin E, moeRouter u k *
              (moeRouter u k - ∑ j : Fin E, moeRouter u j * moeRouter u j) ^ 2 ≤
            (1 - η * (E : ℝ) * c₀ ^ 2 / 2) * moeKL u := by
          intro u hfl
          have hp_sum : ∑ k, moeRouter u k = 1 := moeRouter_sum hE u
          have hEcancel : (E : ℝ) * (E : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hE_pos.ne'
          set q := moeRouter u
          set qBar := ∑ j : Fin E, q j * q j
          have hmean : ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2 ≤
              ∑ k : Fin E, (q k - qBar) ^ 2 := by
            have hid : ∑ k : Fin E, (q k - qBar) ^ 2 =
                ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2 + (E : ℝ) * ((E : ℝ)⁻¹ - qBar) ^ 2 := by
              have h : ∀ k : Fin E, (q k - qBar) ^ 2 =
                  (q k - (E : ℝ)⁻¹) ^ 2 + 2 * ((E : ℝ)⁻¹ - qBar) * (q k - (E : ℝ)⁻¹) +
                    ((E : ℝ)⁻¹ - qBar) ^ 2 := fun k => by ring
              simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
                hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                hEcancel, sub_self, mul_zero, add_zero]
            have hnn : 0 ≤ (E : ℝ) * ((E : ℝ)⁻¹ - qBar) ^ 2 :=
              mul_nonneg hE_pos.le (sq_nonneg _)
            linarith
          have hvar_ge : c₀ * ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2 ≤
              ∑ k : Fin E, q k * (q k - qBar) ^ 2 := by
            calc c₀ * ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2
                ≤ c₀ * ∑ k : Fin E, (q k - qBar) ^ 2 :=
                    mul_le_mul_of_nonneg_left hmean hc₀_pos.le
              _ = ∑ k : Fin E, c₀ * (q k - qBar) ^ 2 := Finset.mul_sum _ _ _
              _ ≤ ∑ k : Fin E, q k * (q k - qBar) ^ 2 :=
                    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hfl k) (sq_nonneg _)
          have hkl_le_var : c₀ * moeKL u ≤ ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2 := by
            have hchi := (moeKL_l2_sandwich hE u).2.1
            calc c₀ * moeKL u
                ≤ c₀ * ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2 / q k :=
                    mul_le_mul_of_nonneg_left hchi hc₀_pos.le
              _ = ∑ k : Fin E, c₀ * ((q k - (E : ℝ)⁻¹) ^ 2 / q k) := Finset.mul_sum _ _ _
              _ ≤ ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2 := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    rw [mul_div_assoc', div_le_iff₀ (moeRouter_pos hE u k), mul_comm c₀]
                    exact mul_le_mul_of_nonneg_left (hfl k) (sq_nonneg _)
          have hc2_kl : c₀ ^ 2 * moeKL u ≤ ∑ k : Fin E, q k * (q k - qBar) ^ 2 := by
            calc c₀ ^ 2 * moeKL u = c₀ * (c₀ * moeKL u) := by ring
              _ ≤ c₀ * ∑ k : Fin E, (q k - (E : ℝ)⁻¹) ^ 2 :=
                    mul_le_mul_of_nonneg_left hkl_le_var hc₀_pos.le
              _ ≤ ∑ k : Fin E, q k * (q k - qBar) ^ 2 := hvar_ge
          have hmul := mul_le_mul_of_nonneg_left hc2_kl
            (show 0 ≤ η * (E : ℝ) / 2 by positivity)
          linarith
        have h1step : moeKL (s (t + 1)) ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) * moeKL (s t) :=
          (hdesc t).trans (hstep_drop (s t) (hfloor t))
        rw [pow_succ']
        calc moeKL (s (t + 1))
            ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) * moeKL (s t) := h1step
          _ ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) * ((1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀) :=
                mul_le_mul_of_nonneg_left ih hrate_nn
          _ = (1 - η * (E : ℝ) * c₀ ^ 2 / 2) * (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀ := by
                ring
  refine ⟨hc₀_pos, hrate_nn, hdesc, hfloor, hkl_exp, fun t => ?_⟩
  have hvar := (moe_aux_loss_variance_and_bounds hE (moeRouter (s t))
    (fun k => (moeRouter_pos hE (s t) k).le) (moeRouter_sum hE (s t))).1
  have hlo := (moeKL_l2_sandwich hE (s t)).1
  have hl2 : ∑ k : Fin E, (moeRouter (s t) k - (E : ℝ)⁻¹) ^ 2 ≤ 2 * (E : ℝ) * moeKL (s t) := by
    have := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 * (E : ℝ) by positivity)
    have hsimp : 2 * (E : ℝ) * ((2 * (E : ℝ))⁻¹ *
        ∑ k : Fin E, (moeRouter (s t) k - (E : ℝ)⁻¹) ^ 2) =
        ∑ k : Fin E, (moeRouter (s t) k - (E : ℝ)⁻¹) ^ 2 := by field_simp [hE_pos.ne']
    linarith
  have hmul1 : (E : ℝ) * ∑ k : Fin E, (moeRouter (s t) k - (E : ℝ)⁻¹) ^ 2 ≤
      2 * (E : ℝ) ^ 2 * moeKL (s t) := by
    have := mul_le_mul_of_nonneg_left hl2 hE_pos.le; linarith
  have hmul2 : 2 * (E : ℝ) ^ 2 * moeKL (s t) ≤
      2 * (E : ℝ) ^ 2 * ((1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀) :=
    mul_le_mul_of_nonneg_left (hkl_exp t) (by positivity)
  linarith [hvar, hmul1, hmul2]

/-- **A37 Theorem 2e (Starved-Expert Revival Under Auxiliary Load-Balancing Loss)**:
For ALL `E ≥ 2`, ANY bounded task reward `r` (`∀ i j, r i - r j ≤ R`, `0 ≤ R`), ALL `lam > 2 R`,
and ALL `η > 0`, ANY starved expert with `moeRouter s j ≤ (2 E)⁻¹` strictly increases its logit. -/
theorem moe_aux_starved_expert_revival {E : ℕ} (hE : 2 ≤ E) {η lam R : ℝ}
    (hη : 0 < η) (hR : 0 ≤ R) (hlam : 2 * R < lam)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (j : Fin E) (hstarve : moeRouter s j ≤ (2 * (E : ℝ))⁻¹) :
    s j + η * moeRouter s j * (lam / 2 - R) ≤ moeRouterStep η lam r s j ∧
    s j < moeRouterStep η lam r s j := by
  have hE0 : 0 < E := by omega
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE0
  set p := moeRouter s
  set rBar := ∑ k : Fin E, p k * r k
  set pBar := ∑ k : Fin E, p k * p k
  have hp_pos : 0 < p j := moeRouter_pos hE0 s j
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum hE0 s
  have haux_ge : 1 ≤ (E : ℝ) * pBar := by
    simpa [moeAuxLoss, pBar] using
      (moe_aux_loss_variance_and_bounds hE0 p (fun k => (moeRouter_pos hE0 s k).le) hp_sum).2.1
  have hr_ge : -R ≤ r j - rBar := by
    have hsum_le : rBar - r j ≤ R := by
      calc rBar - r j = ∑ k : Fin E, p k * (r k - r j) := by
            dsimp only [rBar]
            have h1 : ∀ k, p k * (r k - r j) = p k * r k - p k * r j := fun k => by ring
            simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
        _ ≤ ∑ k : Fin E, p k * R :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrange k j) (moeRouter_pos hE0 s k).le
        _ = R := by rw [← Finset.sum_mul, hp_sum, one_mul]
    linarith
  have hEpj : (E : ℝ) * p j ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hstarve hE_pos.le
    have hsimp : (E : ℝ) * (2 * (E : ℝ))⁻¹ = 1 / 2 := by field_simp [hE_pos.ne']
    linarith
  have hstep : moeRouterStep η lam r s j =
      s j + η * p j * ((r j - rBar) + lam * ((E : ℝ) * pBar - (E : ℝ) * p j)) := by
    dsimp only [moeRouterStep, p, rBar, pBar]; ring
  rw [hstep]
  have hcoeff : lam / 2 - R ≤ (r j - rBar) + lam * ((E : ℝ) * pBar - (E : ℝ) * p j) := by
    nlinarith [hlam, hR, haux_ge, hEpj, hr_ge]
  have h1 : s j + η * p j * (lam / 2 - R) ≤
      s j + η * p j * ((r j - rBar) + lam * ((E : ℝ) * pBar - (E : ℝ) * p j)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoeff (mul_pos hη hp_pos).le)
  have hpos : 0 < η * p j * (lam / 2 - R) := mul_pos (mul_pos hη hp_pos) (by linarith)
  exact ⟨h1, by linarith⟩

/-- **A37 Theorem 2f (Stationary MoE Load-Balance Dispersion & Non-Starvation Bound)**:
At ANY stationary point `moeRouterStep η lam r s = s` (`E ≥ 1, η > 0, lam > 0`, reward range `≤ R`):
1. Non-starvation floor: `∀ e, (1 - R / lam) * E⁻¹ ≤ moeRouter s e`;
2. Dispersion bound: `∀ i j, moeRouter s i - moeRouter s j ≤ R / (lam * E)`. -/
theorem moe_aux_stationary_balance {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (_hR : 0 ≤ R)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (hstat : moeRouterStep η lam r s = s) :
    (∀ e : Fin E, (1 - R / lam) * (E : ℝ)⁻¹ ≤ moeRouter s e) ∧
    (∀ i j : Fin E, moeRouter s i - moeRouter s j ≤ R / (lam * (E : ℝ))) := by
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  set p := moeRouter s
  set rBar := ∑ k : Fin E, p k * r k
  set pBar := ∑ k : Fin E, p k * p k
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum hE s
  have heq : ∀ e : Fin E, r e - rBar = lam * (E : ℝ) * (p e - pBar) := fun e => by
    have h0 := congrFun hstat e
    dsimp only [moeRouterStep, p, rBar, pBar] at h0
    have hp_pos : 0 < p e := moeRouter_pos hE s e
    have hmul : η * p e * ((r e - rBar) - lam * (E : ℝ) * (p e - pBar)) = 0 := by linarith
    have := (mul_eq_zero.mp hmul).resolve_left (mul_pos hη hp_pos).ne'
    linarith
  have haux_ge : 1 ≤ (E : ℝ) * pBar := by
    simpa [moeAuxLoss, pBar] using
      (moe_aux_loss_variance_and_bounds hE p (fun k => (moeRouter_pos hE s k).le) hp_sum).2.1
  refine ⟨fun e => ?_, fun i j => ?_⟩
  · have hr_ge : -R ≤ r e - rBar := by
      have hsum_le : rBar - r e ≤ R := by
        calc rBar - r e = ∑ k : Fin E, p k * (r k - r e) := by
              dsimp only [rBar]
              have h1 : ∀ k, p k * (r k - r e) = p k * r k - p k * r e := fun k => by ring
              simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
          _ ≤ ∑ k : Fin E, p k * R :=
                Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_left (hrange k e) (moeRouter_pos hE s k).le
          _ = R := by rw [← Finset.sum_mul, hp_sum, one_mul]
      linarith
    have h1 : -R ≤ lam * (E : ℝ) * (p e - pBar) := by linarith [heq e]
    have h2 : (lam - R) * (E : ℝ)⁻¹ ≤ lam * p e := by
      have hlam_aux : lam ≤ lam * ((E : ℝ) * pBar) := by
        have := mul_le_mul_of_nonneg_left haux_ge hlam.le; linarith
      have hmul : lam - R ≤ lam * ((E : ℝ) * p e) := by linarith [h1, hlam_aux]
      have := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hE_pos.le)
      have hl : lam * ((E : ℝ) * p e) * (E : ℝ)⁻¹ = lam * p e := by field_simp [hE_pos.ne']
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlam.le)
    have hl : lam⁻¹ * ((lam - R) * (E : ℝ)⁻¹) = (1 - R / lam) * (E : ℝ)⁻¹ := by
      field_simp [hlam.ne', hE_pos.ne']
    have hr : lam⁻¹ * (lam * p e) = p e := by field_simp [hlam.ne']
    linarith
  · have hdiff : r i - r j = lam * (E : ℝ) * (p i - p j) := by linarith [heq i, heq j]
    have hle : lam * (E : ℝ) * (p i - p j) ≤ R := by linarith [hrange i j]
    exact (le_div_iff₀ (mul_pos hlam hE_pos)).mpr (by linarith)

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **A37 Witness 1 (Selective-SSM Separation: Nilpotent Explosion vs. Common Lyapunov vs. DeltaNet)**:
1. Nilpotent non-commuting `A₀, A₁` (`ρ = 0`) explode at `t = 10` to squared norm `16^5 = 1048576`;
2. Non-commuting `A₀ = ![![0, 2], ![0, 0]]`, `A₁ = ![![1/4, 5/4], ![0, 0]]` both have
   `‖A_t e₁‖₂ > 1` (naive `SpecLe < 1` fails!), yet share `P = diag(1, 16)` giving uniform
   `SpecLe (selProd (A ∘ σ) j t) (4 * (1/2)^(t-j))` for ALL switching sequences `σ`;
3. 2D DeltaNet with `k = ![1, 0]` (`α = 1/2`): `β = 1` erases `![1, 0]` and retains `![0, 1]` at `1/2`,
   while `β = 2` reflects `![1, 0]` to `![-1/2, 0]`, both with `SpecLe ≤ 1/2`. -/
theorem a37_selective_ssm_witness :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![1/4, 5/4], ![0, 0]]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i => if i = 0 then B₀ else B₁
    (dotProduct ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0])
      ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0]) = 1048576) ∧
    (B₀ * B₁ ≠ B₁ * B₀ ∧
      1 < dotProduct (B₀.mulVec ![0, 1]) (B₀.mulVec ![0, 1]) ∧
      1 < dotProduct (B₁.mulVec ![0, 1]) (B₁.mulVec ![0, 1]) ∧
      ∀ (σ : ℕ → Fin 2) (j t : ℕ), j ≤ t →
        SpecLe (selProd (fun m => B (σ m)) j t) (4 * (1 / 2 : ℝ) ^ (t - j))) ∧
    (SpecLe (deltaNetMat (1 / 2) 1 ![1, 0]) (1 / 2) ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![1, 0] = 0 ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![0, 1] = ![0, 1 / 2] ∧
      (deltaNetMat (1 / 2) 2 ![1, 0]).mulVec ![1, 0] = ![-1 / 2, 0]) := by
  intro B₀ B₁ B
  refine ⟨?_, ?_, ?_⟩
  · have h := (spectral_radius_lt_one_noncommuting_explosion.2.2.2 5).2
    norm_num at h ⊢
    exact h
  · set P : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 16]]
    have hP_eval : ∀ v : Fin 2 → ℝ, dotProduct v (P.mulVec v) = v 0 ^ 2 + 16 * v 1 ^ 2 := by
      intro v; simp [P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hvv : ∀ v : Fin 2 → ℝ, dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := by
      intro v; simp [dotProduct, Fin.sum_univ_two]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simp [B₀, B₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
    · simp [B₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    · simp [B₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    · intro σ j t hjt
      have hlyap := (selSSM_common_lyapunov_stability (fun m => B (σ m)) P
        (m := 1) (M := 16) (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun v => by rw [hP_eval, hvv]; nlinarith [sq_nonneg (v 1)])
        (fun v => by rw [hP_eval, hvv]; nlinarith [sq_nonneg (v 0)])
        (fun m v => by
          rw [hP_eval, hP_eval]
          by_cases hσ : σ m = 0
          · simp [hσ, B, B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
          · simp [hσ, B, B₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (3 * v 0 - 5 * v 1)])).1 j t hjt
      have hsqrt : Real.sqrt ((16 : ℝ) / 1) = 4 := by
        rw [show (16 : ℝ) / 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [hsqrt] at hlyap
  · have hk1 : dotProduct (![1, 0] : Fin 2 → ℝ) ![1, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hkv : dotProduct (![1, 0] : Fin 2 → ℝ) ![0, 1] = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hd1 := deltaNet_specLe_and_action (α := 1 / 2) (β := 1) ![1, 0]
      (by norm_num) (by norm_num) (by norm_num) hk1.le
    have hd2 := deltaNet_specLe_and_action (α := 1 / 2) (β := 2) ![1, 0]
      (by norm_num) (by norm_num) (by norm_num) hk1.le
    refine ⟨hd1.1, ?_, ?_, ?_⟩
    · rw [hd1.2.2 hk1]; ext i; fin_cases i <;> simp
    · rw [hd1.2.1 ![0, 1] hkv]; ext i; fin_cases i <;> simp
    · rw [hd2.2.2 hk1]; ext i; fin_cases i <;> (simp; try norm_num)

/-- **A37 Witness 2 (`E = 2` Learned MoE Routing Dichotomy)**:
Starting from `s₀ = ![1, 0]`:
1. Without auxiliary loss (`η = 1`), self-reinforcing GD collapses `p₀(t) → 1` and `moeAuxLoss → 2`;
2. With auxiliary loss (`η = 1/8`), GD converges geometrically to uniform `p = (1/2, 1/2)` and
   `moeAuxLoss → 1`, preserving a strictly positive floor `c₀ > 0`;
3. Against task reward `r = ![1, 0]` (`R = 1`) with `lam = 3 > 2 R`, starved expert `1` at
   `s = ![2, 0]` satisfies `p₁ ≤ 1/4` and strictly increases under `moeRouterStep`, while any
   stationary point guarantees `p_e ≥ 1/3` and `p_i - p_j ≤ 1/6`. -/
theorem a37_learned_moe_witness :
    let c₀ : ℝ := ((2 : ℝ)⁻¹) ^ 2 * Real.exp (-2 * moeKL (![1, 0] : Fin 2 → ℝ))
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T,
        1 - ε ≤ moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]) 0 ∧
        2 * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))
          (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))) ∧
    (0 < c₀ ∧ ∀ t : ℕ,
      moeKL ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]) ≤
        (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ) ∧
      moeAuxLoss (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]))
        (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0])) - 1 ≤
        8 * (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ)) ∧
    (moeRouter (![2, 0] : Fin 2 → ℝ) 1 ≤ (4 : ℝ)⁻¹ ∧
      (![2, 0] : Fin 2 → ℝ) 1 < moeRouterStep (1 / 10) 3 ![1, 0] ![2, 0] 1 ∧
      ∀ s : Fin 2 → ℝ, moeRouterStep (1 / 10) 3 ![1, 0] s = s →
        (∀ e : Fin 2, (1 / 3 : ℝ) ≤ moeRouter s e) ∧
        (∀ i j : Fin 2, moeRouter s i - moeRouter s j ≤ (1 / 6 : ℝ))) := by
  intro c₀
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε0 hε1
    have hlead : ∀ e : Fin 2, e ≠ 0 → (![1, 0] : Fin 2 → ℝ) e < (![1, 0] : Fin 2 → ℝ) 0 := by
      intro e he; fin_cases e
      · exact absurd rfl he
      · norm_num
    have hc := moe_no_aux_self_reinforcing_collapse (E := 2) le_rfl (by norm_num : (0 : ℝ) < 1)
      ![1, 0] 0 hlead
    obtain ⟨T₁, hT₁⟩ := hc.2.2.1 ε hε0
    obtain ⟨T₂, hT₂⟩ := hc.2.2.2 ε hε0 hε1
    refine ⟨max T₁ T₂, fun t ht => ⟨hT₁ t (le_trans (le_max_left _ _) ht), ?_⟩⟩
    simpa using hT₂ t (le_trans (le_max_right _ _) ht)
  · have haux := moe_aux_global_exp_convergence (E := 2) (by norm_num) ![1, 0]
      (η := 1 / 8) (by norm_num) (by norm_num)
    refine ⟨haux.1, fun t => ?_⟩
    have h1 := haux.2.2.2.2.1 t
    have h2 := haux.2.2.2.2.2 t
    dsimp only [c₀] at h1 h2 ⊢
    simp only [neg_mul] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring))⟩
  · have hp1 : moeRouter (![2, 0] : Fin 2 → ℝ) 1 ≤ (4 : ℝ)⁻¹ := by
      unfold moeRouter
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
      have he2 : 4 ≤ Real.exp 2 := by
        have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrange : ∀ i j : Fin 2, (![1, 0] : Fin 2 → ℝ) i - (![1, 0] : Fin 2 → ℝ) j ≤ 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num
    have hrev := (moe_aux_starved_expert_revival (E := 2) le_rfl
      (η := 1 / 10) (lam := 3) (R := 1) (by norm_num) (by norm_num) (by norm_num)
      ![1, 0] ![2, 0] hrange 1 (by norm_num at hp1 ⊢; exact hp1)).2
    refine ⟨hp1, hrev, fun s hs => ?_⟩
    have hb := moe_aux_stationary_balance (E := 2) (by norm_num)
      (η := 1 / 10) (lam := 3) (R := 1) (by norm_num) (by norm_num) (by norm_num)
      ![1, 0] s hrange hs
    refine ⟨fun e => ?_, fun i j => ?_⟩
    · have := hb.1 e; norm_num at this ⊢; exact this
    · have := hb.2 i j; norm_num at this ⊢; exact this

end TheoryLab.NNSubRiemannian.A37
