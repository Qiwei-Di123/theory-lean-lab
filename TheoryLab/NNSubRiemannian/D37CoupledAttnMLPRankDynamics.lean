import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D03SphericalAlignmentAndCollapse
import TheoryLab.NNSubRiemannian.A06PrePostNormAndRankBalance

/-!
# D37 (`D-2` | `D03 × A06`):
# Coupled Multi-Layer Attention + Residual MLP Token Rank Dynamics, Softmax Cubic Collapse & Trained Conservation

Advances `FRAMEWORK.md` **`D-2`** (*"Rayleigh-Oja, Dobrushin contraction, `α = 1/L` floor, Simplex ETF;
open: coupled trained attention+MLP multi-layer dynamics"*), directly reusing `D03` (`tokenMean`,
`tokenVar`, `pairwise_sq_norm_sum_eq_four_T_var`) and `A06` (`attnApply`, `tokenVar_le_centered_at`,
`nonsym_l2_var_contraction`, `sqrt_two_tokenVar_add_ge`, `abs_tanh_sub_le`):

1. **`tokenStd` `L²` Seminorm & Lipschitz / Co-Expansive Propagation API**:
   - `tokenStd x = √(2 tokenVar x)` with exact scaling, forward/reverse triangle inequalities,
     Lipschitz upper bound, and anti-Lipschitz / co-expansive lower bound (`μ_M`-monotone MLP gives
     `√(1 + 2 β μ_M) > 1` amplification).

2. **Discrete-Time Coupled Multi-Layer Transformer Block (`Attn → Residual → MLP → Residual`)**:
   - `transBlockStep` & `transIter` for arbitrary `T ≥ 1`, arbitrary real inner product space `E`,
     possibly non-symmetric row-stochastic attention `A_ℓ`, value map `V_ℓ`, and residual MLP `M_ℓ`.
   - `coupled_attn_mlp_collapse_bound`: exponential rank collapse under doubly-stochastic floor `m`
     even against an expansive residual MLP whenever `(1 + |β| L_M)((1 - α) + α (1 - T m) L_V) ≤ r < 1`.
   - `coupled_attn_mlp_coexp_lower_bound`: active MLP counter-balance (`⟪u-v, Mu-Mv⟫ ≥ μ_M ‖u-v‖²`)
     defeating collapse across all depths when `√(1 + 2 β μ_M) (1 - α - α √C_col L_V) ≥ 1`.
   - `coupled_attn_mlp_resnet_diversity_floor`: depth-independent `α = β = 1/L` Transformer floor
     `tokenVar (x_L) ≥ e^{-4(1 + √C_col L_V + L_M)} tokenVar (x_0)` for all sufficiently large `L`.

3. **Data-Dependent Softmax Self-Attention: QK-Norm Floor & Quadratic / Cubic Collapse**:
   - `selfAttnWeight_props` & `selfAttnWeight_qkNorm_floor`: shift invariance, positivity,
     row-stochasticity, and uniform floor `(T e^{2 β B})⁻¹` under bounded logits `|q_i · k_j| ≤ B`.
   - `selfAttn_quadratic_collapse_bound`: for ALL `T ≥ 1, E, β` with `‖x_i‖ ≤ R` and
     `4 |β| R √(2 V) ≤ 1`, proves super-exponential **quadratic** collapse `V' ≤ 32 β² R² V²`.
   - `selfAttn_cubic_collapse_bound`: whenever `μ ⊥ (x_i - μ)` (incl. mean-zero tokens) and
     `8 |β| V ≤ 1`, proves **cubic** collapse `V' ≤ (64 β² / T) V³`.

4. **Trained Coupled Softmax-Attention + Residual MLP Gradient Dynamics & Exact Conservation Law**:
   - `selfAttn_balanced_tokens_exact`: for ANY even `T = 2K ≥ 2`, ANY `E`, ANY `μ ⊥ δ` (`‖δ‖ = r`),
     and `x_i = μ + s_i δ` (`s_i ∈ {±1}`, balanced), proves
     `selfAttnWeight β x i j = (1/T)(1 + s_i s_j tanh(β r²))` and exact multiplicative coupling
     `tokenVar (transBlockStep (selfAttnWeight β x) id id 1 m x) = (1+m)² tanh(β r²)² tokenVar x`.
   - `hasDerivAt_coupledLoss_beta` & `hasDerivAt_coupledLoss_m`: exact `HasDerivAt` gradients for
     the squared discrimination loss `L(β, m) = ½ ∑_i ‖h_i - c s_i δ‖²`.
   - `coupled_attn_mlp_hyperbolic_conservation`: **exact all-orders nonlinear invariant**
     `sinh²(β(t) r²) - r⁴ (1 + m(t))² = const` along ANY coupled gradient-flow curve `(β(t), m(t))`
     (for ANY time-varying scalar residual `R(t)`!), plus cooperative descent & init floor `|1+m| ≥ 1`.
   - `coupled_diversity_preservation_mlp_req`: `tokenVar h ≥ tokenVar x` forces `|1 + m| ≥ 1 / |tanh(β r²)| > 1`.

5. **Causal Attention + Residual MLP (`<BOS>` Sink Collapse vs. Context-Free `1/L` Floor)**:
   - `causal_coupled_collapse_bound`: collapse toward `<BOS>` token `x_0` as `((1 + β L_M)(1 - α m))^L D₀`.
   - `causal_coupled_resnet_floor`: **column-sum-free, context-length-independent** `α = β = 1/L`
     anti-collapse floor `bosMaxDist (x_L) ≥ e^{-4 - 2 L_M} bosMaxDist (x_0)` for ALL `T ≥ 1` and
     ALL causal attention matrices (even when `C_col = T` at `<BOS>`!).

6. **Concrete Quantitative Witness (`d37_coupled_attn_mlp_witness`)**.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.D37

/-! ### 1. `tokenStd` `L²` Seminorm & Lipschitz / Co-Expansive Propagation -/

/-- `L²` token diversity seminorm `σ(x) = √(2 tokenVar x) = √(∑_i ‖x_i - x̄‖²)`. -/
noncomputable def tokenStd {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin T → E) : ℝ :=
  Real.sqrt (2 * tokenVar x)

lemma two_mul_tokenVar_eq {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin T → E) :
    2 * tokenVar x = ∑ i : Fin T, ‖x i - tokenMean x‖ ^ 2 := by
  unfold tokenVar; ring

lemma tokenVar_nonneg {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin T → E) : 0 ≤ tokenVar x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma tokenStd_nonneg {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin T → E) : 0 ≤ tokenStd x :=
  Real.sqrt_nonneg _

lemma tokenStd_sq {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin T → E) : tokenStd x ^ 2 = 2 * tokenVar x :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (tokenVar_nonneg x))

lemma tokenMean_smul {T : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (x : Fin T → E) :
    tokenMean (fun i => c • x i) = c • tokenMean x := by
  unfold tokenMean; rw [← Finset.smul_sum, smul_comm]

lemma tokenMean_add {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : Fin T → E) :
    tokenMean (fun i => x i + y i) = tokenMean x + tokenMean y := by
  unfold tokenMean; rw [Finset.sum_add_distrib, smul_add]

lemma tokenStd_smul {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : Fin T → E) :
    tokenStd (fun i => c • x i) = |c| * tokenStd x := by
  have hv : 2 * tokenVar (fun i => c • x i) = c ^ 2 * (2 * tokenVar x) := by
    rw [two_mul_tokenVar_eq, two_mul_tokenVar_eq, tokenMean_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold tokenStd
  rw [hv, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma tokenStd_add_le {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : Fin T → E) :
    tokenStd (fun i => x i + y i) ≤ tokenStd x + tokenStd y := by
  let vx : EuclideanSpace ℝ (Fin T) :=
    WithLp.equiv 2 (Fin T → ℝ) |>.symm fun i => ‖x i - tokenMean x‖
  let vy : EuclideanSpace ℝ (Fin T) :=
    WithLp.equiv 2 (Fin T → ℝ) |>.symm fun i => ‖y i - tokenMean y‖
  have hvx : ‖vx‖ = tokenStd x := by
    unfold tokenStd; rw [two_mul_tokenVar_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ => by simp [vx]
  have hvy : ‖vy‖ = tokenStd y := by
    unfold tokenStd; rw [two_mul_tokenVar_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ => by simp [vy]
  have hsq : 2 * tokenVar (fun i => x i + y i) ≤ ‖vx + vy‖ ^ 2 := by
    rw [two_mul_tokenVar_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tokenMean_add]
    have hsplit : x i + y i - (tokenMean x + tokenMean y) =
        (x i - tokenMean x) + (y i - tokenMean y) := by abel
    rw [hsplit]
    have htri := norm_add_le (x i - tokenMean x) (y i - tokenMean y)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simpa [vx, vy, Real.norm_eq_abs, sq_abs] using hpow
  calc tokenStd (fun i => x i + y i)
      ≤ Real.sqrt (‖vx + vy‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖vx + vy‖ := Real.sqrt_sq (norm_nonneg _)
    _ ≤ ‖vx‖ + ‖vy‖ := norm_add_le vx vy
    _ = tokenStd x + tokenStd y := by rw [hvx, hvy]

lemma tokenStd_sub_ge {T : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Fin T → E) :
    tokenStd x - tokenStd y ≤ tokenStd (fun i => x i + y i) :=
  sqrt_two_tokenVar_add_ge x y

/-- Any `L_f`-Lipschitz map scales `tokenStd` by at most `L_f` (any `T ≥ 1`, any inner product space). -/
theorem tokenStd_map_lip {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {L_f : ℝ} (hL : 0 ≤ L_f)
    (hlip : ∀ u v : E, ‖f u - f v‖ ≤ L_f * ‖u - v‖)
    (x : Fin T → E) :
    tokenStd (fun i => f (x i)) ≤ L_f * tokenStd x := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpair : ∑ i : Fin T, ∑ j : Fin T, ‖f (x i) - f (x j)‖ ^ 2 ≤
      L_f ^ 2 * ∑ i : Fin T, ∑ j : Fin T, ‖x i - x j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip (x i) (x j)) 2
    rwa [mul_pow] at hsq
  rw [pairwise_sq_norm_sum_eq_four_T_var hT (fun i => f (x i)),
    pairwise_sq_norm_sum_eq_four_T_var hT x] at hpair
  have hvar : 2 * tokenVar (fun i => f (x i)) ≤ L_f ^ 2 * (2 * tokenVar x) := by nlinarith
  have hsr := Real.sqrt_le_sqrt hvar
  rwa [Real.sqrt_mul (sq_nonneg L_f), Real.sqrt_sq hL] at hsr

/-- Any `μ_f`-anti-Lipschitz map scales `tokenStd` by at least `μ_f` (any `T ≥ 1`, any inner product space). -/
theorem tokenStd_map_antiLip {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {μ_f : ℝ} (hμ : 0 ≤ μ_f)
    (hanti : ∀ u v : E, μ_f * ‖u - v‖ ≤ ‖f u - f v‖)
    (x : Fin T → E) :
    μ_f * tokenStd x ≤ tokenStd (fun i => f (x i)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpair : μ_f ^ 2 * ∑ i : Fin T, ∑ j : Fin T, ‖x i - x j‖ ^ 2 ≤
      ∑ i : Fin T, ∑ j : Fin T, ‖f (x i) - f (x j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq := pow_le_pow_left₀ (mul_nonneg hμ (norm_nonneg _)) (hanti (x i) (x j)) 2
    rwa [mul_pow] at hsq
  rw [pairwise_sq_norm_sum_eq_four_T_var hT (fun i => f (x i)),
    pairwise_sq_norm_sum_eq_four_T_var hT x] at hpair
  have hvar : μ_f ^ 2 * (2 * tokenVar x) ≤ 2 * tokenVar (fun i => f (x i)) := by nlinarith
  have hsr := Real.sqrt_le_sqrt hvar
  rwa [Real.sqrt_mul (sq_nonneg μ_f), Real.sqrt_sq hμ] at hsr

/-- A `μ_M`-co-expansive residual MLP `y ↦ y + β • M y` expands `tokenStd` by `√(1 + 2 β μ_M)`
(strictly `> 1` whenever `β > 0, μ_M > 0`, actively defeating attention rank collapse!). -/
theorem mlpSubStep_coexp_lower {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} {β μ_M : ℝ} (hβ : 0 ≤ β) (hdisc : 0 ≤ 1 + 2 * β * μ_M)
    (hcoexp : ∀ u v : E, μ_M * ‖u - v‖ ^ 2 ≤ inner ℝ (u - v) (M u - M v))
    (y : Fin T → E) :
    Real.sqrt (1 + 2 * β * μ_M) * tokenStd y ≤ tokenStd (fun i => y i + β • M (y i)) := by
  refine tokenStd_map_antiLip (f := fun u => u + β • M u) hT (Real.sqrt_nonneg _) ?_ y
  intro u v
  have hsq : (Real.sqrt (1 + 2 * β * μ_M) * ‖u - v‖) ^ 2 ≤
      ‖(u + β • M u) - (v + β • M v)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdisc]
    have hsub : (u + β • M u) - (v + β • M v) = (u - v) + β • (M u - M v) := by
      rw [smul_sub]; abel
    rw [hsub, norm_add_sq_real, inner_smul_right]
    have h1 := hcoexp u v
    have h2 : 0 ≤ ‖β • (M u - M v)‖ ^ 2 := sq_nonneg _
    nlinarith
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    Real.sqrt_sq (norm_nonneg _)] at hsr

/-! ### 2. Coupled Multi-Layer Transformer Block (`Attn → Residual → MLP → Residual`) -/

/-- Attention residual substep: `x ↦ (1 - α) x + α attnApply A (V ∘ x)`. -/
def attnSubStep {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Fin T → Fin T → ℝ) (V : E → E) (α : ℝ) (x : Fin T → E) : Fin T → E :=
  fun i => (1 - α) • x i + α • attnApply A (fun j => V (x j)) i

/-- Residual MLP substep: `y ↦ y + β M(y)`. -/
def mlpSubStep {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E → E) (β : ℝ) (y : Fin T → E) : Fin T → E :=
  fun i => y i + β • M (y i)

/-- Full sequential Transformer block (`Attn` substep followed by `MLP` substep). -/
def transBlockStep {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Fin T → Fin T → ℝ) (V M : E → E) (α β : ℝ) (x : Fin T → E) : Fin T → E :=
  mlpSubStep M β (attnSubStep A V α x)

/-- Depth-`L` iteration of coupled Transformer blocks. -/
def transIter {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E) (α β : ℕ → ℝ)
    (x₀ : Fin T → E) : ℕ → Fin T → E
  | 0 => x₀
  | ℓ + 1 => transBlockStep (A ℓ) (V ℓ) (M ℓ) (α ℓ) (β ℓ) (transIter A V M α β x₀ ℓ)

/-- **D37 Theorem 2a (Coupled Multi-Layer Attention + Residual MLP Collapse Bound)**:
For ANY `T ≥ 1`, ANY real inner product space `E`, ANY sequence of (possibly non-symmetric!)
doubly-stochastic attention matrices `A_ℓ` with entry floor `m_ℓ ≥ 0`, `L_V`-Lipschitz values `V_ℓ`,
`L_M`-Lipschitz residual MLPs `M_ℓ`, and `0 ≤ α_ℓ ≤ 1`:
if `(1 + |β_ℓ| L_M) ((1 - α_ℓ) + α_ℓ (1 - T m_ℓ) L_V) ≤ r` at every layer (`0 ≤ r`), then
`tokenVar (x_L) ≤ r^{2 L} * tokenVar (x_0)` (exponential rank collapse whenever `r < 1`,
even when the residual MLP `I + β M` is strictly expansive!). -/
theorem coupled_attn_mlp_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E) (α β : ℕ → ℝ)
    {m L_V L_M r : ℝ}
    (hm : 0 ≤ m) (hLV : 0 ≤ L_V) (hLM : 0 ≤ L_M) (hr : 0 ≤ r)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j = 1)
    (hfloor : ∀ ℓ i j, m ≤ A ℓ i j)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1)
    (hrate : ∀ ℓ, (1 + |β ℓ| * L_M) * ((1 - α ℓ) + α ℓ * (1 - (T : ℝ) * m) * L_V) ≤ r)
    (x₀ : Fin T → E) (L : ℕ) :
    tokenVar (transIter A V M α β x₀ L) ≤ r ^ (2 * L) * tokenVar x₀ := by
  have hTm_le : (T : ℝ) * m ≤ 1 := by
    have h0 : Fin T := ⟨0, hT⟩
    calc (T : ℝ) * m = ∑ _j : Fin T, m := by simp
      _ ≤ ∑ j : Fin T, A 0 h0 j := Finset.sum_le_sum fun j _ => hfloor 0 h0 j
      _ = 1 := hrow 0 h0
  have hstep : ∀ ℓ (x : Fin T → E),
      tokenStd (transBlockStep (A ℓ) (V ℓ) (M ℓ) (α ℓ) (β ℓ) x) ≤ r * tokenStd x := by
    intro ℓ x
    set y := attnSubStep (A ℓ) (V ℓ) (α ℓ) x
    have hA_var := (nonsym_l2_var_contraction hT (A ℓ) (hnn ℓ) (hrow ℓ) (fun j => V ℓ (x j))).2
      (hcol ℓ) hm (hfloor ℓ)
    have hA_std : tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j))) ≤
        (1 - (T : ℝ) * m) * L_V * tokenStd x := by
      have hsr := Real.sqrt_le_sqrt (show 2 * tokenVar (attnApply (A ℓ) (fun j => V ℓ (x j))) ≤
          (1 - (T : ℝ) * m) ^ 2 * (2 * tokenVar (fun j => V ℓ (x j))) by linarith)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hsr
      calc tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j)))
          ≤ (1 - (T : ℝ) * m) * tokenStd (fun j => V ℓ (x j)) := hsr
        _ ≤ (1 - (T : ℝ) * m) * (L_V * tokenStd x) :=
            mul_le_mul_of_nonneg_left (tokenStd_map_lip hT hLV (hVlip ℓ) x) (by linarith)
        _ = (1 - (T : ℝ) * m) * L_V * tokenStd x := by ring
    have hy_std : tokenStd y ≤ ((1 - α ℓ) + α ℓ * (1 - (T : ℝ) * m) * L_V) * tokenStd x := by
      calc tokenStd y
          ≤ tokenStd (fun i => (1 - α ℓ) • x i) +
              tokenStd (fun i => α ℓ • attnApply (A ℓ) (fun j => V ℓ (x j)) i) :=
            tokenStd_add_le _ _
        _ = |1 - α ℓ| * tokenStd x +
              |α ℓ| * tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j))) := by
            rw [tokenStd_smul, tokenStd_smul]
        _ = (1 - α ℓ) * tokenStd x +
              α ℓ * tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j))) := by
            rw [abs_of_nonneg (by linarith [hα1 ℓ]), abs_of_nonneg (hα0 ℓ)]
        _ ≤ (1 - α ℓ) * tokenStd x + α ℓ * ((1 - (T : ℝ) * m) * L_V * tokenStd x) := by
            have := mul_le_mul_of_nonneg_left hA_std (hα0 ℓ); linarith
        _ = ((1 - α ℓ) + α ℓ * (1 - (T : ℝ) * m) * L_V) * tokenStd x := by ring
    have hm_std : tokenStd (mlpSubStep (M ℓ) (β ℓ) y) ≤ (1 + |β ℓ| * L_M) * tokenStd y := by
      calc tokenStd (mlpSubStep (M ℓ) (β ℓ) y)
          ≤ tokenStd y + tokenStd (fun i => β ℓ • M ℓ (y i)) := tokenStd_add_le _ _
        _ = tokenStd y + |β ℓ| * tokenStd (fun i => M ℓ (y i)) := by rw [tokenStd_smul]
        _ ≤ tokenStd y + |β ℓ| * (L_M * tokenStd y) := by
            have := mul_le_mul_of_nonneg_left (tokenStd_map_lip hT hLM (hMlip ℓ) y) (abs_nonneg (β ℓ))
            linarith
        _ = (1 + |β ℓ| * L_M) * tokenStd y := by ring
    calc tokenStd (mlpSubStep (M ℓ) (β ℓ) y)
        ≤ (1 + |β ℓ| * L_M) * tokenStd y := hm_std
      _ ≤ (1 + |β ℓ| * L_M) * (((1 - α ℓ) + α ℓ * (1 - (T : ℝ) * m) * L_V) * tokenStd x) :=
          mul_le_mul_of_nonneg_left hy_std (by positivity)
      _ = ((1 + |β ℓ| * L_M) * ((1 - α ℓ) + α ℓ * (1 - (T : ℝ) * m) * L_V)) * tokenStd x := by
          ring
      _ ≤ r * tokenStd x := mul_le_mul_of_nonneg_right (hrate ℓ) (tokenStd_nonneg x)
  have hind : ∀ k : ℕ, tokenStd (transIter A V M α β x₀ k) ≤ r ^ k * tokenStd x₀ := by
    intro k
    induction k with
    | zero => simp [transIter]
    | succ k ih =>
      calc tokenStd (transIter A V M α β x₀ (k + 1))
          ≤ r * tokenStd (transIter A V M α β x₀ k) := hstep k _
        _ ≤ r * (r ^ k * tokenStd x₀) := mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (k + 1) * tokenStd x₀ := by rw [pow_succ']; ring
  have hsq := pow_le_pow_left₀ (tokenStd_nonneg _) (hind L) 2
  rw [tokenStd_sq, mul_pow, tokenStd_sq, ← pow_mul, mul_comm L 2] at hsq
  linarith

/-- **D37 Theorem 2b (Active Co-Expansive MLP Counter-Balance Lower Bound)**:
If every attention matrix `A_ℓ` has column-sum cap `C_col ≥ 0`, `V_ℓ` is `L_V`-Lipschitz, and `M_ℓ`
is `μ_M`-co-expansive (`⟪u - v, M_ℓ u - M_ℓ v⟫ ≥ μ_M ‖u - v‖²`), then for ANY `ρ ≥ 0` with
`ρ ≤ √(1 + 2 β_ℓ μ_M) * (1 - α_ℓ - α_ℓ √C_col L_V)` at every layer,
`ρ^{2 L} * tokenVar x₀ ≤ tokenVar (x_L)` (when `ρ ≥ 1`, diversity never decreases across ANY depth!). -/
theorem coupled_attn_mlp_coexp_lower_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E) (α β : ℕ → ℝ)
    {C_col L_V μ_M ρ : ℝ}
    (hC : 0 ≤ C_col) (hLV : 0 ≤ L_V) (hρ : 0 ≤ ρ)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMco : ∀ ℓ u v, μ_M * ‖u - v‖ ^ 2 ≤ inner ℝ (u - v) (M ℓ u - M ℓ v))
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1)
    (hβ0 : ∀ ℓ, 0 ≤ β ℓ) (hdisc : ∀ ℓ, 0 ≤ 1 + 2 * β ℓ * μ_M)
    (hrate : ∀ ℓ, ρ ≤ Real.sqrt (1 + 2 * β ℓ * μ_M) * (1 - α ℓ - α ℓ * Real.sqrt C_col * L_V))
    (x₀ : Fin T → E) (L : ℕ) :
    ρ ^ (2 * L) * tokenVar x₀ ≤ tokenVar (transIter A V M α β x₀ L) := by
  have hstep : ∀ ℓ (x : Fin T → E),
      ρ * tokenStd x ≤ tokenStd (transBlockStep (A ℓ) (V ℓ) (M ℓ) (α ℓ) (β ℓ) x) := by
    intro ℓ x
    set y := attnSubStep (A ℓ) (V ℓ) (α ℓ) x
    have hA_var := (nonsym_l2_var_contraction hT (A ℓ) (hnn ℓ) (hrow ℓ) (fun j => V ℓ (x j))).1
      (hcol ℓ)
    have hA_std : tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j))) ≤
        Real.sqrt C_col * L_V * tokenStd x := by
      have hsr := Real.sqrt_le_sqrt (show 2 * tokenVar (attnApply (A ℓ) (fun j => V ℓ (x j))) ≤
          C_col * (2 * tokenVar (fun j => V ℓ (x j))) by linarith)
      rw [Real.sqrt_mul hC] at hsr
      calc tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j)))
          ≤ Real.sqrt C_col * tokenStd (fun j => V ℓ (x j)) := hsr
        _ ≤ Real.sqrt C_col * (L_V * tokenStd x) :=
            mul_le_mul_of_nonneg_left (tokenStd_map_lip hT hLV (hVlip ℓ) x) (Real.sqrt_nonneg _)
        _ = Real.sqrt C_col * L_V * tokenStd x := by ring
    have hy_std : (1 - α ℓ - α ℓ * Real.sqrt C_col * L_V) * tokenStd x ≤ tokenStd y := by
      have htri := tokenStd_sub_ge (fun i => (1 - α ℓ) • x i)
        (fun i => α ℓ • attnApply (A ℓ) (fun j => V ℓ (x j)) i)
      rw [tokenStd_smul, tokenStd_smul, abs_of_nonneg (by linarith [hα1 ℓ]),
        abs_of_nonneg (hα0 ℓ)] at htri
      calc (1 - α ℓ - α ℓ * Real.sqrt C_col * L_V) * tokenStd x
          = (1 - α ℓ) * tokenStd x - α ℓ * (Real.sqrt C_col * L_V * tokenStd x) := by ring
        _ ≤ (1 - α ℓ) * tokenStd x - α ℓ * tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j))) := by
            have := mul_le_mul_of_nonneg_left hA_std (hα0 ℓ); linarith
        _ ≤ tokenStd y := htri
    calc ρ * tokenStd x
        ≤ (Real.sqrt (1 + 2 * β ℓ * μ_M) * (1 - α ℓ - α ℓ * Real.sqrt C_col * L_V)) * tokenStd x :=
          mul_le_mul_of_nonneg_right (hrate ℓ) (tokenStd_nonneg x)
      _ = Real.sqrt (1 + 2 * β ℓ * μ_M) * ((1 - α ℓ - α ℓ * Real.sqrt C_col * L_V) * tokenStd x) := by
          ring
      _ ≤ Real.sqrt (1 + 2 * β ℓ * μ_M) * tokenStd y :=
          mul_le_mul_of_nonneg_left hy_std (Real.sqrt_nonneg _)
      _ ≤ tokenStd (mlpSubStep (M ℓ) (β ℓ) y) :=
          mlpSubStep_coexp_lower hT (hβ0 ℓ) (hdisc ℓ) (hMco ℓ) y
  have hind : ∀ k : ℕ, ρ ^ k * tokenStd x₀ ≤ tokenStd (transIter A V M α β x₀ k) := by
    intro k
    induction k with
    | zero => simp [transIter]
    | succ k ih =>
      calc ρ ^ (k + 1) * tokenStd x₀
          = ρ * (ρ ^ k * tokenStd x₀) := by rw [pow_succ']; ring
        _ ≤ ρ * tokenStd (transIter A V M α β x₀ k) := mul_le_mul_of_nonneg_left ih hρ
        _ ≤ tokenStd (transIter A V M α β x₀ (k + 1)) := hstep k _
  have hsq := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hρ L) (tokenStd_nonneg _)) (hind L) 2
  rw [mul_pow, tokenStd_sq, tokenStd_sq, ← pow_mul, mul_comm L 2] at hsq
  linarith

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hmul : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    le_trans hmul (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hdiv : 1 / Real.exp (2 * u) ≤ 1 - u := (div_le_iff₀ (Real.exp_pos (2 * u))).mpr hprod
  simpa [one_div, Real.exp_neg, neg_mul] using hdiv

/-- Reverse-triangle lower bound for any `L_M`-Lipschitz residual MLP `y ↦ y + β M(y)` (`β ≥ 0, β L_M ≤ 1`). -/
theorem mlpSubStep_lip_lower {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} {β L_M : ℝ} (hβ : 0 ≤ β) (_hLM : 0 ≤ L_M) (hβLM : β * L_M ≤ 1)
    (hlip : ∀ u v : E, ‖M u - M v‖ ≤ L_M * ‖u - v‖)
    (y : Fin T → E) :
    (1 - β * L_M) * tokenStd y ≤ tokenStd (mlpSubStep M β y) := by
  unfold mlpSubStep
  refine tokenStd_map_antiLip (f := fun u => u + β • M u) hT (by linarith) ?_ y
  intro u v
  have hpt : (u + β • M u) - (v + β • M v) = (u - v) + β • (M u - M v) := by
    rw [smul_sub]; abel
  have htri : ‖u - v‖ - ‖β • (M u - M v)‖ ≤ ‖(u - v) + β • (M u - M v)‖ := by
    have h1 := norm_add_le ((u - v) + β • (M u - M v)) (-(β • (M u - M v)))
    simp only [add_neg_cancel_right, norm_neg] at h1
    linarith
  have hnorm : ‖β • (M u - M v)‖ ≤ β * L_M * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip u v) hβ
  rw [hpt]
  linarith

/-- **D37 Theorem 2c (Depth-Independent `α = β = 1/L` Coupled Transformer Diversity Floor)**:
Extending `A06.resnet_skip_diversity_floor` from pure attention to coupled Attention + Value +
Residual MLP blocks: for ANY (non-symmetric!) row-stochastic `A_ℓ` with column cap `C_col ≥ 0`,
`L_V`-Lipschitz values `V_ℓ`, and `L_M`-Lipschitz MLPs `M_ℓ`, setting `α_ℓ = β_ℓ = 1/L` preserves
`tokenVar (x_L) ≥ e^{-4(1 + √C_col L_V + L_M)} * tokenVar (x_0)` for ALL `L ≥ 2(1 + √C_col L_V + L_M)`. -/
theorem coupled_attn_mlp_resnet_diversity_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E)
    {C_col L_V L_M : ℝ} (hC : 0 ≤ C_col) (hLV : 0 ≤ L_V) (hLM : 0 ≤ L_M)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    {L : ℕ} (hL_big : 2 * (1 + Real.sqrt C_col * L_V + L_M) ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    Real.exp (-4 * (1 + Real.sqrt C_col * L_V + L_M)) * tokenVar x₀ ≤
      tokenVar (transIter A V M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L) := by
  set a : ℝ := (1 + Real.sqrt C_col * L_V) / (L : ℝ)
  set b : ℝ := L_M / (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_big
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hb_nn : 0 ≤ b := by dsimp [b]; positivity
  have ha_le : a ≤ 1 / 2 := by
    rw [show a = (1 + Real.sqrt C_col * L_V) / (L : ℝ) from rfl,
      div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hb_le : b ≤ 1 / 2 := by
    rw [show b = L_M / (L : ℝ) from rfl, div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_nonneg (Real.sqrt_nonneg C_col) hLV]
  have h1L_le : (L : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith [mul_nonneg (Real.sqrt_nonneg C_col) hLV]
  have hstep : ∀ ℓ (x : Fin T → E),
      (1 - b) * (1 - a) * tokenStd x ≤
        tokenStd (transBlockStep (A ℓ) (V ℓ) (M ℓ) (L : ℝ)⁻¹ (L : ℝ)⁻¹ x) := by
    intro ℓ x
    set y := attnSubStep (A ℓ) (V ℓ) (L : ℝ)⁻¹ x
    have hA_var := (nonsym_l2_var_contraction hT (A ℓ) (hnn ℓ) (hrow ℓ) (fun j => V ℓ (x j))).1
      (hcol ℓ)
    have hA_std : tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j))) ≤
        Real.sqrt C_col * L_V * tokenStd x := by
      have hsr := Real.sqrt_le_sqrt (show 2 * tokenVar (attnApply (A ℓ) (fun j => V ℓ (x j))) ≤
          C_col * (2 * tokenVar (fun j => V ℓ (x j))) by linarith)
      rw [Real.sqrt_mul hC] at hsr
      calc tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j)))
          ≤ Real.sqrt C_col * tokenStd (fun j => V ℓ (x j)) := hsr
        _ ≤ Real.sqrt C_col * (L_V * tokenStd x) :=
            mul_le_mul_of_nonneg_left (tokenStd_map_lip hT hLV (hVlip ℓ) x) (Real.sqrt_nonneg _)
        _ = Real.sqrt C_col * L_V * tokenStd x := by ring
    have hy_std : (1 - a) * tokenStd x ≤ tokenStd y := by
      have htri := tokenStd_sub_ge (fun i => (1 - (L : ℝ)⁻¹) • x i)
        (fun i => (L : ℝ)⁻¹ • attnApply (A ℓ) (fun j => V ℓ (x j)) i)
      rw [tokenStd_smul, tokenStd_smul, abs_of_nonneg (by linarith),
        abs_of_nonneg (inv_nonneg.mpr hLpos.le)] at htri
      calc (1 - a) * tokenStd x
          = (1 - (L : ℝ)⁻¹) * tokenStd x -
              (L : ℝ)⁻¹ * (Real.sqrt C_col * L_V * tokenStd x) := by
              dsimp [a]; field_simp [hLpos.ne']; ring
        _ ≤ (1 - (L : ℝ)⁻¹) * tokenStd x -
              (L : ℝ)⁻¹ * tokenStd (attnApply (A ℓ) (fun j => V ℓ (x j))) := by
              have := mul_le_mul_of_nonneg_left hA_std (inv_nonneg.mpr hLpos.le); linarith
        _ ≤ tokenStd y := htri
    have hm_std : (1 - b) * tokenStd y ≤ tokenStd (mlpSubStep (M ℓ) (L : ℝ)⁻¹ y) := by
      have h := mlpSubStep_lip_lower hT (inv_nonneg.mpr hLpos.le) hLM
        (by rw [show (L : ℝ)⁻¹ * L_M = b by dsimp [b]; ring]; linarith) (hMlip ℓ) y
      rwa [show (L : ℝ)⁻¹ * L_M = b by dsimp [b]; ring] at h
    calc (1 - b) * (1 - a) * tokenStd x
        = (1 - b) * ((1 - a) * tokenStd x) := by ring
      _ ≤ (1 - b) * tokenStd y := mul_le_mul_of_nonneg_left hy_std (by linarith)
      _ ≤ tokenStd (mlpSubStep (M ℓ) (L : ℝ)⁻¹ y) := hm_std
  have hind : ∀ k : ℕ,
      ((1 - b) * (1 - a)) ^ k * tokenStd x₀ ≤
        tokenStd (transIter A V M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ k) := by
    intro k
    induction k with
    | zero => simp [transIter]
    | succ k ih =>
      calc ((1 - b) * (1 - a)) ^ (k + 1) * tokenStd x₀
          = (1 - b) * (1 - a) * (((1 - b) * (1 - a)) ^ k * tokenStd x₀) := by
              rw [pow_succ']; ring
        _ ≤ (1 - b) * (1 - a) *
              tokenStd (transIter A V M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ k) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg (by linarith) (by linarith))
        _ ≤ tokenStd (transIter A V M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ (k + 1)) :=
            hstep k _
  have hexp_L : Real.exp (-2 * (1 + Real.sqrt C_col * L_V + L_M)) ≤ ((1 - b) * (1 - a)) ^ L := by
    have he1 : Real.exp (-2 * a) ≤ 1 - a := exp_neg_two_mul_le_one_sub ha_nn ha_le
    have he2 : Real.exp (-2 * b) ≤ 1 - b := exp_neg_two_mul_le_one_sub hb_nn hb_le
    calc Real.exp (-2 * (1 + Real.sqrt C_col * L_V + L_M))
        = Real.exp ((L : ℝ) * (-2 * b + -2 * a)) := by
            congr 1; dsimp [a, b]; field_simp [hLpos.ne']; ring
      _ = Real.exp (-2 * b + -2 * a) ^ L := Real.exp_nat_mul _ L
      _ = (Real.exp (-2 * b) * Real.exp (-2 * a)) ^ L := by rw [Real.exp_add]
      _ ≤ ((1 - b) * (1 - a)) ^ L :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul he2 he1 (Real.exp_pos _).le (by linarith)) L
  have hsr_L : Real.exp (-2 * (1 + Real.sqrt C_col * L_V + L_M)) * tokenStd x₀ ≤
      tokenStd (transIter A V M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L) :=
    le_trans (mul_le_mul_of_nonneg_right hexp_L (tokenStd_nonneg x₀)) (hind L)
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (tokenStd_nonneg x₀)) hsr_L 2
  rw [mul_pow, ← Real.exp_nat_mul, tokenStd_sq, tokenStd_sq,
    show ((2 : ℕ) : ℝ) * (-2 * (1 + Real.sqrt C_col * L_V + L_M)) =
      -4 * (1 + Real.sqrt C_col * L_V + L_M) by push_cast; ring] at hsq
  linarith

/-! ### 3. Data-Dependent Softmax Self-Attention: QK-Norm Floor & Quadratic/Cubic Collapse -/

/-- Exact data-dependent softmax self-attention weights `P_{ij} = exp(β ⟪x_i, x_j⟫) / ∑_k exp(β ⟪x_i, x_k⟫)`. -/
noncomputable def selfAttnWeight {T : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) (i j : Fin T) : ℝ :=
  Real.exp (β * inner ℝ (x i) (x j)) / ∑ k : Fin T, Real.exp (β * inner ℝ (x i) (x k))

/-- Exact data-dependent softmax self-attention operator. -/
noncomputable def selfAttnApply {T : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) : Fin T → E :=
  attnApply (selfAttnWeight β x) x

lemma selfAttnWeight_pos {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) (i j : Fin T) :
    0 < selfAttnWeight β x i j := by
  unfold selfAttnWeight
  refine div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩

lemma selfAttnWeight_row_sum {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) (i : Fin T) :
    ∑ j : Fin T, selfAttnWeight β x i j = 1 := by
  unfold selfAttnWeight
  rw [← Finset.sum_div]
  have hpos : 0 < ∑ k : Fin T, Real.exp (β * inner ℝ (x i) (x k)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  exact div_self hpos.ne'

lemma selfAttnWeight_shift {T : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) (i j : Fin T) (c : ℝ) :
    selfAttnWeight β x i j =
      Real.exp (β * inner ℝ (x i) (x j) - c) /
        ∑ k : Fin T, Real.exp (β * inner ℝ (x i) (x k) - c) := by
  unfold selfAttnWeight
  have hfac : ∀ k : Fin T,
      Real.exp (β * inner ℝ (x i) (x k) - c) = Real.exp (-c) * Real.exp (β * inner ℝ (x i) (x k)) :=
    fun k => by rw [← Real.exp_add]; congr 1; ring
  simp_rw [hfac, ← Finset.mul_sum]
  exact (mul_div_mul_left _ _ (Real.exp_pos (-c)).ne').symm

/-- **D37 Theorem 3a (QK-Norm Uniform Positive Floor)**:
Whenever `|β * ⟪x_i, x_j⟫| ≤ B` for all `i, j` (e.g., QK-Norm `‖x_i‖ ≤ 1, B = |β|`), every attention
weight satisfies `(T * exp(2 B))⁻¹ ≤ selfAttnWeight β x i j`! -/
theorem selfAttnWeight_qkNorm_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) {B : ℝ} (hB : ∀ i j, |β * inner ℝ (x i) (x j)| ≤ B)
    (i j : Fin T) :
    ((T : ℝ) * Real.exp (2 * B))⁻¹ ≤ selfAttnWeight β x i j := by
  unfold selfAttnWeight
  have hnum : Real.exp (-B) ≤ Real.exp (β * inner ℝ (x i) (x j)) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hB i j)).1])
  have hden : ∑ k : Fin T, Real.exp (β * inner ℝ (x i) (x k)) ≤ (T : ℝ) * Real.exp B := by
    calc ∑ k : Fin T, Real.exp (β * inner ℝ (x i) (x k))
        ≤ ∑ _k : Fin T, Real.exp B := Finset.sum_le_sum fun k _ =>
          Real.exp_le_exp.mpr (abs_le.mp (hB i k)).2
      _ = (T : ℝ) * Real.exp B := by simp
  have hden_pos : 0 < ∑ k : Fin T, Real.exp (β * inner ℝ (x i) (x k)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  calc ((T : ℝ) * Real.exp (2 * B))⁻¹
      = Real.exp (-B) / ((T : ℝ) * Real.exp B) := by
          have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
          rw [show 2 * B = B + B by ring, Real.exp_add, Real.exp_neg]
          field_simp [hTpos.ne', (Real.exp_pos B).ne']
    _ ≤ Real.exp (β * inner ℝ (x i) (x j)) / ((T : ℝ) * Real.exp B) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ Real.exp (β * inner ℝ (x i) (x j)) / ∑ k : Fin T, Real.exp (β * inner ℝ (x i) (x k)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden

private lemma exp_two_mul_sub_one_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp (2 * u) - 1 ≤ 4 * u := by
  have h1 : 1 - 2 * u ≤ Real.exp (-2 * u) := by linarith [Real.add_one_le_exp (-2 * u)]
  have hpos : 0 < Real.exp (2 * u) := Real.exp_pos _
  have hprod : (1 - 2 * u) * Real.exp (2 * u) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero] at this
    exact this
  have hpoly : 1 ≤ (1 - 2 * u) * (1 + 4 * u) := by nlinarith
  have h1m : 0 < 1 - 2 * u := by linarith
  nlinarith

private lemma selfAttn_row_dev_sq_le {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) (i : Fin T) {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1 / 4)
    (hbound : ∀ j : Fin T, |β * inner ℝ (x i) (x j - tokenMean x)| ≤ M) :
    ‖selfAttnApply β x i - tokenMean x‖ ^ 2 ≤
      (16 * M ^ 2 / (T : ℝ)) * (2 * tokenVar x) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set μ := tokenMean x
  set z : Fin T → ℝ := fun j => β * inner ℝ (x i) (x j - μ)
  set Z : ℝ := ∑ k : Fin T, Real.exp (z k)
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hPeq : ∀ j : Fin T, selfAttnWeight β x i j = Real.exp (z j) / Z := fun j => by
    have h := selfAttnWeight_shift β x i j (β * inner ℝ (x i) μ)
    rw [h]
    congr 1
    · congr 1; dsimp [z]; rw [inner_sub_right]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; dsimp [z]; rw [inner_sub_right]; ring
  have hPdev : ∀ j : Fin T, |selfAttnWeight β x i j - (T : ℝ)⁻¹| ≤ 4 * M / (T : ℝ) := by
    intro j
    rw [hPeq j]
    have hZlo : (T : ℝ) * Real.exp (-M) ≤ Z := by
      calc (T : ℝ) * Real.exp (-M) = ∑ _k : Fin T, Real.exp (-M) := by simp
        _ ≤ Z := Finset.sum_le_sum fun k _ =>
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound k)).1])
    have hZhi : Z ≤ (T : ℝ) * Real.exp M := by
      calc Z ≤ ∑ _k : Fin T, Real.exp M := Finset.sum_le_sum fun k _ =>
            Real.exp_le_exp.mpr (abs_le.mp (hbound k)).2
        _ = (T : ℝ) * Real.exp M := by simp
    have hhi : Real.exp (z j) / Z ≤ Real.exp (2 * M) / (T : ℝ) := by
      calc Real.exp (z j) / Z
          ≤ Real.exp M / Z := div_le_div_of_nonneg_right
            (Real.exp_le_exp.mpr (abs_le.mp (hbound j)).2) hZpos.le
        _ ≤ Real.exp M / ((T : ℝ) * Real.exp (-M)) :=
            div_le_div_of_nonneg_left (Real.exp_pos M).le (by positivity) hZlo
        _ = Real.exp (2 * M) / (T : ℝ) := by
            rw [show 2 * M = M + M by ring, Real.exp_add, Real.exp_neg]
            field_simp [hTpos.ne', (Real.exp_pos M).ne']
    have hlo : Real.exp (-2 * M) / (T : ℝ) ≤ Real.exp (z j) / Z := by
      calc Real.exp (-2 * M) / (T : ℝ)
          = Real.exp (-M) / ((T : ℝ) * Real.exp M) := by
              rw [show -2 * M = -M - M by ring, Real.exp_sub]
              field_simp [hTpos.ne', (Real.exp_pos M).ne']
        _ ≤ Real.exp (z j) / ((T : ℝ) * Real.exp M) :=
            div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound j)).1])) (by positivity)
        _ ≤ Real.exp (z j) / Z :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hZpos hZhi
    have he := exp_two_mul_sub_one_le hM0 hM1
    have h1m : 1 - Real.exp (-2 * M) ≤ Real.exp (2 * M) - 1 := by
      have hm : Real.exp (-2 * M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hprod : Real.exp (-2 * M) * Real.exp (2 * M) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-2 * M)]
    rw [abs_le]
    constructor
    · have : (T : ℝ)⁻¹ - Real.exp (-2 * M) / (T : ℝ) ≤ 4 * M / (T : ℝ) := by
        rw [← one_div, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hTpos.le
      linarith
    · have : Real.exp (2 * M) / (T : ℝ) - (T : ℝ)⁻¹ ≤ 4 * M / (T : ℝ) := by
        rw [← one_div, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hTpos.le
      linarith
  have hsum_c : ∑ j : Fin T, (x j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [μ, tokenMean]
    rw [smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul, sub_self]
  have hshift : selfAttnApply β x i - μ =
      ∑ j : Fin T, (selfAttnWeight β x i j - (T : ℝ)⁻¹) • (x j - μ) := by
    unfold selfAttnApply attnApply
    have h1 : (∑ j : Fin T, selfAttnWeight β x i j • x j) - μ =
        ∑ j : Fin T, selfAttnWeight β x i j • (x j - μ) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        selfAttnWeight_row_sum hT β x i, one_smul]
    rw [h1]
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_c, smul_zero, sub_zero]
  have hnorm_le : ‖selfAttnApply β x i - μ‖ ≤ (4 * M / (T : ℝ)) * ∑ j : Fin T, ‖x j - μ‖ := by
    rw [hshift, Finset.mul_sum]
    calc ‖∑ j : Fin T, (selfAttnWeight β x i j - (T : ℝ)⁻¹) • (x j - μ)‖
        ≤ ∑ j : Fin T, ‖(selfAttnWeight β x i j - (T : ℝ)⁻¹) • (x j - μ)‖ := norm_sum_le _ _
      _ = ∑ j : Fin T, |selfAttnWeight β x i j - (T : ℝ)⁻¹| * ‖x j - μ‖ := by
          refine Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin T, (4 * M / (T : ℝ)) * ‖x j - μ‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hPdev j) (norm_nonneg _)
  have hcs : (∑ j : Fin T, ‖x j - μ‖) ^ 2 ≤ (T : ℝ) * (2 * tokenVar x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
      (fun _ => (1 : ℝ)) (fun j => ‖x j - μ‖)
    simpa [two_mul_tokenVar_eq] using h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  calc ‖selfAttnApply β x i - μ‖ ^ 2
      ≤ (4 * M / (T : ℝ)) ^ 2 * (∑ j : Fin T, ‖x j - μ‖) ^ 2 := by rwa [mul_pow] at hsq
    _ ≤ (4 * M / (T : ℝ)) ^ 2 * ((T : ℝ) * (2 * tokenVar x)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (16 * M ^ 2 / (T : ℝ)) * (2 * tokenVar x) := by field_simp [hTpos.ne']; ring

/-- **D37 Theorem 3b (Self-Reinforcing Quadratic Rank Collapse of Data-Dependent Softmax Attention)**:
For ALL `T ≥ 1`, ALL real inner product spaces `E`, ALL `β : ℝ`, and ALL tokens with `‖x_i‖ ≤ R`:
once `4 |β| R √(2 V) ≤ 1`, a single self-attention layer contracts diversity **quadratically**:
`tokenVar (selfAttnApply β x) ≤ 32 * β² * R² * (tokenVar x)²`! -/
theorem selfAttn_quadratic_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) {R : ℝ} (hR : 0 ≤ R) (hnorm : ∀ i, ‖x i‖ ≤ R)
    (hsmall : 4 * |β| * R * tokenStd x ≤ 1) :
    tokenVar (selfAttnApply β x) ≤ 32 * β ^ 2 * R ^ 2 * tokenVar x ^ 2 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set M : ℝ := |β| * R * tokenStd x
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (abs_nonneg β) hR) (tokenStd_nonneg x)
  have hM1 : M ≤ 1 / 4 := by linarith
  have hrow_bd : ∀ i j : Fin T, |β * inner ℝ (x i) (x j - tokenMean x)| ≤ M := by
    intro i j
    have hdj : ‖x j - tokenMean x‖ ≤ tokenStd x := by
      have h1 : ‖x j - tokenMean x‖ ^ 2 ≤ ∑ k : Fin T, ‖x k - tokenMean x‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖x k - tokenMean x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [← two_mul_tokenVar_eq] at h1
      have hsr := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
    calc |β * inner ℝ (x i) (x j - tokenMean x)|
        = |β| * |inner ℝ (x i) (x j - tokenMean x)| := abs_mul _ _
      _ ≤ |β| * (‖x i‖ * ‖x j - tokenMean x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg β)
      _ ≤ |β| * (R * tokenStd x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hnorm i) hdj (norm_nonneg _) hR) (abs_nonneg β)
      _ = M := by dsimp [M]; ring
  calc tokenVar (selfAttnApply β x)
      ≤ (1 / 2 : ℝ) * ∑ i : Fin T, ‖selfAttnApply β x i - tokenMean x‖ ^ 2 :=
        tokenVar_le_centered_at hT (selfAttnApply β x) (tokenMean x)
    _ ≤ (1 / 2 : ℝ) * ∑ _i : Fin T, (16 * M ^ 2 / (T : ℝ)) * (2 * tokenVar x) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => selfAttn_row_dev_sq_le hT β x i hM0 hM1 (hrow_bd i))
          (by norm_num)
    _ = 16 * M ^ 2 * tokenVar x := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hTpos.ne']
    _ = 32 * β ^ 2 * R ^ 2 * tokenVar x ^ 2 := by
        dsimp [M]; rw [mul_pow, mul_pow, sq_abs, tokenStd_sq]; ring

/-- **D37 Theorem 3c (Super-Exponential Cubic Rank Collapse on Centered / `μ ⊥ δ` Tokens)**:
Whenever `⟪tokenMean x, x_i - tokenMean x⟫ = 0` for every token `i` (e.g., mean-zero tokens
`tokenMean x = 0` or tokens in a subspace orthogonal to the shared bias `μ`), and `8 |β| V ≤ 1`,
a single softmax self-attention layer collapses diversity at **cubic (order-3)** rate:
`tokenVar (selfAttnApply β x) ≤ (64 * β² / T) * (tokenVar x)³`! -/
theorem selfAttn_cubic_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E)
    (horth : ∀ i : Fin T, inner ℝ (tokenMean x) (x i - tokenMean x) = 0)
    (hsmall : 8 * |β| * tokenVar x ≤ 1) :
    tokenVar (selfAttnApply β x) ≤ (64 * β ^ 2 / (T : ℝ)) * tokenVar x ^ 3 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrow_le : ∀ i : Fin T,
      ‖selfAttnApply β x i - tokenMean x‖ ^ 2 ≤
        (16 * (|β| * ‖x i - tokenMean x‖ * tokenStd x) ^ 2 / (T : ℝ)) * (2 * tokenVar x) := by
    intro i
    set M_i : ℝ := |β| * ‖x i - tokenMean x‖ * tokenStd x
    have hdi_le : ‖x i - tokenMean x‖ ≤ tokenStd x := by
      have h1 : ‖x i - tokenMean x‖ ^ 2 ≤ ∑ k : Fin T, ‖x k - tokenMean x‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖x k - tokenMean x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← two_mul_tokenVar_eq] at h1
      have hsr := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
    have hMi0 : 0 ≤ M_i := mul_nonneg (mul_nonneg (abs_nonneg β) (norm_nonneg _)) (tokenStd_nonneg x)
    have hMi1 : M_i ≤ 1 / 4 := by
      have h1 : M_i ≤ |β| * tokenStd x ^ 2 := by
        dsimp [M_i]; rw [sq]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdi_le (tokenStd_nonneg x))
          (abs_nonneg β)
        linarith
      rw [tokenStd_sq] at h1
      linarith
    refine selfAttn_row_dev_sq_le hT β x i hMi0 hMi1 fun j => ?_
    have hdj : ‖x j - tokenMean x‖ ≤ tokenStd x := by
      have h1 : ‖x j - tokenMean x‖ ^ 2 ≤ ∑ k : Fin T, ‖x k - tokenMean x‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖x k - tokenMean x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [← two_mul_tokenVar_eq] at h1
      have hsr := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
    have hdrop : inner ℝ (x i) (x j - tokenMean x) =
        inner ℝ (x i - tokenMean x) (x j - tokenMean x) := by
      rw [inner_sub_left, horth j, sub_zero]
    rw [hdrop]
    calc |β * inner ℝ (x i - tokenMean x) (x j - tokenMean x)|
        = |β| * |inner ℝ (x i - tokenMean x) (x j - tokenMean x)| := abs_mul _ _
      _ ≤ |β| * (‖x i - tokenMean x‖ * ‖x j - tokenMean x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg β)
      _ ≤ |β| * (‖x i - tokenMean x‖ * tokenStd x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdj (norm_nonneg _)) (abs_nonneg β)
      _ = M_i := by dsimp [M_i]; ring
  calc tokenVar (selfAttnApply β x)
      ≤ (1 / 2 : ℝ) * ∑ i : Fin T, ‖selfAttnApply β x i - tokenMean x‖ ^ 2 :=
        tokenVar_le_centered_at hT (selfAttnApply β x) (tokenMean x)
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin T,
          (16 * (|β| * ‖x i - tokenMean x‖ * tokenStd x) ^ 2 / (T : ℝ)) * (2 * tokenVar x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow_le i) (by norm_num)
    _ = (16 * β ^ 2 * tokenStd x ^ 2 * tokenVar x / (T : ℝ)) *
          ∑ i : Fin T, ‖x i - tokenMean x‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, mul_pow, sq_abs]; ring
    _ = (64 * β ^ 2 / (T : ℝ)) * tokenVar x ^ 3 := by
        rw [← two_mul_tokenVar_eq, tokenStd_sq]; ring

/-! ### 4. Trained Coupled Softmax-Attention + Residual MLP Gradient Flow & Exact Conservation -/

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hfeq : Real.sinh / Real.cosh = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hfeq] at h
  refine h.congr_deriv ?_
  have hc := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']; linarith

lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x), abs_lt]
  constructor
  · rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos x]
  · rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]

/-- **D37 Theorem 4a (Exact Balanced-Token Softmax Attention & Multiplicative Block Coupling)**:
For ANY even `T = 2 K ≥ 2`, ANY real inner product space `E`, ANY `μ ⊥ δ` with `‖δ‖² = r²`, and
balanced binary tokens `x_i = μ + s_i δ` (`s_i ∈ {±1}`, exactly `K` tokens with `+1`):
1. `selfAttnWeight β x i j = (1 / T) * (1 + s_i * s_j * tanh(β r²))`;
2. `selfAttnApply β x i = μ + (tanh(β r²) * s_i) • δ`;
3. `tokenVar (selfAttnApply β x) = tanh(β r²)² * tokenVar x`;
4. `tokenVar (transBlockStep (selfAttnWeight β x) id id 1 m x) = (1 + m)² * tanh(β r²)² * tokenVar x`! -/
theorem selfAttn_balanced_tokens_exact {K : ℕ} (hK : 0 < K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β m r : ℝ) (μ δ : E) (s : Fin (2 * K) → ℝ)
    (hpm : ∀ i, s i = 1 ∨ s i = -1)
    (hbal : (Finset.univ.filter (fun i => s i = 1)).card = K)
    (hμδ : inner ℝ μ δ = 0)
    (hδ : ‖δ‖ ^ 2 = r ^ 2) :
    let x : Fin (2 * K) → E := fun i => μ + s i • δ
    (∀ i j, selfAttnWeight β x i j =
      ((2 * K : ℕ) : ℝ)⁻¹ * (1 + s i * s j * Real.tanh (β * r ^ 2))) ∧
    (∀ i, selfAttnApply β x i = μ + (Real.tanh (β * r ^ 2) * s i) • δ) ∧
    (tokenVar (selfAttnApply β x) = Real.tanh (β * r ^ 2) ^ 2 * tokenVar x) ∧
    (tokenVar (transBlockStep (selfAttnWeight β x) id id 1 m x) =
      (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 * tokenVar x) := by
  intro x
  have hT : 0 < 2 * K := by omega
  have hTpos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := Nat.cast_pos.mpr hT
  have hsq_s : ∀ i, s i * s i = 1 := fun i => by rcases hpm i with h | h <;> simp [h]
  have hbal_neg : (Finset.univ.filter (fun i => s i = -1)).card = K := by
    have hcomp : Finset.univ.filter (fun i => s i = -1) =
        (Finset.univ.filter (fun i => s i = 1))ᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rcases hpm i with h | h <;> simp [h] <;> norm_num
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hbal]; omega
  have hsum_s : ∑ j : Fin (2 * K), s j = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => s j = 1) s
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => s j = 1), s j = (K : ℝ) := by
      have : ∀ j ∈ Finset.univ.filter (fun j => s j = 1), s j = 1 := fun j hj =>
        (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, hbal, nsmul_eq_mul, mul_one]
    have hnot : Finset.univ.filter (fun j => ¬s j = 1) =
        Finset.univ.filter (fun j => s j = -1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hpm j with h | h <;> simp [h] <;> norm_num
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => s j = -1), s j = -(K : ℝ) := by
      have : ∀ j ∈ Finset.univ.filter (fun j => s j = -1), s j = -1 := fun j hj =>
        (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, hbal_neg, nsmul_eq_mul]; ring
    rw [hnot, h1, h2] at hsplit; linarith
  have hinner_x : ∀ i j, inner ℝ (x i) (x j) = ‖μ‖ ^ 2 + s i * s j * r ^ 2 := fun i j => by
    dsimp [x]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hδ, RCLike.conj_to_real, hμδ, real_inner_comm μ δ, hμδ]
    simp; ring
  have hsum_exp_s : ∀ u : ℝ, ∑ j : Fin (2 * K), Real.exp (s j * u) =
      ((2 * K : ℕ) : ℝ) * Real.cosh u := fun u => by
    have hpt : ∀ j, Real.exp (s j * u) = Real.cosh u + s j * Real.sinh u := fun j => by
      rcases hpm j with h | h <;> simp [h, Real.cosh_eq, Real.sinh_eq] <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_s, zero_mul, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW : ∀ i j, selfAttnWeight β x i j =
      ((2 * K : ℕ) : ℝ)⁻¹ * (1 + s i * s j * Real.tanh (β * r ^ 2)) := by
    intro i j
    rw [selfAttnWeight_shift β x i j (β * ‖μ‖ ^ 2)]
    have harg : ∀ k, β * inner ℝ (x i) (x k) - β * ‖μ‖ ^ 2 = s k * (s i * (β * r ^ 2)) :=
      fun k => by rw [hinner_x i k]; ring
    simp_rw [harg]
    rw [hsum_exp_s (s i * (β * r ^ 2))]
    have hcosh_eq : Real.cosh (s i * (β * r ^ 2)) = Real.cosh (β * r ^ 2) := by
      rcases hpm i with h | h <;> simp [h, Real.cosh_neg]
    have hnum_eq : Real.exp (s j * (s i * (β * r ^ 2))) =
        Real.cosh (β * r ^ 2) + s i * s j * Real.sinh (β * r ^ 2) := by
      have hsi_sj : s j * s i = 1 ∨ s j * s i = -1 := by
        rcases hpm i with hi | hi <;> rcases hpm j with hj | hj <;> simp [hi, hj]
      rw [show s j * (s i * (β * r ^ 2)) = (s j * s i) * (β * r ^ 2) by ring]
      rcases hsi_sj with h | h
      · rw [h, show s i * s j = 1 by rw [mul_comm]; exact h]
        simp [Real.cosh_eq, Real.sinh_eq]; ring
      · rw [h, show s i * s j = -1 by rw [mul_comm]; exact h]
        simp [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hcosh_eq, hnum_eq, Real.tanh_eq_sinh_div_cosh]
    field_simp [hTpos.ne', (Real.cosh_pos _).ne']
  have hmean_x : tokenMean x = μ := by
    unfold tokenMean; dsimp [x]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsum_s, zero_smul, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
  have hA : ∀ i, selfAttnApply β x i = μ + (Real.tanh (β * r ^ 2) * s i) • δ := by
    intro i
    unfold selfAttnApply attnApply
    have h1 : ∀ j, selfAttnWeight β x i j • x j =
        selfAttnWeight β x i j • μ + (selfAttnWeight β x i j * s j) • δ := fun j => by
      dsimp [x]; rw [smul_add, mul_smul]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_smul, selfAttnWeight_row_sum hT β x i,
      one_smul]
    congr 1; congr 1
    simp_rw [hW i]
    calc ∑ j : Fin (2 * K),
          ((2 * K : ℕ) : ℝ)⁻¹ * (1 + s i * s j * Real.tanh (β * r ^ 2)) * s j
        = ((2 * K : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin (2 * K), (s j + Real.tanh (β * r ^ 2) * s i * (s j * s j)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ((2 * K : ℕ) : ℝ)⁻¹ *
            ((∑ j : Fin (2 * K), s j) +
              ∑ _j : Fin (2 * K), Real.tanh (β * r ^ 2) * s i) := by
            congr 1; rw [Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hsq_s j, mul_one]
      _ = Real.tanh (β * r ^ 2) * s i := by
            rw [hsum_s, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, inv_mul_cancel_left₀ hTpos.ne']
  have hvar_scale : ∀ c : ℝ,
      tokenVar (fun i => μ + (c * s i) • δ) = c ^ 2 * tokenVar x := fun c => by
    have hm : tokenMean (fun i => μ + (c * s i) • δ) = μ := by
      unfold tokenMean
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hsum_s, mul_zero,
        zero_smul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
    unfold tokenVar; rw [hm, hmean_x]
    have hpt : ∀ i, ‖μ + (c * s i) • δ - μ‖ ^ 2 = c ^ 2 * ‖μ + s i • δ - μ‖ ^ 2 := fun i => by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    simp_rw [hpt, ← Finset.mul_sum]; ring
  have hVA : tokenVar (selfAttnApply β x) = Real.tanh (β * r ^ 2) ^ 2 * tokenVar x := by
    have heq : selfAttnApply β x = fun i => μ + (Real.tanh (β * r ^ 2) * s i) • δ := funext hA
    rw [heq]; exact hvar_scale (Real.tanh (β * r ^ 2))
  have hVB : tokenVar (transBlockStep (selfAttnWeight β x) id id 1 m x) =
      (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 * tokenVar x := by
    have heq : transBlockStep (selfAttnWeight β x) id id 1 m x =
        fun i => (1 + m) • selfAttnApply β x i := by
      ext i; simp [transBlockStep, mlpSubStep, attnSubStep, selfAttnApply, add_smul, one_smul]
    rw [heq]
    have hstd := tokenStd_smul (1 + m) (selfAttnApply β x)
    have hsq := congrArg (· ^ 2) hstd
    simp only [tokenStd_sq, mul_pow, sq_abs] at hsq
    rw [hVA] at hsq; linarith
  exact ⟨hW, hA, hVA, hVB⟩

/-- Squared discrimination loss for centered balanced tokens (`μ = 0`):
`L(β, m) = ½ ∑_i ‖transBlockStep (selfAttnWeight β x) id id 1 m x i - (c * s_i) • δ‖²`. -/
noncomputable def coupledDiscLoss {K : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Fin (2 * K) → ℝ) (δ : E) (c β m : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (2 * K),
    ‖transBlockStep (selfAttnWeight β (fun j => s j • δ)) id id 1 m
        (fun j => s j • δ) i - (c * s i) • δ‖ ^ 2

/-- **D37 Theorem 4b (Exact Loss Formula & `HasDerivAt` Gradients for Coupled Attention + MLP)**:
For ANY even `T = 2 K ≥ 2`, balanced `s : Fin (2 K) → {±1}`, `‖δ‖² = r²`, and target `c ∈ ℝ`:
1. `coupledDiscLoss s δ c β m = K * r² * ((1 + m) * tanh(β r²) - c)²`;
2. `∂(-L)/∂β = 2 K r⁴ (1 + m) sech²(β r²) (c - (1 + m) tanh(β r²))`;
3. `∂(-L)/∂m = 2 K r² tanh(β r²) (c - (1 + m) tanh(β r²))`! -/
theorem coupledDiscLoss_eq_and_grads {K : ℕ} (hK : 0 < K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Fin (2 * K) → ℝ) (δ : E) (c r β m : ℝ)
    (hpm : ∀ i, s i = 1 ∨ s i = -1)
    (hbal : (Finset.univ.filter (fun i => s i = 1)).card = K)
    (hδ : ‖δ‖ ^ 2 = r ^ 2) :
    (coupledDiscLoss s δ c β m =
      (K : ℝ) * r ^ 2 * ((1 + m) * Real.tanh (β * r ^ 2) - c) ^ 2) ∧
    HasDerivAt (fun β' => coupledDiscLoss s δ c β' m)
      (-(2 * (K : ℝ) * r ^ 4 * (1 + m) * ((Real.cosh (β * r ^ 2)) ^ 2)⁻¹ *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) β ∧
    HasDerivAt (fun m' => coupledDiscLoss s δ c β m')
      (-(2 * (K : ℝ) * r ^ 2 * Real.tanh (β * r ^ 2) *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) m := by
  have hloss : ∀ β' m' : ℝ,
      coupledDiscLoss s δ c β' m' =
        (K : ℝ) * r ^ 2 * ((1 + m') * Real.tanh (β' * r ^ 2) - c) ^ 2 := by
    intro β' m'
    have hA := (selfAttn_balanced_tokens_exact hK β' m' r 0 δ s hpm hbal
      (inner_zero_left δ) hδ).2.1
    unfold coupledDiscLoss
    have hpt : ∀ i,
        ‖transBlockStep (selfAttnWeight β' (fun j => s j • δ)) id id 1 m'
            (fun j => s j • δ) i - (c * s i) • δ‖ ^ 2 =
          ((1 + m') * Real.tanh (β' * r ^ 2) - c) ^ 2 * r ^ 2 := fun i => by
      have hi : transBlockStep (selfAttnWeight β' (fun j => s j • δ)) id id 1 m'
          (fun j => s j • δ) i = ((1 + m') * Real.tanh (β' * r ^ 2) * s i) • δ := by
        have hAi := hA i
        simp only [zero_add] at hAi
        simp only [transBlockStep, mlpSubStep, attnSubStep, selfAttnApply, id_eq, sub_self,
          zero_smul, one_smul, zero_add] at hAi ⊢
        rw [hAi, smul_smul, ← add_smul]
        congr 1; ring
      rw [hi, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hδ]
      have hs2 : s i ^ 2 = 1 := by rcases hpm i with h | h <;> simp [h]
      have hfac : (1 + m') * Real.tanh (β' * r ^ 2) * s i - c * s i =
          ((1 + m') * Real.tanh (β' * r ^ 2) - c) * s i := by ring
      rw [hfac, mul_pow, hs2, mul_one]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hβ_deriv : HasDerivAt (fun β' => coupledDiscLoss s δ c β' m)
      (-(2 * (K : ℝ) * r ^ 4 * (1 + m) * ((Real.cosh (β * r ^ 2)) ^ 2)⁻¹ *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) β := by
    have hfun : (fun β' => coupledDiscLoss s δ c β' m) =
        fun β' => (K : ℝ) * r ^ 2 * ((1 + m) * Real.tanh (β' * r ^ 2) - c) ^ 2 :=
      funext fun β' => hloss β' m
    rw [hfun]
    have hlin : HasDerivAt (fun β' => β' * r ^ 2) (r ^ 2) β := by
      simpa using (hasDerivAt_id β).mul_const (r ^ 2)
    have htanh := (hasDerivAt_tanh (β * r ^ 2)).comp β hlin
    have hinner := (htanh.const_mul (1 + m)).sub_const c
    have hsq := (hinner.pow 2).const_mul ((K : ℝ) * r ^ 2)
    exact hsq.congr_deriv (by simp only [Function.comp_apply, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  have hm_deriv : HasDerivAt (fun m' => coupledDiscLoss s δ c β m')
      (-(2 * (K : ℝ) * r ^ 2 * Real.tanh (β * r ^ 2) *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) m := by
    have hfun : (fun m' => coupledDiscLoss s δ c β m') =
        fun m' => (K : ℝ) * r ^ 2 * ((1 + m') * Real.tanh (β * r ^ 2) - c) ^ 2 :=
      funext fun m' => hloss β m'
    rw [hfun]
    have hinner := (((hasDerivAt_id m).const_add 1).mul_const (Real.tanh (β * r ^ 2))).sub_const c
    have hsq := (hinner.pow 2).const_mul ((K : ℝ) * r ^ 2)
    exact hsq.congr_deriv (by simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  exact ⟨hloss β m, hβ_deriv, hm_deriv⟩

/-- **D37 Theorem 4c (Exact All-Orders Nonlinear Hyperbolic Conservation Law)**:
Along ANY coupled softmax-attention + residual-MLP gradient-flow trajectory `(β(t), m(t))`
(for **arbitrary** time-varying scalar residual `R(t)`!), the exact hyperbolic quantity
`Q(t) = sinh²(β(t) r²) - r⁴ (1 + m(t))²` has identically zero derivative and is strictly conserved!
In particular, starting from uniform attention & identity residual `(β₀ = 0, m₀ = 0)`,
`(1 + m(t))² = 1 + sinh²(β(t) r²) / r⁴ ≥ 1` holds globally for ALL `t ≥ 0`! -/
theorem coupled_attn_mlp_hyperbolic_conservation
    {β m R : ℝ → ℝ} {r : ℝ}
    (hβ : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt β (R t * (1 + m t) * r ^ 2 * ((Real.cosh (β t * r ^ 2)) ^ 2)⁻¹) t)
    (hm : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt m (R t * Real.tanh (β t * r ^ 2)) t) :
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => Real.sinh (β s * r ^ 2) ^ 2 - r ^ 4 * (1 + m s) ^ 2) 0 t) ∧
    (∀ t : ℝ, 0 ≤ t →
      Real.sinh (β t * r ^ 2) ^ 2 - r ^ 4 * (1 + m t) ^ 2 =
        Real.sinh (β 0 * r ^ 2) ^ 2 - r ^ 4 * (1 + m 0) ^ 2) ∧
    (r ≠ 0 → β 0 = 0 → m 0 = 0 → ∀ t : ℝ, 0 ≤ t → 1 ≤ (1 + m t) ^ 2) := by
  let Q : ℝ → ℝ := fun s => Real.sinh (β s * r ^ 2) ^ 2 - r ^ 4 * (1 + m s) ^ 2
  have hQd : ∀ t : ℝ, 0 ≤ t → HasDerivAt Q 0 t := by
    intro t ht
    have harg := (hβ t ht).mul_const (r ^ 2)
    have hsh := (Real.hasDerivAt_sinh (β t * r ^ 2)).comp t harg
    have h1 := hsh.pow 2
    have h2 := (((hm t ht).const_add 1).pow 2).const_mul (r ^ 4)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Function.comp_apply, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos _).ne']; ring
  have hQconst : ∀ t : ℝ, 0 ≤ t → Q t = Q 0 := by
    intro t ht
    have hanti : AntitoneOn Q (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs => (hQd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hQd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hQd s (interior_subset hs)).deriv])
    have hmono : MonotoneOn Q (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hQd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hQd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hQd s (interior_subset hs)).deriv])
    exact le_antisymm (hanti Set.left_mem_Ici ht ht) (hmono Set.left_mem_Ici ht ht)
  refine ⟨hQd, hQconst, ?_⟩
  intro hr hβ0 hm0 t ht
  have hQt := hQconst t ht
  dsimp only [Q] at hQt
  rw [hβ0, hm0, zero_mul, Real.sinh_zero] at hQt
  have hr4 : 0 < r ^ 4 := by positivity
  have hsh_nn : 0 ≤ Real.sinh (β t * r ^ 2) ^ 2 := sq_nonneg _
  nlinarith

/-- **D37 Theorem 4d (Diversity-Preservation MLP Amplification Requirement)**:
To defeat softmax attention contraction on balanced tokens (`tokenVar h ≥ tokenVar x > 0`),
the residual MLP gain must strictly exceed `1`: `|1 + m| ≥ 1 / |tanh(β r²)| > 1` (and `β r² ≠ 0`). -/
theorem coupled_diversity_preservation_mlp_req {β m r V₀ : ℝ} (hV : 0 < V₀)
    (hkeep : V₀ ≤ (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 * V₀) :
    Real.tanh (β * r ^ 2) ≠ 0 ∧ 1 < |1 + m| ∧ (|Real.tanh (β * r ^ 2)|)⁻¹ ≤ |1 + m| := by
  have hprod : 1 ≤ (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 := by nlinarith
  have htnz : Real.tanh (β * r ^ 2) ≠ 0 := by
    intro hz; rw [hz] at hprod; norm_num at hprod
  have htabs_pos : 0 < |Real.tanh (β * r ^ 2)| := abs_pos.mpr htnz
  have htabs_lt : |Real.tanh (β * r ^ 2)| < 1 := abs_tanh_lt_one (β * r ^ 2)
  have hmul_ge : 1 ≤ (|1 + m| * |Real.tanh (β * r ^ 2)|) ^ 2 := by
    rwa [mul_pow, sq_abs, sq_abs]
  have h1le : 1 ≤ |1 + m| * |Real.tanh (β * r ^ 2)| := by
    nlinarith [mul_nonneg (abs_nonneg (1 + m)) htabs_pos.le]
  have hinv_le : (|Real.tanh (β * r ^ 2)|)⁻¹ ≤ |1 + m| :=
    (inv_le_iff_one_le_mul₀ htabs_pos).mpr (by linarith)
  have h1lt : 1 < |1 + m| := lt_of_lt_of_le (one_lt_inv_iff₀.mpr ⟨htabs_pos, htabs_lt⟩) hinv_le
  exact ⟨htnz, h1lt, hinv_le⟩

/-! ### 5. Causal Attention + Residual MLP: `<BOS>` Collapse vs. Context-Free `1/L` Floor -/

/-- Maximum distance from the `<BOS>` sink token `x_0`: `D(x) = max_i ‖x_i - x_0‖`. -/
noncomputable def bosMaxDist {T : ℕ} (hT : 0 < T)
    {E : Type*} [SeminormedAddCommGroup E] (x : Fin T → E) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun i => ‖x i - x ⟨0, hT⟩‖

lemma norm_sub_bos_le_bosMaxDist {T : ℕ} (hT : 0 < T)
    {E : Type*} [SeminormedAddCommGroup E] (x : Fin T → E) (i : Fin T) :
    ‖x i - x ⟨0, hT⟩‖ ≤ bosMaxDist hT x :=
  Finset.le_sup' (f := fun j => ‖x j - x ⟨0, hT⟩‖) (Finset.mem_univ i)

lemma bosMaxDist_nonneg {T : ℕ} (hT : 0 < T)
    {E : Type*} [SeminormedAddCommGroup E] (x : Fin T → E) :
    0 ≤ bosMaxDist hT x :=
  le_trans (norm_nonneg _) (norm_sub_bos_le_bosMaxDist hT x ⟨0, hT⟩)

lemma exists_eq_bosMaxDist {T : ℕ} (hT : 0 < T)
    {E : Type*} [SeminormedAddCommGroup E] (x : Fin T → E) :
    ∃ i : Fin T, ‖x i - x ⟨0, hT⟩‖ = bosMaxDist hT x := by
  rcases Finset.exists_mem_eq_sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
    (fun i : Fin T => ‖x i - x ⟨0, hT⟩‖) with ⟨i, _, hi⟩
  exact ⟨i, hi.symm⟩

private lemma causal_attn_bos_fixed {T : ℕ} (hT : 0 < T)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Fin T → Fin T → ℝ) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcausal : ∀ i j : Fin T, i.val < j.val → A i j = 0)
    (x : Fin T → E) :
    attnApply A x ⟨0, hT⟩ = x ⟨0, hT⟩ := by
  unfold attnApply
  have hA00 : A ⟨0, hT⟩ ⟨0, hT⟩ = 1 := by
    have hsum := hrow ⟨0, hT⟩
    rw [Finset.sum_eq_single ⟨0, hT⟩] at hsum
    · exact hsum
    · intro j _ hj; exact hcausal ⟨0, hT⟩ j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h)))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single ⟨0, hT⟩]
  · rw [hA00, one_smul]
  · intro j _ hj
    rw [hcausal ⟨0, hT⟩ j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **D37 Theorem 5a (Causal Coupled Attention + Residual MLP Collapse Toward `<BOS>`)**:
For ANY `T ≥ 1`, ANY normed space `E`, ANY sequence of causal row-stochastic attention matrices
with `<BOS>` floor `m ≤ A_ℓ i 0`, `L_M`-Lipschitz MLPs `M_ℓ`, `0 ≤ α_ℓ ≤ 1`, and `β_ℓ ≥ 0`:
if `(1 + β_ℓ L_M)(1 - α_ℓ m) ≤ r`, then `bosMaxDist (x_L) ≤ r^L * bosMaxDist (x_0)`! -/
theorem causal_coupled_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (M : ℕ → E → E) (α β : ℕ → ℝ)
    {m L_M r : ℝ} (_hm : 0 ≤ m) (hLM : 0 ≤ L_M) (hr : 0 ≤ r)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcausal : ∀ ℓ (i j : Fin T), i.val < j.val → A ℓ i j = 0)
    (hbos : ∀ ℓ i, m ≤ A ℓ i ⟨0, hT⟩)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1) (hβ0 : ∀ ℓ, 0 ≤ β ℓ)
    (hrate : ∀ ℓ, (1 + β ℓ * L_M) * (1 - α ℓ * m) ≤ r)
    (x₀ : Fin T → E) (L : ℕ) :
    bosMaxDist hT (transIter A (fun _ => id) M α β x₀ L) ≤ r ^ L * bosMaxDist hT x₀ := by
  have hm_le : m ≤ 1 := by
    calc m ≤ A 0 ⟨0, hT⟩ ⟨0, hT⟩ := hbos 0 ⟨0, hT⟩
      _ ≤ ∑ j : Fin T, A 0 ⟨0, hT⟩ j :=
          Finset.single_le_sum (fun j _ => hnn 0 ⟨0, hT⟩ j) (Finset.mem_univ _)
      _ = 1 := hrow 0 ⟨0, hT⟩
  have hstep : ∀ ℓ (x : Fin T → E),
      bosMaxDist hT (transBlockStep (A ℓ) id (M ℓ) (α ℓ) (β ℓ) x) ≤ r * bosMaxDist hT x := by
    intro ℓ x
    set y := attnSubStep (A ℓ) id (α ℓ) x
    set D := bosMaxDist hT x
    have hD0 : 0 ≤ D := bosMaxDist_nonneg hT x
    have hy0 : y ⟨0, hT⟩ = x ⟨0, hT⟩ := by
      dsimp [y, attnSubStep]
      rw [causal_attn_bos_fixed hT (A ℓ) (hrow ℓ) (hcausal ℓ) x, ← add_smul]
      simp
    refine Finset.sup'_le _ _ fun i _ => ?_
    have hA_diff : ‖attnApply (A ℓ) x i - x ⟨0, hT⟩‖ ≤ (1 - m) * D := by
      have heq : attnApply (A ℓ) x i - x ⟨0, hT⟩ =
          ∑ j : Fin T, A ℓ i j • (x j - x ⟨0, hT⟩) := by
        unfold attnApply
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow ℓ i, one_smul]
      rw [heq]
      calc ‖∑ j : Fin T, A ℓ i j • (x j - x ⟨0, hT⟩)‖
          ≤ ∑ j : Fin T, ‖A ℓ i j • (x j - x ⟨0, hT⟩)‖ := norm_sum_le _ _
        _ = ∑ j : Fin T, A ℓ i j * ‖x j - x ⟨0, hT⟩‖ :=
            Finset.sum_congr rfl fun j _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn ℓ i j)]
        _ = ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, A ℓ i j * ‖x j - x ⟨0, hT⟩‖ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hT⟩), sub_self, norm_zero,
              mul_zero, zero_add]
        _ ≤ ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, A ℓ i j * D :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (norm_sub_bos_le_bosMaxDist hT x j) (hnn ℓ i j)
        _ = (∑ j ∈ Finset.univ.erase ⟨0, hT⟩, A ℓ i j) * D := (Finset.sum_mul _ _ _).symm
        _ = (1 - A ℓ i ⟨0, hT⟩) * D := by
            congr 1
            have := Finset.add_sum_erase Finset.univ (fun j => A ℓ i j) (Finset.mem_univ ⟨0, hT⟩)
            linarith [hrow ℓ i]
        _ ≤ (1 - m) * D := mul_le_mul_of_nonneg_right (by linarith [hbos ℓ i]) hD0
    have hy_diff : ‖y i - y ⟨0, hT⟩‖ ≤ (1 - α ℓ * m) * D := by
      rw [hy0]; dsimp [y, attnSubStep]
      have hsplit : (1 - α ℓ) • x i + α ℓ • attnApply (A ℓ) x i - x ⟨0, hT⟩ =
          (1 - α ℓ) • (x i - x ⟨0, hT⟩) + α ℓ • (attnApply (A ℓ) x i - x ⟨0, hT⟩) := by
        module
      rw [show attnApply (A ℓ) (fun j => x j) i = attnApply (A ℓ) x i from rfl, hsplit]
      calc ‖(1 - α ℓ) • (x i - x ⟨0, hT⟩) + α ℓ • (attnApply (A ℓ) x i - x ⟨0, hT⟩)‖
          ≤ ‖(1 - α ℓ) • (x i - x ⟨0, hT⟩)‖ + ‖α ℓ • (attnApply (A ℓ) x i - x ⟨0, hT⟩)‖ :=
            norm_add_le _ _
        _ = (1 - α ℓ) * ‖x i - x ⟨0, hT⟩‖ + α ℓ * ‖attnApply (A ℓ) x i - x ⟨0, hT⟩‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hα1 ℓ]), abs_of_nonneg (hα0 ℓ)]
        _ ≤ (1 - α ℓ) * D + α ℓ * ((1 - m) * D) :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_sub_bos_le_bosMaxDist hT x i)
              (by linarith [hα1 ℓ]))
              (mul_le_mul_of_nonneg_left hA_diff (hα0 ℓ))
        _ = (1 - α ℓ * m) * D := by ring
    have hm_diff : ‖mlpSubStep (M ℓ) (β ℓ) y i - mlpSubStep (M ℓ) (β ℓ) y ⟨0, hT⟩‖ ≤
        (1 + β ℓ * L_M) * ‖y i - y ⟨0, hT⟩‖ := by
      dsimp [mlpSubStep]
      have hsplit : y i + β ℓ • M ℓ (y i) - (y ⟨0, hT⟩ + β ℓ • M ℓ (y ⟨0, hT⟩)) =
          (y i - y ⟨0, hT⟩) + β ℓ • (M ℓ (y i) - M ℓ (y ⟨0, hT⟩)) := by rw [smul_sub]; abel
      rw [hsplit]
      calc ‖(y i - y ⟨0, hT⟩) + β ℓ • (M ℓ (y i) - M ℓ (y ⟨0, hT⟩))‖
          ≤ ‖y i - y ⟨0, hT⟩‖ + ‖β ℓ • (M ℓ (y i) - M ℓ (y ⟨0, hT⟩))‖ := norm_add_le _ _
        _ = ‖y i - y ⟨0, hT⟩‖ + β ℓ * ‖M ℓ (y i) - M ℓ (y ⟨0, hT⟩)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ0 ℓ)]
        _ ≤ ‖y i - y ⟨0, hT⟩‖ + β ℓ * (L_M * ‖y i - y ⟨0, hT⟩‖) := by
            have := mul_le_mul_of_nonneg_left (hMlip ℓ (y i) (y ⟨0, hT⟩)) (hβ0 ℓ); linarith
        _ = (1 + β ℓ * L_M) * ‖y i - y ⟨0, hT⟩‖ := by ring
    calc ‖transBlockStep (A ℓ) id (M ℓ) (α ℓ) (β ℓ) x i -
          transBlockStep (A ℓ) id (M ℓ) (α ℓ) (β ℓ) x ⟨0, hT⟩‖
        ≤ (1 + β ℓ * L_M) * ‖y i - y ⟨0, hT⟩‖ := hm_diff
      _ ≤ (1 + β ℓ * L_M) * ((1 - α ℓ * m) * D) :=
          mul_le_mul_of_nonneg_left hy_diff (by have := hβ0 ℓ; positivity)
      _ = ((1 + β ℓ * L_M) * (1 - α ℓ * m)) * D := by ring
      _ ≤ r * D := mul_le_mul_of_nonneg_right (hrate ℓ) hD0
  induction L with
  | zero => simp [transIter]
  | succ L ih =>
    calc bosMaxDist hT (transIter A (fun _ => id) M α β x₀ (L + 1))
        ≤ r * bosMaxDist hT (transIter A (fun _ => id) M α β x₀ L) := hstep L _
      _ ≤ r * (r ^ L * bosMaxDist hT x₀) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (L + 1) * bosMaxDist hT x₀ := by rw [pow_succ']; ring

/-- **D37 Theorem 5b (Context-Length-Independent Causal `1/L` Skip-Connection Floor)**:
Even when causal attention concentrates column mass `C_col = T` onto `<BOS>`, setting `α = β = 1/L`
preserves a strictly positive, **completely `T`-independent and `L`-independent** diversity floor:
`bosMaxDist (x_L) ≥ e^{-4 - 2 L_M} * bosMaxDist (x_0)` for ALL `L ≥ max 4 (2 L_M)`! -/
theorem causal_coupled_resnet_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (M : ℕ → E → E)
    {L_M : ℝ} (hLM : 0 ≤ L_M)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcausal : ∀ ℓ (i j : Fin T), i.val < j.val → A ℓ i j = 0)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    {L : ℕ} (hL4 : 4 ≤ L) (hLLM : 2 * L_M ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    Real.exp (-4 - 2 * L_M) * bosMaxDist hT x₀ ≤
      bosMaxDist hT (transIter A (fun _ => id) M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have h2L_le : 2 / (L : ℝ) ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hLML_le : L_M / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h1L_le : (L : ℝ)⁻¹ ≤ 1 := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    rw [inv_le_one_iff₀]; right; linarith
  have hstep : ∀ ℓ (x : Fin T → E),
      (1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ)) * bosMaxDist hT x ≤
        bosMaxDist hT (transBlockStep (A ℓ) id (M ℓ) (L : ℝ)⁻¹ (L : ℝ)⁻¹ x) := by
    intro ℓ x
    set y := attnSubStep (A ℓ) id (L : ℝ)⁻¹ x
    set D := bosMaxDist hT x
    have hy0 : y ⟨0, hT⟩ = x ⟨0, hT⟩ := by
      dsimp [y, attnSubStep]
      rw [causal_attn_bos_fixed hT (A ℓ) (hrow ℓ) (hcausal ℓ) x, ← add_smul]
      simp
    rcases exists_eq_bosMaxDist hT x with ⟨istar, histar⟩
    have hA_le : ‖attnApply (A ℓ) x istar - x ⟨0, hT⟩‖ ≤ D := by
      have heq : attnApply (A ℓ) x istar - x ⟨0, hT⟩ =
          ∑ j : Fin T, A ℓ istar j • (x j - x ⟨0, hT⟩) := by
        unfold attnApply
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow ℓ istar, one_smul]
      rw [heq]
      calc ‖∑ j : Fin T, A ℓ istar j • (x j - x ⟨0, hT⟩)‖
          ≤ ∑ j : Fin T, ‖A ℓ istar j • (x j - x ⟨0, hT⟩)‖ := norm_sum_le _ _
        _ = ∑ j : Fin T, A ℓ istar j * ‖x j - x ⟨0, hT⟩‖ :=
            Finset.sum_congr rfl fun j _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn ℓ istar j)]
        _ ≤ ∑ j : Fin T, A ℓ istar j * D :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (norm_sub_bos_le_bosMaxDist hT x j) (hnn ℓ istar j)
        _ = (∑ j : Fin T, A ℓ istar j) * D := (Finset.sum_mul _ _ _).symm
        _ = D := by rw [hrow ℓ istar, one_mul]
    have hy_ge : (1 - 2 / (L : ℝ)) * D ≤ ‖y istar - y ⟨0, hT⟩‖ := by
      rw [hy0]; dsimp [y, attnSubStep]
      have hsplit : (1 - (L : ℝ)⁻¹) • x istar + (L : ℝ)⁻¹ • attnApply (A ℓ) x istar - x ⟨0, hT⟩ =
          (1 - (L : ℝ)⁻¹) • (x istar - x ⟨0, hT⟩) +
            (L : ℝ)⁻¹ • (attnApply (A ℓ) x istar - x ⟨0, hT⟩) := by
        module
      rw [show attnApply (A ℓ) (fun j => x j) istar = attnApply (A ℓ) x istar from rfl, hsplit]
      have htri := norm_add_le
        ((1 - (L : ℝ)⁻¹) • (x istar - x ⟨0, hT⟩) +
          (L : ℝ)⁻¹ • (attnApply (A ℓ) x istar - x ⟨0, hT⟩))
        (-((L : ℝ)⁻¹ • (attnApply (A ℓ) x istar - x ⟨0, hT⟩)))
      simp only [add_neg_cancel_right, norm_neg] at htri
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg (inv_nonneg.mpr hLpos.le), histar] at htri
      have hmul := mul_le_mul_of_nonneg_left hA_le (inv_nonneg.mpr hLpos.le)
      have heq : (1 - 2 / (L : ℝ)) * D = (1 - (L : ℝ)⁻¹) * D - (L : ℝ)⁻¹ * D := by ring
      linarith
    have hm_ge : (1 - L_M / (L : ℝ)) * ‖y istar - y ⟨0, hT⟩‖ ≤
        ‖mlpSubStep (M ℓ) (L : ℝ)⁻¹ y istar - mlpSubStep (M ℓ) (L : ℝ)⁻¹ y ⟨0, hT⟩‖ := by
      dsimp [mlpSubStep]
      have hsplit : y istar + (L : ℝ)⁻¹ • M ℓ (y istar) -
            (y ⟨0, hT⟩ + (L : ℝ)⁻¹ • M ℓ (y ⟨0, hT⟩)) =
          (y istar - y ⟨0, hT⟩) + (L : ℝ)⁻¹ • (M ℓ (y istar) - M ℓ (y ⟨0, hT⟩)) := by
        rw [smul_sub]; abel
      rw [hsplit]
      have htri := norm_add_le
        ((y istar - y ⟨0, hT⟩) + (L : ℝ)⁻¹ • (M ℓ (y istar) - M ℓ (y ⟨0, hT⟩)))
        (-((L : ℝ)⁻¹ • (M ℓ (y istar) - M ℓ (y ⟨0, hT⟩))))
      simp only [add_neg_cancel_right, norm_neg] at htri
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hLpos.le)] at htri
      have hmul := mul_le_mul_of_nonneg_left (hMlip ℓ (y istar) (y ⟨0, hT⟩))
        (inv_nonneg.mpr hLpos.le)
      have heq : (1 - L_M / (L : ℝ)) * ‖y istar - y ⟨0, hT⟩‖ =
          ‖y istar - y ⟨0, hT⟩‖ - (L : ℝ)⁻¹ * (L_M * ‖y istar - y ⟨0, hT⟩‖) := by ring
      linarith
    calc (1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ)) * D
        = (1 - L_M / (L : ℝ)) * ((1 - 2 / (L : ℝ)) * D) := by ring
      _ ≤ (1 - L_M / (L : ℝ)) * ‖y istar - y ⟨0, hT⟩‖ :=
          mul_le_mul_of_nonneg_left hy_ge (by linarith)
      _ ≤ ‖transBlockStep (A ℓ) id (M ℓ) (L : ℝ)⁻¹ (L : ℝ)⁻¹ x istar -
            transBlockStep (A ℓ) id (M ℓ) (L : ℝ)⁻¹ (L : ℝ)⁻¹ x ⟨0, hT⟩‖ := hm_ge
      _ ≤ bosMaxDist hT (transBlockStep (A ℓ) id (M ℓ) (L : ℝ)⁻¹ (L : ℝ)⁻¹ x) :=
          norm_sub_bos_le_bosMaxDist hT _ istar
  have hbase_nn : 0 ≤ (1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hind : ∀ k : ℕ,
      ((1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ))) ^ k * bosMaxDist hT x₀ ≤
        bosMaxDist hT (transIter A (fun _ => id) M (fun _ => (L : ℝ)⁻¹)
          (fun _ => (L : ℝ)⁻¹) x₀ k) := by
    intro k
    induction k with
    | zero => simp [transIter]
    | succ k ih =>
      calc ((1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ))) ^ (k + 1) * bosMaxDist hT x₀
          = (1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ)) *
              (((1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ))) ^ k * bosMaxDist hT x₀) := by
              rw [pow_succ']; ring
        _ ≤ (1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ)) *
              bosMaxDist hT (transIter A (fun _ => id) M (fun _ => (L : ℝ)⁻¹)
                (fun _ => (L : ℝ)⁻¹) x₀ k) :=
            mul_le_mul_of_nonneg_left ih hbase_nn
        _ ≤ bosMaxDist hT (transIter A (fun _ => id) M (fun _ => (L : ℝ)⁻¹)
              (fun _ => (L : ℝ)⁻¹) x₀ (k + 1)) := hstep k _
  have he1 : Real.exp (-4 / (L : ℝ)) ≤ 1 - 2 / (L : ℝ) := by
    have h := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 2 / (L : ℝ)) h2L_le
    rwa [show -2 * (2 / (L : ℝ)) = -4 / (L : ℝ) by ring] at h
  have he2 : Real.exp (-2 * L_M / (L : ℝ)) ≤ 1 - L_M / (L : ℝ) := by
    have h := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ L_M / (L : ℝ)) hLML_le
    rwa [show -2 * (L_M / (L : ℝ)) = -2 * L_M / (L : ℝ) by ring] at h
  have hexp_L : Real.exp (-4 - 2 * L_M) ≤
      ((1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ))) ^ L := by
    calc Real.exp (-4 - 2 * L_M)
        = Real.exp ((L : ℝ) * (-2 * L_M / (L : ℝ) + -4 / (L : ℝ))) := by
            congr 1; field_simp [hLpos.ne']; ring
      _ = Real.exp (-2 * L_M / (L : ℝ) + -4 / (L : ℝ)) ^ L := Real.exp_nat_mul _ L
      _ = (Real.exp (-2 * L_M / (L : ℝ)) * Real.exp (-4 / (L : ℝ))) ^ L := by rw [Real.exp_add]
      _ ≤ ((1 - L_M / (L : ℝ)) * (1 - 2 / (L : ℝ))) ^ L :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul he2 he1 (Real.exp_pos _).le (by linarith)) L
  exact le_trans (mul_le_mul_of_nonneg_right hexp_L (bosMaxDist_nonneg hT x₀)) (hind L)

/-! ### 6. Concrete Quantitative Witness (`d37_coupled_attn_mlp_witness`) -/

/-- **D37 Concrete Witness**:
1. **Discrete Coupled Attention + Expansive MLP Phase Boundary** (`T = 2`, `A = [[3/4, 1/4], [1/4, 3/4]]`,
   `α = 1, V = id, M = id`): `β = 1/2` collapses as `(3/4)^{2L} V₀`, while `β = 3/2` grows as
   `(5/4)^{2L} V₀`!
2. **Real Softmax Attention Cubic Collapse** (`T = 2, β = 1, x = ![1/4, -1/4]`): `V₀ = 1/16`,
   and one step contracts to `V₁ ≤ 32 * (1/16)³ = 1/128` (and exact `V₁ = tanh(1/16)² * (1/16) ≤ 1/4096`)!
3. **Trained Coupled Attention + MLP Symmetry Breaking & Conservation** (`K = 2, T = 4, r = 1, c = 1`):
   at `(β₀, m₀) = (0, 0)`, `∂(-L)/∂β = 4 > 0` while `∂(-L)/∂m = 0` (attention must break symmetry
   first!), and any coupled flow preserves `sinh²(β t) - (1 + m t)² = -1` so `(1 + m t)² ≥ 1`!
4. **Causal `<BOS>` Sink Collapse vs. `1/L` Context-Free Floor** (`T = 3, L ≥ 4, L_M = 1`):
   `α = 1, m = 1/2, β = 1/2` collapses as `(3/4)^L D₀`, while `α = β = 1/L` guarantees
   `D(x_L) ≥ e^{-6} D(x₀)` for ALL causal attention matrices! -/
theorem d37_coupled_attn_mlp_witness :
    -- (1) Discrete coupled Attn + MLP phase boundary
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     let x₀ : Fin 2 → ℝ := ![1, -1]
     (∀ L : ℕ, tokenVar (transIter (fun _ => A) (fun _ => id) (fun _ => id)
         (fun _ => 1) (fun _ => 1 / 2) x₀ L) ≤ (3 / 4 : ℝ) ^ (2 * L) * tokenVar x₀) ∧
     (∀ L : ℕ, (5 / 4 : ℝ) ^ (2 * L) * tokenVar x₀ ≤
       tokenVar (transIter (fun _ => A) (fun _ => id) (fun _ => id)
         (fun _ => 1) (fun _ => 3 / 2) x₀ L))) ∧
    -- (2) Real softmax attention exact cubic collapse (256x drop in 1 step!)
    (let x : Fin 2 → ℝ := ![1 / 4, -1 / 4]
     tokenVar x = 1 / 16 ∧
     tokenVar (selfAttnApply 1 x) ≤ 1 / 4096) ∧
    -- (3) Exact trained coupled gradients at (β=0, m=0) for K=2, r=1, c=1
    (let s : Fin 4 → ℝ := fun i => if i.val < 2 then 1 else -1
     HasDerivAt (fun β' => coupledDiscLoss (K := 2) s (1 : ℝ) 1 β' 0) (-4) 0 ∧
     HasDerivAt (fun m' => coupledDiscLoss (K := 2) s (1 : ℝ) 1 0 m') 0 0) ∧
    -- (4) Causal `<BOS>` sink collapse vs. context-free `1/L` floor
    (let A_c : Fin 3 → Fin 3 → ℝ :=
       ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2]]
     let x₀ : Fin 3 → ℝ := ![0, 1, -1]
     (∀ L : ℕ, bosMaxDist (by norm_num)
         (transIter (fun _ => A_c) (fun _ => id) (fun _ => id)
           (fun _ => 1) (fun _ => 1 / 2) x₀ L) ≤ (3 / 4 : ℝ) ^ L * bosMaxDist (by norm_num) x₀) ∧
     (∀ L : ℕ, 4 ≤ L →
       Real.exp (-6) * bosMaxDist (by norm_num) x₀ ≤
         bosMaxDist (by norm_num)
           (transIter (fun _ => A_c) (fun _ => id) (fun _ => id)
             (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A x₀
    have hnn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, A i j = 1 := fun i => by
      fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num
    have hcol : ∀ j : Fin 2, ∑ i : Fin 2, A i j = 1 := fun j => by
      fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num
    have hfl : ∀ i j : Fin 2, (1 / 4 : ℝ) ≤ A i j := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    refine ⟨fun L => ?_, fun L => ?_⟩
    · exact coupled_attn_mlp_collapse_bound (by norm_num) (fun _ => A) (fun _ => id) (fun _ => id)
        (fun _ => 1) (fun _ => 1 / 2) (m := 1 / 4) (L_V := 1) (L_M := 1) (r := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ => hnn) (fun _ => hrow) (fun _ => hcol) (fun _ => hfl)
        (fun _ u v => by simp) (fun _ u v => by simp) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) x₀ L
    · -- Direct exact evaluation on x₀ = ![1, -1]: `A x₀ = (1/2) x₀`, `mlp = (5/2) (1/2) x₀ = (5/4) x₀`!
      have hiter : ∀ k : ℕ,
          transIter (fun _ => A) (fun _ => id) (fun _ => id)
            (fun _ => 1) (fun _ => 3 / 2) x₀ k = fun i => (5 / 4 : ℝ) ^ k * x₀ i := by
        intro k; induction k with
        | zero => ext i; simp [transIter]
        | succ k ih =>
          ext i
          simp only [transIter, ih, transBlockStep, mlpSubStep, attnSubStep, attnApply, id_eq,
            sub_self, zero_smul, one_smul, zero_add]
          fin_cases i <;> simp [A, x₀, Fin.sum_univ_two, pow_succ'] <;> ring
      rw [hiter L]
      have hstd := tokenStd_smul ((5 / 4 : ℝ) ^ L) x₀
      have hsq := congrArg (· ^ 2) hstd
      simp only [tokenStd_sq, mul_pow, sq_abs, smul_eq_mul] at hsq
      rw [show (5 / 4 : ℝ) ^ (2 * L) = ((5 / 4 : ℝ) ^ L) ^ 2 by rw [← pow_mul, mul_comm]]
      linarith
  · intro x
    have hmean : tokenMean x = 0 := by unfold tokenMean; simp [x, Fin.sum_univ_two]; norm_num
    have hvar : tokenVar x = 1 / 16 := by
      unfold tokenVar; rw [hmean]; simp [x, Fin.sum_univ_two]; norm_num
    refine ⟨hvar, ?_⟩
    have hbal : (Finset.univ.filter (fun i : Fin 2 => (![1, -1] : Fin 2 → ℝ) i = 1)).card = 1 := by
      have hset : Finset.univ.filter (fun i : Fin 2 => (![1, -1] : Fin 2 → ℝ) i = 1) = {0} := by
        ext i; fin_cases i <;> norm_num
      rw [hset]; simp
    have hxeq : x = fun i => (0 : ℝ) + (![1, -1] : Fin 2 → ℝ) i • (1 / 4 : ℝ) := by
      ext i; fin_cases i <;> simp [x] <;> norm_num
    have hVA := (selfAttn_balanced_tokens_exact (K := 1) (by norm_num) 1 0 (1 / 4) (0 : ℝ) (1 / 4 : ℝ)
      (![1, -1] : Fin 2 → ℝ)
      (fun i => by fin_cases i <;> simp) hbal (inner_zero_left _) (by norm_num)).2.2.1
    rw [← hxeq] at hVA
    rw [hVA, hvar]
    have ht : |Real.tanh (1 * (1 / 4 : ℝ) ^ 2)| ≤ |1 * (1 / 4 : ℝ) ^ 2| := by
      have h0 : Real.tanh 0 = 0 := by simp [Real.tanh_eq_sinh_div_cosh]
      have h := abs_tanh_sub_le (1 * (1 / 4 : ℝ) ^ 2) 0
      rwa [h0, sub_zero, sub_zero] at h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, sq_abs] at hsq
    nlinarith
  · intro s
    have hbal : (Finset.univ.filter (fun i : Fin 4 => s i = 1)).card = 2 := by
      have hset : Finset.univ.filter (fun i : Fin 4 => s i = 1) = {0, 1} := by
        ext i; fin_cases i <;> simp [s] <;> norm_num
      rw [hset]; decide
    have hpm : ∀ i : Fin 4, s i = 1 ∨ s i = -1 := fun i => by
      dsimp [s]; split_ifs <;> simp
    have hgrads := coupledDiscLoss_eq_and_grads (K := 2) (by norm_num) s (1 : ℝ) 1 1 0 0
      hpm hbal (by norm_num)
    have hg1 := hgrads.2.1
    have hg2 := hgrads.2.2
    refine ⟨hg1.congr_deriv ?_, hg2.congr_deriv ?_⟩
    · simp [Real.cosh_zero, Real.tanh_eq_sinh_div_cosh]; norm_num
    · simp [Real.tanh_eq_sinh_div_cosh]
  · intro A_c x₀
    have hnn : ∀ i j : Fin 3, 0 ≤ A_c i j := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [A_c] <;> norm_num
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, A_c i j = 1 := fun i => by
      fin_cases i <;> simp [A_c, Fin.sum_univ_three] <;> norm_num
    have hcausal : ∀ i j : Fin 3, i.val < j.val → A_c i j = 0 := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [A_c]
    have hbos : ∀ i : Fin 3, (1 / 2 : ℝ) ≤ A_c i ⟨0, by norm_num⟩ := fun i => by
      fin_cases i <;> simp [A_c] <;> norm_num
    refine ⟨fun L => ?_, fun L hL => ?_⟩
    · exact causal_coupled_collapse_bound (by norm_num) (fun _ => A_c) (fun _ => id)
        (fun _ => 1) (fun _ => 1 / 2) (m := 1 / 2) (L_M := 1) (r := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num)
        (fun _ => hnn) (fun _ => hrow) (fun _ => hcausal) (fun _ => hbos)
        (fun _ u v => by simp) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) x₀ L
    · have h := causal_coupled_resnet_floor (by norm_num) (fun _ => A_c) (fun _ => id)
        (L_M := 1) (by norm_num) (fun _ => hnn) (fun _ => hrow) (fun _ => hcausal)
        (fun _ u v => by simp) hL (by
          have h4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          linarith) x₀
      norm_num at h ⊢
      exact h

end TheoryLab.NNSubRiemannian.D37
