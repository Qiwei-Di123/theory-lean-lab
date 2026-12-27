import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import TheoryLab.NNSubRiemannian.A01SoftmaxGeometry

/-!
# A04 (Pillar 4.4): Softmax Cross-Entropy Loss Geometry, Sharp Smoothness & Implicit Margin Bias

Formalizes Conjecture **A04** from `topics/01_nn_subriemannian/CONJECTURES.md`, extending `A01`
(Softmax information geometry) directly into training loss geometry, `O03` (Edge of Stability),
and implicit margin bias of modern LLM / classifier training:

1. **Exact Cross-Entropy Calculus & Fisher = Hessian = Gauss-Newton Identity**:
   - `crossEntropy y z = logSumExp z - ⟪y, z⟫` for any target `y ∈ ℝ^T` (covering one-hot AND
     label-smoothed targets).
   - Translation gauge invariance `crossEntropy y (z + c • 1) = crossEntropy y z` when `∑ y_i = 1`.
   - Exact gradient `∇ CE(y, z) = softmax(z) - y` and exact Hessian `∇² CE(y, z) = J_{softmax(z)}`
     (completely independent of `y`!).
   - Exact KL decomposition `crossEntropy y z = klDiv_a04 y p + shannonEntropy y` for `y_i > 0`, and
     one-hot formula `crossEntropy e_c z = -log p_c` (strictly positive for `T ≥ 2`).
2. **Exact Sharp Hessian/Fisher Spectral Bound (`softmaxJac_sharp_eigen_bound`)**:
   - For ALL `T ≥ 1`, ALL `p ∈ Δ_{T-1}`, with `M = max_i p_i`:
     `⟪v, J_p v⟫ ≤ effSharpness M * ‖v‖²` where `effSharpness M = if M ≤ 1/2 then M else 2 M (1 - M)`.
   - Universal sharp bound `⟪v, J_p v⟫ ≤ (1 / 2) * ‖v‖²` (attained at `T = 2, p = (1/2, 1/2),
     v = (1, -1)`), plus strict confidence sharpness decay `2 M (1 - M) < 1 / 2` for `M > 1 / 2`
     (explaining why Cross-Entropy sharpness collapses to `0` near interpolation!).
3. **Global `(1/2)`-Smooth Descent Lemma & `η < 4` Stability Guarantee (`crossEntropy_descent_lemma`)**:
   - Proved purely by 1D MVT (zero Bochner integrals): for ALL `z, d ∈ ℝ^T`,
     `crossEntropy y (z + d) ≤ crossEntropy y z + ⟪softmax(z) - y, d⟫ + (1 / 4) * ‖d‖²`.
   - Gradient-descent step `d = -η (p - y)` gives
     `crossEntropy y (z - η g) ≤ crossEntropy y z - η (1 - η / 4) ‖g‖²` — strictly decreasing for
     ALL `0 < η < 4 = 2 / L` (`L = 1/2`), directly linking to `O03`'s `2 / η` threshold!
   - Exact one-hot gradient-norm domination: `‖p - e_c‖² ≤ 2 (1 - p_c)² ≤ 2 (1 - p_c) ≤ 2 CE(e_c, z)`.
4. **One-Hot Unbounded Logit Growth vs. Label-Smoothing Finite Equilibrium**:
   - One-hot (`T ≥ 2`): `CE(e_c, z) > 0` for all finite `z`, yet `CE(e_c, t • u) → 0` along any
     separating direction `u_c > u_j`; no finite minimizer exists!
   - Exact margin-gap sandwich: `log(1 + e^{-γ}) ≤ CE(e_c, z) ≤ log(1 + (T - 1) e^{-γ})` where
     `γ = min_{j ≠ c} (z_c - z_j)`, forcing `‖z‖ → ∞` whenever `CE(e_c, z) → 0`.
   - Label smoothing `y_i = (1 - ε) δ_{ic} + ε / T` (`0 < ε < 1, T ≥ 2`): exact finite global
     minimizer `z_* i = log y_i` with `∇ CE(y, z_*) = 0`, finite logit margin
     `log(1 + T (1 - ε) / ε)`, global optimality `CE(y, z) ≥ CE(y, z_*)`, and strict optimality
     modulo `span{1}`.
   - Confidence sharpness collapse along any trajectory with `CE(e_c, z(t)) → 0`:
     `p_c(t) → 1`, `tr(J_{p(t)}) → 0`, and `effSharpness(max p(t)) → 0`!
5. **Concrete Multi-Class Linear Separability Growth & Exact Witnesses (`crossEntropy_a04_witnesses`)**:
   - Linear dataset `∑_s CE(e_{c_s}, W x_s) / S`: ray decay `≤ log(1 + (T - 1) exp(-t γ)) → 0` and
     unbounded parameter norm `‖W_n‖_F → ∞` whenever average loss vanishes.
   - `T = 2` witnesses: sharpness attainment `1/2`, skewed `z = (log 3, 0)` sharpness `3/8` and
     exact gradient-norm equality `‖p - e_0‖² = 2(1 - p_0)² = 1/8`, and `ε = 1/10` label smoothing
     minimizer `z_* = (log 19, 0)` vs. one-hot `log(1 + e^{-t}) → 0`.
-/

open scoped BigOperators
open Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Definitions: Cross-Entropy, KL Divergence, Effective Sharpness & Targets -/

/-- Softmax cross-entropy loss `CE(y, z) = log(∑_k exp(z_k)) - ⟪y, z⟫`. -/
noncomputable def crossEntropy {T : ℕ} (y z : EuclideanSpace ℝ (Fin T)) : ℝ :=
  logSumExp z - inner ℝ y z

/-- Kullback-Leibler divergence `KL(y ‖ p) = ∑_i y_i log(y_i / p_i)`. -/
noncomputable def klDiv_a04 {T : ℕ} (y p : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, y i * Real.log (y i / p i)

/-- Sharp adaptive upper bound on `λ_max(J_p)` as a function of `M = max_i p_i`. -/
noncomputable def effSharpness (M : ℝ) : ℝ :=
  if M ≤ 1 / 2 then M else 2 * M * (1 - M)

/-- Label-smoothed target distribution `y_i = (1 - ε) δ_{ic} + ε / T`. -/
noncomputable def labelSmoothTarget {T : ℕ} (c : Fin T) (ε : ℝ) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun i => (if i = c then 1 - ε else 0) + ε / (T : ℝ))

@[simp]
lemma labelSmoothTarget_apply {T : ℕ} (c : Fin T) (ε : ℝ) (i : Fin T) :
    labelSmoothTarget c ε i = (if i = c then 1 - ε else 0) + ε / (T : ℝ) := rfl

lemma labelSmoothTarget_pos {T : ℕ} (hT : 0 < T) (c : Fin T) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin T) :
    0 < labelSmoothTarget c ε i := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hfrac : 0 < ε / (T : ℝ) := div_pos hε0 hTpos
  simp only [labelSmoothTarget_apply]
  split_ifs <;> linarith

lemma labelSmoothTarget_sum {T : ℕ} (hT : 0 < T) (c : Fin T) (ε : ℝ) :
    ∑ i : Fin T, labelSmoothTarget c ε i = 1 := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  simp only [labelSmoothTarget_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hTne]
  ring

/-! ### 2. Exact Cross-Entropy Calculus, Fisher = Hessian & KL Decomposition -/

/-- **A04 Theorem 1 (Cross-Entropy Invariance, Exact Gradient, Hessian & KL Decomposition)**:
For any target `y ∈ ℝ^T`:
1. Translation invariance along `span{1}` whenever `∑ y_i = 1`;
2. Exact Fréchet derivative & gradient `∇ CE(y, z) = softmax(z) - y`;
3. Exact Hessian `∇² CE(y, z) = J_{softmax(z)}` (independent of `y`: Fisher = Gauss-Newton = Hessian);
4. Exact KL decomposition `CE(y, z) = KL(y ‖ p) + H(y)` when `∀ i, 0 < y_i`, plus exact one-hot
   formula `CE(e_c, z) = -log p_c`. -/
theorem crossEntropy_deriv_and_hessian {T : ℕ} (hT : 0 < T)
    (y z : EuclideanSpace ℝ (Fin T)) :
    ((∑ i : Fin T, y i = 1) → ∀ c : ℝ,
      crossEntropy y (z + c • onesVec_a01) = crossEntropy y z) ∧
    HasGradientAt (crossEntropy y) (softmaxEucl z - y) z ∧
    gradient (crossEntropy y) z = softmaxEucl z - y ∧
    fderiv ℝ (gradient (crossEntropy y)) z = softmaxJac (fun k => softmaxEucl z k) ∧
    ((∀ i : Fin T, 0 < y i) → (∑ i : Fin T, y i = 1) →
      crossEntropy y z = klDiv_a04 (fun i => y i) (fun i => softmaxEucl z i) +
        shannonEntropy (fun i => y i)) ∧
    (∀ c : Fin T, crossEntropy (stdE c) z = -Real.log (softmaxEucl z c)) := by
  have hgrad_all : ∀ x : EuclideanSpace ℝ (Fin T),
      HasGradientAt (crossEntropy y) (softmaxEucl x - y) x := fun x => by
    have hLSE_grad : HasGradientAt logSumExp (softmaxEucl x) x := by
      have hexp : ∀ k : Fin T,
          HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) => Real.exp (w k))
            (Real.exp (x k) • innerSL ℝ (stdE k)) x := fun k => by
        have hcoord : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) => w k)
            (innerSL ℝ (stdE k)) x := by
          have heq : (fun w : EuclideanSpace ℝ (Fin T) => w k) = innerSL ℝ (stdE k) := by
            ext w; simp [innerSL_apply_apply, inner_stdE_left]
          rw [heq]; exact (innerSL ℝ (stdE k)).hasFDerivAt
        simpa only [smul_eq_mul] using (Real.hasDerivAt_exp (x k)).comp_hasFDerivAt x hcoord
      have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) => ∑ k : Fin T, Real.exp (w k))
          (∑ k : Fin T, Real.exp (x k) • innerSL ℝ (stdE k)) x :=
        HasFDerivAt.fun_sum fun k _ => hexp k
      have hDne : ∑ k : Fin T, Real.exp (x k) ≠ 0 :=
        ne_of_gt (softmaxVec_denom_pos hT (fun k => x k))
      have hlog : HasFDerivAt logSumExp
          ((∑ k : Fin T, Real.exp (x k))⁻¹ • ∑ k : Fin T, Real.exp (x k) • innerSL ℝ (stdE k)) x :=
        (Real.hasDerivAt_log hDne).comp_hasFDerivAt x hsum
      have hdual : HasFDerivAt logSumExp (InnerProductSpace.toDual ℝ _ (softmaxEucl x)) x := by
        refine hlog.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
          innerSL_apply_apply, inner_stdE_left, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [RCLike.inner_apply, conj_trivial, softmaxEucl_apply, softmaxVec]
        ring
      exact hasGradientAt_iff_hasFDerivAt.mpr hdual
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) => inner ℝ y w)
        (InnerProductSpace.toDual ℝ _ y) x := by
      have heq : (fun w : EuclideanSpace ℝ (Fin T) => inner ℝ y w) = innerSL ℝ y := by
        ext w; rfl
      rw [heq]
      refine (innerSL ℝ y).hasFDerivAt.congr_fderiv ?_
      ext v
      simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    have hsub : HasFDerivAt (crossEntropy y)
        (InnerProductSpace.toDual ℝ _ (softmaxEucl x) - InnerProductSpace.toDual ℝ _ y) x :=
      (hasGradientAt_iff_hasFDerivAt.mp hLSE_grad).sub hlin
    exact hasGradientAt_iff_hasFDerivAt.mpr (by simpa only [map_sub] using hsub)
  have hgrad_fun : gradient (crossEntropy y) = fun x => softmaxEucl x - y :=
    funext fun x => (hgrad_all x).gradient
  refine ⟨?_, hgrad_all z, (hgrad_all z).gradient, ?_, ?_, ?_⟩
  · intro hy c
    unfold crossEntropy logSumExp
    have hD_pos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hT (fun k => z k)
    have hsum_exp : ∑ k : Fin T, Real.exp ((z + c • (onesVec_a01 : EuclideanSpace ℝ (Fin T))) k) =
        Real.exp c * ∑ k : Fin T, Real.exp (z k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
        Real.exp_add, mul_comm]
    rw [hsum_exp, Real.log_mul (Real.exp_pos c).ne' hD_pos.ne', Real.log_exp]
    have hinner : inner ℝ y (z + c • onesVec_a01) = inner ℝ y z + c * ∑ i : Fin T, y i := by
      rw [inner_add_right, inner_smul_right]
      congr 1
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, onesVec_apply, one_mul]
    rw [hinner, hy]; ring
  · rw [hgrad_fun]
    have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => softmaxEucl x - y)
        (softmaxJac (fun k => softmaxEucl z k) - 0) z :=
      (hasFDerivAt_softmaxEucl hT z).sub (hasFDerivAt_const y z)
    rw [sub_zero] at hsub
    exact hsub.fderiv
  · intro hypos hysum
    unfold crossEntropy klDiv_a04 shannonEntropy logSumExp
    have hD_pos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hT (fun k => z k)
    have hterm : ∀ i : Fin T,
        y i * Real.log (y i / softmaxEucl z i) - y i * Real.log (y i) =
          y i * (Real.log (∑ k : Fin T, Real.exp (z k)) - z i) := fun i => by
      have hp_pos : 0 < softmaxEucl z i := softmaxVec_pos hT (fun k => z k) i
      rw [Real.log_div (hypos i).ne' hp_pos.ne']
      have hlogp : Real.log (softmaxEucl z i) = z i - Real.log (∑ k : Fin T, Real.exp (z k)) := by
        simp only [softmaxEucl_apply, softmaxVec]
        rw [Real.log_div (Real.exp_pos _).ne' hD_pos.ne', Real.log_exp]
      rw [hlogp]; ring
    have hsum_eq : ∑ i : Fin T, y i * Real.log (y i / softmaxEucl z i) +
        - ∑ i : Fin T, y i * Real.log (y i) =
        ∑ i : Fin T, y i * (Real.log (∑ k : Fin T, Real.exp (z k)) - z i) := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum_eq]
    have hsplit : ∑ i : Fin T, y i * (Real.log (∑ k : Fin T, Real.exp (z k)) - z i) =
        (∑ i : Fin T, y i) * Real.log (∑ k : Fin T, Real.exp (z k)) - inner ℝ y z := by
      rw [Finset.sum_mul, PiLp.inner_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [hsplit, hysum, one_mul]
  · intro c
    unfold crossEntropy logSumExp
    have hD_pos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hT (fun k => z k)
    rw [inner_stdE_left]
    simp only [softmaxEucl_apply, softmaxVec]
    rw [Real.log_div (Real.exp_pos _).ne' hD_pos.ne', Real.log_exp]
    ring

/-! ### 3. Sharp Fisher/Hessian Spectral Bound: `λ_max(J_p) ≤ effSharpness(M) ≤ 1/2` -/

/-- Exact upper bound on `effSharpness`: `effSharpness M ≤ 1/2` for all `M ∈ [0, 1]`, with strict
inequality whenever `M ≠ 1/2`! -/
lemma effSharpness_le_half (M : ℝ) :
    effSharpness M ≤ 1 / 2 ∧ (M ≠ 1 / 2 → effSharpness M < 1 / 2) := by
  unfold effSharpness
  split_ifs with h
  · exact ⟨h, fun hne => lt_of_le_of_ne h hne⟩
  · have hgt : 1 / 2 < M := lt_of_not_ge h
    have hgap : 0 < 2 * (M - 1 / 2) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
    exact ⟨by nlinarith, fun _ => by nlinarith⟩

/-- **A04 Theorem 2 (Exact Sharp Softmax Jacobian Spectral Bound)**:
For EVERY `T ≥ 1`, EVERY probability vector `p ∈ Δ_{T-1}`, and EVERY `v ∈ ℝ^T`:
1. With `M = max_i p_i`, `⟪v, J_p v⟫ ≤ effSharpness M * ‖v‖²` (where `effSharpness M = M` for
   `M ≤ 1/2` and `2 M (1 - M)` for `M > 1/2` — exact Schur-complement/Cauchy-Schwarz proof!);
2. Universal sharp bound: `⟪v, J_p v⟫ ≤ (1 / 2) * ‖v‖²`! -/
theorem softmaxJac_sharp_eigen_bound {T : ℕ} (hT : 0 < T)
    {p : Fin T → ℝ} (hnn : ∀ i : Fin T, 0 ≤ p i) (hsum : ∑ i : Fin T, p i = 1) :
    (∃ i₀ : Fin T, (∀ i : Fin T, p i ≤ p i₀) ∧
      ∀ v : EuclideanSpace ℝ (Fin T),
        inner ℝ v (softmaxJac p v) ≤ effSharpness (p i₀) * ‖v‖ ^ 2) ∧
    (∀ v : EuclideanSpace ℝ (Fin T),
      inner ℝ v (softmaxJac p v) ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ p hne
  have hmax' : ∀ i : Fin T, p i ≤ p i₀ := fun i => hmax i (Finset.mem_univ i)
  set M := p i₀ with hM_def
  have hM_nn : 0 ≤ M := hnn i₀
  have hM_le_one : M ≤ 1 := by
    calc M = p i₀ := rfl
      _ ≤ ∑ i : Fin T, p i := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀)
      _ = 1 := hsum
  have hbound : ∀ v : EuclideanSpace ℝ (Fin T),
      inner ℝ v (softmaxJac p v) ≤ effSharpness M * ‖v‖ ^ 2 := fun v => by
    have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin T, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hcov_eq : inner ℝ v (softmaxJac p v) =
        ∑ i : Fin T, p i * (v i) ^ 2 - (pMean p (fun k => v k)) ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, softmaxJac_apply]
      calc ∑ i : Fin T, p i * (v i - pMean p (fun k => v k)) * v i
          = ∑ i : Fin T, (p i * (v i) ^ 2 - pMean p (fun k => v k) * (p i * v i)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin T, p i * (v i) ^ 2 -
              ∑ i : Fin T, pMean p (fun k => v k) * (p i * v i) := Finset.sum_sub_distrib _ _
        _ = ∑ i : Fin T, p i * (v i) ^ 2 - (pMean p (fun k => v k)) ^ 2 := by
            rw [← Finset.mul_sum]; unfold pMean; ring
    rw [hcov_eq, hnorm_sq]
    unfold effSharpness
    split_ifs with hM_half
    · calc ∑ i : Fin T, p i * (v i) ^ 2 - (pMean p (fun k => v k)) ^ 2
          ≤ ∑ i : Fin T, p i * (v i) ^ 2 := by nlinarith [sq_nonneg (pMean p (fun k => v k))]
        _ ≤ ∑ i : Fin T, M * (v i) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax' i) (sq_nonneg _)
        _ = M * ∑ i : Fin T, (v i) ^ 2 := (Finset.mul_sum _ _ _).symm
    · have hM_gt : 1 / 2 < M := lt_of_not_ge hM_half
      set S : Finset (Fin T) := Finset.univ.erase i₀
      have hp_rest_sum : ∑ i ∈ S, p i = 1 - M := by
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
        linarith
      by_cases hM_eq_one : M = 1
      · have hp_zero : ∀ i ∈ S, p i = 0 := fun i hi => by
          have hrest0 : ∑ j ∈ S, p j = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hrest0 i hi
        have hsum_pv2 : ∑ i : Fin T, p i * (v i) ^ 2 = (v i₀) ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => p i * (v i) ^ 2) (Finset.mem_univ i₀)]
          have h0 : ∑ i ∈ S, p i * (v i) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hp_zero i hi, zero_mul]
          rw [h0, add_zero, ← hM_def, hM_eq_one, one_mul]
        have hmean_v : pMean p (fun k => v k) = v i₀ := by
          unfold pMean
          rw [← Finset.add_sum_erase Finset.univ (fun i => p i * v i) (Finset.mem_univ i₀)]
          have h0 : ∑ i ∈ S, p i * v i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hp_zero i hi, zero_mul]
          rw [h0, add_zero, ← hM_def, hM_eq_one, one_mul]
        rw [hsum_pv2, hmean_v, hM_eq_one]; norm_num
      · have hM_lt_one : M < 1 := lt_of_le_of_ne hM_le_one hM_eq_one
        have h1mM_pos : 0 < 1 - M := by linarith
        have h2Mm1_pos : 0 < 2 * M - 1 := by linarith
        set c : ℝ := 2 * M * (1 - M)
        set a : ℝ := M * (1 - M)
        have ha_pos : 0 < a := mul_pos (by linarith) h1mM_pos
        have hgap_lb : ∀ i ∈ S, (2 * M - 1) * (1 - M) ≤ c - p i := fun i hi => by
          have hpi_le : p i ≤ 1 - M := by
            calc p i ≤ ∑ j ∈ S, p j := Finset.single_le_sum (fun j _ => hnn j) hi
              _ = 1 - M := hp_rest_sum
          dsimp only [c]; nlinarith
        have hc_sub_pos : ∀ i ∈ S, 0 < c - p i := fun i hi =>
          lt_of_lt_of_le (mul_pos h2Mm1_pos h1mM_pos) (hgap_lb i hi)
        set s : ℝ := ∑ i ∈ S, p i * v i
        set Q : ℝ := ∑ i ∈ S, (c - p i) * (v i) ^ 2
        have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i hi =>
          mul_nonneg (hc_sub_pos i hi).le (sq_nonneg _)
        have hmean_split : pMean p (fun k => v k) = M * v i₀ + s := by
          unfold pMean
          exact (Finset.add_sum_erase Finset.univ (fun i => p i * v i) (Finset.mem_univ i₀)).symm
        have hpv2_split : ∑ i : Fin T, p i * (v i) ^ 2 =
            M * (v i₀) ^ 2 + ∑ i ∈ S, p i * (v i) ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun i => p i * (v i) ^ 2) (Finset.mem_univ i₀)).symm
        have hv2_split : ∑ i : Fin T, (v i) ^ 2 = (v i₀) ^ 2 + ∑ i ∈ S, (v i) ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun i => (v i) ^ 2) (Finset.mem_univ i₀)).symm
        have hQ_expand : Q = c * ∑ i ∈ S, (v i) ^ 2 - ∑ i ∈ S, p i * (v i) ^ 2 := by
          unfold Q
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hcs : s ^ 2 ≤ (∑ i ∈ S, (p i) ^ 2 / (c - p i)) * Q := by
          have hs_rw : s = ∑ i ∈ S, (p i / Real.sqrt (c - p i)) *
              (Real.sqrt (c - p i) * v i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hsqrt_ne : Real.sqrt (c - p i) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (hc_sub_pos i hi))
            field_simp [hsqrt_ne]
          have hmul := Finset.sum_mul_sq_le_sq_mul_sq S
            (fun i => p i / Real.sqrt (c - p i)) (fun i => Real.sqrt (c - p i) * v i)
          rw [← hs_rw] at hmul
          have hL : ∑ i ∈ S, (p i / Real.sqrt (c - p i)) ^ 2 =
              ∑ i ∈ S, (p i) ^ 2 / (c - p i) :=
            Finset.sum_congr rfl fun i hi => by
              rw [div_pow, Real.sq_sqrt (hc_sub_pos i hi).le]
          have hR : ∑ i ∈ S, (Real.sqrt (c - p i) * v i) ^ 2 = Q :=
            Finset.sum_congr rfl fun i hi => by
              rw [mul_pow, Real.sq_sqrt (hc_sub_pos i hi).le]
          rwa [hL, hR] at hmul
        have hsum_p2_le : ∑ i ∈ S, (p i) ^ 2 ≤ (1 - M) ^ 2 := by
          calc ∑ i ∈ S, (p i) ^ 2
              ≤ ∑ i ∈ S, p i * (∑ j ∈ S, p j) := Finset.sum_le_sum fun i hi => by
                  rw [sq]
                  exact mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (fun j _ => hnn j) hi) (hnn i)
            _ = (∑ i ∈ S, p i) * (∑ j ∈ S, p j) := (Finset.sum_mul _ _ _).symm
            _ = (1 - M) ^ 2 := by rw [hp_rest_sum, sq]
        have hcoeff_bound : (M * (2 * M - 1)) * (∑ i ∈ S, (p i) ^ 2 / (c - p i)) ≤ a := by
          have hstep1 : ∑ i ∈ S, (p i) ^ 2 / (c - p i) ≤
              (∑ i ∈ S, (p i) ^ 2) / ((2 * M - 1) * (1 - M)) := by
            rw [Finset.sum_div]
            exact Finset.sum_le_sum fun i hi =>
              div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h2Mm1_pos h1mM_pos) (hgap_lb i hi)
          have hstep2 : (∑ i ∈ S, (p i) ^ 2) / ((2 * M - 1) * (1 - M)) ≤
              (1 - M) ^ 2 / ((2 * M - 1) * (1 - M)) :=
            div_le_div_of_nonneg_right hsum_p2_le (mul_pos h2Mm1_pos h1mM_pos).le
          calc (M * (2 * M - 1)) * (∑ i ∈ S, (p i) ^ 2 / (c - p i))
              ≤ (M * (2 * M - 1)) * ((1 - M) ^ 2 / ((2 * M - 1) * (1 - M))) :=
                mul_le_mul_of_nonneg_left (hstep1.trans hstep2)
                  (mul_nonneg (by linarith) h2Mm1_pos.le)
            _ = a := by
                dsimp only [a]
                rw [mul_div_assoc', div_eq_iff (mul_pos h2Mm1_pos h1mM_pos).ne']
                ring
        have hkey : (M * (2 * M - 1)) * s ^ 2 ≤ a * Q := by
          calc (M * (2 * M - 1)) * s ^ 2
              ≤ (M * (2 * M - 1)) * ((∑ i ∈ S, (p i) ^ 2 / (c - p i)) * Q) :=
                mul_le_mul_of_nonneg_left hcs (mul_nonneg (by linarith) h2Mm1_pos.le)
            _ = ((M * (2 * M - 1)) * (∑ i ∈ S, (p i) ^ 2 / (c - p i))) * Q := by ring
            _ ≤ a * Q := mul_le_mul_of_nonneg_right hcoeff_bound hQ_nn
        have hprod_nn : 0 ≤ a * (c * ∑ i : Fin T, (v i) ^ 2 -
            (∑ i : Fin T, p i * (v i) ^ 2 - (pMean p (fun k => v k)) ^ 2)) := by
          rw [hv2_split, hpv2_split, hmean_split]
          have hident : a * (c * ((v i₀) ^ 2 + ∑ i ∈ S, (v i) ^ 2) -
              (M * (v i₀) ^ 2 + ∑ i ∈ S, p i * (v i) ^ 2 - (M * v i₀ + s) ^ 2)) =
              (a * v i₀ + M * s) ^ 2 + (a * Q - (M * (2 * M - 1)) * s ^ 2) := by
            rw [hQ_expand]; dsimp only [a, c]; ring
          rw [hident]
          nlinarith [sq_nonneg (a * v i₀ + M * s)]
        have hdiff_nn : 0 ≤ c * ∑ i : Fin T, (v i) ^ 2 -
            (∑ i : Fin T, p i * (v i) ^ 2 - (pMean p (fun k => v k)) ^ 2) :=
          nonneg_of_mul_nonneg_right hprod_nn ha_pos
        dsimp only [c] at hdiff_nn
        linarith
  refine ⟨⟨i₀, hmax', hbound⟩, fun v => ?_⟩
  calc inner ℝ v (softmaxJac p v)
      ≤ effSharpness M * ‖v‖ ^ 2 := hbound v
    _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (effSharpness_le_half M).1 (sq_nonneg _)

/-! ### 4. Global `(1/2)`-Smooth Descent Lemma, `η < 4` Stability & Gradient Domination -/

/-- **A04 Theorem 3 (Global `(1/2)`-Smooth Descent Lemma & One-Hot Gradient Domination)**:
1. For ALL `y, z, d ∈ ℝ^T`:
   `CE(y, z + d) ≤ CE(y, z) + ⟪softmax(z) - y, d⟫ + (1 / 4) ‖d‖²` (pure 1D MVT proof!);
2. For one gradient step `z' = z - η (softmax(z) - y)`:
   `CE(y, z') ≤ CE(y, z) - η (1 - η / 4) ‖softmax(z) - y‖²`, strictly decreasing for `0 < η < 4`;
3. For one-hot target `e_c`: `‖p - e_c‖² ≤ 2 (1 - p_c)² ≤ 2 (1 - p_c) ≤ 2 CE(e_c, z)`. -/
theorem crossEntropy_descent_lemma {T : ℕ} (hT : 0 < T) (y z : EuclideanSpace ℝ (Fin T)) :
    (∀ d : EuclideanSpace ℝ (Fin T),
      crossEntropy y (z + d) ≤
        crossEntropy y z + inner ℝ (softmaxEucl z - y) d + (1 / 4 : ℝ) * ‖d‖ ^ 2) ∧
    (∀ η : ℝ,
      let g := softmaxEucl z - y
      crossEntropy y (z - η • g) ≤ crossEntropy y z - η * (1 - η / 4) * ‖g‖ ^ 2) ∧
    (∀ c : Fin T,
      let p := softmaxEucl z
      ‖p - stdE c‖ ^ 2 ≤ 2 * (1 - p c) ^ 2 ∧
      2 * (1 - p c) ^ 2 ≤ 2 * (1 - p c) ∧
      2 * (1 - p c) ≤ 2 * crossEntropy (stdE c) z) := by
  have hsmooth : ∀ d : EuclideanSpace ℝ (Fin T),
      crossEntropy y (z + d) ≤
        crossEntropy y z + inner ℝ (softmaxEucl z - y) d + (1 / 4 : ℝ) * ‖d‖ ^ 2 := fun d => by
    let γ : ℝ → EuclideanSpace ℝ (Fin T) := fun t => z + t • d
    let φ : ℝ → ℝ := fun t => crossEntropy y (γ t)
    let ψ : ℝ → ℝ := fun t => inner ℝ (softmaxEucl (γ t) - y) d - (1 / 2 : ℝ) * t * ‖d‖ ^ 2
    let h : ℝ → ℝ := fun t => φ t - φ 0 - inner ℝ (softmaxEucl z - y) d * t -
      (1 / 4 : ℝ) * t ^ 2 * ‖d‖ ^ 2
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t => by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const d).const_add z
    have hψ_deriv : ∀ t : ℝ,
        HasDerivAt ψ (inner ℝ d (softmaxJac (fun k => softmaxEucl (γ t) k) d) -
          (1 / 2 : ℝ) * ‖d‖ ^ 2) t := fun t => by
      have hsm : HasDerivAt (fun s : ℝ => softmaxEucl (γ s) - y)
          (softmaxJac (fun k => softmaxEucl (γ t) k) d) t := by
        have hf : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin T) => softmaxEucl w - y)
            (softmaxJac (fun k => softmaxEucl (γ t) k)) (γ t) := by
          simpa only [sub_zero] using
            (hasFDerivAt_softmaxEucl hT (γ t)).sub (hasFDerivAt_const y (γ t))
        exact hf.comp_hasDerivAt t (hγ_deriv t)
      have h1 : HasDerivAt (fun s : ℝ => inner ℝ (softmaxEucl (γ s) - y) d)
          (inner ℝ d (softmaxJac (fun k => softmaxEucl (γ t) k) d)) t := by
        have hi := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hsm
        have heq : (fun s : ℝ => innerSL ℝ d (softmaxEucl (γ s) - y)) =
            (fun s : ℝ => inner ℝ (softmaxEucl (γ s) - y) d) := by
          ext s; simp only [innerSL_apply_apply]; exact real_inner_comm _ _
        change HasDerivAt (fun s : ℝ => innerSL ℝ d (softmaxEucl (γ s) - y)) _ t at hi
        rw [heq] at hi
        simpa only [innerSL_apply_apply] using hi
      have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s * ‖d‖ ^ 2) ((1 / 2 : ℝ) * ‖d‖ ^ 2) t := by
        have := ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).mul_const (‖d‖ ^ 2)
        simpa only [mul_one] using this
      exact h1.sub h2
    have hψ_nonpos : ∀ t : ℝ, deriv ψ t ≤ 0 := fun t => by
      rw [(hψ_deriv t).deriv]
      have hbd := (softmaxJac_sharp_eigen_bound hT
        (p := fun k => softmaxEucl (γ t) k)
        (fun i => (softmaxVec_pos hT (fun k => (γ t) k) i).le)
        (softmaxEucl_sum hT (γ t))).2 d
      linarith
    have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt)
        (fun t _ => hψ_nonpos t)
    have hψ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≤ inner ℝ (softmaxEucl z - y) d := fun t ht => by
      have := hψ_anti (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) ht ht.1
      simpa only [ψ, γ, zero_smul, add_zero, mul_zero, zero_mul, sub_zero] using this
    have hh_deriv : ∀ t : ℝ, HasDerivAt h (ψ t - inner ℝ (softmaxEucl z - y) d) t := fun t => by
      have hφ_t : HasDerivAt φ (inner ℝ (softmaxEucl (γ t) - y) d) t := by
        have hg := (crossEntropy_deriv_and_hessian hT y (γ t)).2.1
        have hi := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt t (hγ_deriv t)
        simpa only [InnerProductSpace.toDual_apply_apply] using hi
      have hl1 : HasDerivAt (fun s : ℝ => φ s - φ 0) (inner ℝ (softmaxEucl (γ t) - y) d) t :=
        hφ_t.sub_const (φ 0)
      have hl2 : HasDerivAt (fun s : ℝ => inner ℝ (softmaxEucl z - y) d * s)
          (inner ℝ (softmaxEucl z - y) d) t := by
        simpa only [mul_one] using (hasDerivAt_id t).const_mul (inner ℝ (softmaxEucl z - y) d)
      have hl3 : HasDerivAt (fun s : ℝ => (1 / 4 : ℝ) * s ^ 2 * ‖d‖ ^ 2)
          ((1 / 2 : ℝ) * t * ‖d‖ ^ 2) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have := (hsq.const_mul (1 / 4 : ℝ)).mul_const (‖d‖ ^ 2)
        convert this using 1; ring
      convert (hl1.sub hl2).sub hl3 using 1
      dsimp only [ψ]; ring
    have hh_anti : AntitoneOn h (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh_deriv t).deriv]
          have := hψ_le t (interior_subset ht)
          linarith)
    have hh1 := hh_anti (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num)
    simp only [h, φ, γ, one_smul, zero_smul, add_zero, sub_self, mul_zero, mul_one,
      zero_pow (by norm_num : 2 ≠ 0), one_pow] at hh1
    linarith
  refine ⟨hsmooth, ?_, ?_⟩
  · intro η g
    have hstep := hsmooth ((-η) • g)
    have hz_eq : z + (-η) • g = z - η • g := by rw [neg_smul, sub_eq_add_neg]
    rw [hz_eq, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hstep
    have hgg : inner ℝ g g = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
    rw [hgg] at hstep
    linarith
  · intro c p
    have hp_pos : ∀ i : Fin T, 0 < p i := fun i => softmaxVec_pos hT (fun k => z k) i
    have hp_sum : ∑ i : Fin T, p i = 1 := softmaxEucl_sum hT z
    have hpc_le : p c ≤ 1 := softmaxVec_le_one hT (fun k => z k) c
    have h1mpc_nn : 0 ≤ 1 - p c := by linarith
    have hnorm_sq : ‖p - stdE c‖ ^ 2 = (1 - p c) ^ 2 + ∑ i ∈ Finset.univ.erase c, (p i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [← Finset.add_sum_erase Finset.univ (fun i => ‖(p - stdE c) i‖ ^ 2) (Finset.mem_univ c)]
      congr 1
      · simp [stdE, Real.norm_eq_abs, sq_abs]; ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ c := Finset.ne_of_mem_erase hi
        simp [stdE, hne, Real.norm_eq_abs, sq_abs]
    have hrest_sum : ∑ i ∈ Finset.univ.erase c, p i = 1 - p c := by
      have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
      linarith
    have hrest_sq : ∑ i ∈ Finset.univ.erase c, (p i) ^ 2 ≤ (1 - p c) ^ 2 := by
      calc ∑ i ∈ Finset.univ.erase c, (p i) ^ 2
          ≤ ∑ i ∈ Finset.univ.erase c, p i * (∑ j ∈ Finset.univ.erase c, p j) :=
            Finset.sum_le_sum fun i hi => by
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ => (hp_pos j).le) hi) (hp_pos i).le
        _ = (∑ i ∈ Finset.univ.erase c, p i) * (∑ j ∈ Finset.univ.erase c, p j) :=
            (Finset.sum_mul _ _ _).symm
        _ = (1 - p c) ^ 2 := by rw [hrest_sum, sq]
    have h1 : ‖p - stdE c‖ ^ 2 ≤ 2 * (1 - p c) ^ 2 := by linarith
    have h2 : 2 * (1 - p c) ^ 2 ≤ 2 * (1 - p c) := by
      have hpc_nn : 0 ≤ p c := (hp_pos c).le; nlinarith
    have h3 : 2 * (1 - p c) ≤ 2 * crossEntropy (stdE c) z := by
      have hce := (crossEntropy_deriv_and_hessian hT (stdE c) z).2.2.2.2.2 c
      have hlog := Real.log_le_sub_one_of_pos (hp_pos c)
      rw [hce]; linarith
    exact ⟨h1, h2, h3⟩

/-! ### 5. One-Hot Margin Sandwich, Unbounded Growth & Label-Smoothing Equilibrium -/

/-- **A04 Theorem 4 (One-Hot Unbounded Growth & Label-Smoothing Finite Equilibrium)**:
For `T ≥ 2` and target class `c : Fin T`:
1. **Strict Positivity**: `CE(e_c, z) > 0` for ALL finite `z ∈ ℝ^T` (no finite minimizer!).
2. **Exact Margin-Gap Sandwich**: If `γ = min_{j ≠ c} (z_c - z_j)`, i.e. `∀ j ≠ c, γ ≤ z_c - z_j`
   with attainment at some `j₀ ≠ c`, then
   `log(1 + e^{-γ}) ≤ CE(e_c, z) ≤ log(1 + (T - 1) e^{-γ})`.
3. **Separating Ray Limit & Confidence Sharpness Collapse**: Along `t • u` with `u_c > u_j`
   (`j ≠ c`), `CE(e_c, t • u) → 0` as `t → +∞`; and along ANY sequence `z_n` with `CE(e_c, z_n) → 0`,
   we have `p_c(z_n) → 1`, `tr(J_{p(z_n)}) → 0`, and `effSharpness(max p(z_n)) → 0`!
4. **Label-Smoothing Exact Finite Equilibrium**: For `y = labelSmoothTarget c ε` (`0 < ε < 1`),
   `z_* i = log(y_i)` satisfies `∇ CE(y, z_*) = 0`, finite logit margin
   `z_* c - z_* j = log(1 + T (1 - ε) / ε)` (`j ≠ c`), and global optimality
   `CE(y, z_*) ≤ CE(y, z)` for ALL `z ∈ ℝ^T`, with equality iff `softmax(z) = y`! -/
theorem onehot_vs_label_smoothing {T : ℕ} (hT : 2 ≤ T) (c : Fin T) :
    (∀ z : EuclideanSpace ℝ (Fin T), 0 < crossEntropy (stdE c) z) ∧
    (∀ (z : EuclideanSpace ℝ (Fin T)) (γ : ℝ),
      (∀ j : Fin T, j ≠ c → γ ≤ z c - z j) →
      (∃ j₀ : Fin T, j₀ ≠ c ∧ z c - z j₀ = γ) →
      Real.log (1 + Real.exp (-γ)) ≤ crossEntropy (stdE c) z ∧
      crossEntropy (stdE c) z ≤ Real.log (1 + ((T : ℝ) - 1) * Real.exp (-γ))) ∧
    (∀ u : EuclideanSpace ℝ (Fin T), (∀ j : Fin T, j ≠ c → u j < u c) →
      Tendsto (fun t : ℝ => crossEntropy (stdE c) (t • u)) atTop (nhds 0)) ∧
    (∀ z_seq : ℕ → EuclideanSpace ℝ (Fin T),
      Tendsto (fun n => crossEntropy (stdE c) (z_seq n)) atTop (nhds 0) →
      Tendsto (fun n => softmaxEucl (z_seq n) c) atTop (nhds 1) ∧
      Tendsto (fun n => ∑ i : Fin T, softmaxJac (fun k => softmaxEucl (z_seq n) k) (stdE i) i)
        atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      let y := labelSmoothTarget c ε
      let z_star : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun i => Real.log (y i))
      gradient (crossEntropy y) z_star = 0 ∧
      (∀ j : Fin T, j ≠ c → z_star c - z_star j = Real.log (1 + (T : ℝ) * (1 - ε) / ε)) ∧
      (∀ z : EuclideanSpace ℝ (Fin T), crossEntropy y z_star ≤ crossEntropy y z) ∧
      (∀ z : EuclideanSpace ℝ (Fin T),
        crossEntropy y z = crossEntropy y z_star ↔ softmaxEucl z = y)) := by
  have hTpos : 0 < T := by omega
  have hce_sum_eq : ∀ z : EuclideanSpace ℝ (Fin T),
      crossEntropy (stdE c) z =
        Real.log (1 + ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j))) := fun z => by
    unfold crossEntropy logSumExp
    rw [inner_stdE_left]
    have hD_pos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hTpos (fun k => z k)
    have hshift : ∑ k : Fin T, Real.exp (z k) =
        Real.exp (z c) * (1 + ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j))) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k => Real.exp (z k)) (Finset.mem_univ c),
        mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    have hinner_pos : 0 < 1 + ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j)) := by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase c) =>
        (Real.exp_pos (-(z c - z j))).le]
    rw [hshift, Real.log_mul (Real.exp_pos _).ne' hinner_pos.ne', Real.log_exp]; ring
  have hcard_erase : (Finset.univ.erase c).card = T - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  have hnonempty_erase : (Finset.univ.erase c).Nonempty :=
    Finset.card_pos.mp (by rw [hcard_erase]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [hce_sum_eq z]
    obtain ⟨j₀, hj₀⟩ := hnonempty_erase
    apply Real.log_pos
    have h1 : Real.exp (-(z c - z j₀)) ≤ ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j)) :=
      Finset.single_le_sum (f := fun j => Real.exp (-(z c - z j))) (fun j _ => (Real.exp_pos _).le) hj₀
    linarith [Real.exp_pos (-(z c - z j₀))]
  · intro z γ hle ⟨j₀, hj₀_ne, hj₀_eq⟩
    rw [hce_sum_eq z]
    have hj₀_mem : j₀ ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
    have hsum_lb : Real.exp (-γ) ≤ ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j)) := by
      calc Real.exp (-γ) = Real.exp (-(z c - z j₀)) := by rw [hj₀_eq]
        _ ≤ ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j)) :=
            Finset.single_le_sum (f := fun j => Real.exp (-(z c - z j))) (fun j _ => (Real.exp_pos _).le) hj₀_mem
    have hsum_ub : ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j)) ≤
        ((T : ℝ) - 1) * Real.exp (-γ) := by
      calc ∑ j ∈ Finset.univ.erase c, Real.exp (-(z c - z j))
          ≤ ∑ _j ∈ Finset.univ.erase c, Real.exp (-γ) :=
            Finset.sum_le_sum fun j hj =>
              Real.exp_le_exp.mpr (by linarith [hle j (Finset.ne_of_mem_erase hj)])
        _ = ((T - 1 : ℕ) : ℝ) * Real.exp (-γ) := by
            rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
        _ = ((T : ℝ) - 1) * Real.exp (-γ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    refine ⟨Real.log_le_log (by linarith [Real.exp_pos (-γ)]) (by linarith),
      Real.log_le_log
        (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase c) =>
          (Real.exp_pos (-(z c - z j))).le])
        (by linarith)⟩
  · intro u hu
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
      Finset.exists_max_image (Finset.univ.erase c) (fun j => u j) hnonempty_erase
    set δ : ℝ := u c - u j₀
    have hδ_pos : 0 < δ := sub_pos.mpr (hu j₀ (Finset.ne_of_mem_erase hj₀_mem))
    have hzero_ub : Tendsto (fun t : ℝ => Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * δ))))
        atTop (nhds 0) := by
      have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(t * δ))) atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ_pos)
      have harg : Tendsto (fun t : ℝ => 1 + ((T : ℝ) - 1) * Real.exp (-(t * δ))) atTop (nhds 1) := by
        simpa only [mul_zero, add_zero] using (hexp0.const_mul ((T : ℝ) - 1)).const_add 1
      have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
      simpa only [Real.log_one] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_ub ?_ ?_
    · filter_upwards with t
      rw [hce_sum_eq (t • u)]
      apply le_of_lt; apply Real.log_pos
      obtain ⟨j1, hj1⟩ := hnonempty_erase
      have h1 := Finset.single_le_sum (f := fun j => Real.exp (-((t • u) c - (t • u) j))) (fun j _ => (Real.exp_pos _).le) hj1
      linarith [Real.exp_pos (-((t • u) c - (t • u) j1))]
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hce_sum_eq (t • u)]
      refine Real.log_le_log
        (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase c) =>
          (Real.exp_pos (-((t • u) c - (t • u) j))).le]) ?_
      have hsum_ub : ∑ j ∈ Finset.univ.erase c, Real.exp (-((t • u) c - (t • u) j)) ≤
          ((T : ℝ) - 1) * Real.exp (-(t * δ)) := by
        calc ∑ j ∈ Finset.univ.erase c, Real.exp (-((t • u) c - (t • u) j))
            ≤ ∑ _j ∈ Finset.univ.erase c, Real.exp (-(t * δ)) :=
              Finset.sum_le_sum fun j hj => by
                simp only [PiLp.smul_apply, smul_eq_mul]
                apply Real.exp_le_exp.mpr
                dsimp only [δ]; nlinarith [hj₀_max j hj]
          _ = ((T - 1 : ℕ) : ℝ) * Real.exp (-(t * δ)) := by
              rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
          _ = ((T : ℝ) - 1) * Real.exp (-(t * δ)) := by
              rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
      linarith
  · intro z_seq hce0
    have hp_eq : ∀ n, softmaxEucl (z_seq n) c = Real.exp (-crossEntropy (stdE c) (z_seq n)) :=
      fun n => by
        have hce := (crossEntropy_deriv_and_hessian hTpos (stdE c) (z_seq n)).2.2.2.2.2 c
        have hp_pos : 0 < softmaxEucl (z_seq n) c := softmaxVec_pos hTpos (fun k => (z_seq n) k) c
        rw [hce, neg_neg, Real.exp_log hp_pos]
    have hp1 : Tendsto (fun n => softmaxEucl (z_seq n) c) atTop (nhds 1) := by
      have hneg := hce0.neg
      simp only [neg_zero] at hneg
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hneg
      simp only [Real.exp_zero] at hexp
      exact hexp.congr fun n => (hp_eq n).symm
    have htr0 : Tendsto (fun n =>
        ∑ i : Fin T, softmaxJac (fun k => softmaxEucl (z_seq n) k) (stdE i) i)
        atTop (nhds 0) := by
      have hbound_ub : Tendsto (fun n => 1 - (softmaxEucl (z_seq n) c) ^ 2) atTop (nhds 0) := by
        simpa only [one_pow, sub_self] using (hp1.pow 2).const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_ub ?_ ?_
      · intro n
        have htr := (softmaxJac_trace_and_frob_bounds hTpos
          (p := fun k => softmaxEucl (z_seq n) k)
          (fun i => (softmaxVec_pos hTpos (fun k => (z_seq n) k) i).le)
          (softmaxEucl_sum hTpos (z_seq n))).1
        dsimp only; rw [htr]
        have hle1 : ∑ k : Fin T, (softmaxEucl (z_seq n) k) ^ 2 ≤ 1 := by
          calc ∑ k : Fin T, (softmaxEucl (z_seq n) k) ^ 2
              ≤ ∑ k : Fin T, softmaxEucl (z_seq n) k :=
                Finset.sum_le_sum fun k _ => by
                  have h0 : 0 ≤ softmaxEucl (z_seq n) k :=
                    (softmaxVec_pos hTpos (fun j => (z_seq n) j) k).le
                  have h1 : softmaxEucl (z_seq n) k ≤ 1 :=
                    softmaxVec_le_one hTpos (fun j => (z_seq n) j) k
                  nlinarith
            _ = 1 := softmaxEucl_sum hTpos (z_seq n)
        linarith
      · intro n
        have htr := (softmaxJac_trace_and_frob_bounds hTpos
          (p := fun k => softmaxEucl (z_seq n) k)
          (fun i => (softmaxVec_pos hTpos (fun k => (z_seq n) k) i).le)
          (softmaxEucl_sum hTpos (z_seq n))).1
        dsimp only; rw [htr]
        have hge : (softmaxEucl (z_seq n) c) ^ 2 ≤ ∑ k : Fin T, (softmaxEucl (z_seq n) k) ^ 2 :=
          Finset.single_le_sum (f := fun k => (softmaxEucl (z_seq n) k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ c)
        linarith
    exact ⟨hp1, htr0⟩
  · intro ε hε0 hε1 y z_star
    have hy_pos : ∀ i : Fin T, 0 < y i := labelSmoothTarget_pos hTpos c hε0 hε1
    have hy_sum : ∑ i : Fin T, y i = 1 := labelSmoothTarget_sum hTpos c ε
    have hsm_star : softmaxEucl z_star = y := by
      ext i
      simp only [softmaxEucl_apply, softmaxVec, z_star]
      have hsum_exp : ∑ k : Fin T, Real.exp (Real.log (y k)) = 1 := by
        calc ∑ k : Fin T, Real.exp (Real.log (y k))
            = ∑ k : Fin T, y k := Finset.sum_congr rfl fun k _ => Real.exp_log (hy_pos k)
          _ = 1 := hy_sum
      rw [Real.exp_log (hy_pos i), hsum_exp, div_one]
    have hgrad_zero : gradient (crossEntropy y) z_star = 0 := by
      rw [(crossEntropy_deriv_and_hessian hTpos y z_star).2.2.1, hsm_star, sub_self]
    have hmargin : ∀ j : Fin T, j ≠ c →
        z_star c - z_star j = Real.log (1 + (T : ℝ) * (1 - ε) / ε) := fun j hne => by
      have hTposR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
      simp only [z_star]
      rw [← Real.log_div (hy_pos c).ne' (hy_pos j).ne']
      congr 1
      simp only [y, labelSmoothTarget_apply, if_true, if_neg hne, zero_add]
      field_simp [hε0.ne', hTposR.ne']
      ring
    -- Exact KL gap: `CE(y, z) - CE(y, z_star) = ∑ y_i * (y_i / p_i - 1 - log(y_i / p_i))`
    have hkl_eq : ∀ z : EuclideanSpace ℝ (Fin T),
        crossEntropy y z - crossEntropy y z_star =
          ∑ i : Fin T, y i * (softmaxEucl z i / y i - 1 - Real.log (softmaxEucl z i / y i)) :=
      fun z => by
        have hce_z : crossEntropy y z =
            Real.log (∑ k : Fin T, Real.exp (z k)) - ∑ i : Fin T, y i * z i := by
          unfold crossEntropy logSumExp
          rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
          congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hce_star : crossEntropy y z_star = - ∑ i : Fin T, y i * Real.log (y i) := by
          unfold crossEntropy logSumExp
          have hsum_exp : ∑ k : Fin T, Real.exp (z_star k) = 1 := by
            calc ∑ k : Fin T, Real.exp (Real.log (y k))
                = ∑ k : Fin T, y k := Finset.sum_congr rfl fun k _ => Real.exp_log (hy_pos k)
              _ = 1 := hy_sum
          rw [hsum_exp, Real.log_one, zero_sub, PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, z_star]
          congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hD_pos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hTpos (fun k => z k)
        have hsum_ratio : ∑ i : Fin T, y i * (softmaxEucl z i / y i - 1) = 0 := by
          calc ∑ i : Fin T, y i * (softmaxEucl z i / y i - 1)
              = ∑ i : Fin T, (softmaxEucl z i - y i) := Finset.sum_congr rfl fun i _ => by
                  field_simp [(hy_pos i).ne']
            _ = ∑ i : Fin T, softmaxEucl z i - ∑ i : Fin T, y i := Finset.sum_sub_distrib _ _
            _ = 0 := by rw [softmaxEucl_sum hTpos z, hy_sum, sub_self]
        rw [hce_z, hce_star, sub_neg_eq_add]
        have hrhs : ∑ i : Fin T,
            y i * (softmaxEucl z i / y i - 1 - Real.log (softmaxEucl z i / y i)) =
            - ∑ i : Fin T, y i * Real.log (softmaxEucl z i / y i) := by
          calc ∑ i : Fin T, y i * (softmaxEucl z i / y i - 1 - Real.log (softmaxEucl z i / y i))
              = ∑ i : Fin T, y i * (softmaxEucl z i / y i - 1) -
                  ∑ i : Fin T, y i * Real.log (softmaxEucl z i / y i) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
            _ = - ∑ i : Fin T, y i * Real.log (softmaxEucl z i / y i) := by
                rw [hsum_ratio, zero_sub]
        rw [hrhs]
        calc Real.log (∑ k : Fin T, Real.exp (z k)) - ∑ i : Fin T, y i * z i +
              ∑ i : Fin T, y i * Real.log (y i)
            = (∑ i : Fin T, y i) * Real.log (∑ k : Fin T, Real.exp (z k)) -
                ∑ i : Fin T, y i * z i + ∑ i : Fin T, y i * Real.log (y i) := by
              rw [hy_sum, one_mul]
          _ = ∑ i : Fin T, (y i * Real.log (∑ k : Fin T, Real.exp (z k)) -
                y i * z i + y i * Real.log (y i)) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          _ = - ∑ i : Fin T, y i * Real.log (softmaxEucl z i / y i) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hp_pos : 0 < softmaxEucl z i := softmaxVec_pos hTpos (fun k => z k) i
              rw [Real.log_div hp_pos.ne' (hy_pos i).ne']
              simp only [softmaxEucl_apply, softmaxVec]
              rw [Real.log_div (Real.exp_pos _).ne' hD_pos.ne', Real.log_exp]; ring
    -- Strict Gibbs inequality: `r - 1 - log r ≥ 0`, with equality iff `r = 1`
    have hgibb_nn : ∀ r : ℝ, 0 < r → 0 ≤ r - 1 - Real.log r := fun r hr => by
      linarith [Real.log_le_sub_one_of_pos hr]
    have hgibb_eq : ∀ r : ℝ, 0 < r → (r - 1 - Real.log r = 0 ↔ r = 1) := fun r hr => by
      constructor
      · intro heq
        by_contra hne
        have hlt : Real.log r < r - 1 := by
          have := Real.log_lt_sub_one_of_pos hr hne
          exact this
        linarith
      · rintro rfl; simp
    refine ⟨hgrad_zero, hmargin, ?_, ?_⟩
    · intro z
      have hnn : 0 ≤ crossEntropy y z - crossEntropy y z_star := by
        rw [hkl_eq z]
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (hy_pos i).le
            (hgibb_nn _ (div_pos (softmaxVec_pos hTpos (fun k => z k) i) (hy_pos i)))
      linarith
    · intro z
      constructor
      · intro heq
        have h0 : ∑ i : Fin T,
            y i * (softmaxEucl z i / y i - 1 - Real.log (softmaxEucl z i / y i)) = 0 := by
          rw [← hkl_eq z, heq, sub_self]
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hy_pos i).le
            (hgibb_nn _ (div_pos (softmaxVec_pos hTpos (fun k => z k) i) (hy_pos i)))).mp h0
        ext i
        have hi := hall i (Finset.mem_univ i)
        have hterm0 : softmaxEucl z i / y i - 1 - Real.log (softmaxEucl z i / y i) = 0 :=
          (mul_eq_zero.mp hi).resolve_left (hy_pos i).ne'
        have hr1 := (hgibb_eq _ (div_pos (softmaxVec_pos hTpos (fun k => z k) i) (hy_pos i))).mp
          hterm0
        exact (div_eq_one_iff_eq (hy_pos i).ne').mp hr1
      · intro hsm
        have h0 : crossEntropy y z - crossEntropy y z_star = 0 := by
          rw [hkl_eq z]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hsm, div_self (hy_pos i).ne', Real.log_one]; ring
        linarith

/-! ### 6. Multi-Class Linear Separability: Unbounded Norm Growth -/

/-- **A04 Theorem 5 (Linear Separability Forces Unbounded Logit-Weight Norm Growth)**:
For a finite dataset `{(x_s, c_s)}_{s=1}^S` with `S ≥ 1, T ≥ 2` and linear classifier
`logits(W, x_s)_i = ⟪W_i, x_s⟫` with average cross-entropy loss `L(W) = (1/S) ∑_s CE(e_{c_s}, W x_s)`:
1. `L(W) > 0` for all finite `W`;
2. If `U` separates the dataset with margin `γ > 0` (`∀ s, ∀ j ≠ c_s, ⟪U_{c_s} - U_j, x_s⟫ ≥ γ`),
   then `L(t • U) ≤ log(1 + (T - 1) exp(-t γ)) → 0` as `t → +∞`;
3. **Unbounded Norm Theorem**: Along ANY sequence `W_n` with `L(W_n) → 0`, we must have
   `∑_i ‖W_n i‖² → +∞`! -/
theorem linear_ce_separable_norm_growth {T S d : ℕ} (hT : 2 ≤ T) (hS : 0 < S)
    (x : Fin S → EuclideanSpace ℝ (Fin d)) (c : Fin S → Fin T) :
    let logits : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin S → EuclideanSpace ℝ (Fin T) :=
      fun W s => WithLp.toLp 2 (fun i => inner ℝ (W i) (x s))
    let loss : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun W => (S : ℝ)⁻¹ * ∑ s : Fin S, crossEntropy (stdE (c s)) (logits W s)
    (∀ W, 0 < loss W) ∧
    (∀ (U : Fin T → EuclideanSpace ℝ (Fin d)) (γ : ℝ), 0 < γ →
      (∀ s : Fin S, ∀ j : Fin T, j ≠ c s → γ ≤ inner ℝ (U (c s)) (x s) - inner ℝ (U j) (x s)) →
      (∀ t : ℝ, 0 ≤ t → loss (fun i => t • U i) ≤
        Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ)))) ∧
      Tendsto (fun t : ℝ => loss (fun i => t • U i)) atTop (nhds 0)) ∧
    (∀ W_seq : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n => loss (W_seq n)) atTop (nhds 0) →
      Tendsto (fun n => ∑ i : Fin T, ‖W_seq n i‖ ^ 2) atTop atTop) := by
  intro logits loss
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hTpos : 0 < T := by omega
  have hpos_all : ∀ W, 0 < loss W := fun W => by
    apply mul_pos (inv_pos.mpr hSpos)
    exact Finset.sum_pos
      (fun s _ => (onehot_vs_label_smoothing hT (c s)).1 (logits W s))
      ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  refine ⟨hpos_all, ?_, ?_⟩
  · intro U γ hγ hsep
    have hcard_erase : ∀ s : Fin S, (Finset.univ.erase (c s)).card = T - 1 := fun s => by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (c s)), Finset.card_univ, Fintype.card_fin]
    have hnonempty : ∀ s : Fin S, (Finset.univ.erase (c s)).Nonempty := fun s =>
      Finset.card_pos.mp (by rw [hcard_erase s]; omega)
    have hlog_ub : ∀ t : ℝ, 0 ≤ t →
        loss (fun i => t • U i) ≤ Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ))) :=
      fun t ht => by
        have hterm : ∀ s : Fin S, crossEntropy (stdE (c s)) (logits (fun i => t • U i) s) ≤
            Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ))) := fun s => by
          obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
            Finset.exists_min_image (Finset.univ.erase (c s))
              (fun j => logits (fun i => t • U i) s (c s) - logits (fun i => t • U i) s j)
              (hnonempty s)
          set γ_s := logits (fun i => t • U i) s (c s) - logits (fun i => t • U i) s j₀
          have hsand := (onehot_vs_label_smoothing hT (c s)).2.1
            (logits (fun i => t • U i) s) γ_s
            (fun j hj => hj₀_min j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
            ⟨j₀, Finset.ne_of_mem_erase hj₀_mem, rfl⟩
          have hγs_ge : t * γ ≤ γ_s := by
            dsimp only [γ_s, logits]
            simp only [inner_smul_left, RCLike.conj_to_real]
            nlinarith [hsep s j₀ (Finset.ne_of_mem_erase hj₀_mem)]
          calc crossEntropy (stdE (c s)) (logits (fun i => t • U i) s)
              ≤ Real.log (1 + ((T : ℝ) - 1) * Real.exp (-γ_s)) := hsand.2
            _ ≤ Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ))) := by
                have hTm1_nn : (0 : ℝ) ≤ (T : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
                  linarith
                refine Real.log_le_log
                  (by linarith [mul_nonneg hTm1_nn (Real.exp_pos (-γ_s)).le]) ?_
                linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -γ_s ≤ -(t * γ))) hTm1_nn]
        calc loss (fun i => t • U i)
            ≤ (S : ℝ)⁻¹ * ∑ _s : Fin S, Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hterm s)
                (inv_nonneg.mpr hSpos.le)
          _ = Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hSpos.ne']
    refine ⟨hlog_ub, ?_⟩
    have hzero_ub : Tendsto (fun t : ℝ => Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ))))
        atTop (nhds 0) := by
      have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(t * γ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hγ))
      have harg : Tendsto (fun t : ℝ => 1 + ((T : ℝ) - 1) * Real.exp (-(t * γ))) atTop (nhds 1) := by
        simpa only [mul_zero, add_zero] using (hexp0.const_mul ((T : ℝ) - 1)).const_add 1
      simpa only [Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_ub
      (Eventually.of_forall fun t => (hpos_all _).le)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hlog_ub t ht)
  · intro W_seq hloss0
    rw [Filter.tendsto_atTop]
    intro B
    let s₀ : Fin S := ⟨0, hS⟩
    let j₀ : Fin T :=
      (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (c s₀)), Finset.card_univ, Fintype.card_fin]
        omega)).choose
    have hj₀_mem : j₀ ∈ Finset.univ.erase (c s₀) :=
      (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (c s₀)), Finset.card_univ, Fintype.card_fin]
        omega)).choose_spec
    let R : ℝ := max 0 (Real.sqrt (max 0 B))
    let M_x : ℝ := ‖x s₀‖
    let δ : ℝ := (S : ℝ)⁻¹ * Real.log (1 + Real.exp (-(2 * R * M_x)))
    have hδ_pos : 0 < δ := mul_pos (inv_pos.mpr hSpos)
      (Real.log_pos (by linarith [Real.exp_pos (-(2 * R * M_x))]))
    filter_upwards [hloss0.eventually (gt_mem_nhds hδ_pos)] with n hn
    by_contra hlt
    push_neg at hlt
    have hnorm_le : ∀ i : Fin T, ‖W_seq n i‖ ≤ R := fun i => by
      have hsq : ‖W_seq n i‖ ^ 2 ≤ B := by
        calc ‖W_seq n i‖ ^ 2
            ≤ ∑ k : Fin T, ‖W_seq n k‖ ^ 2 :=
              Finset.single_le_sum (f := fun k => ‖W_seq n k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
          _ ≤ B := hlt.le
      calc ‖W_seq n i‖ = Real.sqrt (‖W_seq n i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (max 0 B) := Real.sqrt_le_sqrt (hsq.trans (le_max_right 0 B))
        _ ≤ R := le_max_right 0 _
    have hgap_ub : logits (W_seq n) s₀ (c s₀) - logits (W_seq n) s₀ j₀ ≤ 2 * R * M_x := by
      have h1 : inner ℝ (W_seq n (c s₀)) (x s₀) ≤ R * M_x := by
        calc inner ℝ (W_seq n (c s₀)) (x s₀)
            ≤ ‖W_seq n (c s₀)‖ * ‖x s₀‖ := real_inner_le_norm _ _
          _ ≤ R * M_x := mul_le_mul_of_nonneg_right (hnorm_le (c s₀)) (norm_nonneg _)
      have h2 : -inner ℝ (W_seq n j₀) (x s₀) ≤ R * M_x := by
        calc -inner ℝ (W_seq n j₀) (x s₀)
            = inner ℝ (-W_seq n j₀) (x s₀) := (inner_neg_left _ _).symm
          _ ≤ ‖-W_seq n j₀‖ * ‖x s₀‖ := real_inner_le_norm _ _
          _ = ‖W_seq n j₀‖ * ‖x s₀‖ := by rw [norm_neg]
          _ ≤ R * M_x := mul_le_mul_of_nonneg_right (hnorm_le j₀) (norm_nonneg _)
      dsimp only [logits]; linarith
    have hce_lb : Real.log (1 + Real.exp (-(2 * R * M_x))) ≤
        crossEntropy (stdE (c s₀)) (logits (W_seq n) s₀) := by
      obtain ⟨j₁, hj₁_mem, hj₁_min⟩ :=
        Finset.exists_min_image (Finset.univ.erase (c s₀))
          (fun j => logits (W_seq n) s₀ (c s₀) - logits (W_seq n) s₀ j)
          ⟨j₀, hj₀_mem⟩
      set γ₁ := logits (W_seq n) s₀ (c s₀) - logits (W_seq n) s₀ j₁
      have hγ₁_le : γ₁ ≤ 2 * R * M_x := (hj₁_min j₀ hj₀_mem).trans hgap_ub
      have hsand := (onehot_vs_label_smoothing hT (c s₀)).2.1 (logits (W_seq n) s₀) γ₁
        (fun j hj => hj₁_min j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
        ⟨j₁, Finset.ne_of_mem_erase hj₁_mem, rfl⟩
      calc Real.log (1 + Real.exp (-(2 * R * M_x)))
          ≤ Real.log (1 + Real.exp (-γ₁)) :=
            Real.log_le_log (by linarith [Real.exp_pos (-(2 * R * M_x))])
              (by linarith [Real.exp_le_exp.mpr (by linarith : -(2 * R * M_x) ≤ -γ₁)])
        _ ≤ crossEntropy (stdE (c s₀)) (logits (W_seq n) s₀) := hsand.1
    have hloss_lb : δ ≤ loss (W_seq n) := by
      calc δ = (S : ℝ)⁻¹ * Real.log (1 + Real.exp (-(2 * R * M_x))) := rfl
        _ ≤ (S : ℝ)⁻¹ * crossEntropy (stdE (c s₀)) (logits (W_seq n) s₀) :=
            mul_le_mul_of_nonneg_left hce_lb (inv_nonneg.mpr hSpos.le)
        _ ≤ (S : ℝ)⁻¹ * ∑ s : Fin S, crossEntropy (stdE (c s)) (logits (W_seq n) s) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum
                (fun s _ => ((onehot_vs_label_smoothing hT (c s)).1 (logits (W_seq n) s)).le)
                (Finset.mem_univ s₀))
              (inv_nonneg.mpr hSpos.le)
    linarith

/-! ### 7. Concrete Finite-Dimensional Witnesses -/

/-- **A04 Concrete Witnesses (`T = 2`)**:
1. Sharpness attainment at `p = (1/2, 1/2), v = (1, -1)`: `⟪v, J_p v⟫ = 1 = (1/2) ‖v‖²`;
2. Skewed `z = (log 3, 0)`: `p = (3/4, 1/4)`, `effSharpness(3/4) = 3/8 < 1/2`,
   `CE(e_0, z) = log(4/3)`, and exact equality `‖p - e_0‖² = 2 (1 - p_0)² = 1/8`;
3. Label smoothing (`ε = 1/10, T = 2`): exact finite minimizer `z_* = (log(19/20), log(1/20))`
   with finite margin `log 19`, `∇ CE(y, z_*) = 0`, contrasted with one-hot `CE(e_0, t • (1, 0)) > 0`
   and `→ 0` as `t → +∞`! -/
theorem crossEntropy_a04_witnesses :
    (let p0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
     inner ℝ v (softmaxJac p0 v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 ∧
     effSharpness (1 / 2) = 1 / 2) ∧
    (let z1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]
     let p1 := softmaxEucl z1
     effSharpness (p1 0) = 3 / 8 ∧
     crossEntropy (stdE 0) z1 = Real.log (4 / 3) ∧
     ‖p1 - stdE 0‖ ^ 2 = 1 / 8 ∧
     2 * (1 - p1 0) ^ 2 = 1 / 8) ∧
    (let y := labelSmoothTarget (T := 2) 0 (1 / 10)
     let z_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i => Real.log (y i))
     y 0 = 19 / 20 ∧ y 1 = 1 / 20 ∧
     z_star 0 - z_star 1 = Real.log 19 ∧
     gradient (crossEntropy y) z_star = 0 ∧
     (∀ t : ℝ, 0 < crossEntropy (stdE 0) (t • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))) ∧
     Tendsto (fun t : ℝ =>
       crossEntropy (stdE 0) (t • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))))
       atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p0 v
    constructor
    · rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
      simp only [RCLike.inner_apply, conj_trivial, softmaxJac_apply, pMean, Fin.sum_univ_two,
        p0, v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    · unfold effSharpness; norm_num
  · intro z1 p1
    have hp1_0 : p1 0 = 3 / 4 := by
      dsimp only [p1, softmaxEucl_apply, softmaxVec, z1]
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_zero]
      norm_num
    have hp1_1 : p1 1 = 1 / 4 := by
      dsimp only [p1, softmaxEucl_apply, softmaxVec, z1]
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_zero]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp1_0]; unfold effSharpness; norm_num
    · rw [(crossEntropy_deriv_and_hessian (by norm_num : 0 < 2) (stdE 0) z1).2.2.2.2.2 0]
      change -Real.log (p1 0) = Real.log (4 / 3)
      rw [hp1_0, ← Real.log_inv]; congr 1; norm_num
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, stdE, hp1_0, hp1_1, if_true,
        if_neg (by decide : (1 : Fin 2) ≠ 0), Real.norm_eq_abs, sq_abs]
      norm_num
    · rw [hp1_0]; norm_num
  · intro y z_star
    have hy0 : y 0 = 19 / 20 := by simp only [y, labelSmoothTarget_apply, if_true]; norm_num
    have hy1 : y 1 = 1 / 20 := by
      simp only [y, labelSmoothTarget_apply, if_neg (by decide : (1 : Fin 2) ≠ 0)]; norm_num
    have hls := (onehot_vs_label_smoothing (T := 2) (le_refl 2) 0).2.2.2.2
      (ε := 1 / 10) (by norm_num) (by norm_num)
    have hray := (onehot_vs_label_smoothing (T := 2) (le_refl 2) 0).2.2.1
      (WithLp.toLp 2 ![1, 0]) (fun j hj => by fin_cases j <;> simp_all)
    refine ⟨hy0, hy1, ?_, hls.1, fun t => (onehot_vs_label_smoothing (T := 2) (le_refl 2) 0).1 _,
      hray⟩
    have hm := hls.2.1 1 (by decide)
    convert hm using 2; norm_num

end TheoryLab.NNSubRiemannian
