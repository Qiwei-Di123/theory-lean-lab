import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Matrix.Spectrum
import TheoryLab.NNSubRiemannian.D01LongTimeDynamics

/-!
# M08 (`M04 × M06 × D05 × D04` | Deepens `M-4`, `M-5`):
# Multi-Epoch Data Reuse Saturation Law & Meta-GD Learnability of In-Context Linear Attention

Directly addresses the two remaining optional extensions noted under `M-4` and `M-5` in
`FRAMEWORK.md` Section 6 (grounded in Muennighoff et al. 2023 and Ahn / von Oswald / Zhang 2023):

1. **Multi-Epoch Data Reuse Saturation & Chinchilla Floor (`multiEpoch_effData_properties`,
   `data_constrained_chinchilla_saturation`)**:
   Under the Muennighoff et al. (2023) effective unique-token law
   `D_eff(D, R_d, R) = D + R_d * D * (1 - exp(-(R - 1) / R_d))` for `R = T / D ≥ 1` epochs:
   - Exact single-pass reduction `D_eff(D, R_d, 1) = D` and exact half-decay point
     `D_eff(D, R_d, 1 + R_d log 2) = D (1 + R_d / 2)`;
   - Exact diminishing marginal returns `∂_R D_eff = D exp(-(R - 1) / R_d) > 0`;
   - Finite unique-data ceiling `D ≤ D_eff(D, R_d, R) < (1 + R_d) D` and exact limit `(1 + R_d) D`;
   - Substituted into `D05`'s Chinchilla loss `L(N, D_eff) = A N^{-(b-1)} + B D_eff^{-(b-1)/a}`,
     proves a strict nonzero saturation floor `B ((1 + R_d) D)^{-(b-1)/a} > 0` for ALL `R ≥ 1` and
     `N > 0` (repeating finite data infinitely can never drive loss to 0!).

2. **Global Meta-GD Learnability of 1-Layer In-Context Linear Attention
   (`iclMetaLoss_quadratic_expansion`, `icl_meta_gd_pl_smooth_convergence`,
   `icl_meta_precond_onestep_exact`)**:
   For ANY dimension `d : ℕ`, ANY symmetric positive-definite feature covariance
   `M : Matrix (Fin d) (Fin d) ℝ` (`hM : M.IsHermitian`) with eigenvalues in `[μ, L]` (`0 < μ ≤ L`),
   and ANY cross-covariance target `C_T : Matrix (Fin d) (Fin d) ℝ` (recovering `M06`'s optimal
   preconditioner `P* = Cᵀ M⁻¹`!):
   - Exact Fréchet/quadratic expansion of `L_meta(P) = ½ ‖P M - C_T‖_F²` confirming exact matrix
     gradient `∇_P L_meta(P) = (P M - C_T) M`;
   - Exact global Polyak-Łojasiewicz (`PL`) inequality `‖∇_P L_meta(P)‖_F² ≥ 2 μ² L_meta(P)` and
     exact `L²`-smoothness `‖∇_P L_meta(P)‖_F² ≤ 2 L² L_meta(P)`;
   - Exact discrete meta-GD convergence `L_meta(P_n) ≤ (1 - η μ²)^{2n} L_meta(P_0) → 0` for ALL
     `0 < η ≤ 1 / L²` (and sharp `κ = L / μ` rate `1 - 1 / κ²` at `η = 1 / L²`), PLUS exact
     parameter convergence `‖P_n - P*‖_F² ≤ (2 / μ²) L_meta(P_n) → 0` for any `P*` with `P* M = C_T`;
   - Sharp contrast: preconditioned/Newton step `P' = P - (P M - C_T) M⁻¹` reaches `P*` in **1 exact
     step** regardless of `κ = L / μ`!

3. **Concrete Quantitative Witnesses (`multiEpoch_iclMetaGD_m08_witness`)**:
   - Muennighoff saturation (`D = 1000, R_d = 4, A = B = 1, a = 1, b = 2`):
     `D_eff(1) = 1000`, `D_eff(5) ∈ (3500, 3600)`, `D_eff(R) < 5000`, loss floor `> 1 / 5000`;
   - Anisotropic `2×2` covariance `M = diag(1, 10)` (`κ = 10`): at safe isotropic step `η = 1/100`,
     exact worst-mode loss contraction factor `(99/100)² = 9801/10000` (achieved with equality on
     `P₀ = diag(0, 1/10), C_T = I₂`!).
-/

open scoped BigOperators Matrix
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Multi-Epoch Data Reuse Saturation Law (Muennighoff et al. 2023) -/

/-- Effective unique tokens under `R` training epochs on `D` unique tokens with decay scale `R_d`:
`D_eff(D, R_d, R) = D + R_d * D * (1 - exp(-(R - 1) / R_d))`. -/
noncomputable def effData (D R_d R : ℝ) : ℝ :=
  D + R_d * D * (1 - Real.exp (-(R - 1) / R_d))

/-- Data-constrained Chinchilla loss substituting `effData` for single-pass data `T = D`. -/
noncomputable def dataConstrainedLoss (A B a b N D R_d R : ℝ) : ℝ :=
  A * N ^ (-(b - 1)) + B * (effData D R_d R) ^ (-(b - 1) / a)

/-- **M08 Theorem 1a (Muennighoff Effective-Data Saturation Law)**:
For any `D > 0` and `R_d > 0`:
1. Single-pass exactness: `effData D R_d 1 = D`;
2. Half-decay point: `effData D R_d (1 + R_d * log 2) = D * (1 + R_d / 2)`;
3. Exact diminishing marginal returns: `HasDerivAt (effData D R_d) (D * exp(-(R - 1)/R_d)) R`;
4. Finite unique-data ceiling: `D ≤ effData D R_d R < (1 + R_d) * D` for ALL `R ≥ 1`;
5. Infinite-epoch limit: `Tendsto (effData D R_d) atTop (𝓝 ((1 + R_d) * D))`. -/
theorem multiEpoch_effData_properties {D R_d : ℝ} (hD : 0 < D) (hRd : 0 < R_d) :
    effData D R_d 1 = D ∧
    effData D R_d (1 + R_d * Real.log 2) = D * (1 + R_d / 2) ∧
    (∀ R : ℝ, HasDerivAt (effData D R_d) (D * Real.exp (-(R - 1) / R_d)) R) ∧
    (∀ R : ℝ, 1 ≤ R → D ≤ effData D R_d R ∧ effData D R_d R < (1 + R_d) * D) ∧
    Tendsto (effData D R_d) atTop (𝓝 ((1 + R_d) * D)) := by
  have h1 : effData D R_d 1 = D := by simp [effData]
  have hhalf : effData D R_d (1 + R_d * Real.log 2) = D * (1 + R_d / 2) := by
    unfold effData
    have harg : -(1 + R_d * Real.log 2 - 1) / R_d = -Real.log 2 := by
      field_simp [hRd.ne']; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hderiv : ∀ R : ℝ, HasDerivAt (effData D R_d) (D * Real.exp (-(R - 1) / R_d)) R := fun R => by
    unfold effData
    have hlin : HasDerivAt (fun x : ℝ => -(x - 1) / R_d) (-1 / R_d) R := by
      have h := (((hasDerivAt_id R).sub_const 1).neg).div_const R_d
      exact h.congr_deriv (by ring)
    have hexp := hlin.exp
    have hsub := ((hasDerivAt_const R (1 : ℝ)).sub hexp).const_mul (R_d * D)
    refine ((hasDerivAt_const R D).add hsub).congr_deriv ?_
    field_simp [hRd.ne']; ring
  have hbounds : ∀ R : ℝ, 1 ≤ R → D ≤ effData D R_d R ∧ effData D R_d R < (1 + R_d) * D := by
    intro R hR
    unfold effData
    have hneg_le : -(R - 1) / R_d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hRd.le
    have hexp_le : Real.exp (-(R - 1) / R_d) ≤ 1 := Real.exp_le_one_iff.mpr hneg_le
    have hexp_pos : 0 < Real.exp (-(R - 1) / R_d) := Real.exp_pos _
    constructor
    · nlinarith [mul_pos hRd hD]
    · nlinarith [mul_pos hRd hD]
  have htend : Tendsto (effData D R_d) atTop (𝓝 ((1 + R_d) * D)) := by
    unfold effData
    have harg : Tendsto (fun R : ℝ => -(R - 1) / R_d) atTop atBot := by
      have h1 : Tendsto (fun R : ℝ => (R - 1) / R_d) atTop atTop := by
        simpa only [sub_eq_add_neg] using
          (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hRd
      have h2 := tendsto_neg_atTop_atBot.comp h1
      exact h2.congr fun R => by dsimp only [Function.comp_def]; ring
    have hexp0 : Tendsto (fun R : ℝ => Real.exp (-(R - 1) / R_d)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    have hlim := tendsto_const_nhds (x := D) |>.add
      ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hexp0).const_mul (R_d * D))
    convert hlim using 1; ring
  exact ⟨h1, hhalf, hderiv, hbounds, htend⟩

/-- **M08 Theorem 1b (Data-Constrained Chinchilla Saturation Floor)**:
For `A > 0, B > 0, a > 0, b > 1, D > 0, R_d > 0`, ANY model size `N > 0`, and ANY epoch count
`R ≥ 1`:
1. Loss strictly exceeds the finite-data ceiling floor
   `A * N^{-(b-1)} + B * ((1 + R_d) * D)^{-(b-1)/a}` (which is strictly `> B * ((1 + R_d) * D)^{-(b-1)/a} > 0`!);
2. Loss is at most the single-pass loss `A * N^{-(b-1)} + B * D^{-(b-1)/a}`;
3. As `R → ∞`, loss converges to the exact saturation floor (repeating data cannot reach 0)! -/
theorem data_constrained_chinchilla_saturation {A B a b N D R_d : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b)
    (_hN : 0 < N) (hD : 0 < D) (hRd : 0 < R_d) :
    let floor := A * N ^ (-(b - 1)) + B * ((1 + R_d) * D) ^ (-(b - 1) / a)
    (0 < B * ((1 + R_d) * D) ^ (-(b - 1) / a)) ∧
    (∀ R : ℝ, 1 ≤ R →
      floor < dataConstrainedLoss A B a b N D R_d R ∧
      dataConstrainedLoss A B a b N D R_d R ≤
        A * N ^ (-(b - 1)) + B * D ^ (-(b - 1) / a)) ∧
    Tendsto (dataConstrainedLoss A B a b N D R_d) atTop (𝓝 floor) := by
  intro floor
  have hneg_exp : -(b - 1) / a < 0 := div_neg_of_neg_of_pos (by linarith) ha
  have hpos_exp : 0 < (b - 1) / a := div_pos (by linarith) ha
  have hceil_pos : 0 < (1 + R_d) * D := mul_pos (by linarith) hD
  have hfloor_pos : 0 < B * ((1 + R_d) * D) ^ (-(b - 1) / a) :=
    mul_pos hB (Real.rpow_pos_of_pos hceil_pos _)
  have hprops := multiEpoch_effData_properties hD hRd
  have hbounds : ∀ R : ℝ, 1 ≤ R →
      floor < dataConstrainedLoss A B a b N D R_d R ∧
      dataConstrainedLoss A B a b N D R_d R ≤
        A * N ^ (-(b - 1)) + B * D ^ (-(b - 1) / a) := fun R hR => by
    obtain ⟨hlo, hhi⟩ := hprops.2.2.2.1 R hR
    have heff_pos : 0 < effData D R_d R := lt_of_lt_of_le hD hlo
    unfold dataConstrainedLoss; dsimp only [floor]
    have hlt_pow : ((1 + R_d) * D) ^ (-(b - 1) / a) < (effData D R_d R) ^ (-(b - 1) / a) := by
      have heq_neg : -(b - 1) / a = -((b - 1) / a) := by ring
      rw [heq_neg, Real.rpow_neg hceil_pos.le, Real.rpow_neg heff_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos heff_pos _)
        (Real.rpow_lt_rpow heff_pos.le hhi hpos_exp)
    have hle_pow : (effData D R_d R) ^ (-(b - 1) / a) ≤ D ^ (-(b - 1) / a) := by
      have heq_neg : -(b - 1) / a = -((b - 1) / a) := by ring
      rw [heq_neg, Real.rpow_neg heff_pos.le, Real.rpow_neg hD.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hD _) (Real.rpow_le_rpow hD.le hlo hpos_exp.le)
    exact ⟨by nlinarith, by nlinarith⟩
  have htend : Tendsto (dataConstrainedLoss A B a b N D R_d) atTop (𝓝 floor) := by
    unfold dataConstrainedLoss; dsimp only [floor]
    have hcont : ContinuousAt (fun x : ℝ => x ^ (-(b - 1) / a)) ((1 + R_d) * D) :=
      Real.continuousAt_rpow_const _ _ (Or.inl hceil_pos.ne')
    exact tendsto_const_nhds.add ((hcont.tendsto.comp hprops.2.2.2.2).const_mul B)
  exact ⟨hfloor_pos, hbounds, htend⟩

/-! ### 2. Meta-GD Learnability of 1-Layer In-Context Linear Attention (`M06 × D04`) -/

/-- Quadratic ICL meta-loss for a 1-layer linear-attention preconditioner `P`:
`L_meta(P) = ½ ‖P M - C_T‖_F²` (unique global minimizer `P* = C_T M⁻¹`, matching `M06`). -/
noncomputable def iclMetaLoss {d : ℕ} (M C_T P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq (P * M - C_T)

/-- Exact Frobenius gradient of `iclMetaLoss` for symmetric `M`:
`∇_P L_meta(P) = (P M - C_T) M`. -/
def iclMetaGrad {d : ℕ} (M C_T P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (P * M - C_T) * M

/-- Orthogonal right-multiplication invariance of `frobNormSq`: `‖A U‖_F² = ‖A‖_F²` when `U Uᵀ = 1`. -/
lemma frobNormSq_mul_orth_right {d : ℕ} (A U : Matrix (Fin d) (Fin d) ℝ) (hU : U * Uᵀ = 1) :
    frobNormSq (A * U) = frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.transpose_mul]
  calc (Uᵀ * Aᵀ * (A * U)).trace
      = (Uᵀ * (Aᵀ * A) * U).trace := by simp only [Matrix.mul_assoc]
    _ = (U * Uᵀ * (Aᵀ * A)).trace := Matrix.trace_mul_cycle Uᵀ (Aᵀ * A) U
    _ = (Aᵀ * A).trace := by rw [hU, Matrix.one_mul]

/-- Exact spectral scaling of `frobNormSq (A * diagonal f)`:
`‖A * diag(f)‖_F² = ∑_i ∑_j (A i j)² * (f j)²`. -/
lemma frobNormSq_mul_diagonal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) :
    frobNormSq (A * Matrix.diagonal f) = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 * (f j) ^ 2 := by
  rw [frobNormSq_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]; ring

/-- **M08 Theorem 2a (Exact Quadratic Expansion & Matrix Gradient Identity)**:
For any symmetric `M` (`Mᵀ = M`) and ANY perturbation `H`:
`L_meta(P + H) = L_meta(P) + ⟨∇_P L_meta(P), H⟩_F + ½ ‖H M‖_F²`! -/
theorem iclMetaLoss_quadratic_expansion {d : ℕ}
    (M C_T P H : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) :
    iclMetaLoss M C_T (P + H) =
      iclMetaLoss M C_T P + frobInner (iclMetaGrad M C_T P) H + (1 / 2 : ℝ) * frobNormSq (H * M) := by
  unfold iclMetaLoss iclMetaGrad frobNormSq frobInner
  set R := P * M - C_T
  have hsub : (P + H) * M - C_T = R + H * M := by
    dsimp only [R]; rw [Matrix.add_mul]; abel
  rw [hsub, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have htr1 : (Rᵀ * (H * M)).trace = ((R * M)ᵀ * H).trace := by
    rw [Matrix.transpose_mul, hM]
    calc (Rᵀ * (H * M)).trace = ((Rᵀ * H) * M).trace := by rw [← Matrix.mul_assoc]
      _ = (M * (Rᵀ * H)).trace := Matrix.trace_mul_comm _ _
      _ = (M * Rᵀ * H).trace := by rw [← Matrix.mul_assoc]
  have htr2 : ((H * M)ᵀ * R).trace = ((R * M)ᵀ * H).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, htr1]
  rw [htr1, htr2]
  ring

/-- **M08 Theorem 2b (Exact Global PL, `L²`-Smoothness & Discrete Meta-GD Convergence for ICL)**:
For ANY `d : ℕ`, ANY symmetric `M : Matrix (Fin d) (Fin d) ℝ` (`hM : M.IsHermitian`) whose
eigenvalues all lie in `[μ, L]` (`0 < μ ≤ L`), and ANY target `C_T`:
1. **Exact global PL inequality**: `2 μ² L_meta(P) ≤ ‖∇_P L_meta(P)‖_F²`;
2. **Exact global `L²`-smoothness**: `‖∇_P L_meta(P)‖_F² ≤ 2 L² L_meta(P)`;
3. **One-step geometric contraction** for ALL `0 < η ≤ 1 / L²`:
   `L_meta(P - η ∇_P L_meta(P)) ≤ (1 - η μ²)² L_meta(P)`;
4. **Global multi-step convergence** of meta-GD iterates `P_n` (including parameter error to ANY
   optimal `P*` satisfying `P* M = C_T`, i.e., `P* = C_T M⁻¹` from `M06`!):
   `L_meta(P_n) ≤ (1 - η μ²)^{2n} L_meta(P_0) → 0` and
   `‖P_n - P*‖_F² ≤ (2 / μ²) (1 - η μ²)^{2n} L_meta(P_0) → 0`! -/
theorem icl_meta_gd_pl_smooth_convergence {d : ℕ}
    (M C_T P₀ P_star : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ j : Fin d, μ ≤ hM.eigenvalues j ∧ hM.eigenvalues j ≤ L)
    (hη0 : 0 < η) (hηL : η ≤ 1 / L ^ 2)
    (hPstar : P_star * M = C_T) :
    let P : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec P₀ fun _ Pk => Pk - η • iclMetaGrad M C_T Pk
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      2 * μ ^ 2 * iclMetaLoss M C_T P ≤ frobNormSq (iclMetaGrad M C_T P) ∧
      frobNormSq (iclMetaGrad M C_T P) ≤ 2 * L ^ 2 * iclMetaLoss M C_T P) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclMetaLoss M C_T (P - η • iclMetaGrad M C_T P) ≤
        (1 - η * μ ^ 2) ^ 2 * iclMetaLoss M C_T P) ∧
    (∀ n : ℕ,
      iclMetaLoss M C_T (P n) ≤ (1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀ ∧
      frobNormSq (P n - P_star) ≤ (2 / μ ^ 2) * (1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀) ∧
    Tendsto (fun n => iclMetaLoss M C_T (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => frobNormSq (P n - P_star)) atTop (𝓝 0) := by
  intro P
  set U : Matrix (Fin d) (Fin d) ℝ := hM.eigenvectorUnitary.val
  set lam : Fin d → ℝ := hM.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.prop
  have hU2 : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have hspec : M = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change M = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  have hM_sq : M * M = U * Matrix.diagonal (fun j => (lam j) ^ 2) * Uᵀ := by
    conv_lhs => rw [hspec]
    have hmid : U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) =
        U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; by_cases h : i = j <;> simp [h, sq]
  have hdiag_norm : ∀ A : Matrix (Fin d) (Fin d) ℝ, ∀ f : Fin d → ℝ,
      frobNormSq (A * (U * Matrix.diagonal f * Uᵀ)) =
        ∑ i : Fin d, ∑ j : Fin d, ((A * U) i j) ^ 2 * (f j) ^ 2 := fun A f => by
    have hassoc : A * (U * Matrix.diagonal f * Uᵀ) = (A * U * Matrix.diagonal f) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, frobNormSq_mul_orth_right _ Uᵀ (by simpa using hU1), frobNormSq_mul_diagonal]
  have hR_norm : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      frobNormSq A = ∑ i : Fin d, ∑ j : Fin d, ((A * U) i j) ^ 2 := fun A => by
    rw [← frobNormSq_mul_orth_right A U hU2, frobNormSq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hPL_smooth : ∀ Q : Matrix (Fin d) (Fin d) ℝ,
      2 * μ ^ 2 * iclMetaLoss M C_T Q ≤ frobNormSq (iclMetaGrad M C_T Q) ∧
      frobNormSq (iclMetaGrad M C_T Q) ≤ 2 * L ^ 2 * iclMetaLoss M C_T Q := fun Q => by
    unfold iclMetaLoss iclMetaGrad
    set R := Q * M - C_T
    rw [show 2 * μ ^ 2 * ((1 / 2 : ℝ) * frobNormSq R) = μ ^ 2 * frobNormSq R by ring,
      show 2 * L ^ 2 * ((1 / 2 : ℝ) * frobNormSq R) = L ^ 2 * frobNormSq R by ring, hR_norm R]
    conv_rhs => rw [Finset.mul_sum]
    have hgrad_eq : frobNormSq (R * M) = ∑ i : Fin d, ∑ j : Fin d, ((R * U) i j) ^ 2 * (lam j) ^ 2 := by
      conv_lhs => rw [hspec]
      exact hdiag_norm R lam
    rw [hgrad_eq]
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hlam_sq : μ ^ 2 ≤ (lam j) ^ 2 := pow_le_pow_left₀ hμ.le (heig j).1 2
      nlinarith [sq_nonneg ((R * U) i j)]
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hlam_pos : 0 ≤ lam j := le_trans hμ.le (heig j).1
      have hlam_sq : (lam j) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlam_pos (heig j).2 2
      nlinarith [sq_nonneg ((R * U) i j)]
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hηL2 : η * L ^ 2 ≤ 1 := by
    have := (le_div_iff₀ (sq_pos_of_pos hL_pos)).mp hηL; linarith
  have hρ_nn : 0 ≤ 1 - η * μ ^ 2 := by
    have hμL2 : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ.le hμL 2
    nlinarith
  have hρ_lt : 1 - η * μ ^ 2 < 1 := by nlinarith [mul_pos hη0 (sq_pos_of_pos hμ)]
  have hstep : ∀ Q : Matrix (Fin d) (Fin d) ℝ,
      iclMetaLoss M C_T (Q - η • iclMetaGrad M C_T Q) ≤
        (1 - η * μ ^ 2) ^ 2 * iclMetaLoss M C_T Q := fun Q => by
    unfold iclMetaLoss iclMetaGrad
    set R := Q * M - C_T
    have hR' : (Q - η • (R * M)) * M - C_T = R * (1 - η • (M * M)) := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul]
      dsimp only [R]; abel
    have hfac : 1 - η • (M * M) = U * Matrix.diagonal (fun j => 1 - η * (lam j) ^ 2) * Uᵀ := by
      rw [hM_sq]
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
        simp [Matrix.diagonal_one, hU2]
      conv_lhs => rw [h1]
      have hcomb : U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ -
          η • (U * Matrix.diagonal (fun j => (lam j) ^ 2) * Uᵀ) =
          U * (Matrix.diagonal (fun _ => (1 : ℝ)) - η • Matrix.diagonal (fun j => (lam j) ^ 2)) * Uᵀ := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
      rw [hcomb]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
    rw [hR', hfac, hdiag_norm R (fun j => 1 - η * (lam j) ^ 2), hR_norm R]
    have hsum_le : ∑ i : Fin d, ∑ j : Fin d, ((R * U) i j) ^ 2 * (1 - η * (lam j) ^ 2) ^ 2 ≤
        (1 - η * μ ^ 2) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ((R * U) i j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hlam_nn : 0 ≤ lam j := le_trans hμ.le (heig j).1
      have hlo : μ ^ 2 ≤ (lam j) ^ 2 := pow_le_pow_left₀ hμ.le (heig j).1 2
      have hhi : (lam j) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlam_nn (heig j).2 2
      have h0 : 0 ≤ 1 - η * (lam j) ^ 2 := by nlinarith
      have hle : 1 - η * (lam j) ^ 2 ≤ 1 - η * μ ^ 2 := by nlinarith
      have hsq : (1 - η * (lam j) ^ 2) ^ 2 ≤ (1 - η * μ ^ 2) ^ 2 := pow_le_pow_left₀ h0 hle 2
      nlinarith [sq_nonneg ((R * U) i j)]
    linarith
  have hloss_n : ∀ n : ℕ, iclMetaLoss M C_T (P n) ≤
      (1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀ := fun n => by
    induction n with
    | zero => simp [P]
    | succ n ih =>
        calc iclMetaLoss M C_T (P (n + 1))
            ≤ (1 - η * μ ^ 2) ^ 2 * iclMetaLoss M C_T (P n) := hstep (P n)
          _ ≤ (1 - η * μ ^ 2) ^ 2 * ((1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = (1 - η * μ ^ 2) ^ (2 * (n + 1)) * iclMetaLoss M C_T P₀ := by
              rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring
  have hparam_le : ∀ Q : Matrix (Fin d) (Fin d) ℝ,
      frobNormSq (Q - P_star) ≤ (2 / μ ^ 2) * iclMetaLoss M C_T Q := fun Q => by
    unfold iclMetaLoss
    have hQM : (Q - P_star) * M = Q * M - C_T := by rw [Matrix.sub_mul, hPstar]
    have hpl : μ ^ 2 * frobNormSq (Q - P_star) ≤ frobNormSq ((Q - P_star) * M) := by
      rw [hR_norm (Q - P_star), show frobNormSq ((Q - P_star) * M) =
          ∑ i : Fin d, ∑ j : Fin d, (((Q - P_star) * U) i j) ^ 2 * (lam j) ^ 2 by
        conv_lhs => rw [hspec]; exact hdiag_norm (Q - P_star) lam]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hlo : μ ^ 2 ≤ (lam j) ^ 2 := pow_le_pow_left₀ hμ.le (heig j).1 2
      nlinarith [sq_nonneg (((Q - P_star) * U) i j)]
    rw [hQM] at hpl
    have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ
    rw [show (2 / μ ^ 2) * ((1 / 2 : ℝ) * frobNormSq (Q * M - C_T)) =
        frobNormSq (Q * M - C_T) / μ ^ 2 by field_simp [hμ2_pos.ne']]
    rw [le_div_iff₀ hμ2_pos]; linarith
  have hfrob_nn : ∀ A : Matrix (Fin d) (Fin d) ℝ, 0 ≤ frobNormSq A := fun A => by
    rw [frobNormSq_eq_sum]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_self_nonneg _
  have hL0_nn : 0 ≤ iclMetaLoss M C_T P₀ := by
    unfold iclMetaLoss; exact mul_nonneg (by norm_num) (hfrob_nn _)
  have ht_pow0 : Tendsto (fun n : ℕ => ((1 - η * μ ^ 2) ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
  have ht_loss : Tendsto (fun n => iclMetaLoss M C_T (P n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (by norm_num) (hfrob_nn _)) (fun n => hloss_n n) ?_
    simpa only [pow_mul, zero_mul] using ht_pow0.mul_const (iclMetaLoss M C_T P₀)
  have ht_param : Tendsto (fun n => frobNormSq (P n - P_star)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => hfrob_nn _)
      (fun n => le_trans (hparam_le (P n))
        (mul_le_mul_of_nonneg_left (hloss_n n) (by positivity))) ?_
    simpa only [pow_mul, zero_mul, mul_zero] using
      (ht_pow0.mul_const (iclMetaLoss M C_T P₀)).const_mul (2 / μ ^ 2)
  exact ⟨hPL_smooth, hstep, fun n => ⟨hloss_n n, le_trans (hparam_le (P n))
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hloss_n n) (by positivity))⟩,
    ht_loss, ht_param⟩

/-- **M08 Theorem 2c (1-Step Exact Newton/Preconditioned Convergence vs. `κ²` Isotropic Slowdown)**:
Given ANY right inverse `M_inv` of `M` (`M_inv * M = 1`), the preconditioned meta-step
`P' = P - (P * M - C_T) * M_inv` hits `P* = C_T * M_inv` (`L_meta(P') = 0`) in **1 exact step**,
independent of the condition number `κ = L / μ`! -/
theorem icl_meta_precond_onestep_exact {d : ℕ}
    (M M_inv C_T P : Matrix (Fin d) (Fin d) ℝ) (hinv : M_inv * M = 1) :
    let P' := P - (P * M - C_T) * M_inv
    P' = C_T * M_inv ∧ iclMetaLoss M C_T P' = 0 := by
  intro P'
  have hP' : P' = C_T * M_inv := by
    dsimp only [P']
    rw [Matrix.sub_mul, Matrix.mul_assoc P M M_inv]
    have hMM : M * M_inv = 1 := Matrix.mul_eq_one_comm.mp hinv
    rw [hMM, Matrix.mul_one]; abel
  refine ⟨hP', ?_⟩
  unfold iclMetaLoss
  rw [hP', Matrix.mul_assoc, hinv, Matrix.mul_one, sub_self, frobNormSq_eq_sum]
  simp

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **M08 Concrete Witnesses**:
1. **Muennighoff data-reuse saturation** (`D = 1000, R_d = 4, A = B = 1, a = 1, b = 2, N = 1000`):
   `effData 1000 4 1 = 1000`, `3500 < effData 1000 4 5 < 3600`, `effData 1000 4 R < 5000` for all
   `R ≥ 1`, and strict Chinchilla saturation floor `dataConstrainedLoss ... R > 1 / 5000`!
2. **Anisotropic `2×2` ICL meta-GD (`M = diag(1, 10)`, `κ = 10`, `η = 1/100`, `C_T = I₂`)**:
   On `P₀ = diag(0, 1/10)`, one isotropic meta-GD step shrinks `L_meta` by EXACT factor
   `(99/100)² = 9801/10000` (`1/2 → 9801/20000`), matching the worst-mode bound `1 - 1/κ²` with
   exact equality! -/
theorem multiEpoch_iclMetaGD_m08_witness :
    (effData 1000 4 1 = 1000 ∧
     3500 < effData 1000 4 5 ∧ effData 1000 4 5 < 3600 ∧
     ∀ R : ℝ, 1 ≤ R → effData 1000 4 R < 5000 ∧
       (1 / 5000 : ℝ) < dataConstrainedLoss 1 1 1 2 1000 1000 4 R) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => match i with | 0 => 1 | 1 => 10
     let C_T : Matrix (Fin 2) (Fin 2) ℝ := 1
     let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => match i with | 0 => 0 | 1 => 1 / 10
     iclMetaLoss M C_T P₀ = 1 / 2 ∧
     iclMetaLoss M C_T (P₀ - (1 / 100 : ℝ) • iclMetaGrad M C_T P₀) = 9801 / 20000) := by
  refine ⟨?_, ?_⟩
  · have hp := multiEpoch_effData_properties (D := 1000) (R_d := 4) (by norm_num) (by norm_num)
    have he_lo : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_hi : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have heff5 : effData 1000 4 5 = 5000 - 4000 / Real.exp 1 := by
      unfold effData
      have harg : -((5 : ℝ) - 1) / 4 = -1 := by norm_num
      rw [harg, Real.exp_neg]; ring
    have h5_lo : 3500 < effData 1000 4 5 := by
      rw [heff5]
      have : 4000 / Real.exp 1 < 4000 / 2.71 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) he_lo
      linarith
    have h5_hi : effData 1000 4 5 < 3600 := by
      rw [heff5]
      have : 4000 / 2.72 < 4000 / Real.exp 1 :=
        div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1) he_hi
      linarith
    have hsat := data_constrained_chinchilla_saturation
      (A := 1) (B := 1) (a := 1) (b := 2) (N := 1000) (D := 1000) (R_d := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hp.1, h5_lo, h5_hi, fun R hR => ?_⟩
    have hceil : effData 1000 4 R < 5000 := by linarith [(hp.2.2.2.1 R hR).2]
    have hloss := (hsat.2.1 R hR).1
    have hfl_eq : (1 : ℝ) * (1000 : ℝ) ^ (-((2 : ℝ) - 1)) +
        1 * ((1 + 4 : ℝ) * 1000) ^ (-((2 : ℝ) - 1) / 1) = 1 / 1000 + 1 / 5000 := by
      norm_num
    exact ⟨hceil, by linarith⟩
  · dsimp only
    constructor
    · unfold iclMetaLoss; rw [frobNormSq_eq_sum]
      simp [Fin.sum_univ_two]
    · unfold iclMetaLoss iclMetaGrad; rw [frobNormSq_eq_sum]
      simp [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply]; norm_num

end TheoryLab.NNSubRiemannian
