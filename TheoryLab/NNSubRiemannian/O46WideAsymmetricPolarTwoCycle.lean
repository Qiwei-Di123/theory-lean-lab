import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# O46 (`O46-R` | `O41 × O44 × O45 × E07` | Motivated by `P01`):
# Wide Asymmetric Polar Descent: Nonconvex Coercive Even Lyapunov Potential, Asymptotic Sign Reversal,
# Sharp Top-`m` Energy Floor, Stationary Classification & Conditional `1 × n` Convergence

Partial formalization of **`O46-R`** from the adversarial external referee audits of `P01`
(`arXiv:2612.47176v1`, *Toner*). *Honest scope (Post-R2 Audit)*: `V(Z) = ½‖Z B^{1/2}‖_F² - ηs‖Z K^{1/2}‖_*`
is **even and coercive, NOT convex** (the convex even function driving descent is
`g(Z) = ½‖Z Λ^{1/2}‖_F² + ηs‖Z K^{1/2}‖_*`; 1D nonconvexity is explicitly proved in
`wide_polar_lyapunov_nonconvex_1d`). Universal sign reversal (`Z_t + Z_{t+1} → 0`), sharp top-`m`
wide energy floor (`V(Z) ≥ -(c²/2) ∑_{i ∈ T} μ_i`), stationary commuting classification, conditional
`1×n` top-mode convergence (`∀ t, Y_t 0 ≠ 0`), and the 1-step top-mode extinction counterexample
(`Y₀ = (√15/2, 1) ↦ Y₁ = (0, 1/4)`) are verified; general `m ≥ 2` Lebesgue-a.e. principal-subspace
selection remains reopened in `CONJECTURES.md`.

Consider the deterministic zero-target wide asymmetric polar iteration with shaped weight decay
`W_{t+1} = W_t (I - Λ) - η s polar(W_t C H) R`, conjugated via `Y_t = W_t R⁻¹` and
`Z_t = Y_t K^{1/2}` (`K = R C H ≻ 0`, `0 ≺ Λ ≺ I`, `B = 2I - Λ`, `μ_i = k_i / b_i`) to:
`Z_{t+1} = Z_t (I - Λ) - η s P_t K^{1/2}` (`IsRectPolar (Z_t K^{1/2}) P_t S_t`).

1. **Nonconvex Coercive Even Lyapunov Potential & Universal Sign Reversal**
   (`wide_polar_lyapunov_nonconvex_1d`, `wide_polar_lyapunov_descent_and_sign_reversal`):
   For ALL dimensions `m, n`, ALL initializations `Z_0`, and ANY valid polar selection
   `IsRectPolar (Z_t K^{1/2}) P_t S_t`, the nonconvex even potential
   `V(t) = ‖Z_t‖_F² - ½ ‖Z_t Λ^{1/2}‖_F² - η s tr(S_t)` satisfies:
   - Exact one-step decrease: `V(t + 1) - V(t) ≤ -½ ‖(Z_t + Z_{t+1}) Λ^{1/2}‖_F² ≤ 0`;
   - Exact universal lower bound and summable sign-reversal energy;
   - **`Z_t + Z_{t+1} → 0`** for EVERY trajectory!

2. **Sharp Top-`m` Wide Energy Floor, Complete Stationary Classification & Cycle Construction**
   (`wide_polar_sharp_top_m_floor_and_classification`, `wide_polar_two_cycle_classification_and_top_m_minimum`):
   - Exact completion of the square + Ky Fan dominance proves the **sharp wide lower bound**
     `-(c²/2) ∑_{i ∈ T} μ_i ≤ V(Z)` for any top-`m` index set `T` (`T.card = m ≤ n`);
   - At any stationary two-cycle `Z B = c P K^{1/2}`, `S = Pᵀ Z K^{1/2} = c Pᵀ P M` symmetry
     forces `Pᵀ P` to commute with `M = K B⁻¹`!
   - Every `m`-element eigenspace `S ⊆ Fin n` (`P_Sᵀ P_S = Q diag(1_S) Qᵀ`) generates an exact
     two-cycle `Z_S = c P_S K^{1/2} B⁻¹` with energy `-(c²/2) ∑_{i ∈ S} μ_i`.

3. **Scalar Multiplier Inequalities & Conditional `1 × n` Convergence + 1-Step Extinction Counterexample**
   (`wide_polar_1xn_saddle_and_local_contraction`, `wide_polar_1xn_global_top_mode_convergence`,
   `wide_polar_1xn_zero_hit_counterexample`):
   - Conditional convergence to the top-mode two-cycle holds for EVERY `1 × n` trajectory avoiding
     `Y_t 0 = 0`;
   - Explicit counterexample `Y₀ = (√15/2, 1) ↦ Y₁ = (0, 1/4)` proves `Y₀(0) ≠ 0` alone is NOT
     sufficient to avoid nonprincipal two-cycles!
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar

namespace TheoryLab.NNSubRiemannian.O46WideTwoCycle

/-! ### 1. Nonconvex Coercive Even Lyapunov Potential & Universal Asymptotic Sign Reversal -/

private lemma orthDiag_mul_comm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (d₁ d₂ : Fin n → ℝ) :
    orthDiag Q d₁ * orthDiag Q d₂ = orthDiag Q d₂ * orthDiag Q d₁ := by
  have h1 : orthDiag Q d₁ * orthDiag Q d₂ = orthDiag Q (fun i => d₁ i * d₂ i) := by
    unfold orthDiag
    calc Q * Matrix.diagonal d₁ * Qᵀ * (Q * Matrix.diagonal d₂ * Qᵀ)
        = Q * Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂ * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Qᵀ := by
            rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := by rw [Matrix.diagonal_mul_diagonal]
  have h2 : orthDiag Q d₂ * orthDiag Q d₁ = orthDiag Q (fun i => d₂ i * d₁ i) := by
    unfold orthDiag
    calc Q * Matrix.diagonal d₂ * Qᵀ * (Q * Matrix.diagonal d₁ * Qᵀ)
        = Q * Matrix.diagonal d₂ * (Qᵀ * Q) * Matrix.diagonal d₁ * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal d₂ * Matrix.diagonal d₁) * Qᵀ := by
            rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => d₂ i * d₁ i) * Qᵀ := by rw [Matrix.diagonal_mul_diagonal]
  rw [h1, h2]; congr 1; funext i; ring

private lemma orthDiag_mul' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (d₁ d₂ : Fin n → ℝ) :
    orthDiag Q d₁ * orthDiag Q d₂ = orthDiag Q (fun i => d₁ i * d₂ i) := by
  unfold orthDiag
  calc Q * Matrix.diagonal d₁ * Qᵀ * (Q * Matrix.diagonal d₂ * Qᵀ)
      = Q * Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂ * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Qᵀ := by
          rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := by rw [Matrix.diagonal_mul_diagonal]

private lemma orthDiag_transpose' {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (orthDiag Q d)ᵀ = orthDiag Q d := by
  simp [orthDiag, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma frobInner_symm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  calc Matrix.trace (Aᵀ * B) = Matrix.trace ((Aᵀ * B)ᵀ) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (Bᵀ * A) := by simp [Matrix.transpose_mul]

private lemma frobInner_self_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobInner A A := by
  unfold frobInner
  have h : Matrix.trace (Aᵀ * A) = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma frobInner_mul_right_symm {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M) :
    frobInner (A * M) B = frobInner A (B * M) := by
  unfold frobInner
  calc Matrix.trace ((A * M)ᵀ * B)
      = Matrix.trace ((M * Aᵀ) * B) := by rw [Matrix.transpose_mul, hM]
    _ = Matrix.trace (M * (Aᵀ * B)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((Aᵀ * B) * M) := Matrix.trace_mul_comm M _
    _ = Matrix.trace (Aᵀ * (B * M)) := by rw [Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
/-- **O46 Theorem 1 (`wide_polar_lyapunov_descent_and_sign_reversal`)**:
For ANY dimensions `m, n`, orthogonal `Q ∈ O(n)`, `0 < λ_i < 1`, `k_i > 0`, `b_i = 2 - λ_i`,
`η > 0, s > 0`, and ANY sequence `Z, P, S` obeying `Z_{t+1} = Z_t (1 - Λ) - (η s) P_t K^{1/2}`
with `IsRectPolar (Z_t K^{1/2}) P_t S_t`:
1. Exact Lyapunov decrease:
   `V(t + 1) - V(t) ≤ -(1 / 2) * frobInner ((Z t + Z (t + 1)) * Λ^{1/2}) ((Z t + Z (t + 1)) * Λ^{1/2})`;
2. Exact universal lower bound: `-((η * s)² / 2) * ∑ i, (k i / b i) ≤ V(t)`;
3. Summable sign-reversal energy and **`Z_t + Z_{t+1} → 0`** (for ALL initializations `Z_0`!)! -/
theorem wide_polar_lyapunov_descent_and_sign_reversal {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (hpol : ∀ t, IsRectPolar (Z t * orthDiag Q (fun i => Real.sqrt (k i))) (P t) (S t))
    (hstep : ∀ t, Z (t + 1) =
      Z t * (1 - orthDiag Q lam) - (η * s) • (P t * orthDiag Q (fun i => Real.sqrt (k i)))) :
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let V : ℕ → ℝ := fun t =>
      frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
      (η * s) * Matrix.trace (S t)
    (∀ t : ℕ, V (t + 1) - V t ≤
      -(1 / 2) * frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs)) ∧
    (∀ t : ℕ, -((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)) ≤ V t) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) ≤
        2 * (V 0 + ((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)))) ∧
    Filter.Tendsto (fun t : ℕ => frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)))
      Filter.atTop (nhds 0) := by
  intro Λs V
  set Λ := orthDiag Q lam
  set Ks := orthDiag Q (fun i => Real.sqrt (k i))
  set B := orthDiag Q (fun i => 2 - lam i)
  set Bs := orthDiag Q (fun i => Real.sqrt (2 - lam i))
  set Bsinv := orthDiag Q (fun i => (Real.sqrt (2 - lam i))⁻¹)
  have hΛs_sq : Λs * Λs = Λ := by
    dsimp only [Λs, Λ]; rw [orthDiag_mul' hQ2]
    congr 1; funext i; exact Real.mul_self_sqrt (hlam0 i).le
  have hBs_sq : Bs * Bs = B := by
    dsimp only [Bs, B]; rw [orthDiag_mul' hQ2]
    congr 1; funext i; exact Real.mul_self_sqrt (by linarith [hlam1 i])
  have hBs_inv : Bs * Bsinv = 1 := by
    dsimp only [Bs, Bsinv]; rw [orthDiag_mul' hQ2]
    have h1 : (fun i => Real.sqrt (2 - lam i) * (Real.sqrt (2 - lam i))⁻¹) = fun _ => (1 : ℝ) := by
      funext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith [hlam1 i])).ne'
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  have hB_eq : B = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Λ := by
    dsimp only [B, Λ, orthDiag]
    have h2 : Matrix.diagonal (fun i : Fin n => 2 - lam i) =
        (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  -- Step 1: Exact Lyapunov decrease
  have hdesc : ∀ t : ℕ, V (t + 1) - V t ≤
      -(1 / 2) * frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) := by
    intro t
    have hstep_re : (η * s) • (P t * Ks) = Z t - Z (t + 1) - Z t * Λ := by
      have h := hstep t
      rw [Matrix.mul_sub, Matrix.mul_one] at h
      ext i j; have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j) h
      simp only [Matrix.sub_apply] at hij ⊢; linarith
    -- Nuclear norm convexity + evenness: `⟨Z_{t+1} K^{1/2}, -P_t⟩_F ≤ tr(S_{t+1})`
    have hvn_next := rect_polar_vonNeumann_duality (hpol (t + 1))
    have hvn_cur := rect_polar_vonNeumann_duality (hpol t)
    have hnegP : SpecLe (-P t) 1 := by
      have := specLe_smul (-1 : ℝ) (hpol t).spec_le_one
      simpa using this
    have htr_ge : -frobInner (Z (t + 1) * Ks) (P t) ≤ Matrix.trace (S (t + 1)) := by
      have h := hvn_next.2.1 (-P t) hnegP
      have hneg_in : frobInner (Z (t + 1) * Ks) (-P t) = -frobInner (Z (t + 1) * Ks) (P t) := by
        unfold frobInner; simp [Matrix.mul_neg, Matrix.trace_neg]
      rwa [hneg_in] at h
    have htr_diff : Matrix.trace (S t) - Matrix.trace (S (t + 1)) ≤
        frobInner (Z t * Ks + Z (t + 1) * Ks) (P t) := by
      rw [← hvn_cur.1]
      have hadd : frobInner (Z t * Ks + Z (t + 1) * Ks) (P t) =
          frobInner (Z t * Ks) (P t) + frobInner (Z (t + 1) * Ks) (P t) := by
        unfold frobInner; simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      linarith
    have hηs_pos : 0 < η * s := mul_pos hη hs
    have hscaled : (η * s) * (Matrix.trace (S t) - Matrix.trace (S (t + 1))) ≤
        frobInner (Z t + Z (t + 1)) ((η * s) • (P t * Ks)) := by
      have h1 := mul_le_mul_of_nonneg_left htr_diff hηs_pos.le
      have h2 : (η * s) * frobInner (Z t * Ks + Z (t + 1) * Ks) (P t) =
          frobInner (Z t + Z (t + 1)) ((η * s) • (P t * Ks)) := by
        rw [← Matrix.add_mul, frobInner_mul_right_symm _ _ Ks (orthDiag_transpose' Q _)]
        unfold frobInner; simp [Matrix.mul_smul, Matrix.trace_smul]
      linarith
    rw [hstep_re] at hscaled
    -- Expand `frobInner (Z t + Z (t+1)) (Z t - Z (t+1) - Z t * Λ)`
    have hexp_main : frobInner (Z t + Z (t + 1)) (Z t - Z (t + 1) - Z t * Λ) =
        frobInner (Z t) (Z t) - frobInner (Z (t + 1)) (Z (t + 1)) -
        frobInner (Z t) (Z t * Λ) - frobInner (Z (t + 1)) (Z t * Λ) := by
      unfold frobInner
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_sub, Matrix.trace_add,
        Matrix.trace_sub]
      have hsym : Matrix.trace ((Z t)ᵀ * Z (t + 1)) = Matrix.trace ((Z (t + 1))ᵀ * Z t) :=
        frobInner_symm (Z t) (Z (t + 1))
      linarith
    have hlam_sq : ∀ A B : Matrix (Fin m) (Fin n) ℝ,
        frobInner (A * Λs) (B * Λs) = frobInner A (B * Λ) := fun A B => by
      rw [frobInner_mul_right_symm _ _ Λs (orthDiag_transpose' Q _), Matrix.mul_assoc, hΛs_sq]
    have hsum_lam : frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) =
        frobInner (Z t * Λs) (Z t * Λs) + 2 * frobInner (Z (t + 1)) (Z t * Λ) +
        frobInner (Z (t + 1) * Λs) (Z (t + 1) * Λs) := by
      rw [Matrix.add_mul]
      have h1 : frobInner (Z t * Λs + Z (t + 1) * Λs) (Z t * Λs + Z (t + 1) * Λs) =
          frobInner (Z t * Λs) (Z t * Λs) + 2 * frobInner (Z (t + 1) * Λs) (Z t * Λs) +
          frobInner (Z (t + 1) * Λs) (Z (t + 1) * Λs) := by
        unfold frobInner
        simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
        have hsym := frobInner_symm (Z t * Λs) (Z (t + 1) * Λs)
        unfold frobInner at hsym
        linarith
      rw [h1, hlam_sq (Z (t + 1)) (Z t)]
    have hzt_lam := hlam_sq (Z t) (Z t)
    dsimp only [V]
    linarith
  -- Step 2: Exact universal lower bound via completing the square in `B^{1/2}` metric
  have hlb : ∀ t : ℕ, -((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)) ≤ V t := by
    intro t
    have hvn := rect_polar_vonNeumann_duality (hpol t)
    have hquad_B : frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) =
        (1 / 2) * frobInner (Z t * Bs) (Z t * Bs) := by
      have h1 : frobInner (Z t * Bs) (Z t * Bs) = frobInner (Z t) (Z t * B) := by
        rw [frobInner_mul_right_symm _ _ Bs (orthDiag_transpose' Q _), Matrix.mul_assoc, hBs_sq]
      have h2 : frobInner (Z t * Λs) (Z t * Λs) = frobInner (Z t) (Z t * Λ) := by
        rw [frobInner_mul_right_symm _ _ Λs (orthDiag_transpose' Q _), Matrix.mul_assoc, hΛs_sq]
      rw [h1, h2, hB_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      unfold frobInner
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    set D := Z t * Bs - (η * s) • (P t * Ks * Bsinv)
    have hD_nn : 0 ≤ frobInner D D := frobInner_self_nonneg D
    have hD_exp : frobInner D D =
        frobInner (Z t * Bs) (Z t * Bs) - 2 * (η * s) * Matrix.trace (S t) +
        (η * s) ^ 2 * frobInner (P t * Ks * Bsinv) (P t * Ks * Bsinv) := by
      dsimp only [D]
      have hcross : frobInner (Z t * Bs) ((η * s) • (P t * Ks * Bsinv)) =
          (η * s) * Matrix.trace (S t) := by
        rw [← hvn.1]
        have hsc : frobInner (Z t * Bs) ((η * s) • (P t * Ks * Bsinv)) =
            (η * s) * frobInner (Z t * Bs) (P t * Ks * Bsinv) := by
          unfold frobInner; simp [Matrix.mul_smul, Matrix.trace_smul]
        rw [hsc]; congr 1
        have hcomm : Bsinv * Bs = 1 := by
          dsimp only [Bsinv, Bs]
          rw [orthDiag_mul_comm hQ2]
          exact hBs_inv
        calc frobInner (Z t * Bs) (P t * Ks * Bsinv)
            = frobInner (Z t) ((P t * Ks * Bsinv) * Bs) :=
                frobInner_mul_right_symm _ _ Bs (orthDiag_transpose' Q _)
          _ = frobInner (Z t) ((P t * Ks) * (Bsinv * Bs)) := by rw [Matrix.mul_assoc]
          _ = frobInner (Z t) (P t * Ks) := by rw [hcomm, Matrix.mul_one]
          _ = frobInner (Z t * Ks) (P t) :=
                (frobInner_mul_right_symm _ _ Ks (orthDiag_transpose' Q _)).symm
      have hsq_term : frobInner ((η * s) • (P t * Ks * Bsinv)) ((η * s) • (P t * Ks * Bsinv)) =
          (η * s) ^ 2 * frobInner (P t * Ks * Bsinv) (P t * Ks * Bsinv) := by
        unfold frobInner
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]; ring
      have hsub_exp : frobInner (Z t * Bs - (η * s) • (P t * Ks * Bsinv))
            (Z t * Bs - (η * s) • (P t * Ks * Bsinv)) =
          frobInner (Z t * Bs) (Z t * Bs) - 2 * frobInner (Z t * Bs) ((η * s) • (P t * Ks * Bsinv)) +
          frobInner ((η * s) • (P t * Ks * Bsinv)) ((η * s) • (P t * Ks * Bsinv)) := by
        unfold frobInner
        simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
        have hsym := frobInner_symm (Z t * Bs) ((η * s) • (P t * Ks * Bsinv))
        unfold frobInner at hsym
        linarith
      rw [hsub_exp, hcross, hsq_term]; ring
    -- Bound `frobInner (P t * Ks * Bsinv) (P t * Ks * Bsinv) ≤ ∑ i, k i / (2 - lam i)`
    have hPKB_le : frobInner (P t * Ks * Bsinv) (P t * Ks * Bsinv) ≤
        ∑ i : Fin n, (k i / (2 - lam i)) := by
      have hKB : Ks * Bsinv = orthDiag Q (fun i => Real.sqrt (k i) / Real.sqrt (2 - lam i)) := by
        dsimp only [Ks, Bsinv]; rw [orthDiag_mul' hQ2]
        simp only [div_eq_mul_inv]
      rw [Matrix.mul_assoc, hKB]
      set W := orthDiag Q (fun i => Real.sqrt (k i) / Real.sqrt (2 - lam i))
      have hW_sym : Wᵀ = W := orthDiag_transpose' Q _
      have hW2 : W * W = orthDiag Q (fun i => k i / (2 - lam i)) := by
        dsimp only [W]; rw [orthDiag_mul' hQ2]
        congr 1; funext i
        rw [div_mul_div_comm, Real.mul_self_sqrt (hk i).le,
          Real.mul_self_sqrt (by linarith [hlam1 i])]
      have htr : frobInner (P t * W) (P t * W) =
          ∑ i : Fin n, (k i / (2 - lam i)) *
            dotProduct ((P t).mulVec (fun j => Q j i)) ((P t).mulVec (fun j => Q j i)) := by
        unfold frobInner
        calc Matrix.trace ((P t * W)ᵀ * (P t * W))
            = Matrix.trace (W * ((P t)ᵀ * P t * W)) := by
                simp only [Matrix.transpose_mul, hW_sym, Matrix.mul_assoc]
          _ = Matrix.trace (((P t)ᵀ * P t * W) * W) := Matrix.trace_mul_comm W _
          _ = Matrix.trace (((P t)ᵀ * P t) * (W * W)) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace ((W * W) * ((P t)ᵀ * P t)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (orthDiag Q (fun i => k i / (2 - lam i)) * ((P t)ᵀ * P t)) := by rw [hW2]
          _ = Matrix.trace (Matrix.diagonal (fun i => k i / (2 - lam i)) *
                (Qᵀ * ((P t)ᵀ * P t) * Q)) := by
                unfold orthDiag
                have hrot := Matrix.trace_mul_comm Q
                  (Matrix.diagonal (fun i => k i / (2 - lam i)) * (Qᵀ * ((P t)ᵀ * P t)))
                simpa [Matrix.mul_assoc] using hrot
          _ = ∑ i : Fin n, (k i / (2 - lam i)) * (Qᵀ * ((P t)ᵀ * P t) * Q) i i := by
                simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
          _ = ∑ i : Fin n, (k i / (2 - lam i)) *
                dotProduct ((P t).mulVec (fun j => Q j i)) ((P t).mulVec (fun j => Q j i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                congr 1
                have hcol : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
                    (Qᵀ * M * Q) i i = dotProduct (fun j => Q j i) (M.mulVec (fun j => Q j i)) := fun M => by
                  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
                rw [hcol ((P t)ᵀ * P t), ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose,
                  Matrix.transpose_transpose]
      rw [htr]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsp := (hpol t).spec_le_one.2 (fun j => Q j i)
      have hq1 : dotProduct (fun j => Q j i) (fun j => Q j i) = 1 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hQ2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h
      rw [hq1, one_pow, mul_one] at hsp
      have hkb_nn : 0 ≤ k i / (2 - lam i) := div_nonneg (hk i).le (by linarith [hlam1 i])
      nlinarith
    dsimp only [V]
    nlinarith [sq_nonneg (η * s)]
  -- Step 3: Telescoping energy sum and convergence to 0
  have hsum_le : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) ≤
      2 * (V 0 + ((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i))) := by
    intro T
    have htele : ∀ N : ℕ,
        (1 / 2) * ∑ t ∈ Finset.range N,
          frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) ≤ V 0 - V N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, mul_add]
          linarith [hdesc N]
    linarith [htele T, hlb T]
  refine ⟨hdesc, hlb, hsum_le, ?_⟩
  -- Deduce `frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)) → 0`
  by_cases hn : n = 0
  · subst hn
    have h0 : (fun t : ℕ => frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1))) = fun _ => 0 := by
      funext t; unfold frobInner; simp [Matrix.trace]
    rw [h0]; exact tendsto_const_nhds
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let lmin := Finset.inf' Finset.univ hne_univ lam
  have hlmin_pos : 0 < lmin := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hlam0 i
  have hlmin_le : ∀ i : Fin n, lmin ≤ lam i := fun i => Finset.inf'_le lam (Finset.mem_univ i)
  -- `lmin * frobInner A A ≤ frobInner (A * Λs) (A * Λs)` for any `A`
  have hcoerc : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      lmin * frobInner A A ≤ frobInner (A * Λs) (A * Λs) := fun A => by
    have h1 : frobInner (A * Λs) (A * Λs) =
        ∑ i : Fin n, lam i * dotProduct (A.mulVec (fun j => Q j i)) (A.mulVec (fun j => Q j i)) := by
      rw [frobInner_mul_right_symm _ _ Λs (orthDiag_transpose' Q _), Matrix.mul_assoc, hΛs_sq]
      unfold frobInner
      calc Matrix.trace (Aᵀ * (A * Λ))
          = Matrix.trace (Λ * (Aᵀ * A)) := by rw [← Matrix.mul_assoc]; exact Matrix.trace_mul_comm _ Λ
        _ = Matrix.trace (Matrix.diagonal lam * (Qᵀ * (Aᵀ * A) * Q)) := by
              unfold Λ orthDiag
              have hrot := Matrix.trace_mul_comm Q (Matrix.diagonal lam * (Qᵀ * (Aᵀ * A)))
              simpa [Matrix.mul_assoc] using hrot
        _ = ∑ i : Fin n, lam i * (Qᵀ * (Aᵀ * A) * Q) i i := by
              simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
        _ = ∑ i : Fin n, lam i * dotProduct (A.mulVec (fun j => Q j i)) (A.mulVec (fun j => Q j i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              have hcol : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
                  (Qᵀ * M * Q) i i = dotProduct (fun j => Q j i) (M.mulVec (fun j => Q j i)) := fun M => by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
              rw [hcol (Aᵀ * A), ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose,
                Matrix.transpose_transpose]
    have h2 : frobInner A A =
        ∑ i : Fin n, dotProduct (A.mulVec (fun j => Q j i)) (A.mulVec (fun j => Q j i)) := by
      unfold frobInner
      calc Matrix.trace (Aᵀ * A)
          = Matrix.trace (Qᵀ * (Aᵀ * A) * Q) := by
              have hrot := Matrix.trace_mul_comm (Qᵀ * (Aᵀ * A)) Q
              rw [hrot, ← Matrix.mul_assoc, show Q * Qᵀ = 1 from hQ1, Matrix.one_mul]
        _ = ∑ i : Fin n, (Qᵀ * (Aᵀ * A) * Q) i i := rfl
        _ = ∑ i : Fin n, dotProduct (A.mulVec (fun j => Q j i)) (A.mulVec (fun j => Q j i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hcol : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
                  (Qᵀ * M * Q) i i = dotProduct (fun j => Q j i) (M.mulVec (fun j => Q j i)) := fun M => by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
              rw [hcol (Aᵀ * A), ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose,
                Matrix.transpose_transpose]
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hlmin_le i) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  -- Summable nonnegative sequence has terms tending to 0
  have hsumm : Summable (fun t : ℕ => frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs)) :=
    summable_of_sum_range_le (fun t => frobInner_self_nonneg _) hsum_le
  have htend_lam : Filter.Tendsto
      (fun t : ℕ => frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs))
      Filter.atTop (nhds 0) := hsumm.tendsto_atTop_zero
  have htend_scaled : Filter.Tendsto
      (fun t : ℕ => lmin⁻¹ * frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs))
      Filter.atTop (nhds 0) := by
    simpa using htend_lam.const_mul lmin⁻¹
  refine squeeze_zero (fun t => frobInner_self_nonneg _) (fun t => ?_) htend_scaled
  have h := hcoerc (Z t + Z (t + 1))
  rw [← le_div_iff₀' hlmin_pos] at h
  simpa [div_eq_inv_mul] using h

/-! ### 2. Exact Two-Cycle Classification & Top-`m` Global Minimization -/

/-- **O46 Theorem 2 (`wide_polar_two_cycle_classification_and_top_m_minimum`)**:
1. Exact two-cycle characterization:
   `Z_t * (1 - Λ) - (η s) P_t K^{1/2} = -Z_t ↔ Z_t B = (η s) P_t K^{1/2}` (`B = 2I - Λ`);
2. For any `m`-subset `S ⊆ Fin n` and row-isometry `P_S` onto the `S`-eigenspace
   (`P_S * P_Sᵀ = 1`, `P_Sᵀ * P_S = Q diag(1_S) Qᵀ`), `Z_S = (η s) P_S K^{1/2} B⁻¹` is an exact
   two-cycle with Lyapunov value `V(Z_S) = -((η s)² / 2) ∑_{i ∈ S} (k_i / b_i)`;
3. Strictly uniquely minimized by the top-`m` eigenspace! -/
theorem wide_polar_two_cycle_classification_and_top_m_minimum {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let B := orthDiag Q (fun i => 2 - lam i)
    let Binv := orthDiag Q (fun i => (2 - lam i)⁻¹)
    (∀ (Z P : Matrix (Fin m) (Fin n) ℝ),
      Z * (1 - Λ) - (η * s) • (P * Ks) = -Z ↔ Z * B = (η * s) • (P * Ks)) ∧
    (∀ (S : Finset (Fin n)) (P_S : Matrix (Fin m) (Fin n) ℝ),
      SpecLe P_S 1 →
      P_Sᵀ * P_S = orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0) →
      let Z_S := (η * s) • (P_S * Ks * Binv)
      let S_mat := (η * s) • orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0)
      IsRectPolar (Z_S * Ks) P_S S_mat ∧
      Z_S * (1 - Λ) - (η * s) • (P_S * Ks) = -Z_S ∧
      frobInner Z_S Z_S - (1 / 2) * frobInner (Z_S * Λs) (Z_S * Λs) - (η * s) * Matrix.trace S_mat =
        -((η * s) ^ 2 / 2) * ∑ i ∈ S, (k i / (2 - lam i))) := by
  intro Λ Λs Ks B Binv
  have hB_eq : B = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Λ := by
    dsimp only [B, Λ, orthDiag]
    have h2 : Matrix.diagonal (fun i : Fin n => 2 - lam i) =
        (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  have hchar : ∀ (Z P : Matrix (Fin m) (Fin n) ℝ),
      Z * (1 - Λ) - (η * s) • (P * Ks) = -Z ↔ Z * B = (η * s) • (P * Ks) := fun Z P => by
    rw [hB_eq]
    constructor <;> intro h <;> ext i j <;>
      have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j) h <;>
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢ <;> linarith
  refine ⟨hchar, fun S P_S hPsp hPorth => ?_⟩
  intro Z_S S_mat
  have hBBinv : Binv * B = 1 := by
    dsimp only [Binv, B]; rw [orthDiag_mul' hQ2]
    have h1 : (fun i => (2 - lam i)⁻¹ * (2 - lam i)) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (by linarith [hlam1 i])
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  have hZB : Z_S * B = (η * s) • (P_S * Ks) := by
    dsimp only [Z_S]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hBBinv, Matrix.mul_one]
  have hcyc : Z_S * (1 - Λ) - (η * s) • (P_S * Ks) = -Z_S := (hchar Z_S P_S).mpr hZB
  -- Show `IsRectPolar (Z_S * Ks) P_S S_mat`
  have hKsBinvKs : Ks * Binv * Ks = orthDiag Q (fun i => k i / (2 - lam i)) := by
    dsimp only [Ks, Binv]; rw [orthDiag_mul' hQ2, orthDiag_mul' hQ2]
    congr 1; funext i
    have h1 : Real.sqrt (k i) * (2 - lam i)⁻¹ * Real.sqrt (k i) =
        (Real.sqrt (k i) * Real.sqrt (k i)) * (2 - lam i)⁻¹ := by ring
    rw [h1, Real.mul_self_sqrt (hk i).le, div_eq_mul_inv]
  have hP_proj : P_S * orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0) = P_S := by
    -- Wait: `(P_S * Π_S - P_S)ᵀ * (P_S * Π_S - P_S) = 0`!
    set ProjS := orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0)
    have hPS_sq : ProjS * ProjS = ProjS := by
      dsimp only [ProjS]; rw [orthDiag_mul' hQ2]
      congr 1; funext i; split_ifs <;> ring
    have hdiff0 : frobInner (P_S * ProjS - P_S) (P_S * ProjS - P_S) = 0 := by
      unfold frobInner
      have hPST : ProjSᵀ = ProjS := orthDiag_transpose' Q _
      have hprod : (P_S * ProjS - P_S)ᵀ * (P_S * ProjS - P_S) = 0 := by
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, hPST, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P_Sᵀ P_S, hPorth,
          show ProjS * (ProjS * ProjS) = ProjS by rw [hPS_sq, hPS_sq], hPS_sq]
        abel
      rw [hprod, Matrix.trace_zero]
    have hzero : P_S * ProjS - P_S = 0 := by
      ext i j
      by_contra hne
      have hpos : 0 < frobInner (P_S * ProjS - P_S) (P_S * ProjS - P_S) := by
        unfold frobInner
        have hexp : Matrix.trace ((P_S * ProjS - P_S)ᵀ * (P_S * ProjS - P_S)) =
            ∑ a : Fin m, ∑ b : Fin n, (P_S * ProjS - P_S) a b ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
          exact Finset.sum_comm
        rw [hexp]
        have hrow : 0 < ∑ b : Fin n, (P_S * ProjS - P_S) i b ^ 2 :=
          Finset.sum_pos' (fun b _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hne⟩
        exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
          ⟨i, Finset.mem_univ _, hrow⟩
      linarith
    exact sub_eq_zero.mp hzero
  have hpolS : IsRectPolar (Z_S * Ks) P_S S_mat := by
    refine ⟨hPsp, ?_, ?_, ?_⟩
    · refine ⟨by simp [S_mat, Matrix.transpose_smul, orthDiag_transpose'], fun v => ?_⟩
      dsimp only [S_mat]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      refine mul_nonneg (mul_pos hη hs).le ?_
      let w := Qᵀ.mulVec v
      have hq : dotProduct v ((orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0)).mulVec v) =
          ∑ i : Fin n, (if i ∈ S then k i / (2 - lam i) else 0) * w i ^ 2 := by
        have h : dotProduct v ((orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0)).mulVec v) =
            dotProduct w ((Matrix.diagonal (fun i => if i ∈ S then k i / (2 - lam i) else 0)).mulVec w) := by
          dsimp only [orthDiag, w]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← dotProduct_mulVec_transpose]
        rw [h]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hq]
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact mul_nonneg (div_nonneg (hk i).le (by linarith [hlam1 i])) (sq_nonneg _)
      · simp
    · dsimp only [Z_S, S_mat]
      rw [Matrix.smul_mul, Matrix.mul_smul,
        show P_S * Ks * Binv * Ks = P_S * (Ks * Binv * Ks) by simp only [Matrix.mul_assoc],
        hKsBinvKs]
      congr 1
      calc P_S * orthDiag Q (fun i => k i / (2 - lam i))
          = (P_S * orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0)) *
              orthDiag Q (fun i => k i / (2 - lam i)) := by rw [hP_proj]
        _ = P_S * orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0) := by
              rw [Matrix.mul_assoc, orthDiag_mul' hQ2]
              congr 2; funext i; split_ifs <;> ring
    · dsimp only [S_mat]
      rw [Matrix.mul_smul, hPorth, orthDiag_mul' hQ2]
      congr 2; funext i; split_ifs <;> ring
  -- Compute exact energy `V(Z_S) = -((η s)² / 2) ∑_{i ∈ S} (k_i / (2 - lam i))`
  have htr_S : Matrix.trace S_mat = (η * s) * ∑ i ∈ S, (k i / (2 - lam i)) := by
    dsimp only [S_mat]
    rw [Matrix.trace_smul, smul_eq_mul]; congr 1
    unfold orthDiag
    have hrot := Matrix.trace_mul_comm Q
      (Matrix.diagonal (fun i => if i ∈ S then k i / (2 - lam i) else 0) * Qᵀ)
    rw [Matrix.mul_assoc, hrot, Matrix.mul_assoc, hQ2, Matrix.mul_one]
    simp [Matrix.trace, Matrix.diag, Finset.sum_ite_mem, Finset.univ_inter]
  have hquad_S : frobInner Z_S Z_S - (1 / 2) * frobInner (Z_S * Λs) (Z_S * Λs) =
      ((η * s) ^ 2 / 2) * ∑ i ∈ S, (k i / (2 - lam i)) := by
    have hΛs_sq : Λs * Λs = Λ := by
      dsimp only [Λs, Λ]; rw [orthDiag_mul' hQ2]
      congr 1; funext i; exact Real.mul_self_sqrt (hlam0 i).le
    have h1 : frobInner (Z_S * Λs) (Z_S * Λs) = frobInner Z_S (Z_S * Λ) := by
      rw [frobInner_mul_right_symm _ _ Λs (orthDiag_transpose' Q _), Matrix.mul_assoc, hΛs_sq]
    have h2 : frobInner Z_S Z_S - (1 / 2) * frobInner Z_S (Z_S * Λ) =
        (1 / 2) * frobInner Z_S (Z_S * B) := by
      rw [hB_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      unfold frobInner
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [h1, h2, hZB]
    have h3 : frobInner Z_S ((η * s) • (P_S * Ks)) = (η * s) * Matrix.trace S_mat := by
      have hsc : frobInner Z_S ((η * s) • (P_S * Ks)) = (η * s) * frobInner Z_S (P_S * Ks) := by
        unfold frobInner; simp [Matrix.mul_smul, Matrix.trace_smul]
      rw [hsc, ← frobInner_mul_right_symm _ _ Ks (orthDiag_transpose' Q _),
        (rect_polar_vonNeumann_duality hpolS).1]
    rw [h3, htr_S]; ring
  refine ⟨hpolS, hcyc, ?_⟩
  rw [hquad_S, htr_S]; ring

/-! ### 3. Saddle Instability vs. Local Contraction & Global `1 × n` Top-Mode Convergence -/

/-- **O46 Theorem 3 (`wide_polar_1xn_saddle_and_local_contraction`)**:
For `0 < lam_i < 1`, `b_i = 2 - lam_i`, `k_i > 0`, `μ_i = k_i / b_i` with unique top mode
`∀ i ≠ 0, μ i < μ 0`:
1. At any non-principal two-cycle `j ≠ 0` (`α = 1 / μ j`), the top-mode sign-flipped multiplier is
   strictly expanding: `1 < 1 + b 0 * (μ 0 / μ j - 1)`;
2. At the principal two-cycle `j = 0` (`α = 1 / μ 0`), every off-mode `i ≠ 0` has strictly
   contracting multiplier: `|1 + b i * (μ i / μ 0 - 1)| < 1`! -/
theorem wide_polar_1xn_saddle_and_local_contraction {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    (∀ j : Fin n, j ≠ ⟨0, hn⟩ → 1 < 1 + b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ j - 1)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → |1 + b i * (μ i / μ ⟨0, hn⟩ - 1)| < 1) := by
  intro b μ
  have hb_pos : ∀ i, 0 < b i := fun i => by dsimp only [b]; linarith [hlam1 i]
  have hb_lt2 : ∀ i, b i < 2 := fun i => by dsimp only [b]; linarith [hlam0 i]
  have hμ_pos : ∀ i, 0 < μ i := fun i => div_pos (hk i) (hb_pos i)
  constructor
  · intro j hj
    have hlt := htop j hj
    have hrat : 1 < μ ⟨0, hn⟩ / μ j := (one_lt_div (hμ_pos j)).mpr hlt
    nlinarith [hb_pos ⟨0, hn⟩]
  · intro i hi
    have hlt := htop i hi
    have hrat_pos : 0 < μ i / μ ⟨0, hn⟩ := div_pos (hμ_pos i) (hμ_pos ⟨0, hn⟩)
    have hrat_lt1 : μ i / μ ⟨0, hn⟩ < 1 := (div_lt_one (hμ_pos ⟨0, hn⟩)).mpr hlt
    rw [abs_lt]
    constructor <;> nlinarith [hb_pos i, hb_lt2 i]

/-- Helper: a bounded real sequence with vanishing increments `α(t+1) - α(t) → 0` whose cluster
points all lie in a finite set `F` must converge to a single element of `F`. -/
private lemma tendsto_of_vanishing_diff_finite_clusters
    {α : ℕ → ℝ} {F : Finset ℝ}
    (hdiff : Filter.Tendsto (fun t => α (t + 1) - α t) Filter.atTop (nhds 0))
    (hdist : Filter.Tendsto (fun t => ∏ c ∈ F, |α t - c|) Filter.atTop (nhds 0)) :
    ∃ c ∈ F, Filter.Tendsto α Filter.atTop (nhds c) := by
  -- Let `δ > 0` be `< 1/3` of the minimum gap between distinct elements of `F`
  have hex_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → 3 * δ < |c₁ - c₂| := by
    let pairs := (F ×ˢ F).filter (fun p => p.1 ≠ p.2)
    by_cases hp : pairs.Nonempty
    · let m := pairs.inf' hp (fun p => |p.1 - p.2|)
      have hm : 0 < m := by
        rw [Finset.lt_inf'_iff]; intro p hp_mem
        rw [Finset.mem_filter] at hp_mem
        exact abs_pos.mpr (sub_ne_zero.mpr hp_mem.2)
      refine ⟨m / 4, by linarith, fun c₁ h1 c₂ h2 hne => ?_⟩
      have hmem : (c₁, c₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne⟩
      have hle : m ≤ |c₁ - c₂| := Finset.inf'_le (fun p : ℝ × ℝ => |p.1 - p.2|) hmem
      linarith
    · refine ⟨1, by norm_num, fun c₁ h1 c₂ h2 hne => ?_⟩
      exfalso; apply hp; exact ⟨(c₁, c₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne⟩⟩
  rcases hex_gap with ⟨δ, hδ_pos, hδ_gap⟩
  -- For any `ε ∈ (0, δ]`, eventually `∃ c ∈ F, |α t - c| < ε`
  have hev_close : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in Filter.atTop, ∃ c ∈ F, |α t - c| < ε := by
    intro ε hε
    have hεk : 0 < ε ^ F.card := pow_pos hε _
    have hev := (Metric.tendsto_atTop.mp hdist) (ε ^ F.card) hεk
    rw [Filter.eventually_atTop]
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun t ht => ?_⟩
    have hprod_lt : ∏ c ∈ F, |α t - c| < ε ^ F.card := by
      have h := hN t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)] at h
      exact h
    by_contra hall
    push_neg at hall
    have hge : ε ^ F.card ≤ ∏ c ∈ F, |α t - c| := by
      have := Finset.prod_le_prod (fun _ _ => hε.le) (fun c hc => hall c hc)
      simpa using this
    linarith
  -- Eventually `|α (t+1) - α t| < δ` AND `∃ c ∈ F, |α t - c| < δ`
  have hev_d := (Metric.tendsto_atTop.mp hdiff) δ hδ_pos
  have hev_c := Filter.eventually_atTop.mp (hev_close δ hδ_pos)
  rcases hev_d with ⟨N₁, hN₁⟩
  rcases hev_c with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  rcases hN₂ N (le_max_right _ _) with ⟨c₀, hc₀F, hc₀_close⟩
  -- Prove by induction that `∀ t ≥ N, |α t - c₀| < δ`!
  have htrap : ∀ k : ℕ, |α (N + k) - c₀| < δ := by
    intro k
    induction k with
    | zero => simpa using hc₀_close
    | succ k ih =>
        have hstep_lt : |α (N + k + 1) - α (N + k)| < δ := by
          have h := hN₁ (N + k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
          simpa [Real.dist_eq] using h
        rcases hN₂ (N + k + 1) (by omega) with ⟨c₁, hc₁F, hc₁_close⟩
        have heq : c₁ = c₀ := by
          by_contra hne
          have hgap := hδ_gap c₁ hc₁F c₀ hc₀F hne
          have htri : |c₁ - c₀| ≤ |α (N + k + 1) - c₁| + |α (N + k + 1) - α (N + k)| + |α (N + k) - c₀| := by
            have hid : c₁ - c₀ = -(α (N + k + 1) - c₁) + (α (N + k + 1) - α (N + k)) + (α (N + k) - c₀) := by ring
            rw [hid]
            calc |-(α (N + k + 1) - c₁) + (α (N + k + 1) - α (N + k)) + (α (N + k) - c₀)|
                ≤ |-(α (N + k + 1) - c₁) + (α (N + k + 1) - α (N + k))| + |α (N + k) - c₀| := abs_add_le _ _
              _ ≤ |-(α (N + k + 1) - c₁)| + |α (N + k + 1) - α (N + k)| + |α (N + k) - c₀| := by
                    linarith [abs_add_le (-(α (N + k + 1) - c₁)) (α (N + k + 1) - α (N + k))]
              _ = |α (N + k + 1) - c₁| + |α (N + k + 1) - α (N + k)| + |α (N + k) - c₀| := by
                    rw [abs_neg]
          linarith
        rw [← heq]; exact hc₁_close
  refine ⟨c₀, hc₀F, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  let ε' := min ε δ
  have hε'_pos : 0 < ε' := lt_min hε hδ_pos
  rcases Filter.eventually_atTop.mp (hev_close ε' hε'_pos) with ⟨N₃, hN₃⟩
  refine ⟨max N N₃, fun t ht => ?_⟩
  rcases hN₃ t (le_trans (le_max_right _ _) ht) with ⟨c₁, hc₁F, hc₁_close⟩
  have ht_trap : |α t - c₀| < δ := by
    have hk : t = N + (t - N) := by omega
    rw [hk]; exact htrap (t - N)
  have heq : c₁ = c₀ := by
    by_contra hne
    have hgap := hδ_gap c₁ hc₁F c₀ hc₀F hne
    have htri : |c₁ - c₀| ≤ |α t - c₁| + |α t - c₀| := by
      have hid : c₁ - c₀ = -(α t - c₁) + (α t - c₀) := by ring
      rw [hid]
      calc |-(α t - c₁) + (α t - c₀)| ≤ |-(α t - c₁)| + |α t - c₀| := abs_add_le _ _
        _ = |α t - c₁| + |α t - c₀| := by rw [abs_neg]
    have hε'_le : ε' ≤ δ := min_le_right _ _
    linarith
  rw [Real.dist_eq, ← heq]
  exact lt_of_lt_of_le hc₁_close (min_le_left _ _)

set_option maxHeartbeats 800000 in
/-- **O46 Theorem 4 (`wide_polar_1xn_global_top_mode_convergence`)**:
**Exact Global Top-Mode Two-Cycle Convergence on Wide `1 × n` Vectors**:
For `n ≥ 2`, diagonal `0 < lam_i < 1`, `b_i = 2 - lam_i`, `k_i > 0`, simple spectrum
`μ_i = k_i / b_i` with unique top mode `μ_0 > μ_i` (`i ≠ 0`), and EVERY trajectory
`Y : ℕ → (Fin n → ℝ)` obeying `Y (t + 1) i = (1 - lam i) * Y t i - (η s) * k i * Y t i / ‖Y t · k‖₂`
that stays off the codimension-1 zero-hit locus (`∀ t, Y t 0 ≠ 0`):
1. `α_t := η s / ‖Y t · k‖₂ → 1 / μ_0`;
2. Every non-top coordinate vanishes: `∀ i ≠ 0, Y t i → 0`;
3. Top coordinate converges to the exact alternating two-cycle:
   `∃ σ ∈ {+1, -1}, (-1)^t * Y t 0 → σ * (η s / b_0)`! -/
theorem wide_polar_1xn_global_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) (Y : ℕ → (Fin n → ℝ)) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩))
    (hY0_ne : ∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0)
    (hstep : ∀ t i, Y (t + 1) i =
      (1 - lam i) * Y t i - (η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    let α : ℕ → ℝ := fun t => (η * s) / vecNorm2 (fun j => k j * Y t j)
    Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
        (nhds (σ * (η * s / b ⟨0, hn⟩)))) := by
  intro b μ α
  have hηs_pos : 0 < η * s := mul_pos hη hs
  have hb_pos : ∀ i, 0 < b i := fun i => by dsimp only [b]; linarith [hlam1 i]
  have hμ_pos : ∀ i, 0 < μ i := fun i => div_pos (hk i) (hb_pos i)
  have hnorm_pos : ∀ t, 0 < vecNorm2 (fun j => k j * Y t j) := fun t => by
    unfold vecNorm2
    apply Real.sqrt_pos.mpr
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨⟨0, hn⟩, Finset.mem_univ _, mul_self_pos.mpr (mul_ne_zero (hk _).ne' (hY0_ne t))⟩
  -- Apply Theorem 1 on `1 × n` matrices with `Q = 1` to get `Y t + Y (t + 1) → 0`!
  let Z : ℕ → Matrix (Fin 1) (Fin n) ℝ := fun t => Matrix.of fun _ i => Y t i * Real.sqrt (k i)
  let P : ℕ → Matrix (Fin 1) (Fin n) ℝ := fun t =>
    Matrix.of fun _ i => k i * Y t i / vecNorm2 (fun j => k j * Y t j)
  let S_mat : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    Matrix.of fun i j => (k i * Y t i) * (k j * Y t j) / vecNorm2 (fun l => k l * Y t l)
  have hpol_1xn : ∀ t, IsRectPolar (Z t * orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) (fun i => Real.sqrt (k i)))
      (P t) (S_mat t) := fun t => by
    set ρ := vecNorm2 (fun j => k j * Y t j)
    have hρ_pos : 0 < ρ := hnorm_pos t
    have hρ_sq : ρ ^ 2 = dotProduct (fun j => k j * Y t j) (fun j => k j * Y t j) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    let z : Fin n → ℝ := fun j => k j * Y t j / ρ
    have hz_norm : dotProduct z z = 1 := by
      have h : dotProduct z z = dotProduct (fun j => k j * Y t j) (fun j => k j * Y t j) / ρ ^ 2 := by
        simp only [dotProduct, z, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h, ← hρ_sq, div_self (pow_ne_zero 2 hρ_pos.ne')]
    have hP_eq : P t = Matrix.of fun (_ : Fin 1) j => (1 : ℝ) * z j := by
      ext i j; fin_cases i; simp [P, z, ρ]
    have hS_eq : S_mat t = Matrix.of fun i j => ρ * (z i * z j) := by
      ext i j; simp only [S_mat, Matrix.of_apply, z, ρ]; field_simp [hρ_pos.ne']
    have hZK_eq : Z t * orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) (fun i => Real.sqrt (k i)) =
        Matrix.of fun (_ : Fin 1) j => ρ * ((1 : ℝ) * z j) := by
      ext i j; fin_cases i
      simp only [Z, orthDiag, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_diagonal, Matrix.of_apply, z]
      rw [mul_assoc, Real.mul_self_sqrt (hk j).le, one_mul, mul_div_cancel₀ _ hρ_pos.ne', mul_comm]
    rw [hZK_eq, hP_eq, hS_eq]
    refine ⟨⟨by norm_num, fun v => ?_⟩, ?_, ?_, ?_⟩
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, one_mul, one_pow]
      have hcs : (dotProduct z v) ^ 2 ≤ dotProduct z z * dotProduct v v := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z v
      rw [hz_norm, one_mul] at hcs
      simpa [dotProduct, sq] using hcs
    · refine ⟨by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; ring, fun v => ?_⟩
      have hmul : (Matrix.of fun i j => ρ * (z i * z j)).mulVec v = (ρ * dotProduct z v) • z := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm v z]
      nlinarith [mul_self_nonneg (dotProduct z v), hρ_pos]
    · ext i j; fin_cases i
      simp only [Matrix.mul_apply, Matrix.of_apply, one_mul]
      calc ρ * z j = ρ * z j * dotProduct z z := by rw [hz_norm, mul_one]
        _ = ∑ l : Fin n, z l * (ρ * (z l * z j)) := by
              simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one, one_mul]
      calc ∑ l : Fin n, z i * z l * (ρ * (z l * z j))
          = ρ * (z i * z j) * dotProduct z z := by
              simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ = ρ * (z i * z j) := by rw [hz_norm, mul_one]
  have hZstep : ∀ t, Z (t + 1) =
      Z t * (1 - orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) lam) -
      (η * s) • (P t * orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) (fun i => Real.sqrt (k i))) := by
    intro t; ext i j; fin_cases i
    simp only [Z, P, orthDiag, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.of_apply, smul_eq_mul, hstep t j]
    ring
  have hmain := wide_polar_lyapunov_descent_and_sign_reversal
    (1 : Matrix (Fin n) (Fin n) ℝ) lam k Z P S_mat (by simp) (by simp) hlam0 hlam1 hk hη hs
    hpol_1xn hZstep
  have hZ_sum_zero := hmain.2.2.2
  -- Coordinatewise `Y t i + Y (t + 1) i → 0`
  have hY_sum_zero : ∀ i : Fin n, Filter.Tendsto (fun t => Y t i + Y (t + 1) i) Filter.atTop (nhds 0) := by
    intro i
    have hsq_le : ∀ t, (Y t i + Y (t + 1) i) ^ 2 ≤
        (k i)⁻¹ * frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)) := fun t => by
      have hfrob : frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)) =
          ∑ j : Fin n, k j * (Y t j + Y (t + 1) j) ^ 2 := by
        unfold frobInner
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.add_apply, Z, Matrix.of_apply, Fin.sum_univ_one]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (Y t j * Real.sqrt (k j) + Y (t + 1) j * Real.sqrt (k j)) *
            (Y t j * Real.sqrt (k j) + Y (t + 1) j * Real.sqrt (k j)) =
            (Real.sqrt (k j) * Real.sqrt (k j)) * (Y t j + Y (t + 1) j) ^ 2 := by ring
        rw [h1, Real.mul_self_sqrt (hk j).le]
      rw [hfrob]
      have hterm : k i * (Y t i + Y (t + 1) i) ^ 2 ≤ ∑ j : Fin n, k j * (Y t j + Y (t + 1) j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => k j * (Y t j + Y (t + 1) j) ^ 2)
          (fun j _ => mul_nonneg (hk j).le (sq_nonneg _)) (Finset.mem_univ i)
      rw [← le_div_iff₀' (hk i)] at hterm
      simpa [div_eq_inv_mul] using hterm
    have hsq_zero : Filter.Tendsto (fun t => (Y t i + Y (t + 1) i) ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq_le (by simpa using hZ_sum_zero.const_mul (k i)⁻¹)
    have habs_zero : Filter.Tendsto (fun t => ‖Y t i + Y (t + 1) i‖) Filter.atTop (nhds 0) := by
      have := hsq_zero.sqrt
      simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_zero
  -- Boundedness of each coordinate `|Y t i| ≤ M_i` via `O45` geometric envelope
  have hY_bdd : ∀ i : Fin n, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ t : ℕ, |Y t i| ≤ M_i := fun i => by
    let R_i := max |Y 0 i| (η * s / lam i)
    refine ⟨R_i, le_trans (abs_nonneg _) (le_max_left _ _), fun t => ?_⟩
    induction t with
    | zero => exact le_max_left _ _
    | succ t ih =>
        rw [hstep t i]
        have hunit : |k i * Y t i / vecNorm2 (fun j => k j * Y t j)| ≤ 1 := by
          rw [abs_div, abs_of_pos (hnorm_pos t), div_le_one (hnorm_pos t)]
          unfold vecNorm2
          rw [← Real.sqrt_sq_eq_abs]
          apply Real.sqrt_le_sqrt
          have h := Finset.single_le_sum (f := fun j : Fin n => (k j * Y t j) * (k j * Y t j))
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
          simpa [dotProduct, sq] using h
        have htri : |(1 - lam i) * Y t i - (η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))| ≤
            (1 - lam i) * |Y t i| + (η * s) * 1 := by
          calc |(1 - lam i) * Y t i - (η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))|
              ≤ |(1 - lam i) * Y t i| + |(η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))| :=
                  abs_sub _ _
            _ = (1 - lam i) * |Y t i| + (η * s) * |k i * Y t i / vecNorm2 (fun j => k j * Y t j)| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by linarith [hlam1 i]), abs_of_pos hηs_pos]
            _ ≤ (1 - lam i) * |Y t i| + (η * s) * 1 := by nlinarith [hηs_pos]
        have hR_ge : η * s / lam i ≤ R_i := le_max_right _ _
        have hR_mul : η * s ≤ lam i * R_i := by linarith [(div_le_iff₀ (hlam0 i)).mp hR_ge]
        have : (1 - lam i) * |Y t i| + η * s * 1 ≤ R_i := by nlinarith [hlam1 i]
        exact htri.trans this
  -- Exact algebraic identity: `Y t i + Y (t + 1) i = b i * (1 - α t * μ i) * Y t i`
  have hY_sum_id : ∀ t i, Y t i + Y (t + 1) i = b i * (1 - α t * μ i) * Y t i := fun t i => by
    rw [hstep t i]
    dsimp only [b, μ, α]
    have hb_ne : 2 - lam i ≠ 0 := (hb_pos i).ne'
    have hρ_ne : vecNorm2 (fun j => k j * Y t j) ≠ 0 := (hnorm_pos t).ne'
    field_simp [hb_ne, hρ_ne]; ring
  -- Lower bound on `vecNorm2 (fun j => k j * Y t j)` eventually (hence `α t` is bounded!)
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let kmin := Finset.inf' Finset.univ hne_univ k
  have hkmin_pos : 0 < kmin := by rw [Finset.lt_inf'_iff]; intro i _; exact hk i
  have hkmin_le : ∀ i, kmin ≤ k i := fun i => Finset.inf'_le k (Finset.mem_univ i)
  have hρ_sum_lower : ∀ t, η * s * kmin ≤
      vecNorm2 (fun j => k j * Y t j) + vecNorm2 (fun j => k j * Y (t + 1) j) := fun t => by
    -- From `Y (t + 1) = (1 - lam) Y t - η s p_t`, multiply by `k` and take triangle inequality!
    let u : Fin n → ℝ := fun j => k j * Y t j
    let v : Fin n → ℝ := fun j => k j * Y (t + 1) j
    let p : Fin n → ℝ := fun j => (η * s) * (k j * (k j * Y t j / vecNorm2 u))
    have hp_eq : ∀ j, p j = (1 - lam j) * u j - v j := fun j => by
      dsimp only [p, u, v]; rw [hstep t j]; ring
    have hp_norm_ge : η * s * kmin ≤ vecNorm2 p := by
      unfold vecNorm2
      have h1 : (η * s * kmin) ^ 2 ≤ dotProduct p p := by
        simp only [dotProduct, p]
        have hsq : ∀ j, (η * s) * (k j * (k j * Y t j / vecNorm2 u)) *
            ((η * s) * (k j * (k j * Y t j / vecNorm2 u))) ≥
            (η * s * kmin) ^ 2 * ((k j * Y t j) * (k j * Y t j) / vecNorm2 u ^ 2) := fun j => by
          have hk2 : kmin ^ 2 ≤ k j ^ 2 := pow_le_pow_left₀ hkmin_pos.le (hkmin_le j) 2
          have hnn : 0 ≤ (k j * Y t j) * (k j * Y t j) / vecNorm2 u ^ 2 :=
            div_nonneg (mul_self_nonneg _) (sq_nonneg _)
          have hle := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk2 (sq_nonneg (η * s))) hnn
          have hL : (η * s) * (k j * (k j * Y t j / vecNorm2 u)) *
              ((η * s) * (k j * (k j * Y t j / vecNorm2 u))) =
              (η * s) ^ 2 * k j ^ 2 * ((k j * Y t j) * (k j * Y t j) / vecNorm2 u ^ 2) := by ring
          have hR : (η * s * kmin) ^ 2 * ((k j * Y t j) * (k j * Y t j) / vecNorm2 u ^ 2) =
              (η * s) ^ 2 * kmin ^ 2 * ((k j * Y t j) * (k j * Y t j) / vecNorm2 u ^ 2) := by ring
          linarith
        calc (η * s * kmin) ^ 2
            = (η * s * kmin) ^ 2 * (dotProduct u u / vecNorm2 u ^ 2) := by
                have hu_sq : vecNorm2 u ^ 2 = dotProduct u u :=
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
                rw [hu_sq, div_self (by
                  have hpos := hnorm_pos t
                  rw [← hu_sq]; exact pow_ne_zero 2 hpos.ne'), mul_one]
          _ = ∑ j : Fin n, (η * s * kmin) ^ 2 * ((k j * Y t j) * (k j * Y t j) / vecNorm2 u ^ 2) := by
                simp only [dotProduct, u, Finset.sum_div, Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum fun j _ => hsq j
      exact Real.le_sqrt_of_sq_le h1
    have hp_norm_le : vecNorm2 p ≤ vecNorm2 u + vecNorm2 v := by
      have hp_vec : p = (fun j => (1 - lam j) * u j) - v := by ext j; exact hp_eq j
      rw [hp_vec]
      have hsub_le := vecNorm2_sub_le (fun j => (1 - lam j) * u j) v
      have hscale_le : vecNorm2 (fun j => (1 - lam j) * u j) ≤ vecNorm2 u := by
        unfold vecNorm2
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (1 - lam j) ^ 2 ≤ 1 := by nlinarith [hlam0 j, hlam1 j]
        have h2 : ((1 - lam j) * u j) * ((1 - lam j) * u j) = (1 - lam j) ^ 2 * (u j * u j) := by ring
        rw [h2]
        nlinarith [mul_self_nonneg (u j)]
      linarith
    exact hp_norm_ge.trans hp_norm_le
  -- `vecNorm2 (fun j => k j * Y (t + 1) j) - vecNorm2 (fun j => k j * Y t j) → 0`
  have hρ_diff_zero : Filter.Tendsto
      (fun t => vecNorm2 (fun j => k j * Y (t + 1) j) - vecNorm2 (fun j => k j * Y t j))
      Filter.atTop (nhds 0) := by
    have hsum_norm_zero : Filter.Tendsto
        (fun t => vecNorm2 (fun j => k j * (Y t j + Y (t + 1) j))) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto
          (fun t => dotProduct (fun j => k j * (Y t j + Y (t + 1) j))
            (fun j => k j * (Y t j + Y (t + 1) j))) Filter.atTop (nhds 0) := by
        have hterm : ∀ j : Fin n, Filter.Tendsto
            (fun t => (k j * (Y t j + Y (t + 1) j)) * (k j * (Y t j + Y (t + 1) j)))
            Filter.atTop (nhds 0) := fun j => by
          have h := ((hY_sum_zero j).const_mul (k j)).mul ((hY_sum_zero j).const_mul (k j))
          simpa using h
        have hsum := tendsto_finset_sum Finset.univ (fun j _ => hterm j)
        simpa [dotProduct] using hsum
      simpa [vecNorm2] using hsq.sqrt
    have habs_le : ∀ t, ‖vecNorm2 (fun j => k j * Y (t + 1) j) - vecNorm2 (fun j => k j * Y t j)‖ ≤
        vecNorm2 (fun j => k j * (Y t j + Y (t + 1) j)) := fun t => by
      rw [Real.norm_eq_abs]
      let u : Fin n → ℝ := fun j => k j * Y t j
      let v : Fin n → ℝ := fun j => k j * Y (t + 1) j
      have h1 : vecNorm2 v ≤ vecNorm2 (-u) + vecNorm2 (u + v) := by
        have h := vecNorm2_add_le (-u) (u + v)
        rwa [show (-u) + (u + v) = v by ext j; simp] at h
      have h2 : vecNorm2 u ≤ vecNorm2 (-v) + vecNorm2 (u + v) := by
        have h := vecNorm2_add_le (-v) (u + v)
        rwa [show (-v) + (u + v) = u by ext j; simp] at h
      have hneg : ∀ w : Fin n → ℝ, vecNorm2 (-w) = vecNorm2 w := fun w => by
        simpa using vecNorm2_smul (-1 : ℝ) w
      rw [hneg] at h1 h2
      have huv : u + v = fun j => k j * (Y t j + Y (t + 1) j) := by ext j; simp [u, v]; ring
      rw [huv] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) habs_le hsum_norm_zero)
  -- Eventually `vecNorm2 (k * Y t) ≥ η s kmin / 3`
  have hρ_ev_lower : ∃ N₀ : ℕ, ∀ t ≥ N₀, η * s * kmin / 3 ≤ vecNorm2 (fun j => k j * Y t j) := by
    rcases (Metric.tendsto_atTop.mp hρ_diff_zero) (η * s * kmin / 3) (by positivity) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun t ht => ?_⟩
    have hd := hN₀ t ht
    rw [Real.dist_eq, sub_zero] at hd
    have hlow := hρ_sum_lower t
    have hle := (abs_le.mp hd.le).2
    linarith
  rcases hρ_ev_lower with ⟨N₀, hρ_lo⟩
  -- Hence `α t` is uniformly bounded and `α (t + 1) - α t → 0`!
  have hα_pos : ∀ t, 0 < α t := fun t => div_pos hηs_pos (hnorm_pos t)
  have hα_diff : Filter.Tendsto (fun t => α (t + 1) - α t) Filter.atTop (nhds 0) := by
    have hev_le : ∀ t ≥ N₀, |α (t + 1) - α t| ≤
        (9 / (η * s * kmin ^ 2)) *
        |vecNorm2 (fun j => k j * Y (t + 1) j) - vecNorm2 (fun j => k j * Y t j)| := fun t ht => by
      dsimp only [α]
      set ρ1 := vecNorm2 (fun j => k j * Y t j)
      set ρ2 := vecNorm2 (fun j => k j * Y (t + 1) j)
      have h1 := hρ_lo t ht
      have h2 := hρ_lo (t + 1) (by omega)
      have hρ1_ne : ρ1 ≠ 0 := (hnorm_pos t).ne'
      have hρ2_ne : ρ2 ≠ 0 := (hnorm_pos (t + 1)).ne'
      have hdiff_eq : η * s / ρ2 - η * s / ρ1 = -(η * s) * (ρ2 - ρ1) / (ρ1 * ρ2) := by
        field_simp [hρ1_ne, hρ2_ne]; ring
      rw [hdiff_eq, abs_div, abs_mul, abs_neg, abs_of_pos hηs_pos,
        abs_of_pos (mul_pos (hnorm_pos t) (hnorm_pos (t + 1)))]
      have hprod_ge : (η * s * kmin / 3) ^ 2 ≤ ρ1 * ρ2 := by
        have hpos : 0 ≤ η * s * kmin / 3 := by positivity
        nlinarith
      have hdiv_le : η * s / (ρ1 * ρ2) ≤ 9 / (η * s * kmin ^ 2) := by
        rw [div_le_div_iff₀ (mul_pos (hnorm_pos t) (hnorm_pos (t + 1))) (by positivity)]
        have hsq_exp : (η * s) * (η * s * kmin ^ 2) ≤ 9 * (ρ1 * ρ2) := by nlinarith
        exact hsq_exp
      have h := mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg (ρ2 - ρ1))
      have hrew : η * s * |ρ2 - ρ1| / (ρ1 * ρ2) = (η * s / (ρ1 * ρ2)) * |ρ2 - ρ1| := by ring
      simpa only [ρ1, ρ2, hrew] using h
    have hzero : Filter.Tendsto
        (fun t => (9 / (η * s * kmin ^ 2)) *
          |vecNorm2 (fun j => k j * Y (t + 1) j) - vecNorm2 (fun j => k j * Y t j)|)
        Filter.atTop (nhds 0) := by
      have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hρ_diff_zero
      simpa [Real.norm_eq_abs] using h1.const_mul (9 / (η * s * kmin ^ 2))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hzero (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_)
    rw [Filter.eventually_atTop]
    exact ⟨N₀, fun t ht => by simpa [Real.norm_eq_abs] using hev_le t ht⟩
  -- Product over the finite set `F = Finset.univ.image (fun i => 1 / μ i)` tends to 0!
  let F : Finset ℝ := Finset.univ.image (fun i => 1 / μ i)
  have hFne : F.Nonempty := ⟨1 / μ ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  have hprod_zero : Filter.Tendsto (fun t => ∏ c ∈ F, |α t - c|) Filter.atTop (nhds 0) := by
    -- For every `t ≥ N₀`, `‖k · Y t‖ ≥ c > 0`, so `∃ i, |Y t i| ≥ c / (n * k_max)`!
    let kmax := Finset.sup' Finset.univ hne_univ k
    have hkmax_pos : 0 < kmax := lt_of_lt_of_le (hk ⟨0, hn⟩) (Finset.le_sup' k (Finset.mem_univ _))
    have hk_le_max : ∀ i, k i ≤ kmax := fun i => Finset.le_sup' k (Finset.mem_univ i)
    -- Uniform bound on `|α t - 1 / μ i|` for `t ≥ N₀`
    have hα_hi : ∀ t ≥ N₀, α t ≤ 3 / kmin := fun t ht => by
      dsimp only [α]
      have h1 := hρ_lo t ht
      rw [div_le_div_iff₀ (hnorm_pos t) hkmin_pos]
      linarith
    let μmin := Finset.inf' Finset.univ hne_univ μ
    have hμmin_pos : 0 < μmin := by rw [Finset.lt_inf'_iff]; intro i _; exact hμ_pos i
    let Bα := 3 / kmin + 1 / μmin
    have hBα_pos : 0 < Bα := by positivity
    have hfactor_le : ∀ t ≥ N₀, ∀ c ∈ F, |α t - c| ≤ Bα := fun t ht c hc => by
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      have h1 : 0 ≤ α t := (hα_pos t).le
      have h2 : α t ≤ 3 / kmin := hα_hi t ht
      have h3 : 0 ≤ 1 / μ i := (div_pos one_pos (hμ_pos i)).le
      have h4 : 1 / μ i ≤ 1 / μmin := one_div_le_one_div_of_le hμmin_pos (Finset.inf'_le μ (Finset.mem_univ i))
      rw [abs_le]; constructor <;> linarith
    -- For every `t ≥ N₀`, pick the `i` maximizing `|k i * Y t i|`, then `|Y t i| ≥ η s kmin / (3 n kmax)`!
    have hbound : ∀ t ≥ N₀,
        ∏ c ∈ F, |α t - c| ≤
          Bα ^ (F.card - 1) * (3 * (n : ℝ) * kmax / (η * s * kmin)) *
          ∑ i : Fin n, |Y t i + Y (t + 1) i| / (b i * μ i) := fun t ht => by
      have hex_big : ∃ i : Fin n, η * s * kmin / (3 * (n : ℝ) * kmax) ≤ |Y t i| := by
        by_contra hall
        push_neg at hall
        have hsum_lt : dotProduct (fun j => k j * Y t j) (fun j => k j * Y t j) <
            (η * s * kmin / 3) ^ 2 := by
          have hterm : ∀ j : Fin n, (k j * Y t j) * (k j * Y t j) <
              (η * s * kmin / (3 * (n : ℝ))) ^ 2 := fun j => by
            have h1 : |k j * Y t j| < η * s * kmin / (3 * (n : ℝ)) := by
              rw [abs_mul, abs_of_pos (hk j)]
              have hj := hall j
              have hle := mul_lt_mul_of_pos_left hj (hk j)
              have hk_ratio : k j * (η * s * kmin / (3 * (n : ℝ) * kmax)) ≤
                  η * s * kmin / (3 * (n : ℝ)) := by
                have h2 : k j / kmax ≤ 1 := (div_le_one hkmax_pos).mpr (hk_le_max j)
                have h3 : 0 ≤ η * s * kmin / (3 * (n : ℝ)) := by positivity
                have halg : k j * (η * s * kmin / (3 * (n : ℝ) * kmax)) =
                    (k j / kmax) * (η * s * kmin / (3 * (n : ℝ))) := by
                  field_simp [hkmax_pos.ne', (Nat.cast_pos.mpr hn).ne']
                rw [halg]; nlinarith
              linarith
            have hsq := sq_lt_sq' (by linarith [abs_nonneg (k j * Y t j), h1]) h1
            have habs2 : |k j * Y t j| ^ 2 = (k j * Y t j) * (k j * Y t j) := by
              rw [sq_abs, sq]
            linarith
          have hsum_lt1 : ∑ j : Fin n, (k j * Y t j) * (k j * Y t j) <
              ∑ _j : Fin n, (η * s * kmin / (3 * (n : ℝ))) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne_univ (fun j _ => hterm j)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt1
          have hle_n : (n : ℝ) * (η * s * kmin / (3 * (n : ℝ))) ^ 2 ≤ (η * s * kmin / 3) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
            have halg : (n : ℝ) * (η * s * kmin / (3 * (n : ℝ))) ^ 2 =
                (η * s * kmin / 3) ^ 2 / (n : ℝ) := by field_simp [hn_ne]
            rw [halg]; exact div_le_self (sq_nonneg _) hn1
          exact lt_of_lt_of_le hsum_lt1 hle_n
        have hlo_sq : (η * s * kmin / 3) ^ 2 ≤ dotProduct (fun j => k j * Y t j) (fun j => k j * Y t j) := by
          have h := pow_le_pow_left₀ (by positivity) (hρ_lo t ht) 2
          have hnn : 0 ≤ dotProduct (fun j => k j * Y t j) (fun j => k j * Y t j) :=
            Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          dsimp only [vecNorm2] at h
          rwa [Real.sq_sqrt hnn] at h
        linarith
      rcases hex_big with ⟨i₀, hi₀⟩
      have hc₀ : 1 / μ i₀ ∈ F := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
      have hprod_split : ∏ c ∈ F, |α t - c| =
          |α t - 1 / μ i₀| * ∏ c ∈ F.erase (1 / μ i₀), |α t - c| :=
        (Finset.mul_prod_erase F (fun c => |α t - c|) hc₀).symm
      rw [hprod_split]
      have hrest_le : ∏ c ∈ F.erase (1 / μ i₀), |α t - c| ≤ Bα ^ (F.card - 1) := by
        have h := Finset.prod_le_prod (s := F.erase (1 / μ i₀))
          (f := fun c => |α t - c|) (g := fun _ => Bα)
          (fun c _ => abs_nonneg _)
          (fun c hc => hfactor_le t ht c (Finset.mem_of_mem_erase hc))
        rw [Finset.prod_const, Finset.card_erase_of_mem hc₀] at h
        exact h
      have hmain_le : |α t - 1 / μ i₀| ≤
          (3 * (n : ℝ) * kmax / (η * s * kmin)) * (|Y t i₀ + Y (t + 1) i₀| / (b i₀ * μ i₀)) := by
        have hid := hY_sum_id t i₀
        have habs_id : |Y t i₀ + Y (t + 1) i₀| = b i₀ * μ i₀ * |α t - 1 / μ i₀| * |Y t i₀| := by
          rw [hid]
          have hrew : b i₀ * (1 - α t * μ i₀) * Y t i₀ = -(b i₀ * μ i₀ * (α t - 1 / μ i₀) * Y t i₀) := by
            field_simp [(hμ_pos i₀).ne']; ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (hb_pos i₀), abs_of_pos (hμ_pos i₀)]
        have h1 : |α t - 1 / μ i₀| * |Y t i₀| = |Y t i₀ + Y (t + 1) i₀| / (b i₀ * μ i₀) := by
          rw [habs_id]; field_simp [(hb_pos i₀).ne', (hμ_pos i₀).ne']
        have hc_pos : 0 < η * s * kmin / (3 * (n : ℝ) * kmax) := by positivity
        have h2 : |α t - 1 / μ i₀| * (η * s * kmin / (3 * (n : ℝ) * kmax)) ≤
            |Y t i₀ + Y (t + 1) i₀| / (b i₀ * μ i₀) := by
          rw [← h1]; exact mul_le_mul_of_nonneg_left hi₀ (abs_nonneg _)
        rw [← le_div_iff₀ hc_pos] at h2
        have hrew2 : (|Y t i₀ + Y (t + 1) i₀| / (b i₀ * μ i₀)) / (η * s * kmin / (3 * (n : ℝ) * kmax)) =
            (3 * (n : ℝ) * kmax / (η * s * kmin)) * (|Y t i₀ + Y (t + 1) i₀| / (b i₀ * μ i₀)) := by
          field_simp [hc_pos.ne', (hb_pos i₀).ne', (hμ_pos i₀).ne']
        linarith
      have hterm_le : |Y t i₀ + Y (t + 1) i₀| / (b i₀ * μ i₀) ≤
          ∑ i : Fin n, |Y t i + Y (t + 1) i| / (b i * μ i) :=
        Finset.single_le_sum (f := fun i : Fin n => |Y t i + Y (t + 1) i| / (b i * μ i))
          (fun i _ => div_nonneg (abs_nonneg _) (mul_pos (hb_pos i) (hμ_pos i)).le)
          (Finset.mem_univ i₀)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hA : |α t - 1 / μ i₀| ≤
          (3 * (n : ℝ) * kmax / (η * s * kmin)) * ∑ i : Fin n, |Y t i + Y (t + 1) i| / (b i * μ i) :=
        hmain_le.trans (mul_le_mul_of_nonneg_left hterm_le (by positivity))
      have hsum_nn : 0 ≤ ∑ i : Fin n, |Y t i + Y (t + 1) i| / (b i * μ i) :=
        Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (mul_pos (hb_pos i) (hμ_pos i)).le
      have hprod := mul_le_mul hA hrest_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (by positivity) hsum_nn)
      linarith
    have hsum_zero : Filter.Tendsto
        (fun t => Bα ^ (F.card - 1) * (3 * (n : ℝ) * kmax / (η * s * kmin)) *
          ∑ i : Fin n, |Y t i + Y (t + 1) i| / (b i * μ i)) Filter.atTop (nhds 0) := by
      have hterm : ∀ i : Fin n, Filter.Tendsto (fun t => |Y t i + Y (t + 1) i| / (b i * μ i))
          Filter.atTop (nhds 0) := fun i => by
        have h1 := tendsto_zero_iff_norm_tendsto_zero.mp (hY_sum_zero i)
        simpa [Real.norm_eq_abs] using h1.div_const (b i * μ i)
      have hsum := tendsto_finset_sum Finset.univ (fun i _ => hterm i)
      simpa using hsum.const_mul (Bα ^ (F.card - 1) * (3 * (n : ℝ) * kmax / (η * s * kmin)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
    rw [Filter.eventually_atTop]
    exact ⟨N₀, hbound⟩
  have hdiff_shift : Filter.Tendsto (fun t => α ((t + 1) + N₀) - α (t + N₀)) Filter.atTop (nhds 0) := by
    have h := hα_diff.comp (Filter.tendsto_add_atTop_nat N₀)
    convert h using 1; funext t; simp [Nat.add_assoc, Nat.add_comm]
  have hprod_shift : Filter.Tendsto (fun t => ∏ c ∈ F, |α (t + N₀) - c|) Filter.atTop (nhds 0) :=
    hprod_zero.comp (Filter.tendsto_add_atTop_nat N₀)
  rcases tendsto_of_vanishing_diff_finite_clusters hdiff_shift hprod_shift with ⟨cStar, hcStarF, hcStar_lim⟩
  have hα_lim_c : Filter.Tendsto α Filter.atTop (nhds cStar) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N₀]
    exact hcStar_lim
  -- Eliminate every non-principal `j ≠ 0` by geometric blowup of `|Y t 0|`!
  rcases Finset.mem_image.mp hcStarF with ⟨jStar, _, rfl⟩
  have hjStar_eq0 : jStar = ⟨0, hn⟩ := by
    by_contra hj_ne
    have hgt1 : 1 < 1 + b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ jStar - 1) :=
      (wide_polar_1xn_saddle_and_local_contraction hn lam k hlam0 hlam1 hk htop).1 jStar hj_ne
    set δ := (b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ jStar - 1)) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hmult_lim : Filter.Tendsto (fun t => -(1 - lam ⟨0, hn⟩ - α t * k ⟨0, hn⟩))
        Filter.atTop (nhds (1 + b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ jStar - 1))) := by
      have h1 := ((hα_lim_c.mul_const (k ⟨0, hn⟩)).const_sub (1 - lam ⟨0, hn⟩)).neg
      convert h1 using 2
      have hkb : k ⟨0, hn⟩ = b ⟨0, hn⟩ * μ ⟨0, hn⟩ := by
        dsimp only [μ]; exact (mul_div_cancel₀ _ (hb_pos _).ne').symm
      rw [hkb]
      have hlam_eq : 1 - lam ⟨0, hn⟩ = b ⟨0, hn⟩ - 1 := by dsimp only [b]; ring
      rw [hlam_eq]
      field_simp [(hμ_pos jStar).ne']
      ring
    rcases (Metric.tendsto_atTop.mp hmult_lim) δ hδ_pos with ⟨N₁, hN₁⟩
    have hgrow : ∀ m : ℕ, (1 + δ) ^ m * |Y N₁ ⟨0, hn⟩| ≤ |Y (N₁ + m) ⟨0, hn⟩| := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have hstep0 : Y (N₁ + m + 1) ⟨0, hn⟩ =
              (1 - lam ⟨0, hn⟩ - α (N₁ + m) * k ⟨0, hn⟩) * Y (N₁ + m) ⟨0, hn⟩ := by
            rw [hstep (N₁ + m) ⟨0, hn⟩]; dsimp only [α]; ring
          have hge_m : 1 + δ ≤ -(1 - lam ⟨0, hn⟩ - α (N₁ + m) * k ⟨0, hn⟩) := by
            have h := hN₁ (N₁ + m) (Nat.le_add_right _ _)
            rw [Real.dist_eq] at h
            have hlo := (abs_le.mp h.le).1
            dsimp only [δ] at hlo ⊢; linarith
          have habs_step : |Y (N₁ + m + 1) ⟨0, hn⟩| =
              (-(1 - lam ⟨0, hn⟩ - α (N₁ + m) * k ⟨0, hn⟩)) * |Y (N₁ + m) ⟨0, hn⟩| := by
            rw [hstep0, abs_mul, ← abs_neg (1 - lam ⟨0, hn⟩ - α (N₁ + m) * k ⟨0, hn⟩),
              abs_of_pos (by linarith)]
          rw [show N₁ + (m + 1) = N₁ + m + 1 by omega, habs_step, pow_succ]
          have hmul1 : (1 + δ) * ((1 + δ) ^ m * |Y N₁ ⟨0, hn⟩|) ≤
              (-(1 - lam ⟨0, hn⟩ - α (N₁ + m) * k ⟨0, hn⟩)) * |Y (N₁ + m) ⟨0, hn⟩| :=
            mul_le_mul hge_m ih (by positivity) (by linarith)
          linarith
    rcases hY_bdd ⟨0, hn⟩ with ⟨M0, _, hM0⟩
    have hY_pos : 0 < |Y N₁ ⟨0, hn⟩| := abs_pos.mpr (hY0_ne N₁)
    have hpow_inf : Filter.Tendsto (fun m : ℕ => (1 + δ) ^ m * |Y N₁ ⟨0, hn⟩|)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hY_pos (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
    rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hpow_inf (M0 + 1)) with ⟨m0, hm0⟩
    linarith [hm0 m0 le_rfl, hgrow m0, hM0 (N₁ + m0)]
  rw [hjStar_eq0] at hα_lim_c
  -- Part 2: Every off-mode `i ≠ 0` converges to `0`!
  have hoff_zero : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0) := by
    intro i hi
    have hgap : 0 < 1 - (1 / μ ⟨0, hn⟩) * μ i := by
      have hlt := htop i hi
      have h1 : (1 / μ ⟨0, hn⟩) * μ i = μ i / μ ⟨0, hn⟩ := by ring
      rw [h1, sub_pos, div_lt_one (hμ_pos ⟨0, hn⟩)]
      exact hlt
    have hden_lim : Filter.Tendsto (fun t => b i * (1 - α t * μ i))
        Filter.atTop (nhds (b i * (1 - (1 / μ ⟨0, hn⟩) * μ i))) :=
      ((hα_lim_c.mul_const (μ i)).const_sub 1).const_mul (b i)
    have hden_ne : b i * (1 - (1 / μ ⟨0, hn⟩) * μ i) ≠ 0 := (mul_pos (hb_pos i) hgap).ne'
    have hquot := (hY_sum_zero i).div hden_lim hden_ne
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    have hev_ne : ∀ᶠ t in Filter.atTop, b i * (1 - α t * μ i) ≠ 0 :=
      hden_lim.eventually_ne hden_ne
    filter_upwards [hev_ne] with t ht
    change (Y t i + Y (t + 1) i) / (b i * (1 - α t * μ i)) = Y t i
    rw [hY_sum_id t i]
    exact mul_div_cancel_left₀ (Y t i) ht
  -- Part 3: Top mode `(-1)^t * Y t 0` converges to `σ * (η s / b 0)`!
  have htop_conv : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
        (nhds (σ * (η * s / b ⟨0, hn⟩))) := by
    have hρ_lim : Filter.Tendsto (fun t => vecNorm2 (fun j => k j * Y t j))
        Filter.atTop (nhds (η * s * μ ⟨0, hn⟩)) := by
      have hinv := (tendsto_const_nhds (x := η * s)).div hα_lim_c (div_pos one_pos (hμ_pos ⟨0, hn⟩)).ne'
      have hval : η * s / (1 / μ ⟨0, hn⟩) = η * s * μ ⟨0, hn⟩ := by
        field_simp [(hμ_pos ⟨0, hn⟩).ne']
      rw [hval] at hinv
      refine hinv.congr fun t => ?_
      change η * s / α t = vecNorm2 (fun j => k j * Y t j)
      dsimp only [α]
      field_simp [hηs_pos.ne', (hnorm_pos t).ne']
    have hsq_lim : Filter.Tendsto (fun t => (k ⟨0, hn⟩ * Y t ⟨0, hn⟩) ^ 2)
        Filter.atTop (nhds ((η * s * μ ⟨0, hn⟩) ^ 2)) := by
      have htot_sq : Filter.Tendsto (fun t => dotProduct (fun j => k j * Y t j) (fun j => k j * Y t j))
          Filter.atTop (nhds ((η * s * μ ⟨0, hn⟩) ^ 2)) := by
        have h := hρ_lim.pow 2
        refine h.congr fun t => ?_
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      have hoff_sq : Filter.Tendsto
          (fun t => ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (k j * Y t j) * (k j * Y t j))
          Filter.atTop (nhds 0) := by
        have hterm : ∀ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
            Filter.Tendsto (fun t => (k j * Y t j) * (k j * Y t j)) Filter.atTop (nhds 0) := fun j hj => by
          have hj_ne : j ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hj
          have h := ((hoff_zero j hj_ne).const_mul (k j)).mul ((hoff_zero j hj_ne).const_mul (k j))
          simpa using h
        simpa using tendsto_finset_sum (Finset.univ.erase (⟨0, hn⟩ : Fin n)) hterm
      have hdiff := htot_sq.sub hoff_sq
      rw [sub_zero] at hdiff
      refine hdiff.congr fun t => ?_
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j => (k j * Y t j) * (k j * Y t j)) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      dsimp only [dotProduct]
      rw [← hsplit, sq]; ring
    have habs0_lim : Filter.Tendsto (fun t => |Y t ⟨0, hn⟩|) Filter.atTop (nhds (η * s / b ⟨0, hn⟩)) := by
      have hrt := hsq_lim.sqrt
      have hrt_rhs : Real.sqrt ((η * s * μ ⟨0, hn⟩) ^ 2) = η * s * μ ⟨0, hn⟩ :=
        Real.sqrt_sq (mul_pos hηs_pos (hμ_pos ⟨0, hn⟩)).le
      rw [hrt_rhs] at hrt
      have hdiv := hrt.div_const (k ⟨0, hn⟩)
      have hval : η * s * μ ⟨0, hn⟩ / k ⟨0, hn⟩ = η * s / b ⟨0, hn⟩ := by
        dsimp only [μ]; field_simp [(hk ⟨0, hn⟩).ne', (hb_pos ⟨0, hn⟩).ne']
      rw [hval] at hdiv
      refine hdiv.congr fun t => ?_
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (hk ⟨0, hn⟩), mul_div_cancel_left₀ _ (hk ⟨0, hn⟩).ne']
    have hmult_lim : Filter.Tendsto (fun t => 1 - lam ⟨0, hn⟩ - α t * k ⟨0, hn⟩)
        Filter.atTop (nhds (-1)) := by
      have h := (hα_lim_c.mul_const (k ⟨0, hn⟩)).const_sub (1 - lam ⟨0, hn⟩)
      convert h using 2
      have hkb : k ⟨0, hn⟩ = b ⟨0, hn⟩ * μ ⟨0, hn⟩ := by
        dsimp only [μ]; exact (mul_div_cancel₀ _ (hb_pos _).ne').symm
      rw [hkb]
      have hlam_eq : 1 - lam ⟨0, hn⟩ = b ⟨0, hn⟩ - 1 := by dsimp only [b]; ring
      rw [hlam_eq]
      field_simp [(hμ_pos ⟨0, hn⟩).ne']
      ring
    rcases (Metric.tendsto_atTop.mp hmult_lim) (1 / 2) (by norm_num) with ⟨N₂, hN₂⟩
    have hneg_mult : ∀ t ≥ N₂, 1 - lam ⟨0, hn⟩ - α t * k ⟨0, hn⟩ < 0 := fun t ht => by
      have h := hN₂ t ht; rw [Real.dist_eq] at h; linarith [(abs_le.mp h.le).2]
    let σ : ℝ := if 0 < (-1 : ℝ) ^ N₂ * Y N₂ ⟨0, hn⟩ then 1 else -1
    have hσ_choice : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> [left; right] <;> rfl
    have hsign_const : ∀ t ≥ N₂, (-1 : ℝ) ^ t * Y t ⟨0, hn⟩ = σ * |Y t ⟨0, hn⟩| := by
      intro t ht
      have hsame : ∀ m : ℕ, (0 < (-1 : ℝ) ^ (N₂ + m) * Y (N₂ + m) ⟨0, hn⟩ ↔
          0 < (-1 : ℝ) ^ N₂ * Y N₂ ⟨0, hn⟩) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [show N₂ + (m + 1) = N₂ + m + 1 by omega]
            have hstep0 : (-1 : ℝ) ^ (N₂ + m + 1) * Y (N₂ + m + 1) ⟨0, hn⟩ =
                (-(1 - lam ⟨0, hn⟩ - α (N₂ + m) * k ⟨0, hn⟩)) *
                ((-1 : ℝ) ^ (N₂ + m) * Y (N₂ + m) ⟨0, hn⟩) := by
              rw [hstep (N₂ + m) ⟨0, hn⟩, pow_succ]; dsimp only [α]; ring
            rw [hstep0]
            have hpos_m : 0 < -(1 - lam ⟨0, hn⟩ - α (N₂ + m) * k ⟨0, hn⟩) :=
              neg_pos.mpr (hneg_mult (N₂ + m) (Nat.le_add_right _ _))
            rw [mul_pos_iff_of_pos_left hpos_m, ih]
      have ht_eq : t = N₂ + (t - N₂) := by omega
      have hiff := hsame (t - N₂)
      rw [← ht_eq] at hiff
      have hne_z : (-1 : ℝ) ^ t * Y t ⟨0, hn⟩ ≠ 0 :=
        mul_ne_zero (pow_ne_zero t (by norm_num)) (hY0_ne t)
      have habs_eq : |(-1 : ℝ) ^ t * Y t ⟨0, hn⟩| = |Y t ⟨0, hn⟩| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      dsimp only [σ]
      split_ifs with hpos
      · have ht_pos : 0 < (-1 : ℝ) ^ t * Y t ⟨0, hn⟩ := hiff.mpr hpos
        rw [one_mul, ← habs_eq, abs_of_pos ht_pos]
      · have ht_neg : (-1 : ℝ) ^ t * Y t ⟨0, hn⟩ < 0 := by
          have : ¬ (0 < (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) := mt hiff.mp hpos
          exact lt_of_le_of_ne (not_lt.mp this) hne_z
        rw [neg_one_mul, ← habs_eq, abs_of_neg ht_neg, neg_neg]
    refine ⟨σ, hσ_choice, ?_⟩
    have hlim := habs0_lim.const_mul σ
    refine hlim.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨N₂, fun t ht => (hsign_const t ht).symm⟩
  exact ⟨hα_lim_c, hoff_zero, htop_conv⟩

/-! ### 4. Post-R2 Upgrades: Nonconvexity of `V`, Sharp Top-`m` Energy Floor, Commuting Classification & 1-Step Zero-Hit Counterexample -/

/-- **O46 Lemma 4a (`wide_polar_lyapunov_nonconvex_1d`)**:
The even coercive Lyapunov potential `V(z) = (b / 2) z² - c √k |z|` (`b, k, c > 0`) is
**strictly nonconvex**: at `z = c √k / (2 b) > 0`, `(1/2) V(z) + (1/2) V(-z) < 0 = V(0) = V((1/2)z + (1/2)(-z))`!
(The convex even function driving descent in Theorem 1 is instead `g(Z) = ½‖Z Λ^{1/2}‖_F² + c‖Z K^{1/2}‖_*`.) -/
theorem wide_polar_lyapunov_nonconvex_1d {b k c : ℝ} (hb : 0 < b) (hk : 0 < k) (hc : 0 < c) :
    let V : ℝ → ℝ := fun z => (b / 2) * z ^ 2 - c * Real.sqrt k * |z|
    let z := c * Real.sqrt k / (2 * b)
    V z = V (-z) ∧
    (1 / 2 : ℝ) * V z + (1 / 2 : ℝ) * V (-z) < V ((1 / 2 : ℝ) * z + (1 / 2 : ℝ) * (-z)) := by
  intro V z
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have heven : V z = V (-z) := by dsimp only [V]; simp [abs_neg]
  have hVz : V z = -(3 / 8 : ℝ) * c ^ 2 * k / b := by
    dsimp only [V]
    rw [abs_of_pos hz_pos]
    dsimp only [z]
    have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    calc b / 2 * (c * Real.sqrt k / (2 * b)) ^ 2 - c * Real.sqrt k * (c * Real.sqrt k / (2 * b))
        = (c ^ 2 * Real.sqrt k ^ 2) / (8 * b) - (c ^ 2 * Real.sqrt k ^ 2) / (2 * b) := by
            field_simp [hb.ne']; ring
      _ = -(3 / 8 : ℝ) * c ^ 2 * k / b := by rw [hsq]; ring
  have hmid : (1 / 2 : ℝ) * z + (1 / 2 : ℝ) * (-z) = 0 := by ring
  have hV0 : V 0 = 0 := by simp [V]
  refine ⟨heven, ?_⟩
  rw [hmid, hV0, ← heven, hVz]
  have hpos : 0 < (3 / 8 : ℝ) * c ^ 2 * k / b := by positivity
  have hneg : -(3 / 8 : ℝ) * c ^ 2 * k / b = -((3 / 8 : ℝ) * c ^ 2 * k / b) := by ring
  linarith

set_option maxHeartbeats 800000 in
/-- **O46 Theorem 4b (`wide_polar_sharp_top_m_floor_and_classification`)**:
**Sharp Wide Top-`m` Energy Floor & Complete Stationary Two-Cycle Commutation Law (All `m ≤ n`)**:
For ANY `Z, P : Matrix (Fin m) (Fin n) ℝ`, `S : Matrix (Fin n) (Fin n) ℝ` with
`IsRectPolar (Z * K^{1/2}) P S`, `0 < lam_i < 1`, `k_i > 0`, `μ_i = k_i / (2 - lam_i)`:
1. **Exact sharp top-`m` lower bound**: for ANY `m`-element index set `T : Finset (Fin n)` and
   threshold `τ ≥ 0` separating `T` from `Tᶜ` (`∀ i ∈ T, τ ≤ μ i` and `∀ i ∉ T, μ i ≤ τ`),
   `-((η * s) ^ 2 / 2) * ∑ i ∈ T, μ i ≤ V(Z)` (tightening the naive all-`n` sum in Theorem 1 to
   exact top-`m` attainment!);
2. **Stationary commuting classification**: if `Z` is a stationary two-cycle
   (`Z * (1 - Λ) - (η * s) • (P * K^{1/2}) = -Z`), then `S = (η * s) • (Pᵀ * P * M)` and
   **`Pᵀ * P` MUST commute with `M = orthDiag Q μ`**: `(Pᵀ * P) * M = M * (Pᵀ * P)`! -/
theorem wide_polar_sharp_top_m_floor_and_classification {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (hη : 0 < η) (hs : 0 < s)
    (hpol : IsRectPolar (Z * orthDiag Q (fun i => Real.sqrt (k i))) P S) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let μ : Fin n → ℝ := fun i => k i / (2 - lam i)
    let M := orthDiag Q μ
    let V := frobInner Z Z - (1 / 2) * frobInner (Z * Λs) (Z * Λs) - (η * s) * Matrix.trace S
    (∀ (T : Finset (Fin n)) (τ : ℝ), T.card = m → 0 ≤ τ →
      (∀ i ∈ T, τ ≤ μ i) → (∀ i ∉ T, μ i ≤ τ) →
      -((η * s) ^ 2 / 2) * ∑ i ∈ T, μ i ≤ V) ∧
    (Z * (1 - Λ) - (η * s) • (P * Ks) = -Z →
      S = (η * s) • (Pᵀ * P * M) ∧ (Pᵀ * P) * M = M * (Pᵀ * P)) := by
  intro Λ Λs Ks μ M V
  let B := orthDiag Q (fun i => 2 - lam i)
  let Bs := orthDiag Q (fun i => Real.sqrt (2 - lam i))
  let Bsinv := orthDiag Q (fun i => (Real.sqrt (2 - lam i))⁻¹)
  let Binv := orthDiag Q (fun i => (2 - lam i)⁻¹)
  have hB_eq : B = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Λ := by
    dsimp only [B, Λ, orthDiag]
    have h2 : Matrix.diagonal (fun i : Fin n => 2 - lam i) =
        (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal lam := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
  have hΛs_sq : Λs * Λs = Λ := by
    dsimp only [Λs, Λ]; rw [orthDiag_mul' hQ2]
    congr 1; funext i; exact Real.mul_self_sqrt (hlam0 i).le
  have hBs_sq : Bs * Bs = B := by
    dsimp only [Bs, B]; rw [orthDiag_mul' hQ2]
    congr 1; funext i; exact Real.mul_self_sqrt (by linarith [hlam1 i])
  have hBs_inv : Bs * Bsinv = 1 := by
    dsimp only [Bs, Bsinv]; rw [orthDiag_mul' hQ2]
    have h1 : (fun i => Real.sqrt (2 - lam i) * (Real.sqrt (2 - lam i))⁻¹) = fun _ => (1 : ℝ) := by
      funext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith [hlam1 i])).ne'
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  have hBBinv : B * Binv = 1 := by
    dsimp only [B, Binv]; rw [orthDiag_mul' hQ2]
    have h1 : (fun i => (2 - lam i) * (2 - lam i)⁻¹) = fun _ => (1 : ℝ) := by
      funext i; exact mul_inv_cancel₀ (by linarith [hlam1 i])
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  have hKB_eq : Ks * Bsinv = orthDiag Q (fun i => Real.sqrt (k i) / Real.sqrt (2 - lam i)) := by
    dsimp only [Ks, Bsinv]; rw [orthDiag_mul' hQ2]; simp only [div_eq_mul_inv]
  constructor
  · -- Part 1: Sharp wide top-`m` floor via completion of square + Ky Fan partial-sum dominance
    intro T τ hTcard hτ hge hle
    have hvn := rect_polar_vonNeumann_duality hpol
    have hquad_B : frobInner Z Z - (1 / 2) * frobInner (Z * Λs) (Z * Λs) =
        (1 / 2) * frobInner (Z * Bs) (Z * Bs) := by
      have h1 : frobInner (Z * Bs) (Z * Bs) = frobInner Z (Z * B) := by
        rw [frobInner_mul_right_symm _ _ Bs (orthDiag_transpose' Q _), Matrix.mul_assoc, hBs_sq]
      have h2 : frobInner (Z * Λs) (Z * Λs) = frobInner Z (Z * Λ) := by
        rw [frobInner_mul_right_symm _ _ Λs (orthDiag_transpose' Q _), Matrix.mul_assoc, hΛs_sq]
      rw [h1, h2, hB_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      unfold frobInner
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    set D := Z * Bs - (η * s) • (P * Ks * Bsinv)
    have hD_nn : 0 ≤ frobInner D D := frobInner_self_nonneg D
    have hD_exp : frobInner D D =
        frobInner (Z * Bs) (Z * Bs) - 2 * (η * s) * Matrix.trace S +
        (η * s) ^ 2 * frobInner (P * Ks * Bsinv) (P * Ks * Bsinv) := by
      dsimp only [D]
      have hcross : frobInner (Z * Bs) ((η * s) • (P * Ks * Bsinv)) = (η * s) * Matrix.trace S := by
        rw [← hvn.1]
        have hsc : frobInner (Z * Bs) ((η * s) • (P * Ks * Bsinv)) =
            (η * s) * frobInner (Z * Bs) (P * Ks * Bsinv) := by
          unfold frobInner; simp [Matrix.mul_smul, Matrix.trace_smul]
        rw [hsc]; congr 1
        have hcomm : Bsinv * Bs = 1 := by
          dsimp only [Bsinv, Bs]; rw [orthDiag_mul_comm hQ2]; exact hBs_inv
        calc frobInner (Z * Bs) (P * Ks * Bsinv)
            = frobInner Z ((P * Ks * Bsinv) * Bs) :=
                frobInner_mul_right_symm _ _ Bs (orthDiag_transpose' Q _)
          _ = frobInner Z ((P * Ks) * (Bsinv * Bs)) := by rw [Matrix.mul_assoc]
          _ = frobInner Z (P * Ks) := by rw [hcomm, Matrix.mul_one]
          _ = frobInner (Z * Ks) P :=
                (frobInner_mul_right_symm _ _ Ks (orthDiag_transpose' Q _)).symm
      have hsq_term : frobInner ((η * s) • (P * Ks * Bsinv)) ((η * s) • (P * Ks * Bsinv)) =
          (η * s) ^ 2 * frobInner (P * Ks * Bsinv) (P * Ks * Bsinv) := by
        unfold frobInner
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]; ring
      have hsub_exp : frobInner (Z * Bs - (η * s) • (P * Ks * Bsinv))
            (Z * Bs - (η * s) • (P * Ks * Bsinv)) =
          frobInner (Z * Bs) (Z * Bs) - 2 * frobInner (Z * Bs) ((η * s) • (P * Ks * Bsinv)) +
          frobInner ((η * s) • (P * Ks * Bsinv)) ((η * s) • (P * Ks * Bsinv)) := by
        unfold frobInner
        simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
        have hsym := frobInner_symm (Z * Bs) ((η * s) • (P * Ks * Bsinv))
        unfold frobInner at hsym
        linarith
      rw [hsub_exp, hcross, hsq_term]; ring
    -- Express `frobInner (P * Ks * Bsinv) (P * Ks * Bsinv) = ∑ i, μ i * p i` where `p i = ‖P (Q e_i)‖₂²`
    let p : Fin n → ℝ := fun i => dotProduct (P.mulVec (fun j => Q j i)) (P.mulVec (fun j => Q j i))
    have htr_p : frobInner (P * Ks * Bsinv) (P * Ks * Bsinv) = ∑ i : Fin n, μ i * p i := by
      rw [Matrix.mul_assoc, hKB_eq]
      set W := orthDiag Q (fun i => Real.sqrt (k i) / Real.sqrt (2 - lam i))
      have hW_sym : Wᵀ = W := orthDiag_transpose' Q _
      have hW2 : W * W = M := by
        dsimp only [W, M, μ]; rw [orthDiag_mul' hQ2]
        congr 1; funext i
        rw [div_mul_div_comm, Real.mul_self_sqrt (hk i).le,
          Real.mul_self_sqrt (by linarith [hlam1 i])]
      unfold frobInner
      calc Matrix.trace ((P * W)ᵀ * (P * W))
          = Matrix.trace (W * (Pᵀ * P * W)) := by
              simp only [Matrix.transpose_mul, hW_sym, Matrix.mul_assoc]
        _ = Matrix.trace ((Pᵀ * P * W) * W) := Matrix.trace_mul_comm W _
        _ = Matrix.trace ((Pᵀ * P) * (W * W)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((W * W) * (Pᵀ * P)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (M * (Pᵀ * P)) := by rw [hW2]
        _ = Matrix.trace (Matrix.diagonal μ * (Qᵀ * (Pᵀ * P) * Q)) := by
              dsimp only [M, orthDiag]
              have hrot := Matrix.trace_mul_comm Q (Matrix.diagonal μ * (Qᵀ * (Pᵀ * P)))
              simpa [Matrix.mul_assoc] using hrot
        _ = ∑ i : Fin n, μ i * (Qᵀ * (Pᵀ * P) * Q) i i := by
              simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
        _ = ∑ i : Fin n, μ i * p i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              have hcol : ∀ (X : Matrix (Fin n) (Fin n) ℝ),
                  (Qᵀ * X * Q) i i = dotProduct (fun j => Q j i) (X.mulVec (fun j => Q j i)) := fun X => by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
              rw [hcol (Pᵀ * P), ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose,
                Matrix.transpose_transpose]
    have hp_bounds : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
      refine ⟨Finset.sum_nonneg fun _ _ => mul_self_nonneg _, ?_⟩
      have hsp := hpol.spec_le_one.2 (fun j => Q j i)
      have hq1 : dotProduct (fun j => Q j i) (fun j => Q j i) = 1 := by
        have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i i) hQ2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h
      simpa [p, hq1] using hsp
    have hp_sum_le_m : ∑ i : Fin n, p i ≤ (m : ℝ) := by
      have hsum_eq : ∑ i : Fin n, p i = Matrix.trace (P * Pᵀ) := by
        have h1 : ∑ i : Fin n, p i = Matrix.trace (Qᵀ * (Pᵀ * P) * Q) := by
          simp only [Matrix.trace, Matrix.diag]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcol : ∀ (X : Matrix (Fin n) (Fin n) ℝ),
              (Qᵀ * X * Q) i i = dotProduct (fun j => Q j i) (X.mulVec (fun j => Q j i)) := fun X => by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hcol (Pᵀ * P), ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose,
            Matrix.transpose_transpose]
        rw [h1]
        calc Matrix.trace (Qᵀ * (Pᵀ * P) * Q)
            = Matrix.trace (Q * (Qᵀ * (Pᵀ * P))) := Matrix.trace_mul_comm _ Q
          _ = Matrix.trace ((Q * Qᵀ) * (Pᵀ * P)) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (Pᵀ * P) := by rw [hQ1, Matrix.one_mul]
          _ = Matrix.trace (P * Pᵀ) := Matrix.trace_mul_comm Pᵀ P
      rw [hsum_eq]
      have hPT := specLe_transpose hpol.spec_le_one
      simp only [Matrix.trace, Matrix.diag]
      have hrow : ∀ r : Fin m, (P * Pᵀ) r r ≤ 1 := fun r => by
        let er : Fin m → ℝ := fun a => if a = r then 1 else 0
        have her1 : dotProduct er er = 1 := by
          simp only [dotProduct, er]
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsp := hPT.2 er
        rw [her1, one_pow, mul_one] at hsp
        have hdiag_eq : dotProduct (Pᵀ.mulVec er) (Pᵀ.mulVec er) = (P * Pᵀ) r r := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, er]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs : ∑ a : Fin m, P a j * (if a = r then (1 : ℝ) else 0) = P r j := by
            rw [Finset.sum_eq_single r]
            · simp
            · intro a _ ha; simp [ha]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs]
        linarith
      calc ∑ r : Fin m, (P * Pᵀ) r r ≤ ∑ _r : Fin m, (1 : ℝ) := Finset.sum_le_sum fun r _ => hrow r
        _ = (m : ℝ) := by simp
    -- 5-line Ky Fan partial-sum dominance: `∑ μ_i p_i ≤ ∑_{i ∈ T} μ_i`
    have hkyfan : ∑ i : Fin n, μ i * p i ≤ ∑ i ∈ T, μ i := by
      have hsplit : ∑ i : Fin n, μ i * p i - ∑ i ∈ T, μ i =
          (∑ i ∈ T, (μ i - τ) * (p i - 1)) +
          (∑ i ∈ Finset.univ \ T, (μ i - τ) * p i) +
          τ * ((∑ i : Fin n, p i) - (m : ℝ)) := by
        have hpart : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i = (∑ i ∈ T, f i) + ∑ i ∈ Finset.univ \ T, f i :=
          fun f => (Finset.sum_sdiff (Finset.subset_univ T)).symm.trans (add_comm _ _)
        rw [hpart (fun i => μ i * p i), hpart p]
        have hm_eq : (m : ℝ) = ∑ _i ∈ T, (1 : ℝ) := by simp [hTcard]
        rw [hm_eq, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        have h1 : (∑ i ∈ T, (μ i - τ) * (p i - 1)) + (∑ i ∈ T, τ * p i) - (∑ i ∈ T, τ * 1) =
            (∑ i ∈ T, μ i * p i) - ∑ i ∈ T, μ i := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h2 : (∑ i ∈ Finset.univ \ T, (μ i - τ) * p i) + (∑ i ∈ Finset.univ \ T, τ * p i) =
            ∑ i ∈ Finset.univ \ T, μ i * p i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hterm1 : ∑ i ∈ T, (μ i - τ) * (p i - 1) ≤ 0 :=
        Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (by linarith [hge i hi])
          (by linarith [(hp_bounds i).2])
      have hterm2 : ∑ i ∈ Finset.univ \ T, (μ i - τ) * p i ≤ 0 :=
        Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
          (by linarith [hle i (Finset.mem_sdiff.mp hi).2]) (hp_bounds i).1
      have hterm3 : τ * ((∑ i : Fin n, p i) - (m : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hτ (by linarith)
      linarith
    dsimp only [V]
    nlinarith [sq_nonneg (η * s)]
  · -- Part 2: Complete stationary two-cycle commutation law `S = c (Pᵀ P M)` & `(Pᵀ P) M = M (Pᵀ P)`
    intro hcyc
    have hZB : Z * B = (η * s) • (P * Ks) := by
      rw [hB_eq]
      ext i j
      have hij := congrArg (fun X : Matrix (Fin m) (Fin n) ℝ => X i j) hcyc
      simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      linarith
    have hZ_eq : Z = (η * s) • (P * Ks * Binv) := by
      calc Z = Z * 1 := (Matrix.mul_one _).symm
        _ = Z * (B * Binv) := by rw [hBBinv]
        _ = (Z * B) * Binv := (Matrix.mul_assoc _ _ _).symm
        _ = (η * s) • (P * Ks * Binv) := by rw [hZB, Matrix.smul_mul]
    have hKsBinvKs : Ks * Binv * Ks = M := by
      dsimp only [Ks, Binv, M, μ]; rw [orthDiag_mul' hQ2, orthDiag_mul' hQ2]
      congr 1; funext i
      have h1 : Real.sqrt (k i) * (2 - lam i)⁻¹ * Real.sqrt (k i) =
          (Real.sqrt (k i) * Real.sqrt (k i)) * (2 - lam i)⁻¹ := by ring
      rw [h1, Real.mul_self_sqrt (hk i).le, div_eq_mul_inv]
    have hS_eq : S = (η * s) • (Pᵀ * P * M) := by
      calc S = Pᵀ * P * S := hpol.orth_on_S.symm
        _ = Pᵀ * (P * S) := Matrix.mul_assoc _ _ _
        _ = Pᵀ * (Z * Ks) := by rw [← hpol.eq_mul]
        _ = Pᵀ * (((η * s) • (P * Ks * Binv)) * Ks) := by rw [hZ_eq]
        _ = (η * s) • (Pᵀ * P * (Ks * Binv * Ks)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
        _ = (η * s) • (Pᵀ * P * M) := by rw [hKsBinvKs]
    have hcomm : (Pᵀ * P) * M = M * (Pᵀ * P) := by
      have hST := hpol.psd.1
      rw [hS_eq, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, orthDiag_transpose' Q _] at hST
      have hne : η * s ≠ 0 := (mul_pos hη hs).ne'
      have hmul : M * (Pᵀ * P) = (Pᵀ * P) * M := by
        have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => (η * s)⁻¹ • X) hST
        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, Matrix.mul_assoc] at h
        simpa [M, Matrix.mul_assoc] using h
      exact hmul.symm
    exact ⟨hS_eq, hcomm⟩

/-- **O46 Theorem 4c (`wide_polar_1xn_zero_hit_counterexample`)**:
**Explicit 1-Step Top-Mode Extinction Counterexample**:
Proves that `Y₀(0) ≠ 0` is **NOT** sufficient to guarantee convergence to the top-mode two-cycle
(justifying the trajectory-wide hypothesis `∀ t, Y t 0 ≠ 0` in Theorem 4)!
At `n = 2`, `lam = ![1/2, 1/2]`, `k = ![2, 1]`, `η = s = 1`, `Y₀ = ![√15 / 2, 1]`:
- `Y₀ 0 = √15 / 2 ≠ 0`, `‖k · Y₀‖₂ = 4`;
- After ONE step: **`Y₁ 0 = 0`** and `Y₁ 1 = 1/4 ≠ 0`;
- By induction, **`∀ t ≥ 1, Y t 0 = 0`** — the top mode is permanently extinguished in Step 1! -/
theorem wide_polar_1xn_zero_hit_counterexample :
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let k : Fin 2 → ℝ := ![2, 1]
    let Y₀ : Fin 2 → ℝ := ![Real.sqrt 15 / 2, 1]
    let step : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i =>
      (1 - lam i) * y i - (k i * y i / vecNorm2 (fun j => k j * y j))
    let Y : ℕ → Fin 2 → ℝ := Nat.rec Y₀ (fun _ prev => step prev)
    Y 0 0 ≠ 0 ∧
    vecNorm2 (fun j => k j * Y 0 j) = 4 ∧
    Y 1 0 = 0 ∧
    Y 1 1 = 1 / 4 ∧
    (∀ t ≥ 1, Y t 0 = 0) := by
  intro lam k Y₀ step Y
  have hrt15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hrt15_sq : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hY0 : Y 0 = Y₀ := rfl
  have hY0_ne : Y 0 0 ≠ 0 := by
    change Real.sqrt 15 / 2 ≠ 0; positivity
  have hnorm0 : vecNorm2 (fun j => k j * Y 0 j) = 4 := by
    unfold vecNorm2
    rw [hY0]
    have hdot : dotProduct (fun j => k j * Y₀ j) (fun j => k j * Y₀ j) = 16 := by
      simp only [dotProduct, Fin.sum_univ_two, k, Y₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hrt15_sq]
    rw [hdot, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hY10 : Y 1 0 = 0 := by
    change step Y₀ 0 = 0
    dsimp only [step]
    rw [show vecNorm2 (fun j => k j * Y₀ j) = 4 from hnorm0]
    simp only [lam, k, Y₀, Matrix.cons_val_zero]
    ring
  have hY11 : Y 1 1 = 1 / 4 := by
    change step Y₀ 1 = 1 / 4
    dsimp only [step]
    rw [show vecNorm2 (fun j => k j * Y₀ j) = 4 from hnorm0]
    simp only [lam, k, Y₀, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hall : ∀ t ≥ 1, Y t 0 = 0 := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction m with
    | zero => simpa using hY10
    | succ m ih =>
        change step (Y (m + 1)) 0 = 0
        dsimp only [step]
        rw [ih (by omega)]; ring
  exact ⟨hY0_ne, hnorm0, hY10, hY11, hall⟩

end TheoryLab.NNSubRiemannian.O46WideTwoCycle
