import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O03EdgeOfStability
import TheoryLab.NNSubRiemannian.E08MuonGeometry

/-!
# O39 (`O-2` | `O03 × E08`):
# High-Dimensional Edge of Stability: Rotating Eigenspaces, Re-Stabilization Islands & Matrix Curvature

Advances `FRAMEWORK.md` **`O-2`** (*"scalar spectral thresholds & 2D self-stabilization; open:
rotating eigenspaces & high-D state-dependent curvature"*), extending `O03` (`quadGDIter`) and
reusing `E08` (`frobNorm`):

1. **Full-Matrix High-D State-Dependent Curvature EoS (`L(x, S) = ½ xᵀ S x`, arbitrary `d ≥ 1`)**:
   - `hasDerivAt_highDimEosLoss_x` & `hasDerivAt_highDimEosLoss_S`: exact partial derivatives
     confirming `highDimEosStep` is genuine gradient descent on `½ xᵀ S x`.
   - `highDim_eos_sym_trace_and_energy_bounds`: symmetry preservation, exact trace drop
     `tr(S_{t+1}) = tr(S_t) - (η/2) ‖x_t‖₂²`, exact non-commuting commutator formula
     `[S_t, S_{t+1}] = -(η/2) [S_t, x_t x_tᵀ]` (eigenspaces genuinely rotate!), exact
     `frobNorm (S_{t+1} - S_t) = (η/2) ‖x_t‖₂²`, and universal PSD oscillation-energy / curvature-drift
     bounds `∑_{t<T} ‖x_t‖₂² ≤ (2/η) tr(S₀)` and `∑_{t<T} ‖S_{t+1} - S_t‖_F ≤ tr(S₀)`.
   - `highDim_eos_rayleigh_and_crossing`: exact norm-change identity
     `‖x'‖₂² - ‖x‖₂² = η (η ‖S x‖₂² - 2 xᵀ S x)`, Cauchy–Schwarz amplification whenever
     `S ⪰ (2/η) I_d`, and unconditional **finite-step crossing**: for ALL `d ≥ 1, η > 0`,
     symmetric `S₀`, and `x₀ ≠ 0`, `∃ N, ∃ v, vᵀ S_N v < (2/η) ‖v‖₂²`.

2. **Rotating-Eigenbasis EoS Threshold Shift, Anisotropy Necessity & Re-Stabilization Islands**:
   - `rotating_gd_corotating_reduction`: exact isometric co-rotating reduction
     `R(t ω)ᵀ x_t = M(ω, η, λ₁, λ₂)^t x₀` with `M = R(-ω) diag(1 - η λ₁, 1 - η λ₂)`.
   - `rotating_eos_quarter_turn_iff`: at `ω = π/2`, `M² = -((1 - η λ₁)(1 - η λ₂)) I₂`, yielding
     the exact trichotomy in `μ = |(1 - η λ₁)(1 - η λ₂)|`: geometric convergence (`μ < 1`),
     lab-frame period-4 norm-preserving oscillation (`μ = 1`), and geometric explosion (`μ > 1`).
   - `rotating_eos_isotropic_invariant`: when `λ₁ = λ₂ = λ`, `‖x_t‖₂² = (1 - η λ)^{2t} ‖x₀‖₂²`
     for ALL `ω` — anisotropy (`λ₁ ≠ λ₂`) is strictly necessary to shift the EoS boundary!
   - `rotating_eos_kappa2_uniform_expansion`: for `κ = 2` (`λ₁ = 2, λ₂ = 1`), quarter-turn rotation
     converges geometrically on ALL `η ∈ (0, 3/2)` (+50% EoS expansion, zero unstable gap), while
     static GD (`ω = 0`) explodes for every `η > 1`.

3. **Arbitrary-`(d, r)` Bilinear Factorization High-D Imbalance Cancellation**:
   - `hasDerivAt_bilinearLoss_a` & `hasDerivAt_bilinearLoss_B`: exact `HasDerivAt` gradients for
     `L(a, B) = ½ ‖B a - y‖₂²`.
   - `bilinear_highd_imbalance_cancellation`: exact `O(η)` cross-term cancellation in ALL `(d, r)`:
     `B'ᵀ B' - a' a'ᵀ = (Bᵀ B - a aᵀ) + η² (‖e‖₂² a aᵀ - (Bᵀ e)(Bᵀ e)ᵀ)`.

4. **Concrete Witness (`o39_highdim_eos_witness`)**:
   - Full-matrix rotating `S₀ = ![![4, 1], ![1, 2]]`: `[S₀, S₁] ≠ 0`, strict trace drop, and
     finite-step crossing below `2/η = 2`;
   - `κ = 2` (`diag(2, 1)`) at `η = 5/4`: static `(3/2)^{2t}` explosion vs. rotating `(3/8)^{2k}`
     contraction;
   - `κ = 10` (`diag(10, 1)`): unstable island at `η = 1/2` (`2^{2k}`), **exact 2-step deadbeat
     `x₂ = 0`** at `η = 1` (5× above static EoS `1/5`), and contraction `(19/40)^{2k}` at `η = 21/20`;
   - Isotropic `diag(2, 2)` invariance across all rotation angles `ω`.
-/

open scoped BigOperators Matrix
open Filter Topology
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.O39

/-! ### Helper Definitions -/

/-- Rank-1 outer product `u ⊗ v`. -/
def outer {m n : Type*} (u : m → ℝ) (v : n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => u i * v j

private lemma dotProduct_self_nn {n : Type*} [Fintype n] (v : n → ℝ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dotProduct_cs {n : Type*} [Fintype n] (u v : n → ℝ) :
    (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) u v
  simpa only [dotProduct, sq] using this

private lemma dotProduct_mulVec_sym {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : Sᵀ = S) (u v : n → ℝ) :
    dotProduct u (S.mulVec v) = dotProduct (S.mulVec u) v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : S i j = S j i := by
    have := congrFun (congrFun hS j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

private lemma frobNorm_smul_outer {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (x : Fin d → ℝ) :
    frobNorm (c • outer x x) = c * dotProduct x x := by
  unfold frobNorm frobInner
  have hsum : Matrix.trace ((c • outer x x)ᵀ * (c • outer x x)) =
      (c * dotProduct x x) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : ∀ j i : Fin d, (c • outer x x) i j * (c • outer x x) i j =
        c ^ 2 * ((x i * x i) * (x j * x j)) :=
      fun j i => by simp [outer, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [dotProduct, ← sq]
    rw [← Finset.mul_sum, ← sq, ← mul_pow]
  rw [hsum, Real.sqrt_sq (mul_nonneg hc (dotProduct_self_nn x))]

/-! ### 1. Full-Matrix High-D State-Dependent Curvature EoS -/

/-- Coupled high-D EoS loss `L(x, S) = ½ xᵀ S x`. -/
noncomputable def highDimEosLoss {d : ℕ} (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x (S.mulVec x)

/-- One coupled discrete GD step on `L(x, S) = ½ xᵀ S x`:
`x' = x - η S x`, `S' = S - (η / 2) x xᵀ`. -/
noncomputable def highDimEosStep {d : ℕ} (η : ℝ) (p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ :=
  (p.1 - η • p.2.mulVec p.1, p.2 - (η / 2) • outer p.1 p.1)

/-- **O39 Theorem 1a (Exact `HasDerivAt` Gradients of `highDimEosLoss`)**:
For symmetric `S`, `∂L/∂x_i = (S x)_i`, and for ANY `S`, `∂L/∂S_{ij} = ½ x_i x_j`. -/
theorem hasDerivAt_highDimEosLoss_x {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : Sᵀ = S) (i : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss (Function.update x i (x i + t)) S)
      (S.mulVec x i) 0 := by
  have heq : (fun t : ℝ => highDimEosLoss (Function.update x i (x i + t)) S) =
      fun t => highDimEosLoss x S + t * S.mulVec x i + (1 / 2 : ℝ) * S i i * t ^ 2 := by
    ext t
    set e : Fin d → ℝ := fun k => if k = i then 1 else 0
    have hupd : Function.update x i (x i + t) = x + t • e := by
      ext k; by_cases hk : k = i
      · subst hk; simp [e]
      · simp [e, hk]
    rw [hupd]
    unfold highDimEosLoss
    have hSe : dotProduct e (S.mulVec x) = S.mulVec x i := by
      simp [dotProduct, e]
    have hxSe : dotProduct x (S.mulVec e) = S.mulVec x i := by
      rw [dotProduct_mulVec_sym hS x e, dotProduct_comm, hSe]
    have heSe : dotProduct e (S.mulVec e) = S i i := by
      simp [dotProduct, Matrix.mulVec, e]
    have hexp : dotProduct (x + t • e) (S.mulVec (x + t • e)) =
        dotProduct x (S.mulVec x) + t * dotProduct x (S.mulVec e) +
        t * dotProduct e (S.mulVec x) + t ^ 2 * dotProduct e (S.mulVec e) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hexp, hSe, hxSe, heSe]; ring
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => highDimEosLoss x S + t * S.mulVec x i) (S.mulVec x i) 0 := by
    have ht : HasDerivAt (fun t : ℝ => t * S.mulVec x i) (1 * S.mulVec x i) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul_const (S.mulVec x i)
    exact ((hasDerivAt_const (0 : ℝ) (highDimEosLoss x S)).add ht).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * S i i * t ^ 2) 0 0 := by
    have ht2 := ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul ((1 / 2 : ℝ) * S i i)
    exact ht2.congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (by ring)

theorem hasDerivAt_highDimEosLoss_S {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss x (S + t • outer (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0)))
      ((1 / 2 : ℝ) * x i * x j) 0 := by
  have heq : (fun t : ℝ => highDimEosLoss x (S + t • outer (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0))) =
      fun t => highDimEosLoss x S + t * ((1 / 2 : ℝ) * x i * x j) := by
    ext t
    unfold highDimEosLoss
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hquad : dotProduct x ((outer (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0)).mulVec x) = x i * x j := by
      simp [dotProduct, Matrix.mulVec, outer]
    rw [hquad]; ring
  rw [heq]
  have ht := (hasDerivAt_id' (0 : ℝ)).mul_const ((1 / 2 : ℝ) * x i * x j)
  exact ((hasDerivAt_const (0 : ℝ) (highDimEosLoss x S)).add ht).congr_deriv (by ring)

/-- **O39 Theorem 1b (Symmetry, Rotating-Eigenspace Commutator, Trace Drop & Universal Energy Bounds)**:
For ALL `d`, ALL `η > 0`, and ANY symmetric `S₀`:
1. `S_t` stays symmetric for all `t : ℕ`;
2. Exact trace drop: `tr(S_{t+1}) = tr(S_t) - (η / 2) ‖x_t‖₂²`;
3. Exact commutator (eigenspace rotation):
   `S_t S_{t+1} - S_{t+1} S_t = -(η / 2) • (S_t (x_t x_tᵀ) - (x_t x_tᵀ) S_t)`;
4. Exact step drift: `frobNorm (S_{t+1} - S_t) = (η / 2) ‖x_t‖₂²`;
5. While `∀ t < T, S_t ⪰ 0`, universal oscillation-energy and total curvature-drift bounds:
   `∑_{t<T} ‖x_t‖₂² ≤ (2 / η) tr(S₀)` and `∑_{t<T} frobNorm (S_{t+1} - S_t) ≤ tr(S₀)`. -/
theorem highDim_eos_sym_trace_and_energy_bounds {d : ℕ} {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ t, (p t).2ᵀ = (p t).2) ∧
    (∀ t, Matrix.trace (p (t + 1)).2 = Matrix.trace (p t).2 - (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ t, (p t).2 * (p (t + 1)).2 - (p (t + 1)).2 * (p t).2 =
      -(η / 2) • ((p t).2 * outer (p t).1 (p t).1 - outer (p t).1 (p t).1 * (p t).2)) ∧
    (∀ t, frobNorm ((p (t + 1)).2 - (p t).2) = (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ T : ℕ, (∀ v : Fin d → ℝ, 0 ≤ dotProduct v ((p T).2.mulVec v)) →
      (∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 ≤ (2 / η) * Matrix.trace S₀) ∧
      (∑ t ∈ Finset.range T, frobNorm ((p (t + 1)).2 - (p t).2) ≤ Matrix.trace S₀)) := by
  intro p
  have hsucc : ∀ t, p (t + 1) = highDimEosStep η (p t) := fun t =>
    Function.iterate_succ_apply' (highDimEosStep η) t (x₀, S₀)
  have hsym : ∀ t, (p t).2ᵀ = (p t).2 := by
    intro t
    induction t with
    | zero => exact hS₀
    | succ t ih =>
        rw [hsucc t]
        dsimp only [highDimEosStep]
        ext i j
        simp [Matrix.transpose_apply, outer]
        have := congrFun (congrFun ih i) j
        simp [Matrix.transpose_apply] at this
        linarith
  have htrace : ∀ t, Matrix.trace (p (t + 1)).2 =
      Matrix.trace (p t).2 - (η / 2) * dotProduct (p t).1 (p t).1 := fun t => by
    rw [hsucc t]; dsimp only [highDimEosStep]
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply, outer,
      Matrix.of_apply, smul_eq_mul, dotProduct, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcomm : ∀ t, (p t).2 * (p (t + 1)).2 - (p (t + 1)).2 * (p t).2 =
      -(η / 2) • ((p t).2 * outer (p t).1 (p t).1 - outer (p t).1 (p t).1 * (p t).2) := fun t => by
    rw [hsucc t]; dsimp only [highDimEosStep]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext i j; simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hfrob : ∀ t, frobNorm ((p (t + 1)).2 - (p t).2) =
      (η / 2) * dotProduct (p t).1 (p t).1 := fun t => by
    rw [hsucc t]; dsimp only [highDimEosStep]
    have hneg : (p t).2 - (η / 2) • outer (p t).1 (p t).1 - (p t).2 =
        -((η / 2) • outer (p t).1 (p t).1) := by abel
    rw [hneg]
    have hfe : frobNorm (-((η / 2) • outer (p t).1 (p t).1)) =
        frobNorm ((η / 2) • outer (p t).1 (p t).1) := by
      unfold frobNorm frobInner; simp
    rw [hfe, frobNorm_smul_outer (η / 2) (by linarith) (p t).1]
  have htele : ∀ T : ℕ, Matrix.trace (p T).2 =
      Matrix.trace S₀ - (η / 2) * ∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 := by
    intro T
    induction T with
    | zero =>
        have hp0 : p 0 = (x₀, S₀) := rfl
        simp [hp0]
    | succ T ih =>
        rw [Finset.sum_range_succ, htrace T, ih]; ring
  refine ⟨hsym, htrace, hcomm, hfrob, fun T hpsd => ?_⟩
  have hteleT := htele T
  have htr_nn : 0 ≤ Matrix.trace (p T).2 := by
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_nonneg fun i _ => ?_
    have hi := hpsd (fun k => if k = i then 1 else 0)
    have hev : dotProduct (fun k => if k = i then 1 else 0)
        ((p T).2.mulVec (fun k => if k = i then 1 else 0)) = (p T).2 i i := by
      simp [dotProduct, Matrix.mulVec]
    linarith
  have hsum_frob : ∑ t ∈ Finset.range T, frobNorm ((p (t + 1)).2 - (p t).2) ≤ Matrix.trace S₀ := by
    simp_rw [hfrob, ← Finset.mul_sum]
    linarith
  have hsum_x : ∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 ≤ (2 / η) * Matrix.trace S₀ := by
    have h1 : (η / 2) * ∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 ≤ Matrix.trace S₀ := by
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / η by positivity)
    have hsimp : (2 / η) * ((η / 2) * ∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1) =
        ∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 := by field_simp [hη.ne']
    linarith
  exact ⟨hsum_x, hsum_frob⟩

/-- **O39 Theorem 1c (Exact Rayleigh Norm-Change & Finite-Step High-D EoS Crossing)**:
For ANY `d ≥ 1`, ANY `η > 0`, ANY symmetric `S₀`, and ANY nonzero `x₀` (`0 < ‖x₀‖₂²`):
1. Exact 1-step norm change: `‖x - η S x‖₂² - ‖x‖₂² = η (η ‖S x‖₂² - 2 xᵀ S x)`;
2. Whenever `S ⪰ (2 / η) I_d`, `‖x‖₂² ≤ ‖x - η S x‖₂²` (via Cauchy–Schwarz, no spectral theorem);
3. **Finite-step crossing**: there exists `N : ℕ` with `∃ v, vᵀ S_N v < (2 / η) ‖v‖₂²` —
   high-D curvature cannot stay uniformly at/above `2 / η` forever! -/
theorem highDim_eos_rayleigh_and_crossing {d : ℕ} (_hd : 0 < d) {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (hx₀ : 0 < dotProduct x₀ x₀)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x) - dotProduct x x =
        η * (η * dotProduct (S.mulVec x) (S.mulVec x) - 2 * dotProduct x (S.mulVec x))) ∧
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      (∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v (S.mulVec v)) →
      dotProduct x x ≤ dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x)) ∧
    (∃ N : ℕ, (∃ v : Fin d → ℝ, dotProduct v ((p N).2.mulVec v) < (2 / η) * dotProduct v v) ∧
      (∀ t : ℕ, (∀ s ≤ t, ∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v ((p s).2.mulVec v)) →
        Matrix.trace (p t).2 ≤ Matrix.trace S₀ - (t : ℝ) * ((η / 2) * dotProduct x₀ x₀))) := by
  intro p
  have hnorm_id : ∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x) - dotProduct x x =
        η * (η * dotProduct (S.mulVec x) (S.mulVec x) - 2 * dotProduct x (S.mulVec x)) := by
    intro x S hS
    have hsym := dotProduct_mulVec_sym hS x x
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hsym]; ring
  have hamp : ∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      (∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v (S.mulVec v)) →
      dotProduct x x ≤ dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x) := by
    intro x S hS hge
    have hid := hnorm_id x S hS
    have hray : (2 / η) * dotProduct x x ≤ dotProduct x (S.mulVec x) := hge x
    have hx_nn : 0 ≤ dotProduct x x := dotProduct_self_nn x
    have hSxx_nn : 0 ≤ dotProduct x (S.mulVec x) :=
      (mul_nonneg (by positivity) hx_nn).trans hray
    have hcs := dotProduct_cs x (S.mulVec x)
    have h2_le : 2 * dotProduct x (S.mulVec x) ≤ η * dotProduct (S.mulVec x) (S.mulVec x) := by
      by_cases h0 : dotProduct x x = 0
      · have hx0 : x = 0 := by
          ext i
          have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp
            h0 i (Finset.mem_univ i)
          exact mul_self_eq_zero.mp this
        subst hx0; simp [Matrix.mulVec_zero]
      · have hpos : 0 < dotProduct x x := lt_of_le_of_ne hx_nn (Ne.symm h0)
        have hmul : (2 / η) * dotProduct x x * dotProduct x (S.mulVec x) ≤
            dotProduct x x * dotProduct (S.mulVec x) (S.mulVec x) :=
          (mul_le_mul_of_nonneg_right hray hSxx_nn).trans (by simpa [sq] using hcs)
        have hcancel : (2 / η) * dotProduct x (S.mulVec x) ≤ dotProduct (S.mulVec x) (S.mulVec x) := by
          nlinarith
        have := mul_le_mul_of_nonneg_left hcancel hη.le
        have hsimp : η * ((2 / η) * dotProduct x (S.mulVec x)) = 2 * dotProduct x (S.mulVec x) := by
          field_simp [hη.ne']
        linarith
    have := mul_nonneg hη.le (sub_nonneg.mpr h2_le)
    linarith
  have hbase := highDim_eos_sym_trace_and_energy_bounds hη x₀ S₀ hS₀
  have hdrop : ∀ t : ℕ,
      (∀ s ≤ t, ∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v ((p s).2.mulVec v)) →
      dotProduct x₀ x₀ ≤ dotProduct (p t).1 (p t).1 ∧
      Matrix.trace (p t).2 ≤ Matrix.trace S₀ - (t : ℝ) * ((η / 2) * dotProduct x₀ x₀) := by
    intro t
    induction t with
    | zero =>
        intro _
        have hp0 : p 0 = (x₀, S₀) := rfl
        simp [hp0]
    | succ t ih =>
        intro hall
        have ⟨hx_ge, htr_le⟩ := ih (fun s hs v => hall s (by omega) v)
        have hstep_x : dotProduct (p t).1 (p t).1 ≤ dotProduct (p (t + 1)).1 (p (t + 1)).1 := by
          have hs : p (t + 1) = highDimEosStep η (p t) :=
            Function.iterate_succ_apply' (highDimEosStep η) t (x₀, S₀)
          rw [hs]; dsimp only [highDimEosStep]
          exact hamp (p t).1 (p t).2 (hbase.1 t) (hall t (by omega))
        have htr_next := hbase.2.1 t
        have hmul := mul_le_mul_of_nonneg_left hx_ge (show 0 ≤ η / 2 by positivity)
        refine ⟨hx_ge.trans hstep_x, ?_⟩
        push_cast; linarith
  refine ⟨hnorm_id, hamp, ?_⟩
  have hex : ∃ N : ℕ, ∃ v : Fin d → ℝ,
      dotProduct v ((p N).2.mulVec v) < (2 / η) * dotProduct v v := by
    by_contra hno
    push_neg at hno
    have htr_lb : ∀ t : ℕ, (2 / η) * (d : ℝ) ≤ Matrix.trace (p t).2 := fun t => by
      unfold Matrix.trace Matrix.diag
      calc (2 / η) * (d : ℝ) = ∑ _i : Fin d, (2 / η) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i : Fin d, (p t).2 i i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hno t (fun k => if k = i then 1 else 0)
            have h1 : dotProduct (fun k => if k = i then (1 : ℝ) else 0)
                (fun k => if k = i then (1 : ℝ) else 0) = 1 := by simp [dotProduct]
            have h2 : dotProduct (fun k => if k = i then (1 : ℝ) else 0)
                ((p t).2.mulVec (fun k => if k = i then (1 : ℝ) else 0)) = (p t).2 i i := by
              simp [dotProduct, Matrix.mulVec]
            rw [h1, mul_one, h2] at hi
            exact hi
    have hstep_pos : 0 < (η / 2) * dotProduct x₀ x₀ := mul_pos (by positivity) hx₀
    obtain ⟨N, hN⟩ := exists_nat_gt ((Matrix.trace S₀ - (2 / η) * (d : ℝ)) /
      ((η / 2) * dotProduct x₀ x₀))
    have hbig : Matrix.trace S₀ - (2 / η) * (d : ℝ) < (N : ℝ) * ((η / 2) * dotProduct x₀ x₀) :=
      (div_lt_iff₀ hstep_pos).mp hN
    have hub := (hdrop N (fun s _ v => hno s v)).2
    linarith [htr_lb N]
  obtain ⟨N, hN⟩ := hex
  exact ⟨N, hN, fun t ht => (hdrop t ht).2⟩

/-! ### 2. Rotating-Eigenbasis EoS Threshold Shift & Re-Stabilization Islands -/

/-- Planar 2D rotation matrix `R(θ)`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

lemma rot2_transpose (θ : ℝ) : (rot2 θ)ᵀ = rot2 (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.transpose_apply, Real.cos_neg, Real.sin_neg]

lemma rot2_mul (a b : ℝ) : rot2 a * rot2 b = rot2 (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot2_zero : rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]

lemma rot2_orth_dot (θ : ℝ) (v : Fin 2 → ℝ) :
    dotProduct ((rot2 θ).mulVec v) ((rot2 θ).mulVec v) = dotProduct v v := by
  simp only [rot2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hpyth := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Explicit `2 × 2` diagonal matrix `diag(a, b)` with fixed `Matrix (Fin 2) (Fin 2) ℝ` type. -/
def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![a, 0], ![0, b]]

/-- Rotating anisotropic curvature `H(t) = R(t ω) diag(λ₁, λ₂) R(t ω)ᵀ`. -/
noncomputable def rotHess (ω lam₁ lam₂ : ℝ) (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rot2 ((t : ℝ) * ω) * diag2 lam₁ lam₂ * (rot2 ((t : ℝ) * ω))ᵀ

/-- GD trajectory `x_{t+1} = (I - η H(t)) x_t` under rotating curvature `rotHess`. -/
noncomputable def rotGDIter (ω η lam₁ lam₂ : ℝ) (x₀ : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => x₀
  | t + 1 => ((1 : Matrix (Fin 2) (Fin 2) ℝ) - η • rotHess ω lam₁ lam₂ t).mulVec
      (rotGDIter ω η lam₁ lam₂ x₀ t)

/-- Co-rotating monodromy matrix `M(ω, η, λ₁, λ₂) = R(-ω) diag(1 - η λ₁, 1 - η λ₂)`. -/
noncomputable def monoMat (ω η lam₁ lam₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rot2 (-ω) * diag2 (1 - η * lam₁) (1 - η * lam₂)

/-- **O39 Theorem 2a (Exact Isometric Co-Rotating Reduction)**:
In the co-rotating frame `y_t = R(t ω)ᵀ x_t`, time-varying rotating-eigenbasis GD reduces
identically to the autonomous iteration `y_t = M(ω, η, λ₁, λ₂)^t x₀` with exact norm isometry
`‖x_t‖₂² = ‖M^t x₀‖₂²` for ALL `ω, η, lam₁, lam₂, x₀, t`. -/
theorem rotating_gd_corotating_reduction (ω η lam₁ lam₂ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    let x := rotGDIter ω η lam₁ lam₂ x₀
    let M := monoMat ω η lam₁ lam₂
    (rot2 ((t : ℝ) * ω))ᵀ.mulVec (x t) = (M ^ t).mulVec x₀ ∧
    dotProduct (x t) (x t) = dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀) := by
  intro x M
  have hco : (rot2 ((t : ℝ) * ω))ᵀ.mulVec (x t) = (M ^ t).mulVec x₀ := by
    induction t with
    | zero =>
        simp [x, rotGDIter, rot2_zero]
    | succ t ih =>
        have hstep_mat : (rot2 (((t + 1 : ℕ) : ℝ) * ω))ᵀ *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) - η • rotHess ω lam₁ lam₂ t) =
            M * (rot2 ((t : ℝ) * ω))ᵀ := by
          unfold rotHess M monoMat
          rw [rot2_transpose, rot2_transpose]
          have h1 : rot2 (-(((t + 1 : ℕ) : ℝ) * ω)) = rot2 (-ω) * rot2 (-((t : ℝ) * ω)) := by
            rw [rot2_mul]; congr 1; push_cast; ring
          have hcancel : rot2 (-((t : ℝ) * ω)) * rot2 ((t : ℝ) * ω) = 1 := by
            rw [rot2_mul, neg_add_cancel, rot2_zero]
          have hD : (1 : Matrix (Fin 2) (Fin 2) ℝ) - η • diag2 lam₁ lam₂ =
              diag2 (1 - η * lam₁) (1 - η * lam₂) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
          rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
          calc rot2 (-ω) * rot2 (-((t : ℝ) * ω)) -
                η • (rot2 (-ω) * rot2 (-((t : ℝ) * ω)) *
                  (rot2 ((t : ℝ) * ω) * diag2 lam₁ lam₂ * rot2 (-((t : ℝ) * ω))))
              = rot2 (-ω) * rot2 (-((t : ℝ) * ω)) -
                η • (rot2 (-ω) * ((rot2 (-((t : ℝ) * ω)) * rot2 ((t : ℝ) * ω)) *
                  diag2 lam₁ lam₂) * rot2 (-((t : ℝ) * ω))) := by
                  simp only [Matrix.mul_assoc]
            _ = rot2 (-ω) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * rot2 (-((t : ℝ) * ω)) -
                rot2 (-ω) * (η • diag2 lam₁ lam₂) * rot2 (-((t : ℝ) * ω)) := by
                  rw [hcancel, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
            _ = rot2 (-ω) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - η • diag2 lam₁ lam₂) *
                  rot2 (-((t : ℝ) * ω)) := by
                  rw [Matrix.mul_sub, Matrix.sub_mul]
            _ = rot2 (-ω) * diag2 (1 - η * lam₁) (1 - η * lam₂) * rot2 (-((t : ℝ) * ω)) := by
                  rw [hD]
        change (rot2 (((t + 1 : ℕ) : ℝ) * ω))ᵀ.mulVec
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) - η • rotHess ω lam₁ lam₂ t).mulVec (x t)) = _
        rw [Matrix.mulVec_mulVec, hstep_mat, ← Matrix.mulVec_mulVec, ih,
          Matrix.mulVec_mulVec, ← pow_succ']
  refine ⟨hco, ?_⟩
  rw [← hco, rot2_transpose, rot2_orth_dot]

/-- **O39 Theorem 2b (Exact Quarter-Turn `ω = π/2` EoS Trichotomy & Period-4 Law)**:
At `ω = π/2`, `M² = -((1 - η λ₁)(1 - η λ₂)) • I₂`. Letting `μ = |(1 - η λ₁)(1 - η λ₂)|`:
1. Exact norm law for all `k`: `‖x_{2k}‖₂² = μ^{2k} ‖x₀‖₂²`;
2. `μ < 1`: geometric convergence `‖x_t‖₂² → 0` for all `x₀`;
3. `μ = 1`: exact norm preservation `‖x_{2k}‖₂² = ‖x₀‖₂²` and lab-frame period 4 `x_{4k} = x₀`;
4. `μ > 1`: geometric explosion `‖x_{2k}‖₂² = μ^{2k} ‖x₀‖₂² → +∞` for all `x₀ ≠ 0`. -/
theorem rotating_eos_quarter_turn_iff (η lam₁ lam₂ : ℝ) :
    let M := monoMat (Real.pi / 2) η lam₁ lam₂
    let μ := |(1 - η * lam₁) * (1 - η * lam₂)|
    let x := fun x₀ => rotGDIter (Real.pi / 2) η lam₁ lam₂ x₀
    M ^ 2 = -((1 - η * lam₁) * (1 - η * lam₂)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = μ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (μ < 1 → ∀ x₀, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ∧
    (μ = 1 → ∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = dotProduct x₀ x₀ ∧
      x x₀ (4 * k) = x₀) ∧
    (1 < μ → ∀ x₀, 0 < dotProduct x₀ x₀ →
      Tendsto (fun k => dotProduct (x x₀ (2 * k)) (x x₀ (2 * k))) atTop atTop) := by
  intro M μ x
  have hM_eq : M = ![![0, 1 - η * lam₂], ![-(1 - η * lam₁), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, monoMat, diag2, rot2, Matrix.mul_apply, Fin.sum_univ_two,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hM2 : M ^ 2 = -((1 - η * lam₁) * (1 - η * lam₂)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sq, hM_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hM2k : ∀ k : ℕ, M ^ (2 * k) =
      (-((1 - η * lam₁) * (1 - η * lam₂))) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro k
    rw [pow_mul, hM2, smul_pow, one_pow]
  have heven : ∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) =
      μ ^ (2 * k) * dotProduct x₀ x₀ := by
    intro x₀ k
    rw [(rotating_gd_corotating_reduction (Real.pi / 2) η lam₁ lam₂ x₀ (2 * k)).2,
      hM2k k, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    have hpow : (-((1 - η * lam₁) * (1 - η * lam₂))) ^ k *
        (-((1 - η * lam₁) * (1 - η * lam₂))) ^ k = μ ^ (2 * k) := by
      dsimp only [μ]
      rw [← mul_pow, show (-((1 - η * lam₁) * (1 - η * lam₂))) *
          (-((1 - η * lam₁) * (1 - η * lam₂))) =
          |(1 - η * lam₁) * (1 - η * lam₂)| ^ 2 by rw [sq_abs]; ring, ← pow_mul]
    rw [← mul_assoc, hpow]
  refine ⟨hM2, heven, ?_, ?_, ?_⟩
  · intro hμ x₀
    set C : ℝ := max ((1 - η * lam₁) ^ 2) ((1 - η * lam₂) ^ 2)
    have hC_ge1 : 1 ≤ max C 1 := le_max_right C 1
    have hM_bound : ∀ v : Fin 2 → ℝ, dotProduct (M.mulVec v) (M.mulVec v) ≤ C * dotProduct v v := by
      intro v
      have h1 : dotProduct (M.mulVec v) (M.mulVec v) =
          (1 - η * lam₁) ^ 2 * v 0 ^ 2 + (1 - η * lam₂) ^ 2 * v 1 ^ 2 := by
        rw [hM_eq]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      have hv : dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_two]; ring
      rw [h1, hv]
      have hc1 : (1 - η * lam₁) ^ 2 ≤ C := le_max_left _ _
      have hc2 : (1 - η * lam₂) ^ 2 ≤ C := le_max_right _ _
      have h0 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg (v 0))
      have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (v 1))
      linarith
    have hbound : ∀ t : ℕ, dotProduct (x x₀ t) (x x₀ t) ≤
        max C 1 * dotProduct x₀ x₀ * μ ^ (t - 1) := by
      intro t
      by_cases hte : Even t
      · obtain ⟨k, rfl⟩ := hte
        have heq := heven x₀ k
        rw [show k + k = 2 * k by omega, heq]
        have hpow_le : μ ^ (2 * k) ≤ μ ^ (2 * k - 1) := by
          cases k with
          | zero => simp
          | succ k =>
              have h1 : 2 * (k + 1) = (2 * (k + 1) - 1) + 1 := by omega
              rw [h1, pow_succ]
              have hnn : 0 ≤ μ ^ (2 * (k + 1) - 1) := pow_nonneg (abs_nonneg _) _
              calc μ ^ (2 * (k + 1) - 1) * μ ≤ μ ^ (2 * (k + 1) - 1) * 1 :=
                    mul_le_mul_of_nonneg_left hμ.le hnn
                _ = μ ^ (2 * (k + 1) - 1) := mul_one _
        have hx0_nn : 0 ≤ dotProduct x₀ x₀ := dotProduct_self_nn x₀
        calc μ ^ (2 * k) * dotProduct x₀ x₀
            ≤ μ ^ (2 * k - 1) * dotProduct x₀ x₀ := mul_le_mul_of_nonneg_right hpow_le hx0_nn
          _ = 1 * dotProduct x₀ x₀ * μ ^ (2 * k - 1) := by ring
          _ ≤ max C 1 * dotProduct x₀ x₀ * μ ^ (2 * k - 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hC_ge1 hx0_nn) (pow_nonneg (abs_nonneg _) _)
      · have hodd : ∃ k, t = 2 * k + 1 := ⟨t / 2, by
          have : t % 2 = 1 := by
            by_contra h
            have : t % 2 = 0 := by omega
            exact hte ⟨t / 2, by omega⟩
          omega⟩
        obtain ⟨k, rfl⟩ := hodd
        rw [(rotating_gd_corotating_reduction (Real.pi / 2) η lam₁ lam₂ x₀ (2 * k + 1)).2,
          pow_succ', ← Matrix.mulVec_mulVec]
        have h1 := hM_bound ((M ^ (2 * k)).mulVec x₀)
        have h2 : dotProduct ((M ^ (2 * k)).mulVec x₀) ((M ^ (2 * k)).mulVec x₀) =
            μ ^ (2 * k) * dotProduct x₀ x₀ :=
          ((rotating_gd_corotating_reduction (Real.pi / 2) η lam₁ lam₂ x₀ (2 * k)).2).symm.trans
            (heven x₀ k)
        rw [h2] at h1
        have hC_le : C ≤ max C 1 := le_max_left C 1
        have hnn : 0 ≤ μ ^ (2 * k) * dotProduct x₀ x₀ :=
          mul_nonneg (pow_nonneg (abs_nonneg _) _) (dotProduct_self_nn x₀)
        rw [show 2 * k + 1 - 1 = 2 * k by omega]
        calc dotProduct (M.mulVec ((M ^ (2 * k)).mulVec x₀)) (M.mulVec ((M ^ (2 * k)).mulVec x₀))
            ≤ C * (μ ^ (2 * k) * dotProduct x₀ x₀) := h1
          _ ≤ max C 1 * (μ ^ (2 * k) * dotProduct x₀ x₀) := mul_le_mul_of_nonneg_right hC_le hnn
          _ = max C 1 * dotProduct x₀ x₀ * μ ^ (2 * k) := by ring
    have htend_rhs : Tendsto (fun t : ℕ => max C 1 * dotProduct x₀ x₀ * μ ^ (t - 1))
        atTop (𝓝 0) := by
      have hp : Tendsto (fun t : ℕ => μ ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hμ
      have hshift : Tendsto (fun t : ℕ => μ ^ (t - 1)) atTop (𝓝 0) :=
        hp.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b + 1, by omega⟩))
      simpa using hshift.const_mul (max C 1 * dotProduct x₀ x₀)
    exact squeeze_zero (fun t => dotProduct_self_nn _) hbound htend_rhs
  · intro hμ x₀ k
    refine ⟨by rw [heven x₀ k, hμ, one_pow, one_mul], ?_⟩
    have hred := (rotating_gd_corotating_reduction (Real.pi / 2) η lam₁ lam₂ x₀ (4 * k)).1
    have hM4k : M ^ (4 * k) = 1 := by
      rw [show 4 * k = 2 * (2 * k) by omega, hM2k (2 * k), pow_mul]
      have hsq1 : (-((1 - η * lam₁) * (1 - η * lam₂))) ^ 2 = 1 := by
        rw [neg_sq, ← sq_abs]; dsimp only [μ] at hμ; rw [hμ]; norm_num
      rw [hsq1, one_pow, one_smul]
    have hrot : rot2 (((4 * k : ℕ) : ℝ) * (Real.pi / 2)) = 1 := by
      clear hred hM4k
      induction k with
      | zero => simpa using rot2_zero
      | succ k ih =>
          have heq : ((4 * (k + 1) : ℕ) : ℝ) * (Real.pi / 2) =
              ((4 * k : ℕ) : ℝ) * (Real.pi / 2) + 2 * Real.pi := by push_cast; ring
          rw [heq, ← rot2_mul, ih, Matrix.one_mul]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [rot2, Real.cos_two_pi, Real.sin_two_pi]
    rw [hrot, Matrix.transpose_one, Matrix.one_mulVec, hM4k, Matrix.one_mulVec] at hred
    exact hred
  · intro hμ x₀ hx₀
    have hfun : (fun k => dotProduct (x x₀ (2 * k)) (x x₀ (2 * k))) =
        fun k => (μ ^ 2) ^ k * dotProduct x₀ x₀ := by
      ext k; rw [heven x₀ k, pow_mul]
    rw [hfun]
    have hμ2 : 1 < μ ^ 2 := by nlinarith
    exact (tendsto_pow_atTop_atTop_of_one_lt hμ2).atTop_mul_const hx₀

/-- **O39 Theorem 2c (Anisotropy Necessity: Isotropic Curvature Is Rotation-Invariant)**:
When `λ₁ = λ₂ = λ`, rotating the eigenbasis at ANY angle `ω` has zero effect on GD norms:
`‖x_t‖₂² = (1 - η λ)^{2t} ‖x₀‖₂²` for ALL `ω, η, lam, x₀, t`. -/
theorem rotating_eos_isotropic_invariant (ω η lam : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    dotProduct (rotGDIter ω η lam lam x₀ t) (rotGDIter ω η lam lam x₀ t) =
      (1 - η * lam) ^ (2 * t) * dotProduct x₀ x₀ := by
  rw [(rotating_gd_corotating_reduction ω η lam lam x₀ t).2]
  have hM : monoMat ω η lam lam = (1 - η * lam) • rot2 (-ω) := by
    unfold monoMat
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot2, diag2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg] <;> ring
  have hpow : ∀ n : ℕ, (monoMat ω η lam lam ^ n) = (1 - η * lam) ^ n • rot2 (-((n : ℝ) * ω)) := by
    intro n; induction n with
    | zero => simp [rot2_zero]
    | succ n ih =>
        rw [pow_succ', ih, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, rot2_mul, ← pow_succ']
        congr 2; push_cast; ring
  rw [hpow t, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, rot2_orth_dot]
  rw [← mul_assoc, ← pow_add, show t + t = 2 * t by omega]

/-- **O39 Theorem 2d (`κ = 2` Uniform +50% EoS Expansion With Zero Unstable Gap)**:
For `λ₁ = 2, λ₂ = 1`:
- Static GD (`ω = 0`) explodes geometrically for every `η > 1` (`η λ₁ > 2`);
- Quarter-turn rotating GD (`ω = π/2`) converges geometrically for ALL `η ∈ (0, 3/2)`! -/
theorem rotating_eos_kappa2_uniform_expansion {η : ℝ} (hη0 : 0 < η) (hη_lt : η < 3 / 2) :
    |(1 - η * 2) * (1 - η * 1)| < 1 ∧
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t =>
      dotProduct (rotGDIter (Real.pi / 2) η 2 1 x₀ t) (rotGDIter (Real.pi / 2) η 2 1 x₀ t))
      atTop (𝓝 0)) ∧
    (1 < η → Tendsto (fun t => |quadGDIter η 2 1 t|) atTop atTop) := by
  have hμ : |(1 - η * 2) * (1 - η * 1)| < 1 := by
    rw [abs_lt]
    constructor
    · nlinarith [sq_nonneg (η - 3 / 4)]
    · nlinarith
  refine ⟨hμ, (rotating_eos_quarter_turn_iff η 2 1).2.2.1 hμ, fun hη1 => ?_⟩
  exact (gd_quadratic_stability_trichotomy (η := η) (lam := 2) (x₀ := 1) hη0 (by norm_num)).2.2
    (by linarith) (by norm_num)

/-! ### 3. Arbitrary-`(d, r)` Bilinear Factorization High-D Imbalance Cancellation -/

/-- Bilinear factorization loss `L(a, B) = ½ ‖B a - y‖₂²` (`a ∈ ℝ^r`, `B ∈ ℝ^{d×r}`). -/
noncomputable def bilinearLoss {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (B.mulVec a - y) (B.mulVec a - y)

/-- **O39 Theorem 3a (Exact `HasDerivAt` Gradients of `bilinearLoss`)**. -/
theorem hasDerivAt_bilinearLoss_a {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y (Function.update a j (a j + t)) B)
      (Bᵀ.mulVec (B.mulVec a - y) j) 0 := by
  set e := B.mulVec a - y
  set ej : Fin r → ℝ := fun k => if k = j then 1 else 0
  have heq : (fun t : ℝ => bilinearLoss y (Function.update a j (a j + t)) B) =
      fun t => bilinearLoss y a B + t * dotProduct e (B.mulVec ej) +
        (1 / 2 : ℝ) * dotProduct (B.mulVec ej) (B.mulVec ej) * t ^ 2 := by
    ext t
    have hupd : Function.update a j (a j + t) = a + t • ej := by
      ext k; by_cases hk : k = j
      · subst hk; simp [ej]
      · simp [ej, hk]
    rw [hupd]; unfold bilinearLoss
    have hsub : B.mulVec (a + t • ej) - y = e + t • B.mulVec ej := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]; dsimp only [e]; abel
    rw [hsub]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (B.mulVec ej) e]; ring
  rw [heq]
  have hgrad : dotProduct e (B.mulVec ej) = Bᵀ.mulVec e j := by
    simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, ej, mul_comm]
  have h1 : HasDerivAt (fun t : ℝ => bilinearLoss y a B + t * dotProduct e (B.mulVec ej))
      (dotProduct e (B.mulVec ej)) 0 := by
    have ht := (hasDerivAt_id' (0 : ℝ)).mul_const (dotProduct e (B.mulVec ej))
    exact ((hasDerivAt_const (0 : ℝ) (bilinearLoss y a B)).add ht).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * dotProduct (B.mulVec ej) (B.mulVec ej) * t ^ 2)
      0 0 :=
    (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul
      ((1 / 2 : ℝ) * dotProduct (B.mulVec ej) (B.mulVec ej))).congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (by rw [hgrad, add_zero])

theorem hasDerivAt_bilinearLoss_B {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y a
        (B + t • outer (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)))
      ((B.mulVec a - y) i * a j) 0 := by
  set e := B.mulVec a - y
  set Eij : Matrix (Fin d) (Fin r) ℝ :=
    outer (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
  have heq : (fun t : ℝ => bilinearLoss y a (B + t • Eij)) =
      fun t => bilinearLoss y a B + t * dotProduct e (Eij.mulVec a) +
        (1 / 2 : ℝ) * dotProduct (Eij.mulVec a) (Eij.mulVec a) * t ^ 2 := by
    ext t; unfold bilinearLoss
    have hsub : (B + t • Eij).mulVec a - y = e + t • Eij.mulVec a := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec]; dsimp only [e]; abel
    rw [hsub]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (Eij.mulVec a) e]; ring
  rw [heq]
  have hgrad : dotProduct e (Eij.mulVec a) = e i * a j := by
    simp [dotProduct, Matrix.mulVec, Eij, outer]
  have h1 : HasDerivAt (fun t : ℝ => bilinearLoss y a B + t * dotProduct e (Eij.mulVec a))
      (dotProduct e (Eij.mulVec a)) 0 := by
    have ht := (hasDerivAt_id' (0 : ℝ)).mul_const (dotProduct e (Eij.mulVec a))
    exact ((hasDerivAt_const (0 : ℝ) (bilinearLoss y a B)).add ht).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * dotProduct (Eij.mulVec a) (Eij.mulVec a) * t ^ 2)
      0 0 :=
    (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul
      ((1 / 2 : ℝ) * dotProduct (Eij.mulVec a) (Eij.mulVec a))).congr_deriv (by simp)
  exact (h1.add h2).congr_deriv (by rw [hgrad, add_zero])

/-- **O39 Theorem 3b (Exact Arbitrary-`(d, r)` High-D Bilinear Imbalance Cancellation)**:
Along discrete GD `a' = a - η Bᵀ e`, `B' = B - η (e ⊗ a)` (`e = B a - y`), all `O(η)` cross terms
cancel identically in the matrix imbalance `Bᵀ B - a ⊗ a`, leaving pure `O(η²)` drift! -/
theorem bilinear_highd_imbalance_cancellation {d r : ℕ} (η : ℝ) (y : Fin d → ℝ)
    (a : Fin r → ℝ) (B : Matrix (Fin d) (Fin r) ℝ) :
    let e := B.mulVec a - y
    let g := Bᵀ.mulVec e
    let a' := a - η • g
    let B' := B - η • outer e a
    B'ᵀ * B' - outer a' a' =
      (Bᵀ * B - outer a a) + η ^ 2 • (dotProduct e e • outer a a - outer g g) := by
  intro e g a' B'
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, outer, Matrix.of_apply, smul_eq_mul, a', B', Pi.sub_apply,
    Pi.smul_apply, dotProduct]
  have hB : ∑ k : Fin d, (B k i - η * (e k * a i)) * (B k j - η * (e k * a j)) =
      (∑ k : Fin d, B k i * B k j) - η * (a j * ∑ k : Fin d, B k i * e k) -
      η * (a i * ∑ k : Fin d, B k j * e k) + η ^ 2 * ((∑ k : Fin d, e k * e k) * (a i * a j)) := by
    have h : ∀ k : Fin d, (B k i - η * (e k * a i)) * (B k j - η * (e k * a j)) =
        B k i * B k j - η * a j * (B k i * e k) - η * a i * (B k j * e k) +
          η ^ 2 * (a i * a j) * (e k * e k) := fun k => by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hg_i : g i = ∑ k : Fin d, B k i * e k := by
    simp [g, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hg_j : g j = ∑ k : Fin d, B k j * e k := by
    simp [g, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hB, ← hg_i, ← hg_j]; ring

/-! ### 4. Concrete Quantitative Witness -/

/-- **O39 Witness (Full-Matrix Rotating EoS, `κ = 2` +50% Boost, `κ = 10` Re-Stabilization Island
& Isotropic Invariance)**. -/
theorem o39_highdim_eos_witness :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 1], ![1, 2]]
    let p := fun t => (highDimEosStep 1)^[t] (![1, 0], S₀)
    (S₀ * (p 1).2 - (p 1).2 * S₀ ≠ 0 ∧
      Matrix.trace (p 1).2 = 11 / 2 ∧
      ∃ N : ℕ, ∃ v : Fin 2 → ℝ, dotProduct v ((p N).2.mulVec v) < 2 * dotProduct v v) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2) = (3 / 8 : ℝ) ^ 2 ∧
      Tendsto (fun t => dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)) atTop (𝓝 0) ∧
      Tendsto (fun t => |quadGDIter (5 / 4) 2 1 t|) atTop atTop) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2) = 4 ∧
      (∀ x₀ : Fin 2 → ℝ, rotGDIter (Real.pi / 2) 1 10 1 x₀ 2 = 0) ∧
      dotProduct (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2) = (19 / 40 : ℝ) ^ 2) ∧
    (∀ ω η : ℝ, ∀ t : ℕ,
      dotProduct (rotGDIter ω η 2 2 ![1, 0] t) (rotGDIter ω η 2 2 ![1, 0] t) =
        (1 - 2 * η) ^ (2 * t)) := by
  intro S₀ p
  have hS₀_sym : S₀ᵀ = S₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₀, Matrix.transpose_apply]
  have hx0 : 0 < dotProduct (![1, 0] : Fin 2 → ℝ) ![1, 0] := by
    simp [dotProduct, Fin.sum_univ_two]
  have hbase := highDim_eos_sym_trace_and_energy_bounds (d := 2) (η := 1) (by norm_num)
    ![1, 0] S₀ hS₀_sym
  have hcross := (highDim_eos_rayleigh_and_crossing (d := 2) (by norm_num) (η := 1) (by norm_num)
    ![1, 0] hx0 S₀ hS₀_sym).2.2
  have hk2 := rotating_eos_kappa2_uniform_expansion (η := 5 / 4) (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hk2.2.1 ![1, 0], hk2.2.2 (by norm_num)⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have hc := hbase.2.2.1 0
    simp only [Function.iterate_zero, id_eq, zero_add] at hc
    change S₀ * (p 1).2 - (p 1).2 * S₀ = -(1 / 2 : ℝ) • (S₀ * outer ![1, 0] ![1, 0] -
      outer ![1, 0] ![1, 0] * S₀) at hc
    rw [hc] at h01
    simp [S₀, outer, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have ht := hbase.2.1 0
    simp only [Function.iterate_zero, id_eq, zero_add] at ht
    change Matrix.trace (p 1).2 = Matrix.trace S₀ - (1 / 2 : ℝ) * dotProduct ![1, 0] ![1, 0] at ht
    simp [S₀, Matrix.trace, Matrix.diag, dotProduct, Fin.sum_univ_two] at ht ⊢
    linarith
  · obtain ⟨N, hN, _⟩ := hcross
    exact ⟨N, by simpa [p] using hN⟩
  · have h := (rotating_eos_quarter_turn_iff (5 / 4) 2 1).2.1 ![1, 0] 1
    norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
    exact h
  · have h := (rotating_eos_quarter_turn_iff (1 / 2) 10 1).2.1 ![1, 0] 1
    norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
    exact h
  · intro x₀
    have h := (rotating_eos_quarter_turn_iff 1 10 1).2.1 x₀ 1
    have h0 : dotProduct (rotGDIter (Real.pi / 2) 1 10 1 x₀ 2)
        (rotGDIter (Real.pi / 2) 1 10 1 x₀ 2) = 0 := by
      norm_num at h ⊢; exact h
    ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_self_nonneg (rotGDIter (Real.pi / 2) 1 10 1 x₀ 2 j)).mp h0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp this
  · have h := (rotating_eos_quarter_turn_iff (21 / 20) 10 1).2.1 ![1, 0] 1
    norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
    exact h
  · intro ω η t
    have h := rotating_eos_isotropic_invariant ω η 2 ![1, 0] t
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, mul_one] at h ⊢
    rw [mul_comm (2 : ℝ) η]
    exact h

end TheoryLab.NNSubRiemannian.O39
