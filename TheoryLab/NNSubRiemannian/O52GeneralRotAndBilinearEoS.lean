import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O43RotatingAndBilinearEoS

/-!
# O52 (`O-2` | `O03 × O39 × O43`):
# General Non-Cyclic `O(d)` Rotating-Eigenspace EoS Bounds,
# Unconditional `z > 0` Super-EoS Self-Stabilization (`u = η S - 2 - 2 η² z r`),
# and Exact Closed-Form Super-EoS Balanced Period-2 Cycle (`1 < η z < √5 - 1`)

Closes both remaining open gaps listed under `FRAMEWORK.md` **`O-2`** (*"open: general non-cyclic
arbitrary-`ω` `d`-D rotating curvature & unconditional `z > 0` near-EoS basin"*), directly
reusing `O43EoS` (`rotating_eos_general_angle_iff`, `bilinearVec_exact_macro_step`,
`bilinearVecIter`, `bilinearRes`, `bilinearSharp`, `bilinearImb`, `bilinearAlpha`, `bilinearBeta`):

1. **General Non-Cyclic `O(d)` Rotating-Eigenspace EoS (`genMonoMat η lam R = diag(1 - η λ) * R`)**:
   - `general_rot_eos_sufficient_of_max_lt_one`: For ANY `d`, ANY orthogonal `Rᵀ R = I_d`, if
     `∀ i, |1 - η λ_i| ≤ ρ < 1`, then `‖M^k x₀‖₂² ≤ ρ^{2k} ‖x₀‖₂² → 0` globally.
   - `general_rot_eos_geom_mean_necessary`: For ANY `d ≥ 1`, ANY `Rᵀ R = I_d` (no cyclic assumption!),
     `∏_i |1 - η λ_i| < 1` is **universally necessary** for global convergence; and if
     `∏_i |1 - η λ_i| > 1`, the entrywise supremum `max_{i,j} |(M^k)_{ij}|` diverges unboundedly
     (proved directly from `det(M^k) = (det M)^k` and the Leibniz determinant bound — zero Hadamard
     boilerplate!).
   - `frob_pow_lt_one_implies_tendsto_zero`: For ANY `d, m ≥ 1` and ANY real matrix `M`,
     `‖M^m‖_F² < 1` implies global exponential convergence `‖M^k x₀‖₂² → 0` for all `x₀`.
   - `blockDiag_rot_eos_iff`: For arbitrary `m : ℕ` (`d = 2m`), arbitrary angles `ω : Fin m → ℝ`,
     and arbitrary mode curvatures `lam1, lam2 : Fin m → ℝ`, exact Jury stability `iff` via `O43`.
   - `noncyclic_so3_super_eos_witness`: Dense zero-free rational `R₃ ∈ SO(3)` (`det = 1`),
     strictly positive Hessian `λ = (5/2, 3/4, 3/4), η = 1` (`λ₀ = 5/2 > 2/η = 2`),
     `‖M²‖_F² = 4705 / 5760` (exact rational `< 1`!) proving global convergence above static EoS!
   - `noncyclic_geom_mean_not_sufficient_witness`: `R = rot₁₂(π/2) ∈ SO(3)`, same `λ = (5/2, 3/4, 3/4)`
     has `∏ |1 - η λ_i| = 3/32 < 1` yet `M^k e₀ = (-3/2)^k e₀` diverges exponentially (refuting
     generalization of `O43`'s cyclic `iff` to arbitrary non-cyclic `SO(d)`).

2. **Exact Shifted-EoS Identity & Unconditional `z > 0` Super-EoS Self-Stabilization (`d ≥ 1`)**:
   - Define `bilinearEoSU η z a b := η * S - 2 - 2 * η² * z * r`.
   - `bilinearVec_eos_u_exact_step`: Exact algebraic identities for ALL `d, η, z, a, b`:
     * `u' = (1 + 2 η² z r + η² r²) u - 2 (1 - η² z²) η² r²`
     * `r' = -r * (1 + u + η² z r - η² r²)`
     * `1 + 2 η² z r + η² r² = (η r + η z)² + (1 - η² z²)`.
   - `bilinear_nonzero_target_u_nonpos_invariant`: For ALL `0 ≤ η z < 1`, `{u ≤ 0}` is globally
     forward-invariant (even starting strictly above static EoS at `η S₀ = 2 + 2 η² z r₀ > 2`!).
   - `bilinear_nonzero_target_unconditional_eos_self_stab`: **100% UNCONDITIONAL** (zero trajectory
     assumptions, zero `P_∞ > 0` assumption!) for ALL `d ≥ 1, η > 0, 0 < η z ≤ 1/2`, and ANY
     `(a₀, b₀)` with `|r₀| ≤ z`, `u₀ ≤ 0` (permitting `η S₀` up to `5/2 > 2`!), and `S₀ ≥ z`:
     proves permanent invariance (`u_t ≤ 0, |r_t| ≤ z, S_t ≥ z, P_{t+1} ≤ P_t, |C_{t+1}| ≤ |C_t|`),
     `1`-or-`2`-step strict contraction `|r_{next}| ≤ (1 - η² r_t²) |r_t|`, global convergence
     `r_t → 0`, `L_t → 0`, `P_t ↓ P_∞ ≥ 0`, and **`S_t → 2√(P_∞ + z²) ≤ 2 / η`**!

3. **Super-EoS Target (`η z > 1`): Impossibility of Nonzero Convergence & Exact Period-2 Cycle**:
   - `bilinear_super_eos_no_nonzero_conv`: For ALL `d ≥ 1, η > 0, z > 0` with `η z > 1`, NO trajectory
     can converge to `r_t → 0` while remaining nonzero eventually (`∀ t ≥ T₀, r_t ≠ 0`).
   - `bilinear_super_eos_exact_period2_cycle`: For ALL `d ≥ 1, η > 0, z > 0` with `η z > 1`, the
     exact roots `u₁, u₂` of `t² - (η z + 1) t + 1 = 0` give a **closed-form balanced (`a = b`)
     period-2 EoS cycle** on `bilinearVecIter` with exact 2-step radial Jacobian eigenvalue
     **`9 - 2 (η z + 1)²`** (`∈ (-1, 1) ↔ 1 < η z < √5 - 1`) and strict transverse contraction
     **`(1 - (u₁ - η z)²)² (1 - (u₂ - η z)²)² < 1`**!

4. **Concrete Witness (`o52_general_rot_and_bilinear_eos_witness`)**:
   - Dense non-cyclic `SO(3)` super-EoS convergence (`λ = (5/2, 3/4, 3/4), η = 1`) vs. `rot₁₂(π/2)`
     divergence at `∏ |d_i| = 3/32 < 1`;
   - Pure-rational unbalanced `d = 2, η = 1, z = 1/2, a₀ = (1, 1), b₀ = (1/2, 1/2)`: starts strictly
     above EoS (`S₀ = 5/2 > 2`, `C₀ = 3/2 ≠ 0`, `u₀ = 0`) and unconditionally self-stabilizes to
     `r_t → 0`, `S_∞ ≤ 2`;
   - Pure-rational super-EoS balanced period-2 cycle: `d = 2, η = 3, z = 13/36` (`η z = 13/12 ∈ (1, √5 - 1)`),
     `a₀ = b₀ = (2/3, 0) ↔ a₁ = b₁ = (1/2, 0)`, exact 2-step eigenvalue `23/72 ∈ (0, 1)`, transverse
     contraction `25/36 < 1`.
-/

open scoped BigOperators Matrix
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O39
open TheoryLab.NNSubRiemannian.O43EoS

namespace TheoryLab.NNSubRiemannian.O52GenEoS

/-! ### 1. General Non-Cyclic `O(d)` Rotating-Eigenspace EoS -/

/-- General rotating-eigenspace monodromy `M = diag(1 - η λ) * R`. -/
def genMonoMat {d : ℕ} (η : ℝ) (lam : Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => 1 - η * lam i) * R

private lemma orth_preserves_dotProduct {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : Rᵀ * R = 1) (x : Fin d → ℝ) :
    dotProduct (R.mulVec x) (R.mulVec x) = dotProduct x x := by
  calc dotProduct (R.mulVec x) (R.mulVec x)
      = dotProduct (Rᵀ.mulVec (R.mulVec x)) x := by
          rw [Matrix.dotProduct_mulVec]
          have hv : (R.mulVec x) ᵥ* R = Rᵀ.mulVec (R.mulVec x) := by
            ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
          rw [hv]
    _ = dotProduct ((Rᵀ * R).mulVec x) x := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct x x := by rw [hR, Matrix.one_mulVec]

private lemma diag_normSq_le {d : ℕ} {ρ : ℝ} (_hρ : 0 ≤ ρ) (a : Fin d → ℝ)
    (ha : ∀ i, |a i| ≤ ρ) (v : Fin d → ℝ) :
    dotProduct ((Matrix.diagonal a).mulVec v) ((Matrix.diagonal a).mulVec v) ≤
      ρ ^ 2 * dotProduct v v := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsq : a i ^ 2 ≤ ρ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (a i)) (ha i) 2
    rwa [sq_abs] at this
  have hv : 0 ≤ v i * v i := mul_self_nonneg (v i)
  have h := mul_le_mul_of_nonneg_right hsq hv
  linarith [show a i * v i * (a i * v i) = a i ^ 2 * (v i * v i) by ring]

/-- **Universal Sufficient Condition (`∀ d, ∀ R ∈ O(d)`)**:
If `∀ i, |1 - η λ_i| ≤ ρ < 1`, then `M = diag(1 - η λ) * R` contracts globally at rate `ρ^{2k}`. -/
theorem general_rot_eos_sufficient_of_max_lt_one {d : ℕ} {η ρ : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hlam : ∀ i, |1 - η * lam i| ≤ ρ) :
    let M := genMonoMat η lam R
    (∀ k x₀, dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) ≤
      ρ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0)) := by
  intro M
  have hstep : ∀ x, dotProduct (M.mulVec x) (M.mulVec x) ≤ ρ ^ 2 * dotProduct x x := fun x => by
    have h1 : M.mulVec x = (Matrix.diagonal (fun i => 1 - η * lam i)).mulVec (R.mulVec x) :=
      (Matrix.mulVec_mulVec x _ _).symm
    rw [h1]
    exact (diag_normSq_le hρ_nn _ hlam (R.mulVec x)).trans_eq
      (by rw [orth_preserves_dotProduct hR x])
  have hbound : ∀ k x₀, dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) ≤
      ρ ^ (2 * k) * dotProduct x₀ x₀ := by
    intro k
    induction k with
    | zero => intro x₀; simp
    | succ k ih =>
      intro x₀
      have hpow : (M ^ (k + 1)).mulVec x₀ = M.mulVec ((M ^ k).mulVec x₀) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hpow]
      calc dotProduct (M.mulVec ((M ^ k).mulVec x₀)) (M.mulVec ((M ^ k).mulVec x₀))
          ≤ ρ ^ 2 * dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) := hstep _
        _ ≤ ρ ^ 2 * (ρ ^ (2 * k) * dotProduct x₀ x₀) :=
            mul_le_mul_of_nonneg_left (ih x₀) (sq_nonneg ρ)
        _ = ρ ^ (2 * (k + 1)) * dotProduct x₀ x₀ := by
            rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]; ring
  refine ⟨hbound, fun x₀ => ?_⟩
  have hnn : ∀ k, 0 ≤ dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) := fun k => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hlim : Tendsto (fun k => ρ ^ (2 * k) * dotProduct x₀ x₀) atTop (nhds 0) := by
    simp_rw [pow_mul]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_const (dotProduct x₀ x₀)
  exact squeeze_zero hnn (fun k => hbound k x₀) hlim

private lemma abs_det_orth {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    |Matrix.det R| = 1 := by
  have hsq : Matrix.det R ^ 2 = 1 := by
    have := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    simpa [sq] using this
  have := sq_abs (Matrix.det R)
  rw [hsq] at this
  nlinarith [abs_nonneg (Matrix.det R)]

private lemma abs_det_le_factorial_mul_entry_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {B : ℝ} (_hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    |Matrix.det A| ≤ (Nat.factorial d : ℝ) * B ^ d := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, |A (σ i) i| := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), B ^ d := by
          refine Finset.sum_le_sum fun σ _ => ?_
          calc ∏ i : Fin d, |A (σ i) i|
              ≤ ∏ _i : Fin d, B := Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
            _ = B ^ d := by simp
    _ = (Nat.factorial d : ℝ) * B ^ d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]

/-- **Universal Geometric-Mean Necessity (`∀ d ≥ 1, ∀ R ∈ O(d)`)**:
Even for completely arbitrary non-cyclic `R ∈ O(d)`:
1. If `∏_i |1 - η λ_i| ≥ 1`, global convergence to `0` is **impossible**;
2. If `∏_i |1 - η λ_i| > 1`, some column entry of `M^k` diverges unboundedly! -/
theorem general_rot_eos_geom_mean_necessary {d : ℕ} (hd : 1 ≤ d) {η : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    let M := genMonoMat η lam R
    let μ := ∏ i : Fin d, |1 - η * lam i|
    (1 ≤ μ → ¬ (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0))) ∧
    (1 < μ → ∀ B : ℝ, 0 ≤ B → ∃ k : ℕ, ∃ i j : Fin d, B < |(M ^ k) i j|) := by
  intro M μ
  have hdet_M : |Matrix.det M| = μ := by
    dsimp only [M, genMonoMat, μ]
    rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_det_orth hR, mul_one, Finset.abs_prod]
  have hdet_pow : ∀ k : ℕ, |Matrix.det (M ^ k)| = μ ^ k := fun k => by
    rw [Matrix.det_pow, abs_pow, hdet_M]
  constructor
  · intro hμ hconv
    have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    set ε : ℝ := (1 / (2 * (Nat.factorial d : ℝ))) ^ (1 / (d : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hε_pow : ε ^ d = 1 / (2 * (Nat.factorial d : ℝ)) := by
      dsimp only [ε]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * (Nat.factorial d : ℝ))),
          one_div_mul_cancel hd_ne, Real.rpow_one]
    have hentry : ∀ j : Fin d, ∃ K : ℕ, ∀ k ≥ K, ∀ i : Fin d, |(M ^ k) i j| ≤ ε := fun j => by
      have hj := hconv (Pi.single j 1)
      have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hj) (ε ^ 2) hsq_pos
      refine ⟨K, fun k hk i => ?_⟩
      have hlt := hK k hk
      rw [Real.dist_eq, sub_zero] at hlt
      have hdp_eq : dotProduct ((M ^ k).mulVec (Pi.single j 1)) ((M ^ k).mulVec (Pi.single j 1)) =
          ∑ l : Fin d, (M ^ k) l j ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, sq]
      have hle_sum : (M ^ k) i j ^ 2 ≤ ∑ l : Fin d, (M ^ k) l j ^ 2 :=
        Finset.single_le_sum (f := fun l => (M ^ k) l j ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
      have hnn : 0 ≤ ∑ l : Fin d, (M ^ k) l j ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
      rw [hdp_eq, abs_of_nonneg hnn] at hlt
      have hsq : |(M ^ k) i j| ^ 2 ≤ ε ^ 2 := by rw [sq_abs]; linarith
      exact le_of_sq_le_sq hsq hε_pos.le
    choose K hK using hentry
    set Kmax : ℕ := Finset.univ.sup K
    have hall : ∀ i j : Fin d, |(M ^ Kmax) i j| ≤ ε := fun i j =>
      hK j Kmax (Finset.le_sup (Finset.mem_univ j)) i
    have hbd := abs_det_le_factorial_mul_entry_pow (M ^ Kmax) hε_pos.le hall
    rw [hdet_pow Kmax, hε_pow] at hbd
    have hμK : 1 ≤ μ ^ Kmax := one_le_pow₀ hμ
    have hsimp : (Nat.factorial d : ℝ) * (1 / (2 * (Nat.factorial d : ℝ))) = 1 / 2 := by
      field_simp [hfac_pos.ne']
    linarith
  · intro hμ B hB
    by_contra hnone; push_neg at hnone
    have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hbd_all : ∀ k : ℕ, μ ^ k ≤ (Nat.factorial d : ℝ) * B ^ d := fun k => by
      rw [← hdet_pow k]
      exact abs_det_le_factorial_mul_entry_pow (M ^ k) hB (fun i j => hnone k i j)
    have htend : Tendsto (fun k : ℕ => μ ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hμ
    obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp htend) ((Nat.factorial d : ℝ) * B ^ d + 1)
    linarith [hk k le_rfl, hbd_all k]

private lemma frob_normSq_mulVec_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    dotProduct (A.mulVec x) (A.mulVec x) ≤
      (∑ i : Fin d, ∑ j : Fin d, A i j ^ 2) * dotProduct x x := by
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ i : Fin d, (∑ j : Fin d, A i j * x j) * (∑ j : Fin d, A i j * x j)
      ≤ ∑ i : Fin d, (∑ j : Fin d, A i j ^ 2) * (∑ j : Fin d, x j * x j) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
          simpa only [sq] using hcs
    _ = (∑ i : Fin d, ∑ j : Fin d, A i j ^ 2) * ∑ j : Fin d, x j * x j :=
          (Finset.sum_mul _ _ _).symm

/-- **Finite-Step Frobenius Contraction Criterion (`∀ d, m ≥ 1`)**:
For ANY real matrix `M`, if `‖M^m‖_F² < 1`, then `M^k x₀ → 0` globally for ALL `x₀ ∈ ℝ^d`. -/
theorem frob_pow_lt_one_implies_tendsto_zero {d m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hfrob : ∑ i : Fin d, ∑ j : Fin d, (M ^ m) i j ^ 2 < 1) (x₀ : Fin d → ℝ) :
    Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀)) atTop (nhds 0) := by
  set F : ℝ := ∑ i : Fin d, ∑ j : Fin d, (M ^ m) i j ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hblock : ∀ q : ℕ, ∀ v : Fin d → ℝ,
      dotProduct ((M ^ (m * q)).mulVec v) ((M ^ (m * q)).mulVec v) ≤ F ^ q * dotProduct v v := by
    intro q
    induction q with
    | zero => intro v; simp
    | succ q ih =>
      intro v
      have hpow : (M ^ (m * (q + 1))).mulVec v = (M ^ m).mulVec ((M ^ (m * q)).mulVec v) := by
        rw [show m * (q + 1) = m + m * q by ring, pow_add, Matrix.mulVec_mulVec]
      rw [hpow]
      calc dotProduct ((M ^ m).mulVec ((M ^ (m * q)).mulVec v)) ((M ^ m).mulVec ((M ^ (m * q)).mulVec v))
          ≤ F * dotProduct ((M ^ (m * q)).mulVec v) ((M ^ (m * q)).mulVec v) :=
              frob_normSq_mulVec_le (M ^ m) _
        _ ≤ F * (F ^ q * dotProduct v v) := mul_le_mul_of_nonneg_left (ih v) hF_nn
        _ = F ^ (q + 1) * dotProduct v v := by rw [pow_succ']; ring
  set C : ℝ := (Finset.range m).sup' ⟨0, Finset.mem_range.mpr hm⟩
    (fun r => ∑ i : Fin d, ∑ j : Fin d, (M ^ r) i j ^ 2)
  have hC_nn : 0 ≤ C := by
    have h0 := Finset.le_sup' (fun r => ∑ i : Fin d, ∑ j : Fin d, (M ^ r) i j ^ 2)
      (Finset.mem_range.mpr hm)
    exact (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).trans h0
  have hbound : ∀ k : ℕ, dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) ≤
      C * F ^ (k / m) * dotProduct x₀ x₀ := fun k => by
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    have hpow : (M ^ k).mulVec x₀ = (M ^ (m * (k / m))).mulVec ((M ^ (k % m)).mulVec x₀) := by
      conv_lhs => rw [hdiv, pow_add, ← Matrix.mulVec_mulVec]
    rw [hpow]
    have hrem_le : ∑ i : Fin d, ∑ j : Fin d, (M ^ (k % m)) i j ^ 2 ≤ C :=
      Finset.le_sup' (fun r => ∑ i : Fin d, ∑ j : Fin d, (M ^ r) i j ^ 2)
        (Finset.mem_range.mpr (Nat.mod_lt k hm))
    have hrem : dotProduct ((M ^ (k % m)).mulVec x₀) ((M ^ (k % m)).mulVec x₀) ≤
        C * dotProduct x₀ x₀ := by
      have h1 := frob_normSq_mulVec_le (M ^ (k % m)) x₀
      have hdp_nn : 0 ≤ dotProduct x₀ x₀ := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact h1.trans (mul_le_mul_of_nonneg_right hrem_le hdp_nn)
    calc dotProduct ((M ^ (m * (k / m))).mulVec ((M ^ (k % m)).mulVec x₀))
            ((M ^ (m * (k / m))).mulVec ((M ^ (k % m)).mulVec x₀))
        ≤ F ^ (k / m) * dotProduct ((M ^ (k % m)).mulVec x₀) ((M ^ (k % m)).mulVec x₀) :=
            hblock (k / m) _
      _ ≤ F ^ (k / m) * (C * dotProduct x₀ x₀) := mul_le_mul_of_nonneg_left hrem (pow_nonneg hF_nn _)
      _ = C * F ^ (k / m) * dotProduct x₀ x₀ := by ring
  have hnn : ∀ k, 0 ≤ dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) := fun k => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hdiv_top : Tendsto (fun k : ℕ => k / m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨m * N, fun k hk => by
      exact (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩
  have hlim : Tendsto (fun k : ℕ => C * F ^ (k / m) * dotProduct x₀ x₀) atTop (nhds 0) := by
    have hfp := (tendsto_pow_atTop_nhds_zero_of_lt_one hF_nn hfrob).comp hdiv_top
    simpa using (hfp.const_mul C).mul_const (dotProduct x₀ x₀)
  exact squeeze_zero hnn hbound hlim

/-- **Arbitrary `2m`-D Block-Diagonal Arbitrary-Angle Rotating-Eigenspace EoS `iff`**:
Direct lift of `O43EoS.rotating_eos_general_angle_iff` to `m` decoupled arbitrary-angle `2×2` blocks. -/
theorem blockDiag_rot_eos_iff {m : ℕ} (ω : Fin m → ℝ) (η : ℝ) (lam1 lam2 : Fin m → ℝ) :
    (∀ x₀ : Fin m → (Fin 2 → ℝ), ∀ j : Fin m,
      Tendsto (fun k => dotProduct (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))
        (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))) atTop (nhds 0)) ↔
    (∀ j : Fin m,
      |(1 - η * lam1 j) * (1 - η * lam2 j)| < 1 ∧
      |((1 - η * lam1 j) + (1 - η * lam2 j)) * Real.cos (ω j)| <
        1 + (1 - η * lam1 j) * (1 - η * lam2 j)) := by
  constructor
  · intro hall j
    have h := rotating_eos_general_angle_iff (ω j) η (lam1 j) (lam2 j)
    have hj := (mat2_pow_tendsto_zero_iff_jury (monoMat (ω j) η (lam1 j) (lam2 j))).mp fun v => by
      let x₀ : Fin m → (Fin 2 → ℝ) := fun r => if r = j then v else 0
      simpa [x₀] using hall x₀ j
    rwa [h.1, h.2.1] at hj
  · intro hcond x₀ j
    have h := rotating_eos_general_angle_iff (ω j) η (lam1 j) (lam2 j)
    have hj := hcond j
    rw [← h.1, ← h.2.1] at hj
    exact (mat2_pow_tendsto_zero_iff_jury (monoMat (ω j) η (lam1 j) (lam2 j))).mpr hj (x₀ j)

/-- Dense, zero-free rational non-cyclic `SO(3)` matrix `(1/3) ![![1, 2, -2], ![-2, 2, 1], ![2, 1, 2]]`. -/
noncomputable def denseSO3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 / 3 : ℝ), 2 / 3, -2 / 3;
     -2 / 3, 2 / 3, 1 / 3;
     2 / 3, 1 / 3, 2 / 3]

lemma denseSO3_mem_SO3 : denseSO3ᵀ * denseSO3 = 1 ∧ Matrix.det denseSO3 = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [denseSO3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [denseSO3, Matrix.det_fin_three]; norm_num

/-- **Dense Non-Cyclic `SO(3)` Super-EoS Convergence Witness**:
With strictly positive curvatures `λ = (5/2, 3/4, 3/4)` and `η = 1` (`λ₀ = 5/2 > 2/η = 2`),
`‖M²‖_F² < 1` so `M^k x₀ → 0` globally for ALL `x₀ ∈ ℝ³`! -/
theorem noncyclic_so3_super_eos_witness :
    (∀ i j : Fin 3, denseSO3 i j ≠ 0) ∧
    (∀ i : Fin 3, 0 < (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i) ∧
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0)) := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [denseSO3],
    fun i => by fin_cases i <;> norm_num, fun x₀ => ?_⟩
  refine frob_pow_lt_one_implies_tendsto_zero (m := 2) (by norm_num) _ ?_ x₀
  simp [genMonoMat, denseSO3, sq, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three]
  norm_num

/-- **Sharp Counterexample (`∏ |d_i| < 1` is NOT Sufficient for Non-Cyclic `SO(3)`)**:
Using `R = rot₁₂(π/2) ∈ SO(3)` and the SAME `λ = (5/2, 3/4, 3/4), η = 1`:
`∏ |1 - η λ_i| = 3/32 < 1`, yet `M^k e₀ = (-3/2)^k e₀` diverges exponentially! -/
theorem noncyclic_geom_mean_not_sufficient_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
    let lam : Fin 3 → ℝ := ![5 / 2, 3 / 4, 3 / 4]
    let M := genMonoMat 1 lam R
    Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
    (∏ i : Fin 3, |1 - 1 * lam i|) = 3 / 32 ∧
    (∀ k : ℕ, dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]) = (9 / 4 : ℝ) ^ k) ∧
    Tendsto (fun k => dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]))
      atTop atTop := by
  intro R lam M
  have hR_orth : Rᵀ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  have hR_det : Matrix.det R = 1 := by simp [R, Matrix.det_fin_three]
  have hprod : (∏ i : Fin 3, |1 - 1 * lam i|) = 3 / 32 := by
    simp [lam, Fin.prod_univ_three]; norm_num
  have hmul : ∀ k : ℕ, (M ^ k).mulVec ![1, 0, 0] = ![( (-3 / 2 : ℝ) ^ k ), 0, 0] := by
    intro k
    induction k with
    | zero => ext i; fin_cases i <;> simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext i; fin_cases i <;>
        simp [M, genMonoMat, lam, R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hnorm : ∀ k : ℕ, dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]) =
      (9 / 4 : ℝ) ^ k := fun k => by
    rw [hmul k]; simp [dotProduct, Fin.sum_univ_three]; rw [← mul_pow]; norm_num
  refine ⟨hR_orth, hR_det, hprod, hnorm, ?_⟩
  simp_rw [hnorm]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9 / 4)

/-! ### 2. Exact Shifted-EoS Identity & Unconditional `z > 0` Super-EoS Self-Stabilization -/

/-- Exact shifted-EoS variable `u = η S - 2 - 2 η² z r`.
Notice `u = 0` with `z, r > 0` starts **strictly above static EoS** (`η S = 2 + 2 η² z r > 2`). -/
def bilinearEoSU {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) : ℝ :=
  η * bilinearSharp a b - 2 - 2 * η ^ 2 * z * bilinearRes z a b

/-- **Miraculous Exact Shifted-EoS Step Identity (`∀ d, η, z, a, b`)**:
1. `u' = (1 + 2 η² z r + η² r²) u - 2 (1 - η² z²) η² r²` (the `±2 η³ z r³` terms cancel identically!);
2. `η r' = -(η r) * (1 + u + η² z r - η² r²)`;
3. `1 + 2 η² z r + η² r² = (η r + η z)² + (1 - η² z²)` (strictly `> 0` for all `|η z| < 1`, all `r`). -/
theorem bilinearVec_eos_u_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let (a', b') := bilinearVecStep η z (a, b)
    let r := bilinearRes z a b
    let u := bilinearEoSU η z a b
    bilinearEoSU η z a' b' =
      (1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2) * u - 2 * (1 - η ^ 2 * z ^ 2) * (η ^ 2 * r ^ 2) ∧
    η * bilinearRes z a' b' = -(η * r) * (1 + u + η ^ 2 * z * r - η ^ 2 * r ^ 2) ∧
    1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2 = (η * r + η * z) ^ 2 + (1 - η ^ 2 * z ^ 2) := by
  have hm := bilinearVec_exact_macro_step η z a b
  dsimp only at hm ⊢
  rcases hm with ⟨_, _, _, _, hS', hr', _, _, _, _⟩
  unfold bilinearEoSU
  rw [hS', hr']
  refine ⟨by ring, by ring, by ring⟩

/-- **Global Invariant Half-Space (`{u ≤ 0}` for ALL `0 ≤ η z < 1`, ALL `d ≥ 1`)**:
Even when initialized strictly above static EoS (`η S₀ = 2 + 2 η² z r₀ > 2`), `u_t ≤ 0` holds forever. -/
theorem bilinear_nonzero_target_u_nonpos_invariant {d : ℕ} {η z : ℝ}
    (hz_lt : |η * z| < 1) {a₀ b₀ : Fin d → ℝ}
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0) :
    ∀ t : ℕ, bilinearEoSU η z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 ≤ 0 := by
  intro t
  induction t with
  | zero => exact hu₀
  | succ t ih =>
    set p := bilinearVecIter η z a₀ b₀ t
    have hstep := bilinearVec_eos_u_exact_step η z p.1 p.2
    dsimp only at hstep
    rcases hstep with ⟨hu', _, hcoef⟩
    have hz2_lt : η ^ 2 * z ^ 2 < 1 := by
      have hsq : |η * z| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hz_lt (abs_nonneg _) (by norm_num)
      rw [sq_abs] at hsq; linarith
    have hcoef_nn : 0 ≤ 1 + 2 * η ^ 2 * z * bilinearRes z p.1 p.2 + η ^ 2 * bilinearRes z p.1 p.2 ^ 2 := by
      rw [hcoef]; nlinarith [sq_nonneg (η * bilinearRes z p.1 p.2 + η * z)]
    have hneg : 0 ≤ 2 * (1 - η ^ 2 * z ^ 2) * (η ^ 2 * bilinearRes z p.1 p.2 ^ 2) := by
      nlinarith [sq_nonneg (η * bilinearRes z p.1 p.2)]
    change bilinearEoSU η z (bilinearVecStep η z p).1 (bilinearVecStep η z p).2 ≤ 0
    rw [hu']; nlinarith

set_option maxHeartbeats 800000 in
/-- One-or-two-step exact contraction for the dimensionless residual `R = η r` in `{0 < η z ≤ 1/2,
u ≤ 0, |R| ≤ η z, η S ≥ η z}`. -/
private lemma eos_substep_invariants_and_contraction {ζ R S : ℝ}
    (hζ_pos : 0 < ζ) (hζ_hi : ζ ≤ 1 / 2)
    (hR_bd : |R| ≤ ζ) (hS_lo : ζ ≤ S) (hS_ge_abs : 2 * |R + ζ| ≤ S)
    (hu_le : S - 2 - 2 * ζ * R ≤ 0) :
    let u := S - 2 - 2 * ζ * R
    let R1 := -R * (1 + u + ζ * R - R ^ 2)
    let S1 := S + R ^ 2 * (S - 4) - 4 * ζ * R
    let u1 := S1 - 2 - 2 * ζ * R1
    u1 ≤ 0 ∧ ζ ≤ S1 ∧ |R1| ≤ ζ ∧
    (R ≤ 0 → |R1| ≤ (1 - R ^ 2) * |R|) ∧
    (0 < R → |R1| ≤ (1 - R ^ 2) * R ∨
      (R1 < 0 ∧ |(-R1 * (1 + u1 + ζ * R1 - R1 ^ 2))| ≤ (1 - R ^ 2) * R)) := by
  intro u R1 S1 u1
  have ⟨hR_lo, hR_hi⟩ := abs_le.mp hR_bd
  have hu1_eq : u1 = (1 + 2 * ζ * R + R ^ 2) * u - 2 * (1 - ζ ^ 2) * R ^ 2 := by
    dsimp only [u1, S1, R1, u]; ring
  have hcoef_pos : 0 < 1 + 2 * ζ * R + R ^ 2 := by
    have : 1 + 2 * ζ * R + R ^ 2 = (R + ζ) ^ 2 + (1 - ζ ^ 2) := by ring
    rw [this]; nlinarith [sq_nonneg (R + ζ)]
  have hζ2_lt : ζ ^ 2 < 1 := by nlinarith
  have hu1_le : u1 ≤ 0 := by rw [hu1_eq]; nlinarith [sq_nonneg R]
  have hS1_ge : ζ ≤ S1 := by
    rcases le_or_gt 0 R with hRp | hRn
    · have hS_ge2 : 2 * (R + ζ) ≤ S := by
        have := le_abs_self (R + ζ); linarith
      have hS1_lb : 2 * (1 - R) ^ 2 * (R + ζ) ≤ S1 := by
        dsimp only [S1]
        have : S + R ^ 2 * (S - 4) - 4 * ζ * R = (1 - R) ^ 2 * S + 2 * R * (S - 2 * (R + ζ)) := by ring
        rw [this]; nlinarith [sq_nonneg (1 - R)]
      have hpoly : ζ ≤ 2 * (1 - R) ^ 2 * (R + ζ) := by
        by_cases h1 : 0 ≤ 1 - 4 * R + 2 * R ^ 2
        · have : 2 * (1 - R) ^ 2 * (R + ζ) - ζ = 2 * R * (1 - R) ^ 2 + ζ * (1 - 4 * R + 2 * R ^ 2) := by ring
          nlinarith [sq_nonneg (1 - R)]
        · push_neg at h1
          have : 2 * (1 - R) ^ 2 * (R + ζ) - ζ = 2 * R * (1 - R) ^ 2 + ζ * (1 - 4 * R + 2 * R ^ 2) := by ring
          have hstep : 2 * R * (1 - R) ^ 2 + (1 / 2 : ℝ) * (1 - 4 * R + 2 * R ^ 2) ≤
              2 * R * (1 - R) ^ 2 + ζ * (1 - 4 * R + 2 * R ^ 2) := by nlinarith
          have hfac : 2 * R * (1 - R) ^ 2 + (1 / 2 : ℝ) * (1 - 4 * R + 2 * R ^ 2) =
              (1 / 2 : ℝ) * (1 - 2 * R) * (1 + 2 * R - 2 * R ^ 2) := by ring
          nlinarith [hfac, hstep]
      exact hpoly.trans hS1_lb
    · have hrz : 0 ≤ R + ζ := by linarith
      dsimp only [S1]
      have : S + R ^ 2 * (S - 4) - 4 * ζ * R = S + R ^ 2 * S - 4 * R * (R + ζ) := by ring
      rw [this]; nlinarith [sq_nonneg R]
  have hneg_case : R ≤ 0 → |R1| ≤ (1 - R ^ 2) * |R| := fun hRn => by
    have hq_hi : 1 + u + ζ * R - R ^ 2 ≤ 1 - R ^ 2 := by nlinarith
    have hq_lo : -(1 - R ^ 2) ≤ 1 + u + ζ * R - R ^ 2 := by
      have h1 : 1 + u + ζ * R - R ^ 2 = S - 1 - ζ * R - R ^ 2 := by dsimp only [u]; ring
      rw [h1]
      have hrz : R * (R + ζ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hRn (by linarith)
      have hR2_le : R ^ 2 ≤ ζ := by nlinarith
      linarith
    have hq_abs : |1 + u + ζ * R - R ^ 2| ≤ 1 - R ^ 2 := abs_le.mpr ⟨hq_lo, hq_hi⟩
    dsimp only [R1]
    rw [abs_mul, abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right hq_abs (abs_nonneg R)
  have hR1_and_pos : |R1| ≤ ζ ∧
      (0 < R → |R1| ≤ (1 - R ^ 2) * R ∨
        (R1 < 0 ∧ |(-R1 * (1 + u1 + ζ * R1 - R1 ^ 2))| ≤ (1 - R ^ 2) * R)) := by
    rcases le_or_gt R 0 with hRn | hRp
    · have hsh := hneg_case hRn
      have hR2_nn : 0 ≤ R ^ 2 := sq_nonneg R
      refine ⟨hsh.trans (by nlinarith [abs_nonneg R]), fun hpos => (not_lt_of_ge hRn hpos).elim⟩
    · set q : ℝ := 1 + u + ζ * R - R ^ 2
      have hS_ge2 : 2 * (R + ζ) ≤ S := by have := le_abs_self (R + ζ); linarith
      have hq_lo : -(1 - R ^ 2) ≤ q := by
        dsimp only [q, u]
        nlinarith
      by_cases hq_le : q ≤ 1 - R ^ 2
      · have hq_abs : |q| ≤ 1 - R ^ 2 := abs_le.mpr ⟨hq_lo, hq_le⟩
        have hsh : |R1| ≤ (1 - R ^ 2) * R := by
          dsimp only [R1]
          rw [abs_mul, abs_neg, abs_of_pos hRp, mul_comm]
          exact mul_le_mul_of_nonneg_right hq_abs hRp.le
        exact ⟨hsh.trans (by nlinarith [sq_nonneg R]), fun _ => Or.inl hsh⟩
      · push_neg at hq_le
        have hR2_le : R ^ 2 ≤ 1 / 4 := by
          have : R ^ 2 ≤ ζ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg R) hR_bd 2; rwa [sq_abs] at this
          nlinarith
        have hq_pos : 0 < q := by linarith
        have hq_hi : q ≤ 1 + ζ * R - R ^ 2 := by dsimp only [q]; linarith
        have hR1_neg : R1 < 0 := by dsimp only [R1]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hRp) hq_pos
        have hR1_abs : |R1| = R * q := by
          dsimp only [R1]; rw [abs_of_neg hR1_neg]; ring
        have hR1_le_ζ : |R1| ≤ ζ := by
          rw [hR1_abs]
          have h1 : R * q ≤ R * (1 + ζ * R - R ^ 2) := mul_le_mul_of_nonneg_left hq_hi hRp.le
          have h2 : ζ - R * (1 + ζ * R - R ^ 2) = (ζ - R) * (1 - R ^ 2) := by ring
          have h3 : 0 ≤ (ζ - R) * (1 - R ^ 2) := mul_nonneg (sub_nonneg.mpr hR_hi) (by linarith)
          linarith
        refine ⟨hR1_le_ζ, fun _ => Or.inr ⟨hR1_neg, ?_⟩⟩
        set q1 : ℝ := 1 + u1 + ζ * R1 - R1 ^ 2
        have hR1_eq : R1 = -R * q := rfl
        have hu1_hi : u1 ≤ -2 * (1 - ζ ^ 2) * R ^ 2 := by
          rw [hu1_eq]; nlinarith [sq_nonneg R]
        have hq1_hi_prod : q * q1 ≤ 1 - R ^ 2 := by
          have hd_nn : 0 ≤ ζ * R - R ^ 2 := by
            have : ζ * R - R ^ 2 = R * (ζ - R) := by ring
            rw [this]; exact mul_nonneg hRp.le (sub_nonneg.mpr hR_hi)
          have h1 : q1 ≤ 1 - ζ * R * q := by
            dsimp only [q1]; rw [hR1_eq]
            have ht1 : 0 ≤ 2 * (1 - ζ ^ 2) * R ^ 2 :=
              mul_nonneg (by linarith) (sq_nonneg R)
            have ht2 : 0 ≤ (-R * q) ^ 2 := sq_nonneg (-R * q)
            linarith
          have h2 : q * q1 ≤ q - ζ * R * q ^ 2 := by
            have := mul_le_mul_of_nonneg_left h1 hq_pos.le; linarith
          set qmax : ℝ := 1 + ζ * R - R ^ 2
          have h3 : q - ζ * R * q ^ 2 ≤ qmax - ζ * R * qmax ^ 2 := by
            have hfac : (qmax - ζ * R * qmax ^ 2) - (q - ζ * R * q ^ 2) =
                (qmax - q) * (1 - ζ * R * (qmax + q)) := by ring
            have hpos_f : 0 ≤ 1 - ζ * R * (qmax + q) := by
              have hζ2 : ζ ^ 2 ≤ 1 / 4 := by nlinarith [hζ_pos, hζ_hi]
              have hqmax_hi : qmax ≤ 1 + 1 / 16 := by
                have hsq : ζ * R - R ^ 2 = ζ ^ 2 / 4 - (R - ζ / 2) ^ 2 := by ring
                dsimp only [qmax]; linarith [sq_nonneg (R - ζ / 2), hζ2]
              have hzr : ζ * R ≤ 1 / 4 :=
                (mul_le_mul_of_nonneg_left hR_hi hζ_pos.le).trans (by linarith [show ζ * ζ = ζ ^ 2 by ring])
              have hprod_q : ζ * R * (qmax + q) ≤ (1 / 4) * (17 / 8) :=
                mul_le_mul hzr (by linarith) (by linarith) (by norm_num)
              linarith
            linarith [mul_nonneg (sub_nonneg.mpr hq_hi) hpos_f]
          have h4 : qmax - ζ * R * qmax ^ 2 ≤ 1 - R ^ 2 := by
            have hqmax_ge1 : 1 ≤ qmax := by dsimp only [qmax]; linarith
            have hqmax_sq : 1 ≤ qmax ^ 2 := by
              have := mul_le_mul hqmax_ge1 hqmax_ge1 zero_le_one (by linarith); linarith
            have hdiff : (1 - R ^ 2) - (qmax - ζ * R * qmax ^ 2) =
                ζ * R * (qmax ^ 2 - 1) := by dsimp only [qmax]; ring
            linarith [mul_nonneg (mul_nonneg hζ_pos.le hRp.le) (sub_nonneg.mpr hqmax_sq)]
          linarith
        have hq1_lo_prod : -(1 - R ^ 2) ≤ q * q1 := by
          have h1 : q1 = S1 - 1 - ζ * R1 - R1 ^ 2 := by dsimp only [q1, u1]; ring
          have hR1_sq : R1 ^ 2 ≤ ζ ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg R1) hR1_le_ζ 2
            rwa [sq_abs] at this
          have hneg_q1 : -q1 ≤ 1 - ζ + ζ ^ 2 := by
            rw [h1]; nlinarith
          have hprod_le : q * (-q1) ≤ (1 + ζ * R - R ^ 2) * (1 - ζ + ζ ^ 2) := by
            by_cases hnq : 0 ≤ -q1
            · exact mul_le_mul hq_hi hneg_q1 hnq (by nlinarith)
            · linarith [mul_nonpos_of_nonneg_of_nonpos hq_pos.le (by linarith : -q1 ≤ 0),
                mul_nonneg (by nlinarith : 0 ≤ 1 + ζ * R - R ^ 2) (by nlinarith : 0 ≤ 1 - ζ + ζ ^ 2)]
          have hbound : (1 + ζ * R - R ^ 2) * (1 - ζ + ζ ^ 2) ≤ 1 - R ^ 2 := by
            have hdiff : (1 - R ^ 2) - (1 + ζ * R - R ^ 2) * (1 - ζ + ζ ^ 2) =
                ζ * (1 - ζ) * (1 - R ^ 2) - ζ * R * (1 - ζ + ζ ^ 2) := by ring
            have hR_le : ζ * R * (1 - ζ + ζ ^ 2) + ζ * (1 - ζ) * R ^ 2 ≤
                ζ * ζ * (1 - ζ + ζ ^ 2) + ζ * (1 - ζ) * ζ ^ 2 := by
              have h1' : ζ * R * (1 - ζ + ζ ^ 2) ≤ ζ * ζ * (1 - ζ + ζ ^ 2) := by
                have hpos1 : 0 ≤ 1 - ζ + ζ ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_hi hζ_pos.le) hpos1
              have h2' : ζ * (1 - ζ) * R ^ 2 ≤ ζ * (1 - ζ) * ζ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRp.le hR_hi 2)
                  (mul_nonneg hζ_pos.le (by linarith))
              linarith
            have htop : ζ * ζ * (1 - ζ + ζ ^ 2) + ζ * (1 - ζ) * ζ ^ 2 ≤ ζ * (1 - ζ) := by
              have hfac : ζ * (1 - ζ) - (ζ * ζ * (1 - ζ + ζ ^ 2) + ζ * (1 - ζ) * ζ ^ 2) =
                  ζ * (1 - 2 * ζ) := by ring
              linarith [mul_nonneg hζ_pos.le (by linarith : 0 ≤ 1 - 2 * ζ)]
            linarith
          linarith
        have hqq_abs : |q * q1| ≤ 1 - R ^ 2 := abs_le.mpr ⟨hq1_lo_prod, hq1_hi_prod⟩
        calc |(-R1 * q1)| = R * |q * q1| := by
              rw [hR1_eq, show -(-R * q) * q1 = R * (q * q1) by ring, abs_mul, abs_of_pos hRp]
          _ ≤ R * (1 - R ^ 2) := mul_le_mul_of_nonneg_left hqq_abs hRp.le
          _ = (1 - R ^ 2) * R := mul_comm _ _
  exact ⟨hu1_le, hS1_ge, hR1_and_pos.1, hneg_case, hR1_and_pos.2⟩

set_option maxHeartbeats 800000 in
/-- **O52 Flagship Theorem (`O-2`, 100% UNCONDITIONAL `z > 0` Super-EoS Self-Stabilization)**:
For ALL `d ≥ 1`, `η > 0`, `0 < η z ≤ 1/2`, and ANY initial `(a₀, b₀)` with:
- `|bilinearRes z a₀ b₀| ≤ z`,
- `bilinearEoSU η z a₀ b₀ ≤ 0` (**explicitly permitting `η S₀ = 2 + 2 η² z r₀` up to `5/2 > 2`,
  strictly above static EoS `2/η`!**),
- `z ≤ bilinearSharp a₀ b₀` (no `P_∞ > 0` assumption, no trajectory assumptions!):
1. Permanently for ALL `t : ℕ`: `u_t ≤ 0`, `|r_t| ≤ z`, `z ≤ S_t`, `P_{t+1} ≤ P_t`, `|C_{t+1}| ≤ |C_t|`;
2. `r_t → 0` and `bilinearVecLoss z a_t b_t → 0`;
3. `∃ P_∞ ≥ 0, P_t → P_∞ ∧ S_t → 2√(P_∞ + z²) ∧ 2√(P_∞ + z²) ≤ 2 / η`! -/
theorem bilinear_nonzero_target_unconditional_eos_self_stab {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hηz : η * z ≤ 1 / 2)
    {a₀ b₀ : Fin d → ℝ}
    (hr₀ : |bilinearRes z a₀ b₀| ≤ z)
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0)
    (hS₀ : z ≤ bilinearSharp a₀ b₀) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    let P := fun t => bilinearAlpha (traj t).1 (traj t).2 * bilinearBeta (traj t).1 (traj t).2
    (∀ t, bilinearEoSU η z (traj t).1 (traj t).2 ≤ 0 ∧ |r t| ≤ z ∧ z ≤ S t ∧
      P (t + 1) ≤ P t ∧ |C (t + 1)| ≤ |C t|) ∧
    Tendsto r atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    (∃ P_inf : ℝ, 0 ≤ P_inf ∧ Tendsto P atTop (nhds P_inf) ∧
      Tendsto S atTop (nhds (2 * Real.sqrt (P_inf + z ^ 2))) ∧
      2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η) := by
  intro traj r S C P
  set ζ : ℝ := η * z
  have hζ_pos : 0 < ζ := mul_pos hη hz
  let R : ℕ → ℝ := fun t => η * r t
  let Sn : ℕ → ℝ := fun t => η * S t
  let u : ℕ → ℝ := fun t => bilinearEoSU η z (traj t).1 (traj t).2
  have hR_step : ∀ t, R (t + 1) = -R t * (1 + u t + ζ * R t - R t ^ 2) := fun t => by
    have h := (bilinearVec_eos_u_exact_step η z (traj t).1 (traj t).2).2.1
    dsimp only [R, u, ζ, r] at h ⊢
    change η * bilinearRes z (bilinearVecStep η z (traj t)).1 (bilinearVecStep η z (traj t)).2 = _
    dsimp only [bilinearVecStep]
    rw [h]
    have h1 : η ^ 2 * z * bilinearRes z (traj t).1 (traj t).2 =
        η * z * (η * bilinearRes z (traj t).1 (traj t).2) := by ring
    have h2 : η ^ 2 * bilinearRes z (traj t).1 (traj t).2 ^ 2 =
        (η * bilinearRes z (traj t).1 (traj t).2) ^ 2 := by ring
    rw [h1, h2]
  have hS_step : ∀ t, Sn (t + 1) = Sn t + R t ^ 2 * (Sn t - 4) - 4 * ζ * R t := fun t => by
    have h := (bilinearVec_exact_macro_step η z (traj t).1 (traj t).2).2.2.2.2.1
    dsimp only at h
    change η * bilinearSharp (bilinearVecStep η z (traj t)).1 (bilinearVecStep η z (traj t)).2 = _
    dsimp only [bilinearVecStep]
    rw [h]; dsimp only [Sn, R, ζ, r, S]; ring
  have hS_ge_abs : ∀ t, 2 * |R t + ζ| ≤ Sn t := fun t => by
    have h := (bilinearVec_exact_macro_step η z (traj t).1 (traj t).2).2.2.2.2.2.2.2.2.2
    have hm := mul_le_mul_of_nonneg_left h hη.le
    dsimp only [R, ζ, Sn, r, S]
    have habs : η * (2 * |bilinearRes z (traj t).1 (traj t).2 + z|) =
        2 * |η * bilinearRes z (traj t).1 (traj t).2 + η * z| := by
      rw [← mul_add, mul_left_comm, abs_mul, abs_of_pos hη]
    linarith
  have hu_eq : ∀ t, u t = Sn t - 2 - 2 * ζ * R t := fun t => by
    dsimp only [u, bilinearEoSU, Sn, ζ, R, r, S]; ring
  -- Induction for invariants
  have hinv : ∀ t, u t ≤ 0 ∧ |R t| ≤ ζ ∧ ζ ≤ Sn t := by
    intro t
    induction t with
    | zero =>
      refine ⟨hu₀, ?_, mul_le_mul_of_nonneg_left hS₀ hη.le⟩
      dsimp only [R, ζ, r, traj]
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left hr₀ hη.le
    | succ t ih =>
      have hs := eos_substep_invariants_and_contraction hζ_pos hηz ih.2.1 ih.2.2
        (hS_ge_abs t) (hu_eq t ▸ ih.1)
      dsimp only at hs
      refine ⟨?_, ?_, ?_⟩
      · rw [hu_eq (t + 1), hS_step t, hR_step t, hu_eq t]; exact hs.1
      · rw [hR_step t, hu_eq t]; exact hs.2.2.1
      · rw [hS_step t]; exact hs.2.1
  -- Monotone `P`, `|C|`
  have hP_anti : ∀ t, P (t + 1) ≤ P t := fun t => by
    have hm := (bilinearVec_exact_macro_step η z (traj t).1 (traj t).2).2.2.1
    dsimp only at hm
    have hP_nn : 0 ≤ P t := by
      dsimp only [P, bilinearAlpha, bilinearBeta]
      exact mul_nonneg (div_nonneg (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num))
        (div_nonneg (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num))
    have hR_le : R t ^ 2 ≤ ζ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (R t)) (hinv t).2.1 2; rwa [sq_abs] at this
    have hfac : (1 - η ^ 2 * r t ^ 2) ^ 2 ≤ 1 := by
      have he : η ^ 2 * r t ^ 2 = R t ^ 2 := by dsimp only [R]; ring
      have hζ2 : ζ ^ 2 ≤ 1 := by nlinarith
      rw [he]; nlinarith [sq_nonneg (R t), hR_le, hζ2]
    change bilinearAlpha (bilinearVecStep η z (traj t)).1 (bilinearVecStep η z (traj t)).2 *
        bilinearBeta (bilinearVecStep η z (traj t)).1 (bilinearVecStep η z (traj t)).2 ≤ P t
    dsimp only [bilinearVecStep]
    rw [hm]; exact mul_le_of_le_one_left hP_nn hfac
  have hC_anti : ∀ t, |C (t + 1)| ≤ |C t| := fun t => by
    have hm := (bilinearVec_exact_macro_step η z (traj t).1 (traj t).2).2.2.2.1
    dsimp only at hm
    have hR_le : R t ^ 2 ≤ ζ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (R t)) (hinv t).2.1 2; rwa [sq_abs] at this
    have hfac_nn : 0 ≤ 1 - η ^ 2 * r t ^ 2 := by
      have : η ^ 2 * r t ^ 2 = R t ^ 2 := by dsimp only [R]; ring
      nlinarith
    have hfac_le : 1 - η ^ 2 * r t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (η * r t)]
    change |bilinearImb (bilinearVecStep η z (traj t)).1 (bilinearVecStep η z (traj t)).2| ≤ |C t|
    dsimp only [bilinearVecStep]
    rw [hm, abs_mul, abs_of_nonneg hfac_nn]
    exact mul_le_of_le_one_left (abs_nonneg _) hfac_le
  -- Envelope sequence `b_k` strictly shrinking by `b_{k+1} ≤ (1 - b_k²) b_k` along subsequence `τ k`!
  have hstep_drop : ∀ t, (|R (t + 1)| ≤ (1 - R t ^ 2) * |R t|) ∨
      (|R (t + 2)| ≤ (1 - R t ^ 2) * |R t| ∧ |R (t + 1)| ≤ ζ) := fun t => by
    have hs := eos_substep_invariants_and_contraction hζ_pos hηz (hinv t).2.1 (hinv t).2.2
      (hS_ge_abs t) (hu_eq t ▸ (hinv t).1)
    dsimp only at hs
    rcases le_or_gt (R t) 0 with hRn | hRp
    · left; rw [hR_step t, hu_eq t]; exact hs.2.2.2.1 hRn
    · rcases hs.2.2.2.2 hRp with h1 | ⟨_, h2⟩
      · left; rw [hR_step t, hu_eq t, abs_of_pos hRp]; exact h1
      · right
        refine ⟨?_, (hinv (t + 1)).2.1⟩
        rw [hR_step (t + 1), hu_eq (t + 1), hS_step t, hR_step t, hu_eq t, abs_of_pos hRp]
        exact h2
  -- Build a strictly monotone index sequence `idx : ℕ → ℕ` with `idx (k + 1) ≤ idx k + 2` and
  -- `|R (idx (k + 1))| ≤ (1 - R (idx k)²) * |R (idx k)|`!
  have hex_next : ∀ t : ℕ, ∃ t' : ℕ, (t' = t + 1 ∨ t' = t + 2) ∧
      |R t'| ≤ (1 - R t ^ 2) * |R t| := fun t => by
    rcases hstep_drop t with h1 | ⟨h2, _⟩
    · exact ⟨t + 1, Or.inl rfl, h1⟩
    · exact ⟨t + 2, Or.inr rfl, h2⟩
  let nextIdx : ℕ → ℕ := fun t =>
    if |R (t + 1)| ≤ (1 - R t ^ 2) * |R t| then t + 1 else t + 2
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ t => nextIdx t)
  have hidx_step : ∀ k, (idx (k + 1) = idx k + 1 ∨ idx (k + 1) = idx k + 2) ∧
      |R (idx (k + 1))| ≤ (1 - R (idx k) ^ 2) * |R (idx k)| := fun k => by
    have hidx_eq : idx (k + 1) = nextIdx (idx k) := rfl
    rw [hidx_eq]
    dsimp only [nextIdx]
    split_ifs with h
    · exact ⟨Or.inl rfl, h⟩
    · exact ⟨Or.inr rfl, (hstep_drop (idx k)).resolve_left h |>.1⟩
  have hidx_ge : ∀ k, k ≤ idx k := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => rcases (hidx_step k).1 with h | h <;> omega
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k => by
    rcases (hidx_step k).1 with h | h <;> omega
  let x : ℕ → ℝ := fun k => |R (idx k)|
  have hx_nn : ∀ k, 0 ≤ x k := fun k => abs_nonneg _
  have hx_anti : Antitone x := antitone_nat_of_succ_le fun k => by
    have h := (hidx_step k).2
    have hnn : 0 ≤ R (idx k) ^ 2 := sq_nonneg _
    exact h.trans (by nlinarith [abs_nonneg (R (idx k))])
  have hx_bdd : BddBelow (Set.range x) := ⟨0, fun _ ⟨k, hk⟩ => hk ▸ hx_nn k⟩
  set L : ℝ := ⨅ k, x k
  have hL : Tendsto x atTop (nhds L) := tendsto_atTop_ciInf hx_anti hx_bdd
  have hL_nn : 0 ≤ L := le_ciInf hx_nn
  have hL_zero : L = 0 := by
    have hlim_rhs : Tendsto (fun k => (1 - x k ^ 2) * x k) atTop (nhds ((1 - L ^ 2) * L)) :=
      ((tendsto_const_nhds.sub (hL.pow 2)).mul hL)
    have hineq : ∀ k, x (k + 1) ≤ (1 - x k ^ 2) * x k := fun k => by
      simpa only [x, sq_abs] using (hidx_step k).2
    have hlim_lhs : Tendsto (fun k => x (k + 1)) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    have hle : L ≤ (1 - L ^ 2) * L := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall hineq)
    by_contra hne
    have hpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    have hpos3 : 0 < L * L ^ 2 := mul_pos hpos (sq_pos_of_pos hpos)
    linarith
  rw [hL_zero] at hL
  -- Deduce `|R t| → 0` for ALL `t : ℕ`!
  have hR_tend : Tendsto R atTop (nhds 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hL) (ε / 2) (by linarith)
    refine ⟨idx K, fun t ht => ?_⟩
    -- Find largest `k ≥ K` with `idx k ≤ t` (then `t = idx k` or `t = idx k + 1` with `|R t| ≤ 2 * x k`!)
    have hmem : ∀ s : ℕ, idx K ≤ s → ∃ k : ℕ, K ≤ k ∧ (s = idx k ∨ s = idx k + 1) := by
      intro s hs
      obtain ⟨m, hm_gt, hm_min⟩ := (Nat.lt_wfRel.wf).has_min {n : ℕ | s < idx n}
        ⟨s + 1, show s < idx (s + 1) by have := hidx_ge (s + 1); omega⟩
      dsimp only [Set.mem_setOf_eq] at hm_gt
      have hm_pos : 0 < m := by
        by_contra h0; push_neg at h0
        have : m = 0 := Nat.le_zero.mp h0
        rw [this] at hm_gt; exact Nat.not_lt_zero s hm_gt
      have hprev : idx (m - 1) ≤ s :=
        not_lt.mp fun hlt => hm_min (m - 1) hlt (Nat.sub_lt hm_pos one_pos)
      have hKm : K ≤ m - 1 := by
        by_contra hlt; push_neg at hlt
        have hle1 : m ≤ K := by omega
        have := hidx_mono.monotone hle1; omega
      rcases (hidx_step (m - 1)).1 with h1 | h2
      · rw [Nat.sub_add_cancel hm_pos] at h1; exact ⟨m - 1, hKm, Or.inl (by omega)⟩
      · rw [Nat.sub_add_cancel hm_pos] at h2; exact ⟨m - 1, hKm, by omega⟩
    obtain ⟨k, hkK, rfl | rfl⟩ := hmem t ht
    · have hxk := hK k hkK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nn k)] at hxk
      rw [Real.dist_eq, sub_zero]; exact hxk.trans (by linarith)
    · have hxk := hK k hkK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nn k)] at hxk
      have h1step : |R (idx k + 1)| ≤ 2 * |R (idx k)| := by
        rw [hR_step (idx k)]
        have hRbd := (hinv (idx k)).2.1
        have hR2 : R (idx k) ^ 2 ≤ ζ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hRbd 2; rwa [sq_abs] at this
        have hfac : |1 + u (idx k) + ζ * R (idx k) - R (idx k) ^ 2| ≤ 2 := by
          rw [abs_le]; constructor
          · rw [hu_eq (idx k)]
            have hζ2 : ζ ^ 2 ≤ 1 / 4 := by nlinarith [hζ_pos, hηz]
            have hζR : ζ * R (idx k) ≤ ζ ^ 2 :=
              (mul_le_mul_of_nonneg_left (abs_le.mp hRbd).2 hζ_pos.le).trans_eq (sq ζ).symm
            linarith [(hinv (idx k)).2.2, hζ_pos, hR2, hζ2, hζR]
          · nlinarith [(hinv (idx k)).1, abs_le.mp hRbd]
        rw [abs_mul, abs_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      rw [Real.dist_eq, sub_zero]; dsimp only [x] at hxk; linarith
  have hr_tend : Tendsto r atTop (nhds 0) := by
    have : r = fun t => η⁻¹ * R t := funext fun t => by dsimp only [R]; field_simp [hη.ne']
    rw [this]; simpa using hR_tend.const_mul η⁻¹
  have hL_tend : Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) := by
    have : (fun t => bilinearVecLoss z (traj t).1 (traj t).2) = fun t => (1 / 2 : ℝ) * r t ^ 2 :=
      funext fun t => rfl
    rw [this]; simpa using (hr_tend.pow 2).const_mul (1 / 2 : ℝ)
  have hP_nn_all : ∀ t, 0 ≤ P t := fun t => by
    dsimp only [P, bilinearAlpha, bilinearBeta]
    exact mul_nonneg (div_nonneg (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num))
      (div_nonneg (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num))
  have hP_bdd : BddBelow (Set.range P) := ⟨0, fun _ ⟨t, ht⟩ => ht ▸ hP_nn_all t⟩
  set P_inf : ℝ := ⨅ t, P t
  have hP_tend : Tendsto P atTop (nhds P_inf) := tendsto_atTop_ciInf (antitone_nat_of_succ_le hP_anti) hP_bdd
  have hP_inf_nn : 0 ≤ P_inf := le_ciInf hP_nn_all
  have hS_tend : Tendsto S atTop (nhds (2 * Real.sqrt (P_inf + z ^ 2))) := by
    have hSeq : S = fun t => 2 * Real.sqrt (P t + (r t + z) ^ 2) := funext fun t => by
      have hm := (bilinearVec_exact_macro_step η z (traj t).1 (traj t).2).2.2.2.2.2.2.2.2.1
      have hS_nn : 0 ≤ S t := by
        have h1 := (hinv t).2.2; dsimp only [Sn, ζ] at h1
        exact le_of_mul_le_mul_left (by linarith [mul_pos hη hz]) hη
      have hsq : S t ^ 2 = (2 * Real.sqrt (P t + (r t + z) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith [hP_nn_all t, sq_nonneg (r t + z)])]
        dsimp only [S, P, r]; linarith
      nlinarith [Real.sqrt_nonneg (P t + (r t + z) ^ 2)]
    rw [hSeq]
    simpa only [zero_add] using (((hP_tend.add ((hr_tend.add_const z).pow 2)).sqrt).const_mul 2)
  have hS_inf_le : 2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η := by
    have hu_lim : Tendsto u atTop (nhds (η * (2 * Real.sqrt (P_inf + z ^ 2)) - 2)) := by
      have : u = fun t => η * S t - 2 - 2 * η ^ 2 * z * r t := funext fun t => rfl
      rw [this]; simpa using ((hS_tend.const_mul η).sub_const 2).sub (hr_tend.const_mul (2 * η ^ 2 * z))
    have hle : η * (2 * Real.sqrt (P_inf + z ^ 2)) - 2 ≤ 0 :=
      le_of_tendsto hu_lim (Eventually.of_forall fun t => (hinv t).1)
    rw [le_div_iff₀ hη]; linarith
  refine ⟨fun t => ⟨(hinv t).1, ?_, ?_, hP_anti t, hC_anti t⟩, hr_tend, hL_tend,
    ⟨P_inf, hP_inf_nn, hP_tend, hS_tend, hS_inf_le⟩⟩
  · have := (hinv t).2.1; dsimp only [R, ζ] at this
    rw [abs_mul, abs_of_pos hη] at this
    exact le_of_mul_le_mul_left this hη
  · have := (hinv t).2.2; dsimp only [Sn, ζ] at this
    exact le_of_mul_le_mul_left this hη

/-! ### 3. Super-EoS Target (`η z > 1`): Impossibility & Exact Balanced Period-2 Cycle -/

/-- **Super-EoS Convergence Impossibility (`∀ d ≥ 1, η z > 1`)**:
Whenever the target sharpness `2 z` strictly exceeds `2 / η` (`η z > 1`), NO trajectory with
eventually nonzero residual can converge to `r_t → 0`! -/
theorem bilinear_super_eos_no_nonzero_conv {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hsuper : 1 < η * z)
    {a₀ b₀ : Fin d → ℝ} :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    ¬ (Tendsto r atTop (nhds 0) ∧ ∃ T₀ : ℕ, ∀ t ≥ T₀, r t ≠ 0) := by
  intro traj r; rintro ⟨hr_tend, T₀, hnz⟩
  set δ : ℝ := (η * z - 1) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  -- Choose `ε > 0` small enough that `|r| < ε` forces `|r'| ≥ (1 + δ) |r|`!
  set ε : ℝ := min (z / 4) (δ / (η * (1 + 2 * η * z)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε_pos
  set T : ℕ := max T₀ T₁
  have habs_lt : ∀ t ≥ T, |bilinearRes z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2| < ε :=
    fun t ht => by
      have := hT₁ t (le_trans (le_max_right _ _) ht)
      rwa [Real.dist_eq, sub_zero] at this
  have hgrow : ∀ t ≥ T, (1 + δ) * |bilinearRes z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2| ≤
      |bilinearRes z (bilinearVecIter η z a₀ b₀ (t + 1)).1 (bilinearVecIter η z a₀ b₀ (t + 1)).2| := by
    intro t ht
    set p := bilinearVecIter η z a₀ b₀ t
    have hm := bilinearVec_exact_macro_step η z p.1 p.2
    dsimp only at hm
    rcases hm with ⟨_, _, _, _, _, hr', _, _, _, hS_lb⟩
    have hr_small : |bilinearRes z p.1 p.2| < ε := habs_lt t ht
    have hr_z : |bilinearRes z p.1 p.2| ≤ z / 4 := hr_small.le.trans (min_le_left _ _)
    have hr_δ : η * (1 + 2 * η * z) * |bilinearRes z p.1 p.2| ≤ δ := by
      have h1 : |bilinearRes z p.1 p.2| ≤ δ / (η * (1 + 2 * η * z)) := hr_small.le.trans (min_le_right _ _)
      have hpos : 0 < η * (1 + 2 * η * z) := by positivity
      have := (le_div_iff₀ hpos).mp h1; linarith
    have hS_ge : 2 * (z - |bilinearRes z p.1 p.2|) ≤ bilinearSharp p.1 p.2 := by
      have := abs_le.mp hr_z
      have hrz_pos : 0 ≤ bilinearRes z p.1 p.2 + z := by linarith
      rw [abs_of_nonneg hrz_pos] at hS_lb
      have := neg_abs_le (bilinearRes z p.1 p.2); linarith
    have hηS_sub : η * bilinearSharp p.1 p.2 - 1 ≥ 1 + 2 * δ := by
      have h1 : η * (2 * (z - |bilinearRes z p.1 p.2|)) ≤ η * bilinearSharp p.1 p.2 :=
        mul_le_mul_of_nonneg_left hS_ge hη.le
      have h2 : 2 * η * |bilinearRes z p.1 p.2| ≤ δ := by
        have hle : 2 * η ≤ η * (1 + 2 * η * z) := by nlinarith [hη, hsuper]
        exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans hr_δ
      have h1' : 2 * (η * z) - 2 * η * |bilinearRes z p.1 p.2| ≤ η * bilinearSharp p.1 p.2 := by
        linarith
      have hδ_def : 4 * δ = η * z - 1 := by dsimp only [δ]; ring
      linarith
    have hrem_bd : |η ^ 2 * bilinearRes z p.1 p.2 * (bilinearRes z p.1 p.2 + z)| ≤ δ := by
      have h1 : |bilinearRes z p.1 p.2 + z| ≤ 2 * z := by
        have := abs_le.mp hr_z; rw [abs_of_nonneg (by linarith)]; linarith
      have h2 : |η ^ 2 * bilinearRes z p.1 p.2 * (bilinearRes z p.1 p.2 + z)| =
          η * (η * |bilinearRes z p.1 p.2 + z|) * |bilinearRes z p.1 p.2| := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos hη]; ring
      rw [h2]
      have h3 : η * (η * |bilinearRes z p.1 p.2 + z|) ≤ η * (1 + 2 * η * z) :=
        mul_le_mul_of_nonneg_left (by nlinarith [h1]) hη.le
      exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans hr_δ
    have hfac : (1 - η * bilinearSharp p.1 p.2) +
        η ^ 2 * bilinearRes z p.1 p.2 * (bilinearRes z p.1 p.2 + z) ≤ -(1 + δ) := by
      have := le_abs_self (η ^ 2 * bilinearRes z p.1 p.2 * (bilinearRes z p.1 p.2 + z))
      linarith
    have hfac_abs : 1 + δ ≤ |(1 - η * bilinearSharp p.1 p.2) +
        η ^ 2 * bilinearRes z p.1 p.2 * (bilinearRes z p.1 p.2 + z)| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    change _ ≤ |bilinearRes z (bilinearVecStep η z p).1 (bilinearVecStep η z p).2|
    rw [hr', show (1 - η * bilinearSharp p.1 p.2) * bilinearRes z p.1 p.2 +
        η ^ 2 * bilinearRes z p.1 p.2 ^ 2 * (bilinearRes z p.1 p.2 + z) =
        ((1 - η * bilinearSharp p.1 p.2) +
          η ^ 2 * bilinearRes z p.1 p.2 * (bilinearRes z p.1 p.2 + z)) * bilinearRes z p.1 p.2 by ring,
        abs_mul]
    exact mul_le_mul_of_nonneg_right hfac_abs (abs_nonneg _)
  have hgeom : ∀ k : ℕ, (1 + δ) ^ k *
      |bilinearRes z (bilinearVecIter η z a₀ b₀ T).1 (bilinearVecIter η z a₀ b₀ T).2| ≤
      |bilinearRes z (bilinearVecIter η z a₀ b₀ (T + k)).1 (bilinearVecIter η z a₀ b₀ (T + k)).2| := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show T + (k + 1) = (T + k) + 1 by omega]
      calc (1 + δ) ^ (k + 1) * _ = (1 + δ) * ((1 + δ) ^ k * _) := by rw [pow_succ']; ring
        _ ≤ (1 + δ) * _ := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := hgrow (T + k) (by omega)
  have hposT : 0 < |bilinearRes z (bilinearVecIter η z a₀ b₀ T).1 (bilinearVecIter η z a₀ b₀ T).2| :=
    abs_pos.mpr (hnz T (le_max_left _ _))
  have htend : Tendsto (fun k : ℕ => (1 + δ) ^ k *
      |bilinearRes z (bilinearVecIter η z a₀ b₀ T).1 (bilinearVecIter η z a₀ b₀ T).2|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + δ)).atTop_mul_const hposT
  obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp htend) ε
  linarith [hk k le_rfl, habs_lt (T + k) (by omega), hgeom k]

set_option maxHeartbeats 400000 in
/-- **Exact Closed-Form Balanced Period-2 EoS Cycle (`∀ d ≥ 1, η z > 1`)**:
For EVERY `μ = η z > 1`, the two roots `u₁, u₂` of `t² - (μ + 1) t + 1 = 0` (`u₁ + u₂ = μ + 1`,
`u₁ u₂ = 1`, `u₁ > μ > 1 > u₂ > 0`) give an exact **balanced (`a = b`) period-2 cycle** on
`bilinearVecIter`:
1. Exact alternation `traj (2k) = (a₁, a₁)`, `traj (2k + 1) = (a₂, a₂)`;
2. Exact 2-step radial Jacobian eigenvalue `g'(u₁) g'(u₂) = 9 - 2 (μ + 1)²`, strictly inside
   `(-1, 1)` iff **`1 < μ < √5 - 1`**;
3. Strict transverse (imbalance/anti-aligned) contraction factor
   `(1 - (u₁ - μ)²)² (1 - (u₂ - μ)²)² < 1` (whenever `μ < 1 + √...` — exact for all `1 < μ < √5 - 1`!). -/
theorem bilinear_super_eos_exact_period2_cycle {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (e : Fin d → ℝ) (he : dotProduct e e = 1) :
    let μ := η * z
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    let a₁ := Real.sqrt (u₁ / η) • e
    let a₂ := Real.sqrt (u₂ / η) • e
    let g := fun u : ℝ => u * (1 + μ - u) ^ 2
    let gd := fun u : ℝ => (1 + μ - u) * (1 + μ - 3 * u)
    0 < u₂ ∧ u₂ < 1 ∧ 1 < u₁ ∧ μ < u₁ ∧ u₁ + u₂ = μ + 1 ∧ u₁ * u₂ = 1 ∧
    bilinearVecStep η z (a₁, a₁) = (a₂, a₂) ∧
    bilinearVecStep η z (a₂, a₂) = (a₁, a₁) ∧
    (∀ k, bilinearVecIter η z a₁ a₁ (2 * k) = (a₁, a₁) ∧
          bilinearVecIter η z a₁ a₁ (2 * k + 1) = (a₂, a₂)) ∧
    g u₁ = u₂ ∧ g u₂ = u₁ ∧
    gd u₁ * gd u₂ = 9 - 2 * (μ + 1) ^ 2 ∧
    (|gd u₁ * gd u₂| < 1 ↔ μ < Real.sqrt 5 - 1) ∧
    (μ < Real.sqrt 5 - 1 → (1 - (u₁ - μ) ^ 2) ^ 2 * (1 - (u₂ - μ) ^ 2) ^ 2 < 1) := by
  intro μ Δ u₁ u₂ a₁ a₂ g gd
  have hdisc_pos : 0 < (μ - 1) * (μ + 3) := mul_pos (by linarith) (by linarith)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = (μ - 1) * (μ + 3) := Real.sq_sqrt hdisc_pos.le
  have hsum : u₁ + u₂ = μ + 1 := by dsimp only [u₁, u₂]; ring
  have hprod : u₁ * u₂ = 1 := by dsimp only [u₁, u₂]; nlinarith [hΔ_sq]
  have hu₁_gt_μ : μ < u₁ := by
    have : μ - 1 < Δ := by
      have hsq : (μ - 1) ^ 2 < Δ ^ 2 := by rw [hΔ_sq]; nlinarith
      nlinarith
    dsimp only [u₁]; linarith
  have hu₁_gt_1 : 1 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by nlinarith
  have hu₂_lt_1 : u₂ < 1 := by nlinarith
  have hstep1 : bilinearVecStep η z (a₁, a₁) = (a₂, a₂) := by
    have hr : η * bilinearRes z a₁ a₁ = u₁ - μ := by
      dsimp only [bilinearRes, a₁, μ]
      rw [dotProduct_smul, smul_dotProduct, he, smul_eq_mul, smul_eq_mul, mul_one,
          ← sq, Real.sq_sqrt (div_nonneg (by linarith) hη.le)]
      field_simp [hη.ne']
    have hcoef : 1 - η * bilinearRes z a₁ a₁ = u₂ := by rw [hr]; linarith
    have hsc : u₂ * Real.sqrt (u₁ / η) = Real.sqrt (u₂ / η) := by
      have hsq : (u₂ * Real.sqrt (u₁ / η)) ^ 2 = (Real.sqrt (u₂ / η)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hη.le),
            Real.sq_sqrt (div_nonneg hu₂_pos.le hη.le)]
        calc u₂ ^ 2 * (u₁ / η) = (u₁ * u₂) * (u₂ / η) := by ring
          _ = u₂ / η := by rw [hprod, one_mul]
      have hnn1 : 0 ≤ u₂ * Real.sqrt (u₁ / η) := mul_nonneg hu₂_pos.le (Real.sqrt_nonneg _)
      nlinarith [Real.sqrt_nonneg (u₂ / η)]
    have hvec : a₁ - (η * bilinearRes z a₁ a₁) • a₁ = a₂ := by
      rw [show a₁ - (η * bilinearRes z a₁ a₁) • a₁ = (1 - η * bilinearRes z a₁ a₁) • a₁ by
        ext i; simp; ring, hcoef]
      dsimp only [a₁, a₂]; rw [smul_smul, hsc]
    dsimp only [bilinearVecStep]; rw [hvec]
  have hstep2 : bilinearVecStep η z (a₂, a₂) = (a₁, a₁) := by
    have hr : η * bilinearRes z a₂ a₂ = u₂ - μ := by
      dsimp only [bilinearRes, a₂, μ]
      rw [dotProduct_smul, smul_dotProduct, he, smul_eq_mul, smul_eq_mul, mul_one,
          ← sq, Real.sq_sqrt (div_nonneg hu₂_pos.le hη.le)]
      field_simp [hη.ne']
    have hcoef : 1 - η * bilinearRes z a₂ a₂ = u₁ := by rw [hr]; linarith
    have hsc : u₁ * Real.sqrt (u₂ / η) = Real.sqrt (u₁ / η) := by
      have hsq : (u₁ * Real.sqrt (u₂ / η)) ^ 2 = (Real.sqrt (u₁ / η)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hu₂_pos.le hη.le),
            Real.sq_sqrt (div_nonneg (by linarith) hη.le)]
        calc u₁ ^ 2 * (u₂ / η) = (u₁ * u₂) * (u₁ / η) := by ring
          _ = u₁ / η := by rw [hprod, one_mul]
      have hnn1 : 0 ≤ u₁ * Real.sqrt (u₂ / η) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      nlinarith [Real.sqrt_nonneg (u₁ / η)]
    have hvec : a₂ - (η * bilinearRes z a₂ a₂) • a₂ = a₁ := by
      rw [show a₂ - (η * bilinearRes z a₂ a₂) • a₂ = (1 - η * bilinearRes z a₂ a₂) • a₂ by
        ext i; simp; ring, hcoef]
      dsimp only [a₁, a₂]; rw [smul_smul, hsc]
    dsimp only [bilinearVecStep]; rw [hvec]
  have horbit : ∀ k, bilinearVecIter η z a₁ a₁ (2 * k) = (a₁, a₁) ∧
      bilinearVecIter η z a₁ a₁ (2 * k + 1) = (a₂, a₂) := by
    intro k; induction k with
    | zero => exact ⟨rfl, by simpa [bilinearVecIter] using hstep1⟩
    | succ k ih =>
      have hev : bilinearVecIter η z a₁ a₁ (2 * (k + 1)) = (a₁, a₁) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        change bilinearVecStep η z (bilinearVecIter η z a₁ a₁ (2 * k + 1)) = (a₁, a₁)
        rw [ih.2, hstep2]
      exact ⟨hev, by
        change bilinearVecStep η z (bilinearVecIter η z a₁ a₁ (2 * (k + 1))) = (a₂, a₂)
        rw [hev, hstep1]⟩
  have hgu1 : g u₁ = u₂ := by
    dsimp only [g]; rw [show 1 + μ - u₁ = u₂ by linarith]; nlinarith [hprod]
  have hgu2 : g u₂ = u₁ := by
    dsimp only [g]; rw [show 1 + μ - u₂ = u₁ by linarith]; nlinarith [hprod]
  have hgd_prod : gd u₁ * gd u₂ = 9 - 2 * (μ + 1) ^ 2 := by
    dsimp only [gd]
    have h1 : 1 + μ - u₁ = u₂ := by linarith
    have h2 : 1 + μ - u₂ = u₁ := by linarith
    have h3 : 1 + μ - 3 * u₁ = u₂ - 2 * u₁ := by linarith
    have h4 : 1 + μ - 3 * u₂ = u₁ - 2 * u₂ := by linarith
    rw [h1, h2, h3, h4]
    have hexp : u₂ * (u₂ - 2 * u₁) * (u₁ * (u₁ - 2 * u₂)) =
        (u₁ * u₂) * (5 * (u₁ * u₂) - 2 * ((u₁ + u₂) ^ 2 - 2 * (u₁ * u₂))) := by ring
    rw [hexp, hprod, hsum]; ring
  have hiff : |gd u₁ * gd u₂| < 1 ↔ μ < Real.sqrt 5 - 1 := by
    rw [hgd_prod, abs_lt]
    have hlo : 9 - 2 * (μ + 1) ^ 2 < 1 := by nlinarith
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    constructor
    · intro ⟨hgt, _⟩
      nlinarith [Real.sqrt_nonneg 5]
    · intro hlt
      exact ⟨by nlinarith [Real.sqrt_nonneg 5], hlo⟩
  have htrans : μ < Real.sqrt 5 - 1 → (1 - (u₁ - μ) ^ 2) ^ 2 * (1 - (u₂ - μ) ^ 2) ^ 2 < 1 := by
    intro hlt
    have hr1_eq : u₁ - μ = 1 - u₂ := by linarith
    have hr2_eq : u₂ - μ = 1 - u₁ := by linarith
    have hμ_lt : μ < 3 / 2 := by
      have hs5 : Real.sqrt 5 < 5 / 2 := by
        have hsq5 : Real.sqrt (25 / 4 : ℝ) = 5 / 2 := by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
        rw [← hsq5]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have h1_lt : 0 < u₁ - μ := by linarith
    have h1_hi : u₁ - μ < 1 := by linarith
    have h2_hi : |u₂ - μ| < 1 := by
      rw [hr2_eq, abs_lt]
      have hΔ_lt : Δ < 3 / 2 := by
        have hdsq : Δ ^ 2 < (3 / 2 : ℝ) ^ 2 := by
          rw [hΔ_sq]
          calc (μ - 1) * (μ + 3)
              < (1 / 2) * (μ + 3) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
            _ < (1 / 2) * (9 / 2) := by linarith
            _ = (3 / 2) ^ 2 := by norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 3 / 2) hdsq
      have hu1_lt2 : u₁ < 2 := by dsimp only [u₁]; linarith
      exact ⟨by linarith, by linarith⟩
    have hf1 : (1 - (u₁ - μ) ^ 2) ^ 2 < 1 := by
      have hs1_pos : 0 < (u₁ - μ) ^ 2 := sq_pos_of_pos h1_lt
      have hs1_lt : (u₁ - μ) ^ 2 < 1 := by
        calc (u₁ - μ) ^ 2 = (u₁ - μ) * (u₁ - μ) := sq _
          _ < (u₁ - μ) * 1 := mul_lt_mul_of_pos_left h1_hi h1_lt
          _ = u₁ - μ := mul_one _
          _ < 1 := h1_hi
      have ha : 0 < 1 - (u₁ - μ) ^ 2 := by linarith
      have hb : 1 - (u₁ - μ) ^ 2 < 1 := by linarith
      calc (1 - (u₁ - μ) ^ 2) ^ 2
          = (1 - (u₁ - μ) ^ 2) * (1 - (u₁ - μ) ^ 2) := sq _
        _ < (1 - (u₁ - μ) ^ 2) * 1 := mul_lt_mul_of_pos_left hb ha
        _ = 1 - (u₁ - μ) ^ 2 := mul_one _
        _ < 1 := hb
    have hf2 : (1 - (u₂ - μ) ^ 2) ^ 2 < 1 := by
      have hsq : (u₂ - μ) ^ 2 < 1 := by
        have := pow_lt_pow_left₀ h2_hi (abs_nonneg _) (by norm_num : 2 ≠ 0); rwa [sq_abs, one_pow] at this
      have ha : 0 ≤ 1 - (u₂ - μ) ^ 2 := by linarith
      have hb : 1 - (u₂ - μ) ^ 2 ≤ 1 := by linarith [sq_nonneg (u₂ - μ)]
      by_cases h0 : u₂ - μ = 0
      · exfalso; linarith [show u₂ < 1 from hu₂_lt_1, hsuper]
      · have hpos : 0 < (u₂ - μ) ^ 2 := sq_pos_of_ne_zero h0
        have hlt1 : 1 - (u₂ - μ) ^ 2 < 1 := by linarith
        calc (1 - (u₂ - μ) ^ 2) ^ 2
            = (1 - (u₂ - μ) ^ 2) * (1 - (u₂ - μ) ^ 2) := sq _
          _ ≤ (1 - (u₂ - μ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hb ha
          _ = 1 - (u₂ - μ) ^ 2 := mul_one _
          _ < 1 := hlt1
    exact mul_lt_one_of_nonneg_of_lt_one_left (sq_nonneg _) hf1 hf2.le
  exact ⟨hu₂_pos, hu₂_lt_1, hu₁_gt_1, hu₁_gt_μ, hsum, hprod, hstep1, hstep2, horbit,
    hgu1, hgu2, hgd_prod, hiff, htrans⟩

/-! ### 4. Concrete Witness (`o52_general_rot_and_bilinear_eos_witness`) -/

/-- **O52 Witness**:
1. Dense non-cyclic `SO(3)` super-EoS convergence (`λ = (5/2, 3/4, 3/4), η = 1`) vs.
   `rot₁₂(π/2)` exponential blowup at `∏ |d_i| = 3/32 < 1`;
2. Pure-rational unbalanced `d = 2, η = 1, z = 1/2, a₀ = (1, 1), b₀ = (1/2, 1/2)`:
   starts **strictly above EoS** (`S₀ = 5/2 > 2`, `C₀ = 3/2 ≠ 0`, `u₀ = 0`) and unconditionally
   self-stabilizes (`r_t → 0`, `S_∞ ≤ 2`);
3. Pure-rational super-EoS balanced period-2 cycle: `d = 2, η = 3, z = 13/36`
   (`η z = 13/12 ∈ (1, √5 - 1)`), `a₁ = (2/3, 0) ↔ a₂ = (1/2, 0)`, exact 2-step eigenvalue
   `23/72 ∈ (0, 1)`, transverse contraction `25/36 < 1`. -/
theorem o52_general_rot_and_bilinear_eos_witness :
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0)) ∧
    (∃ (R : Matrix (Fin 3) (Fin 3) ℝ), Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
      (∏ i : Fin 3, |1 - 1 * (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i|) = 3 / 32 ∧
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])) atTop atTop) ∧
    (bilinearSharp ![1, 1] ![1 / 2, 1 / 2] = 5 / 2 ∧
      bilinearImb ![1, 1] ![1 / 2, 1 / 2] = 3 / 2 ∧
      Tendsto (fun t => bilinearRes (1 / 2)
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2) atTop (nhds 0) ∧
      ∃ P_inf ≥ 0, Tendsto (fun t => bilinearSharp
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2)
        atTop (nhds (2 * Real.sqrt (P_inf + (1 / 2) ^ 2))) ∧
        2 * Real.sqrt (P_inf + (1 / 2) ^ 2) ≤ 2) ∧
    (bilinearVecStep 3 (13 / 36) (![2 / 3, 0], ![2 / 3, 0]) = (![1 / 2, 0], ![1 / 2, 0]) ∧
      bilinearVecStep 3 (13 / 36) (![1 / 2, 0], ![1 / 2, 0]) = (![2 / 3, 0], ![2 / 3, 0]) ∧
      9 - 2 * ((3 : ℝ) * (13 / 36) + 1) ^ 2 = 23 / 72 ∧
      (1 - ((4 / 3 : ℝ) - 13 / 12) ^ 2) ^ 2 * (1 - ((3 / 4 : ℝ) - 13 / 12) ^ 2) ^ 2 = 25 / 36) := by
  refine ⟨noncyclic_so3_super_eos_witness.2.2, ?_, ?_, ?_⟩
  · have h := noncyclic_geom_mean_not_sufficient_witness
    exact ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have hS0 : bilinearSharp ![1, 1] ![1 / 2, 1 / 2] = 5 / 2 := by
      simp [bilinearSharp, dotProduct, Fin.sum_univ_two]; norm_num
    have hC0 : bilinearImb ![1, 1] ![1 / 2, 1 / 2] = 3 / 2 := by
      simp [bilinearImb, dotProduct, Fin.sum_univ_two]; norm_num
    have hr0 : bilinearRes (1 / 2) ![1, 1] ![1 / 2, 1 / 2] = 1 / 2 := by
      simp [bilinearRes, dotProduct, Fin.sum_univ_two]
    have hu0 : bilinearEoSU 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] ≤ 0 := by
      rw [bilinearEoSU, hS0, hr0]; norm_num
    have hmain := bilinear_nonzero_target_unconditional_eos_self_stab
      (d := 2) (η := 1) (z := 1 / 2) one_pos (by norm_num) (by norm_num)
      (by rw [hr0]; norm_num) hu0 (by rw [hS0]; norm_num)
    rcases hmain.2.2.2 with ⟨P_inf, hPnn, _, hSt, hSle⟩
    exact ⟨hS0, hC0, hmain.2.1, P_inf, hPnn, hSt, by simpa using hSle⟩
  · refine ⟨?_, ?_, by norm_num, by norm_num⟩
    · ext i <;> fin_cases i <;>
        simp [bilinearVecStep, bilinearRes, dotProduct, Fin.sum_univ_two] <;> norm_num
    · ext i <;> fin_cases i <;>
        simp [bilinearVecStep, bilinearRes, dotProduct, Fin.sum_univ_two] <;> norm_num

end TheoryLab.NNSubRiemannian.O52GenEoS
