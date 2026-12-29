import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics):
# Bilinear Min-Max Games — Simultaneous-GDA Blowup, Continuous Hamiltonian Conservation,
# Alternating-GDA Shadow Invariant, Extragradient `1/L` Phase Transition & Proximal-Point Duality

First module in the Level-2 Multi-Agent & Game-Theoretic Dynamics frontier (`D-9`).
For an arbitrary bilinear zero-sum game `f(x, y) = xᵀ A y` (`A : Matrix (Fin m) (Fin n) ℝ`),
we prove the exact **5-way dynamical separation**:

1. **`simGDA_energy_blowup`**:
   - Exact Pythagorean energy expansion `‖x'‖² + ‖y'‖² = ‖x‖² + ‖y‖² + η²(‖A y‖² + ‖Aᵀ x‖²)`.
   - Strict expansion for every `η > 0` and nonzero gradient `(A y ≠ 0 ∨ Aᵀ x ≠ 0)`.
   - Multi-step exponential divergence `≥ (1 + η² σ²)ᵗ E₀ → +∞` under `σ`-coercivity, and exact
     equality `(1 + η²)ᵗ E₀` for any orthogonal `A` (`Aᵀ A = 1 ∧ A Aᵀ = 1`).

2. **`continuousGDA_hamiltonian_and_nash`**:
   - Continuous-time GDA (`ẋ = -A y`, `ẏ = Aᵀ x`) conserves `½(‖x‖² + ‖y‖²)` identically for all
     `t : ℝ`, preventing convergence to `(0, 0)` from every nonzero initialization.
   - Exact unconstrained Nash / saddle-point characterization: `(x*, y*)` is a global saddle point
     iff `A y* = 0 ∧ Aᵀ x* = 0` (with zero game value `f(x*, y*) = 0`).

3. **`altGDA_shadow_hamiltonian_conservation`**:
   - Alternating GDA (`x' = x - η A y`, `y' = y + η Aᵀ x'`) **exactly conserves** the modified
     symplectic shadow Hamiltonian `H_η(x, y) = ‖x‖² + ‖y‖² - η xᵀ A y` for ALL `m, n, A, η`!
   - Under `|xᵀ A y| ≤ L ‖x‖ ‖y‖` and `0 ≤ η`, `η L < 2`, `H_η` yields exact uniform two-sided
     orbit trapping `((2 - ηL)/(2 + ηL)) E₀ ≤ E_t ≤ ((2 + ηL)/(2 - ηL)) E₀` for all `t : ℕ`
     (neither blowing up nor converging to `(0, 0)`).

4. **`extragradient_exact_energy_and_phase_transition`**:
   - Exact 1-step algebraic identity for Korpelevich Extragradient:
     `E' = E - η²(‖Aᵀ x‖² + ‖A y‖²) + η⁴(‖A Aᵀ x‖² + ‖Aᵀ A y‖²)`.
   - Spectral bound `L` yields factorized contraction
     `E' ≤ (1 - η²(1 - η² L²) σ²) E ≤ (1 - η² σ² + η⁴ L⁴) E` for `0 < η < 1/L`, with unique optimal
     step size `η² = 1/(2L²)` attaining rate `1 - σ²/(4L²)`.
   - Sharp **phase transition at `η = 1/L`** on any orthogonal `A` (`E_t = (1 - η² + η⁴)ᵗ E₀`):
     `0 < η < 1` contracts to `0`, `η = 1` conserves energy and gives an exact **period-4** orbit,
     and `η > 1` diverges exponentially to `+∞`!

5. **`proximal_point_unconditional_contraction`**:
   - Any implicit / proximal-point GDA step (`x' = x - η A y'`, `y' = y + η Aᵀ x'`) satisfies
     `E' + η²(‖A y'‖² + ‖Aᵀ x'‖²) = E`, contracting strictly for **all** `η > 0` (no `1/L` barrier)
     at rate `≤ (1 + η² σ²)⁻¹` (exact `(1 + η²)⁻ᵗ E₀` for orthogonal `A`).

6. **`minmax_five_way_d37_witness`**:
   - Concrete `A = I₂` 5-way separation at `η = 1/2` (plus Extragradient `η = 1/√2, 1, 2` phase
     transition) and concrete `2×2` **Matching Pennies** zero-sum simplex Nash uniqueness
     (`((1/2, 1/2), (1/2, 1/2))`, value `0`, strict exploitability `|p₀ - p₁| > 0` off equilibrium,
     and active-subspace Extragradient phase transition at `η = 1/2`).
-/

namespace TheoryLab.NNSubRiemannian.D37

open BigOperators Filter Topology Matrix

/-- Squared Euclidean norm `∑ i, (x i)²` on `Fin k → ℝ`. -/
def sqNorm {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (x i) ^ 2

/-- Bilinear zero-sum payoff `f(x, y) = xᵀ A y`. -/
def bilinear {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  dotProduct x (A *ᵥ y)

/-- Total squared radius `‖x‖² + ‖y‖²`. -/
def totalEnergy {m n : ℕ} (z : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  sqNorm z.1 + sqNorm z.2

/-- Simultaneous GDA step `(x - η A y, y + η Aᵀ x)`. -/
def simStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (z : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (z.1 - η • (A *ᵥ z.2), z.2 + η • (Aᵀ *ᵥ z.1))

/-- Alternating GDA step: update `x` first, then `y` using the updated `x'`. -/
def altStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (z : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let x' := z.1 - η • (A *ᵥ z.2)
  (x', z.2 + η • (Aᵀ *ᵥ x'))

/-- Modified symplectic shadow Hamiltonian `H_η(x, y) = ‖x‖² + ‖y‖² - η xᵀ A y` for Alt-GDA. -/
def altHam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (z : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  sqNorm z.1 + sqNorm z.2 - η * bilinear A z.1 z.2

/-- Korpelevich Extragradient step using lookahead `(x̃, ỹ) = simStep A η (x, y)`. -/
def egStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (z : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let zMid := simStep A η z
  (z.1 - η • (A *ᵥ zMid.2), z.2 + η • (Aᵀ *ᵥ zMid.1))

/-- Orthogonal square matrix predicate `Aᵀ A = 1 ∧ A Aᵀ = 1`. -/
def IsOrthMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Aᵀ * A = 1 ∧ A * Aᵀ = 1

/-! ### Basic Euclidean Algebraic Identities -/

lemma sqNorm_eq_dotProduct {k : ℕ} (x : Fin k → ℝ) :
    sqNorm x = dotProduct x x := by
  unfold sqNorm dotProduct
  refine Finset.sum_congr rfl fun i _ => by ring

lemma sqNorm_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_pos_of_ne_zero {k : ℕ} {x : Fin k → ℝ} (hx : x ≠ 0) : 0 < sqNorm x := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext hall)
  rcases h with ⟨i, hi⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

lemma sqNorm_eq_zero_iff {k : ℕ} (x : Fin k → ℝ) : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (sqNorm_pos_of_ne_zero hx).ne' h
  · rintro rfl; simp [sqNorm]

lemma sqNorm_add {k : ℕ} (u v : Fin k → ℝ) :
    sqNorm (u + v) = sqNorm u + 2 * dotProduct u v + sqNorm v := by
  rw [sqNorm_eq_dotProduct, sqNorm_eq_dotProduct, sqNorm_eq_dotProduct,
      add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  ring

lemma sqNorm_sub {k : ℕ} (u v : Fin k → ℝ) :
    sqNorm (u - v) = sqNorm u - 2 * dotProduct u v + sqNorm v := by
  rw [sqNorm_eq_dotProduct, sqNorm_eq_dotProduct, sqNorm_eq_dotProduct,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]
  ring

lemma sqNorm_smul {k : ℕ} (c : ℝ) (u : Fin k → ℝ) :
    sqNorm (c • u) = c ^ 2 * sqNorm u := by
  rw [sqNorm_eq_dotProduct, sqNorm_eq_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  ring

lemma dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    dotProduct y (Aᵀ *ᵥ x) = dotProduct x (A *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma sqNorm_mulVec_of_isOrth {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsOrthMatrix A)
    (v : Fin n → ℝ) :
    sqNorm (A *ᵥ v) = sqNorm v := by
  rw [sqNorm_eq_dotProduct, sqNorm_eq_dotProduct, ← dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, hA.1, Matrix.one_mulVec]

lemma sqNorm_transpose_mulVec_of_isOrth {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthMatrix A) (u : Fin n → ℝ) :
    sqNorm (Aᵀ *ᵥ u) = sqNorm u := by
  have hT : IsOrthMatrix Aᵀ := by
    refine ⟨?_, ?_⟩
    · simpa [Matrix.transpose_transpose] using hA.2
    · simpa [Matrix.transpose_transpose] using hA.1
  exact sqNorm_mulVec_of_isOrth hT u

lemma totalEnergy_nonneg {m n : ℕ} (z : (Fin m → ℝ) × (Fin n → ℝ)) : 0 ≤ totalEnergy z :=
  add_nonneg (sqNorm_nonneg z.1) (sqNorm_nonneg z.2)

/-! ### Theorem 1: Simultaneous-GDA Exact Energy Blowup -/

/-- **D37 Theorem 1 (Simultaneous-GDA Exact Energy Expansion & Exponential Blowup)**:
For any rectangular matrix `A : Matrix (Fin m) (Fin n) ℝ` and any step size `η : ℝ`:
1. Exact 1-step Pythagorean identity:
   `E(simStep A η z) = E(z) + η² (‖A y‖² + ‖Aᵀ x‖²)`.
2. Strict expansion whenever `η > 0` and `(A y ≠ 0 ∨ Aᵀ x ≠ 0)`.
3. Under `σ`-coercivity (`σ² ‖y‖² ≤ ‖A y‖²` and `σ² ‖x‖² ≤ ‖Aᵀ x‖²`),
   multi-step exponential blowup `(1 + η² σ²)ᵗ E(z₀) ≤ E(simStep^[t] z₀)` for all `t : ℕ`,
   tending to `+∞` whenever `η > 0`, `σ > 0`, and `E(z₀) > 0`.
4. For any square orthogonal `A` (`Aᵀ A = 1 ∧ A Aᵀ = 1`), exact equality
   `E(simStep^[t] z₀) = (1 + η²)ᵗ E(z₀)` for all `t : ℕ`. -/
theorem simGDA_energy_blowup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (simStep A η z) =
        totalEnergy z + η ^ 2 * (sqNorm (A *ᵥ z.2) + sqNorm (Aᵀ *ᵥ z.1))) ∧
    (0 < η → ∀ z : (Fin m → ℝ) × (Fin n → ℝ), (A *ᵥ z.2 ≠ 0 ∨ Aᵀ *ᵥ z.1 ≠ 0) →
      totalEnergy z < totalEnergy (simStep A η z)) ∧
    (∀ σ : ℝ,
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (1 + η ^ 2 * σ ^ 2) ^ t * totalEnergy z₀ ≤
          totalEnergy ((simStep A η)^[t] z₀)) ∧
    (0 < η → ∀ σ : ℝ, 0 < σ →
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ z₀ : (Fin m → ℝ) × (Fin n → ℝ), 0 < totalEnergy z₀ →
        Tendsto (fun t : ℕ => totalEnergy ((simStep A η)^[t] z₀)) atTop atTop) := by
  have hexact : ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (simStep A η z) =
        totalEnergy z + η ^ 2 * (sqNorm (A *ᵥ z.2) + sqNorm (Aᵀ *ᵥ z.1)) := by
    intro ⟨x, y⟩
    simp only [totalEnergy, simStep]
    rw [sqNorm_sub, sqNorm_add, sqNorm_smul, sqNorm_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_transpose_mulVec]
    ring
  have hstrict : 0 < η → ∀ z : (Fin m → ℝ) × (Fin n → ℝ), (A *ᵥ z.2 ≠ 0 ∨ Aᵀ *ᵥ z.1 ≠ 0) →
      totalEnergy z < totalEnergy (simStep A η z) := by
    intro hη z hne
    rw [hexact z]
    have hpos : 0 < sqNorm (A *ᵥ z.2) + sqNorm (Aᵀ *ᵥ z.1) := by
      rcases hne with hy | hx
      · exact add_pos_of_pos_of_nonneg (sqNorm_pos_of_ne_zero hy) (sqNorm_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sqNorm_nonneg _) (sqNorm_pos_of_ne_zero hx)
    nlinarith [sq_pos_of_pos hη]
  have hmul : ∀ σ : ℝ,
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (1 + η ^ 2 * σ ^ 2) ^ t * totalEnergy z₀ ≤
          totalEnergy ((simStep A η)^[t] z₀) := by
    intro σ hAy hAx z₀ t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', hexact]
      set zt := (simStep A η)^[t] z₀
      have h1 : σ ^ 2 * totalEnergy zt ≤ sqNorm (A *ᵥ zt.2) + sqNorm (Aᵀ *ᵥ zt.1) := by
        unfold totalEnergy
        linarith [hAy zt.2, hAx zt.1]
      have hstep : (1 + η ^ 2 * σ ^ 2) * totalEnergy zt ≤
          totalEnergy zt + η ^ 2 * (sqNorm (A *ᵥ zt.2) + sqNorm (Aᵀ *ᵥ zt.1)) := by
        nlinarith [sq_nonneg η]
      have hbase_nn : 0 ≤ 1 + η ^ 2 * σ ^ 2 := by positivity
      calc (1 + η ^ 2 * σ ^ 2) ^ (t + 1) * totalEnergy z₀
          = (1 + η ^ 2 * σ ^ 2) * ((1 + η ^ 2 * σ ^ 2) ^ t * totalEnergy z₀) := by ring
        _ ≤ (1 + η ^ 2 * σ ^ 2) * totalEnergy zt := mul_le_mul_of_nonneg_left ih hbase_nn
        _ ≤ totalEnergy zt + η ^ 2 * (sqNorm (A *ᵥ zt.2) + sqNorm (Aᵀ *ᵥ zt.1)) := hstep
  refine ⟨hexact, hstrict, hmul, ?_⟩
  intro hη σ hσ hAy hAx z₀ hE₀
  have hgt : 1 < 1 + η ^ 2 * σ ^ 2 := by nlinarith [mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hσ)]
  have hlow : Tendsto (fun t : ℕ => (1 + η ^ 2 * σ ^ 2) ^ t * totalEnergy z₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hE₀
  exact tendsto_atTop_mono (hmul σ hAy hAx z₀) hlow

/-- Exact simultaneous-GDA multi-step energy `(1 + η²)ᵗ E₀` for any square orthogonal matrix `A`. -/
theorem simGDA_orth_exact {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsOrthMatrix A)
    (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℕ) :
    totalEnergy ((simStep A η)^[t] z₀) = (1 + η ^ 2) ^ t * totalEnergy z₀ := by
  have hexact := (simGDA_energy_blowup A η).1
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', hexact,
        sqNorm_mulVec_of_isOrth hA, sqNorm_transpose_mulVec_of_isOrth hA]
    have hswap : sqNorm ((simStep A η)^[t] z₀).2 + sqNorm ((simStep A η)^[t] z₀).1 = totalEnergy ((simStep A η)^[t] z₀) := by unfold totalEnergy; ring
    rw [hswap, ih]; ring

/-! ### Theorem 2: Continuous-Time GDA Hamiltonian Conservation & Unconstrained Nash Law -/

private lemma hasDerivAt_sqNorm {k : ℕ} {x x' : ℝ → Fin k → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' t i) t) :
    HasDerivAt (fun s => sqNorm (x s)) (2 * dotProduct (x t) (x' t)) t := by
  have hsum : HasDerivAt (fun s => ∑ i : Fin k, (x s i) ^ 2)
      (∑ i : Fin k, 2 * x t i * x' t i) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa [mul_assoc, pow_one] using (hx i).pow 2
  convert hsum using 1
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **D37 Theorem 2 (Continuous-Time Hamiltonian Conservation, Non-Convergence & Nash Law)**:
1. Any curve `(x, y)` solving `ẋ = -A y`, `ẏ = Aᵀ x` has `d/dt (½(‖x(t)‖² + ‖y(t)‖²)) = 0`
   and exact constant energy `E(t) = E(0)` for all `t : ℝ`.
2. Consequently, from any nonzero initialization `(x 0, y 0) ≠ (0, 0)`, continuous GDA NEVER
   converges to `(0, 0)`.
3. Unconstrained Nash / saddle-point characterization: `(x*, y*)` is a global saddle point of
   `xᵀ A y` on `ℝ^m × ℝ^n` **iff** `A y* = 0 ∧ Aᵀ x* = 0`, in which case its game value is `0`. -/
theorem continuousGDA_hamiltonian_and_nash {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (x : ℝ → Fin m → ℝ) (y : ℝ → Fin n → ℝ),
      (∀ t i, HasDerivAt (fun s => x s i) (-(A *ᵥ y t) i) t) →
      (∀ t j, HasDerivAt (fun s => y s j) ((Aᵀ *ᵥ x t) j) t) →
      (∀ t, HasDerivAt (fun s => (1 / 2 : ℝ) * (sqNorm (x s) + sqNorm (y s))) 0 t) ∧
      (∀ t, totalEnergy (x t, y t) = totalEnergy (x 0, y 0)) ∧
      (0 < totalEnergy (x 0, y 0) →
        ¬ Tendsto (fun t : ℝ => totalEnergy (x t, y t)) atTop (nhds 0))) ∧
    (∀ (xs : Fin m → ℝ) (ys : Fin n → ℝ),
      ((∀ x y, bilinear A xs y ≤ bilinear A xs ys ∧ bilinear A xs ys ≤ bilinear A x ys) ↔
        (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0)) ∧
      (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0 → bilinear A xs ys = 0)) := by
  constructor
  · intro x y hx hy
    have hderiv : ∀ t, HasDerivAt (fun s => (1 / 2 : ℝ) * (sqNorm (x s) + sqNorm (y s))) 0 t := by
      intro t
      have h1 := hasDerivAt_sqNorm (x := x) (x' := fun s => -(A *ᵥ y s)) (t := t) (hx t)
      have h2 := hasDerivAt_sqNorm (x := y) (x' := fun s => Aᵀ *ᵥ x s) (t := t) (hy t)
      have hadd := (h1.add h2).const_mul (1 / 2 : ℝ)
      convert hadd using 1
      rw [dotProduct_neg, dotProduct_transpose_mulVec]
      ring
    have hconst : ∀ t, totalEnergy (x t, y t) = totalEnergy (x 0, y 0) := by
      intro t
      have hd : ∀ s, deriv (fun u => (1 / 2 : ℝ) * (sqNorm (x u) + sqNorm (y u))) s = 0 :=
        fun s => (hderiv s).deriv
      have hdiff : Differentiable ℝ (fun u => (1 / 2 : ℝ) * (sqNorm (x u) + sqNorm (y u))) :=
        fun s => (hderiv s).differentiableAt
      have heq := is_const_of_deriv_eq_zero hdiff hd t 0
      unfold totalEnergy
      linarith
    have hnoconv : 0 < totalEnergy (x 0, y 0) →
        ¬ Tendsto (fun t : ℝ => totalEnergy (x t, y t)) atTop (nhds 0) := by
      intro hpos ht
      have htc : Tendsto (fun _ : ℝ => totalEnergy (x 0, y 0)) atTop (nhds 0) := by
        simpa [hconst] using ht
      have hzero : totalEnergy (x 0, y 0) = 0 :=
        tendsto_nhds_unique tendsto_const_nhds htc
      linarith
    exact ⟨hderiv, hconst, hnoconv⟩
  · intro xs ys
    constructor
    · constructor
      · intro h
        have hAT : Aᵀ *ᵥ xs = 0 := by
          have h1 := (h xs (ys + Aᵀ *ᵥ xs)).1
          unfold bilinear at h1
          rw [Matrix.mulVec_add, dotProduct_add, ← dotProduct_transpose_mulVec A xs (Aᵀ *ᵥ xs),
              ← sqNorm_eq_dotProduct] at h1
          exact (sqNorm_eq_zero_iff _).mp (le_antisymm (by linarith) (sqNorm_nonneg _))
        have hA : A *ᵥ ys = 0 := by
          have h2 := (h (xs - A *ᵥ ys) ys).2
          unfold bilinear at h2
          rw [sub_dotProduct, ← sqNorm_eq_dotProduct] at h2
          exact (sqNorm_eq_zero_iff _).mp (le_antisymm (by linarith) (sqNorm_nonneg _))
        exact ⟨hA, hAT⟩
      · rintro ⟨hA, hAT⟩ x y
        unfold bilinear
        have hxy : dotProduct xs (A *ᵥ y) = 0 := by
          rw [← dotProduct_transpose_mulVec, hAT, dotProduct_zero]
        rw [hA, dotProduct_zero, hxy]
        exact ⟨by simp, by simp⟩
    · rintro ⟨hA, _⟩
      unfold bilinear
      rw [hA, dotProduct_zero]

/-! ### Theorem 3: Alternating-GDA Exact Shadow Hamiltonian Conservation & Uniform Trapping -/

/-- **D37 Theorem 3 (Alternating-GDA Symplectic Shadow Hamiltonian Conservation)**:
For ALL `m, n`, ALL matrices `A`, and ALL step sizes `η : ℝ`:
1. Exact 1-step and multi-step conservation of `H_η(x, y) = ‖x‖² + ‖y‖² - η xᵀ A y`:
   `altHam A η (altStep A η z) = altHam A η z`.
2. Whenever `|xᵀ A y| ≤ L √‖x‖² √‖y‖²` and `0 ≤ η`, `η L < 2`:
   exact two-sided coercivity `(1 - η L / 2) E(z) ≤ H_η(z) ≤ (1 + η L / 2) E(z)`, yielding
   uniform two-sided orbit trapping for ALL `t : ℕ`:
   `((2 - η L)/(2 + η L)) E(z₀) ≤ E(altStep^[t] z₀) ≤ ((2 + η L)/(2 - η L)) E(z₀)`!
   Thus Alternating GDA neither diverges nor converges to `(0, 0)` from any nonzero start. -/
theorem altGDA_shadow_hamiltonian_conservation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ), altHam A η (altStep A η z) = altHam A η z) ∧
    (∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
      altHam A η ((altStep A η)^[t] z₀) = altHam A η z₀) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        (1 - η * L / 2) * totalEnergy z ≤ altHam A η z ∧
        altHam A η z ≤ (1 + η * L / 2) * totalEnergy z) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (2 - η * L) / (2 + η * L) * totalEnergy z₀ ≤ totalEnergy ((altStep A η)^[t] z₀) ∧
        totalEnergy ((altStep A η)^[t] z₀) ≤ (2 + η * L) / (2 - η * L) * totalEnergy z₀) := by
  have h1 : ∀ z : (Fin m → ℝ) × (Fin n → ℝ), altHam A η (altStep A η z) = altHam A η z := by
    intro ⟨x, y⟩
    simp only [altHam, altStep, bilinear]
    set x' := x - η • (A *ᵥ y)
    have hbil : dotProduct x' (A *ᵥ (y + η • (Aᵀ *ᵥ x'))) =
        dotProduct x (A *ᵥ y) - η * sqNorm (A *ᵥ y) + η * sqNorm (Aᵀ *ᵥ x') := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          ← dotProduct_transpose_mulVec A x' (Aᵀ *ᵥ x'), ← sqNorm_eq_dotProduct]
      simp only [x', sub_dotProduct, smul_dotProduct, smul_eq_mul, ← sqNorm_eq_dotProduct]
    have hx' : sqNorm x' = sqNorm x - 2 * η * dotProduct x (A *ᵥ y) + η ^ 2 * sqNorm (A *ᵥ y) := by
      simp only [x']
      rw [sqNorm_sub, sqNorm_smul, dotProduct_smul, smul_eq_mul]
      ring
    have hy' : sqNorm (y + η • (Aᵀ *ᵥ x')) =
        sqNorm y + 2 * η * dotProduct x (A *ᵥ y) - 2 * η ^ 2 * sqNorm (A *ᵥ y) +
        η ^ 2 * sqNorm (Aᵀ *ᵥ x') := by
      rw [sqNorm_add, sqNorm_smul, dotProduct_smul, dotProduct_transpose_mulVec]
      simp only [x', sub_dotProduct, smul_dotProduct, smul_eq_mul, ← sqNorm_eq_dotProduct]
      ring
    rw [hbil, hx', hy']
    ring
  have hiter : ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
      altHam A η ((altStep A η)^[t] z₀) = altHam A η z₀ := by
    intro z₀ t
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', h1, ih]
  have hcoerc : 0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        (1 - η * L / 2) * totalEnergy z ≤ altHam A η z ∧
        altHam A η z ≤ (1 + η * L / 2) * totalEnergy z := by
    intro hη L hL_nn _ hL ⟨x, y⟩
    have hamgm : 2 * (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) ≤ sqNorm x + sqNorm y := by
      nlinarith [sq_nonneg (Real.sqrt (sqNorm x) - Real.sqrt (sqNorm y)),
                 Real.sq_sqrt (sqNorm_nonneg x), Real.sq_sqrt (sqNorm_nonneg y)]
    have habs : |bilinear A x y| ≤ (L / 2) * (sqNorm x + sqNorm y) := by
      calc |bilinear A x y|
          ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) := hL x y
        _ = (L / 2) * (2 * (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y))) := by ring
        _ ≤ (L / 2) * (sqNorm x + sqNorm y) :=
            mul_le_mul_of_nonneg_left hamgm (by linarith)
    have hlow : -((L / 2) * (sqNorm x + sqNorm y)) ≤ bilinear A x y := (abs_le.mp habs).1
    have hhi : bilinear A x y ≤ (L / 2) * (sqNorm x + sqNorm y) := (abs_le.mp habs).2
    simp only [altHam, totalEnergy]
    constructor <;> nlinarith
  refine ⟨h1, hiter, hcoerc, ?_⟩
  intro hη L hL_nn hηL hL z₀ t
  have hlo_pos : 0 < 2 - η * L := by linarith
  have hhi_pos : 0 < 2 + η * L := by linarith [mul_nonneg hη hL_nn]
  have hc0 := hcoerc hη L hL_nn hηL hL z₀
  have hct := hcoerc hη L hL_nn hηL hL ((altStep A η)^[t] z₀)
  rw [hiter z₀ t] at hct
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hhi_pos]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlo_pos]
    nlinarith

/-! ### Theorem 4: Extragradient Exact Energy Identity & `1/L` Phase Transition -/

/-- **D37 Theorem 4 (Korpelevich Extragradient Exact Energy, Contraction & `1/L` Phase Transition)**:
1. Exact 1-step algebraic energy identity (zero inequalities!):
   `E(egStep A η z) = E(z) - η²(‖Aᵀ x‖² + ‖A y‖²) + η⁴(‖A Aᵀ x‖² + ‖Aᵀ A y‖²)`.
2. Under spectral upper bound `L ≥ 0` (`‖A v‖² ≤ L² ‖v‖²`, `‖Aᵀ u‖² ≤ L² ‖u‖²`):
   `E(egStep A η z) ≤ E(z) - η²(1 - η² L²)(‖Aᵀ x‖² + ‖A y‖²)`.
3. Under `0 < η < 1/L` and `σ`-coercivity (`σ ≥ 0`):
   sharp factorized contraction
   `E(egStep A η z) ≤ (1 - η²(1 - η² L²) σ²) E(z) ≤ (1 - η² σ² + η⁴ L⁴) E(z)`
   and geometric decay `E(egStep^[t] z₀) ≤ ρᵗ E(z₀) → 0` (when `σ > 0`).
4. Optimal step size law: `η²(1 - η² L²) ≤ 1/(4 L²)` for ALL `η : ℝ`, with equality iff
   `η² = 1/(2 L²)`. -/
theorem extragradient_exact_energy_and_phase_transition {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (egStep A η z) =
        totalEnergy z
          - η ^ 2 * (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))
          + η ^ 4 * (sqNorm (A *ᵥ (Aᵀ *ᵥ z.1)) + sqNorm (Aᵀ *ᵥ (A *ᵥ z.2)))) ∧
    (∀ L : ℝ, 0 ≤ L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤
          totalEnergy z - η ^ 2 * (1 - η ^ 2 * L ^ 2) *
            (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))) ∧
    (∀ L σ : ℝ, 0 < L → 0 ≤ σ → (0 < m ∨ 0 < n) → 0 < η → η < 1 / L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      let ρ := 1 - η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2
      (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤ ρ * totalEnergy z ∧
        ρ ≤ 1 - η ^ 2 * σ ^ 2 + η ^ 4 * L ^ 4) ∧
      (∀ z₀ t, totalEnergy ((egStep A η)^[t] z₀) ≤ ρ ^ t * totalEnergy z₀) ∧
      (0 < σ → ∀ z₀, Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0))) ∧
    (∀ L : ℝ, 0 < L →
      η ^ 2 * (1 - η ^ 2 * L ^ 2) ≤ 1 / (4 * L ^ 2) ∧
      (η ^ 2 * (1 - η ^ 2 * L ^ 2) = 1 / (4 * L ^ 2) ↔ η ^ 2 = 1 / (2 * L ^ 2))) := by
  have hexact : ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (egStep A η z) =
        totalEnergy z
          - η ^ 2 * (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))
          + η ^ 4 * (sqNorm (A *ᵥ (Aᵀ *ᵥ z.1)) + sqNorm (Aᵀ *ᵥ (A *ᵥ z.2))) := by
    intro ⟨x, y⟩
    have hxEq : (egStep A η (x, y)).1 = (x - η ^ 2 • (A *ᵥ (Aᵀ *ᵥ x))) - η • (A *ᵥ y) := by
      simp only [egStep, simStep, Matrix.mulVec_add, Matrix.mulVec_smul]
      ext i; simp; ring
    have hyEq : (egStep A η (x, y)).2 = (y - η ^ 2 • (Aᵀ *ᵥ (A *ᵥ y))) + η • (Aᵀ *ᵥ x) := by
      simp only [egStep, simStep, Matrix.mulVec_sub, Matrix.mulVec_smul]
      ext j; simp; ring
    have hdx : dotProduct x (A *ᵥ (Aᵀ *ᵥ x)) = sqNorm (Aᵀ *ᵥ x) := by
      rw [← dotProduct_transpose_mulVec, ← sqNorm_eq_dotProduct]
    have hcross' : dotProduct (A *ᵥ (Aᵀ *ᵥ x)) (A *ᵥ y) =
        dotProduct (Aᵀ *ᵥ (A *ᵥ y)) (Aᵀ *ᵥ x) := by
      calc dotProduct (A *ᵥ (Aᵀ *ᵥ x)) (A *ᵥ y)
          = dotProduct (A *ᵥ y) (A *ᵥ (Aᵀ *ᵥ x)) := dotProduct_comm _ _
        _ = dotProduct (Aᵀ *ᵥ (A *ᵥ y)) (Aᵀ *ᵥ x) := by
            rw [← dotProduct_transpose_mulVec A (A *ᵥ y) (Aᵀ *ᵥ x)]
            exact dotProduct_comm _ _
    unfold totalEnergy
    rw [hxEq, hyEq, sqNorm_sub, sqNorm_sub, sqNorm_add, sqNorm_sub,
        sqNorm_smul, sqNorm_smul, sqNorm_smul, sqNorm_smul,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_transpose_mulVec A x y, dotProduct_transpose_mulVec A (A *ᵥ y) y, hdx, ← sqNorm_eq_dotProduct (A *ᵥ y), hcross']
    simp only [smul_eq_mul]
    ring
  have hspec : ∀ L : ℝ, 0 ≤ L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤
          totalEnergy z - η ^ 2 * (1 - η ^ 2 * L ^ 2) *
            (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2)) := by
    intro L _ hAv hAu z
    rw [hexact z]
    have h1 := hAv (Aᵀ *ᵥ z.1)
    have h2 := hAu (A *ᵥ z.2)
    have hη4 : 0 ≤ η ^ 4 := by positivity
    nlinarith
  have hcontract : ∀ L σ : ℝ, 0 < L → 0 ≤ σ → (0 < m ∨ 0 < n) → 0 < η → η < 1 / L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      let ρ := 1 - η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2
      (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤ ρ * totalEnergy z ∧
        ρ ≤ 1 - η ^ 2 * σ ^ 2 + η ^ 4 * L ^ 4) ∧
      (∀ z₀ t, totalEnergy ((egStep A η)^[t] z₀) ≤ ρ ^ t * totalEnergy z₀) ∧
      (0 < σ → ∀ z₀, Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0)) := by
    intro L σ hL hσ hmn hη hηL hAv hAu hAvL hAuL
    dsimp only
    set ρ := 1 - η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2
    have hηL1 : η * L < 1 := by
      have := (lt_div_iff₀ hL).mp hηL
      linarith
    have hgap_pos : 0 < 1 - η ^ 2 * L ^ 2 := by
      have hsq : (η * L) ^ 2 < 1 := by nlinarith [mul_pos hη hL]
      linarith
    have hσL : σ ^ 2 ≤ L ^ 2 := by
      rcases hmn with hm | hn
      · let u : Fin m → ℝ := fun _ => 1
        have hu : u ≠ 0 := fun h => by have := congrFun h ⟨0, hm⟩; norm_num [u] at this
        have := (hAuL u).trans (hAu u)
        nlinarith [sqNorm_pos_of_ne_zero hu]
      · let v : Fin n → ℝ := fun _ => 1
        have hv : v ≠ 0 := fun h => by have := congrFun h ⟨0, hn⟩; norm_num [v] at this
        have := (hAvL v).trans (hAv v)
        nlinarith [sqNorm_pos_of_ne_zero hv]
    have hstep : ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤ ρ * totalEnergy z := by
      intro z
      have hs := hspec L hL.le hAv hAu z
      have hco : σ ^ 2 * totalEnergy z ≤ sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2) := by
        unfold totalEnergy; linarith [hAuL z.1, hAvL z.2]
      have hcoeff : 0 ≤ η ^ 2 * (1 - η ^ 2 * L ^ 2) := by positivity
      calc totalEnergy (egStep A η z)
          ≤ totalEnergy z - η ^ 2 * (1 - η ^ 2 * L ^ 2) *
              (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2)) := hs
        _ ≤ totalEnergy z - η ^ 2 * (1 - η ^ 2 * L ^ 2) * (σ ^ 2 * totalEnergy z) := by
            linarith [mul_le_mul_of_nonneg_left hco hcoeff]
        _ = ρ * totalEnergy z := by dsimp [ρ]; ring
    have hρ_le : ρ ≤ 1 - η ^ 2 * σ ^ 2 + η ^ 4 * L ^ 4 := by
      dsimp [ρ]
      have hdiff : 0 ≤ η ^ 4 * L ^ 2 * (L ^ 2 - σ ^ 2) := by
        have : 0 ≤ L ^ 2 - σ ^ 2 := sub_nonneg.mpr hσL
        positivity
      linarith
    have hρ_nn : 0 ≤ ρ := by
      have hprod : η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2 ≤ η ^ 2 * (1 - η ^ 2 * L ^ 2) * L ^ 2 :=
        mul_le_mul_of_nonneg_left hσL (by positivity)
      have hopt : η ^ 2 * L ^ 2 * (1 - η ^ 2 * L ^ 2) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (η ^ 2 * L ^ 2 - 1 / 2)]
      dsimp [ρ]; linarith
    have hiter : ∀ z₀ t, totalEnergy ((egStep A η)^[t] z₀) ≤ ρ ^ t * totalEnergy z₀ := by
      intro z₀ t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        calc totalEnergy (egStep A η ((egStep A η)^[t] z₀))
            ≤ ρ * totalEnergy ((egStep A η)^[t] z₀) := hstep _
          _ ≤ ρ * (ρ ^ t * totalEnergy z₀) := mul_le_mul_of_nonneg_left ih hρ_nn
          _ = ρ ^ (t + 1) * totalEnergy z₀ := by ring
    refine ⟨fun z => ⟨hstep z, hρ_le⟩, hiter, ?_⟩
    intro hσpos z₀
    have hρ_lt : ρ < 1 := by
      dsimp [ρ]
      have : 0 < η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2 := by positivity
      linarith
    have hhi : Tendsto (fun t : ℕ => ρ ^ t * totalEnergy z₀) atTop (nhds (0 * totalEnergy z₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const _
    rw [zero_mul] at hhi
    exact squeeze_zero (fun t => totalEnergy_nonneg _) (hiter z₀) hhi
  have hopt : ∀ L : ℝ, 0 < L →
      η ^ 2 * (1 - η ^ 2 * L ^ 2) ≤ 1 / (4 * L ^ 2) ∧
      (η ^ 2 * (1 - η ^ 2 * L ^ 2) = 1 / (4 * L ^ 2) ↔ η ^ 2 = 1 / (2 * L ^ 2)) := by
    intro L hL
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have hdiff : 1 / (4 * L ^ 2) - η ^ 2 * (1 - η ^ 2 * L ^ 2) =
        L ^ 2 * (η ^ 2 - 1 / (2 * L ^ 2)) ^ 2 := by
      field_simp [hL2.ne']; ring
    constructor
    · linarith [mul_nonneg hL2.le (sq_nonneg (η ^ 2 - 1 / (2 * L ^ 2)))]
    · constructor
      · intro heq
        have h0 : L ^ 2 * (η ^ 2 - 1 / (2 * L ^ 2)) ^ 2 = 0 := by linarith
        have hsq0 : (η ^ 2 - 1 / (2 * L ^ 2)) ^ 2 = 0 :=
          (mul_eq_zero.mp h0).resolve_left hL2.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro heq; rw [heq]; field_simp [hL2.ne']; ring
  exact ⟨hexact, hspec, hcontract, hopt⟩

/-- Sharp `η = 1` phase transition for Extragradient on any orthogonal matrix `A` (`L = σ = 1`):
exact multi-step energy `(1 - η² + η⁴)ᵗ E₀`, contraction for `0 < η < 1`, exact period-4 orbit
at `η = 1`, and exponential divergence for `η > 1`! -/
theorem extragradient_orth_phase_transition {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthMatrix A) (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∀ t : ℕ, totalEnergy ((egStep A η)^[t] z₀) = (1 - η ^ 2 + η ^ 4) ^ t * totalEnergy z₀) ∧
    (0 < η → η < 1 →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0)) ∧
    ((egStep A 1)^[4] z₀ = z₀ ∧
      ∀ t : ℕ, totalEnergy ((egStep A 1)^[t] z₀) = totalEnergy z₀) ∧
    (1 < η → 0 < totalEnergy z₀ →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop atTop) := by
  have hexact := (extragradient_exact_energy_and_phase_transition A η).1
  have hiter : ∀ t : ℕ,
      totalEnergy ((egStep A η)^[t] z₀) = (1 - η ^ 2 + η ^ 4) ^ t * totalEnergy z₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', hexact,
          sqNorm_mulVec_of_isOrth hA, sqNorm_transpose_mulVec_of_isOrth hA,
          sqNorm_mulVec_of_isOrth hA, sqNorm_transpose_mulVec_of_isOrth hA]
      set zt := (egStep A η)^[t] z₀
      have h2 : Aᵀ *ᵥ (A *ᵥ zt.2) = zt.2 := by rw [Matrix.mulVec_mulVec, hA.1, Matrix.one_mulVec]
      rw [h2]
      change totalEnergy zt - η ^ 2 * totalEnergy zt + η ^ 4 * totalEnergy zt = _
      rw [ih]; ring
  have hstep1 : ∀ z : (Fin n → ℝ) × (Fin n → ℝ), egStep A 1 z = (-(A *ᵥ z.2), Aᵀ *ᵥ z.1) := by
    intro ⟨x, y⟩
    simp only [egStep, simStep, one_smul, Matrix.mulVec_add, Matrix.mulVec_sub]
    have h1 : A *ᵥ (Aᵀ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hA.2, Matrix.one_mulVec]
    have h2 : Aᵀ *ᵥ (A *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hA.1, Matrix.one_mulVec]
    rw [h1, h2]
    ext i <;> simp
  have hper4 : (egStep A 1)^[4] z₀ = z₀ := by
    rcases z₀ with ⟨x, y⟩
    have h1 : A *ᵥ (Aᵀ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hA.2, Matrix.one_mulVec]
    have h2 : Aᵀ *ᵥ (A *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hA.1, Matrix.one_mulVec]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hstep1,
      Matrix.mulVec_neg, neg_neg, h1, h2]
  have hcons1 : ∀ t : ℕ, totalEnergy ((egStep A 1)^[t] z₀) = totalEnergy z₀ := by
    intro t
    have h := (extragradient_exact_energy_and_phase_transition A 1).1
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', h,
          sqNorm_mulVec_of_isOrth hA, sqNorm_transpose_mulVec_of_isOrth hA,
          sqNorm_mulVec_of_isOrth hA, sqNorm_transpose_mulVec_of_isOrth hA,
          Matrix.mulVec_mulVec, hA.1, Matrix.one_mulVec]
      unfold totalEnergy at ih ⊢
      linarith
  refine ⟨hiter, ?_, ⟨hper4, hcons1⟩, ?_⟩
  · intro hη hη1
    have hnn : 0 ≤ 1 - η ^ 2 + η ^ 4 := by nlinarith [sq_nonneg (η ^ 2 - 1 / 2)]
    have hlt : 1 - η ^ 2 + η ^ 4 < 1 := by
      have : η ^ 2 < 1 := by nlinarith
      nlinarith [sq_pos_of_pos hη]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).mul_const (totalEnergy z₀)
    simpa [hiter, zero_mul] using h
  · intro hη hE₀
    have hgt : 1 < 1 - η ^ 2 + η ^ 4 := by
      have : 1 < η ^ 2 := by nlinarith
      nlinarith
    have h := (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hE₀
    simpa [hiter] using h

/-! ### Theorem 5: Proximal-Point (Implicit GDA) Unconditional Contraction -/

/-- **D37 Theorem 5 (Proximal-Point / Implicit GDA Unconditional Contraction)**:
For ANY `m, n`, ANY matrix `A`, and ANY step size `η : ℝ`, any implicit step `(x', y')` solving
`x' = x - η A y'`, `y' = y + η Aᵀ x'` satisfies:
1. Exact energy dissipation: `E(x', y') + η²(‖A y'‖² + ‖Aᵀ x'‖²) = E(x, y)`.
2. Strict contraction for ALL `η > 0` whenever `(A y' ≠ 0 ∨ Aᵀ x' ≠ 0)` (no `1/L` ceiling!).
3. Under `σ`-coercivity, unconditional contraction factor `1 / (1 + η² σ²) < 1` for ALL `η > 0`! -/
theorem proximal_point_unconditional_contraction {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (x x' : Fin m → ℝ) (y y' : Fin n → ℝ)
    (hx : x' = x - η • (A *ᵥ y')) (hy : y' = y + η • (Aᵀ *ᵥ x')) :
    totalEnergy (x', y') + η ^ 2 * (sqNorm (A *ᵥ y') + sqNorm (Aᵀ *ᵥ x')) = totalEnergy (x, y) ∧
    (0 < η → (A *ᵥ y' ≠ 0 ∨ Aᵀ *ᵥ x' ≠ 0) → totalEnergy (x', y') < totalEnergy (x, y)) ∧
    (∀ σ : ℝ,
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      totalEnergy (x', y') ≤ (1 / (1 + η ^ 2 * σ ^ 2)) * totalEnergy (x, y)) := by
  have hx_eq : x = x' + η • (A *ᵥ y') := by rw [hx]; abel
  have hy_eq : y = y' - η • (Aᵀ *ᵥ x') := by rw [hy]; abel
  have hexact : totalEnergy (x', y') + η ^ 2 * (sqNorm (A *ᵥ y') + sqNorm (Aᵀ *ᵥ x')) =
      totalEnergy (x, y) := by
    unfold totalEnergy
    rw [hx_eq, hy_eq, sqNorm_add, sqNorm_sub, sqNorm_smul, sqNorm_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_transpose_mulVec]
    ring
  have hstrict : 0 < η → (A *ᵥ y' ≠ 0 ∨ Aᵀ *ᵥ x' ≠ 0) →
      totalEnergy (x', y') < totalEnergy (x, y) := by
    intro hη hne
    have hpos : 0 < sqNorm (A *ᵥ y') + sqNorm (Aᵀ *ᵥ x') := by
      rcases hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sqNorm_pos_of_ne_zero h1) (sqNorm_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sqNorm_nonneg _) (sqNorm_pos_of_ne_zero h2)
    nlinarith [sq_pos_of_pos hη]
  have hrate : ∀ σ : ℝ,
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      totalEnergy (x', y') ≤ (1 / (1 + η ^ 2 * σ ^ 2)) * totalEnergy (x, y) := by
    intro σ hAv hAu
    have hco : σ ^ 2 * totalEnergy (x', y') ≤ sqNorm (A *ᵥ y') + sqNorm (Aᵀ *ᵥ x') := by
      unfold totalEnergy; linarith [hAv y', hAu x']
    have hmul : (1 + η ^ 2 * σ ^ 2) * totalEnergy (x', y') ≤ totalEnergy (x, y) := by
      nlinarith [sq_nonneg η]
    have hpos : 0 < 1 + η ^ 2 * σ ^ 2 := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ hpos]
    linarith
  exact ⟨hexact, hstrict, hrate⟩

/-! ### Theorem 6: Concrete `I₂` 5-Way Separation & `2×2` Matching Pennies Witness -/

/-- **D37 Theorem 6 (Concrete `I₂` 5-Way Separation & Matching Pennies Nash Uniqueness)**:
1. On `A = I₂` from `z₀ = (![1, 0], ![0, 0])`:
   - Sim-GDA (`η = 1/2`): `E_t = (5/4)ᵗ`, `E₄ = 625/256 > 2`.
   - Continuous GDA: explicit circular orbit `x(t) = ![cos t, 0]`, `y(t) = ![sin t, 0]` solves
     `ẋ = -y, ẏ = x` with `E(t) = 1` for all `t : ℝ`.
   - Alternating GDA (`η = 1/2`): `H_{1/2}(z₀) = 1`, exact 1-step `z₁ = (![1, 0], ![1/2, 0])`
     with `E₁ = 5/4 > 1`, yet uniformly trapped `3/5 ≤ E_t ≤ 5/3` for ALL `t : ℕ`!
   - Extragradient: at `η = 1/2`, `E_t = (13/16)ᵗ` (`E₄ = 28561/65536 < 1/2`); at optimal
     `η = 1/√2`, rate `3/4`; at critical `η = 1`, exact period-4 orbit; at `η = 2`, `E_t = 13ᵗ`!
   - Proximal-point (`η = 1/2`): explicit step `z₁ = (![4/5, 0], ![2/5, 0])` solves implicit GDA
     with `E₁ = 4/5 < 1`.
2. On **Matching Pennies** `MP = ![![1, -1], ![-1, 1]]`:
   - `(p*, q*) = (![1/2, 1/2], ![1/2, 1/2])` is the **unique** mixed Nash equilibrium on
     `Δ₂ × Δ₂` with exact value `0`, and any non-uniform `p ∈ Δ₂` admits a pure best response
     achieving payoff magnitude `|p 0 - p 1| > 0`!
   - `MP` satisfies `L = 2` (`‖MP v‖² ≤ 4 ‖v‖²`), and on the active subspace `v = ![1, -1]`,
     Extragradient contracts at `η = 1/4` (`13/16`), conserves at `η = 1/2`, and blows up at
     `η = 1` (`13`). -/
theorem minmax_five_way_d37_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let z0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![0, 0])
    let MP : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]
    let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    -- Part 1: I₂ 5-way separation
    ((∀ t, totalEnergy ((simStep I2 (1 / 2))^[t] z0) = (5 / 4 : ℝ) ^ t) ∧
     2 < totalEnergy ((simStep I2 (1 / 2))^[4] z0)) ∧
    (∀ t : ℝ, totalEnergy (![Real.cos t, 0], ![Real.sin t, 0]) = 1) ∧
    (altStep I2 (1 / 2) z0 = (![1, 0], ![1 / 2, 0]) ∧
     totalEnergy (altStep I2 (1 / 2) z0) = 5 / 4 ∧
     ∀ t : ℕ, (3 / 5 : ℝ) ≤ totalEnergy ((altStep I2 (1 / 2))^[t] z0) ∧
              totalEnergy ((altStep I2 (1 / 2))^[t] z0) ≤ 5 / 3) ∧
    ((∀ t, totalEnergy ((egStep I2 (1 / 2))^[t] z0) = (13 / 16 : ℝ) ^ t) ∧
     totalEnergy ((egStep I2 (1 / 2))^[4] z0) < 1 / 2 ∧
     (egStep I2 1)^[4] z0 = z0 ∧
     (∀ t, totalEnergy ((egStep I2 2)^[t] z0) = (13 : ℝ) ^ t)) ∧
    ((![4 / 5, 0] : Fin 2 → ℝ) = z0.1 - (1 / 2 : ℝ) • (I2 *ᵥ ![2 / 5, 0]) ∧
     (![2 / 5, 0] : Fin 2 → ℝ) = z0.2 + (1 / 2 : ℝ) • (I2ᵀ *ᵥ ![4 / 5, 0]) ∧
     totalEnergy ((![4 / 5, 0] : Fin 2 → ℝ), (![2 / 5, 0] : Fin 2 → ℝ)) = 4 / 5) ∧
    -- Part 2: Matching Pennies unique mixed Nash & Extragradient phase transition
    (bilinear MP pStar pStar = 0 ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → bilinear MP p pStar = 0) ∧
     (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP pStar q = 0) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → p ≠ pStar →
       ∃ q : Fin 2 → ℝ, ((q 0 = 1 ∧ q 1 = 0) ∨ (q 0 = 0 ∧ q 1 = 1)) ∧
         bilinear MP p q = |p 0 - p 1| ∧ 0 < bilinear MP p q) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 →
       (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP p q ≤ 0) → p = pStar) ∧
     totalEnergy (egStep MP (1 / 4) (![1, -1], ![0, 0])) = (13 / 16 : ℝ) * 2 ∧
     totalEnergy (egStep MP (1 / 2) (![1, -1], ![0, 0])) = 2 ∧
     totalEnergy (egStep MP 1 (![1, -1], ![0, 0])) = 13 * 2) := by
  intro I2 z0 MP pStar
  have hI2_orth : IsOrthMatrix I2 := by simp [I2, IsOrthMatrix]
  have hz0E : totalEnergy z0 = 1 := by
    simp [totalEnergy, sqNorm, z0, Fin.sum_univ_two]
  have hI2_bil : ∀ x y : Fin 2 → ℝ,
      |bilinear I2 x y| ≤ 1 * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) := by
    intro x y
    rw [one_mul]
    have hcs : (dotProduct x y) ^ 2 ≤ sqNorm x * sqNorm y := by
      simp only [dotProduct, sqNorm, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
    have hsq : |bilinear I2 x y| ^ 2 ≤ (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (sqNorm_nonneg x), Real.sq_sqrt (sqNorm_nonneg y)]
      simpa [bilinear, I2] using hcs
    nlinarith [abs_nonneg (bilinear I2 x y),
               mul_nonneg (Real.sqrt_nonneg (sqNorm x)) (Real.sqrt_nonneg (sqNorm y))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro t
      rw [simGDA_orth_exact hI2_orth, hz0E]; norm_num
    · rw [simGDA_orth_exact hI2_orth, hz0E]; norm_num
  · intro t
    have h := (continuousGDA_hamiltonian_and_nash I2).1
      (fun s => ![Real.cos s, 0]) (fun s => ![Real.sin s, 0])
      (fun s i => by
        fin_cases i
        · simpa [I2, Matrix.one_mulVec] using Real.hasDerivAt_cos s
        · simpa [I2, Matrix.one_mulVec] using hasDerivAt_const s (0 : ℝ))
      (fun s j => by
        fin_cases j
        · simpa [I2, Matrix.one_mulVec] using Real.hasDerivAt_sin s
        · simpa [I2, Matrix.one_mulVec] using hasDerivAt_const s (0 : ℝ))
    rw [h.2.1 t]
    simp [totalEnergy, sqNorm, Fin.sum_univ_two]
  · refine ⟨?_, ?_, ?_⟩
    · ext i <;> fin_cases i <;> simp [altStep, I2, z0]
    · simp [altStep, totalEnergy, sqNorm, I2, z0, Fin.sum_univ_two]; norm_num
    · intro t
      have ht := (altGDA_shadow_hamiltonian_conservation I2 (1 / 2)).2.2.2
        (by norm_num) 1 (by norm_num) (by norm_num) hI2_bil z0 t
      rw [hz0E] at ht
      norm_num at ht
      exact ht
  · have heg := extragradient_orth_phase_transition hI2_orth
    refine ⟨?_, ?_, (heg 1 z0).2.2.1.1, ?_⟩
    · intro t
      rw [(heg (1 / 2) z0).1 t, hz0E]; norm_num
    · rw [(heg (1 / 2) z0).1 4, hz0E]; norm_num
    · intro t
      rw [(heg 2 z0).1 t, hz0E]; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [I2, z0]; norm_num
      · simp [I2, z0]
    · ext j; fin_cases j
      · simp [I2, z0]; norm_num
      · simp [I2, z0]
    · simp [totalEnergy, sqNorm, Fin.sum_univ_two]; norm_num
  · have hMP_bil : ∀ p q : Fin 2 → ℝ, bilinear MP p q = (p 0 - p 1) * (q 0 - q 1) := by
      intro p q
      simp [bilinear, MP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hMP_sym : MPᵀ = MP := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [MP]
    have hbr : ∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → p ≠ pStar →
        ∃ q : Fin 2 → ℝ, ((q 0 = 1 ∧ q 1 = 0) ∨ (q 0 = 0 ∧ q 1 = 1)) ∧
          bilinear MP p q = |p 0 - p 1| ∧ 0 < bilinear MP p q := by
      intro p hsum hne
      have hdiff : p 0 - p 1 ≠ 0 := by
        intro h0
        apply hne
        ext i; fin_cases i <;> simp [pStar] <;> linarith
      rcases lt_or_gt_of_ne hdiff with hlt | hgt
      · refine ⟨![0, 1], Or.inr ⟨by simp, by simp⟩, ?_, ?_⟩
        · rw [hMP_bil, abs_of_neg hlt]; simp
        · rw [hMP_bil]; simp; linarith
      · refine ⟨![1, 0], Or.inl ⟨by simp, by simp⟩, ?_, ?_⟩
        · rw [hMP_bil, abs_of_pos hgt]; simp
        · rw [hMP_bil]; simp; linarith
    have hmv : ∀ v : Fin 2 → ℝ, MP *ᵥ v = ![v 0 - v 1, v 1 - v 0] := by
      intro v; ext i; fin_cases i <;> simp [MP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    refine ⟨by rw [hMP_bil]; norm_num [pStar],
      fun p _ => by rw [hMP_bil]; norm_num [pStar],
      fun q _ => by rw [hMP_bil]; norm_num [pStar],
      hbr,
      ?_, ?_, ?_, ?_⟩
    · intro p hsum hno
      by_contra hne
      rcases hbr p hsum hne with ⟨q, hq, _, hpos⟩
      have hqsum : q 0 + q 1 = 1 := by
        rcases hq with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith
      linarith [hno q hqsum]
    all_goals
      simp [egStep, simStep, hMP_sym, hmv, totalEnergy, sqNorm, Fin.sum_univ_two]
      norm_num

end TheoryLab.NNSubRiemannian.D37
