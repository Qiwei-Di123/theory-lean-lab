import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# D38 (`D-6` | Level-2 Frontier: True Multi-Step Nonlinear Feature Learning & Circuit Formation):
# 2-Layer Quadratic XOR Phase-Transition ODE, `k`-Sparse Parity Orthonormality,
# 4-Neuron ReLU XOR Circuit & `ℤ_p` Modular-Addition Fourier Circuit

First module in the Level-2 Nonlinear Feature Learning & Circuit Formation frontier (`D-6`).
We prove four foundational circuit-formation and dynamical separation theorems:

1. **`quadratic_xor_loss_noether_and_escape`**:
   - For an arbitrary-width `m` 2-layer quadratic network `f(x₁, x₂) = ∑_j a_j (u_j x₁ + v_j x₂)²`
     under exact population `L²` loss on uniform `x ∈ {-1, +1}²` with XOR target `y = x₁ x₂`:
     exact loss `½(c₀² + (c₂ - 1)²)`, exact partial derivatives via `HasDerivAt`, and exact
     per-neuron **Noether conservation law** `2 a_j(t)² - (u_j(t)² + v_j(t)²) = const` along any
     gradient-flow trajectory (plus `u_j(t)² - v_j(t)² = const` when `c₀ = 0`).
   - Exact `D₄`-symmetric 2-neuron XOR manifold invariance (`a = (α, -α)`, `u = (r, r)`, `v = (r, -r)`),
     balanced cubic-logistic saddle-escape ODE `ṙ = 2 r² (1 - 4 r³)` (`p(t) = 4 r(t)³`), sharp
     **polynomial `Θ(1/r₀)` escape time** `1/(2 r₀) - 1 ≤ T_quad ≤ 1/r₀ - 2` (to `p(T) = 1/2`,
     i.e., `r(T) = 1/2`), contrasted against 2-layer linear logarithmic escape `ṡ = 2 s (1 - s)`
     (`½ log(1/(2 r₀)) ≤ T_lin ≤ log(1/(2 r₀))`), plus **post-threshold exponential convergence**
     `1 - p(t) ≤ (1/2) exp(-(3/2)(t - T))`.

2. **`k_sparse_parity_orthonormality_and_blindness`**:
   - For arbitrary `d : ℕ` and subsets `S, T : Finset (Fin d)` on `{-1, +1}^d`:
     exact character orthonormality `2^{-d} ∑_x χ_S(x) χ_T(x) = δ_{S, T}`,
     exact low-degree / linear blindness (`2^{-d} ∑ (g(x) - χ_S(x))² = 2^{-d} ∑ g(x)² + 1 ≥ 1`
     whenever `g ∈ span{χ_T : T ≠ S}`), and exact `C(d, k)` cardinality of `k`-sparse parities.

3. **`relu_xor_four_neuron_exact_circuit`**:
   - Exact 4-neuron ReLU XOR circuit `ReLU(x₁ + x₂ - 1) + ReLU(-x₁ - x₂ - 1) - ReLU(x₁ - x₂ - 1) - ReLU(-x₁ + x₂ - 1) = x₁ x₂`
     on all 4 corners `{-1, +1}²`, contrasted against exact linear impossibility `xorPopLoss ≥ 1/2`.

4. **`zp_modular_addition_fourier_circuit`**:
   - For every integer `p ≥ 3` and all `a b c : Fin p`:
     - Exact discrete Fourier inversion `∑_{k=0}^{p-1} cos(2π k (a + b - c)/p) = p · 1_{(a+b)%p = c}`
       (proved via pure real telescoping sine-cosine identity, zero complex casts!).
     - Exact 3-phase-shift quadratic-neuron identity
       `∑_{r=0}^2 (cos(α + 2π r/3) + cos(β - 2π r/3))² = 3 + 3 cos(α + β)`.
     - Width-`3(p - 1)` (`< p²`) 2-layer quadratic circuit computing centered modular addition
       `p · 1_{(a+b)%p = c} - 1` identically on all `p³` triples!

5. **`nonlinear_circuits_d38_witness`**:
   - Concrete witnesses: `r₀ = 1/100` (`49 ≤ T_quad ≤ 98` vs `T_lin ≤ log 50 < 4`), `d = 2` XOR linear
     impossibility & 4-neuron ReLU exactness, `d = 4, k = 2` parity family size `6`, and `p = 5`
     modular-addition quadratic circuit (width `12 < 25`, `(2+4)%5 = 1 → 4`, `(2+4)%5 ≠ 3 → -1`).
-/

namespace TheoryLab.NNSubRiemannian.D38

open BigOperators Finset

/-! ### Part 1: 2-Layer Quadratic XOR Loss, Noether Conservation & Saddle-Escape Separation -/

/-- Width-`m` 2-layer quadratic network `f(x₁, x₂) = ∑_j a_j (u_j x₁ + v_j x₂)²`. -/
noncomputable def quadNet {m : ℕ} (a u v : Fin m → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  ∑ j : Fin m, a j * (u j * x₁ + v j * x₂) ^ 2

/-- Constant (bias) Fourier mode `c₀ = ∑_j a_j (u_j² + v_j²)` of a 2-layer quadratic net. -/
noncomputable def quadBias {m : ℕ} (a u v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, a j * ((u j) ^ 2 + (v j) ^ 2)

/-- XOR Fourier mode `c₂ = 2 ∑_j a_j u_j v_j` of a 2-layer quadratic net. -/
noncomputable def quadXorCoeff {m : ℕ} (a u v : Fin m → ℝ) : ℝ :=
  2 * ∑ j : Fin m, a j * u j * v j

/-- Exact population `L²` loss `½ 𝔼[(f(x₁, x₂) - x₁ x₂)²]` over uniform `{-1, +1}²`. -/
noncomputable def xorPopLoss (f : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 8 : ℝ) *
    ((f 1 1 - 1) ^ 2 + (f 1 (-1) + 1) ^ 2 + (f (-1) 1 + 1) ^ 2 + (f (-1) (-1) - 1) ^ 2)

/-- `D₄`-symmetric 2-neuron XOR manifold readout `a = ![α, -α]`. -/
noncomputable def symXorA (α : ℝ) : Fin 2 → ℝ := ![α, -α]

/-- `D₄`-symmetric 2-neuron XOR manifold first weights `u = ![r, r]`. -/
noncomputable def symXorU (r : ℝ) : Fin 2 → ℝ := ![r, r]

/-- `D₄`-symmetric 2-neuron XOR manifold second weights `v = ![r, -r]`. -/
noncomputable def symXorV (r : ℝ) : Fin 2 → ℝ := ![r, -r]

/-- Exact population loss, partial derivatives, per-neuron Noether conservation law, symmetric XOR
manifold invariance, polynomial `Θ(1/r₀)` vs logarithmic `Θ(log(1/r₀))` saddle escape, and
post-threshold exponential convergence. -/
theorem quadratic_xor_loss_noether_and_escape :
    -- (a) Exact population loss formula for arbitrary width m
    (∀ {m : ℕ} (a u v : Fin m → ℝ),
      xorPopLoss (quadNet a u v) =
        (1 / 2 : ℝ) * (quadBias a u v ^ 2 + (quadXorCoeff a u v - 1) ^ 2)) ∧
    -- (b) Exact per-neuron partial derivatives (HasDerivAt)
    (∀ {m : ℕ} (a u v : Fin m → ℝ) (j : Fin m),
      let c0 := quadBias a u v
      let c2 := quadXorCoeff a u v
      HasDerivAt (fun s => xorPopLoss (quadNet (Function.update a j s) u v))
        (c0 * ((u j) ^ 2 + (v j) ^ 2) + 2 * (c2 - 1) * u j * v j) (a j) ∧
      HasDerivAt (fun s => xorPopLoss (quadNet a (Function.update u j s) v))
        (2 * a j * (c0 * u j + (c2 - 1) * v j)) (u j) ∧
      HasDerivAt (fun s => xorPopLoss (quadNet a u (Function.update v j s)))
        (2 * a j * (c0 * v j + (c2 - 1) * u j)) (v j)) ∧
    -- (c) Exact per-neuron Noether conservation law along gradient flow
    (∀ {m : ℕ} (a u v : ℝ → Fin m → ℝ) (j : Fin m),
      (∀ t,
        let c0 := quadBias (a t) (u t) (v t)
        let c2 := quadXorCoeff (a t) (u t) (v t)
        HasDerivAt (fun s => a s j) (-(c0 * ((u t j) ^ 2 + (v t j) ^ 2) + 2 * (c2 - 1) * u t j * v t j)) t ∧
        HasDerivAt (fun s => u s j) (-(2 * a t j * (c0 * u t j + (c2 - 1) * v t j))) t ∧
        HasDerivAt (fun s => v s j) (-(2 * a t j * (c0 * v t j + (c2 - 1) * u t j))) t) →
      (∀ t, 2 * (a t j) ^ 2 - ((u t j) ^ 2 + (v t j) ^ 2) =
        2 * (a 0 j) ^ 2 - ((u 0 j) ^ 2 + (v 0 j) ^ 2)) ∧
      ((∀ t, quadBias (a t) (u t) (v t) = 0) →
        ∀ t, (u t j) ^ 2 - (v t j) ^ 2 = (u 0 j) ^ 2 - (v 0 j) ^ 2)) ∧
    -- (d) D₄-symmetric 2-neuron XOR manifold readout & exact gradient invariance
    (∀ α r : ℝ,
      let a := symXorA α
      let u := symXorU r
      let v := symXorV r
      let g := 4 * α * r ^ 2 - 1
      quadBias a u v = 0 ∧
      quadXorCoeff a u v = 4 * α * r ^ 2 ∧
      xorPopLoss (quadNet a u v) = (1 / 2 : ℝ) * g ^ 2 ∧
      let ga : Fin 2 → ℝ := fun j =>
        quadBias a u v * ((u j) ^ 2 + (v j) ^ 2) + 2 * (quadXorCoeff a u v - 1) * u j * v j
      let gu : Fin 2 → ℝ := fun j =>
        2 * a j * (quadBias a u v * u j + (quadXorCoeff a u v - 1) * v j)
      let gv : Fin 2 → ℝ := fun j =>
        2 * a j * (quadBias a u v * v j + (quadXorCoeff a u v - 1) * u j)
      ga 1 = -ga 0 ∧ gu 0 = gv 0 ∧ gu 1 = gu 0 ∧ gv 1 = -gu 0) ∧
    -- (e) Polynomial Θ(1/r₀) escape for balanced quadratic XOR ODE ṙ = 2 r² (1 - 4 r³)
    (∀ (r : ℝ → ℝ) (r0 T : ℝ),
      0 < r0 → r0 ≤ 1 / 2 → 0 ≤ T → r 0 = r0 → r T = 1 / 2 →
      (∀ t ∈ Set.Icc 0 T, 0 < r t ∧ r t ≤ 1 / 2 ∧
        HasDerivAt r (2 * (r t) ^ 2 * (1 - 4 * (r t) ^ 3)) t) →
      1 / (2 * r0) - 1 ≤ T ∧ T ≤ 1 / r0 - 2) ∧
    -- (f) Logarithmic Θ(log(1/r₀)) escape for linear logistic ODE ṡ = 2 s (1 - s)
    (∀ (s : ℝ → ℝ) (r0 T : ℝ),
      0 < r0 → r0 ≤ 1 / 2 → 0 ≤ T → s 0 = r0 → s T = 1 / 2 →
      (∀ t ∈ Set.Icc 0 T, 0 < s t ∧ s t ≤ 1 / 2 ∧
        HasDerivAt s (2 * s t * (1 - s t)) t) →
      (1 / 2 : ℝ) * Real.log (1 / (2 * r0)) ≤ T ∧ T ≤ Real.log (1 / (2 * r0))) ∧
    -- (g) Post-threshold exponential convergence once r(T) = 1/2
    (∀ (r : ℝ → ℝ) (T t : ℝ),
      T ≤ t → 4 * (r T) ^ 3 = 1 / 2 →
      (∀ τ ∈ Set.Icc T t, 1 / 2 ≤ r τ ∧ 4 * (r τ) ^ 3 ≤ 1 ∧
        HasDerivAt r (2 * (r τ) ^ 2 * (1 - 4 * (r τ) ^ 3)) τ) →
      1 - 4 * (r t) ^ 3 ≤ (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * (t - T))) := by
  have hloss : ∀ {m : ℕ} (a u v : Fin m → ℝ),
      xorPopLoss (quadNet a u v) =
        (1 / 2 : ℝ) * (quadBias a u v ^ 2 + (quadXorCoeff a u v - 1) ^ 2) := by
    intro m a u v
    have h11 : quadNet a u v 1 1 = quadBias a u v + quadXorCoeff a u v := by
      unfold quadNet quadBias quadXorCoeff
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h1m : quadNet a u v 1 (-1) = quadBias a u v - quadXorCoeff a u v := by
      unfold quadNet quadBias quadXorCoeff
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hm1 : quadNet a u v (-1) 1 = quadBias a u v - quadXorCoeff a u v := by
      unfold quadNet quadBias quadXorCoeff
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmm : quadNet a u v (-1) (-1) = quadBias a u v + quadXorCoeff a u v := by
      unfold quadNet quadBias quadXorCoeff
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    unfold xorPopLoss
    rw [h11, h1m, hm1, hmm]
    ring
  refine ⟨hloss, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (b) Exact partial derivatives
    intro m a u v j c0 c2
    have hsum_upd : ∀ (f : Fin m → ℝ → ℝ) (x : Fin m → ℝ),
        ∀ s : ℝ, (∑ k : Fin m, f k (Function.update x j s k)) =
          (∑ k ∈ Finset.univ.erase j, f k (x k)) + f j s := by
      intro f x s
      rw [← Finset.add_sum_erase Finset.univ (fun k => f k (Function.update x j s k)) (Finset.mem_univ j),
        Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    refine ⟨?_, ?_, ?_⟩
    · -- ∂_{a_j} L
      have hc0d : HasDerivAt (fun s => quadBias (Function.update a j s) u v) ((u j) ^ 2 + (v j) ^ 2) (a j) := by
        have heq : (fun s => quadBias (Function.update a j s) u v) =
            fun s => (∑ k ∈ Finset.univ.erase j, a k * ((u k) ^ 2 + (v k) ^ 2)) + s * ((u j) ^ 2 + (v j) ^ 2) := by
          funext s; exact hsum_upd (fun k t => t * ((u k) ^ 2 + (v k) ^ 2)) a s
        rw [heq]
        exact ((hasDerivAt_const (a j) _).add ((hasDerivAt_id (a j)).mul_const _)).congr_deriv (by ring)
      have hc2d : HasDerivAt (fun s => quadXorCoeff (Function.update a j s) u v) (2 * u j * v j) (a j) := by
        have heq : (fun s => quadXorCoeff (Function.update a j s) u v) =
            fun s => 2 * ((∑ k ∈ Finset.univ.erase j, a k * u k * v k) + s * u j * v j) := by
          funext s; unfold quadXorCoeff; congr 1; exact hsum_upd (fun k t => t * u k * v k) a s
        rw [heq]
        have hd : HasDerivAt (fun s => (∑ k ∈ Finset.univ.erase j, a k * u k * v k) + s * (u j * v j))
            (0 + 1 * (u j * v j)) (a j) :=
          (hasDerivAt_const (a j) _).add ((hasDerivAt_id (a j)).mul_const _)
        have hfun : (fun s => 2 * ((∑ k ∈ Finset.univ.erase j, a k * u k * v k) + s * u j * v j)) =
            fun s => 2 * ((∑ k ∈ Finset.univ.erase j, a k * u k * v k) + s * (u j * v j)) := by
          funext s; ring
        rw [hfun]
        exact (hd.const_mul 2).congr_deriv (by ring)
      have htot := ((hc0d.pow 2).add ((hc2d.sub_const 1).pow 2)).const_mul (1 / 2 : ℝ)
      have hfun : (fun s => xorPopLoss (quadNet (Function.update a j s) u v)) =
          fun s => (1 / 2 : ℝ) * (quadBias (Function.update a j s) u v ^ 2 +
            (quadXorCoeff (Function.update a j s) u v - 1) ^ 2) := by
        funext s; exact hloss _ u v
      rw [hfun]
      simp only [Function.update_eq_self] at htot
      exact htot.congr_deriv (by dsimp only [c0, c2]; ring)
    · -- ∂_{u_j} L
      let bRest := ∑ k ∈ Finset.univ.erase j, a k * ((u k) ^ 2 + (v k) ^ 2)
      let xRest := ∑ k ∈ Finset.univ.erase j, a k * u k * v k
      have hc0d : HasDerivAt (fun s => quadBias a (Function.update u j s) v) (2 * a j * u j) (u j) := by
        have heq : (fun s => quadBias a (Function.update u j s) v) =
            fun s => bRest + a j * (s ^ 2 + (v j) ^ 2) := by
          funext s; exact hsum_upd (fun k t => a k * (t ^ 2 + (v k) ^ 2)) u s
        rw [heq]
        have hd : HasDerivAt (fun s : ℝ => bRest + a j * (s ^ 2 + (v j) ^ 2))
            (0 + a j * (2 * (u j) ^ (2 - 1) + 0)) (u j) :=
          (hasDerivAt_const (u j) bRest).add
            (((hasDerivAt_pow 2 (u j)).add (hasDerivAt_const (u j) ((v j) ^ 2))).const_mul (a j))
        exact hd.congr_deriv (by ring)
      have hc2d : HasDerivAt (fun s => quadXorCoeff a (Function.update u j s) v) (2 * a j * v j) (u j) := by
        have heq : (fun s => quadXorCoeff a (Function.update u j s) v) =
            fun s => 2 * (xRest + s * (a j * v j)) := by
          funext s; unfold quadXorCoeff; congr 1
          rw [hsum_upd (fun k t => a k * t * v k) u s]; ring
        rw [heq]
        have hd : HasDerivAt (fun s : ℝ => 2 * (xRest + s * (a j * v j)))
            (2 * (0 + 1 * (a j * v j))) (u j) :=
          ((hasDerivAt_const (u j) xRest).add ((hasDerivAt_id (u j)).mul_const (a j * v j))).const_mul 2
        exact hd.congr_deriv (by ring)
      have htot := ((hc0d.pow 2).add ((hc2d.sub_const 1).pow 2)).const_mul (1 / 2 : ℝ)
      have hfun : (fun s => xorPopLoss (quadNet a (Function.update u j s) v)) =
          fun s => (1 / 2 : ℝ) * (quadBias a (Function.update u j s) v ^ 2 +
            (quadXorCoeff a (Function.update u j s) v - 1) ^ 2) := by
        funext s; exact hloss a _ v
      rw [hfun]
      simp only [Function.update_eq_self] at htot
      exact htot.congr_deriv (by dsimp only [c0, c2]; ring)
    · -- ∂_{v_j} L
      let bRest := ∑ k ∈ Finset.univ.erase j, a k * ((u k) ^ 2 + (v k) ^ 2)
      let xRest := ∑ k ∈ Finset.univ.erase j, a k * u k * v k
      have hc0d : HasDerivAt (fun s => quadBias a u (Function.update v j s)) (2 * a j * v j) (v j) := by
        have heq : (fun s => quadBias a u (Function.update v j s)) =
            fun s => bRest + a j * ((u j) ^ 2 + s ^ 2) := by
          funext s; exact hsum_upd (fun k t => a k * ((u k) ^ 2 + t ^ 2)) v s
        rw [heq]
        have hd : HasDerivAt (fun s : ℝ => bRest + a j * ((u j) ^ 2 + s ^ 2))
            (0 + a j * (0 + 2 * (v j) ^ (2 - 1))) (v j) :=
          (hasDerivAt_const (v j) bRest).add
            (((hasDerivAt_const (v j) ((u j) ^ 2)).add (hasDerivAt_pow 2 (v j))).const_mul (a j))
        exact hd.congr_deriv (by ring)
      have hc2d : HasDerivAt (fun s => quadXorCoeff a u (Function.update v j s)) (2 * a j * u j) (v j) := by
        have heq : (fun s => quadXorCoeff a u (Function.update v j s)) =
            fun s => 2 * (xRest + s * (a j * u j)) := by
          funext s; unfold quadXorCoeff; congr 1
          rw [hsum_upd (fun k t => a k * u k * t) v s]; ring
        rw [heq]
        have hd : HasDerivAt (fun s : ℝ => 2 * (xRest + s * (a j * u j)))
            (2 * (0 + 1 * (a j * u j))) (v j) :=
          ((hasDerivAt_const (v j) xRest).add ((hasDerivAt_id (v j)).mul_const (a j * u j))).const_mul 2
        exact hd.congr_deriv (by ring)
      have htot := ((hc0d.pow 2).add ((hc2d.sub_const 1).pow 2)).const_mul (1 / 2 : ℝ)
      have hfun : (fun s => xorPopLoss (quadNet a u (Function.update v j s))) =
          fun s => (1 / 2 : ℝ) * (quadBias a u (Function.update v j s) ^ 2 +
            (quadXorCoeff a u (Function.update v j s) - 1) ^ 2) := by
        funext s; exact hloss a u _
      rw [hfun]
      simp only [Function.update_eq_self] at htot
      exact htot.congr_deriv (by dsimp only [c0, c2]; ring)
  · -- (c) Per-neuron Noether conservation law
    intro m a u v j hgf
    constructor
    · have hzero : ∀ t, HasDerivAt (fun s => 2 * (a s j) ^ 2 - ((u s j) ^ 2 + (v s j) ^ 2)) 0 t := by
        intro t
        obtain ⟨ha, hu, hv⟩ := hgf t
        exact (((ha.pow 2).const_mul 2).sub ((hu.pow 2).add (hv.pow 2))).congr_deriv (by ring)
      intro t
      exact is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
        (fun s => (hzero s).deriv) t 0
    · intro hbias t
      have hzero : ∀ s, HasDerivAt (fun τ => (u τ j) ^ 2 - (v τ j) ^ 2) 0 s := by
        intro s
        obtain ⟨_, hu, hv⟩ := hgf s
        have hb := hbias s
        exact ((hu.pow 2).sub (hv.pow 2)).congr_deriv (by dsimp only at *; rw [hb]; ring)
      exact is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
        (fun s => (hzero s).deriv) t 0
  · -- (d) D₄-symmetric manifold invariance
    intro α r
    have hb : quadBias (symXorA α) (symXorU r) (symXorV r) = 0 := by
      simp [quadBias, symXorA, symXorU, symXorV, Fin.sum_univ_two]
    have hc : quadXorCoeff (symXorA α) (symXorU r) (symXorV r) = 4 * α * r ^ 2 := by
      simp [quadXorCoeff, symXorA, symXorU, symXorV, Fin.sum_univ_two]; ring
    refine ⟨hb, hc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hloss, hb, hc]; ring
    · rw [hb, hc]; simp only [symXorU, symXorV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hb, hc]; simp only [symXorA, symXorU, symXorV, Matrix.cons_val_zero]
    · rw [hb, hc]; simp only [symXorA, symXorU, symXorV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hb, hc]; simp only [symXorA, symXorU, symXorV, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · -- (e) Quadratic XOR polynomial escape Θ(1/r₀)
    intro r r0 T hr0 hr0_le hT hr_init hr_end hode
    have hg_deriv : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s => -(1 / r s)) (2 * (1 - 4 * (r t) ^ 3)) t := by
      intro t ht
      obtain ⟨hpos, _, hdr⟩ := hode t ht
      have hinv := (hasDerivAt_inv hpos.ne').comp t hdr
      have hneg := hinv.neg
      have hfun : (fun s => -(1 / r s)) = fun s => -(r s)⁻¹ := by funext s; simp
      rw [hfun]
      exact hneg.congr_deriv (by field_simp [hpos.ne'])
    have hd_lo : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s => -(1 / r s) - s) (2 * (1 - 4 * (r t) ^ 3) - 1) t :=
      fun t ht => (hg_deriv t ht).sub (hasDerivAt_id t)
    have hd_hi : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s => -(1 / r s) - 2 * s) (2 * (1 - 4 * (r t) ^ 3) - 2) t :=
      fun t ht => (hg_deriv t ht).sub (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring))
    have hlo_mono : MonotoneOn (fun s => -(1 / r s) - s) (Set.Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
      · exact fun t ht => (hd_lo t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hd_lo t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hd_lo t ht').deriv]
        have hle := (hode t ht').2.1
        have hpos := (hode t ht').1
        have hcube : (r t) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hpos.le hle 3
        linarith
    have hhi_anti : AntitoneOn (fun s => -(1 / r s) - 2 * s) (Set.Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
      · exact fun t ht => (hd_hi t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hd_hi t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hd_hi t ht').deriv]
        have hpos := (hode t ht').1
        have hcube : 0 ≤ (r t) ^ 3 := pow_nonneg hpos.le 3
        linarith
    have h0m : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    have h1 := hlo_mono h0m hTm hT
    have h2 := hhi_anti h0m hTm hT
    dsimp only at h1 h2
    rw [hr_init, hr_end] at h1 h2
    have hlo : 1 / (2 * r0) - 1 ≤ T := by
      have : 1 / r0 - 2 ≤ 2 * T := by linarith
      have hr : 1 / (2 * r0) = (1 / r0) / 2 := by ring
      linarith
    have hhi : T ≤ 1 / r0 - 2 := by linarith
    exact ⟨hlo, hhi⟩
  · -- (f) Linear logistic logarithmic escape Θ(log(1/r₀))
    intro s r0 T hr0 hr0_le hT hs_init hs_end hode
    have hg_deriv : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun τ => Real.log (s τ)) (2 * (1 - s t)) t := by
      intro t ht
      obtain ⟨hpos, _, hds⟩ := hode t ht
      exact ((Real.hasDerivAt_log hpos.ne').comp t hds).congr_deriv (by field_simp [hpos.ne'])
    have hd_lo : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun τ => Real.log (s τ) - τ) (2 * (1 - s t) - 1) t :=
      fun t ht => (hg_deriv t ht).sub (hasDerivAt_id t)
    have hd_hi : ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun τ => Real.log (s τ) - 2 * τ) (2 * (1 - s t) - 2) t :=
      fun t ht => (hg_deriv t ht).sub (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring))
    have hlo_mono : MonotoneOn (fun τ => Real.log (s τ) - τ) (Set.Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
      · exact fun t ht => (hd_lo t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hd_lo t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hd_lo t ht').deriv]
        linarith [(hode t ht').2.1]
    have hhi_anti : AntitoneOn (fun τ => Real.log (s τ) - 2 * τ) (Set.Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
      · exact fun t ht => (hd_hi t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hd_hi t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hd_hi t ht').deriv]
        linarith [(hode t ht').1]
    have h0m : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    have h1 := hlo_mono h0m hTm hT
    have h2 := hhi_anti h0m hTm hT
    dsimp only at h1 h2
    rw [hs_init, hs_end] at h1 h2
    have hlog_eq : Real.log (1 / 2) - Real.log r0 = Real.log (1 / (2 * r0)) := by
      rw [← Real.log_div (by norm_num) hr0.ne']
      congr 1; ring
    constructor <;> linarith
  · -- (g) Post-threshold exponential convergence
    intro r T t hTt hT_val hode
    have hanti : AntitoneOn (fun τ => Real.exp ((3 / 2 : ℝ) * (τ - T)) * (1 - 4 * (r τ) ^ 3))
        (Set.Icc T t) := by
      have hderiv : ∀ τ ∈ Set.Icc T t,
          HasDerivAt (fun s => Real.exp ((3 / 2 : ℝ) * (s - T)) * (1 - 4 * (r s) ^ 3))
            (Real.exp ((3 / 2 : ℝ) * (τ - T)) * (1 - 4 * (r τ) ^ 3) * (3 / 2 - 24 * (r τ) ^ 4)) τ := by
        intro τ hτ
        obtain ⟨_, _, hdr⟩ := hode τ hτ
        have hexp : HasDerivAt (fun s => Real.exp ((3 / 2 : ℝ) * (s - T)))
            (Real.exp ((3 / 2 : ℝ) * (τ - T)) * (3 / 2)) τ := by
          have hl : HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * (s - T)) (3 / 2) τ :=
            (((hasDerivAt_id τ).sub_const T).const_mul (3 / 2)).congr_deriv (by ring)
          exact hl.exp
        have hp : HasDerivAt (fun s => 1 - 4 * (r s) ^ 3) (-(24 * (r τ) ^ 4 * (1 - 4 * (r τ) ^ 3))) τ := by
          have hpow := ((hdr.pow 3).const_mul 4)
          exact ((hasDerivAt_const τ (1 : ℝ)).sub hpow).congr_deriv (by ring)
        exact (hexp.mul hp).congr_deriv (by ring)
      refine antitoneOn_of_deriv_nonpos (convex_Icc T t) ?_ ?_ ?_
      · exact fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt
      · exact fun τ hτ => (hderiv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
      · intro τ hτ
        have hτ' := interior_subset hτ
        rw [(hderiv τ hτ').deriv]
        obtain ⟨hge, hle1, _⟩ := hode τ hτ'
        have hgap : 0 ≤ 1 - 4 * (r τ) ^ 3 := by linarith
        have hr4 : (1 / 16 : ℝ) ≤ (r τ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hge 4
          norm_num at this; exact this
        have hexp_pos : 0 < Real.exp ((3 / 2 : ℝ) * (τ - T)) := Real.exp_pos _
        nlinarith [mul_nonneg hexp_pos.le hgap]
    have hle := hanti ⟨le_rfl, hTt⟩ ⟨hTt, le_rfl⟩ hTt
    dsimp only at hle
    rw [sub_self, mul_zero, Real.exp_zero, one_mul, hT_val] at hle
    have hpos : 0 < Real.exp ((3 / 2 : ℝ) * (t - T)) := Real.exp_pos _
    have hexp_inv : (Real.exp ((3 / 2 : ℝ) * (t - T)))⁻¹ = Real.exp (-(3 / 2 : ℝ) * (t - T)) := by
      rw [← Real.exp_neg]; congr 1; ring
    have hmul : (Real.exp ((3 / 2 : ℝ) * (t - T)))⁻¹ *
        (Real.exp ((3 / 2 : ℝ) * (t - T)) * (1 - 4 * (r t) ^ 3)) ≤
        (Real.exp ((3 / 2 : ℝ) * (t - T)))⁻¹ * (1 - 1 / 2) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hexp_inv] at hmul
    linarith

/-! ### Part 2: General `k`-Sparse Parity Orthonormality & Low-Degree Blindness -/

/-- Sign map `{false, true} → {+1, -1}`. -/
noncomputable def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- Boolean Fourier / parity character `χ_S(x) = ∏_{i ∈ S} x_i` on `{-1, +1}^d`. -/
noncomputable def parityChar {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, if i ∈ S then bitSign (x i) else 1

/-- Symmetric difference of index subsets. -/
def symmDiffSet {d : ℕ} (S T : Finset (Fin d)) : Finset (Fin d) :=
  (S \ T) ∪ (T \ S)

/-- Bit-flip involution at coordinate `i₀`. -/
def flipBitEquiv {d : ℕ} (i0 : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun x := Function.update x i0 (!x i0)
  invFun x := Function.update x i0 (!x i0)
  left_inv x := by
    funext i
    by_cases h : i = i0
    · subst h; simp
    · simp [h]
  right_inv x := by
    funext i
    by_cases h : i = i0
    · subst h; simp
    · simp [h]

/-- Exact orthonormality of Boolean parity characters on `{-1, +1}^d`, exact low-degree / linear
blindness (`L²` loss `= 𝔼[g²] + 1 ≥ 1`), and exact `C(d, k)` cardinality of `k`-sparse parities. -/
theorem k_sparse_parity_orthonormality_and_blindness {d : ℕ} :
    -- (a) Character product law χ_S χ_T = χ_{S △ T}
    (∀ (S T : Finset (Fin d)) (x : Fin d → Bool),
      parityChar S x * parityChar T x = parityChar (symmDiffSet S T) x) ∧
    -- (b) Exact orthonormality 2^{-d} ∑_x χ_S(x) χ_T(x) = δ_{S, T}
    (∀ S T : Finset (Fin d),
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, parityChar S x * parityChar T x =
        if S = T then 1 else 0) ∧
    -- (c) Exact low-degree / linear blindness on any span excluding S
    (∀ (S : Finset (Fin d)) (F : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      S ∉ F →
      let g := fun x => ∑ T ∈ F, c T * parityChar T x
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2 =
        ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x) ^ 2 + 1 ∧
      1 ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2) ∧
    -- (d) Exact C(d, k) count of k-sparse parities
    (∀ k : ℕ, (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card = Nat.choose d k) := by
  have hprod : ∀ (S T : Finset (Fin d)) (x : Fin d → Bool),
      parityChar S x * parityChar T x = parityChar (symmDiffSet S T) x := by
    intro S T x
    unfold parityChar
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      cases hxi : x i <;> simp [symmDiffSet, bitSign, hS, hT]
  have hsum_zero : ∀ D : Finset (Fin d), D.Nonempty →
      ∑ x : Fin d → Bool, parityChar D x = 0 := by
    intro D ⟨i0, hi0⟩
    have hneg : ∀ x : Fin d → Bool, parityChar D (flipBitEquiv i0 x) = -parityChar D x := by
      intro x
      unfold parityChar
      rw [← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ D then bitSign (flipBitEquiv i0 x i) else 1)
            (Finset.mem_univ i0),
          ← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ D then bitSign (x i) else 1)
            (Finset.mem_univ i0)]
      have hrest : (∏ i ∈ Finset.univ.erase i0, if i ∈ D then bitSign (flipBitEquiv i0 x i) else 1) =
          ∏ i ∈ Finset.univ.erase i0, if i ∈ D then bitSign (x i) else 1 := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
        simp [flipBitEquiv, hne]
      rw [hrest]
      have hbit : (if i0 ∈ D then bitSign (flipBitEquiv i0 x i0) else 1) =
          -(if i0 ∈ D then bitSign (x i0) else 1) := by
        cases hxi : x i0 <;> simp [hi0, flipBitEquiv, bitSign, hxi]
      rw [hbit]; ring
    have heq : ∑ x : Fin d → Bool, parityChar D x = -∑ x : Fin d → Bool, parityChar D x := by
      calc
        ∑ x : Fin d → Bool, parityChar D x
            = ∑ x : Fin d → Bool, parityChar D (flipBitEquiv i0 x) :=
                (Equiv.sum_comp (flipBitEquiv i0) (parityChar D)).symm
        _ = ∑ x : Fin d → Bool, -parityChar D x := Finset.sum_congr rfl fun x _ => hneg x
        _ = -∑ x : Fin d → Bool, parityChar D x := by rw [Finset.sum_neg_distrib]
    linarith
  have horth : ∀ S T : Finset (Fin d),
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, parityChar S x * parityChar T x =
        if S = T then 1 else 0 := by
    intro S T
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by
      simp
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    simp_rw [hprod S T]
    by_cases hST : S = T
    · subst hST
      have hemp : symmDiffSet S S = ∅ := by ext i; simp [symmDiffSet]
      rw [hemp, if_pos rfl]
      have h1 : ∀ x : Fin d → Bool, parityChar ∅ x = 1 := fun x => by simp [parityChar]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      exact inv_mul_cancel₀ h2ne
    · rw [if_neg hST]
      have hne : (symmDiffSet S T).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hST; ext i
        have hi := Finset.ext_iff.mp h i
        simp only [symmDiffSet, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty, iff_false] at hi
        tauto
      rw [hsum_zero _ hne, mul_zero]
  refine ⟨hprod, horth, ?_, fun k => by simp [Finset.card_powersetCard]⟩
  · -- (c) Low-degree / linear blindness
    intro S F c hSnot g
    have hsqS : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (parityChar S x) ^ 2 = 1 := by
      have := horth S S
      simp only [↓reduceIte] at this
      simpa only [sq] using this
    have hcross : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, g x * parityChar S x = 0 := by
      have hexp : ∑ x : Fin d → Bool, g x * parityChar S x =
          ∑ T ∈ F, c T * ∑ x : Fin d → Bool, parityChar T x * parityChar S x := by
        dsimp only [g]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hexp, Finset.mul_sum]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hne : T ≠ S := fun h => hSnot (h ▸ hT)
      have ho := horth T S
      rw [if_neg hne] at ho
      rw [show ((2 : ℝ) ^ d)⁻¹ * (c T * ∑ x, parityChar T x * parityChar S x) =
        c T * (((2 : ℝ) ^ d)⁻¹ * ∑ x, parityChar T x * parityChar S x) by ring, ho, mul_zero]
    have hsplit : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2 =
        ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x) ^ 2 -
          2 * (((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, g x * parityChar S x) +
          ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (parityChar S x) ^ 2 := by
      have hexp : ∀ x, (g x - parityChar S x) ^ 2 =
          (g x) ^ 2 - 2 * (g x * parityChar S x) + (parityChar S x) ^ 2 := fun x => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have heq : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2 =
        ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x) ^ 2 + 1 := by
      rw [hsplit, hcross, hsqS]; ring
    have hnn : 0 ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact ⟨heq, by linarith⟩

/-! ### Part 3: Exact 4-Neuron ReLU XOR Circuit vs Linear Impossibility -/

/-- ReLU activation `max z 0`. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

/-- Exact 4-neuron 2-layer ReLU XOR circuit. -/
noncomputable def reluXor (x₁ x₂ : ℝ) : ℝ :=
  relu (x₁ + x₂ - 1) + relu (-x₁ - x₂ - 1) - relu (x₁ - x₂ - 1) - relu (-x₁ + x₂ - 1)

/-- The 4-neuron ReLU circuit computes XOR `x₁ x₂` exactly on `{-1, +1}²`, whereas every affine
linear predictor `w₀ + w₁ x₁ + w₂ x₂` suffers exact population `L²` loss `≥ 1/2`. -/
theorem relu_xor_four_neuron_exact_circuit :
    (∀ x₁ x₂ : ℝ, (x₁ = 1 ∨ x₁ = -1) → (x₂ = 1 ∨ x₂ = -1) → reluXor x₁ x₂ = x₁ * x₂) ∧
    (∀ w₀ w₁ w₂ : ℝ,
      xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂) =
        (1 / 2 : ℝ) * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + 1) ∧
      (1 / 2 : ℝ) ≤ xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂)) := by
  constructor
  · intro x₁ x₂ hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;>
      simp [reluXor, relu] <;> norm_num
  · intro w₀ w₁ w₂
    have heq : xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂) =
        (1 / 2 : ℝ) * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + 1) := by
      unfold xorPopLoss; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    nlinarith [sq_nonneg w₀, sq_nonneg w₁, sq_nonneg w₂]

/-! ### Part 4: Exact `ℤ_p` Modular-Addition Fourier Trigonometric Circuit -/

/-- Width-`3(p - 1)` 2-layer quadratic Fourier circuit for centered modular addition on `ℤ_p`. -/
noncomputable def fourierQuadModAdd (p : ℕ) (a b c : Fin p) : ℝ :=
  ∑ k ∈ Finset.Ico 1 p,
    ((1 / 3 : ℝ) *
      (∑ r : Fin 3,
        (Real.cos (2 * Real.pi * (k : ℝ) * (a.val : ℝ) / p + 2 * Real.pi * (r.val : ℝ) / 3) +
         Real.cos (2 * Real.pi * (k : ℝ) * (b.val : ℝ) / p -
           2 * Real.pi * (k : ℝ) * (c.val : ℝ) / p - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2) - 1)

/-- Exact discrete Fourier inversion on `ℤ_p`, exact 3-phase-shift quadratic-neuron cosine identity,
and exact width-`3(p - 1)` (`< p²`) representation of centered modular addition for ALL `p ≥ 3`. -/
theorem zp_modular_addition_fourier_circuit {p : ℕ} (hp : 3 ≤ p) :
    -- (a) Exact real discrete Fourier inversion
    (∀ a b c : Fin p,
      ∑ k : Fin p, Real.cos (2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) =
        if (a.val + b.val) % p = c.val then (p : ℝ) else 0) ∧
    -- (b) Exact 3-phase-shift quadratic-neuron identity
    (∀ α β : ℝ,
      ∑ r : Fin 3,
        (Real.cos (α + 2 * Real.pi * (r.val : ℝ) / 3) +
         Real.cos (β - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 =
        3 + 3 * Real.cos (α + β)) ∧
    -- (c) Exact width-3(p-1) 2-layer quadratic circuit for centered modular addition on all p³ triples
    (∀ a b c : Fin p,
      fourierQuadModAdd p a b c =
        (if (a.val + b.val) % p = c.val then (p : ℝ) else 0) - 1) ∧
    -- (d) Strictly sub-quadratic width 3(p-1) < p² (for p ≥ 3)
    3 * (p - 1) < p * p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos_4pi3 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    rw [this, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]; ring
  have hsin_4pi3 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    rw [this, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]; ring
  have h3phase : ∀ α β : ℝ,
      ∑ r : Fin 3,
        (Real.cos (α + 2 * Real.pi * (r.val : ℝ) / 3) +
         Real.cos (β - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 =
        3 + 3 * Real.cos (α + β) := by
    intro α β
    rw [Fin.sum_univ_three]
    have h0 : 2 * Real.pi * ((0 : Fin 3).val : ℝ) / 3 = 0 := by norm_num
    have h1 : 2 * Real.pi * ((1 : Fin 3).val : ℝ) / 3 = 2 * Real.pi / 3 := by norm_num
    have h2 : 2 * Real.pi * ((2 : Fin 3).val : ℝ) / 3 = 4 * Real.pi / 3 := by
      simp only [Fin.val_two]; norm_cast; ring
    rw [h0, h1, h2, add_zero, sub_zero,
      Real.cos_add α (2 * Real.pi / 3), Real.cos_sub β (2 * Real.pi / 3),
      Real.cos_add α (4 * Real.pi / 3), Real.cos_sub β (4 * Real.pi / 3),
      hcos_2pi3, hsin_2pi3, hcos_4pi3, hsin_4pi3, Real.cos_add α β]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hα : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hβ : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
    nlinarith [hsq3, hα, hβ]
  have hf_inv : ∀ a b c : Fin p,
      ∑ k : Fin p, Real.cos (2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) =
        if (a.val + b.val) % p = c.val then (p : ℝ) else 0 := by
    intro a b c
    let m : ℤ := (a.val : ℤ) + b.val - c.val
    let θ : ℝ := 2 * Real.pi * (m : ℝ) / p
    have hm_cast : ((a.val : ℝ) + b.val - c.val) = (m : ℝ) := by dsimp only [m]; push_cast; ring
    have hsum_range : ∑ k : Fin p, Real.cos (2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) =
        ∑ k ∈ Finset.range p, Real.cos ((k : ℝ) * θ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => Real.cos ((k : ℝ) * θ))]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; dsimp only [θ]; rw [hm_cast]; ring
    rw [hsum_range]
    have hdvd_iff : (p : ℤ) ∣ m ↔ (a.val + b.val) % p = c.val := by
      have hc_lt : c.val < p := c.isLt
      constructor
      · intro ⟨q, hq⟩
        have heq : (a.val + b.val : ℤ) = (c.val : ℤ) + (p : ℤ) * q := by dsimp only [m] at hq; linarith
        have hmod : ((a.val + b.val : ℤ) % (p : ℤ)) = (c.val : ℤ) := by
          rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hc_lt)]
        exact_mod_cast hmod
      · intro hmod
        refine ⟨((a.val + b.val) / p : ℕ), ?_⟩
        have hdiv := Nat.div_add_mod (a.val + b.val) p
        rw [hmod] at hdiv
        dsimp only [m]; omega
    by_cases hcond : (a.val + b.val) % p = c.val
    · rw [if_pos hcond]
      rcases hdvd_iff.mpr hcond with ⟨q, hq⟩
      have hterm : ∀ k ∈ Finset.range p, Real.cos ((k : ℝ) * θ) = 1 := by
        intro k _
        have harg : (k : ℝ) * θ = 0 + ((k : ℤ) * q : ℤ) * (2 * Real.pi) := by
          dsimp only [θ]
          have hqR : (m : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
          rw [hqR]; push_cast; field_simp [hp_pos.ne']
          ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [if_neg hcond]
      have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        rcases h0 with ⟨q, hq⟩
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hm_eq : (m : ℝ) = (p : ℝ) * (q : ℝ) := by
          dsimp only [θ] at hq
          have h1 : (m : ℝ) / p * Real.pi = (q : ℝ) * Real.pi := by
            rw [hq]; ring
          have h2 : (m : ℝ) / p = (q : ℝ) := mul_right_cancel₀ hpi_ne h1
          exact ((div_eq_iff hp_pos.ne').mp h2).trans (mul_comm _ _)
        have hm_int : m = (p : ℤ) * q := by exact_mod_cast hm_eq
        exact hcond (hdvd_iff.mp ⟨q, hm_int⟩)
      have htele : 2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range p, Real.cos ((k : ℝ) * θ) =
          Real.sin ((p : ℝ) * θ - θ / 2) - Real.sin (-(θ / 2)) := by
        rw [Finset.mul_sum]
        have hstep : ∀ k : ℕ,
            2 * Real.sin (θ / 2) * Real.cos ((k : ℝ) * θ) =
              Real.sin (((k + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((k : ℝ) * θ - θ / 2) := by
          intro k
          have hA : ((k + 1 : ℕ) : ℝ) * θ - θ / 2 = (k : ℝ) * θ + θ / 2 := by push_cast; ring
          rw [hA, Real.sin_add, Real.sin_sub]; ring
        simp_rw [hstep]
        rw [Finset.sum_range_sub (fun k : ℕ => Real.sin ((k : ℝ) * θ - θ / 2)) p]
        simp
      have hpθ : (p : ℝ) * θ - θ / 2 = -(θ / 2) + (m : ℤ) * (2 * Real.pi) := by
        dsimp only [θ]; field_simp [hp_pos.ne']; ring
      rw [hpθ, Real.sin_add_int_mul_two_pi, sub_self] at htele
      have h2s_ne : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
      exact (mul_eq_zero.mp htele).resolve_left h2s_ne
  refine ⟨hf_inv, h3phase, ?_, ?_⟩
  · -- (c) Exact width-3(p-1) quadratic Fourier circuit
    intro a b c
    have hsplit : ∑ k : Fin p,
        Real.cos (2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) =
        1 + ∑ k ∈ Finset.Ico 1 p,
          Real.cos (2 * Real.pi * (k : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => Real.cos (2 * Real.pi * (k : ℝ) * ((a.val : ℝ) + b.val - c.val) / p))]
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    have hcircuit_eq : fourierQuadModAdd p a b c =
        ∑ k ∈ Finset.Ico 1 p,
          Real.cos (2 * Real.pi * (k : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) := by
      unfold fourierQuadModAdd
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h3phase]
      have harg :
          2 * Real.pi * (k : ℝ) * (a.val : ℝ) / p +
            (2 * Real.pi * (k : ℝ) * (b.val : ℝ) / p - 2 * Real.pi * (k : ℝ) * (c.val : ℝ) / p) =
          2 * Real.pi * (k : ℝ) * ((a.val : ℝ) + b.val - c.val) / p := by ring
      rw [harg]; ring
    rw [hcircuit_eq]
    have htot := hf_inv a b c
    linarith
  · -- (d) 3(p-1) < p² for p ≥ 3
    let q := p - 1
    have hq : 2 ≤ q := by omega
    have hp_eq : p = q + 1 := by omega
    change 3 * q < p * p
    rw [hp_eq]; nlinarith

/-! ### Part 5: Concrete Numerical Witnesses -/

/-- Concrete witnesses for D38:
- `r₀ = 1/100`: quadratic XOR escape satisfies `49 ≤ T_quad ≤ 98` vs linear `T_lin ≤ log 50 < 4`;
- `d = 2` XOR linear loss `≥ 1/2` vs exact 4-neuron ReLU XOR;
- `d = 4, k = 2` mutually orthogonal parity family has cardinality `6`;
- `p = 5` modular-addition quadratic Fourier circuit (width `12 < 25`): `(2 + 4) % 5 = 1 → 4`,
  `(2 + 4) % 5 ≠ 3 → -1`. -/
theorem nonlinear_circuits_d38_witness :
    -- (a) Polynomial vs logarithmic saddle escape at r₀ = 1/100
    (1 / (2 * (1 / 100 : ℝ)) - 1 = 49 ∧
     1 / (1 / 100 : ℝ) - 2 = 98 ∧
     Real.log (1 / (2 * (1 / 100 : ℝ))) < 4) ∧
    -- (b) Linear XOR lower bound & exact 4-neuron ReLU XOR on all 4 corners
    ((∀ w₀ w₁ w₂ : ℝ, (1 / 2 : ℝ) ≤ xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂)) ∧
     reluXor 1 1 = 1 ∧ reluXor 1 (-1) = -1 ∧ reluXor (-1) 1 = -1 ∧ reluXor (-1) (-1) = 1) ∧
    -- (c) d = 4, k = 2 parity family count = 6
    (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).card = 6 ∧
    -- (d) p = 5 modular-addition quadratic Fourier circuit (width 12 < 25)
    (3 * (5 - 1) = 12 ∧ 12 < 5 * 5 ∧
     fourierQuadModAdd 5 ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩ = 4 ∧
     fourierQuadModAdd 5 ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have harg : (1 : ℝ) / (2 * (1 / 100 : ℝ)) = 50 := by norm_num
    rw [harg, Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4]
    have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    norm_num at hpow
    linarith
  · refine ⟨fun w₀ w₁ w₂ => (relu_xor_four_neuron_exact_circuit.2 w₀ w₁ w₂).2,
      by simp [reluXor, relu]; norm_num,
      by simp [reluXor, relu]; norm_num,
      by simp [reluXor, relu]; norm_num,
      by simp [reluXor, relu]; norm_num⟩
  · simp [Finset.card_powersetCard]; decide
  · have hz := (zp_modular_addition_fourier_circuit (p := 5) (by omega)).2.2.1
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have h := hz ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩
      norm_num at h; exact h
    · have h := hz ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩
      norm_num at h; exact h

end TheoryLab.NNSubRiemannian.D38
