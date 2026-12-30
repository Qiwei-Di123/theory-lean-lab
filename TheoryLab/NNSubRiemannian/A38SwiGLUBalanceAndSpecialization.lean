import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A11SoftcapMuPAttnAndSwiGLU
import TheoryLab.NNSubRiemannian.M31NonlinearNFAClosureControl

/-!
# A38 (`A-4` | `A11 × M31`):
# SwiGLU Exact Gate–Value Balance, SiLU Euler Asymmetry & Multi-Feature Specialization Dynamics

Advances `FRAMEWORK.md` **`A-4`** (*"activation identities, symmetric bifurcations & `D35` Stage 1+2
trained 2-layer `z tanh z` feature specialization; open: general deep `SwiGLU` multi-feature
specialization"*), reusing `E03` (`sigmoid`, `silu`), `A11` (`swiglu`, `hasDerivAt_silu_and_floor`),
and `M31` (`exp_decay_of_hasDerivAt`):

1. **`silu_sub_neg_eq_id` & `swiglu_antipodal_pair_eq_mul`**: exact antipodal pairing collapses
   `SwiGLU` onto exact bilinear/quadratic interaction `swiglu u v + swiglu (-u) (-v) = u * v`.
2. **`silu_euler_residual_identity`**: exact non-homogeneity excess
   `z * siluDeriv z - silu z = z² * sigmoid z * (1 - sigmoid z) ≥ 0` (strictly `>` for `z ≠ 0`).
3. **`swiglu_tail_bounds`**: active linearity `z/2 < silu z < z` (`z > 0`) vs. smooth exponential
   suppression `silu z < 0 ∧ |silu z| ≤ |z| e^z` (`z < 0`, no hard dead-ReLU kink).
4. **`swiglu_balance_and_gate_excess_ode`**: for arbitrary width `m`, input dim `d`, sample count
   `N`, weight decay `lam`, and time-varying costate `u(t)`:
   - exact readout–value balance decay `‖w_{v,j}(t)‖² - a_j(t)² = e^{-2 λ t} (‖w_{v,j}(0)‖² - a_j(0)²)`;
   - exact gate–value Euler excess ODE showing gate norm outgrows value norm on positive signals.
5. **`swiglu_multi_feature_specialization`**: for ANY `k, d ≥ 1` and orthonormal features
   `v : Fin k → Fin d → ℝ`, a `2k`-neuron antipodal `SwiGLU` FFN represents `∑_r (a_r s_r²) (v_r · x)²`
   with zero cross-feature interference, exact decoupled `HasDerivAt` gradients, and exact `p = 2`
   per-feature WD balance decay `s_r(t)² - 2 a_r(t)² = e^{-2 λ t} (s_r(0)² - 2 a_r(0)²)`.
6. **`a38_swiglu_witness`**: concrete `k = 2, d = 2` quantitative check.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.A38

/-! ### 1. Exact `SiLU` / `SwiGLU` Identities, Euler Excess & Tail Bounds -/

/-- Exact closed-form derivative of `SiLU`: `silu'(z) = σ(z) (1 + z (1 - σ(z)))`. -/
noncomputable def siluDeriv (z : ℝ) : ℝ :=
  sigmoid z * (1 + z * (1 - sigmoid z))

lemma hasDerivAt_silu' (z : ℝ) : HasDerivAt silu (siluDeriv z) z :=
  hasDerivAt_silu_and_floor.2.2.1 z

lemma sigmoid_add_neg (z : ℝ) : sigmoid z + sigmoid (-z) = 1 := by
  unfold sigmoid
  rw [neg_neg]
  have h1 : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have h2 : 0 < 1 + Real.exp z := by linarith [Real.exp_pos z]
  have he : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
  field_simp [h1.ne', h2.ne']
  linarith

/-- Exact odd–even identity: `silu z - silu (-z) = z` for ALL `z : ℝ`. -/
theorem silu_sub_neg_eq_id (z : ℝ) : silu z - silu (-z) = z := by
  unfold silu
  rw [neg_mul, sub_neg_eq_add, ← mul_add, sigmoid_add_neg, mul_one]

/-- Exact antipodal `SwiGLU` pairing cancels gate non-linearity onto exact bilinear interaction `u v`. -/
theorem swiglu_antipodal_pair_eq_mul (u v : ℝ) :
    swiglu u v + swiglu (-u) (-v) = u * v := by
  unfold swiglu
  rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, silu_sub_neg_eq_id]

/-- Exact `SiLU` Euler residual identity: `z silu'(z) - silu(z) = z² σ(z) (1 - σ(z)) ≥ 0`
(strictly positive for ALL `z ≠ 0`, measuring exact gate non-homogeneity excess). -/
theorem silu_euler_residual_identity (z : ℝ) :
    z * siluDeriv z - silu z = z ^ 2 * sigmoid z * (1 - sigmoid z) ∧
    0 ≤ z * siluDeriv z - silu z ∧
    (z ≠ 0 → 0 < z * siluDeriv z - silu z) := by
  have heq : z * siluDeriv z - silu z = z ^ 2 * sigmoid z * (1 - sigmoid z) := by
    unfold siluDeriv silu; ring
  have hsig := hasDerivAt_silu_and_floor.1 z
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact mul_nonneg (mul_nonneg (sq_nonneg z) hsig.1.le) (by linarith [hsig.2])
  · intro hz
    rw [heq]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hz) hsig.1) (by linarith [hsig.2])

/-- Active near-linearity (`z/2 < silu z < z` for `z > 0`) vs. smooth exponential suppression
(`silu z < 0 ∧ |silu z| ≤ |z| e^z` for `z < 0`, no hard dead-ReLU kink). -/
theorem swiglu_tail_bounds :
    (∀ z : ℝ, 0 < z → z / 2 < silu z ∧ silu z < z) ∧
    (∀ z : ℝ, z < 0 → silu z < 0 ∧ |silu z| ≤ |z| * Real.exp z) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hsig := hasDerivAt_silu_and_floor.1 z
    have hgt_half : (1 / 2 : ℝ) < sigmoid z := by
      unfold sigmoid
      have he : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [one_div]
      exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Real.exp_pos (-z)])).mpr (by linarith)
    unfold silu
    exact ⟨by nlinarith, by nlinarith [hsig.2]⟩
  · have hsig := hasDerivAt_silu_and_floor.1 z
    have hsig_le : sigmoid z ≤ Real.exp z := by
      unfold sigmoid
      have he : Real.exp (-z) ≤ 1 + Real.exp (-z) := by linarith
      calc (1 + Real.exp (-z))⁻¹
          ≤ (Real.exp (-z))⁻¹ := (inv_le_inv₀ (by linarith [Real.exp_pos (-z)]) (Real.exp_pos (-z))).mpr he
        _ = Real.exp z := by rw [← Real.exp_neg, neg_neg]
    unfold silu
    refine ⟨mul_neg_of_neg_of_pos hz hsig.1, ?_⟩
    rw [abs_mul, abs_of_pos hsig.1]
    exact mul_le_mul_of_nonneg_left hsig_le (abs_nonneg z)

/-! ### 2. Full `SwiGLU` Readout–Value Balance Decay & Gate–Value Euler Excess ODE -/

/-- Dot product `∑_k w_k x_k`. -/
def vdot {d : ℕ} (w x : Fin d → ℝ) : ℝ := ∑ k : Fin d, w k * x k

/-- **A38 Theorem 2 (Exact `SwiGLU` Readout–Value Balance Decay & Gate–Value Euler Excess)**:
For ANY width `m`, input dim `d`, sample count `N`, weight decay `lam : ℝ`, and arbitrary
time-varying costate `u : ℝ → Fin N → ℝ` along full `SwiGLU` GD+WD flow:
1. **Exact Readout–Value Balance Decay** (even though `SiLU` is NOT homogeneous!):
   `‖w_{v,j}(t)‖² - a_j(t)² = e^{-2 λ t} (‖w_{v,j}(0)‖² - a_j(0)²)`;
2. **Exact Gate–Value Euler Excess ODE**:
   `d/dt (‖w_{g,j}‖² - ‖w_{v,j}‖²) = -2 λ (‖w_{g,j}‖² - ‖w_{v,j}‖²) + 2 a_j ∑_α u_α z_{v,jα} z_{g,jα}² σ(z_{g,jα})(1 - σ(z_{g,jα}))`! -/
theorem swiglu_balance_and_gate_excess_ode {m d N : ℕ} (lam : ℝ)
    (X : Fin N → Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {Wg Wv : ℝ → Fin m → Fin d → ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α))) t)
    (hWv : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wv s j k)
        (-lam * Wv t j k + a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k) t)
    (hWg : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wg s j k)
        (-lam * Wg t j k +
          a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k) t)
    (j : Fin m) :
    (∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, Wv t j k ^ 2) - a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, Wv 0 j k ^ 2) - a 0 j ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => (∑ k : Fin d, Wg s j k ^ 2) - ∑ k : Fin d, Wv s j k ^ 2)
        (-(2 * lam) * ((∑ k : Fin d, Wg t j k ^ 2) - ∑ k : Fin d, Wv t j k ^ 2) +
          2 * a t j * ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
            (vdot (Wg t j) (X α) ^ 2 * sigmoid (vdot (Wg t j) (X α)) *
              (1 - sigmoid (vdot (Wg t j) (X α))))) t) := by
  have hWv_sq : ∀ t, 0 ≤ t → HasDerivAt (fun s => ∑ k : Fin d, Wv s j k ^ 2)
      (-(2 * lam) * (∑ k : Fin d, Wv t j k ^ 2) +
        2 * a t j * ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α))) t := by
    intro t ht
    have hd : HasDerivAt (fun s => ∑ k : Fin d, Wv s j k ^ 2)
        (∑ k : Fin d, 2 * Wv t j k *
          (-lam * Wv t j k + a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((hWv t ht j k).pow 2).congr_deriv (by
          simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
    refine hd.congr_deriv ?_
    have hcross : ∑ k : Fin d, Wv t j k * (a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k) =
        a t j * ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α)) := by
      calc ∑ k : Fin d, Wv t j k * (a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k)
          = ∑ k : Fin d, ∑ α : Fin N,
              a t j * (u t α * silu (vdot (Wg t j) (X α)) * (Wv t j k * X α k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ α : Fin N, ∑ k : Fin d,
              a t j * (u t α * silu (vdot (Wg t j) (X α)) * (Wv t j k * X α k)) := Finset.sum_comm
        _ = a t j * ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            unfold swiglu vdot
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring
    have hsplit : ∑ k : Fin d, 2 * Wv t j k *
          (-lam * Wv t j k + a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k) =
        -(2 * lam) * (∑ k : Fin d, Wv t j k ^ 2) +
          2 * ∑ k : Fin d, Wv t j k *
            (a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, hcross]; ring
  refine ⟨?_, ?_⟩
  · refine M31.exp_decay_of_hasDerivAt fun t ht => ?_
    have ha_sq : HasDerivAt (fun s => a s j ^ 2)
        (2 * a t j * (-lam * a t j +
          ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α)))) t :=
      ((ha t ht j).pow 2).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
    exact ((hWv_sq t ht).sub ha_sq).congr_deriv (by ring)
  · intro t ht
    have hWg_sq : HasDerivAt (fun s => ∑ k : Fin d, Wg s j k ^ 2)
        (-(2 * lam) * (∑ k : Fin d, Wg t j k ^ 2) +
          2 * a t j * ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
            (vdot (Wg t j) (X α) * siluDeriv (vdot (Wg t j) (X α)))) t := by
      have hd : HasDerivAt (fun s => ∑ k : Fin d, Wg s j k ^ 2)
          (∑ k : Fin d, 2 * Wg t j k *
            (-lam * Wg t j k +
              a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k)) t :=
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          ((hWg t ht j k).pow 2).congr_deriv (by
            simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
      refine hd.congr_deriv ?_
      have hcross : ∑ k : Fin d, Wg t j k *
            (a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k) =
          a t j * ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
            (vdot (Wg t j) (X α) * siluDeriv (vdot (Wg t j) (X α))) := by
        calc ∑ k : Fin d, Wg t j k *
              (a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k)
            = ∑ k : Fin d, ∑ α : Fin N,
                a t j * (u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * (Wg t j k * X α k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ => by ring
          _ = ∑ α : Fin N, ∑ k : Fin d,
                a t j * (u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * (Wg t j k * X α k)) :=
              Finset.sum_comm
          _ = a t j * ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
                (vdot (Wg t j) (X α) * siluDeriv (vdot (Wg t j) (X α))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              unfold vdot
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              ring
      have hsplit : ∑ k : Fin d, 2 * Wg t j k *
            (-lam * Wg t j k +
              a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k) =
          -(2 * lam) * (∑ k : Fin d, Wg t j k ^ 2) +
            2 * ∑ k : Fin d, Wg t j k *
              (a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hcross]; ring
    refine (hWg_sq.sub (hWv_sq t ht)).congr_deriv ?_
    have hdiff : ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
          (vdot (Wg t j) (X α) * siluDeriv (vdot (Wg t j) (X α))) -
        ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α)) =
        ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
          (vdot (Wg t j) (X α) ^ 2 * sigmoid (vdot (Wg t j) (X α)) *
            (1 - sigmoid (vdot (Wg t j) (X α)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have heul := (silu_euler_residual_identity (vdot (Wg t j) (X α))).1
      unfold swiglu
      linear_combination u t α * vdot (Wv t j) (X α) * heul
    linear_combination 2 * a t j * hdiff

/-! ### 3. Multi-Feature Orthogonal Specialization of Paired `SwiGLU` FFNs -/

/-- `2k`-neuron antipodal `SwiGLU` FFN over `k` feature directions `v : Fin k → Fin d → ℝ`. -/
noncomputable def pairedSwiGLU {k d : ℕ} (v : Fin k → Fin d → ℝ) (a s : Fin k → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ r : Fin k, a r *
    (swiglu (s r * vdot (v r) x) (s r * vdot (v r) x) +
      swiglu (-(s r * vdot (v r) x)) (-(s r * vdot (v r) x)))

/-- Multi-feature MSE objective on the orthonormal probe inputs `x = v r`. -/
noncomputable def multiFeatureSwiGLULoss {k d : ℕ} (v : Fin k → Fin d → ℝ)
    (c a s : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin k, (pairedSwiGLU v a s (v r) - c r) ^ 2

/-- **A38 Theorem 3 (Exact `k`-Feature Orthogonal Specialization & Decoupled `SwiGLU` Dynamics)**:
For ANY `k, d : ℕ` and ANY orthonormal feature family `v : Fin k → Fin d → ℝ`:
1. Exact quadratic representation: `pairedSwiGLU v a s x = ∑_r (a_r s_r²) (v_r · x)²`;
2. Zero cross-feature interference: `pairedSwiGLU v a s (v r₀) = a_{r₀} s_{r₀}²`;
3. Exact decoupled `HasDerivAt` gradients of `multiFeatureSwiGLULoss`:
   `∂L/∂a_{r₀} = -s_{r₀}² (c_{r₀} - a_{r₀} s_{r₀}²)`, `∂L/∂s_{r₀} = -2 a_{r₀} s_{r₀} (c_{r₀} - a_{r₀} s_{r₀}²)`;
4. Exact per-feature `p = 2` WD balance decay: `s_{r₀}(t)² - 2 a_{r₀}(t)² = e^{-2 λ t} (s_{r₀}(0)² - 2 a_{r₀}(0)²)`. -/
theorem swiglu_multi_feature_specialization {k d : ℕ} (v : Fin k → Fin d → ℝ)
    (horth : ∀ r₁ r₂ : Fin k, vdot (v r₁) (v r₂) = if r₁ = r₂ then 1 else 0)
    (c a s : Fin k → ℝ) :
    (∀ x : Fin d → ℝ, pairedSwiGLU v a s x = ∑ r : Fin k, (a r * s r ^ 2) * vdot (v r) x ^ 2) ∧
    (∀ r₀ : Fin k, pairedSwiGLU v a s (v r₀) = a r₀ * s r₀ ^ 2) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun ar => multiFeatureSwiGLULoss v c (Function.update a r₀ ar) s)
        (-(s r₀ ^ 2 * (c r₀ - a r₀ * s r₀ ^ 2))) (a r₀)) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun sr => multiFeatureSwiGLULoss v c a (Function.update s r₀ sr))
        (-(2 * a r₀ * s r₀ * (c r₀ - a r₀ * s r₀ ^ 2))) (s r₀)) := by
  have hrep : ∀ (a' s' : Fin k → ℝ) (x : Fin d → ℝ),
      pairedSwiGLU v a' s' x = ∑ r : Fin k, (a' r * s' r ^ 2) * vdot (v r) x ^ 2 := fun a' s' x => by
    unfold pairedSwiGLU
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [swiglu_antipodal_pair_eq_mul]; ring
  have heval : ∀ (a' s' : Fin k → ℝ) (r₀ : Fin k),
      pairedSwiGLU v a' s' (v r₀) = a' r₀ * s' r₀ ^ 2 := fun a' s' r₀ => by
    rw [hrep a' s' (v r₀), Finset.sum_eq_single r₀]
    · simp [horth]
    · intro r _ hr; simp [horth, hr]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  refine ⟨hrep a s, heval a s, ?_, ?_⟩
  · intro r₀
    have hfun : (fun ar => multiFeatureSwiGLULoss v c (Function.update a r₀ ar) s) =
        fun ar => (1 / 2 : ℝ) * ∑ r : Fin k,
          ((if r = r₀ then ar else a r) * s r ^ 2 - c r) ^ 2 := by
      ext ar; unfold multiFeatureSwiGLULoss
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [heval]; by_cases h : r = r₀ <;> simp [h, Function.update]
    rw [hfun]
    have hsum : HasDerivAt
        (fun ar => ∑ r : Fin k, ((if r = r₀ then ar else a r) * s r ^ 2 - c r) ^ 2)
        (∑ r : Fin k, if r = r₀ then 2 * (a r₀ * s r₀ ^ 2 - c r₀) * s r₀ ^ 2 else 0) (a r₀) := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun r _ => ?_
      by_cases h : r = r₀
      · subst h
        simp only [↓reduceIte]
        have hd := (((hasDerivAt_id (a r)).mul_const (s r ^ 2)).sub_const (c r)).pow 2
        refine hd.congr_deriv ?_
        simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
      · simp only [if_neg h]; exact hasDerivAt_const _ _
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    refine hmul.congr_deriv ?_
    rw [Finset.sum_ite_eq' Finset.univ r₀]; simp; ring
  · intro r₀
    have hfun : (fun sr => multiFeatureSwiGLULoss v c a (Function.update s r₀ sr)) =
        fun sr => (1 / 2 : ℝ) * ∑ r : Fin k,
          (a r * (if r = r₀ then sr else s r) ^ 2 - c r) ^ 2 := by
      ext sr; unfold multiFeatureSwiGLULoss
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [heval]; by_cases h : r = r₀ <;> simp [h, Function.update]
    rw [hfun]
    have hsum : HasDerivAt
        (fun sr => ∑ r : Fin k, (a r * (if r = r₀ then sr else s r) ^ 2 - c r) ^ 2)
        (∑ r : Fin k, if r = r₀ then 4 * a r₀ * s r₀ * (a r₀ * s r₀ ^ 2 - c r₀) else 0) (s r₀) := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun r _ => ?_
      by_cases h : r = r₀
      · subst h
        simp only [↓reduceIte]
        have hd := (((hasDerivAt_pow 2 (s r)).const_mul (a r)).sub_const (c r)).pow 2
        refine hd.congr_deriv ?_
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
      · simp only [if_neg h]; exact hasDerivAt_const _ _
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    refine hmul.congr_deriv ?_
    rw [Finset.sum_ite_eq' Finset.univ r₀]; simp; ring

/-- Exact per-feature `p = 2` WD balance decay for paired `SwiGLU` feature dynamics. -/
theorem swiglu_paired_feature_balance_decay {lam : ℝ} {a s R : ℝ → ℝ}
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (-lam * a t + R t * s t ^ 2) t)
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (-lam * s t + 2 * R t * a t * s t) t) :
    ∀ t : ℝ, 0 ≤ t →
      s t ^ 2 - 2 * a t ^ 2 = Real.exp (-(2 * lam) * t) * (s 0 ^ 2 - 2 * a 0 ^ 2) := by
  refine M31.exp_decay_of_hasDerivAt fun t ht => ?_
  have h1 : HasDerivAt (fun τ => s τ ^ 2) (2 * s t * (-lam * s t + 2 * R t * a t * s t)) t :=
    ((hs t ht).pow 2).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  have h2 : HasDerivAt (fun τ => 2 * a τ ^ 2) (4 * a t * (-lam * a t + R t * s t ^ 2)) t :=
    (((ha t ht).pow 2).const_mul 2).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  exact (h1.sub h2).congr_deriv (by ring)

/-! ### 4. Concrete Quantitative Witness (`a38_swiglu_witness`) -/

/-- **A38 Concrete Witness**:
1. Antipodal pairing `swiglu 2 3 + swiglu (-2) (-3) = 6`;
2. Strict `SiLU` Euler excess `0 < 1 * siluDeriv 1 - silu 1`;
3. Active vs. negative tail: `5/2 < silu 5 < 5`, `silu (-5) < 0`, `|silu (-5)| ≤ 5 e^{-5}`;
4. `k = 2, d = 2` orthonormal `SwiGLU` specialization recovering `(1, 2)` with exact descent
   gradients `(-1, -2)` on feature `0` at `(a = (1, 1), s = (1, 1), c = (2, 3))`. -/
theorem a38_swiglu_witness :
    (swiglu 2 3 + swiglu (-2) (-3) = 6) ∧
    (0 < 1 * siluDeriv 1 - silu 1) ∧
    ((5 / 2 : ℝ) < silu 5 ∧ silu 5 < 5 ∧ silu (-5) < 0 ∧ |silu (-5)| ≤ 5 * Real.exp (-5)) ∧
    (let v : Fin 2 → Fin 2 → ℝ := fun r i => if r = i then 1 else 0
     pairedSwiGLU v ![1, 2] ![1, 1] (v 0) = 1 ∧
     pairedSwiGLU v ![1, 2] ![1, 1] (v 1) = 2 ∧
     HasDerivAt (fun ar => multiFeatureSwiGLULoss v ![2, 3] (Function.update ![1, 1] 0 ar) ![1, 1]) (-1) 1 ∧
     HasDerivAt (fun sr => multiFeatureSwiGLULoss v ![2, 3] ![1, 1] (Function.update ![1, 1] 0 sr)) (-2) 1) := by
  refine ⟨by rw [swiglu_antipodal_pair_eq_mul]; norm_num,
    (silu_euler_residual_identity 1).2.2 one_ne_zero,
    ⟨(swiglu_tail_bounds.1 5 (by norm_num)).1,
     (swiglu_tail_bounds.1 5 (by norm_num)).2,
     (swiglu_tail_bounds.2 (-5) (by norm_num)).1,
     by simpa using (swiglu_tail_bounds.2 (-5) (by norm_num)).2⟩, ?_⟩
  intro v
  have horth : ∀ r₁ r₂ : Fin 2, vdot (v r₁) (v r₂) = if r₁ = r₂ then 1 else 0 := fun r₁ r₂ => by
    fin_cases r₁ <;> fin_cases r₂ <;> simp [v, vdot]
  have hspec1 := swiglu_multi_feature_specialization v horth ![2, 3] ![1, 2] ![1, 1]
  have hspec2 := swiglu_multi_feature_specialization v horth ![2, 3] ![1, 1] ![1, 1]
  refine ⟨by simpa using hspec1.2.1 0, by simpa using hspec1.2.1 1, ?_, ?_⟩
  · simpa using (hspec2.2.2.1 0).congr_deriv (by simp; norm_num)
  · simpa using (hspec2.2.2.2 0).congr_deriv (by simp; norm_num)

end TheoryLab.NNSubRiemannian.A38
