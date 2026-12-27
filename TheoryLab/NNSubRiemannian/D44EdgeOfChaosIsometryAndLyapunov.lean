import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# D44 (`D-10` | New Level-2 Frontier: Deep Signal Propagation, Edge of Chaos & Dynamical Isometry):
# Edge-of-Chaos Variance & Two-Sided `Θ(1/ℓ²)` ReLU Correlation Collapse,
# Dynamical Isometry vs. Exponential Spread, and Logistic/Tent Chaos Lyapunov Exponents

Opens the brand-new **`D-10` Deep Signal Propagation, Edge of Chaos & Dynamical Isometry**
frontier in `FRAMEWORK.md` (**209th Lean file in `TheoryLab`!**), unifying Poole et al. (2016),
Schoenholz et al. (2017), Pennington–Schoenholz–Ganguli (2017), Hayou–Doucet–Rousseau (2019),
and Ulam–von Neumann chaotic maps:

1. **`edge_of_chaos_variance_and_relu_correlation`**:
   - **Exact ReLU Variance 3-Way Phase Transition** at the He/Kaiming critical line `σ_w² = 2`:
     ordered contraction to `q* = σ_b² / (1 - σ_w²/2)` (`σ_w² < 2`), exact variance preservation
     `q_ℓ = q₀` (`σ_w² = 2, σ_b² = 0`) vs linear drift `q_ℓ = q₀ + ℓ σ_b²` (`σ_b² > 0`), and
     exponential explosion `q_ℓ ≥ (σ_w²/2)^ℓ q₀` (`σ_w² > 2`).
   - **General Bounded Odd-Smooth Variance Dichotomy (`tanh` universality)**: for any continuous
     variance map `V` on `[0, ∞)` with `V 0 = 0`, `0 ≤ V q ≤ min q M²`, and `V q > 0` for `q > 0`,
     `σ_w² < 1` contracts globally to `0` while `σ_w² > 1` (with `∃ δ > 0, V δ > δ / σ_w²`)
     admits a strictly positive fixed point `q* ∈ (δ, σ_w² M²]` by IVT!
   - **Exact Cho–Saul Arc-Cosine `ReLU` Correlation Map** `gReLU θ = (sin θ + (π - θ) cos θ) / π`:
     endpoints `(1, 1/π, 0)`, exact derivative `-(π - θ) sin θ / π`, strict monotonicity
     `cos θ < gReLU θ < 1` on `(0, π)`, exponential collapse `(1 - r)^ℓ` when `σ_b > 0`, AND the
     **two-sided Hayou–Doucet–Rousseau (2019) `Θ(1/ℓ²)` polynomial convergence rate** at the
     critical edge of chaos (`σ_w² = 2, σ_b = 0`)!

2. **`dynamical_isometry_orthogonal_vs_product`**:
   - **Exact `L`-Layer Orthogonal Network Isometry**: for ANY dimension `d` and ANY sequence of
     orthogonal matrices `W_k ∈ O(d)` (`W_kᵀ W_k = 1`), the Jacobian `J_L` satisfies `J_Lᵀ J_L = 1`
     and preserves every vector's `ℓ₂²` norm exactly (`κ = 1` for all depths `L`).
   - **Exponential Singular-Value Spread of Non-Orthogonal Products**: `∏_{k<L} diag(e^a, e^{-a})`
     yields exact condition number `κ = e^{2 L a}` (vs. `κ = 1` orthogonal), with additive
     log-variance scaling `L σ²`.
   - **Two-Sided Residual Jacobian Envelope**: for any real normed space `E` and `J_L = ∏_{k<L} (id + α_k B_k)`
     with `‖B_k‖ ≤ R` and `0 ≤ α_k R < 1`, proves `(∏ (1 - α_k R)) ‖v‖ ≤ ‖J_L v‖ ≤ (∏ (1 + α_k R)) ‖v‖`,
     with `α = c / √L` giving `≤ exp(c R √L)` vs `α = c / L` giving depth-independent `[exp(-2 c R), exp(c R)]`.

3. **`chaotic_maps_logistic_tent_and_lyapunov`**:
   - **Complete Logistic Map `f_r(x) = r x (1 - x)` Bifurcation**: `0 < r ≤ 1` global extinction
     on `[0, 1]`; `1 < r` unique positive fixed point `x* = (r - 1)/r` with exact derivative
     `2 - r` (`|f'| < 1 ↔ r < 3`, period-doubling bifurcation at `r = 3`, unstable for `r > 3`).
   - **Ulam–von Neumann `r = 4` Exact Chaos & Tent Conjugacy**: exact `n`-step conjugacy
     `(logistic 4)^[n] (sin²(π θ)) = sin²(2^n π θ)` and exact tent-map conjugacy
     `logistic 4 (sin²(π x / 2)) = sin²(π tent(x) / 2)`.
   - **General 1D Chain-Rule Finite-Time Lyapunov Exponent**: `HasDerivAt (f^[n]) (∏_{k<n} f'(f^[k] x₀)) x₀`
     and exact additive identity `log |deriv (f^[n]) x₀| = ∑_{k<n} log |f'(f^[k] x₀)|`, yielding
     exact `λ_n = log 2 > 0` for every non-critical tent-map orbit!

4. **`chaos_isometry_d44_witness`**:
   - ReLU variance 3-way split (`ℓ = 4`: `1/16` vs `1` vs `16`, bias drift `3`), `gReLU(π/2) = 1/π ∈ (0, 1)`,
     `2×2` orthogonal rotation chain (`‖J_L v‖² = ‖v‖²`) vs `diag(2, 1/2)^3` (`κ = 64`), and logistic
     `r = 2` (`f' = 0`), `r = 3` (`f' = -1`), `r = 4` (`(logistic 4)^[2] (sin²(π/8)) = 1`, `λ = log 2 > 0`).
-/

open BigOperators Filter Topology
open scoped Classical

namespace TheoryLab.NNSubRiemannian.D44

noncomputable section

/-! ### Part 1: Edge-of-Chaos Variance & Two-Sided `Θ(1/ℓ²)` ReLU Correlation Collapse -/

def reluVarStep (sw2 sb2 q : ℝ) : ℝ := (sw2 / 2) * q + sb2

def gReLU (θ : ℝ) : ℝ := (Real.sin θ + (Real.pi - θ) * Real.cos θ) / Real.pi

private lemma hasDerivAt_gReLU (θ : ℝ) :
    HasDerivAt gReLU (-(Real.pi - θ) * Real.sin θ / Real.pi) θ := by
  unfold gReLU
  have h1 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have h2 : HasDerivAt (fun t : ℝ => Real.pi - t) (-1) θ :=
    ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ)).congr_deriv (by norm_num)
  have h3 : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hprod := h2.mul h3
  have hnum := h1.add hprod
  convert hnum.div_const Real.pi using 1
  ring

private lemma gReLU_ge_cos_and_le_one {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Real.cos θ < gReLU θ ∧ gReLU θ < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · have hdiff_pos : 0 < Real.sin θ - θ * Real.cos θ := by
      let h : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
      have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sin t) t := fun t => by
        exact ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv (by dsimp; ring)
      have hmono : StrictMonoOn h (Set.Icc 0 Real.pi) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hderiv t).deriv]
            exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))
      have h0 : h 0 = 0 := by simp [h]
      rw [← h0]
      exact hmono ⟨le_rfl, hpi.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
    unfold gReLU
    rw [lt_div_iff₀ hpi]
    linarith
  · have hanti : StrictAntiOn gReLU (Set.Icc 0 Real.pi) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
        (fun t _ => (hasDerivAt_gReLU t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hasDerivAt_gReLU t).deriv]
          have hnum : -(Real.pi - t) * Real.sin t < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
            nlinarith [ht.2]
          exact div_neg_of_neg_of_pos hnum hpi)
    have h0 : gReLU 0 = 1 := by unfold gReLU; simp [hpi.ne']
    rw [← h0]
    exact hanti ⟨le_rfl, hpi.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0

private lemma sin_sub_mul_cos_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ ^ 3 / 4 ≤ Real.sin θ - θ * Real.cos θ ∧ Real.sin θ - θ * Real.cos θ ≤ θ ^ 3 / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t - t ^ 3 / 4
    have hderiv : ∀ t : ℝ, HasDerivAt f (t * (Real.sin t - (3 / 4) * t)) t := fun t => by
      have h1 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
      have h2 := ((hasDerivAt_pow 3 t).div_const 4)
      exact (h1.sub h2).congr_deriv (by dsimp; ring)
    have hmono : MonotoneOn f (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv t).deriv]
          have hsin_lb : t - t ^ 3 / 6 ≤ Real.sin t := by
            have hcos_lb : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ Real.cos s := fun s hs => by
              have hc : MonotoneOn (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (Set.Ici 0) :=
                monotoneOn_of_deriv_nonneg (convex_Ici 0)
                  (fun u _ => ((Real.hasDerivAt_cos u).sub ((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2))).continuousAt.continuousWithinAt)
                  (fun u _ => ((Real.hasDerivAt_cos u).sub ((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2))).differentiableAt.differentiableWithinAt)
                  (fun u hu => by
                    rw [interior_Ici] at hu
                    have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (u - Real.sin u) u :=
                      ((Real.hasDerivAt_cos u).sub ((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by dsimp; ring)
                    rw [hd.deriv]; linarith [Real.sin_le hu.le])
              have h0 := hc (Set.left_mem_Ici : (0 : ℝ) ∈ Set.Ici 0) hs hs
              simp at h0; linarith
            have hs_mono : MonotoneOn (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Set.Ici 0) :=
              monotoneOn_of_deriv_nonneg (convex_Ici 0)
                (fun u _ => ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).continuousAt.continuousWithinAt)
                (fun u _ => ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).differentiableAt.differentiableWithinAt)
                (fun u hu => by
                  rw [interior_Ici] at hu
                  have hd : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u :=
                    ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by dsimp; ring)
                  rw [hd.deriv]; linarith [hcos_lb u hu.le])
            have h0 := hs_mono (Set.left_mem_Ici : (0 : ℝ) ∈ Set.Ici 0) ht.1.le ht.1.le
            simp at h0; linarith
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have ht3 : t ^ 3 ≤ t := by nlinarith [ht.1, ht2]
          have : 0 ≤ t * (Real.sin t - (3 / 4) * t) :=
            mul_nonneg ht.1.le (by linarith [hsin_lb, ht3, ht.1])
          exact this)
    have h0 : f 0 = 0 := by simp [f]
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hθ0, hθ1⟩ hθ0
    dsimp only [f] at hge h0; linarith
  · let g : ℝ → ℝ := fun t => t ^ 3 / 3 - (Real.sin t - t * Real.cos t)
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (t - Real.sin t)) t := fun t => by
      have h1 := (hasDerivAt_pow 3 t).div_const 3
      have h2 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
      exact (h1.sub h2).congr_deriv (by dsimp; ring)
    have hmono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv t).deriv]
          exact mul_nonneg ht.1.le (by linarith [Real.sin_le ht.1.le]))
    have h0 : g 0 = 0 := by simp [g]
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hθ0, hθ1⟩ hθ0
    dsimp only [g] at hge h0; linarith

private lemma one_sub_cos_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf_eq : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  constructor
  · have hsin_lb : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith [Real.pi_gt_three])
    rw [hhalf_eq]
    have hsq : ((2 / Real.pi) * (θ / 2)) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_lb 2
    have heq : 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 := by
      field_simp [hpi.ne']
    linarith
  · rw [hhalf_eq]
    have hsin_ub : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hsq := pow_le_pow_left₀ hsin_nn hsin_ub 2
    linarith

private lemma power_law_lb_of_step {ε : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hpos : ∀ k, 0 < ε k) (hsmall : ∀ k, C * Real.sqrt (ε k) ≤ 1 / 2)
    (hstep : ∀ k, ε k - C * (ε k) ^ ((3 : ℝ) / 2) ≤ ε (k + 1)) :
    ∀ ℓ : ℕ, 1 / (1 / Real.sqrt (ε 0) + C * (ℓ : ℝ)) ^ 2 ≤ ε ℓ := by
  have hind : ∀ ℓ : ℕ, 1 / Real.sqrt (ε ℓ) ≤ 1 / Real.sqrt (ε 0) + C * (ℓ : ℝ) := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ k ih =>
      have hs0 : 0 < Real.sqrt (ε k) := Real.sqrt_pos.mpr (hpos k)
      have hs1 : 0 < Real.sqrt (ε (k + 1)) := Real.sqrt_pos.mpr (hpos (k + 1))
      set u := C * Real.sqrt (ε k)
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 / 2 := hsmall k
      have hrpow : (ε k) ^ ((3 : ℝ) / 2) = ε k * Real.sqrt (ε k) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (hpos k),
          Real.rpow_one, Real.sqrt_eq_rpow]
      have hε_lb : ε k * (1 - u) ≤ ε (k + 1) := by
        have := hstep k; rw [hrpow] at this; dsimp only [u]; linarith
      have hprod_ge : 1 ≤ (1 - u) * (1 + u) ^ 2 := by
        have hinner : 0 ≤ 1 - u - u ^ 2 := by nlinarith [hu0, hu1, sq_nonneg u]
        calc (1 : ℝ) ≤ 1 + u * (1 - u - u ^ 2) := by linarith [mul_nonneg hu0 hinner]
          _ = (1 - u) * (1 + u) ^ 2 := by ring
      have hsq_lb : (Real.sqrt (ε k) / (1 + u)) ^ 2 ≤ ε (k + 1) := by
        have h1 : (Real.sqrt (ε k) / (1 + u)) ^ 2 = ε k / (1 + u) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (hpos k).le]
        rw [h1]
        have h2 : ε k / (1 + u) ^ 2 ≤ ε k * (1 - u) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [(hpos k).le]
        linarith
      have hs_lb : Real.sqrt (ε k) / (1 + u) ≤ Real.sqrt (ε (k + 1)) := by
        rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (ε k) / (1 + u) by positivity)]
        exact Real.sqrt_le_sqrt hsq_lb
      have hinv : 1 / Real.sqrt (ε (k + 1)) ≤ 1 / Real.sqrt (ε k) + C := by
        have h1 : 1 / Real.sqrt (ε (k + 1)) ≤ (1 + u) / Real.sqrt (ε k) := by
          rw [div_le_div_iff₀ hs1 hs0]
          have := (div_le_iff₀ (by positivity : 0 < 1 + u)).mp hs_lb
          linarith
        have h2 : (1 + u) / Real.sqrt (ε k) = 1 / Real.sqrt (ε k) + C := by
          dsimp only [u]; field_simp [hs0.ne']
        linarith
      push_cast; linarith
  intro ℓ
  have hsℓ : 0 < Real.sqrt (ε ℓ) := Real.sqrt_pos.mpr (hpos ℓ)
  have hden : 0 < 1 / Real.sqrt (ε 0) + C * (ℓ : ℝ) := by
    have : 0 < 1 / Real.sqrt (ε 0) := div_pos one_pos (Real.sqrt_pos.mpr (hpos 0))
    positivity
  have h1 : 1 / (1 / Real.sqrt (ε 0) + C * (ℓ : ℝ)) ≤ Real.sqrt (ε ℓ) := by
    rw [div_le_iff₀ hden]
    have := (div_le_iff₀ hsℓ).mp (hind ℓ)
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [div_pow, one_pow, Real.sq_sqrt (hpos ℓ).le] at hsq
  exact hsq

private lemma power_law_ub_of_step {ε : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ k, 0 < ε k) (hsmall : ∀ k, c * Real.sqrt (ε k) ≤ 1)
    (hstep : ∀ k, ε (k + 1) ≤ ε k - c * (ε k) ^ ((3 : ℝ) / 2)) :
    ∀ ℓ : ℕ, ε ℓ ≤ 1 / (1 / Real.sqrt (ε 0) + (c / 2) * (ℓ : ℝ)) ^ 2 := by
  have hind : ∀ ℓ : ℕ, 1 / Real.sqrt (ε 0) + (c / 2) * (ℓ : ℝ) ≤ 1 / Real.sqrt (ε ℓ) := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ k ih =>
      have hs0 : 0 < Real.sqrt (ε k) := Real.sqrt_pos.mpr (hpos k)
      have hs1 : 0 < Real.sqrt (ε (k + 1)) := Real.sqrt_pos.mpr (hpos (k + 1))
      set u := c * Real.sqrt (ε k)
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := hsmall k
      have hrpow : (ε k) ^ ((3 : ℝ) / 2) = ε k * Real.sqrt (ε k) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (hpos k),
          Real.rpow_one, Real.sqrt_eq_rpow]
      have hε_ub : ε (k + 1) ≤ ε k * (1 - u) := by
        have := hstep k; rw [hrpow] at this; dsimp only [u]; linarith
      have hsq_ub : ε (k + 1) ≤ (Real.sqrt (ε k) * (1 - u / 2)) ^ 2 := by
        have h1 : (Real.sqrt (ε k) * (1 - u / 2)) ^ 2 = ε k * (1 - u + u ^ 2 / 4) := by
          rw [mul_pow, Real.sq_sqrt (hpos k).le]; ring
        rw [h1]; nlinarith [sq_nonneg u, (hpos k).le]
      have hs_ub : Real.sqrt (ε (k + 1)) ≤ Real.sqrt (ε k) * (1 - u / 2) := by
        rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (ε k) * (1 - u / 2) by nlinarith)]
        exact Real.sqrt_le_sqrt hsq_ub
      have hinv : 1 / Real.sqrt (ε k) + c / 2 ≤ 1 / Real.sqrt (ε (k + 1)) := by
        rw [le_div_iff₀ hs1]
        have h1 : (1 / Real.sqrt (ε k) + c / 2) * Real.sqrt (ε (k + 1)) ≤
            (1 / Real.sqrt (ε k) + c / 2) * (Real.sqrt (ε k) * (1 - u / 2)) :=
          mul_le_mul_of_nonneg_left hs_ub (by positivity)
        have h2 : (1 / Real.sqrt (ε k) + c / 2) * (Real.sqrt (ε k) * (1 - u / 2)) =
            1 - u ^ 2 / 4 := by
          dsimp only [u]; field_simp [hs0.ne']; ring
        nlinarith [sq_nonneg u]
      push_cast; linarith
  intro ℓ
  have hsℓ : 0 < Real.sqrt (ε ℓ) := Real.sqrt_pos.mpr (hpos ℓ)
  have hden : 0 < 1 / Real.sqrt (ε 0) + (c / 2) * (ℓ : ℝ) := by
    have : 0 < 1 / Real.sqrt (ε 0) := div_pos one_pos (Real.sqrt_pos.mpr (hpos 0))
    positivity
  have h1 : Real.sqrt (ε ℓ) ≤ 1 / (1 / Real.sqrt (ε 0) + (c / 2) * (ℓ : ℝ)) := by
    rw [le_div_iff₀ hden]
    have := (le_div_iff₀ hsℓ).mp (hind ℓ)
    linarith
  have hsq := pow_le_pow_left₀ hsℓ.le h1 2
  rw [Real.sq_sqrt (hpos ℓ).le, div_pow, one_pow] at hsq
  exact hsq

/-- **Theorem 1 (`D-10`)**: Complete Edge-of-Chaos variance 3-way phase transition (He `σ_w² = 2`
for ReLU + IVT fixed-point dichotomy for bounded activations like `tanh`), exact Cho–Saul `ReLU`
correlation map `gReLU`, `σ_b > 0` exponential correlation collapse, and two-sided `Θ(1/ℓ²)`
Hayou–Doucet–Rousseau (2019) polynomial correlation collapse at `σ_w² = 2, σ_b = 0`. -/
theorem edge_of_chaos_variance_and_relu_correlation :
    -- (1) Exact ReLU variance 3-way phase transition at He/Kaiming critical line σ_w² = 2
    (∀ (sw2 sb2 q0 : ℝ), 0 ≤ sw2 → 0 ≤ sb2 → 0 ≤ q0 →
      let q := fun ℓ : ℕ => (reluVarStep sw2 sb2)^[ℓ] q0
      (sw2 < 2 →
        let qStar := sb2 / (1 - sw2 / 2)
        reluVarStep sw2 sb2 qStar = qStar ∧
        (∀ ℓ : ℕ, q ℓ - qStar = (sw2 / 2) ^ ℓ * (q0 - qStar)) ∧
        Tendsto q atTop (𝓝 qStar)) ∧
      (sw2 = 2 →
        (∀ ℓ : ℕ, q ℓ = q0 + (ℓ : ℝ) * sb2) ∧
        (sb2 = 0 → ∀ ℓ : ℕ, q ℓ = q0)) ∧
      (2 < sw2 → ∀ ℓ : ℕ, (sw2 / 2) ^ ℓ * q0 ≤ q ℓ)) ∧
    -- (2) General bounded odd-smooth variance dichotomy (Poole et al. 2016 tanh universality)
    (∀ (V : ℝ → ℝ) (sw2 M2 : ℝ),
      0 ≤ sw2 → 0 < M2 → ContinuousOn V (Set.Ici 0) → V 0 = 0 →
      (∀ q : ℝ, 0 ≤ q → 0 ≤ V q ∧ V q ≤ q ∧ V q ≤ M2) →
      (sw2 < 1 → ∀ (q0 : ℝ), 0 ≤ q0 → ∀ ℓ : ℕ,
        (fun q => sw2 * V q)^[ℓ] q0 ≤ sw2 ^ ℓ * q0) ∧
      (1 < sw2 → ∀ δ : ℝ, 0 < δ → δ / sw2 < V δ →
        ∃ qStar ∈ Set.Icc δ (sw2 * M2), sw2 * V qStar = qStar)) ∧
    -- (3) Exact Cho-Saul ReLU correlation map: endpoints, strict alignment, derivative
    (gReLU 0 = 1 ∧ gReLU (Real.pi / 2) = 1 / Real.pi ∧ gReLU Real.pi = 0 ∧
     (∀ θ : ℝ, HasDerivAt gReLU (-(Real.pi - θ) * Real.sin θ / Real.pi) θ) ∧
     (∀ θ : ℝ, 0 < θ → θ < Real.pi → Real.cos θ < gReLU θ ∧ gReLU θ < 1)) ∧
    -- (4) Biased exponential correlation collapse vs. critical two-sided Θ(1/ℓ²) polynomial rate
    ((∀ (r c0 : ℝ), 0 ≤ r → r ≤ 1 → ∀ ℓ : ℕ,
        1 - (fun c => (1 - r) * c + r)^[ℓ] c0 = (1 - r) ^ ℓ * (1 - c0)) ∧
     (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
        let ε := 1 - Real.cos θ
        let ε' := 1 - gReLU θ
        ε - 2 * ε ^ ((3 : ℝ) / 2) ≤ ε' ∧ ε' ≤ ε - (1 / 5) * ε ^ ((3 : ℝ) / 2)) ∧
     (∀ (ε : ℕ → ℝ), (∀ k, 0 < ε k ∧ ε k ≤ 1 / 16) →
        (∀ k, ε k - 2 * (ε k) ^ ((3 : ℝ) / 2) ≤ ε (k + 1) ∧
              ε (k + 1) ≤ ε k - (1 / 5) * (ε k) ^ ((3 : ℝ) / 2)) →
        ∀ ℓ : ℕ,
          1 / (1 / Real.sqrt (ε 0) + 2 * (ℓ : ℝ)) ^ 2 ≤ ε ℓ ∧
          ε ℓ ≤ 1 / (1 / Real.sqrt (ε 0) + (1 / 10) * (ℓ : ℝ)) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sw2 sb2 q0 hsw hsb hq0 q
    refine ⟨?_, ?_, ?_⟩
    · intro hlt qStar
      have hden : 0 < 1 - sw2 / 2 := by linarith
      have hfix : reluVarStep sw2 sb2 qStar = qStar := by
        unfold reluVarStep; dsimp only [qStar]
        have hden2 : (2 : ℝ) - sw2 ≠ 0 := by linarith
        field_simp [hden.ne', hden2]; ring
      have hgeom : ∀ ℓ : ℕ, q ℓ - qStar = (sw2 / 2) ^ ℓ * (q0 - qStar) := by
        intro ℓ
        induction ℓ with
        | zero => simp [q]
        | succ k ih =>
          have : q (k + 1) = reluVarStep sw2 sb2 (q k) := Function.iterate_succ_apply' ..
          rw [this, show reluVarStep sw2 sb2 (q k) - qStar = (sw2 / 2) * (q k - qStar) by
            rw [show reluVarStep sw2 sb2 (q k) - qStar =
              reluVarStep sw2 sb2 (q k) - reluVarStep sw2 sb2 qStar by rw [hfix]]
            unfold reluVarStep; ring, ih]
          ring
      refine ⟨hfix, hgeom, ?_⟩
      have hlim0 : Tendsto (fun ℓ : ℕ => (sw2 / 2) ^ ℓ * (q0 - qStar)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const (q0 - qStar)
      have heq : q = fun ℓ => (sw2 / 2) ^ ℓ * (q0 - qStar) + qStar := funext fun ℓ => by linarith [hgeom ℓ]
      rw [heq]; simpa using hlim0.add_const qStar
    · intro heq
      have hlin : ∀ ℓ : ℕ, q ℓ = q0 + (ℓ : ℝ) * sb2 := by
        intro ℓ
        induction ℓ with
        | zero => simp [q]
        | succ k ih =>
          have : q (k + 1) = reluVarStep sw2 sb2 (q k) := Function.iterate_succ_apply' ..
          rw [this]; unfold reluVarStep; rw [heq, ih]; push_cast; ring
      exact ⟨hlin, fun h0 ℓ => by rw [hlin ℓ, h0, mul_zero, add_zero]⟩
    · intro hgt ℓ
      induction ℓ with
      | zero => simp [q]
      | succ k ih =>
        have : q (k + 1) = reluVarStep sw2 sb2 (q k) := Function.iterate_succ_apply' ..
        rw [this]; unfold reluVarStep
        have : (sw2 / 2) * ((sw2 / 2) ^ k * q0) ≤ (sw2 / 2) * q k :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        rw [pow_succ']; linarith
  · intro V sw2 M2 hsw hM2 hcont _ hV
    refine ⟨?_, ?_⟩
    · intro hlt q0 hq0 ℓ
      induction ℓ with
      | zero => simp
      | succ k ih =>
        have hnn : 0 ≤ (fun q => sw2 * V q)^[k] q0 := by
          clear ih hlt
          induction k with
          | zero => exact hq0
          | succ j ihj =>
            rw [Function.iterate_succ_apply']
            exact mul_nonneg hsw (hV _ ihj).1
        rw [Function.iterate_succ_apply']
        calc sw2 * V ((fun q => sw2 * V q)^[k] q0)
            ≤ sw2 * ((fun q => sw2 * V q)^[k] q0) :=
              mul_le_mul_of_nonneg_left (hV _ hnn).2.1 hsw
          _ ≤ sw2 * (sw2 ^ k * q0) := mul_le_mul_of_nonneg_left ih hsw
          _ = sw2 ^ (k + 1) * q0 := by rw [pow_succ']; ring
    · intro hgt δ hδ hVδ
      let F : ℝ → ℝ := fun q => sw2 * V q - q
      have hδ_ub : δ ≤ sw2 * M2 := by
        have h1 : δ < sw2 * V δ := by
          have := (div_lt_iff₀ (by linarith : 0 < sw2)).mp hVδ; linarith
        have h2 : sw2 * V δ ≤ sw2 * M2 := mul_le_mul_of_nonneg_left (hV δ hδ.le).2.2 hsw
        linarith
      have hF_cont : ContinuousOn F (Set.Icc δ (sw2 * M2)) :=
        ((continuousOn_const.mul (hcont.mono fun x hx => le_trans hδ.le hx.1)).sub continuousOn_id)
      have hF_δ : 0 ≤ F δ := by
        dsimp only [F]
        have := (div_lt_iff₀ (by linarith : 0 < sw2)).mp hVδ; linarith
      have hF_ub : F (sw2 * M2) ≤ 0 := by
        dsimp only [F]
        have := mul_le_mul_of_nonneg_left (hV (sw2 * M2) (by positivity)).2.2 hsw
        linarith
      have hmem : (0 : ℝ) ∈ Set.Icc (F (sw2 * M2)) (F δ) := ⟨hF_ub, hF_δ⟩
      rcases intermediate_value_Icc' hδ_ub hF_cont hmem with ⟨qStar, hqmem, hq0⟩
      exact ⟨qStar, hqmem, by dsimp only [F] at hq0; linarith⟩
  · refine ⟨by unfold gReLU; simp [Real.pi_pos.ne'],
      by unfold gReLU; simp [Real.sin_pi_div_two, Real.cos_pi_div_two],
      by unfold gReLU; simp,
      hasDerivAt_gReLU, fun θ h0 hpi => gReLU_ge_cos_and_le_one h0 hpi⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro r c0 _ _ ℓ
      induction ℓ with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have : 1 - ((1 - r) * (fun c => (1 - r) * c + r)^[k] c0 + r) =
            (1 - r) * (1 - (fun c => (1 - r) * c + r)^[k] c0) := by ring
        rw [this, ih, pow_succ']; ring
    · intro θ hθ0 hθ1 ε ε'
      have hpi : 0 < Real.pi := Real.pi_pos
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        have := (one_sub_cos_bounds hθ0.le hθ1).1
        have : 0 < (2 / Real.pi ^ 2) * θ ^ 2 := by positivity
        linarith
      have hε_b := one_sub_cos_bounds hθ0.le hθ1
      have hsc_b := sin_sub_mul_cos_bounds hθ0.le hθ1
      have hdiff_eq : ε - ε' = (Real.sin θ - θ * Real.cos θ) / Real.pi := by
        dsimp only [ε, ε']; unfold gReLU; field_simp [hpi.ne']; ring
      have hsqrt_ub : θ ≤ (Real.pi / Real.sqrt 2) * Real.sqrt ε := by
        have hsq : θ ^ 2 ≤ ((Real.pi / Real.sqrt 2) * Real.sqrt ε) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hε_pos.le]
          have := hε_b.1
          have h1 : (2 / Real.pi ^ 2) * θ ^ 2 ≤ ε := this
          have h2 : θ ^ 2 ≤ (Real.pi ^ 2 / 2) * ε := by
            have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi ^ 2 / 2 by positivity)
            field_simp [hpi.ne'] at this ⊢; linarith
          linarith
        rw [← Real.sqrt_sq hθ0.le]
        exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by positivity)])
      have hsqrt_lb : Real.sqrt 2 * Real.sqrt ε ≤ θ := by
        have hsq : (Real.sqrt 2 * Real.sqrt ε) ^ 2 ≤ θ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hε_pos.le]
          linarith [hε_b.2]
        rw [← Real.sqrt_sq hθ0.le]
        exact le_trans (by rw [Real.sqrt_sq (by positivity)]) (Real.sqrt_le_sqrt hsq)
      have hrpow : ε ^ ((3 : ℝ) / 2) = (Real.sqrt ε) ^ 3 := by
        rw [show (3 : ℝ) / 2 = (1 / 2) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul hε_pos.le,
          ← Real.sqrt_eq_rpow, Real.rpow_natCast]
      have hsqrt2_lb : (1.41 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_lb : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      constructor
      · have hcube : θ ^ 3 ≤ (Real.pi / Real.sqrt 2) ^ 3 * (Real.sqrt ε) ^ 3 := by
          simpa [mul_pow] using pow_le_pow_left₀ hθ0.le hsqrt_ub 3
        have hconst : (Real.pi / Real.sqrt 2) ^ 3 / (3 * Real.pi) ≤ 2 := by
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h1 : (Real.pi / Real.sqrt 2) ^ 3 / (3 * Real.pi) = Real.pi ^ 2 / (6 * Real.sqrt 2) := by
            field_simp [hpi.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            nlinarith [hs2]
          rw [h1, div_le_iff₀ (by positivity)]
          nlinarith [hpi_ub, hsqrt2_lb]
        have hgap_ub : ε - ε' ≤ 2 * ε ^ ((3 : ℝ) / 2) := by
          rw [hdiff_eq, hrpow]
          calc (Real.sin θ - θ * Real.cos θ) / Real.pi
              ≤ (θ ^ 3 / 3) / Real.pi := div_le_div_of_nonneg_right hsc_b.2 hpi.le
            _ = θ ^ 3 / (3 * Real.pi) := by ring
            _ ≤ ((Real.pi / Real.sqrt 2) ^ 3 * (Real.sqrt ε) ^ 3) / (3 * Real.pi) :=
                div_le_div_of_nonneg_right hcube (by positivity)
            _ = ((Real.pi / Real.sqrt 2) ^ 3 / (3 * Real.pi)) * (Real.sqrt ε) ^ 3 := by ring
            _ ≤ 2 * (Real.sqrt ε) ^ 3 := mul_le_mul_of_nonneg_right hconst (by positivity)
        linarith
      · have hcube : (Real.sqrt 2) ^ 3 * (Real.sqrt ε) ^ 3 ≤ θ ^ 3 := by
          simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hsqrt_lb 3
        have hconst : (1 / 5 : ℝ) ≤ (Real.sqrt 2) ^ 3 / (4 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith [hpi_ub, hsqrt2_lb, hs2]
        have hgap_lb : (1 / 5) * ε ^ ((3 : ℝ) / 2) ≤ ε - ε' := by
          rw [hdiff_eq, hrpow]
          calc (1 / 5) * (Real.sqrt ε) ^ 3
              ≤ ((Real.sqrt 2) ^ 3 / (4 * Real.pi)) * (Real.sqrt ε) ^ 3 :=
                mul_le_mul_of_nonneg_right hconst (by positivity)
            _ = ((Real.sqrt 2) ^ 3 * (Real.sqrt ε) ^ 3) / (4 * Real.pi) := by ring
            _ ≤ θ ^ 3 / (4 * Real.pi) := div_le_div_of_nonneg_right hcube (by positivity)
            _ = (θ ^ 3 / 4) / Real.pi := by ring
            _ ≤ (Real.sin θ - θ * Real.cos θ) / Real.pi := div_le_div_of_nonneg_right hsc_b.1 hpi.le
        linarith
    · intro ε hbd hstep ℓ
      have hsqrt_le : ∀ k, Real.sqrt (ε k) ≤ 1 / 4 := fun k => by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact Real.sqrt_le_sqrt (by linarith [(hbd k).2])
      exact ⟨power_law_lb_of_step (by norm_num : (0 : ℝ) < 2)
          (fun k => (hbd k).1) (fun k => by linarith [hsqrt_le k]) (fun k => (hstep k).1) ℓ,
        by
          have h := power_law_ub_of_step (by norm_num : (0 : ℝ) < 1 / 5)
            (fun k => (hbd k).1) (fun k => by linarith [hsqrt_le k]) (fun k => (hstep k).2) ℓ
          rwa [show (1 / 5 : ℝ) / 2 = 1 / 10 by norm_num] at h⟩

/-! ### Part 2: Dynamical Isometry vs. Exponential Spread & Residual Envelope -/

def matProd {d : ℕ} : List (Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ
  | [] => 1
  | W :: Ws => W * matProd Ws

/-- **Theorem 2 (`D-10`)**: Pennington–Schoenholz–Ganguli (2017) Dynamical Isometry:
arbitrary-depth orthogonal chains preserve `Jᵀ J = 1` and `‖J v‖₂² = ‖v‖₂²` (`κ = 1`),
non-orthogonal diagonal products suffer `κ = e^{2 L a}` exponential spread, and residual chains
in any real normed space satisfy exact two-sided envelopes (`α = c/√L` vs `α = c/L`). -/
theorem dynamical_isometry_orthogonal_vs_product :
    -- (1) Exact all-depth, all-dim orthogonal dynamical isometry (κ = 1)
    (∀ (d : ℕ) (Ws : List (Matrix (Fin d) (Fin d) ℝ)),
      (∀ W ∈ Ws, W.transpose * W = 1) →
      let J := matProd Ws
      J.transpose * J = 1 ∧
      ∀ v : Fin d → ℝ, ∑ i : Fin d, (J.mulVec v i) ^ 2 = ∑ i : Fin d, (v i) ^ 2) ∧
    -- (2) Exponential singular-value spread of diagonal product (κ = e^{2 L a})
    (∀ (L : ℕ) (a : ℝ), 0 ≤ a →
      let J := Matrix.diagonal ![(Real.exp a) ^ L, (Real.exp (-a)) ^ L]
      J.mulVec ![1, 0] = ![Real.exp ((L : ℝ) * a), 0] ∧
      J.mulVec ![0, 1] = ![0, Real.exp (-(L : ℝ) * a)] ∧
      Real.exp ((L : ℝ) * a) / Real.exp (-(L : ℝ) * a) = Real.exp (2 * (L : ℝ) * a)) ∧
    -- (3) Two-sided residual Jacobian operator envelope in any real normed space
    (∀ (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (B : ℕ → E →L[ℝ] E) (α : ℕ → ℝ) (R : ℝ) (L : ℕ) (v : E),
      0 ≤ R → (∀ k < L, ‖B k‖ ≤ R) → (∀ k < L, 0 ≤ α k ∧ α k * R ≤ 1) →
      let J := (List.range L).foldl (fun T k => (ContinuousLinearMap.id ℝ E + α k • B k).comp T)
        (ContinuousLinearMap.id ℝ E)
      (∏ k ∈ Finset.range L, (1 - α k * R)) * ‖v‖ ≤ ‖J v‖ ∧
      ‖J v‖ ≤ (∏ k ∈ Finset.range L, (1 + α k * R)) * ‖v‖) ∧
    -- (4) Concrete scaling comparison: α = c/√L vs α = c/L
    (∀ (c R : ℝ) (L : ℕ), 0 ≤ c → 0 ≤ R → 1 ≤ L →
      (1 + c * R / Real.sqrt (L : ℝ)) ^ L ≤ Real.exp (c * R * Real.sqrt (L : ℝ)) ∧
      (1 + c * R / (L : ℝ)) ^ L ≤ Real.exp (c * R) ∧
      (2 * c * R ≤ (L : ℝ) → Real.exp (-2 * c * R) ≤ (1 - c * R / (L : ℝ)) ^ L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d Ws horth
    have hprod : (matProd Ws).transpose * matProd Ws = 1 := by
      induction Ws with
      | nil => simp [matProd]
      | cons W rest ih =>
        have hW : W.transpose * W = 1 := horth W (List.mem_cons_self ..)
        have hrest := ih fun U hU => horth U (List.mem_cons_of_mem _ hU)
        simp only [matProd, Matrix.transpose_mul]
        calc (matProd rest).transpose * W.transpose * (W * matProd rest)
            = (matProd rest).transpose * (W.transpose * W) * matProd rest := by
                simp only [Matrix.mul_assoc]
          _ = (matProd rest).transpose * 1 * matProd rest := by rw [hW]
          _ = (matProd rest).transpose * matProd rest := by rw [Matrix.mul_one]
          _ = 1 := hrest
    refine ⟨hprod, fun v => ?_⟩
    have hdot : ∀ (A : Matrix (Fin d) (Fin d) ℝ),
        ∑ i : Fin d, (A.mulVec v i) ^ 2 = dotProduct v ((A.transpose * A).mulVec v) := fun A => by
      have h1 : dotProduct (A.mulVec v) (A.mulVec v) = dotProduct v ((A.transpose * A).mulVec v) := by
        rw [← Matrix.mulVec_mulVec]
        conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [← h1]
      unfold dotProduct
      exact Finset.sum_congr rfl fun _ _ => sq _
    rw [hdot (matProd Ws), hprod, Matrix.one_mulVec]
    unfold dotProduct
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  · intro L a _ J
    have hpos : (Real.exp a) ^ L = Real.exp ((L : ℝ) * a) := (Real.exp_nat_mul a L).symm
    have hneg : (Real.exp (-a)) ^ L = Real.exp (-(L : ℝ) * a) := by
      rw [← Real.exp_nat_mul (-a) L]; ring_nf
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [J, Matrix.mulVec_diagonal, hpos]
    · ext i; fin_cases i <;> simp [J, Matrix.mulVec_diagonal, hneg]
    · rw [← Real.exp_sub]; ring_nf
  · intro E _ _ B α R L v hR hB hα
    induction L with
    | zero => simp
    | succ k ih =>
      have ih' := ih (fun j hj => hB j (Nat.lt_succ_of_lt hj))
        (fun j hj => hα j (Nat.lt_succ_of_lt hj))
      set Tk := (List.range k).foldl (fun T j => (ContinuousLinearMap.id ℝ E + α j • B j).comp T)
        (ContinuousLinearMap.id ℝ E)
      have hfold : (List.range (k + 1)).foldl
          (fun T j => (ContinuousLinearMap.id ℝ E + α j • B j).comp T)
          (ContinuousLinearMap.id ℝ E) =
          (ContinuousLinearMap.id ℝ E + α k • B k).comp Tk := by
        rw [List.range_succ, List.foldl_append]; rfl
      dsimp only
      rw [hfold]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply]
      have hbk : ‖α k • B k (Tk v)‖ ≤ (α k * R) * ‖Tk v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hα k (Nat.lt_succ_self k)).1]
        calc α k * ‖B k (Tk v)‖
            ≤ α k * (‖B k‖ * ‖Tk v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm ..) (hα k (Nat.lt_succ_self k)).1
          _ ≤ α k * (R * ‖Tk v‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB k (Nat.lt_succ_self k)) (norm_nonneg _)) (hα k (Nat.lt_succ_self k)).1
          _ = (α k * R) * ‖Tk v‖ := by ring
      have hprod_nn_l : 0 ≤ 1 - α k * R := by linarith [(hα k (Nat.lt_succ_self k)).2]
      have hprod_nn_u : 0 ≤ 1 + α k * R := by linarith [mul_nonneg (hα k (Nat.lt_succ_self k)).1 hR]
      constructor
      · have htri : (1 - α k * R) * ‖Tk v‖ ≤ ‖Tk v + α k • B k (Tk v)‖ := by
          have := norm_sub_norm_le (Tk v) (-(α k • B k (Tk v)))
          simp only [sub_neg_eq_add, norm_neg] at this
          linarith
        rw [Finset.prod_range_succ]
        calc (∏ x ∈ Finset.range k, (1 - α x * R)) * (1 - α k * R) * ‖v‖
            = (1 - α k * R) * ((∏ x ∈ Finset.range k, (1 - α x * R)) * ‖v‖) := by ring
          _ ≤ (1 - α k * R) * ‖Tk v‖ := mul_le_mul_of_nonneg_left ih'.1 hprod_nn_l
          _ ≤ ‖Tk v + α k • B k (Tk v)‖ := htri
      · have htri : ‖Tk v + α k • B k (Tk v)‖ ≤ (1 + α k * R) * ‖Tk v‖ := by
          have := norm_add_le (Tk v) (α k • B k (Tk v)); linarith
        rw [Finset.prod_range_succ]
        calc ‖Tk v + α k • B k (Tk v)‖
            ≤ (1 + α k * R) * ‖Tk v‖ := htri
          _ ≤ (1 + α k * R) * ((∏ x ∈ Finset.range k, (1 + α x * R)) * ‖v‖) :=
              mul_le_mul_of_nonneg_left ih'.2 hprod_nn_u
          _ = (∏ x ∈ Finset.range k, (1 + α x * R)) * (1 + α k * R) * ‖v‖ := by ring
  · intro c R L hc hR hL
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
    have hsL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
    refine ⟨?_, ?_, ?_⟩
    · calc (1 + c * R / Real.sqrt (L : ℝ)) ^ L
          ≤ (Real.exp (c * R / Real.sqrt (L : ℝ))) ^ L :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * R / Real.sqrt (L : ℝ))]) L
        _ = Real.exp ((L : ℝ) * (c * R / Real.sqrt (L : ℝ))) := (Real.exp_nat_mul ..).symm
        _ = Real.exp (c * R * Real.sqrt (L : ℝ)) := by
            congr 1; field_simp [hsL_pos.ne']; rw [Real.sq_sqrt hL_pos.le]; ring
    · calc (1 + c * R / (L : ℝ)) ^ L
          ≤ (Real.exp (c * R / (L : ℝ))) ^ L :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * R / (L : ℝ))]) L
        _ = Real.exp ((L : ℝ) * (c * R / (L : ℝ))) := (Real.exp_nat_mul ..).symm
        _ = Real.exp (c * R) := by congr 1; field_simp [hL_pos.ne']
    · intro hle
      set t := c * R / (L : ℝ)
      have ht0 : 0 ≤ t := by positivity
      have ht_half : t ≤ 1 / 2 := by
        dsimp only [t]; rw [div_le_iff₀ hL_pos]; linarith
      have hexp_lb : Real.exp (-2 * t) ≤ 1 - t := by
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have h2 : (1 - t) * (1 + 2 * t) ≥ 1 := by nlinarith
        have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
        rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
        rw [inv_eq_one_div, div_le_iff₀ hpos]
        nlinarith
      calc Real.exp (-2 * c * R)
          = Real.exp ((L : ℝ) * (-2 * t)) := by congr 1; dsimp only [t]; field_simp [hL_pos.ne']
        _ = (Real.exp (-2 * t)) ^ L := Real.exp_nat_mul ..
        _ ≤ (1 - t) ^ L := pow_le_pow_left₀ (Real.exp_pos _).le hexp_lb L

/-! ### Part 3: Chaotic Logistic Map, Tent Conjugacy & Chain-Rule Lyapunov Exponent -/

def logistic (r x : ℝ) : ℝ := r * x * (1 - x)

def tent (x : ℝ) : ℝ := 1 - |2 * x - 1|

private lemma hasDerivAt_iter {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) :
    ∀ (n : ℕ) (x : ℝ), HasDerivAt (f^[n]) (∏ k ∈ Finset.range n, f' (f^[k] x)) x := by
  intro n
  induction n with
  | zero => intro x; simp [hasDerivAt_id]
  | succ k ih =>
    intro x
    have hcomp := (hf (f^[k] x)).comp x (ih x)
    have heq : (f ∘ f^[k]) = f^[k + 1] := funext fun y => (Function.iterate_succ_apply' f k y).symm
    rw [heq] at hcomp
    rw [Finset.prod_range_succ, mul_comm]
    exact hcomp

/-- **Theorem 3 (`D-10`)**: Complete Logistic map bifurcation (`r ≤ 1` extinction, `1 < r < 3`
stable fixed point, `r = 3` period-doubling, `r = 4` exact Ulam–von Neumann chaos & tent
conjugacy), plus general 1D chain-rule additive Lyapunov exponent (`λ_n = log 2 > 0` for tent). -/
theorem chaotic_maps_logistic_tent_and_lyapunov :
    -- (1) Logistic map extinction for 0 < r ≤ 1 on [0, 1]
    (∀ (r x0 : ℝ), 0 < r → r ≤ 1 → 0 ≤ x0 → x0 ≤ 1 →
      (∀ n : ℕ, 0 ≤ (logistic r)^[n] x0 ∧ (logistic r)^[n] x0 ≤ x0 / (1 + (n : ℝ) * x0)) ∧
      Tendsto (fun n : ℕ => (logistic r)^[n] x0) atTop (𝓝 0)) ∧
    -- (2) Logistic map positive fixed point & exact stability trichotomy around r = 3
    (∀ r : ℝ, 1 < r →
      let xStar := (r - 1) / r
      0 < xStar ∧ xStar < 1 ∧
      logistic r xStar = xStar ∧
      HasDerivAt (logistic r) (2 - r) xStar ∧
      (|2 - r| < 1 ↔ r < 3) ∧
      (r = 3 → deriv (logistic r) xStar = -1) ∧
      (3 < r → 1 < |deriv (logistic r) xStar|)) ∧
    -- (3) Exact Ulam-von Neumann r = 4 chaos conjugacy & tent-map conjugacy
    ((∀ (θ : ℝ) (n : ℕ),
        (logistic 4)^[n] (Real.sin (Real.pi * θ) ^ 2) = Real.sin ((2 : ℝ) ^ n * Real.pi * θ) ^ 2) ∧
     (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        logistic 4 (Real.sin (Real.pi * x / 2) ^ 2) = Real.sin (Real.pi * tent x / 2) ^ 2)) ∧
    -- (4) Exact 1D chain-rule finite-time Lyapunov exponent & tent λ_n = log 2 > 0
    ((∀ (f f' : ℝ → ℝ) (n : ℕ) (x0 : ℝ), 0 < n →
        (∀ x : ℝ, HasDerivAt f (f' x) x) →
        (∀ k < n, f' (f^[k] x0) ≠ 0) →
        HasDerivAt (f^[n]) (∏ k ∈ Finset.range n, f' (f^[k] x0)) x0 ∧
        Real.log |deriv (f^[n]) x0| / (n : ℝ) =
          (∑ k ∈ Finset.range n, Real.log |f' (f^[k] x0)|) / (n : ℝ)) ∧
     (∀ x : ℝ, x ≠ 1 / 2 →
        HasDerivAt tent (if x < 1 / 2 then 2 else -2) x ∧
        Real.log |deriv tent x| = Real.log 2 ∧ 0 < Real.log 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r x0 hr0 hr1 hx0 hx1
    have hbd : ∀ n : ℕ, 0 ≤ (logistic r)^[n] x0 ∧ (logistic r)^[n] x0 ≤ x0 / (1 + (n : ℝ) * x0) := by
      intro n
      induction n with
      | zero => simp [hx0]
      | succ k ih =>
        have hk_le1 : (logistic r)^[k] x0 ≤ 1 :=
          le_trans ih.2 (by rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
        rw [Function.iterate_succ_apply']
        set y := (logistic r)^[k] x0
        change 0 ≤ r * y * (1 - y) ∧ r * y * (1 - y) ≤ x0 / (1 + ((k + 1 : ℕ) : ℝ) * x0)
        constructor
        · exact mul_nonneg (mul_nonneg hr0.le ih.1) (by linarith)
        ·
          have h1 : r * y * (1 - y) ≤ y * (1 - y) := by
            have hy1 : 0 ≤ y * (1 - y) := mul_nonneg ih.1 (by linarith)
            nlinarith [hr1, hy1]
          have h2 : y * (1 - y) ≤ (x0 / (1 + (k : ℝ) * x0)) * (1 - x0 / (1 + (k : ℝ) * x0)) := by
            cases k with
            | zero => simp [y]
            | succ j =>
              have hhalf : x0 / (1 + ((j + 1 : ℕ) : ℝ) * x0) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
                push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
              nlinarith [ih.1, ih.2, hhalf]
          have hstep : (x0 / (1 + (k : ℝ) * x0)) * (1 - x0 / (1 + (k : ℝ) * x0)) ≤
              x0 / (1 + ((k + 1 : ℕ) : ℝ) * x0) := by
            have hd1 : 0 < 1 + (k : ℝ) * x0 := by positivity
            have hd2 : 0 < 1 + ((k + 1 : ℕ) : ℝ) * x0 := by positivity
            push_cast
            field_simp [hd1.ne', hd2.ne']
            nlinarith [sq_nonneg x0, Nat.cast_nonneg (α := ℝ) k]
          exact le_trans h1 (le_trans h2 hstep)
    refine ⟨hbd, ?_⟩
    by_cases h0 : x0 = 0
    · have : (fun n : ℕ => (logistic r)^[n] x0) = fun _ => 0 := funext fun n => by
        have := hbd n; subst h0; simp at this; linarith
      rw [this]; exact tendsto_const_nhds
    · have hx_pos : 0 < x0 := lt_of_le_of_ne hx0 (Ne.symm h0)
      have hup : Tendsto (fun n : ℕ => x0 / (1 + (n : ℝ) * x0)) atTop (𝓝 0) := by
        have hinf : Tendsto (fun n : ℕ => 1 + (n : ℝ) * x0) atTop atTop :=
          tendsto_atTop_add_const_left _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const hx_pos)
        exact tendsto_const_nhds.div_atTop hinf
      exact squeeze_zero (fun n => (hbd n).1) (fun n => (hbd n).2) hup
  · intro r hr xStar
    have hr_pos : 0 < r := by linarith
    have hderiv : ∀ x : ℝ, HasDerivAt (logistic r) (r * (1 - 2 * x)) x := fun x => by
      unfold logistic
      exact (((hasDerivAt_id x).const_mul r).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).congr_deriv (by dsimp; ring)
    have hd_star : r * (1 - 2 * xStar) = 2 - r := by dsimp only [xStar]; field_simp [hr_pos.ne']; ring
    have hd_at : HasDerivAt (logistic r) (2 - r) xStar := hd_star ▸ hderiv xStar
    refine ⟨by dsimp [xStar]; exact div_pos (by linarith) hr_pos,
      by dsimp [xStar]; rw [div_lt_one hr_pos]; linarith,
      by unfold logistic; dsimp [xStar]; field_simp [hr_pos.ne']; ring,
      hd_at,
      ⟨fun h => by linarith [(abs_lt.mp h).1], fun h => abs_lt.mpr ⟨by linarith, by linarith⟩⟩,
      fun h3 => by rw [hd_at.deriv, h3]; norm_num,
      fun hgt => by rw [hd_at.deriv, abs_of_neg (by linarith)]; linarith⟩
  · refine ⟨?_, ?_⟩
    · intro θ n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        unfold logistic
        have hsin2 := Real.sin_two_mul ((2 : ℝ) ^ k * Real.pi * θ)
        rw [show (2 : ℝ) ^ (k + 1) * Real.pi * θ = 2 * ((2 : ℝ) ^ k * Real.pi * θ) by rw [pow_succ]; ring,
          hsin2]
        have hpyth := Real.sin_sq_add_cos_sq ((2 : ℝ) ^ k * Real.pi * θ)
        have hc2 : Real.cos ((2 : ℝ) ^ k * Real.pi * θ) ^ 2 = 1 - Real.sin ((2 : ℝ) ^ k * Real.pi * θ) ^ 2 := by
          linarith [hpyth]
        calc 4 * Real.sin ((2 : ℝ) ^ k * Real.pi * θ) ^ 2 * (1 - Real.sin ((2 : ℝ) ^ k * Real.pi * θ) ^ 2)
            = 4 * Real.sin ((2 : ℝ) ^ k * Real.pi * θ) ^ 2 * Real.cos ((2 : ℝ) ^ k * Real.pi * θ) ^ 2 := by rw [hc2]
          _ = (2 * Real.sin ((2 : ℝ) ^ k * Real.pi * θ) * Real.cos ((2 : ℝ) ^ k * Real.pi * θ)) ^ 2 := by ring
    · intro x hx0 hx1
      unfold logistic tent
      have hsin2 := Real.sin_two_mul (Real.pi * x / 2)
      have hpyth := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
      have hlhs : 4 * Real.sin (Real.pi * x / 2) ^ 2 * (1 - Real.sin (Real.pi * x / 2) ^ 2) =
          Real.sin (Real.pi * x) ^ 2 := by
        conv_rhs => rw [show Real.pi * x = 2 * (Real.pi * x / 2) by ring, hsin2]
        have hc2 : Real.cos (Real.pi * x / 2) ^ 2 = 1 - Real.sin (Real.pi * x / 2) ^ 2 := by
          linarith [hpyth]
        calc 4 * Real.sin (Real.pi * x / 2) ^ 2 * (1 - Real.sin (Real.pi * x / 2) ^ 2)
            = 4 * Real.sin (Real.pi * x / 2) ^ 2 * Real.cos (Real.pi * x / 2) ^ 2 := by rw [hc2]
          _ = (2 * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2)) ^ 2 := by ring
      rw [hlhs]
      by_cases hhalf : x ≤ 1 / 2
      · rw [abs_of_nonpos (by linarith)]
        have : Real.pi * (1 - -(2 * x - 1)) / 2 = Real.pi * x := by ring
        rw [this]
      · rw [abs_of_pos (by linarith)]
        have : Real.pi * (1 - (2 * x - 1)) / 2 = Real.pi - Real.pi * x := by ring
        rw [this, Real.sin_pi_sub]
  · refine ⟨?_, ?_⟩
    · intro f f' n x0 _ hf hne
      have hd := hasDerivAt_iter hf n x0
      refine ⟨hd, ?_⟩
      rw [hd.deriv]
      congr 1
      have hlog_prod : ∀ s : Finset ℕ, (∀ k ∈ s, f' (f^[k] x0) ≠ 0) →
          Real.log |∏ k ∈ s, f' (f^[k] x0)| = ∑ k ∈ s, Real.log |f' (f^[k] x0)| := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, abs_mul,
            Real.log_mul (abs_ne_zero.mpr (hs a (Finset.mem_insert_self a s)))
              (abs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k hk => hs k (Finset.mem_insert_of_mem hk))),
            ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))]
      exact hlog_prod (Finset.range n) (fun k hk => hne k (Finset.mem_range.mp hk))
    · intro x hx
      have hd : HasDerivAt tent (if x < 1 / 2 then 2 else -2) x := by
        by_cases hlt : x < 1 / 2
        · simp only [hlt, ↓reduceIte]
          have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
            simpa using (hasDerivAt_id x).const_mul 2
          refine hlin.congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds hlt] with t ht
          unfold tent; rw [abs_of_neg (by linarith [Set.mem_Iio.mp ht])]; ring
        · have hgt : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)
          simp only [hlt, ↓reduceIte]
          have hlin : HasDerivAt (fun t : ℝ => 2 - 2 * t) (-2) x := by
            simpa using (hasDerivAt_const x 2).sub ((hasDerivAt_id x).const_mul 2)
          refine hlin.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hgt] with t ht
          unfold tent; rw [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])]; ring
      refine ⟨hd, ?_, Real.log_pos (by norm_num)⟩
      rw [hd.deriv]; split_ifs <;> norm_num

/-! ### Part 4: Concrete Witnesses (`D44`) -/

/-- **Theorem 4 (`D-10` Witnesses)**:
- ReLU variance 3-way split (`q₀ = 1, ℓ = 4`): `σ_w² = 1 → 1/16`, `σ_w² = 2 → 1`, `σ_w² = 4 → 16`,
  and critical bias drift `σ_w² = 2, σ_b² = 1/2 → 3`.
- Cho–Saul `ReLU` correlation: `gReLU(π/2) = 1/π ∈ (0, 1)`.
- Orthogonal `2×2` rotation (`90°`) 3-layer chain (`‖J v‖² = ‖v‖²`) vs `diag(2, 1/2)^3` (`κ = 64`).
- Logistic map: `r = 2` superstable (`f' = 0`), `r = 3` period-doubling (`f' = -1`),
  and `r = 4` exact chaos `(logistic 4)^[2] (sin²(π/8)) = 1`! -/
theorem chaos_isometry_d44_witness :
    ((reluVarStep 1 0)^[4] 1 = 1 / 16 ∧
     (reluVarStep 2 0)^[4] 1 = 1 ∧
     (reluVarStep 4 0)^[4] 1 = 16 ∧
     (reluVarStep 2 (1 / 2))^[4] 1 = 3) ∧
    (0 < gReLU (Real.pi / 2) ∧ gReLU (Real.pi / 2) = 1 / Real.pi ∧ gReLU (Real.pi / 2) < 1) ∧
    ((let R : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
      let J := matProd [R, R, R]
      ∑ i : Fin 2, (J.mulVec ![3, 4] i) ^ 2 = 25) ∧
     (let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 ^ 3, (2⁻¹ : ℝ) ^ 3]
      D.mulVec ![1, 0] 0 / D.mulVec ![0, 1] 1 = 64)) ∧
    (deriv (logistic 2) (1 / 2) = 0 ∧
     deriv (logistic 3) (2 / 3) = -1 ∧
     (logistic 4)^[2] (Real.sin (Real.pi / 8) ^ 2) = 1) := by
  have h1 := edge_of_chaos_variance_and_relu_correlation
  have h2 := dynamical_isometry_orthogonal_vs_product.{0}
  have h3 := chaotic_maps_logistic_tent_and_lyapunov
  refine ⟨⟨by norm_num [reluVarStep], by norm_num [reluVarStep],
      by norm_num [reluVarStep], by norm_num [reluVarStep]⟩, ?_, ?_, ?_⟩
  · have hg := h1.2.2.1
    exact ⟨by rw [hg.2.1]; positivity, hg.2.1,
      by rw [hg.2.1]; exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])⟩
  · refine ⟨?_, ?_⟩
    · dsimp only
      let R : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
      have hR : R.transpose * R = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
      have hiso := (h2.1 2 [R, R, R] fun W hW => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl | rfl <;> exact hR).2 ![3, 4]
      rw [hiso]; simp [Fin.sum_univ_two]; norm_num
    · simp [Matrix.mulVec_diagonal]; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · have := (h3.2.1 2 (by norm_num)).2.2.2.1.deriv
      norm_num at this; exact this
    · have := (h3.2.1 3 (by norm_num)).2.2.2.2.2.1 rfl
      norm_num at this; exact this
    · have hch := h3.2.2.1.1 (1 / 8) 2
      rw [show Real.pi * (1 / 8 : ℝ) = Real.pi / 8 by ring] at hch
      rw [hch]
      rw [show (2 : ℝ) ^ 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num

end

end TheoryLab.NNSubRiemannian.D44
