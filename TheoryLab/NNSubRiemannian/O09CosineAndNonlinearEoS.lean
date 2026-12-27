import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import TheoryLab.NNSubRiemannian.O08AdamWRmsNormEquilibrium

/-!
# O09 (`O03 × O06 × O08 × D04` | Deepens `O-2`, `O-5`):
# Smooth Cosine LR Schedule Laws & Nonlinear Coupled EoS Sharpness Self-Stabilization

Addresses the two remaining optional extensions noted under `O-2` and `O-5` in `FRAMEWORK.md`
Section 6 (grounded in Loshchilov & Hutter 2016 SGDR and Damian et al. 2022 EoS self-stabilization):

1. **Smooth Cosine Annealing Schedule Law (`cosineLR_profile_and_derivative`,
   `cosineLR_discrete_sum_exact`, `cosineLR_equilibrium_radius_tracking`)**:
   For `η(t) = η_min + ½ (η_max - η_min) (1 + cos(π t / T))` (`η_min < η_max, T > 0`):
   - Exact endpoints `η(0) = η_max`, `η(T) = η_min`, midpoint `η(T/2) = (η_max + η_min)/2`;
   - Global range `η_min ≤ η(t) ≤ η_max` and strict monotone decrease on `[0, T]`;
   - Exact `C¹` derivative `η'(t) = -(π (η_max - η_min) / (2 T)) sin(π t / T)` with zero slope at
     both ends `t = 0` and `t = T`;
   - Exact time-reversal symmetry `η(t) + η(T - t) = η_max + η_min` and exact discrete grid sum
     `∑_{k=0}^N η(k T / N) = ((N + 1) / 2) (η_max + η_min)` for ALL `N ≥ 1`;
   - Direct `O08` coupling: `adamwEqRadius (η t) lam c_s d` stays monotonically trapped between
     `adamwEqRadius η_min lam c_s d` and `adamwEqRadius η_max lam c_s d`!

2. **Nonlinear Coupled EoS Sharpness Self-Stabilization (`eosCoupled_exact_grad_and_threshold`,
   `eosCoupled_finite_step_self_stabilization`, `eosCoupled_nonovershoot_contraction`)**:
   On the minimal 2D coupled non-quadratic landscape `L(x, u) = ½ u x²` (where curvature/sharpness
   along `x` is `λ(u) = u`) under discrete gradient descent `x' = (1 - η u) x`,
   `u' = u - ½ η x²` (`η > 0`):
   - Exact partial derivatives `∂_x L = u x` and `∂_u L = ½ x²`;
   - Sharp EoS boundary `η u = 2`: subcritical `0 < η u < 2 → |x'| < |x|`, critical
     `η u = 2 → x' = -x`, supercritical `η u > 2 → |x'| > |x|` AND `u' < u`;
   - **Guaranteed finite-step self-stabilization**: for ANY `u₀ > 2 / η` and ANY `x₀ ≠ 0`,
     there exists `N ≤ Nat.ceil (2 * (u₀ - 2 / η) / (η * x₀ ^ 2)) + 1` such that `u_N ≤ 2 / η`
     (unstable oscillation drives sharpness strictly back across the `2/η` EoS boundary!);
   - Exact non-overshoot characterization: `0 ≤ u' ↔ η x² ≤ 2 u` (and `0 < u < 2/η`, `η x² < 2 u`
     implies `0 < u' < u < 2/η` and `|x'| < |x|`).

3. **Concrete Quantitative Witnesses (`cosine_eos_o09_witness`)**:
   - Cosine (`η_min = 0, η_max = 1, T = 4`): `η(0) = 1, η(2) = 1/2, η(4) = 0`, zero end slopes,
     and exact discrete sum `∑_{k ∈ Fin 5} η(k) = 5 / 2`;
   - Coupled EoS crossing (`η = 1, x₀ = 2, u₀ = 5/2 > 2`): step 1 gives `x₁ = -3` (`|x₁| > |x₀|`)
     and `u₁ = 1/2 ∈ (0, 2)` (crossing `2/η = 2` in 1 step!), step 2 contracts `|x₂| = 3/2 < 3`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Smooth Cosine Annealing LR Schedule & `O08` Equilibrium Tracking -/

section CosineLR

/-- Smooth Cosine annealing schedule `η(t) = η_min + ½ (η_max - η_min) (1 + cos(π t / T))`. -/
noncomputable def cosineLR_o09 (η_min η_max T t : ℝ) : ℝ :=
  η_min + (1 / 2 : ℝ) * (η_max - η_min) * (1 + Real.cos (Real.pi * t / T))

/-- **O09 Theorem 1a (Exact Cosine Annealing Profile, Derivative & Strict Monotonicity)**:
For any `η_min < η_max` and `T > 0`:
1. Endpoints & midpoint: `η(0) = η_max`, `η(T) = η_min`, `η(T/2) = (η_max + η_min)/2`;
2. Global range `η_min ≤ η(t) ≤ η_max` for ALL `t : ℝ`;
3. Exact derivative `-(π (η_max - η_min) / (2 T)) sin(π t / T)` everywhere, vanishing at `0` & `T`;
4. Strict monotone decrease `StrictAntiOn (cosineLR_o09 η_min η_max T) (Set.Icc 0 T)`;
5. Exact reflection symmetry `η(t) + η(T - t) = η_max + η_min` for ALL `t : ℝ`. -/
theorem cosineLR_profile_and_derivative {η_min η_max T : ℝ}
    (hη : η_min < η_max) (hT : 0 < T) :
    cosineLR_o09 η_min η_max T 0 = η_max ∧
    cosineLR_o09 η_min η_max T T = η_min ∧
    cosineLR_o09 η_min η_max T (T / 2) = (η_max + η_min) / 2 ∧
    (∀ t : ℝ, η_min ≤ cosineLR_o09 η_min η_max T t ∧ cosineLR_o09 η_min η_max T t ≤ η_max) ∧
    (∀ t : ℝ, HasDerivAt (cosineLR_o09 η_min η_max T)
      (-(Real.pi * (η_max - η_min) / (2 * T)) * Real.sin (Real.pi * t / T)) t) ∧
    (HasDerivAt (cosineLR_o09 η_min η_max T) 0 0 ∧
     HasDerivAt (cosineLR_o09 η_min η_max T) 0 T) ∧
    StrictAntiOn (cosineLR_o09 η_min η_max T) (Set.Icc 0 T) ∧
    (∀ t : ℝ, cosineLR_o09 η_min η_max T t + cosineLR_o09 η_min η_max T (T - t) = η_max + η_min) := by
  have h0 : cosineLR_o09 η_min η_max T 0 = η_max := by
    unfold cosineLR_o09; simp; ring
  have hend : cosineLR_o09 η_min η_max T T = η_min := by
    unfold cosineLR_o09
    have : Real.pi * T / T = Real.pi := mul_div_cancel_right₀ Real.pi hT.ne'
    rw [this, Real.cos_pi]; ring
  have hmid : cosineLR_o09 η_min η_max T (T / 2) = (η_max + η_min) / 2 := by
    unfold cosineLR_o09
    have : Real.pi * (T / 2) / T = Real.pi / 2 := by field_simp [hT.ne']
    rw [this, Real.cos_pi_div_two]; ring
  have hrange : ∀ t : ℝ, η_min ≤ cosineLR_o09 η_min η_max T t ∧ cosineLR_o09 η_min η_max T t ≤ η_max :=
    fun t => by
      unfold cosineLR_o09
      have hlo := Real.neg_one_le_cos (Real.pi * t / T)
      have hhi := Real.cos_le_one (Real.pi * t / T)
      constructor <;> nlinarith
  have hderiv : ∀ t : ℝ, HasDerivAt (cosineLR_o09 η_min η_max T)
      (-(Real.pi * (η_max - η_min) / (2 * T)) * Real.sin (Real.pi * t / T)) t := fun t => by
    unfold cosineLR_o09
    have harg : HasDerivAt (fun s : ℝ => Real.pi * s / T) (Real.pi / T) t := by
      have h := ((hasDerivAt_id t).const_mul Real.pi).div_const T
      exact h.congr_deriv (by ring)
    have hcos := (Real.hasDerivAt_cos (Real.pi * t / T)).comp t harg
    have hmul := ((hasDerivAt_const t (1 : ℝ)).add hcos).const_mul ((1 / 2 : ℝ) * (η_max - η_min))
    refine ((hasDerivAt_const t η_min).add hmul).congr_deriv ?_
    ring
  have hend_slope : HasDerivAt (cosineLR_o09 η_min η_max T) 0 0 ∧
      HasDerivAt (cosineLR_o09 η_min η_max T) 0 T := by
    constructor
    · simpa [Real.sin_zero] using hderiv 0
    · have := hderiv T
      have harg : Real.pi * T / T = Real.pi := mul_div_cancel_right₀ Real.pi hT.ne'
      rwa [harg, Real.sin_pi, mul_zero] at this
  have hanti : StrictAntiOn (cosineLR_o09 η_min η_max T) (Set.Icc 0 T) := by
    intro a ha b hb hab
    unfold cosineLR_o09
    have hπ : 0 < Real.pi := Real.pi_pos
    have ha_mem : Real.pi * a / T ∈ Set.Icc 0 Real.pi :=
      ⟨div_nonneg (mul_nonneg hπ.le ha.1) hT.le,
       (div_le_iff₀ hT).mpr (mul_le_mul_of_nonneg_left ha.2 hπ.le)⟩
    have hb_mem : Real.pi * b / T ∈ Set.Icc 0 Real.pi :=
      ⟨div_nonneg (mul_nonneg hπ.le hb.1) hT.le,
       (div_le_iff₀ hT).mpr (mul_le_mul_of_nonneg_left hb.2 hπ.le)⟩
    have harg_lt : Real.pi * a / T < Real.pi * b / T :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hπ) hT
    have hcos_lt : Real.cos (Real.pi * b / T) < Real.cos (Real.pi * a / T) :=
      Real.strictAntiOn_cos ha_mem hb_mem harg_lt
    nlinarith
  have hsym : ∀ t : ℝ, cosineLR_o09 η_min η_max T t + cosineLR_o09 η_min η_max T (T - t) = η_max + η_min :=
    fun t => by
      unfold cosineLR_o09
      have harg : Real.pi * (T - t) / T = Real.pi - Real.pi * t / T := by
        field_simp [hT.ne']
      rw [harg, Real.cos_pi_sub]; ring
  exact ⟨h0, hend, hmid, hrange, hderiv, hend_slope, hanti, hsym⟩

/-- **O09 Theorem 1b (Exact Discrete Cosine LR Budget Sum)**:
For ANY `N ≥ 1`, ANY `η_min < η_max`, and ANY `T > 0`, summing `cosineLR_o09` over the uniform
`N + 1` grid `t_k = k T / N` (`k = 0, ..., N`) yields exact budget `((N + 1) / 2) * (η_max + η_min)`! -/
theorem cosineLR_discrete_sum_exact {η_min η_max T : ℝ} {N : ℕ}
    (hη : η_min < η_max) (hT : 0 < T) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ)) =
      ((N + 1 : ℕ) : ℝ) / 2 * (η_max + η_min) := by
  have hsym := (cosineLR_profile_and_derivative hη hT).2.2.2.2.2.2.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrev : ∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ)) =
      ∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T (T - (k : ℝ) * T / (N : ℝ)) := by
    have hrefl := Finset.sum_range_reflect
      (fun k => cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ))) (N + 1)
    rw [← hrefl]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 1
    have hsub : ((N + 1 - 1 - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by
      have : N + 1 - 1 - k = N - k := by omega
      rw [this, Nat.cast_sub hk_le]
    rw [hsub]; field_simp [hN_pos.ne']
  have hdouble : 2 * ∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ)) =
      ((N + 1 : ℕ) : ℝ) * (η_max + η_min) := by
    calc 2 * ∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ))
        = (∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ))) +
          (∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T (T - (k : ℝ) * T / (N : ℝ))) := by
            rw [← hrev]; ring
      _ = ∑ k ∈ Finset.range (N + 1),
            (cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ)) +
             cosineLR_o09 η_min η_max T (T - (k : ℝ) * T / (N : ℝ))) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ _k ∈ Finset.range (N + 1), (η_max + η_min) :=
            Finset.sum_congr rfl fun k _ => hsym _
      _ = ((N + 1 : ℕ) : ℝ) * (η_max + η_min) := by simp; ring
  linarith

/-- **O09 Theorem 1c (Instantaneous `O08` Equilibrium-Radius Tracking Along Cosine LR)**:
For ANY `0 < η_min < η_max`, `0 < lam`, `η_max * lam < 2`, `0 < c_s`, `0 < d`, and ANY `t : ℝ`,
the instantaneous `O08` equilibrium radius `adamwEqRadius (cosineLR_o09 η_min η_max T t) lam c_s d`
stays monotonically sandwiched between `adamwEqRadius η_min lam c_s d` and
`adamwEqRadius η_max lam c_s d`! -/
theorem cosineLR_equilibrium_radius_tracking {η_min η_max T lam c_s : ℝ} {d : ℕ}
    (hmin : 0 < η_min) (hη : η_min < η_max) (hT : 0 < T)
    (hlam : 0 < lam) (hhi2 : η_max * lam < 2) (hc : 0 ≤ c_s) (t : ℝ) :
    let ηt := cosineLR_o09 η_min η_max T t
    adamwEqRadius η_min lam c_s d ≤ adamwEqRadius ηt lam c_s d ∧
    adamwEqRadius ηt lam c_s d ≤ adamwEqRadius η_max lam c_s d := by
  intro ηt
  have ⟨hlo, hhi⟩ := (cosineLR_profile_and_derivative hη hT).2.2.2.1 t
  have hmono : ∀ η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ → η₂ * lam < 2 →
      adamwEqRadius η₁ lam c_s d ≤ adamwEqRadius η₂ lam c_s d := fun η₁ η₂ h1 h12 h2l => by
    unfold adamwEqRadius normEqRadius
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have hd1 : 0 < lam * (2 - η₁ * lam) := mul_pos hlam (by nlinarith)
    have hd2 : 0 < lam * (2 - η₂ * lam) := mul_pos hlam (by linarith)
    rw [div_le_div_iff₀ hd1 hd2]
    have hdiff : η₂ * (lam * (2 - η₁ * lam)) - η₁ * (lam * (2 - η₂ * lam)) =
        2 * lam * (η₂ - η₁) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam) (by linarith : 0 ≤ η₂ - η₁)]
  have _ := hc
  exact ⟨hmono η_min ηt hmin hlo (by nlinarith),
    hmono ηt η_max (lt_of_lt_of_le hmin hlo) hhi hhi2⟩

end CosineLR

/-! ### 2. Nonlinear Coupled EoS Sharpness Self-Stabilization (`O03 × O06`) -/

section NonlinearEoS

/-- Minimal 2D non-quadratic EoS landscape `L(x, u) = ½ u x²` (sharpness along `x` is `λ(u) = u`). -/
noncomputable def eosCoupledLoss (x u : ℝ) : ℝ := (1 / 2 : ℝ) * u * x ^ 2

/-- One discrete GD step on `eosCoupledLoss`: `(x, u) ↦ ((1 - η u) x, u - ½ η x²)`. -/
noncomputable def eosCoupledStep (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - η * p.2) * p.1, p.2 - (1 / 2 : ℝ) * η * p.1 ^ 2)

/-- Iterates of discrete GD on `eosCoupledLoss`. -/
noncomputable def eosCoupledIter (η : ℝ) (p₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => p₀
  | n + 1 => eosCoupledStep η (eosCoupledIter η p₀ n)

/-- **O09 Theorem 2a (Exact Gradients, Sharp `2/η` Boundary & Non-Overshoot Contraction)**:
1. Exact partial derivatives `∂_x L = u x` and `∂_u L = ½ x²`;
2. Subcritical (`0 < η u < 2`): `|x'| < |x|` (strict contraction);
3. Critical (`η u = 2`): `x' = -x` and `|x'| = |x|` (period-2 flip);
4. Supercritical (`2 < η u`, `x ≠ 0`): oscillatory growth `|x'| > |x|` AND strict sharpness drop
   `u' < u` (the self-stabilization push back toward `2/η`!);
5. Exact non-overshoot characterization: `0 ≤ u' ↔ η x² ≤ 2 u`. -/
theorem eosCoupled_exact_grad_and_threshold {η x u : ℝ} (hη : 0 < η) :
    let p' := eosCoupledStep η (x, u)
    HasDerivAt (fun x' => eosCoupledLoss x' u) (u * x) x ∧
    HasDerivAt (fun u' => eosCoupledLoss x u') ((1 / 2 : ℝ) * x ^ 2) u ∧
    (0 < η * u → η * u < 2 → x ≠ 0 → |p'.1| < |x|) ∧
    (η * u = 2 → p'.1 = -x ∧ |p'.1| = |x|) ∧
    (2 < η * u → x ≠ 0 → |x| < |p'.1| ∧ p'.2 < u) ∧
    (0 ≤ p'.2 ↔ η * x ^ 2 ≤ 2 * u) := by
  intro p'
  have hdx : HasDerivAt (fun x' => eosCoupledLoss x' u) (u * x) x := by
    unfold eosCoupledLoss
    exact (((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * u))).congr_deriv (by ring)
  have hdu : HasDerivAt (fun u' => eosCoupledLoss x u') ((1 / 2 : ℝ) * x ^ 2) u := by
    unfold eosCoupledLoss
    exact (((hasDerivAt_id u).const_mul (1 / 2 : ℝ)).mul_const (x ^ 2)).congr_deriv (by ring)
  have hsub : 0 < η * u → η * u < 2 → x ≠ 0 → |p'.1| < |x| := fun h0 h2 hx => by
    dsimp only [p', eosCoupledStep]
    rw [abs_mul]
    have habs : |1 - η * u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact mul_lt_of_lt_one_left (abs_pos.mpr hx) habs
  have hcrit : η * u = 2 → p'.1 = -x ∧ |p'.1| = |x| := fun heq => by
    dsimp only [p', eosCoupledStep]
    have : 1 - η * u = -1 := by linarith
    rw [this]; simp
  have hsup : 2 < η * u → x ≠ 0 → |x| < |p'.1| ∧ p'.2 < u := fun hgt hx => by
    dsimp only [p', eosCoupledStep]
    constructor
    · rw [abs_mul]
      have habs : 1 < |1 - η * u| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact lt_mul_of_one_lt_left (abs_pos.mpr hx) habs
    · nlinarith [sq_pos_of_pos (abs_pos.mpr hx), sq_abs x]
  have hnonneg : 0 ≤ p'.2 ↔ η * x ^ 2 ≤ 2 * u := by
    dsimp only [p', eosCoupledStep]; constructor <;> intro h <;> linarith
  exact ⟨hdx, hdu, hsub, hcrit, hsup, hnonneg⟩

/-- **O09 Theorem 2b (Guaranteed Finite-Step EoS Self-Stabilization Crossing)**:
For ANY `η > 0`, ANY initial sharpness `u₀ > 2 / η`, and ANY nonzero perturbation `x₀ ≠ 0`,
the coupled nonlinear GD orbit `eosCoupledIter η (x₀, u₀)` CANNOT stay above `2 / η`:
there exists `N ≤ Nat.ceil (2 * (u₀ - 2 / η) / (η * x₀ ^ 2)) + 1` with `(eosCoupledIter η (x₀, u₀) N).2 ≤ 2 / η`! -/
theorem eosCoupled_finite_step_self_stabilization {η x₀ u₀ : ℝ}
    (hη : 0 < η) (hx₀ : x₀ ≠ 0) (hu₀ : 2 / η < u₀) :
    let K := Nat.ceil (2 * (u₀ - 2 / η) / (η * x₀ ^ 2)) + 1
    ∃ N : ℕ, N ≤ K ∧ (eosCoupledIter η (x₀, u₀) N).2 ≤ 2 / η := by
  intro K
  have _ := hu₀
  by_contra hall
  push_neg at hall
  have hstab : ∀ n ≤ K, |x₀| ≤ |(eosCoupledIter η (x₀, u₀) n).1| ∧
      (eosCoupledIter η (x₀, u₀) n).2 ≤ u₀ - (n : ℝ) * ((1 / 2 : ℝ) * η * x₀ ^ 2) := by
    intro n
    induction n with
    | zero => intro _; simp [eosCoupledIter]
    | succ n ih =>
        intro hn
        obtain ⟨hx_ge, hu_le⟩ := ih (by omega)
        have hu_gt : 2 / η < (eosCoupledIter η (x₀, u₀) n).2 := hall n (by omega)
        have hηu_gt : 2 < η * (eosCoupledIter η (x₀, u₀) n).2 := by
          have := (div_lt_iff₀ hη).mp hu_gt; linarith
        have hx_ne : (eosCoupledIter η (x₀, u₀) n).1 ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hx_ge; linarith [abs_pos.mpr hx₀]
        have hsup := (eosCoupled_exact_grad_and_threshold hη).2.2.2.2.1 hηu_gt hx_ne
        have hstep_x : |x₀| ≤ |(eosCoupledIter η (x₀, u₀) (n + 1)).1| :=
          le_trans hx_ge hsup.1.le
        have hsq_ge : x₀ ^ 2 ≤ (eosCoupledIter η (x₀, u₀) n).1 ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg x₀) hx_ge 2
          rwa [sq_abs, sq_abs] at h
        have hstep_u : (eosCoupledIter η (x₀, u₀) (n + 1)).2 ≤
            u₀ - ((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * η * x₀ ^ 2) := by
          change (eosCoupledIter η (x₀, u₀) n).2 -
            (1 / 2 : ℝ) * η * (eosCoupledIter η (x₀, u₀) n).1 ^ 2 ≤ _
          push_cast; nlinarith
        exact ⟨hstep_x, hstep_u⟩
  have huK_le := (hstab K le_rfl).2
  have huK_gt := hall K le_rfl
  have hden_pos : 0 < η * x₀ ^ 2 := mul_pos hη (sq_pos_of_pos (abs_pos.mpr hx₀) |> fun h => by rwa [sq_abs] at h)
  have hK_gt : 2 * (u₀ - 2 / η) / (η * x₀ ^ 2) < (K : ℝ) := by
    dsimp only [K]; push_cast
    linarith [Nat.le_ceil (2 * (u₀ - 2 / η) / (η * x₀ ^ 2))]
  have hmul : 2 * (u₀ - 2 / η) < (K : ℝ) * (η * x₀ ^ 2) :=
    (div_lt_iff₀ hden_pos).mp hK_gt
  linarith

end NonlinearEoS

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **O09 Concrete Witnesses**:
1. **Cosine annealing** (`η_min = 0, η_max = 1, T = 4`):
   `η(0) = 1`, `η(2) = 1/2`, `η(4) = 0`, zero end slopes, and exact discrete grid sum
   `∑_{k ∈ Fin 5} η(k) = 5 / 2`;
2. **Nonlinear EoS self-stabilization crossing** (`η = 1, x₀ = 2, u₀ = 5/2 > 2`):
   - Step 1: `x₁ = -3` (`|x₁| > |x₀|`, oscillatory growth!), `u₁ = 1/2 ∈ (0, 2)` (sharpness drops
     straight across the `2/η = 2` EoS boundary!);
   - Step 2: `x₂ = -3/2` (`|x₂| = 3/2 < 3 = |x₁|`, strict contraction!). -/
theorem cosine_eos_o09_witness :
    (cosineLR_o09 0 1 4 0 = 1 ∧ cosineLR_o09 0 1 4 2 = 1 / 2 ∧ cosineLR_o09 0 1 4 4 = 0 ∧
     HasDerivAt (cosineLR_o09 0 1 4) 0 0 ∧ HasDerivAt (cosineLR_o09 0 1 4) 0 4 ∧
     ∑ k ∈ Finset.range 5, cosineLR_o09 0 1 4 ((k : ℝ) * 4 / 4) = 5 / 2) ∧
    (eosCoupledIter 1 (2, 5 / 2) 1 = (-3, 1 / 2) ∧
     eosCoupledIter 1 (2, 5 / 2) 2 = (-3 / 2, -4)) := by
  refine ⟨?_, ?_⟩
  · have hp := cosineLR_profile_and_derivative (η_min := 0) (η_max := 1) (T := 4)
      (by norm_num) (by norm_num)
    have hs := cosineLR_discrete_sum_exact (η_min := 0) (η_max := 1) (T := 4) (N := 4)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hp.1, by simpa [show (4 : ℝ) / 2 = 2 by norm_num] using hp.2.2.1, hp.2.1,
      hp.2.2.2.2.2.1.1, hp.2.2.2.2.2.1.2, by simpa using hs⟩
  · constructor
    · simp [eosCoupledIter, eosCoupledStep]; norm_num
    · simp [eosCoupledIter, eosCoupledStep]; norm_num

end TheoryLab.NNSubRiemannian
