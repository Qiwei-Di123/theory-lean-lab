import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# A62 (`A-5` | Jointly Trained `E² + E`-Parameter Softmax-Gated MoE):
# Exact Backprop, `E`-Column Gauge Conservation, All-`E = 2 K` Hyperbolic Conservation
# `r² - E sinh²(δ/2) = const`, Finite-Confidence `σ(δ*) = ½ + Θ(E^{-1/4})` Zero-Loss Law,
# and Uniform-Gate (`p = 1/E`) Global Linear Discrete-GD Convergence

Directly closes the #1 open gap left by `A60`/`A61` in `FRAMEWORK.md` **`A-5`**
(*"open: jointly trained gating matrix `W_g`"*):

1. **Full `E² + E`-Parameter Softmax-Gated MoE (`softGate`, `softMoEOut`, `softMoELoss`,
   `softMoEGradW`, `softMoEGradWg`, `softMoEGDStep`)**:
   - `E` orthogonal cluster inputs `e_c`, full gating matrix `Wg : Matrix (Fin E) (Fin E) ℝ`,
     expert outputs `w : Fin E → ℝ`, targets `y : Fin E → ℝ`.
   - Exact `HasDerivAt` partial derivatives for ALL `E² + E` parameters
     (`hasDerivAt_softMoELoss_w`, `hasDerivAt_softMoELoss_Wg`).
   - Exact `E`-column shift gauge conservation `∑ e, Wg_t e c = ∑ e, Wg₀ e c`
     (`softMoEGradWg_col_sum_zero`, `softMoEGDStep_col_sum_const`).
   - Exact zero-init dead-gate saddle (`softMoEGDStep_dead_gate_saddle`).

2. **Exact All-`E = 2 K` Balanced-`±1` Symmetric Reduction (`symMoE_exact_reduction`,
   `symMoE_gd_step_exact`)**:
   For ANY `K ≥ 1` and ANY balanced `±1` sign vector `s : Fin (2 * K) → ℝ`:
   - Collapses the full `4 K² + 2 K` discrete GD dynamics identically onto `(r, δ)` (`δ = a - b`,
     `m = tanh (δ / 2)`):
     `r' = r + (η / (2 K)) (1 - r m) m`,
     `δ' = δ + (η / (2 K²)) r (1 - r m) (1 - m²)`.

3. **Exact Hyperbolic Noether Conservation Law & Finite-Confidence `Θ(E^{-1/4})` Scaling
   (`symMoE_hyperbolic_conservation_Icc`, `symMoE_zero_loss_confidence_scaling`)**:
   - Along any continuous GF trajectory on `[0, T]`, proves the exact invariant:
     `r(t)² - 2 K sinh²(δ(t) / 2) = r(0)² - 2 K sinh²(δ(0) / 2)`.
   - Consequently, starting from uniform gate `δ₀ = 0, 0 < r₀ ≤ 1`, hitting zero loss
     `r * tanh(δ / 2) = 1` forces **finite** router confidence with sharp two-sided scaling:
     `1 / (2 √(2 K)) ≤ tanh²(δ / 2) ≤ 1 / √(2 K)` and `√(2 K) ≤ r² ≤ 2 √(2 K)`!
     (Sharply contrasting `A51`'s fixed-`w` `100%` router saturation at `Θ(1/t)`!)

4. **Unconditional Uniform-Gate (`p = 1/E`) Global Linear Discrete-GD Convergence
   (`symMoE_uncond_gd_global_linear_conv`)**:
   For ALL `K ≥ 1`, ANY `r₀ ∈ (0, 1]`, exact uniform gate `δ₀ = 0`, and explicit step bound
   `0 < η ≤ min (r₀ * K / 32) (K / 32)`:
   - 1-step escape from exact uniform routing (`δ₁ > 0, m₁ > 0`),
   - Forward-invariant discrete hyperbolic tube `r₀² / 2 + (K / 3) sinh²(δ_t / 2) ≤ r_t² ≤ r₀² + 4 K sinh²(δ_t / 2)`
     for `t ≥ 1`, forcing `m_t ≤ 9 / 10` (`1 - m_t² ≥ 19 / 100`) and `r_t * m_t < 1` forever,
   - Global linear loss convergence `L_t ≤ (1 - (1 / 120) * (η / K²) * r₀²)^{t - 1} L_1 → 0`,
   - Strictly bounded router confidence `tanh(δ_t / 2) ≤ 9 / 10` forever!

5. **Concrete Witness (`a62_joint_softmax_moe_witness`)**:
   `K = 1` (`E = 2`, 6 params) exact closed-form root `m² = √2 - 1, r² = √2 + 1` matching the
   `Θ(K^{-1/4})` scaling bounds, and `K = 2` (`E = 4`, 20 params) from uniform gate `Wg₀ = 0`,
   `r₀ = 1` converging linearly to `L = 0`, contrasted with dead-gate saddle `Wg₀ = 0, w₀ = 0` (`L = 1/2`).
-/

open scoped BigOperators Matrix
open Real Filter Topology Set

namespace TheoryLab.NNSubRiemannian.A62JointSoftmaxGateMoE

/-! ### 1. Full `E² + E`-Parameter Joint Softmax-Gated MoE & Exact Backprop -/

/-- Softmax gating probability of expert `e` for orthogonal cluster input `c`. -/
noncomputable def softGate {E : ℕ} (Wg : Matrix (Fin E) (Fin E) ℝ) (c e : Fin E) : ℝ :=
  Real.exp (Wg e c) / ∑ j : Fin E, Real.exp (Wg j c)

/-- Mixture-of-experts output on cluster `c`. -/
noncomputable def softMoEOut {E : ℕ} (Wg : Matrix (Fin E) (Fin E) ℝ) (w : Fin E → ℝ) (c : Fin E) : ℝ :=
  ∑ e : Fin E, softGate Wg c e * w e

/-- Mean-squared loss across all `E` orthogonal clusters. -/
noncomputable def softMoELoss {E : ℕ} (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) : ℝ :=
  (1 / (2 * (E : ℝ))) * ∑ c : Fin E, (softMoEOut Wg w c - y c) ^ 2

/-- Exact backpropagated gradient w.r.t. expert output `w e`. -/
noncomputable def softMoEGradW {E : ℕ} (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (e : Fin E) : ℝ :=
  (1 / (E : ℝ)) * ∑ c : Fin E, (softMoEOut Wg w c - y c) * softGate Wg c e

/-- Exact backpropagated gradient w.r.t. gating matrix entry `Wg e c`. -/
noncomputable def softMoEGradWg {E : ℕ} (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ)
    (e c : Fin E) : ℝ :=
  (1 / (E : ℝ)) * (softMoEOut Wg w c - y c) * softGate Wg c e * (w e - softMoEOut Wg w c)

/-- Full `E² + E`-parameter discrete GD step on `(Wg, w)`. -/
noncomputable def softMoEGDStep {E : ℕ} (η : ℝ) (y : Fin E → ℝ)
    (st : Matrix (Fin E) (Fin E) ℝ × (Fin E → ℝ)) :
    Matrix (Fin E) (Fin E) ℝ × (Fin E → ℝ) :=
  (Matrix.of fun e c => st.1 e c - η * softMoEGradWg st.1 st.2 y e c,
   fun e => st.2 e - η * softMoEGradW st.1 st.2 y e)

lemma softGate_denom_pos {E : ℕ} (hE : 0 < E) (Wg : Matrix (Fin E) (Fin E) ℝ) (c : Fin E) :
    0 < ∑ j : Fin E, Real.exp (Wg j c) :=
  Finset.sum_pos (fun _j _ => Real.exp_pos _) ⟨⟨0, hE⟩, Finset.mem_univ _⟩

lemma softGate_pos {E : ℕ} (hE : 0 < E) (Wg : Matrix (Fin E) (Fin E) ℝ) (c e : Fin E) :
    0 < softGate Wg c e :=
  div_pos (Real.exp_pos _) (softGate_denom_pos hE Wg c)

lemma softGate_sum_one {E : ℕ} (hE : 0 < E) (Wg : Matrix (Fin E) (Fin E) ℝ) (c : Fin E) :
    ∑ e : Fin E, softGate Wg c e = 1 := by
  unfold softGate; rw [← Finset.sum_div]
  exact div_self (softGate_denom_pos hE Wg c).ne'

/-- Exact `HasDerivAt` partial derivative w.r.t. expert output `w e₀`. -/
theorem hasDerivAt_softMoELoss_w {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (e₀ : Fin E) :
    HasDerivAt (fun t : ℝ => softMoELoss Wg (Function.update w e₀ (w e₀ + t)) y)
      (softMoEGradW Wg w y e₀) 0 := by
  have hEp : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  have hout : ∀ c : Fin E,
      HasDerivAt (fun t : ℝ => softMoEOut Wg (Function.update w e₀ (w e₀ + t)) c)
        (softGate Wg c e₀) 0 := fun c => by
    have hfun : (fun t : ℝ => softMoEOut Wg (Function.update w e₀ (w e₀ + t)) c) =
        fun t : ℝ => softMoEOut Wg w c + t * softGate Wg c e₀ := by
      funext t; unfold softMoEOut
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
          ← Finset.add_sum_erase _ (fun e => softGate Wg c e * w e) (Finset.mem_univ e₀)]
      have her : ∑ e ∈ Finset.univ.erase e₀,
            softGate Wg c e * Function.update w e₀ (w e₀ + t) e =
          ∑ e ∈ Finset.univ.erase e₀, softGate Wg c e * w e :=
        Finset.sum_congr rfl fun e he => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
      rw [her, Function.update_self]; ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (softGate Wg c e₀)).const_add
      (softMoEOut Wg w c)
  have hsq : ∀ c : Fin E,
      HasDerivAt (fun t : ℝ => (softMoEOut Wg (Function.update w e₀ (w e₀ + t)) c - y c) ^ 2)
        (2 * (softMoEOut Wg w c - y c) * softGate Wg c e₀) 0 := fun c => by
    have h1 := (hout c).sub_const (y c)
    have h2 := h1.pow 2
    have h0 : Function.update w e₀ (w e₀ + (0 : ℝ)) = w := by simp
    simpa [h0, mul_assoc] using h2
  have hsum := HasDerivAt.sum (u := Finset.univ) fun c _ => hsq c
  have hloss := hsum.const_mul (1 / (2 * (E : ℝ)))
  have hderiv_eq : (1 / (2 * (E : ℝ))) *
      ∑ c : Fin E, 2 * (softMoEOut Wg w c - y c) * softGate Wg c e₀ =
      softMoEGradW Wg w y e₀ := by
    unfold softMoEGradW
    have : ∑ c : Fin E, 2 * (softMoEOut Wg w c - y c) * softGate Wg c e₀ =
        2 * ∑ c : Fin E, (softMoEOut Wg w c - y c) * softGate Wg c e₀ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this]; field_simp [hEp]
  have hloss' : HasDerivAt (fun t : ℝ => softMoELoss Wg (Function.update w e₀ (w e₀ + t)) y)
      ((1 / (2 * (E : ℝ))) * ∑ c : Fin E, 2 * (softMoEOut Wg w c - y c) * softGate Wg c e₀) 0 := by
    convert hloss using 1; funext t; simp [softMoELoss]
  exact hderiv_eq ▸ hloss'

/-- Exact `HasDerivAt` partial derivative w.r.t. gating matrix entry `Wg e₀ c₀`. -/
theorem hasDerivAt_softMoELoss_Wg {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (e₀ c₀ : Fin E) :
    HasDerivAt
      (fun t : ℝ => softMoELoss (Matrix.of fun e c => Wg e c + if e = e₀ ∧ c = c₀ then t else 0) w y)
      (softMoEGradWg Wg w y e₀ c₀) 0 := by
  have hEp : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  set Wp : ℝ → Matrix (Fin E) (Fin E) ℝ :=
    fun t => Matrix.of fun e c => Wg e c + if e = e₀ ∧ c = c₀ then t else 0
  have hWp0 : Wp 0 = Wg := by ext e c; simp [Wp]
  set S0 := ∑ j : Fin E, Real.exp (Wg j c₀)
  have hS0 : 0 < S0 := softGate_denom_pos hE Wg c₀
  have hden : HasDerivAt (fun t : ℝ => ∑ j : Fin E, Real.exp (Wp t j c₀))
      (Real.exp (Wg e₀ c₀)) 0 := by
    have hfun : (fun t : ℝ => ∑ j : Fin E, Real.exp (Wp t j c₀)) =
        fun t : ℝ => Real.exp (Wg e₀ c₀ + t) + ∑ j ∈ Finset.univ.erase e₀, Real.exp (Wg j c₀) := by
      funext t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      congr 1
      · simp [Wp]
      · exact Finset.sum_congr rfl fun j hj => by simp [Wp, Finset.ne_of_mem_erase hj]
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (Wg e₀ c₀ + t)) (Real.exp (Wg e₀ c₀)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (Wg e₀ c₀)).exp
    simpa using h1.add_const (∑ j ∈ Finset.univ.erase e₀, Real.exp (Wg j c₀))
  have hgate : ∀ e : Fin E,
      HasDerivAt (fun t : ℝ => softGate (Wp t) c₀ e)
        ((if e = e₀ then softGate Wg c₀ e₀ else 0) - softGate Wg c₀ e₀ * softGate Wg c₀ e) 0 :=
    fun e => by
      have hnum : HasDerivAt (fun t : ℝ => Real.exp (Wp t e c₀))
          (if e = e₀ then Real.exp (Wg e₀ c₀) else 0) 0 := by
        by_cases he : e = e₀
        · subst he; simp only [Wp, Matrix.of_apply, and_self, ↓reduceIte]
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (Wg e c₀)).exp
        · simp only [Wp, Matrix.of_apply, he, false_and, ↓reduceIte, add_zero]
          exact hasDerivAt_const 0 _
      have hq := hnum.div hden (by simpa [hWp0] using hS0.ne')
      have hd_eq : ((if e = e₀ then Real.exp (Wg e₀ c₀) else 0) * ∑ j : Fin E, Real.exp (Wp 0 j c₀) -
            Real.exp (Wp 0 e c₀) * Real.exp (Wg e₀ c₀)) /
          (∑ j : Fin E, Real.exp (Wp 0 j c₀)) ^ 2 =
          (if e = e₀ then softGate Wg c₀ e₀ else 0) - softGate Wg c₀ e₀ * softGate Wg c₀ e := by
        rw [hWp0]; unfold softGate
        split_ifs with he
        · subst he; field_simp [hS0.ne']
        · field_simp [hS0.ne']; ring
      exact hd_eq ▸ hq
  have hout_c0 : HasDerivAt (fun t : ℝ => softMoEOut (Wp t) w c₀)
      (softGate Wg c₀ e₀ * (w e₀ - softMoEOut Wg w c₀)) 0 := by
    have hsum := HasDerivAt.sum (u := Finset.univ) fun e _ => (hgate e).mul_const (w e)
    have hd_eq : ∑ e : Fin E,
          ((if e = e₀ then softGate Wg c₀ e₀ else 0) - softGate Wg c₀ e₀ * softGate Wg c₀ e) * w e =
        softGate Wg c₀ e₀ * (w e₀ - softMoEOut Wg w c₀) := by
      unfold softMoEOut
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, mul_assoc]
      rw [← Finset.mul_sum]; ring
    have hsum' : HasDerivAt (fun t : ℝ => softMoEOut (Wp t) w c₀)
        (∑ e : Fin E,
          ((if e = e₀ then softGate Wg c₀ e₀ else 0) - softGate Wg c₀ e₀ * softGate Wg c₀ e) * w e) 0 := by
      convert hsum using 1; funext t; simp [softMoEOut]
    exact hd_eq ▸ hsum'
  have hsq : ∀ c : Fin E,
      HasDerivAt (fun t : ℝ => (softMoEOut (Wp t) w c - y c) ^ 2)
        (if c = c₀ then 2 * (softMoEOut Wg w c₀ - y c₀) *
          (softGate Wg c₀ e₀ * (w e₀ - softMoEOut Wg w c₀)) else 0) 0 := fun c => by
    by_cases hc : c = c₀
    · subst hc; simp only [↓reduceIte]
      have h1 := (hout_c0.sub_const (y c)).pow 2
      simpa [hWp0, mul_assoc] using h1
    · simp only [hc, ↓reduceIte]
      have hconst : (fun t : ℝ => (softMoEOut (Wp t) w c - y c) ^ 2) =
          fun _ => (softMoEOut Wg w c - y c) ^ 2 := by
        funext t; simp [softMoEOut, softGate, Wp, hc]
      rw [hconst]; exact hasDerivAt_const 0 _
  have hloss := (HasDerivAt.sum (u := Finset.univ) fun c _ => hsq c).const_mul (1 / (2 * (E : ℝ)))
  have hloss' : HasDerivAt (fun t : ℝ => softMoELoss (Wp t) w y)
      ((1 / (2 * (E : ℝ))) * ∑ c : Fin E, (if c = c₀ then 2 * (softMoEOut Wg w c₀ - y c₀) *
        (softGate Wg c₀ e₀ * (w e₀ - softMoEOut Wg w c₀)) else 0)) 0 := by
    convert hloss using 1; funext t; simp [softMoELoss]
  have hderiv_eq : (1 / (2 * (E : ℝ))) *
      ∑ c : Fin E, (if c = c₀ then 2 * (softMoEOut Wg w c₀ - y c₀) *
        (softGate Wg c₀ e₀ * (w e₀ - softMoEOut Wg w c₀)) else 0) =
      softMoEGradWg Wg w y e₀ c₀ := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ c₀)]
    unfold softMoEGradWg; field_simp [hEp]
  exact hderiv_eq ▸ hloss'

/-- Exact `E`-column shift gauge identity: every column sum of `softMoEGradWg` is `0`. -/
theorem softMoEGradWg_col_sum_zero {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (c : Fin E) :
    ∑ e : Fin E, softMoEGradWg Wg w y e c = 0 := by
  unfold softMoEGradWg
  have : ∑ e : Fin E, (1 / (E : ℝ)) * (softMoEOut Wg w c - y c) * softGate Wg c e *
        (w e - softMoEOut Wg w c) =
      (1 / (E : ℝ)) * (softMoEOut Wg w c - y c) *
        (∑ e : Fin E, softGate Wg c e * w e -
          (∑ e : Fin E, softGate Wg c e) * softMoEOut Wg w c) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [this, softGate_sum_one hE Wg c, one_mul]; unfold softMoEOut; ring

/-- Every column sum `∑ e, Wg e c` is identically conserved across all discrete GD steps. -/
theorem softMoEGDStep_col_sum_const {E : ℕ} (hE : 0 < E) (η : ℝ) (y : Fin E → ℝ)
    (st₀ : Matrix (Fin E) (Fin E) ℝ × (Fin E → ℝ)) (t : ℕ) (c : Fin E) :
    ∑ e : Fin E, ((softMoEGDStep η y)^[t] st₀).1 e c = ∑ e : Fin E, st₀.1 e c := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ∑ e : Fin E, (((softMoEGDStep η y)^[n] st₀).1 e c -
      η * softMoEGradWg ((softMoEGDStep η y)^[n] st₀).1 ((softMoEGDStep η y)^[n] st₀).2 y e c) = _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, softMoEGradWg_col_sum_zero hE, mul_zero, sub_zero, ih]

/-- Exact zero-init dead-gate saddle: `Wg = 0, w = 0` with zero-mean targets freezes forever. -/
theorem softMoEGDStep_dead_gate_saddle {E : ℕ} (_hE : 0 < E) (η : ℝ) {y : Fin E → ℝ}
    (hy0 : ∑ c : Fin E, y c = 0) :
    ∀ t : ℕ,
      (softMoEGDStep η y)^[t] (0, 0) = (0, 0) ∧
      softMoELoss (0 : Matrix (Fin E) (Fin E) ℝ) 0 y = (1 / (2 * (E : ℝ))) * ∑ c : Fin E, y c ^ 2 := by
  have hloss : softMoELoss (0 : Matrix (Fin E) (Fin E) ℝ) 0 y =
      (1 / (2 * (E : ℝ))) * ∑ c : Fin E, y c ^ 2 := by
    simp [softMoELoss, softMoEOut]
  have hfix : softMoEGDStep η y (0, 0) = (0, 0) := by
    apply Prod.ext
    · ext e c; simp [softMoEGDStep, softMoEGradWg, softMoEOut]
    · funext e
      have hgw : softMoEGradW (0 : Matrix (Fin E) (Fin E) ℝ) 0 y e = 0 := by
        unfold softMoEGradW
        have hg0 : ∀ c : Fin E, softGate (0 : Matrix (Fin E) (Fin E) ℝ) c e = 1 / (E : ℝ) :=
          fun c => by simp [softGate]
        simp only [softMoEOut, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, hg0]
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, hy0]; simp
      simp [softMoEGDStep, hgw]
  intro t; refine ⟨?_, hloss⟩
  induction t with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]

/-! ### 2. Exact All-`E = 2 K` Balanced-`±1` Symmetric Reduction -/

/-- Balanced `±1` sign vector on `Fin (2 * K)`. -/
def IsBalSign {K : ℕ} (s : Fin (2 * K) → ℝ) : Prop :=
  (∀ i : Fin (2 * K), s i = 1 ∨ s i = -1) ∧ ∑ i : Fin (2 * K), s i = 0

lemma balSign_sq {K : ℕ} {s : Fin (2 * K) → ℝ} (hs : IsBalSign s) (i : Fin (2 * K)) :
    s i ^ 2 = 1 := by rcases hs.1 i with h | h <;> rw [h] <;> norm_num

lemma balSign_card_same_opp {K : ℕ} {s : Fin (2 * K) → ℝ} (hs : IsBalSign s) (c : Fin (2 * K)) :
    (Finset.univ.filter fun e : Fin (2 * K) => s e = s c).card = K ∧
    (Finset.univ.filter fun e : Fin (2 * K) => s e ≠ s c).card = K := by
  have hpart : (Finset.univ.filter fun e => s e = s c).card +
      (Finset.univ.filter fun e => s e ≠ s c).card = 2 * K := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ e : Fin (2 * K), s e =
      s c * ((Finset.univ.filter fun e => s e = s c).card : ℝ) -
      s c * ((Finset.univ.filter fun e => s e ≠ s c).card : ℝ) := by
    have hsplit : ∑ e : Fin (2 * K), s e =
        ∑ e ∈ Finset.univ.filter (fun e => s e = s c), s e +
        ∑ e ∈ Finset.univ.filter (fun e => s e ≠ s c), s e := by
      simpa using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => s e = s c) s).symm
    have h1 : ∑ e ∈ Finset.univ.filter (fun e => s e = s c), s e =
        s c * ((Finset.univ.filter fun e => s e = s c).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ e ∈ Finset.univ.filter (fun e => s e ≠ s c), s e =
        -(s c * ((Finset.univ.filter fun e => s e ≠ s c).card : ℝ)) := by
      have hneg : ∀ e ∈ Finset.univ.filter (fun e => s e ≠ s c), s e = -s c := fun e he => by
        have hne := (Finset.mem_filter.mp he).2
        rcases hs.1 e with h1 | h1 <;> rcases hs.1 c with h2 | h2 <;> simp_all
      rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hsc_ne : s c ≠ 0 := by rcases hs.1 c with h | h <;> rw [h] <;> norm_num
  have hdiff : ((Finset.univ.filter fun e => s e = s c).card : ℝ) =
      ((Finset.univ.filter fun e => s e ≠ s c).card : ℝ) := by
    have h0 : s c * (((Finset.univ.filter fun e => s e = s c).card : ℝ) -
        ((Finset.univ.filter fun e => s e ≠ s c).card : ℝ)) = 0 := by linarith [hs.2, hsum]
    linarith [(mul_eq_zero.mp h0).resolve_left hsc_ne]
  have heq : (Finset.univ.filter fun e => s e = s c).card =
      (Finset.univ.filter fun e => s e ≠ s c).card := by exact_mod_cast hdiff
  omega

/-- `S_K × S_K`-symmetric gating matrix. -/
noncomputable def symWg {K : ℕ} (a b : ℝ) (s : Fin (2 * K) → ℝ) : Matrix (Fin (2 * K)) (Fin (2 * K)) ℝ :=
  Matrix.of fun e c => if s e = s c then a else b

/-- `S_K × S_K`-symmetric expert readout vector. -/
def symW {K : ℕ} (r : ℝ) (s : Fin (2 * K) → ℝ) : Fin (2 * K) → ℝ :=
  fun e => s e * r

lemma tanh_half_eq_exp_ratio (δ : ℝ) :
    (Real.exp δ - Real.exp 0) / (Real.exp δ + Real.exp 0) = Real.tanh (δ / 2) := by
  rw [Real.exp_zero, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp δ = Real.exp (δ / 2) * Real.exp (δ / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(δ / 2)) * Real.exp (δ / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (δ / 2) := Real.exp_pos _
  rw [h1]
  have hd1 : Real.exp (δ / 2) * Real.exp (δ / 2) + 1 ≠ 0 := by positivity
  have hcosh_pos : 0 < (Real.exp (δ / 2) + Real.exp (-(δ / 2))) / 2 := by positivity
  rw [div_eq_div_iff hd1 (by linarith)]
  nlinarith [h2]

/-- Exact softmax gate, output, loss, and `(r, δ)` GD reduction for ALL `K ≥ 1`. -/
theorem symMoE_exact_reduction {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ} (hs : IsBalSign s)
    (a b r : ℝ) :
    let δ := a - b
    let m := Real.tanh (δ / 2)
    (∀ c e, softGate (symWg a b s) c e =
      if s e = s c then (1 + m) / (2 * (K : ℝ)) else (1 - m) / (2 * (K : ℝ))) ∧
    (∀ c, softMoEOut (symWg a b s) (symW r s) c = s c * r * m) ∧
    softMoELoss (symWg a b s) (symW r s) s = (1 / 2 : ℝ) * (r * m - 1) ^ 2 := by
  intro δ m
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hgate : ∀ c e, softGate (symWg a b s) c e =
      if s e = s c then (1 + m) / (2 * (K : ℝ)) else (1 - m) / (2 * (K : ℝ)) := fun c e => by
    obtain ⟨hcs, hco⟩ := balSign_card_same_opp hs c
    have hsum : ∑ j : Fin (2 * K), Real.exp (symWg a b s j c) =
        (K : ℝ) * (Real.exp a + Real.exp b) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => s j = s c)]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j => s j = s c), Real.exp (symWg a b s j c) =
          (K : ℝ) * Real.exp a := by
        have hc1 : ∑ j ∈ Finset.univ.filter (fun j => s j = s c), Real.exp (symWg a b s j c) =
            ∑ _j ∈ Finset.univ.filter (fun j => s j = s c), Real.exp a :=
          Finset.sum_congr rfl fun j hj => by simp [symWg, (Finset.mem_filter.mp hj).2]
        rw [hc1, Finset.sum_const, hcs, nsmul_eq_mul]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j => s j ≠ s c), Real.exp (symWg a b s j c) =
          (K : ℝ) * Real.exp b := by
        have hc2 : ∑ j ∈ Finset.univ.filter (fun j => s j ≠ s c), Real.exp (symWg a b s j c) =
            ∑ _j ∈ Finset.univ.filter (fun j => s j ≠ s c), Real.exp b :=
          Finset.sum_congr rfl fun j hj => by simp [symWg, (Finset.mem_filter.mp hj).2]
        rw [hc2, Finset.sum_const, hco, nsmul_eq_mul]
      rw [h1, h2]; ring
    have hm_eq : m = (Real.exp a - Real.exp b) / (Real.exp a + Real.exp b) := by
      have ht := tanh_half_eq_exp_ratio (a - b)
      rw [Real.exp_zero] at ht
      have hfac : Real.exp a = Real.exp b * Real.exp (a - b) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hfac]
      have hbp : 0 < Real.exp b := Real.exp_pos _
      rw [show m = Real.tanh ((a - b) / 2) from rfl, ← ht]
      field_simp [show Real.exp b + Real.exp (a - b) * Real.exp b ≠ 0 by positivity,
        show Real.exp (a - b) + 1 ≠ 0 by positivity]
    unfold softGate; rw [hsum, hm_eq]
    have habp : 0 < Real.exp a + Real.exp b := by positivity
    split_ifs with he
    · simp only [symWg, Matrix.of_apply, he, ↓reduceIte]; field_simp [hKp.ne', habp.ne']; ring
    · simp only [symWg, Matrix.of_apply, he, ↓reduceIte]; field_simp [hKp.ne', habp.ne']; ring
  have hout : ∀ c, softMoEOut (symWg a b s) (symW r s) c = s c * r * m := fun c => by
    obtain ⟨hcs, hco⟩ := balSign_card_same_opp hs c
    unfold softMoEOut
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => s e = s c)]
    have h1 : ∑ e ∈ Finset.univ.filter (fun e => s e = s c),
          softGate (symWg a b s) c e * symW r s e = s c * r * (1 + m) / 2 := by
      have hc1 : ∑ e ∈ Finset.univ.filter (fun e => s e = s c),
            softGate (symWg a b s) c e * symW r s e =
          ∑ _e ∈ Finset.univ.filter (fun e => s e = s c), ((1 + m) / (2 * (K : ℝ)) * (s c * r)) :=
        Finset.sum_congr rfl fun e he => by
          rw [hgate, if_pos (Finset.mem_filter.mp he).2]
          simp only [symW, (Finset.mem_filter.mp he).2]
      rw [hc1, Finset.sum_const, hcs, nsmul_eq_mul]
      field_simp [hKp.ne']
    have h2 : ∑ e ∈ Finset.univ.filter (fun e => s e ≠ s c),
          softGate (symWg a b s) c e * symW r s e = -(s c * r * (1 - m) / 2) := by
      have hneg : ∀ e ∈ Finset.univ.filter (fun e => s e ≠ s c), s e = -s c := fun e he => by
        have hne := (Finset.mem_filter.mp he).2
        rcases hs.1 e with h1' | h1' <;> rcases hs.1 c with h2' | h2' <;> simp_all
      have hc2 : ∑ e ∈ Finset.univ.filter (fun e => s e ≠ s c),
            softGate (symWg a b s) c e * symW r s e =
          ∑ _e ∈ Finset.univ.filter (fun e => s e ≠ s c), ((1 - m) / (2 * (K : ℝ)) * (-s c * r)) :=
        Finset.sum_congr rfl fun e he => by
          rw [hgate, if_neg (Finset.mem_filter.mp he).2]
          simp only [symW, hneg e he]
      rw [hc2, Finset.sum_const, hco, nsmul_eq_mul]
      field_simp [hKp.ne']
    rw [h1, h2]; ring
  have hloss : softMoELoss (symWg a b s) (symW r s) s = (1 / 2 : ℝ) * (r * m - 1) ^ 2 := by
    unfold softMoELoss
    have hterm : ∀ c : Fin (2 * K), (softMoEOut (symWg a b s) (symW r s) c - s c) ^ 2 =
        (r * m - 1) ^ 2 := fun c => by
      rw [hout c, show s c * r * m - s c = s c * (r * m - 1) by ring, mul_pow, balSign_sq hs c, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hKp.ne']
  exact ⟨hgate, hout, hloss⟩

/-- Exact full-`4 K² + 2 K`-parameter discrete GD step closure on the symmetric manifold. -/
theorem symMoE_gd_step_exact {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ} (hs : IsBalSign s)
    (η a b r : ℝ) :
    let m := Real.tanh ((a - b) / 2)
    let da := η / (4 * (K : ℝ) ^ 2) * r * (1 - r * m) * (1 - m ^ 2)
    let dr := η / (2 * (K : ℝ)) * (1 - r * m) * m
    softMoEGDStep η s (symWg a b s, symW r s) =
      (symWg (a + da) (b - da) s, symW (r + dr) s) := by
  intro m da dr
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨hgate, hout, _⟩ := symMoE_exact_reduction hK hs a b r
  apply Prod.ext
  · ext e c
    simp only [softMoEGDStep, Matrix.of_apply, softMoEGradWg]
    rw [hout c, hgate c e]
    simp only [symWg, symW, Matrix.of_apply]
    split_ifs with he
    · rw [he]
      dsimp only [da]
      push_cast
      rcases hs.1 c with hc | hc <;> rw [hc] <;> field_simp [hKp.ne'] <;> ring
    · have hneg : s e = -s c := by
        rcases hs.1 e with h1 | h1 <;> rcases hs.1 c with h2 | h2 <;> simp_all
      rw [hneg]
      dsimp only [da]
      push_cast
      rcases hs.1 c with hc | hc <;> rw [hc] <;> field_simp [hKp.ne'] <;> ring
  · funext e
    obtain ⟨hcs, hco⟩ := balSign_card_same_opp hs e
    simp only [softMoEGDStep, softMoEGradW, symW]
    have hsum : ∑ c : Fin (2 * K), (softMoEOut (symWg a b s) (symW r s) c - s c) *
          softGate (symWg a b s) c e = s e * (r * m - 1) * m := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => s c = s e)]
      have h1 : ∑ c ∈ Finset.univ.filter (fun c => s c = s e),
            (softMoEOut (symWg a b s) (symW r s) c - s c) * softGate (symWg a b s) c e =
          s e * (r * m - 1) * (1 + m) / 2 := by
        have hc1 : ∑ c ∈ Finset.univ.filter (fun c => s c = s e),
              (softMoEOut (symWg a b s) (symW r s) c - s c) * softGate (symWg a b s) c e =
            ∑ _c ∈ Finset.univ.filter (fun c => s c = s e),
              ((s e * r * m - s e) * ((1 + m) / (2 * (K : ℝ)))) :=
          Finset.sum_congr rfl fun c hc => by
            have hec : s c = s e := (Finset.mem_filter.mp hc).2
            rw [hout c, hgate c e, if_pos hec.symm, hec]
        rw [hc1, Finset.sum_const, hcs, nsmul_eq_mul]
        field_simp [hKp.ne']
      have h2 : ∑ c ∈ Finset.univ.filter (fun c => s c ≠ s e),
            (softMoEOut (symWg a b s) (symW r s) c - s c) * softGate (symWg a b s) c e =
          -(s e * (r * m - 1) * (1 - m) / 2) := by
        have hneg : ∀ c ∈ Finset.univ.filter (fun c => s c ≠ s e), s c = -s e := fun c hc => by
          have hne := (Finset.mem_filter.mp hc).2
          rcases hs.1 c with h1' | h1' <;> rcases hs.1 e with h2' | h2' <;> simp_all
        have hc2 : ∑ c ∈ Finset.univ.filter (fun c => s c ≠ s e),
              (softMoEOut (symWg a b s) (symW r s) c - s c) * softGate (symWg a b s) c e =
            ∑ _c ∈ Finset.univ.filter (fun c => s c ≠ s e),
              ((-s e * r * m - -s e) * ((1 - m) / (2 * (K : ℝ)))) :=
          Finset.sum_congr rfl fun c hc => by
            have hne : s e ≠ s c := Ne.symm (Finset.mem_filter.mp hc).2
            rw [hout c, hgate c e, if_neg hne, hneg c hc]
        rw [hc2, Finset.sum_const, hco, nsmul_eq_mul]
        field_simp [hKp.ne']; ring
      rw [h1, h2]; ring
    rw [hsum]; dsimp only [dr]; push_cast; field_simp [hKp.ne']; ring

/-! ### 3. Exact Hyperbolic Noether Conservation & `Θ(E^{-1/4})` Finite-Confidence Law -/

/-- **Exact All-`E = 2 K` Hyperbolic Conservation Law**:
Along continuous gradient flow of the jointly trained `(W_g, w)` softmax-gated MoE,
`r(t)² - 2 K sinh²(δ(t) / 2)` is identically constant for ALL `K ≥ 1` and ALL `T ≥ 0`! -/
theorem symMoE_hyperbolic_conservation_Icc {K : ℕ} (hK : 0 < K)
    {r δ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt r (1 / (2 * (K : ℝ)) * (1 - r t * Real.tanh (δ t / 2)) * Real.tanh (δ t / 2)) t)
    (hδ : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt δ (1 / (2 * (K : ℝ) ^ 2) * r t * (1 - r t * Real.tanh (δ t / 2)) *
        (1 - Real.tanh (δ t / 2) ^ 2)) t) :
    ∀ t ∈ Set.Icc 0 T,
      r t ^ 2 - 2 * (K : ℝ) * Real.sinh (δ t / 2) ^ 2 =
        r 0 ^ 2 - 2 * (K : ℝ) * Real.sinh (δ 0 / 2) ^ 2 := by
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let I : ℝ → ℝ := fun t => r t ^ 2 - 2 * (K : ℝ) * Real.sinh (δ t / 2) ^ 2
  have hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt I 0 t := fun t ht => by
    have h1 : HasDerivAt (fun s => r s ^ 2)
        (2 * r t * (1 / (2 * (K : ℝ)) * (1 - r t * Real.tanh (δ t / 2)) * Real.tanh (δ t / 2))) t := by
      simpa [mul_assoc] using (hr t ht).pow 2
    have hhalf : HasDerivAt (fun s => δ s / 2)
        ((1 / (2 * (K : ℝ) ^ 2) * r t * (1 - r t * Real.tanh (δ t / 2)) *
          (1 - Real.tanh (δ t / 2) ^ 2)) / 2) t := (hδ t ht).div_const 2
    have hsinh : HasDerivAt (fun s => Real.sinh (δ s / 2))
        (Real.cosh (δ t / 2) * ((1 / (2 * (K : ℝ) ^ 2) * r t * (1 - r t * Real.tanh (δ t / 2)) *
          (1 - Real.tanh (δ t / 2) ^ 2)) / 2)) t := hhalf.sinh
    have h2 : HasDerivAt (fun s => 2 * (K : ℝ) * Real.sinh (δ s / 2) ^ 2)
        (2 * (K : ℝ) * (2 * Real.sinh (δ t / 2) *
          (Real.cosh (δ t / 2) * ((1 / (2 * (K : ℝ) ^ 2) * r t * (1 - r t * Real.tanh (δ t / 2)) *
            (1 - Real.tanh (δ t / 2) ^ 2)) / 2)))) t := by
      simpa [mul_assoc] using (hsinh.pow 2).const_mul (2 * (K : ℝ))
    have hc : Real.cosh (δ t / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hsech : 1 - Real.tanh (δ t / 2) ^ 2 = 1 / Real.cosh (δ t / 2) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]
      linarith [Real.cosh_sq_sub_sinh_sq (δ t / 2)]
    have hzero : 2 * r t * (1 / (2 * (K : ℝ)) * (1 - r t * Real.tanh (δ t / 2)) * Real.tanh (δ t / 2)) -
        2 * (K : ℝ) * (2 * Real.sinh (δ t / 2) *
          (Real.cosh (δ t / 2) * ((1 / (2 * (K : ℝ) ^ 2) * r t * (1 - r t * Real.tanh (δ t / 2)) *
            (1 - Real.tanh (δ t / 2) ^ 2)) / 2))) = 0 := by
      rw [hsech, Real.tanh_eq_sinh_div_cosh]; field_simp [hKp.ne', hc]; ring
    exact hzero ▸ (h1.sub h2)
  have hcont : ContinuousOn I (Set.Icc 0 T) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo 0 T, deriv I t = 0 := fun t ht =>
    (hderiv t ⟨ht.1.le, ht.2.le⟩).deriv
  have hmono : MonotoneOn I (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; rw [hdiff x hx])
  have hanti : AntitoneOn I (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; rw [hdiff x hx])
  intro t ht
  exact le_antisymm (hanti ⟨le_rfl, hT⟩ ht ht.1) (hmono ⟨le_rfl, hT⟩ ht ht.1)

/-- **Sharp Finite-Confidence `Θ(E^{-1/4})` Zero-Loss Scaling Law**:
Starting from exact uniform gate `δ₀ = 0` and `0 < r₀ ≤ 1`, ANY zero-loss point `(r, δ)`
(`r * tanh(δ/2) = 1`) on the conserved hyperbola `r² - 2 K sinh²(δ/2) = r₀²` obeys:
`1 / (2 √(2 K)) ≤ tanh²(δ/2) ≤ 1 / √(2 K)` and `√(2 K) ≤ r² ≤ 2 √(2 K)`! -/
theorem symMoE_zero_loss_confidence_scaling {K : ℕ} (hK : 0 < K) {r₀ r δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hcons : r ^ 2 - 2 * (K : ℝ) * Real.sinh (δ / 2) ^ 2 = r₀ ^ 2)
    (hzero : r * Real.tanh (δ / 2) = 1) :
    let m := Real.tanh (δ / 2)
    1 / (2 * Real.sqrt (2 * (K : ℝ))) ≤ m ^ 2 ∧
    m ^ 2 ≤ 1 / Real.sqrt (2 * (K : ℝ)) ∧
    Real.sqrt (2 * (K : ℝ)) ≤ r ^ 2 ∧
    r ^ 2 ≤ 2 * Real.sqrt (2 * (K : ℝ)) := by
  intro m
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hc_pos : 0 < Real.cosh (δ / 2) := Real.cosh_pos _
  have hm_sq_lt : m ^ 2 < 1 := by
    have h1 : 1 - m ^ 2 = 1 / Real.cosh (δ / 2) ^ 2 := by
      dsimp only [m]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_pos.ne']
      linarith [Real.cosh_sq_sub_sinh_sq (δ / 2)]
    have : 0 < 1 - m ^ 2 := h1 ▸ by positivity
    linarith
  have hm_ne : m ≠ 0 := fun h => by
    have hz : r * m = 1 := hzero
    rw [h, mul_zero] at hz; norm_num at hz
  have hm_sq_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm_ne
  have hsinh_eq : Real.sinh (δ / 2) ^ 2 = m ^ 2 / (1 - m ^ 2) := by
    have h1 : Real.cosh (δ / 2) ^ 2 - Real.sinh (δ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hden : 1 - (Real.sinh (δ / 2) / Real.cosh (δ / 2)) ^ 2 ≠ 0 := by
      rw [← Real.tanh_eq_sinh_div_cosh]; linarith
    dsimp only [m]; rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc_pos.ne', hden]; nlinarith
  have hr_sq : r ^ 2 = 1 / m ^ 2 := by
    have h1 : r ^ 2 * m ^ 2 = 1 := by
      calc r ^ 2 * m ^ 2 = (r * m) ^ 2 := by ring
        _ = 1 := by rw [hzero]; norm_num
    rw [eq_div_iff hm_sq_pos.ne']; linarith
  have hpoly : 2 * (K : ℝ) * m ^ 4 + (1 + r₀ ^ 2) * m ^ 2 - r₀ ^ 2 * m ^ 4 = 1 := by
    rw [hr_sq, hsinh_eq] at hcons
    have h1m : 1 - m ^ 2 ≠ 0 := by linarith
    have hmul := congrArg (· * (m ^ 2 * (1 - m ^ 2))) hcons
    field_simp [hm_ne, hm_sq_pos.ne', h1m] at hmul
    nlinarith
  have hr0_sq : r₀ ^ 2 ≤ 1 := by nlinarith
  have hsq2K_pos : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsq2K_sq : Real.sqrt (2 * (K : ℝ)) ^ 2 = 2 * (K : ℝ) := Real.sq_sqrt (by positivity)
  have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hsq2K_ge : Real.sqrt 2 ≤ Real.sqrt (2 * (K : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hm_hi : m ^ 2 ≤ 1 / Real.sqrt (2 * (K : ℝ)) := by
    have h2Km4 : 2 * (K : ℝ) * m ^ 4 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr0_sq) (sq_nonneg (m ^ 2)),
        mul_nonneg hm_sq_pos.le (sub_nonneg.mpr hm_sq_lt.le)]
    have hsq : (m ^ 2) ^ 2 ≤ (1 / Real.sqrt (2 * (K : ℝ))) ^ 2 := by
      rw [div_pow, one_pow, hsq2K_sq, le_div_iff₀ (by positivity)]; nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hm_lo : 1 / (2 * Real.sqrt (2 * (K : ℝ))) ≤ m ^ 2 := by
    by_contra hlt; push_neg at hlt
    have hs := hlt.le
    have h4 : m ^ 4 ≤ (1 / (2 * Real.sqrt (2 * (K : ℝ)))) ^ 2 := by
      have := pow_le_pow_left₀ hm_sq_pos.le hs 2; simpa [← pow_mul] using this
    have hterm1 : 2 * (K : ℝ) * m ^ 4 ≤ 1 / 4 := by
      have h1 : 2 * (K : ℝ) * (1 / (2 * Real.sqrt (2 * (K : ℝ)))) ^ 2 = 1 / 4 := by
        rw [div_pow, one_pow, mul_pow, hsq2K_sq]; field_simp [hKp.ne']; ring
      nlinarith
    have hterm2 : 2 * m ^ 2 < 3 / 4 := by
      have h1 : 1 / Real.sqrt (2 * (K : ℝ)) < 3 / 4 := by
        rw [div_lt_iff₀ hsq2K_pos]
        have hsqrt2 : (4 / 3 : ℝ) < Real.sqrt 2 := by
          have : (4 / 3 : ℝ) ^ 2 < 2 := by norm_num
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        linarith
      linarith [hlt, show 2 * (1 / (2 * Real.sqrt (2 * (K : ℝ)))) = 1 / Real.sqrt (2 * (K : ℝ)) by ring]
    have hm2_bd : (1 + r₀ ^ 2) * m ^ 2 ≤ 2 * m ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hr0_sq]) hm_sq_pos.le
    linarith [hpoly, hterm1, hterm2, hm2_bd, mul_nonneg (sq_nonneg r₀) (sq_nonneg (m ^ 2))]
  have hr_lo : Real.sqrt (2 * (K : ℝ)) ≤ r ^ 2 := by
    rw [hr_sq, le_div_iff₀ hm_sq_pos]
    have := (le_div_iff₀ hsq2K_pos).mp hm_hi; linarith
  have hr_hi : r ^ 2 ≤ 2 * Real.sqrt (2 * (K : ℝ)) := by
    rw [hr_sq, div_le_iff₀ hm_sq_pos]
    have := (div_le_iff₀ (mul_pos (by norm_num) hsq2K_pos)).mp hm_lo; linarith
  exact ⟨hm_lo, hm_hi, hr_lo, hr_hi⟩

/-! ### 4. Unconditional Uniform-Gate (`p = 1/E`) Global Linear Discrete-GD Convergence -/

/-- Exact 2-variable symmetric GD recursion `(r_t, δ_t)` matching `softMoEGDStep`. -/
noncomputable def symMoETraj (K : ℕ) (η r₀ δ₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r₀, δ₀)
  | t + 1 =>
    let st := symMoETraj K η r₀ δ₀ t
    let m := Real.tanh (st.2 / 2)
    (st.1 + η / (2 * (K : ℝ)) * (1 - st.1 * m) * m,
     st.2 + η / (2 * (K : ℝ) ^ 2) * st.1 * (1 - st.1 * m) * (1 - m ^ 2))

private lemma tanh_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 - Real.tanh y ^ 2) * (y - x) ≤ Real.tanh y - Real.tanh x ∧
    Real.tanh y - Real.tanh x ≤ (1 - Real.tanh x ^ 2) * (y - x) := by
  have hderiv : ∀ z : ℝ, HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := fun z => by
    have h := (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne'
    have heq : (Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2 =
        1 - Real.tanh z ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos z).ne']
    have htan : Real.tanh = fun u => Real.sinh u / Real.cosh u :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [htan]; exact h.congr_deriv (by simpa [Real.tanh_eq_sinh_div_cosh] using heq)
  by_cases he : x = y
  · subst he; simp
  · have hlt : x < y := lt_of_le_of_ne hxy he
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z => 1 - Real.tanh z ^ 2) hlt
      (fun z _ => (hderiv z).continuousAt.continuousWithinAt)
      (fun z _ => hderiv z)
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.tanh a ≤ Real.tanh b := fun a b _ hab =>
      monotone_of_deriv_nonneg (fun z => (hderiv z).differentiableAt)
        (fun z => by
          rw [(hderiv z).deriv]
          have : 1 - Real.tanh z ^ 2 = 1 / Real.cosh z ^ 2 := by
            rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos z).ne']
            linarith [Real.cosh_sq_sub_sinh_sq z]
          rw [this]; positivity) hab
    have ht_nn : 0 ≤ Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos _).le
    have hlo : Real.tanh x ≤ Real.tanh ξ := hmono x ξ hx hξ.1.le
    have hhi : Real.tanh ξ ≤ Real.tanh y := hmono ξ y (hx.trans hξ.1.le) hξ.2.le
    have h1 : 1 - Real.tanh y ^ 2 ≤ 1 - Real.tanh ξ ^ 2 := by nlinarith
    have h2 : 1 - Real.tanh ξ ^ 2 ≤ 1 - Real.tanh x ^ 2 := by nlinarith
    have hsub : 0 < y - x := sub_pos.mpr hlt
    have heq : Real.tanh y - Real.tanh x = (1 - Real.tanh ξ ^ 2) * (y - x) :=
      (div_eq_iff hsub.ne').mp hmv.symm
    rw [heq]; exact ⟨mul_le_mul_of_nonneg_right h1 hsub.le, mul_le_mul_of_nonneg_right h2 hsub.le⟩

private lemma sinh_sq_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * Real.sinh x * Real.cosh x * (y - x) ≤ Real.sinh y ^ 2 - Real.sinh x ^ 2 := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun u => Real.sinh u ^ 2) (2 * Real.sinh z * Real.cosh z) z :=
    fun z => by simpa [mul_assoc] using (Real.hasDerivAt_sinh z).pow 2
  by_cases he : x = y
  · subst he; simp
  · have hlt : x < y := lt_of_le_of_ne hxy he
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun u => Real.sinh u ^ 2)
      (fun z => 2 * Real.sinh z * Real.cosh z) hlt
      (fun z _ => (hderiv z).continuousAt.continuousWithinAt)
      (fun z _ => hderiv z)
    have hsh : Real.sinh x ≤ Real.sinh ξ := Real.sinh_le_sinh.mpr hξ.1.le
    have hch : Real.cosh x ≤ Real.cosh ξ := by
      have h1 : Real.sinh x ^ 2 ≤ Real.sinh ξ ^ 2 :=
        pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hx) hsh 2
      have hsq : Real.cosh x ^ 2 ≤ Real.cosh ξ ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_sq_sub_sinh_sq ξ]
      exact le_of_sq_le_sq hsq (Real.cosh_pos _).le
    have hprod : Real.sinh x * Real.cosh x ≤ Real.sinh ξ * Real.cosh ξ :=
      mul_le_mul hsh hch (Real.cosh_pos _).le (Real.sinh_nonneg_iff.mpr (hx.trans hξ.1.le))
    have hsub : 0 < y - x := sub_pos.mpr hlt
    have heq : Real.sinh y ^ 2 - Real.sinh x ^ 2 = (2 * Real.sinh ξ * Real.cosh ξ) * (y - x) :=
      (div_eq_iff hsub.ne').mp hmv.symm
    rw [heq]; nlinarith

private lemma sinh_sq_eq_tanh_sq_div (x : ℝ) :
    Real.sinh x ^ 2 = Real.tanh x ^ 2 / (1 - Real.tanh x ^ 2) := by
  have hc := Real.cosh_pos x
  have h1 := Real.cosh_sq_sub_sinh_sq x
  have hden : 1 - (Real.sinh x / Real.cosh x) ^ 2 ≠ 0 := by
    have : (Real.sinh x / Real.cosh x) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hc)]; linarith only [h1]
    linarith only [this]
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne', hden]; nlinarith only [h1]

private lemma symMoE_base_inv {K : ℕ} (hK : 0 < K) {η r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hη : 0 < η) (hη_div_K : η / (K : ℝ) ≤ 1 / 32) :
    let δ1 := η / (2 * (K : ℝ) ^ 2) * r₀
    r₀ ≤ r₀ ∧ 0 < δ1 ∧
    r₀ * Real.tanh (δ1 / 2) < 1 ∧
    r₀ ^ 2 ≤ r₀ ^ 2 + 4 * (K : ℝ) * Real.sinh (δ1 / 2) ^ 2 ∧
    r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh (δ1 / 2) ^ 2 ≤ r₀ ^ 2 ∧
    η / (8 * (K : ℝ) ^ 2) * r₀ ≤ Real.tanh (δ1 / 2) ∧
    Real.tanh (δ1 / 2) ≤ 9 / 10 := by
  intro δ1
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hδ1_le : δ1 / 2 ≤ 1 / 64 := by
    dsimp only [δ1]
    rw [show η / (2 * (K : ℝ) ^ 2) * r₀ / 2 = (η / (K : ℝ)) * (r₀ / (4 * (K : ℝ))) by ring]
    have hrK : r₀ / (4 * (K : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr₀1, hK1]
    calc η / (K : ℝ) * (r₀ / (4 * (K : ℝ)))
        ≤ (1 / 32 : ℝ) * (1 / 4) := mul_le_mul hη_div_K hrK (by positivity) (by norm_num)
      _ ≤ 1 / 64 := by norm_num
  have hδ1_nn : 0 < δ1 / 2 := by dsimp only [δ1]; positivity
  have hch1 : Real.cosh (δ1 / 2) ≤ 2 := by
    have h1 := Real.exp_bound (show |δ1 / 2| ≤ 1 by rw [abs_of_pos hδ1_nn]; linarith only [hδ1_le])
      (n := 2) (by decide)
    have h1' := (abs_le.mp h1).2
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_pos hδ1_nn] at h1'
    have h2 := Real.exp_le_one_iff.mpr (show -(δ1 / 2) ≤ 0 by linarith only [hδ1_nn])
    rw [Real.cosh_eq]; nlinarith only [h1', h2, hδ1_nn, hδ1_le]
  have hsh1_lo : δ1 / 2 ≤ Real.sinh (δ1 / 2) := by
    have hm := monotone_of_deriv_nonneg
      (fun u => ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).differentiableAt)
      (fun u => by
        rw [((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).deriv]
        have : 1 ≤ Real.cosh u := by
          nlinarith only [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u, sq_nonneg (Real.sinh u)]
        linarith only [this]) hδ1_nn.le
    simpa using hm
  have hsh1_hi : Real.sinh (δ1 / 2) ≤ δ1 := by
    have h1 := Real.exp_bound (show |δ1 / 2| ≤ 1 by rw [abs_of_pos hδ1_nn]; linarith only [hδ1_le])
      (n := 2) (by decide)
    have h1' := (abs_le.mp h1).2
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_pos hδ1_nn] at h1'
    have h2 := Real.add_one_le_exp (-(δ1 / 2))
    rw [Real.sinh_eq]; nlinarith only [h1', h2, hδ1_nn, hδ1_le]
  have hm1_lo : η / (8 * (K : ℝ) ^ 2) * r₀ ≤ Real.tanh (δ1 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)]
    have : η / (8 * (K : ℝ) ^ 2) * r₀ = (δ1 / 2) / 2 := by dsimp only [δ1]; ring
    rw [this]; nlinarith only [hch1, hsh1_lo, hδ1_nn]
  have hm1_hi : Real.tanh (δ1 / 2) ≤ δ1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
    have hch_ge1 : 1 ≤ Real.cosh (δ1 / 2) := by
      nlinarith only [Real.cosh_sq_sub_sinh_sq (δ1 / 2), Real.cosh_pos (δ1 / 2),
        sq_nonneg (Real.sinh (δ1 / 2))]
    nlinarith only [hch_ge1, hsh1_hi, hδ1_nn]
  have hlo1 : r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh (δ1 / 2) ^ 2 ≤ r₀ ^ 2 := by
    have hsh2 : Real.sinh (δ1 / 2) ^ 2 ≤ δ1 ^ 2 :=
      pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hδ1_nn.le) hsh1_hi 2
    have hd2 : (K : ℝ) / 3 * δ1 ^ 2 ≤ r₀ ^ 2 / 2 := by
      dsimp only [δ1]
      have h1 : (K : ℝ) / 3 * (η / (2 * (K : ℝ) ^ 2) * r₀) ^ 2 =
          (1 / 12 : ℝ) * ((η / (K : ℝ)) ^ 2 / (K : ℝ)) * r₀ ^ 2 := by
        field_simp [hKp.ne']; ring
      rw [h1]
      have hsqη : (η / (K : ℝ)) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hη_div_K 2
      have h2 : (η / (K : ℝ)) ^ 2 / (K : ℝ) ≤ (1 / 32 : ℝ) ^ 2 := by
        rw [div_le_iff₀ hKp]
        calc (η / (K : ℝ)) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := hsqη
          _ = (1 / 32 : ℝ) ^ 2 * 1 := by ring
          _ ≤ (1 / 32 : ℝ) ^ 2 * (K : ℝ) := mul_le_mul_of_nonneg_left hK1 (by norm_num)
      have h3 : (1 / 12 : ℝ) * ((η / (K : ℝ)) ^ 2 / (K : ℝ)) * r₀ ^ 2 ≤
          (1 / 12 : ℝ) * (1 / 32 : ℝ) ^ 2 * r₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (sq_nonneg r₀)
      linarith only [h3, sq_nonneg r₀]
    have h4 : (K : ℝ) / 3 * Real.sinh (δ1 / 2) ^ 2 ≤ (K : ℝ) / 3 * δ1 ^ 2 :=
      mul_le_mul_of_nonneg_left hsh2 (by positivity)
    linarith only [h4, hd2]
  refine ⟨le_rfl, by linarith only [hδ1_nn], ?_, ?_, hlo1, hm1_lo, by linarith only [hm1_hi, hδ1_le]⟩
  · calc r₀ * Real.tanh (δ1 / 2) ≤ 1 * δ1 := mul_le_mul hr₀1 hm1_hi
          (by rw [Real.tanh_eq_sinh_div_cosh]
              exact div_nonneg (Real.sinh_nonneg_iff.mpr hδ1_nn.le) (Real.cosh_pos _).le)
          (by norm_num)
      _ < 1 := by linarith only [hδ1_le]
  · linarith only [mul_nonneg (by positivity : 0 ≤ 4 * (K : ℝ)) (sq_nonneg (Real.sinh (δ1 / 2)))]

private lemma symMoE_step_lower {K : ℕ} (hK : 0 < K) {η r₀ r δ : ℝ}
    (hη : 0 < η) (hr_pos : 0 < r) (hδ_pos : 0 < δ)
    (hm_nn : 0 ≤ Real.tanh (δ / 2))
    (hΔ_pos : 0 < 1 - r * Real.tanh (δ / 2))
    (hΔ_le1 : 1 - r * Real.tanh (δ / 2) ≤ 1)
    (hsech_lo : 19 / 100 ≤ 1 - Real.tanh (δ / 2) ^ 2)
    (hlo_c : r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh (δ / 2) ^ 2 ≤ r ^ 2)
    (hm_lb : η / (8 * (K : ℝ) ^ 2) * r ≤ Real.tanh (δ / 2))
    (hε_le : η / (2 * (K : ℝ) ^ 2) * r * (1 - r * Real.tanh (δ / 2)) *
      (1 - Real.tanh (δ / 2) ^ 2) / 2 ≤ 1 / 12) :
    let m := Real.tanh (δ / 2)
    let Δ := 1 - r * m
    let r' := r + η / (2 * (K : ℝ)) * Δ * m
    let δ' := δ + η / (2 * (K : ℝ) ^ 2) * r * Δ * (1 - m ^ 2)
    r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh (δ' / 2) ^ 2 ≤ r' ^ 2 := by
  intro m Δ r' δ'
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsech_pos : 0 < 1 - m ^ 2 := by linarith only [hsech_lo]
  set x := δ / 2
  set dδ := η / (2 * (K : ℝ) ^ 2) * r * Δ * (1 - m ^ 2)
  set ε := dδ / 2
  have hx_pos : 0 < x := by dsimp only [x]; linarith only [hδ_pos]
  have hdδ_pos : 0 < dδ := mul_pos (mul_pos (mul_pos (by positivity) hr_pos) hΔ_pos) hsech_pos
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith only [hdδ_pos]
  have hadd : Real.sinh (δ' / 2) ^ 2 - Real.sinh x ^ 2 =
      2 * Real.sinh x * Real.cosh x * (Real.cosh ε * Real.sinh ε) +
      (Real.cosh x ^ 2 + Real.sinh x ^ 2) * Real.sinh ε ^ 2 := by
    have hs_add : Real.sinh (δ' / 2) = Real.sinh x * Real.cosh ε + Real.cosh x * Real.sinh ε := by
      rw [show δ' / 2 = x + ε by dsimp only [δ', dδ, x, ε]; ring]; exact Real.sinh_add x ε
    rw [hs_add]; nlinarith only [Real.cosh_sq_sub_sinh_sq ε]
  have hch_ε : Real.cosh ε ≤ 11 / 10 := by
    have h1 := Real.exp_bound (show |ε| ≤ 1 by rw [abs_of_pos hε_pos]; linarith only [hε_le])
      (n := 2) (by decide)
    have h1' := (abs_le.mp h1).2
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_pos hε_pos] at h1'
    have h2 := Real.exp_le_one_iff.mpr (show -ε ≤ 0 by linarith only [hε_pos])
    rw [Real.cosh_eq]; nlinarith only [h1', h2, hε_pos, hε_le]
  have hsh_ε : Real.sinh ε ≤ (11 / 10 : ℝ) * ε := by
    have h1 := Real.exp_bound (show |ε| ≤ 1 by rw [abs_of_pos hε_pos]; linarith only [hε_le])
      (n := 2) (by decide)
    have h1' := (abs_le.mp h1).2
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_pos hε_pos] at h1'
    have h2 := Real.add_one_le_exp (-ε)
    rw [Real.sinh_eq]; nlinarith only [h1', h2, hε_pos, hε_le]
  have hsech : 1 - m ^ 2 = 1 / Real.cosh x ^ 2 := by
    dsimp only [m, x]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']
    linarith only [Real.cosh_sq_sub_sinh_sq (δ / 2)]
  have ht1_val : 2 * Real.sinh x * Real.cosh x * ε = η / (2 * (K : ℝ) ^ 2) * r * Δ * m := by
    dsimp only [ε, dδ]; rw [hsech, show m = Real.sinh x / Real.cosh x from Real.tanh_eq_sinh_div_cosh _]
    field_simp [hKp.ne', (Real.cosh_pos x).ne']
  have ht1_bd : (K : ℝ) / 3 * (2 * Real.sinh x * Real.cosh x * (Real.cosh ε * Real.sinh ε)) ≤
      (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ * m) := by
    have hcs : Real.cosh ε * Real.sinh ε ≤ (3 / 2 : ℝ) * ε := by
      calc Real.cosh ε * Real.sinh ε
          ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) * ε) :=
            mul_le_mul hch_ε hsh_ε (Real.sinh_nonneg_iff.mpr hε_pos.le) (by norm_num)
        _ ≤ (3 / 2 : ℝ) * ε := by linarith only [hε_pos]
    have hmul : (K : ℝ) / 3 * (2 * Real.sinh x * Real.cosh x * ((3 / 2 : ℝ) * ε)) =
        (1 / 4 : ℝ) * (η / (K : ℝ) * r * Δ * m) := by
      rw [show (K : ℝ) / 3 * (2 * Real.sinh x * Real.cosh x * ((3 / 2 : ℝ) * ε)) =
          (K : ℝ) / 2 * (2 * Real.sinh x * Real.cosh x * ε) by ring, ht1_val]
      field_simp [hKp.ne']; ring
    have hstep1' : (K : ℝ) / 3 * (2 * Real.sinh x * Real.cosh x * (Real.cosh ε * Real.sinh ε)) ≤
        (K : ℝ) / 3 * (2 * Real.sinh x * Real.cosh x * ((3 / 2 : ℝ) * ε)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcs
          (mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr hx_pos.le)) (Real.cosh_pos x).le))
        (by positivity)
    have hpos_rhs : 0 ≤ η / (K : ℝ) * r * Δ * m :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr_pos.le) hΔ_pos.le) hm_nn
    linarith only [hstep1', hmul, hpos_rhs]
  have ht2_bd : (K : ℝ) / 3 * ((Real.cosh x ^ 2 + Real.sinh x ^ 2) * Real.sinh ε ^ 2) ≤
      (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ * m) := by
    have hcs2 : Real.cosh x ^ 2 + Real.sinh x ^ 2 ≤ 2 * Real.cosh x ^ 2 := by
      linarith only [Real.cosh_sq_sub_sinh_sq x]
    have hsh2 : Real.sinh ε ^ 2 ≤ (3 / 2 : ℝ) * ε ^ 2 := by
      have := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr hε_pos.le) hsh_ε 2
      nlinarith only [this, sq_nonneg ε]
    have hprod : (K : ℝ) / 3 * (2 * Real.cosh x ^ 2 * ((3 / 2 : ℝ) * ε ^ 2)) =
        (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ) * (η / (8 * (K : ℝ) ^ 2) * r) * (Δ * (1 - m ^ 2)) := by
      dsimp only [ε, dδ]; rw [hsech]; field_simp [hKp.ne', (Real.cosh_pos x).ne']; ring
    have hstep_b : (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ) * (η / (8 * (K : ℝ) ^ 2) * r) *
          (Δ * (1 - m ^ 2)) ≤ (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ * m) := by
      have h2 : Δ * (1 - m ^ 2) ≤ 1 := by
        nlinarith only [hΔ_pos.le, hΔ_le1, hsech_pos.le, sq_nonneg m]
      have h3 : (η / (8 * (K : ℝ) ^ 2) * r) * (Δ * (1 - m ^ 2)) ≤ m := by
        calc (η / (8 * (K : ℝ) ^ 2) * r) * (Δ * (1 - m ^ 2))
            ≤ (η / (8 * (K : ℝ) ^ 2) * r) * 1 :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) hr_pos.le)
          _ ≤ m := by linarith only [hm_lb]
      rw [mul_assoc ((1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ))]
      calc (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ) *
            ((η / (8 * (K : ℝ) ^ 2) * r) * (Δ * (1 - m ^ 2)))
          ≤ (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ) * m :=
            mul_le_mul_of_nonneg_left h3
              (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) hr_pos.le) hΔ_pos.le))
        _ = (1 / 2 : ℝ) * (η / (K : ℝ) * r * Δ * m) := by ring
    have hstep2' : (K : ℝ) / 3 * ((Real.cosh x ^ 2 + Real.sinh x ^ 2) * Real.sinh ε ^ 2) ≤
        (K : ℝ) / 3 * (2 * Real.cosh x ^ 2 * ((3 / 2 : ℝ) * ε ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcs2 hsh2 (sq_nonneg _) (by positivity)) (by positivity)
    linarith only [hstep2', hprod, hstep_b]
  have hr_inc : η / (K : ℝ) * r * Δ * m ≤ r' ^ 2 - r ^ 2 := by
    have heq_r : r' ^ 2 - r ^ 2 = η / (K : ℝ) * r * Δ * m + (η / (2 * (K : ℝ)) * Δ * m) ^ 2 := by
      dsimp only [r']; field_simp [hKp.ne']; ring
    linarith only [heq_r, sq_nonneg (η / (2 * (K : ℝ)) * Δ * m)]
  have hsub_bd : (K : ℝ) / 3 * (Real.sinh (δ' / 2) ^ 2 - Real.sinh x ^ 2) ≤
      η / (K : ℝ) * r * Δ * m := by rw [hadd, mul_add]; linarith only [ht1_bd, ht2_bd]
  linarith only [hlo_c, hr_inc, hsub_bd]

private lemma symMoE_step_inv {K : ℕ} (hK : 0 < K) {η r₀ r δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hη : 0 < η)
    (hηr : η ≤ r₀ * (K : ℝ) / 32) (hη_div_K : η / (K : ℝ) ≤ 1 / 32)
    (hr_lo : r₀ ≤ r) (hδ_pos : 0 < δ) (hu_lt : r * Real.tanh (δ / 2) < 1)
    (hup_c : r ^ 2 ≤ r₀ ^ 2 + 4 * (K : ℝ) * Real.sinh (δ / 2) ^ 2)
    (hlo_c : r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh (δ / 2) ^ 2 ≤ r ^ 2)
    (hm_lb : η / (8 * (K : ℝ) ^ 2) * r ≤ Real.tanh (δ / 2))
    (hm_le : Real.tanh (δ / 2) ≤ 9 / 10) :
    let m := Real.tanh (δ / 2)
    let Δ := 1 - r * m
    let r' := r + η / (2 * (K : ℝ)) * Δ * m
    let δ' := δ + η / (2 * (K : ℝ) ^ 2) * r * Δ * (1 - m ^ 2)
    r₀ ≤ r' ∧ 0 < δ' ∧ r' * Real.tanh (δ' / 2) < 1 ∧
    r' ^ 2 ≤ r₀ ^ 2 + 4 * (K : ℝ) * Real.sinh (δ' / 2) ^ 2 ∧
    r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh (δ' / 2) ^ 2 ≤ r' ^ 2 ∧
    η / (8 * (K : ℝ) ^ 2) * r' ≤ Real.tanh (δ' / 2) ∧
    Real.tanh (δ' / 2) ≤ 9 / 10 := by
  intro m Δ r' δ'
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hΔ_pos : 0 < Δ := by dsimp only [Δ, m]; linarith only [hu_lt]
  have hm_nn : 0 ≤ m := by
    dsimp only [m]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith only [hδ_pos])) (Real.cosh_pos _).le
  have hΔ_le1 : Δ ≤ 1 := by
    dsimp only [Δ]; linarith only [mul_nonneg (by linarith only [hr₀, hr_lo] : 0 ≤ r) hm_nn]
  have hsech_lo : 19 / 100 ≤ 1 - m ^ 2 := by nlinarith only [hm_nn, hm_le]
  set dr := η / (2 * (K : ℝ)) * Δ * m
  set dδ := η / (2 * (K : ℝ) ^ 2) * r * Δ * (1 - m ^ 2)
  set m' := Real.tanh (δ' / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr_lo
  have hsech_pos : 0 < 1 - m ^ 2 := by linarith only [hsech_lo]
  have hdr_nn : 0 ≤ dr := mul_nonneg (mul_nonneg (by positivity) hΔ_pos.le) hm_nn
  have hdδ_pos : 0 < dδ := mul_pos (mul_pos (mul_pos (by positivity) hr_pos) hΔ_pos) hsech_pos
  have hsinh_eq : Real.sinh (δ / 2) ^ 2 = m ^ 2 / (1 - m ^ 2) := sinh_sq_eq_tanh_sq_div (δ / 2)
  have hr_sq_ub : r ^ 2 ≤ 20 * (K : ℝ) := by
    have hm2_le : m ^ 2 ≤ 81 / 100 := by nlinarith only [hm_nn, hm_le]
    have hq : m ^ 2 / (1 - m ^ 2) ≤ (81 / 19 : ℝ) := by
      rw [div_le_iff₀ hsech_pos]; linarith only [hm2_le, hsech_lo]
    have hsh_ub : 4 * (K : ℝ) * Real.sinh (δ / 2) ^ 2 ≤ 4 * (K : ℝ) * (81 / 19 : ℝ) := by
      rw [hsinh_eq]; exact mul_le_mul_of_nonneg_left hq (by positivity)
    have hr0_sq : r₀ ^ 2 ≤ 1 := by nlinarith only [hr₀, hr₀1]
    linarith only [hup_c, hsh_ub, hr0_sq, hK1]
  have hr_ub : r ≤ 5 * (K : ℝ) := by nlinarith only [hr_sq_ub, hK1, hr_pos]
  have hdr_le : dr ≤ 1 / 64 := by
    dsimp only [dr]
    have : Δ * m ≤ 1 := by nlinarith only [hΔ_pos.le, hΔ_le1, hm_nn, hm_le]
    rw [mul_assoc]
    calc η / (2 * (K : ℝ)) * (Δ * m) ≤ η / (2 * (K : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ (1 / 32) / 2 := by
          linarith only [hη_div_K, show η / (2 * (K : ℝ)) = (η / (K : ℝ)) / 2 by ring]
      _ = 1 / 64 := by norm_num
  have hε_le : dδ / 2 ≤ 1 / 12 := by
    dsimp only [dδ]
    have h1 : Δ * (1 - m ^ 2) ≤ 1 := by nlinarith only [hΔ_pos.le, hΔ_le1, hsech_pos.le, sq_nonneg m]
    calc η / (2 * (K : ℝ) ^ 2) * r * Δ * (1 - m ^ 2) / 2
        = (η / (2 * (K : ℝ) ^ 2) * r) * (Δ * (1 - m ^ 2)) / 2 := by ring
      _ ≤ (η / (2 * (K : ℝ) ^ 2) * (5 * (K : ℝ))) * 1 / 2 := by
          have hmul := mul_le_mul
            (mul_le_mul_of_nonneg_left hr_ub (by positivity : 0 ≤ η / (2 * (K : ℝ) ^ 2))) h1
            (mul_nonneg hΔ_pos.le hsech_pos.le) (by positivity)
          exact div_le_div_of_nonneg_right hmul (by norm_num)
      _ = (5 / 4 : ℝ) * (η / (K : ℝ)) := by field_simp [hKp.ne']; ring
      _ ≤ (5 / 4 : ℝ) * (1 / 32) := by linarith only [hη_div_K]
      _ ≤ 1 / 12 := by norm_num
  have htb := tanh_sub_bounds (x := δ / 2) (y := δ' / 2)
    (by linarith only [hδ_pos]) (by dsimp only [δ']; linarith only [hdδ_pos])
  have hm'_sub_le : m' - m ≤ (1 - m ^ 2) * (dδ / 2) := by
    simpa [show δ' / 2 - δ / 2 = dδ / 2 by dsimp only [δ']; ring] using htb.2
  have hrm'_lt : r' * m' < 1 := by
    have h1 : dr * m ≤ η / (2 * (K : ℝ)) * Δ := by
      dsimp only [dr]
      have hm2_le1 : m ^ 2 ≤ 1 := by nlinarith only [hm_nn, hm_le]
      rw [show η / (2 * (K : ℝ)) * Δ * m * m = (η / (2 * (K : ℝ)) * Δ) * m ^ 2 by ring]
      calc (η / (2 * (K : ℝ)) * Δ) * m ^ 2 ≤ (η / (2 * (K : ℝ)) * Δ) * 1 :=
            mul_le_mul_of_nonneg_left hm2_le1 (by positivity)
        _ = η / (2 * (K : ℝ)) * Δ := mul_one _
    have h2 : r' * (m' - m) ≤ η / (4 * (K : ℝ) ^ 2) * (r' * r) * Δ := by
      have hr'_nn : 0 ≤ r' := by dsimp only [r']; linarith only [hr_pos, hdr_nn]
      have hcoef_nn : 0 ≤ η / (4 * (K : ℝ) ^ 2) * (r' * r) * Δ :=
        mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hr'_nn hr_pos.le)) hΔ_pos.le
      calc r' * (m' - m)
          ≤ r' * (dδ / 2) := mul_le_mul_of_nonneg_left
            (hm'_sub_le.trans (by nlinarith only [sq_nonneg m, hdδ_pos.le])) hr'_nn
        _ = η / (4 * (K : ℝ) ^ 2) * (r' * r) * Δ * (1 - m ^ 2) := by dsimp only [dδ]; ring
        _ ≤ η / (4 * (K : ℝ) ^ 2) * (r' * r) * Δ * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg m]) hcoef_nn
        _ = η / (4 * (K : ℝ) ^ 2) * (r' * r) * Δ := mul_one _
    have hrr' : r' * r ≤ 21 * (K : ℝ) := by
      have hdr_r : dr * r ≤ (K : ℝ) := by nlinarith only [hdr_le, hr_ub, hK1, hr_lo, hr₀]
      have heq_rr : r' * r = r ^ 2 + dr * r := by dsimp only [r', dr]; ring
      linarith only [hr_sq_ub, hdr_r, heq_rr]
    have hcoeff : η / (2 * (K : ℝ)) + η / (4 * (K : ℝ) ^ 2) * (r' * r) < 1 := by
      have hterm : η / (4 * (K : ℝ) ^ 2) * (r' * r) ≤ η / (4 * (K : ℝ) ^ 2) * (21 * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hrr' (by positivity)
      have heq_c : η / (2 * (K : ℝ)) + η / (4 * (K : ℝ) ^ 2) * (21 * (K : ℝ)) =
          (23 / 4 : ℝ) * (η / (K : ℝ)) := by field_simp [hKp.ne']; ring
      linarith only [hterm, heq_c, hη_div_K]
    have hlt_Δ : (η / (2 * (K : ℝ)) + η / (4 * (K : ℝ) ^ 2) * (r' * r)) * Δ < Δ := by
      nlinarith only [hcoeff, hΔ_pos]
    have hsplit : r' * m' - r * m = dr * m + r' * (m' - m) := by dsimp only [r', dr]; ring
    dsimp only [Δ] at hlt_Δ ⊢
    linarith only [h1, h2, hlt_Δ, hsplit]
  have hup'_c : r' ^ 2 ≤ r₀ ^ 2 + 4 * (K : ℝ) * Real.sinh (δ' / 2) ^ 2 := by
    have hsh_lb := sinh_sq_sub_bounds (x := δ / 2) (y := δ' / 2)
      (by linarith only [hδ_pos]) (by dsimp only [δ']; linarith only [hdδ_pos])
    have hsech : 1 - m ^ 2 = 1 / Real.cosh (δ / 2) ^ 2 := by
      dsimp only [m]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']
      linarith only [Real.cosh_sq_sub_sinh_sq (δ / 2)]
    have hsh_eq1 : 2 * Real.sinh (δ / 2) * Real.cosh (δ / 2) * (δ' / 2 - δ / 2) =
        η / (2 * (K : ℝ) ^ 2) * r * Δ * m := by
      rw [show δ' / 2 - δ / 2 = dδ / 2 by dsimp only [δ']; ring]; dsimp only [dδ]
      rw [hsech, show m = Real.sinh (δ / 2) / Real.cosh (δ / 2) from Real.tanh_eq_sinh_div_cosh _]
      field_simp [hKp.ne', (Real.cosh_pos _).ne']
    have h4K_lb : 2 * (η / (K : ℝ) * r * Δ * m) ≤
        4 * (K : ℝ) * (Real.sinh (δ' / 2) ^ 2 - Real.sinh (δ / 2) ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hsh_eq1 ▸ hsh_lb) (by positivity : 0 ≤ 4 * (K : ℝ))
      have heq : 4 * (K : ℝ) * (η / (2 * (K : ℝ) ^ 2) * r * Δ * m) =
          2 * (η / (K : ℝ) * r * Δ * m) := by field_simp [hKp.ne']; ring
      linarith only [this, heq]
    have hdom : dr ^ 2 ≤ η / (K : ℝ) * r * Δ * m := by
      dsimp only [dr]
      have hdm1 : Δ * m ≤ 1 := by nlinarith only [hΔ_pos.le, hΔ_le1, hm_nn, hm_le]
      have h1 : η / (4 * (K : ℝ)) ≤ r := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hηr, hr_lo, hr₀, hKp]
      have hprod_le : η / (4 * (K : ℝ)) * (Δ * m) ≤ r := by
        calc η / (4 * (K : ℝ)) * (Δ * m) ≤ η / (4 * (K : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hdm1 (by positivity)
          _ ≤ r := by linarith only [h1]
      have heq : (η / (2 * (K : ℝ)) * Δ * m) ^ 2 =
          (η / (4 * (K : ℝ)) * (Δ * m)) * (η / (K : ℝ) * Δ * m) := by ring
      rw [heq]
      calc (η / (4 * (K : ℝ)) * (Δ * m)) * (η / (K : ℝ) * Δ * m)
          ≤ r * (η / (K : ℝ) * Δ * m) :=
            mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (mul_nonneg (by positivity) hΔ_pos.le) hm_nn)
        _ = η / (K : ℝ) * r * Δ * m := by ring
    have hr_diff : r' ^ 2 - r ^ 2 = η / (K : ℝ) * r * Δ * m + dr ^ 2 := by dsimp only [r', dr]; ring
    linarith only [hup_c, h4K_lb, hdom, hr_diff]
  have hlo'_c : r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh (δ' / 2) ^ 2 ≤ r' ^ 2 := by
    exact symMoE_step_lower hK hη hr_pos hδ_pos hm_nn hΔ_pos hΔ_le1 hsech_lo hlo_c hm_lb hε_le
  have hm'_le : m' ≤ 9 / 10 := by
    have hc' := Real.cosh_pos (δ' / 2)
    have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith only [hδ_pos, hdδ_pos]
    have hm'_nn : 0 ≤ m' := by
      dsimp only [m']; rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith only [hδ'_pos])) hc'.le
    have hm'_lt1 : m' < 1 := by
      dsimp only [m']; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hc']
      nlinarith only [Real.cosh_sq_sub_sinh_sq (δ' / 2), hc',
        Real.sinh_nonneg_iff.mpr (show 0 ≤ δ' / 2 by linarith only [hδ'_pos])]
    have hsh' : Real.sinh (δ' / 2) ^ 2 = m' ^ 2 / (1 - m' ^ 2) := sinh_sq_eq_tanh_sq_div (δ' / 2)
    have hsech' : 0 < 1 - m' ^ 2 := by nlinarith only [hm'_nn, hm'_lt1]
    by_contra hgt; push_neg at hgt
    have hq : (81 / 19 : ℝ) < m' ^ 2 / (1 - m' ^ 2) := by
      rw [lt_div_iff₀ hsech']; nlinarith only [hgt]
    have hprod : (K : ℝ) / 3 * (81 / 19 : ℝ) * (81 / 100 : ℝ) < r' ^ 2 * m' ^ 2 := by
      have h1 : (K : ℝ) / 3 * (81 / 19 : ℝ) < r' ^ 2 :=
        lt_trans (mul_lt_mul_of_pos_left hq (by positivity))
          (by rw [← hsh']; linarith only [hlo'_c, sq_pos_of_pos hr₀])
      have h2 : (81 / 100 : ℝ) < m' ^ 2 := by nlinarith only [hgt]
      exact mul_lt_mul'' h1 h2 (by positivity) (by norm_num)
    have hgt1 : 1 < (K : ℝ) / 3 * (81 / 19 : ℝ) * (81 / 100 : ℝ) := by linarith only [hK1]
    have hlt1 : r' ^ 2 * m' ^ 2 < 1 := by
      have hr'_nn : 0 ≤ r' := by dsimp only [r']; linarith only [hr_pos, hdr_nn]
      have hrm_nn : 0 ≤ r' * m' := mul_nonneg hr'_nn hm'_nn
      calc r' ^ 2 * m' ^ 2 = (r' * m') ^ 2 := by ring
        _ < 1 ^ 2 := pow_lt_pow_left₀ hrm'_lt hrm_nn (by decide)
        _ = 1 := by norm_num
    linarith only [hprod, hgt1, hlt1]
  have hm'_lb : η / (8 * (K : ℝ) ^ 2) * r' ≤ m' := by
    have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith only [hδ_pos, hdδ_pos]
    have hm'_nn : 0 ≤ m' := by
      dsimp only [m']; rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith only [hδ'_pos])) (Real.cosh_pos _).le
    have hsech'_lo : 19 / 100 ≤ 1 - m' ^ 2 := by nlinarith only [hm'_nn, hm'_le]
    have hinc_m : (19 / 100 : ℝ) * (dδ / 2) ≤ m' - m := by
      have := htb.1; rw [show δ' / 2 - δ / 2 = dδ / 2 by dsimp only [δ']; ring] at this
      exact (mul_le_mul_of_nonneg_right hsech'_lo (by positivity)).trans this
    have hinc_r : η / (8 * (K : ℝ) ^ 2) * dr ≤ (19 / 100 : ℝ) * (dδ / 2) := by
      dsimp only [dr, dδ]
      have hηr_div : η / (16 * (K : ℝ)) ≤ r₀ / 512 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hηr]
      have h1 : η / (16 * (K : ℝ)) ≤ (19 / 100 : ℝ) ^ 2 * r₀ / 4 := by linarith only [hηr_div, hr₀]
      have h2 : η / (8 * (K : ℝ) ^ 2) * (η / (2 * (K : ℝ)) * Δ * m) =
          (η / (16 * (K : ℝ)) * m) * (η / (K : ℝ) ^ 2 * Δ) := by ring
      have h2_le : η / (16 * (K : ℝ)) * m ≤ (19 / 100 : ℝ) ^ 2 * r₀ / 4 := by
        calc η / (16 * (K : ℝ)) * m ≤ η / (16 * (K : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith only [hm_le]) (by positivity)
          _ ≤ (19 / 100 : ℝ) ^ 2 * r₀ / 4 := by linarith only [h1]
      have h3_eq : (19 / 100 : ℝ) * (η / (2 * (K : ℝ) ^ 2) * r * Δ * (1 - m ^ 2) / 2) =
          ((19 / 100 : ℝ) * r * (1 - m ^ 2) / 4) * (η / (K : ℝ) ^ 2 * Δ) := by ring
      have h3_lo : (19 / 100 : ℝ) ^ 2 * r₀ / 4 ≤ (19 / 100 : ℝ) * r * (1 - m ^ 2) / 4 := by
        have hrm : (19 / 100 : ℝ) * r₀ ≤ r * (1 - m ^ 2) := by
          calc (19 / 100 : ℝ) * r₀ = r₀ * (19 / 100) := by ring
            _ ≤ r * (1 - m ^ 2) := mul_le_mul hr_lo hsech_lo (by norm_num) (by linarith only [hr_pos])
        linarith only [hrm]
      rw [h2, h3_eq]
      exact mul_le_mul_of_nonneg_right (h2_le.trans h3_lo) (by positivity)
    have hsplit_r : η / (8 * (K : ℝ) ^ 2) * r' =
        η / (8 * (K : ℝ) ^ 2) * r + η / (8 * (K : ℝ) ^ 2) * dr := by dsimp only [r', dr]; ring
    linarith only [hm_lb, hinc_m, hinc_r, hsplit_r]
  exact ⟨by dsimp only [r']; linarith only [hr_lo, hdr_nn],
    by dsimp only [δ']; linarith only [hδ_pos, hdδ_pos],
    hrm'_lt, hup'_c, hlo'_c, hm'_lb, hm'_le⟩

/-- **Unconditional All-`E = 2 K` Uniform-Gate Global Linear Discrete-GD Convergence**:
Starting from exact uniform routing (`δ₀ = 0`, `p_{c,e} = 1 / (2 K)`) and ANY `0 < r₀ ≤ 1`,
for ALL `0 < η ≤ min (r₀ * K / 32) (K / 32)`:
1. Step 1 escapes uniform routing immediately (`δ₁ > 0`, `m₁ > 0`).
2. Every iterate `t ≥ 0` satisfies `r₀ ≤ r_t`, `0 ≤ δ_t`, `r_t * m_t < 1`, and
   `m_t ≤ 9 / 10` (proved via the internal discrete hyperbolic tube
   `r₀² / 2 + (K / 3) sinh²(δ_t / 2) ≤ r_t² ≤ r₀² + 4 K sinh²(δ_t / 2)` for `t ≥ 1`).
3. Loss converges globally linearly to `0`:
   `L_t ≤ (1 - (1 / 120) * (η / K²) * r₀ ^ 2) ^ (t - 1) * L_1 → 0`! -/
theorem symMoE_uncond_gd_global_linear_conv {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ}
    (hs : IsBalSign s) {η r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hη : 0 < η) (hηle : η ≤ min (r₀ * (K : ℝ) / 32) ((K : ℝ) / 32)) :
    let st := symMoETraj K η r₀ 0
    let ρ := 1 - (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2) * r₀ ^ 2
    0 < (st 1).2 ∧ 0 < Real.tanh ((st 1).2 / 2) ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ t : ℕ,
      (softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s) =
        (symWg ((st t).2 / 2) (-((st t).2 / 2)) s, symW (st t).1 s) ∧
      r₀ ≤ (st t).1 ∧ 0 ≤ (st t).2 ∧
      (st t).1 * Real.tanh ((st t).2 / 2) < 1 ∧
      Real.tanh ((st t).2 / 2) ≤ 9 / 10) ∧
    (∀ t : ℕ, 1 ≤ t →
      softMoELoss (symWg ((st t).2 / 2) (-((st t).2 / 2)) s) (symW (st t).1 s) s ≤
        ρ ^ (t - 1) * softMoELoss (symWg ((st 1).2 / 2) (-((st 1).2 / 2)) s) (symW (st 1).1 s) s) ∧
    Tendsto (fun t : ℕ =>
      softMoELoss ((softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s)).1
        ((softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s)).2 s) atTop (𝓝 0) := by
  intro st ρ
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hηr : η ≤ r₀ * (K : ℝ) / 32 := hηle.trans (min_le_left _ _)
  have hηK : η ≤ (K : ℝ) / 32 := hηle.trans (min_le_right _ _)
  have hη_div_K : η / (K : ℝ) ≤ 1 / 32 := by rw [div_le_iff₀ hKp]; linarith
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]; linarith [show 0 < (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2) * r₀ ^ 2 by positivity]
  have hρ_pos : 0 < ρ := by
    have h1 : η / (K : ℝ) ^ 2 ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : r₀ ^ 2 ≤ 1 := by nlinarith
    dsimp only [ρ]; nlinarith
  have hiter : ∀ t : ℕ,
      (softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s) =
        (symWg ((st t).2 / 2) (-((st t).2 / 2)) s, symW (st t).1 s) := fun t => by
    induction t with
    | zero => simp [st, symMoETraj]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hstep := symMoE_gd_step_exact hK hs η ((st n).2 / 2) (-((st n).2 / 2)) (st n).1
      rw [show (st n).2 / 2 - -((st n).2 / 2) = (st n).2 by ring] at hstep
      rw [hstep]
      congr 1; ext e c
      simp only [symWg, Matrix.of_apply, st, symMoETraj]
      split_ifs <;> ring
  have hstep1 : st 1 = (r₀, η / (2 * (K : ℝ) ^ 2) * r₀) := by
    simp [st, symMoETraj]
  have hδ1_pos : 0 < (st 1).2 := by rw [hstep1]; positivity
  have hm1_pos : 0 < Real.tanh ((st 1).2 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hinv : ∀ t : ℕ, 1 ≤ t →
      r₀ ≤ (st t).1 ∧ 0 < (st t).2 ∧
      (st t).1 * Real.tanh ((st t).2 / 2) < 1 ∧
      (st t).1 ^ 2 ≤ r₀ ^ 2 + 4 * (K : ℝ) * Real.sinh ((st t).2 / 2) ^ 2 ∧
      r₀ ^ 2 / 2 + (K : ℝ) / 3 * Real.sinh ((st t).2 / 2) ^ 2 ≤ (st t).1 ^ 2 ∧
      η / (8 * (K : ℝ) ^ 2) * (st t).1 ≤ Real.tanh ((st t).2 / 2) ∧
      Real.tanh ((st t).2 / 2) ≤ 9 / 10 := by
    intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction k with
    | zero =>
      rw [hstep1]
      exact symMoE_base_inv hK hr₀ hr₀1 hη hη_div_K
    | succ k ih =>
      obtain ⟨hr_lo, hδ_pos, hu_lt, hup_c, hlo_c, hm_lb, hm_le⟩ := ih (by omega)
      exact symMoE_step_inv hK hr₀ hr₀1 hη hηr hη_div_K
        hr_lo hδ_pos hu_lt hup_c hlo_c hm_lb hm_le
  have hcontr : ∀ t : ℕ, 1 ≤ t → 1 - (st (t + 1)).1 * Real.tanh ((st (t + 1)).2 / 2) ≤
      ρ * (1 - (st t).1 * Real.tanh ((st t).2 / 2)) := fun t ht => by
    obtain ⟨hr_lo, hδ_pos, hu_lt, _, _, _, hm_le⟩ := hinv t ht
    set r := (st t).1; set δ := (st t).2; set m := Real.tanh (δ / 2)
    set Δ := 1 - r * m
    have hΔ_pos : 0 < Δ := by linarith
    have hm_nn : 0 ≤ m := by
      dsimp only [m]; rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr_lo
    have hsech_lo : 19 / 100 ≤ 1 - m ^ 2 := by nlinarith only [hm_nn, hm_le]
    have hsech_nn : 0 ≤ 1 - m ^ 2 := by linarith only [hsech_lo]
    set dδ := η / (2 * (K : ℝ) ^ 2) * r * Δ * (1 - m ^ 2)
    have hdδ_nn : 0 ≤ dδ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr_pos.le) hΔ_pos.le) hsech_nn
    have htb := tanh_sub_bounds (x := δ / 2) (y := (δ + dδ) / 2) (by linarith) (by linarith)
    set m' := Real.tanh ((δ + dδ) / 2)
    have hm'_le : m' ≤ 9 / 10 := (hinv (t + 1) (by omega)).2.2.2.2.2.2
    have hm'_nn : 0 ≤ m' := by
      dsimp only [m']; rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
    have hsech'_lo : 19 / 100 ≤ 1 - m' ^ 2 := by nlinarith only [hm'_nn, hm'_le]
    have h1 : (19 / 100 : ℝ) * (dδ / 2) ≤ m' - m := by
      have := htb.1; rw [show (δ + dδ) / 2 - δ / 2 = dδ / 2 by ring] at this
      exact (mul_le_mul_of_nonneg_right hsech'_lo (by positivity)).trans this
    have hinc : (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2) * r₀ ^ 2 * Δ ≤ r * (m' - m) := by
      have hr2 : r₀ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₀.le hr_lo 2
      have hcoef : (1 / 120 : ℝ) ≤ (19 / 100 : ℝ) ^ 2 / 4 := by norm_num
      calc (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2) * r₀ ^ 2 * Δ
          = (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2 * r₀ ^ 2 * Δ) := by ring
        _ ≤ ((19 / 100 : ℝ) ^ 2 / 4) * (η / (K : ℝ) ^ 2 * r ^ 2 * Δ) :=
            mul_le_mul hcoef
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (by positivity)) hΔ_pos.le)
              (by positivity) (by norm_num)
        _ = (19 / 100 : ℝ) / 4 * (19 / 100) * (η / (K : ℝ) ^ 2 * r ^ 2 * Δ) := by ring
        _ ≤ (19 / 100 : ℝ) / 4 * (1 - m ^ 2) * (η / (K : ℝ) ^ 2 * r ^ 2 * Δ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsech_lo (by norm_num)) (by positivity)
        _ = r * ((19 / 100 : ℝ) * (dδ / 2)) := by dsimp only [dδ]; ring
        _ ≤ r * (m' - m) := mul_le_mul_of_nonneg_left h1 (by linarith)
    change 1 - (r + η / (2 * (K : ℝ)) * Δ * m) * m' ≤ ρ * Δ
    have hdrop : 0 ≤ η / (2 * (K : ℝ)) * Δ * m * m' :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hΔ_pos.le) hm_nn) hm'_nn
    have hρΔ : ρ * Δ = Δ - (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2) * r₀ ^ 2 * Δ := by dsimp only [ρ]; ring
    linarith [hinc, hdrop, hρΔ,
      show 1 - (r + η / (2 * (K : ℝ)) * Δ * m) * m' =
        Δ - r * (m' - m) - η / (2 * (K : ℝ)) * Δ * m * m' by dsimp only [Δ]; ring]
  have hpow_all : ∀ k : ℕ, 1 - (st (k + 1)).1 * Real.tanh ((st (k + 1)).2 / 2) ≤
      ρ ^ k * (1 - (st 1).1 * Real.tanh ((st 1).2 / 2)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc 1 - (st (k + 1 + 1)).1 * Real.tanh ((st (k + 1 + 1)).2 / 2)
          ≤ ρ * (1 - (st (k + 1)).1 * Real.tanh ((st (k + 1)).2 / 2)) := hcontr (k + 1) (by omega)
        _ ≤ ρ * (ρ ^ k * (1 - (st 1).1 * Real.tanh ((st 1).2 / 2))) :=
            mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (k + 1) * (1 - (st 1).1 * Real.tanh ((st 1).2 / 2)) := by rw [pow_succ']; ring
  have hloss_bd : ∀ t : ℕ, 1 ≤ t →
      softMoELoss (symWg ((st t).2 / 2) (-((st t).2 / 2)) s) (symW (st t).1 s) s ≤
        ρ ^ (t - 1) * softMoELoss (symWg ((st 1).2 / 2) (-((st 1).2 / 2)) s) (symW (st 1).1 s) s := by
    intro t ht
    obtain ⟨_, _, hl⟩ := symMoE_exact_reduction hK hs ((st t).2 / 2) (-((st t).2 / 2)) (st t).1
    obtain ⟨_, _, hl1⟩ := symMoE_exact_reduction hK hs ((st 1).2 / 2) (-((st 1).2 / 2)) (st 1).1
    rw [show (st t).2 / 2 - -((st t).2 / 2) = (st t).2 by ring] at hl
    rw [show (st 1).2 / 2 - -((st 1).2 / 2) = (st 1).2 by ring] at hl1
    rw [hl, hl1]
    have hpow : 1 - (st t).1 * Real.tanh ((st t).2 / 2) ≤
        ρ ^ (t - 1) * (1 - (st 1).1 * Real.tanh ((st 1).2 / 2)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      simpa using hpow_all k
    have hΔt_nn : 0 ≤ 1 - (st t).1 * Real.tanh ((st t).2 / 2) := by linarith [(hinv t ht).2.2.1]
    have hsq : (1 - (st t).1 * Real.tanh ((st t).2 / 2)) ^ 2 ≤
        ρ ^ (t - 1) * (1 - (st 1).1 * Real.tanh ((st 1).2 / 2)) ^ 2 := by
      have h1 : (1 - (st t).1 * Real.tanh ((st t).2 / 2)) ^ 2 ≤
          (ρ ^ (t - 1) * (1 - (st 1).1 * Real.tanh ((st 1).2 / 2))) ^ 2 :=
        pow_le_pow_left₀ hΔt_nn hpow 2
      have h2 : (ρ ^ (t - 1)) ^ 2 ≤ ρ ^ (t - 1) := by
        have hle1 := pow_le_one₀ hρ_pos.le hρ_lt.le (n := t - 1)
        have hnn := pow_nonneg hρ_pos.le (t - 1)
        nlinarith only [hle1, hnn]
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    linarith [show ((st t).1 * Real.tanh ((st t).2 / 2) - 1) ^ 2 =
      (1 - (st t).1 * Real.tanh ((st t).2 / 2)) ^ 2 by ring,
      show ((st 1).1 * Real.tanh ((st 1).2 / 2) - 1) ^ 2 =
      (1 - (st 1).1 * Real.tanh ((st 1).2 / 2)) ^ 2 by ring]
  refine ⟨hδ1_pos, hm1_pos, hρ_pos, hρ_lt,
    fun t => ⟨hiter t, by
      cases t with
      | zero => simp [st, symMoETraj]
      | succ k => exact (hinv (k + 1) (by omega)).1,
      by
      cases t with
      | zero => simp [st, symMoETraj]
      | succ k => exact (hinv (k + 1) (by omega)).2.1.le,
      by
      cases t with
      | zero => simp [st, symMoETraj]
      | succ k => exact (hinv (k + 1) (by omega)).2.2.1,
      by
      cases t with
      | zero => simp [st, symMoETraj]; norm_num
      | succ k => exact (hinv (k + 1) (by omega)).2.2.2.2.2.2⟩,
    hloss_bd, ?_⟩
  have htend : Tendsto (fun t : ℕ =>
      ρ ^ (t - 1) * softMoELoss (symWg ((st 1).2 / 2) (-((st 1).2 / 2)) s) (symW (st 1).1 s) s)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => ρ ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt
    have h2 : Tendsto (fun t : ℕ => ρ ^ (t - 1)) atTop (𝓝 0) :=
      (h1.comp (tendsto_sub_atTop_nat 1)).congr fun _ => rfl
    simpa using h2.mul_const _
  refine squeeze_zero' (Eventually.of_forall fun t => by
    unfold softMoELoss; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (eventually_atTop.mpr ⟨1, fun t ht => by rw [hiter t]; exact hloss_bd t ht⟩) htend

/-! ### 5. Concrete `K = 1` (`E = 2`) & `K = 2` (`E = 4`) Witness -/

/-- Concrete verification of exact zero-init dead-gate saddle vs. uniform-gate global linear
convergence and finite-confidence scaling at `K = 1` (`6` params) and `K = 2` (`20` params). -/
theorem a62_joint_softmax_moe_witness :
    let s1 : Fin (2 * 1) → ℝ := ![1, -1]
    let s2 : Fin (2 * 2) → ℝ := ![1, 1, -1, -1]
    (∀ t : ℕ, (softMoEGDStep (1 / 32) s1)^[t] (0, 0) = (0, 0) ∧
      softMoELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 s1 = 1 / 2) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      r ^ 2 - 2 * (1 : ℝ) * Real.sinh (δ / 2) ^ 2 = 1 ∧
      r * Real.tanh (δ / 2) = 1 ∧
      1 / (2 * Real.sqrt 2) ≤ Real.tanh (δ / 2) ^ 2 ∧
      Real.tanh (δ / 2) ^ 2 ≤ 1 / Real.sqrt 2) ∧
    Tendsto (fun t : ℕ =>
      softMoELoss ((softMoEGDStep (1 / 32) s2)^[t] (symWg 0 0 s2, symW 1 s2)).1
        ((softMoEGDStep (1 / 32) s2)^[t] (symWg 0 0 s2, symW 1 s2)).2 s2) atTop (𝓝 0) := by
  intro s1 s2
  have hs1 : IsBalSign s1 := ⟨fun i => by fin_cases i <;> simp [s1], by rw [Fin.sum_univ_two]; simp [s1]⟩
  have hs2 : IsBalSign s2 := ⟨fun i => by fin_cases i <;> simp [s2], by rw [Fin.sum_univ_four]; simp [s2]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have h := softMoEGDStep_dead_gate_saddle (E := 2) (by decide) (1 / 32) hs1.2 t
    refine ⟨h.1, ?_⟩
    rw [h.2, Fin.sum_univ_two]; simp [s1]; norm_num
  · -- Exact closed-form root for `K = 1, r₀ = 1`: `m² = √2 - 1`, `r² = √2 + 1`.
    set m := Real.sqrt (Real.sqrt 2 - 1)
    set r := Real.sqrt (Real.sqrt 2 + 1)
    have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < 2 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hm_pos : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hm_lt1 : m < 1 := by
      have : Real.sqrt 2 - 1 < 1 := by linarith
      calc m < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) this
        _ = 1 := Real.sqrt_one
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hδ_pos : 0 < Real.log ((1 + m) / (1 - m)) :=
      Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    have htanh_eq : Real.tanh (Real.log ((1 + m) / (1 - m)) / 2) = m := by
      have ht := tanh_half_eq_exp_ratio (Real.log ((1 + m) / (1 - m)))
      rw [Real.exp_zero, Real.exp_log (div_pos (by linarith) (by linarith))] at ht
      rw [← ht]; field_simp [show 1 - m ≠ 0 by linarith]; ring
    have hrm : r * Real.tanh (Real.log ((1 + m) / (1 - m)) / 2) = 1 := by
      rw [htanh_eq, ← Real.sqrt_mul (by linarith)]
      have hprod : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hprod, Real.sqrt_one]
    have hcons : r ^ 2 - 2 * (1 : ℝ) * Real.sinh (Real.log ((1 + m) / (1 - m)) / 2) ^ 2 = 1 := by
      have h1 : r ^ 2 = Real.sqrt 2 + 1 := Real.sq_sqrt (by linarith)
      have h2 : Real.sinh (Real.log ((1 + m) / (1 - m)) / 2) ^ 2 = m ^ 2 / (1 - m ^ 2) := by
        set u := Real.log ((1 + m) / (1 - m)) / 2
        have hc := Real.cosh_pos u
        have hsq := Real.cosh_sq_sub_sinh_sq u
        have htm : Real.sinh u / Real.cosh u = m := by
          rw [← Real.tanh_eq_sinh_div_cosh]; exact htanh_eq
        have hd : 1 - m ^ 2 ≠ 0 := by nlinarith [Real.sq_sqrt (show 0 ≤ Real.sqrt 2 - 1 by linarith)]
        rw [← htm]; field_simp [hc.ne', show 1 - (Real.sinh u / Real.cosh u) ^ 2 ≠ 0 by rwa [htm]]
        nlinarith [hsq]
      rw [h1, h2, Real.sq_sqrt (by linarith)]
      have hden : 2 - Real.sqrt 2 ≠ 0 := by linarith
      rw [show 1 - (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 by ring]
      field_simp [hden]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hs := symMoE_zero_loss_confidence_scaling (K := 1) (by decide)
      zero_lt_one le_rfl (by simpa using hcons) hrm
    exact ⟨r, Real.log ((1 + m) / (1 - m)), hr_pos, hδ_pos, hcons, hrm,
      by simpa using hs.1, by simpa using hs.2.1⟩
  · have hc := symMoE_uncond_gd_global_linear_conv (K := 2) (by decide) hs2
      (η := 1 / 32) (r₀ := 1) zero_lt_one le_rfl (by norm_num) (by norm_num)
    exact hc.2.2.2.2.2.2

end TheoryLab.NNSubRiemannian.A62JointSoftmaxGateMoE
