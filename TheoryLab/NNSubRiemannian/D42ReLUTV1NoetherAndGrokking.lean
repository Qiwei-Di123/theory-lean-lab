import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# D42 (`D-6` | Level-2 Deepening): Exact Infinite-Width ReLU `TV¹` Representer Theorem, Homogeneous ReLU Noether Balance & Positive-Cone Coupled Flow, and Single-Frequency `ℤ_p` Grokking Norm Crossover

## Mathematical Intent
Deepens the **Level-2 True Multi-Step Nonlinear Feature Learning & Circuit Formation (`D-6`)**
frontier (**201st Lean file in `TheoryLab`!**), proving three genuinely distinct, landmark
nonlinear representation/learning theorems beyond `D38`:
1. **`relu_tv1_exact_representer_theorem`** (Savarese–Evron–Soudry–Srebro 2019):
   - For **any** grid size `N ≥ 2`, **any** strictly sorted grid `x : Fin (N + 1) → ℝ`, and **any**
     targets `y : Fin (N + 1) → ℝ`, define the discrete second-difference total variation
     `discreteTV1 x y = ∑_{j=0}^{N-2} |s_{j+1} - s_j|` (`s_i = (y_{i+1} - y_i)/(x_{i+1} - x_i)`).
   - **Universal Lower Bound**: For **any** width `m : ℕ` and **any** off-grid ReLU parameters
     `(a, w, b, c, d)` fitting `reluNet a w b c d (x i) = y i` for all `i`, single-ReLU slope
     monotonicity, telescoping, triangle inequality, and AM-GM yield
     `discreteTV1 x y ≤ ∑ |a_k w_k| ≤ (1/2) ∑ (a_k² + w_k²)` (with AM-GM equality iff
     `∀ k, |a_k| = |w_k|`).
   - **Exact Attainment**: There exists an explicit width-`(N - 1)` balanced (`|a_j| = |w_j|`)
     interior-knot 2-layer ReLU network fitting all `N + 1` points with
     `(1/2) ∑ (a_j² + w_j²) = ∑ |a_j w_j| = discreteTV1 x y`.
2. **`relu_homogeneous_noether_and_positive_cone_flow`**:
   - Prove the exact non-kink ReLU derivative `HasDerivAt relu (reluDeriv z) z` and Euler identity
     `z * reluDeriv z = relu z` (`z ≠ 0`).
   - For **arbitrary** width `m`, input dimension `d`, dataset size `S`, and arbitrary time-varying
     residuals `r(t, s)`, prove exact per-neuron **Noether balance conservation**
     `a_j(t)² - ‖W_j(t)‖₂² = const` along any differentiable non-kink gradient-flow trajectory on
     any closed interval `[t₀, t₁]`.
   - For the **coupled multi-neuron positive-cone ReLU flow** on `{±e_i : i : Fin d}` with targets
     `y(+e_i) = c_i, y(-e_i) = 0` and `W_{j,i}(t) > 0`, prove exact balance conservation AND exact
     energy dissipation `d/dt (½ ‖c - f(t)‖₂²) = -(∑_j (⟪W_j, R⟫² + a_j² ‖R‖₂²)) / (2d) ≤ 0`
     (strictly `< 0` whenever `R ≠ 0` and some `a_j ≠ 0`).
3. **`zp_grokking_fourier_vs_memorizer_norm_crossover`**:
   - For **all `p ≥ 5`**, prove the exact 3-phase-shift cosine and sine identities and construct an
     explicit **6-neuron single-frequency quadratic Fourier circuit** satisfying
     `fourierGen p a b c = cos(2π (a + b - c) / p)` on **all `p³` triples** `(a, b, c) ∈ (Fin p)³`.
   - Prove exact **100% classification accuracy** with margin `1 - cos(2π / p) > 0` on all `p²`
     inputs, and exact linear-in-`p` parameter `ℓ₂` norm² `≤ 13 p`.
   - Contrast with **any** unit-margin lookup-table memorizer on a subset `S ⊂ Fin p × Fin p`
     (`0` outside `S`, so `0%` strict classification accuracy on `Sᶜ`, and norm² `≥ |S|`), proving
     strict `L₂` weight-decay preference **`fourierGenNormSq p < memNormSq S mem`** whenever
     `|S| ≥ α p²` (`α > 0`) and `p > 13 / α`.
4. **`relu_tv1_noether_grokking_d42_witness`**:
   - Concrete `N = 3` grid `[0, 1, 2, 3] → [0, 1, 0, 2]` (`discreteTV1 = 6`: universal lower bound
     vs. exact 2-neuron balanced attainment), 2-neuron positive-cone ReLU Noether conservation &
     strict energy dissipation witness, `p = 5` single-frequency Fourier margin witness, and
     `p = 29, α = 1/2` Grokking norm crossover (`377 < 420.5`).

## Honest Scope Note
- In Theorem 2, gradient-flow conservation and dissipation assume a given differentiable non-kink
  trajectory `(a, W)` rather than constructing global Picard–Lindelöf ODE existence across ReLU
  kink hyperplanes.
- In Theorem 3, the Grokking result establishes the exact `O(p)` vs `Ω(|S|)` `L₂` weight-decay
  norm crossover and margin separation between the 6-neuron Fourier circuit and lookup-table
  memorizers (rather than the full two-stage `t_mem ≪ t_grok` training-time ODE).
-/

noncomputable section

namespace TheoryLab.NNSubRiemannian.D42

open scoped BigOperators

/-- Scalar ReLU activation `max(0, x)`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Piecewise derivative of ReLU away from the kink `0`. -/
def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-! ### Section 1: Exact Infinite-Width ReLU `TV¹` Representer Theorem -/

/-- Secant slope between consecutive grid points `(x_i, y_i)` and `(x_{i+1}, y_{i+1})`. -/
def secSlope {N : ℕ} (x y : Fin (N + 1) → ℝ) (i : Fin N) : ℝ :=
  (y i.succ - y i.castSucc) / (x i.succ - x i.castSucc)

/-- Discrete second-difference total variation `∑_{j=0}^{N-2} |s_{j+1} - s_j|`. -/
def discreteTV1 {N : ℕ} (x y : Fin (N + 1) → ℝ) : ℝ :=
  ∑ j : Fin (N - 1), |secSlope x y ⟨j.val + 1, by omega⟩ - secSlope x y ⟨j.val, by omega⟩|

/-- Arbitrary 1-hidden-layer width-`m` ReLU network with affine skip connection. -/
def reluNet {m : ℕ} (a w b : Fin m → ℝ) (c d : ℝ) (t : ℝ) : ℝ :=
  c + d * t + ∑ k : Fin m, a k * relu (w k * t + b k)

private lemma relu_slope_bounds {u₀ u₁ : ℝ} (h01 : u₀ < u₁) :
    0 ≤ (relu u₁ - relu u₀) / (u₁ - u₀) ∧ (relu u₁ - relu u₀) / (u₁ - u₀) ≤ 1 := by
  have hd : 0 < u₁ - u₀ := sub_pos.mpr h01
  unfold relu
  refine ⟨div_nonneg ?_ hd.le, (div_le_one hd).mpr ?_⟩
  · rcases le_or_gt u₀ 0 with h0 | h0
    · rw [max_eq_left h0]; linarith [le_max_left 0 u₁]
    · rw [max_eq_right h0.le, max_eq_right (by linarith)]; linarith
  · rcases le_or_gt u₁ 0 with h1 | h1
    · rw [max_eq_left h1, max_eq_left (by linarith)]; linarith
    · rw [max_eq_right h1.le]; linarith [le_max_right 0 u₀]

private lemma relu_mono_slope {u₀ u₁ u₂ : ℝ} (h01 : u₀ < u₁) (h12 : u₁ < u₂) :
    (relu u₁ - relu u₀) / (u₁ - u₀) ≤ (relu u₂ - relu u₁) / (u₂ - u₁) := by
  have d01 : 0 < u₁ - u₀ := sub_pos.mpr h01
  have d12 : 0 < u₂ - u₁ := sub_pos.mpr h12
  rcases le_or_gt u₁ 0 with h1 | h1
  · have hL : (relu u₁ - relu u₀) / (u₁ - u₀) = 0 := by
      unfold relu; rw [max_eq_left h1, max_eq_left (by linarith)]; ring
    rw [hL]
    exact (relu_slope_bounds h12).1
  · have hL : (relu u₁ - relu u₀) / (u₁ - u₀) ≤ 1 := (relu_slope_bounds h01).2
    have hR : 1 ≤ (relu u₂ - relu u₁) / (u₂ - u₁) := by
      rw [one_le_div d12]
      unfold relu
      rw [max_eq_right h1.le]
      linarith [le_max_right 0 u₂]
    linarith

private lemma relu_affine_slope_props (w b : ℝ) {t₀ t₁ : ℝ} (h01 : t₀ < t₁) :
    (0 ≤ w → 0 ≤ (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) ∧
      (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) ≤ w) ∧
    (w ≤ 0 → w ≤ (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) ∧
      (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) ≤ 0) := by
  have hd : 0 < t₁ - t₀ := sub_pos.mpr h01
  constructor
  · intro hw
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp [relu]
    · have hu : w * t₀ + b < w * t₁ + b := by nlinarith
      have hbd := relu_slope_bounds hu
      have heq : (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) =
          w * ((relu (w * t₁ + b) - relu (w * t₀ + b)) / ((w * t₁ + b) - (w * t₀ + b))) := by
        have : (w * t₁ + b) - (w * t₀ + b) = w * (t₁ - t₀) := by ring
        rw [this]; field_simp [hw_pos.ne', hd.ne']
      rw [heq]
      exact ⟨mul_nonneg hw_pos.le hbd.1, by nlinarith [hbd.2]⟩
  · intro hw
    rcases eq_or_lt_of_le hw with rfl | hw_neg
    · simp [relu]
    · have hu : w * t₁ + b < w * t₀ + b := by nlinarith
      have hbd := relu_slope_bounds hu
      have heq : (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) =
          w * ((relu (w * t₀ + b) - relu (w * t₁ + b)) / ((w * t₀ + b) - (w * t₁ + b))) := by
        have : (w * t₀ + b) - (w * t₁ + b) = -w * (t₁ - t₀) := by ring
        rw [this]; field_simp [hw_neg.ne, hd.ne']; ring
      rw [heq]
      exact ⟨by nlinarith [hbd.2], mul_nonpos_of_nonpos_of_nonneg hw_neg.le hbd.1⟩

private lemma relu_affine_slope_mono (w b : ℝ) {t₀ t₁ t₂ : ℝ} (h01 : t₀ < t₁) (h12 : t₁ < t₂) :
    (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) ≤
      (relu (w * t₂ + b) - relu (w * t₁ + b)) / (t₂ - t₁) := by
  have d01 : 0 < t₁ - t₀ := sub_pos.mpr h01
  have d12 : 0 < t₂ - t₁ := sub_pos.mpr h12
  rcases lt_trichotomy w 0 with hw_neg | rfl | hw_pos
  · have hu21 : w * t₂ + b < w * t₁ + b := by nlinarith
    have hu10 : w * t₁ + b < w * t₀ + b := by nlinarith
    have hms := relu_mono_slope hu21 hu10
    have eL : (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) =
        w * ((relu (w * t₀ + b) - relu (w * t₁ + b)) / ((w * t₀ + b) - (w * t₁ + b))) := by
      have : (w * t₀ + b) - (w * t₁ + b) = -w * (t₁ - t₀) := by ring
      rw [this]; field_simp [hw_neg.ne, d01.ne']; ring
    have eR : (relu (w * t₂ + b) - relu (w * t₁ + b)) / (t₂ - t₁) =
        w * ((relu (w * t₁ + b) - relu (w * t₂ + b)) / ((w * t₁ + b) - (w * t₂ + b))) := by
      have : (w * t₁ + b) - (w * t₂ + b) = -w * (t₂ - t₁) := by ring
      rw [this]; field_simp [hw_neg.ne, d12.ne']; ring
    rw [eL, eR]
    exact mul_le_mul_of_nonpos_left hms hw_neg.le
  · simp [relu]
  · have hu01 : w * t₀ + b < w * t₁ + b := by nlinarith
    have hu12 : w * t₁ + b < w * t₂ + b := by nlinarith
    have hms := relu_mono_slope hu01 hu12
    have eL : (relu (w * t₁ + b) - relu (w * t₀ + b)) / (t₁ - t₀) =
        w * ((relu (w * t₁ + b) - relu (w * t₀ + b)) / ((w * t₁ + b) - (w * t₀ + b))) := by
      have : (w * t₁ + b) - (w * t₀ + b) = w * (t₁ - t₀) := by ring
      rw [this]; field_simp [hw_pos.ne', d01.ne']
    have eR : (relu (w * t₂ + b) - relu (w * t₁ + b)) / (t₂ - t₁) =
        w * ((relu (w * t₂ + b) - relu (w * t₁ + b)) / ((w * t₂ + b) - (w * t₁ + b))) := by
      have : (w * t₂ + b) - (w * t₁ + b) = w * (t₂ - t₁) := by ring
      rw [this]; field_simp [hw_pos.ne', d12.ne']
    rw [eL, eR]
    exact mul_le_mul_of_nonneg_left hms hw_pos.le

private lemma sum_fin_diff :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
      ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, sum_fin_diff n (fun i => f i.castSucc)]
    simp only [Fin.succ_castSucc, Fin.last_succ, Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma strictMono_of_step {N : ℕ} (x : Fin (N + 1) → ℝ)
    (hx : ∀ i : Fin N, x i.castSucc < x i.succ) : StrictMono x := by
  intro i j hij
  have haux : ∀ k : ℕ, ∀ hk : i.val + k ≤ N, i.val + k = j.val → x i < x j := by
    intro k
    induction k with
    | zero =>
      intro _ heq
      exact absurd (Fin.ext (by omega : i.val = j.val)) hij.ne
    | succ k ih =>
      intro hk heq
      rcases eq_or_ne k 0 with rfl | hk0
      · have hstep := hx ⟨i.val, by omega⟩
        have h1 : (⟨i.val, by omega⟩ : Fin N).castSucc = i := Fin.ext rfl
        have h2 : (⟨i.val, by omega⟩ : Fin N).succ = j := Fin.ext (by simp; omega)
        rwa [h1, h2] at hstep
      · let mid : Fin (N + 1) := ⟨i.val + k, by omega⟩
        have h1 : x i < x mid := by
          have : ∀ k', 1 ≤ k' → i.val + k' ≤ N → x i < x ⟨i.val + k', by omega⟩ := by
            intro k'
            induction k' with
            | zero => intro h0; omega
            | succ k'' ih' =>
              intro _ hle
              rcases eq_or_ne k'' 0 with rfl | hne
              · have hs := hx ⟨i.val, by omega⟩
                have ha : (⟨i.val, by omega⟩ : Fin N).castSucc = i := Fin.ext rfl
                have hb : (⟨i.val, by omega⟩ : Fin N).succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
                rwa [ha, hb] at hs
              · have hprev := ih' (by omega) (by omega)
                have hs := hx ⟨i.val + k'', by omega⟩
                exact lt_trans hprev hs
          exact this k (by omega) (by omega)
        have h2 : x mid < x j := by
          have hs := hx ⟨i.val + k, by omega⟩
          have ha : (⟨i.val + k, by omega⟩ : Fin N).castSucc = mid := Fin.ext rfl
          have hb : (⟨i.val + k, by omega⟩ : Fin N).succ = j := Fin.ext (by simp; omega)
          rwa [ha, hb] at hs
        exact lt_trans h1 h2
  exact haux (j.val - i.val) (by omega) (by omega)

private lemma relu_mul_nonneg {w z : ℝ} (hw : 0 ≤ w) : relu (w * z) = w * relu z := by
  unfold relu
  rcases le_or_gt z 0 with hz | hz
  · rw [max_eq_left hz, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hw hz), mul_zero]
  · rw [max_eq_right hz.le, max_eq_right (mul_nonneg hw hz.le)]

private lemma tv1_lower_bound {N m : ℕ} (hN : 2 ≤ N)
    (x y : Fin (N + 1) → ℝ) (hx : ∀ i : Fin N, x i.castSucc < x i.succ)
    (a w b : Fin m → ℝ) (c d : ℝ)
    (hfit : ∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) :
    discreteTV1 x y ≤ ∑ k : Fin m, |a k * w k| ∧
    ∑ k : Fin m, |a k * w k| ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ∧
    (∑ k : Fin m, |a k * w k| = (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ↔
      ∀ k : Fin m, |a k| = |w k|) := by
  have hdiff_eq : ∀ j : Fin (N - 1),
      secSlope x y ⟨j.val + 1, by omega⟩ - secSlope x y ⟨j.val, by omega⟩ =
      ∑ k : Fin m, a k *
        ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) - relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) /
          (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
         (relu (w k * x ⟨j.val + 1, by omega⟩ + b k) - relu (w k * x ⟨j.val, by omega⟩ + b k)) /
          (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)) := by
    intro j
    have hslope_decomp : ∀ (i : Fin N),
        secSlope x y i = d + ∑ k : Fin m, a k *
          ((relu (w k * x i.succ + b k) - relu (w k * x i.castSucc + b k)) /
            (x i.succ - x i.castSucc)) := by
      intro i
      unfold secSlope
      rw [← hfit i.succ, ← hfit i.castSucc]
      unfold reluNet
      have hden : x i.succ - x i.castSucc ≠ 0 := (sub_pos.mpr (hx i)).ne'
      have hnum : (c + d * x i.succ + ∑ k : Fin m, a k * relu (w k * x i.succ + b k)) -
          (c + d * x i.castSucc + ∑ k : Fin m, a k * relu (w k * x i.castSucc + b k)) =
          d * (x i.succ - x i.castSucc) +
          ∑ k : Fin m, a k * (relu (w k * x i.succ + b k) - relu (w k * x i.castSucc + b k)) := by
        have hsub : (∑ k : Fin m, a k * relu (w k * x i.succ + b k)) -
            (∑ k : Fin m, a k * relu (w k * x i.castSucc + b k)) =
            ∑ k : Fin m, a k * (relu (w k * x i.succ + b k) - relu (w k * x i.castSucc + b k)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      rw [hnum, add_div, mul_div_cancel_right₀ d hden, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hslope_decomp ⟨j.val + 1, by omega⟩, hslope_decomp ⟨j.val, by omega⟩]
    have hsub : (d + ∑ k : Fin m, a k * ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) -
          relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) / (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩))) -
        (d + ∑ k : Fin m, a k * ((relu (w k * x ⟨j.val + 1, by omega⟩ + b k) -
          relu (w k * x ⟨j.val, by omega⟩ + b k)) / (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩))) =
        ∑ k : Fin m, a k * ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) -
          relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) / (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
         (relu (w k * x ⟨j.val + 1, by omega⟩ + b k) -
          relu (w k * x ⟨j.val, by omega⟩ + b k)) / (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)) := by
      have : (∑ k : Fin m, a k * ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) -
            relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) / (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩))) -
          (∑ k : Fin m, a k * ((relu (w k * x ⟨j.val + 1, by omega⟩ + b k) -
            relu (w k * x ⟨j.val, by omega⟩ + b k)) / (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩))) =
          ∑ k : Fin m, a k * ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) -
            relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) / (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
           (relu (w k * x ⟨j.val + 1, by omega⟩ + b k) -
            relu (w k * x ⟨j.val, by omega⟩ + b k)) / (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    exact hsub
  have hneuron_tv : ∀ k : Fin m,
      ∑ j : Fin (N - 1), |a k *
        ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) - relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) /
          (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
         (relu (w k * x ⟨j.val + 1, by omega⟩ + b k) - relu (w k * x ⟨j.val, by omega⟩ + b k)) /
          (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩))| ≤ |a k * w k| := by
    intro k
    let s : Fin ((N - 1) + 1) → ℝ := fun i =>
      (relu (w k * x ⟨i.val + 1, by omega⟩ + b k) - relu (w k * x ⟨i.val, by omega⟩ + b k)) /
        (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩)
    have hstep_nn : ∀ j : Fin (N - 1), 0 ≤ s j.succ - s j.castSucc := by
      intro j
      have h01 : x ⟨j.val, by omega⟩ < x ⟨j.val + 1, by omega⟩ := hx ⟨j.val, by omega⟩
      have h12 : x ⟨j.val + 1, by omega⟩ < x ⟨j.val + 2, by omega⟩ := hx ⟨j.val + 1, by omega⟩
      have hm := relu_affine_slope_mono (w k) (b k) h01 h12
      exact sub_nonneg.mpr hm
    have heq_sum : ∑ j : Fin (N - 1), |a k * (s j.succ - s j.castSucc)| =
        |a k| * (s (Fin.last (N - 1)) - s 0) := by
      calc ∑ j : Fin (N - 1), |a k * (s j.succ - s j.castSucc)|
          = ∑ j : Fin (N - 1), |a k| * (s j.succ - s j.castSucc) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hstep_nn j)]
        _ = |a k| * ∑ j : Fin (N - 1), (s j.succ - s j.castSucc) := (Finset.mul_sum _ _ _).symm
        _ = |a k| * (s (Fin.last (N - 1)) - s 0) := by rw [sum_fin_diff (N - 1) s]
    have hrange : s (Fin.last (N - 1)) - s 0 ≤ |w k| := by
      have hlast_lt : x ⟨(Fin.last (N - 1)).val, by omega⟩ < x ⟨(Fin.last (N - 1)).val + 1, by omega⟩ :=
        hx ⟨(Fin.last (N - 1)).val, by omega⟩
      have h0_lt : x ⟨0, by omega⟩ < x ⟨1, by omega⟩ := hx ⟨0, by omega⟩
      rcases le_or_gt 0 (w k) with hw | hw
      · have hb1 := (relu_affine_slope_props (w k) (b k) hlast_lt).1 hw
        have hb0 := (relu_affine_slope_props (w k) (b k) h0_lt).1 hw
        rw [abs_of_nonneg hw]
        linarith [hb1.2, hb0.1]
      · have hb1 := (relu_affine_slope_props (w k) (b k) hlast_lt).2 hw.le
        have hb0 := (relu_affine_slope_props (w k) (b k) h0_lt).2 hw.le
        rw [abs_of_neg hw]
        linarith [hb1.2, hb0.1]
    have hmatch : ∑ j : Fin (N - 1), |a k *
        ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) - relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) /
          (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
         (relu (w k * x ⟨j.val + 1, by omega⟩ + b k) - relu (w k * x ⟨j.val, by omega⟩ + b k)) /
          (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩))| =
        ∑ j : Fin (N - 1), |a k * (s j.succ - s j.castSucc)| := rfl
    rw [hmatch, heq_sum, abs_mul]
    exact mul_le_mul_of_nonneg_left hrange (abs_nonneg (a k))
  refine ⟨?_, ?_, ?_⟩
  · unfold discreteTV1
    calc ∑ j : Fin (N - 1), |secSlope x y ⟨j.val + 1, by omega⟩ - secSlope x y ⟨j.val, by omega⟩|
        ≤ ∑ j : Fin (N - 1), ∑ k : Fin m, |a k *
            ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) - relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) /
              (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
             (relu (w k * x ⟨j.val + 1, by omega⟩ + b k) - relu (w k * x ⟨j.val, by omega⟩ + b k)) /
              (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩))| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hdiff_eq j]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin m, ∑ j : Fin (N - 1), |a k *
            ((relu (w k * x ⟨j.val + 2, by omega⟩ + b k) - relu (w k * x ⟨j.val + 1, by omega⟩ + b k)) /
              (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
             (relu (w k * x ⟨j.val + 1, by omega⟩ + b k) - relu (w k * x ⟨j.val, by omega⟩ + b k)) /
              (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩))| := Finset.sum_comm
      _ ≤ ∑ k : Fin m, |a k * w k| := Finset.sum_le_sum fun k _ => hneuron_tv k
  · have hsum_le : ∑ k : Fin m, |a k * w k| ≤ ∑ k : Fin m, (a k ^ 2 + w k ^ 2) / 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      nlinarith [sq_abs (a k), sq_abs (w k), sq_nonneg (|a k| - |w k|)]
    rw [← Finset.sum_div] at hsum_le
    linarith
  · constructor
    · intro heq k
      have hgap_nn : ∀ j : Fin m, 0 ≤ (|a j| - |w j|) ^ 2 := fun j => sq_nonneg _
      have hgap_sum : ∑ j : Fin m, (|a j| - |w j|) ^ 2 = 0 := by
        have hrew : ∑ j : Fin m, (|a j| - |w j|) ^ 2 =
            ∑ j : Fin m, (a j ^ 2 + w j ^ 2) - 2 * ∑ j : Fin m, |a j * w j| := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul]; nlinarith [sq_abs (a j), sq_abs (w j)]
        linarith
      have hk0 : (|a k| - |w k|) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hgap_nn j)).mp hgap_sum k (Finset.mem_univ k)
      have : |a k| - |w k| = 0 := sq_eq_zero_iff.mp hk0
      linarith
    · intro hbal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [abs_mul, hbal k]
      nlinarith [sq_abs (a k), sq_abs (w k), hbal k]

/-- **Theorem 1 (Savarese–Evron–Soudry–Srebro Exact Infinite-Width ReLU `TV¹` Representer Theorem)**:
For every `N ≥ 2`, every strictly increasing grid `x : Fin (N + 1) → ℝ`, and every target vector
`y : Fin (N + 1) → ℝ`:
1. Every width-`m` 2-layer ReLU network (with arbitrary off-grid knots) fitting all `N + 1` points
   satisfies `discreteTV1 x y ≤ ∑ |a_k w_k| ≤ (1/2) ∑ (a_k² + w_k²)` (with AM-GM equality iff
   `∀ k, |a_k| = |w_k|`).
2. There exists an explicit width-`(N - 1)` balanced (`|a_j| = |w_j|`) interior-knot 2-layer ReLU
   network fitting all `N + 1` points and achieving exact minimum norm
   `(1/2) ∑ (a_j² + w_j²) = ∑ |a_j w_j| = discreteTV1 x y`. -/
theorem relu_tv1_exact_representer_theorem {N : ℕ} (hN : 2 ≤ N)
    (x y : Fin (N + 1) → ℝ) (hx : ∀ i : Fin N, x i.castSucc < x i.succ) :
    (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) →
      discreteTV1 x y ≤ ∑ k : Fin m, |a k * w k| ∧
      ∑ k : Fin m, |a k * w k| ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ∧
      (∑ k : Fin m, |a k * w k| = (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ↔
        ∀ k : Fin m, |a k| = |w k|)) ∧
    (∃ (a w b : Fin (N - 1) → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) ∧
      (∀ j : Fin (N - 1), |a j| = |w j|) ∧
      ∑ j : Fin (N - 1), |a j * w j| = discreteTV1 x y ∧
      (1 / 2 : ℝ) * ∑ j : Fin (N - 1), (a j ^ 2 + w j ^ 2) = discreteTV1 x y) := by
  refine ⟨fun m a w b c d hfit => tv1_lower_bound hN x y hx a w b c d hfit, ?_⟩
  let δ : Fin (N - 1) → ℝ := fun j =>
    secSlope x y ⟨j.val + 1, by omega⟩ - secSlope x y ⟨j.val, by omega⟩
  let s0 : ℝ := secSlope x y ⟨0, by omega⟩
  let a : Fin (N - 1) → ℝ := fun j => if 0 ≤ δ j then Real.sqrt |δ j| else -Real.sqrt |δ j|
  let w : Fin (N - 1) → ℝ := fun j => Real.sqrt |δ j|
  let b : Fin (N - 1) → ℝ := fun j => -Real.sqrt |δ j| * x ⟨j.val + 1, by omega⟩
  let c : ℝ := y 0 - s0 * x 0
  let d : ℝ := s0
  have hx_sm : StrictMono x := strictMono_of_step x hx
  have haw_eq : ∀ j : Fin (N - 1), a j * w j = δ j := by
    intro j
    by_cases hj : 0 ≤ δ j
    · simp only [a, w, hj, ↓reduceIte]
      rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg hj]
    · simp only [a, w, hj, ↓reduceIte, neg_mul]
      rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_neg (lt_of_not_ge hj), neg_neg]
  have hterm_eq : ∀ (j : Fin (N - 1)) (t : ℝ),
      a j * relu (w j * t + b j) = δ j * relu (t - x ⟨j.val + 1, by omega⟩) := by
    intro j t
    have harg : w j * t + b j = w j * (t - x ⟨j.val + 1, by omega⟩) := by simp [w, b]; ring
    rw [harg, relu_mul_nonneg (Real.sqrt_nonneg _)]
    calc a j * (w j * relu (t - x ⟨j.val + 1, by omega⟩))
        = (a j * w j) * relu (t - x ⟨j.val + 1, by omega⟩) := by ring
      _ = δ j * relu (t - x ⟨j.val + 1, by omega⟩) := by rw [haw_eq j]
  have hnet_eq : ∀ (t : ℝ),
      reluNet a w b c d t = y 0 + s0 * (t - x 0) +
        ∑ j : Fin (N - 1), δ j * relu (t - x ⟨j.val + 1, by omega⟩) := by
    intro t
    unfold reluNet
    have hs : ∑ j : Fin (N - 1), a j * relu (w j * t + b j) =
        ∑ j : Fin (N - 1), δ j * relu (t - x ⟨j.val + 1, by omega⟩) :=
      Finset.sum_congr rfl fun j _ => hterm_eq j t
    rw [hs]; simp [c, d]; ring
  have hfit_k : ∀ (k : ℕ) (hk : k ≤ N), reluNet a w b c d (x ⟨k, by omega⟩) = y ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hnet_eq]
      have hz : ∑ j : Fin (N - 1), δ j * relu (x 0 - x ⟨j.val + 1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hle : x 0 ≤ x ⟨j.val + 1, by omega⟩ :=
          (hx_sm (show (0 : Fin (N + 1)) < ⟨j.val + 1, by omega⟩ by simp)).le
        unfold relu
        rw [max_eq_left (by linarith), mul_zero]
      have h0 : (⟨0, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext rfl
      rw [h0, hz]; ring
    | succ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [hnet_eq]
        have hz : ∑ j : Fin (N - 1), δ j * relu (x ⟨1, by omega⟩ - x ⟨j.val + 1, by omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hle : x ⟨1, by omega⟩ ≤ x ⟨j.val + 1, by omega⟩ :=
            hx_sm.monotone (show (⟨1, by omega⟩ : Fin (N + 1)) ≤ ⟨j.val + 1, by omega⟩ by simp [Fin.le_def])
          unfold relu
          rw [max_eq_left (by linarith), mul_zero]
        rw [hz, add_zero]
        have hden : x (⟨0, by omega⟩ : Fin N).succ - x (⟨0, by omega⟩ : Fin N).castSucc ≠ 0 :=
          (sub_pos.mpr (hx ⟨0, by omega⟩)).ne'
        have hs0_eq : s0 * (x ⟨1, by omega⟩ - x 0) = y ⟨1, by omega⟩ - y 0 := by
          exact div_mul_cancel₀ _ hden
        linarith
      · have hprev := ih (by omega)
        rw [hnet_eq] at hprev ⊢
        have hdiff_sum :
            (∑ j : Fin (N - 1), δ j * relu (x ⟨k + 1, by omega⟩ - x ⟨j.val + 1, by omega⟩)) -
            (∑ j : Fin (N - 1), δ j * relu (x ⟨k, by omega⟩ - x ⟨j.val + 1, by omega⟩)) =
            (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) *
              (secSlope x y ⟨k, by omega⟩ - s0) := by
          have hterm : ∀ j : Fin (N - 1),
              δ j * relu (x ⟨k + 1, by omega⟩ - x ⟨j.val + 1, by omega⟩) -
              δ j * relu (x ⟨k, by omega⟩ - x ⟨j.val + 1, by omega⟩) =
              if j.val < k then δ j * (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) else 0 := by
            intro j
            by_cases hjk : j.val < k
            · rw [if_pos hjk]
              have hle1 : x ⟨j.val + 1, by omega⟩ ≤ x ⟨k, by omega⟩ :=
                hx_sm.monotone (show (⟨j.val + 1, by omega⟩ : Fin (N + 1)) ≤ ⟨k, by omega⟩ by
                  simp [Fin.le_def]; omega)
              have hle2 : x ⟨j.val + 1, by omega⟩ ≤ x ⟨k + 1, by omega⟩ :=
                hx_sm.monotone (show (⟨j.val + 1, by omega⟩ : Fin (N + 1)) ≤ ⟨k + 1, by omega⟩ by
                  simp [Fin.le_def]; omega)
              unfold relu
              rw [max_eq_right (by linarith), max_eq_right (by linarith)]
              ring
            · rw [if_neg hjk]
              have hge1 : x ⟨k, by omega⟩ ≤ x ⟨j.val + 1, by omega⟩ :=
                hx_sm.monotone (show (⟨k, by omega⟩ : Fin (N + 1)) ≤ ⟨j.val + 1, by omega⟩ by
                  simp [Fin.le_def]; omega)
              have hge2 : x ⟨k + 1, by omega⟩ ≤ x ⟨j.val + 1, by omega⟩ :=
                hx_sm.monotone (show (⟨k + 1, by omega⟩ : Fin (N + 1)) ≤ ⟨j.val + 1, by omega⟩ by
                  simp [Fin.le_def]; omega)
              unfold relu
              rw [max_eq_left (by linarith), max_eq_left (by linarith)]
              ring
          have hstep1 :
              (∑ j : Fin (N - 1), δ j * relu (x ⟨k + 1, by omega⟩ - x ⟨j.val + 1, by omega⟩)) -
              (∑ j : Fin (N - 1), δ j * relu (x ⟨k, by omega⟩ - x ⟨j.val + 1, by omega⟩)) =
              (∑ j : Fin (N - 1), if j.val < k then δ j else 0) *
                (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hterm j]
            split_ifs <;> ring
          have htel : ∑ j : Fin (N - 1), (if j.val < k then δ j else 0) =
              secSlope x y ⟨k, by omega⟩ - s0 := by
            have hconv : ∑ j : Fin (N - 1), (if j.val < k then δ j else 0) =
                ∑ i : Fin k, (secSlope x y ⟨i.val + 1, by omega⟩ - secSlope x y ⟨i.val, by omega⟩) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij
                (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
                (fun _ _ => Finset.mem_univ _)
                (fun j₁ _ j₂ _ h => Fin.ext (congrArg Fin.val h))
                (fun i _ => ⟨⟨i.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            exact hconv.trans
              (sum_fin_diff k (fun i : Fin (k + 1) => secSlope x y ⟨i.val, by omega⟩))
          rw [hstep1, htel]; ring
        have hden : x (⟨k, by omega⟩ : Fin N).succ - x (⟨k, by omega⟩ : Fin N).castSucc ≠ 0 :=
          (sub_pos.mpr (hx ⟨k, by omega⟩)).ne'
        have hsk : secSlope x y ⟨k, by omega⟩ * (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) =
            y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩ :=
          div_mul_cancel₀ _ hden
        linarith
  refine ⟨a, w, b, c, d, fun i => hfit_k i.val (by omega), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : 0 ≤ δ j <;> simp [a, w, hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [haw_eq j]
  · have hsq : ∀ j : Fin (N - 1), a j ^ 2 + w j ^ 2 = 2 * |δ j| := by
      intro j
      by_cases hj : 0 ≤ δ j
      · simp only [a, w, hj, ↓reduceIte]
        rw [Real.sq_sqrt (abs_nonneg _)]; ring
      · simp only [a, w, hj, ↓reduceIte, neg_sq]
        rw [Real.sq_sqrt (abs_nonneg _)]; ring
    calc (1 / 2 : ℝ) * ∑ j : Fin (N - 1), (a j ^ 2 + w j ^ 2)
        = (1 / 2 : ℝ) * ∑ j : Fin (N - 1), (2 * |δ j|) := by
          congr 1; exact Finset.sum_congr rfl fun j _ => hsq j
      _ = ∑ j : Fin (N - 1), |δ j| := by rw [← Finset.mul_sum]; ring
      _ = discreteTV1 x y := rfl

/-! ### Section 2: 2-Layer Homogeneous ReLU Noether Conservation & Positive-Cone Coupled Flow -/

private lemma hasDerivAt_relu_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt relu (reluDeriv z) z ∧ z * reluDeriv z = relu z := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hd : HasDerivAt relu 0 z := by
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 z := hasDerivAt_const z 0
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hneg] with u hu
      exact max_eq_left (le_of_lt hu)
    have hdrv : reluDeriv z = 0 := by simp [reluDeriv, not_lt.mpr hneg.le]
    rw [hdrv]
    exact ⟨hd, by unfold relu; rw [max_eq_left hneg.le, mul_zero]⟩
  · have hd : HasDerivAt relu 1 z := by
      have h1 : HasDerivAt (fun u : ℝ => u) 1 z := hasDerivAt_id z
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with u hu
      exact max_eq_right (le_of_lt hu)
    have hdrv : reluDeriv z = 1 := by simp [reluDeriv, hpos]
    rw [hdrv]
    exact ⟨hd, by unfold relu; rw [max_eq_right hpos.le, mul_one]⟩

private lemma const_of_hasDerivAt_zero_Icc {g : ℝ → ℝ} {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁)
    (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt g 0 t) :
    g t₁ = g t₀ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hcont : ContinuousOn g (Set.Icc t₀ t₁) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) hlt hcont
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hden : t₁ - t₀ ≠ 0 := (sub_pos.mpr hlt).ne'
    have h0 : g t₁ - g t₀ = 0 := by
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right hden
      exact this
    linarith

/-- **Theorem 2 (2-Layer Homogeneous ReLU Noether Balance Law & Positive-Cone Coupled Flow)**:
1. Exact non-kink ReLU derivative & Euler identity `z * reluDeriv z = relu z` (`z ≠ 0`).
2. For arbitrary width `m`, input dim `d`, dataset size `S`, and arbitrary time-varying loss
   residuals `r(t, s)`, every neuron preserves **`a_j(t)² - ‖W_j(t)‖₂² = const`** identically on
   every closed non-kink interval `[t₀, t₁]`.
3. Along the coupled multi-neuron positive-cone ReLU gradient flow (`y(+e_i) = c_i, y(-e_i) = 0`,
   `W_{j,i}(t) > 0`), every neuron conserves `a_j(t)² - ‖W_j(t)‖₂² = const`, and the squared
   prediction loss `L(t) = ½ ‖c - f(t)‖₂²` dissipates at the exact rate
   `-(∑_j (⟪W_j, R⟫² + a_j² ‖R‖₂²)) / (2d) ≤ 0` (strictly `< 0` whenever `R ≠ 0` and some `a_j ≠ 0`). -/
theorem relu_homogeneous_noether_and_positive_cone_flow :
    (∀ z : ℝ, z ≠ 0 → HasDerivAt relu (reluDeriv z) z ∧ z * reluDeriv z = relu z) ∧
    (∀ {m d S : ℕ} (x : Fin S → Fin d → ℝ) (r : ℝ → Fin S → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t₀ t₁ : ℝ),
      t₀ ≤ t₁ →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (s : Fin S), ∑ i : Fin d, W j i t * x s i ≠ 0) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (a j) (∑ s : Fin S, r t s * relu (∑ i : Fin d, W j i t * x s i)) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) (∑ s : Fin S,
          r t s * a j t * reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      (∀ j : Fin m, a j t₁ ^ 2 - ∑ i : Fin d, W j i t₁ ^ 2 =
        a j t₀ ^ 2 - ∑ i : Fin d, W j i t₀ ^ 2)) ∧
    (∀ {m d : ℕ} (hd : 0 < d) (c : Fin d → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t : ℝ),
      let f : ℝ → Fin d → ℝ := fun τ i => ∑ j : Fin m, a j τ * W j i τ
      let R : Fin d → ℝ := fun i => c i - f t i
      (∀ j : Fin m,
        HasDerivAt (a j) ((∑ i : Fin d, R i * W j i t) / (2 * (d : ℝ))) t) →
      (∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) ((a j t * R i) / (2 * (d : ℝ))) t) →
      (∀ j : Fin m, HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin d, (c i - f τ i) ^ 2)
        (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ))) t ∧
      (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) ≤ 0) ∧
      (((∃ i : Fin d, R i ≠ 0) ∧ (∃ j : Fin m, a j t ≠ 0)) →
        -(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) < 0)) := by
  refine ⟨fun _ hz => hasDerivAt_relu_of_ne_zero hz, ?_, ?_⟩
  · intro m d S x r a W t₀ t₁ hle hnk ha hW
    have hd0 : ∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t := by
      intro t ht j
      have ha2 : HasDerivAt (fun τ => a j τ ^ 2)
          (2 * a j t * (∑ s : Fin S, r t s * relu (∑ i : Fin d, W j i t * x s i))) t := by
        simpa [pow_one, mul_assoc] using (ha t ht j).pow 2
      have hW2 : HasDerivAt (fun τ => ∑ i : Fin d, W j i τ ^ 2)
          (∑ i : Fin d, 2 * W j i t * (∑ s : Fin S,
            r t s * a j t * reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i)) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        simpa [pow_one, mul_assoc] using (hW t ht j i).pow 2
      have heq_deriv :
          2 * a j t * (∑ s : Fin S, r t s * relu (∑ i : Fin d, W j i t * x s i)) =
          ∑ i : Fin d, 2 * W j i t * (∑ s : Fin S,
            r t s * a j t * reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) := by
        calc 2 * a j t * (∑ s : Fin S, r t s * relu (∑ i : Fin d, W j i t * x s i))
            = 2 * a j t * (∑ s : Fin S, r t s *
                ((∑ i : Fin d, W j i t * x s i) *
                  reluDeriv (∑ i' : Fin d, W j i' t * x s i'))) := by
              congr 1
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [(hasDerivAt_relu_of_ne_zero (hnk t ht j s)).2]
          _ = ∑ s : Fin S, ∑ i : Fin d,
                2 * W j i t * (r t s * a j t *
                  reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hpull : (∑ i : Fin d, W j i t * x s i) *
                  reluDeriv (∑ i' : Fin d, W j i' t * x s i') =
                  ∑ i : Fin d, (W j i t * x s i) *
                    reluDeriv (∑ i' : Fin d, W j i' t * x s i') := Finset.sum_mul _ _ _
              rw [hpull, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin d, ∑ s : Fin S,
                2 * W j i t * (r t s * a j t *
                  reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) := Finset.sum_comm
          _ = ∑ i : Fin d, 2 * W j i t * (∑ s : Fin S,
                r t s * a j t * reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) := by
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      convert ha2.sub hW2 using 1
      linarith
    exact ⟨hd0, fun j => const_of_hasDerivAt_zero_Icc hle (fun t ht => hd0 t ht j)⟩
  · intro m d hd c a W t f R ha hW
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hbal : ∀ j : Fin m, HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t := by
      intro j
      have ha2 : HasDerivAt (fun τ => a j τ ^ 2)
          (2 * a j t * ((∑ i : Fin d, R i * W j i t) / (2 * (d : ℝ)))) t := by
        simpa [pow_one, mul_assoc] using (ha j).pow 2
      have hW2 : HasDerivAt (fun τ => ∑ i : Fin d, W j i τ ^ 2)
          (∑ i : Fin d, 2 * W j i t * ((a j t * R i) / (2 * (d : ℝ)))) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        simpa [pow_one, mul_assoc] using (hW j i).pow 2
      convert ha2.sub hW2 using 1
      have hmatch : 2 * a j t * ((∑ i : Fin d, R i * W j i t) / (2 * (d : ℝ))) =
          ∑ i : Fin d, 2 * W j i t * ((a j t * R i) / (2 * (d : ℝ))) := by
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hloss : HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin d, (c i - f τ i) ^ 2)
        (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ))) t := by
      have hf_deriv : ∀ i : Fin d,
          HasDerivAt (fun τ => c i - f τ i)
            (-(∑ j : Fin m, (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ)))))) t := by
        intro i
        have hsum_d : HasDerivAt (fun τ => f τ i)
            (∑ j : Fin m, (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ))))) t := by
          refine HasDerivAt.fun_sum fun j _ => (ha j).mul (hW j i)
        simpa using (hasDerivAt_const t (c i)).sub hsum_d
      have hsq_sum : HasDerivAt (fun τ => ∑ i : Fin d, (c i - f τ i) ^ 2)
          (∑ i : Fin d, 2 * R i *
            (-(∑ j : Fin m, (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ))))))) t := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        simpa [R, pow_one, mul_assoc] using (hf_deriv i).pow 2
      convert hsq_sum.const_mul (1 / 2 : ℝ) using 1
      have hrearr :
          ∑ i : Fin d, 2 * R i *
            (-(∑ j : Fin m, (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ)))))) =
          -(2 * (∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
            a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ))) := by
        have h1 : ∀ i : Fin d,
            2 * R i * (-(∑ j : Fin m, (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ)))))) =
            -2 / (2 * (d : ℝ)) * ∑ j : Fin m,
              ((∑ i' : Fin d, R i' * W j i' t) * (W j i t * R i) + a j t ^ 2 * R i ^ 2) := by
          intro i
          rw [mul_neg, Finset.mul_sum, Finset.mul_sum]
          have : -(∑ j : Fin m, 2 * R i * (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ))))) =
              ∑ j : Fin m, -(2 * R i * (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ))))) := Finset.sum_neg_distrib.symm
          rw [this]
          refine Finset.sum_congr rfl fun j _ => by ring
        calc ∑ i : Fin d, 2 * R i * (-(∑ j : Fin m,
              (((∑ i' : Fin d, R i' * W j i' t) / (2 * (d : ℝ))) * W j i t +
              a j t * ((a j t * R i) / (2 * (d : ℝ))))))
            = ∑ i : Fin d, -2 / (2 * (d : ℝ)) * ∑ j : Fin m,
              ((∑ i' : Fin d, R i' * W j i' t) * (W j i t * R i) + a j t ^ 2 * R i ^ 2) :=
              Finset.sum_congr rfl fun i _ => h1 i
          _ = -2 / (2 * (d : ℝ)) * ∑ i : Fin d, ∑ j : Fin m,
              ((∑ i' : Fin d, R i' * W j i' t) * (W j i t * R i) + a j t ^ 2 * R i ^ 2) :=
              (Finset.mul_sum _ _ _).symm
          _ = -2 / (2 * (d : ℝ)) * ∑ j : Fin m, ∑ i : Fin d,
              ((∑ i' : Fin d, R i' * W j i' t) * (W j i t * R i) + a j t ^ 2 * R i ^ 2) := by
              rw [Finset.sum_comm]
          _ = -2 / (2 * (d : ℝ)) * ∑ j : Fin m,
              ((∑ i : Fin d, W j i t * R i) ^ 2 + a j t ^ 2 * ∑ i : Fin d, R i ^ 2) := by
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hcomm : ∑ i' : Fin d, R i' * W j i' t = ∑ i : Fin d, W j i t * R i :=
                Finset.sum_congr rfl fun i _ => mul_comm _ _
              rw [hcomm, sq]
          _ = -(2 * (∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
              a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ))) := by ring
      rw [hrearr]; ring
    have hnn : 0 ≤ ∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
        a j t ^ 2 * ∑ i : Fin d, R i ^ 2) :=
      Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
    refine ⟨hbal, hloss, by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hnn hd_pos.le), ?_⟩
    rintro ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩
    have hR2_pos : 0 < ∑ i : Fin d, R i ^ 2 := by
      have hterm : 0 < R i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => sq_nonneg (R i)) (Finset.mem_univ i₀))
    have hterm_pos : 0 < (∑ i : Fin d, W j₀ i t * R i) ^ 2 + a j₀ t ^ 2 * ∑ i : Fin d, R i ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hj₀) hR2_pos)
    have hsum_pos : 0 < ∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
        a j t ^ 2 * ∑ i : Fin d, R i ^ 2) :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))) (Finset.mem_univ j₀))
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos hsum_pos hd_pos)

/-! ### Section 3: Single-Frequency `ℤ_p` Fourier Circuit vs. Memorizer Grokking Norm Crossover -/

/-- Exact angle embedding on `ℤ_p`: `x ↦ 2π x / p`. -/
def zpAngle (p : ℕ) (x : Fin p) : ℝ := 2 * Real.pi * (x.val : ℝ) / (p : ℝ)

/-- Phase-shifted `cos` input embedding `u_r(a) = cos(2π a/p + 2π r/3)`. -/
def genUC (p : ℕ) (r : Fin 3) (a : Fin p) : ℝ :=
  Real.cos (zpAngle p a + 2 * Real.pi * (r.val : ℝ) / 3)

/-- Phase-shifted `cos` input embedding `v_r(b) = cos(2π b/p - 2π r/3)`. -/
def genVC (p : ℕ) (r : Fin 3) (b : Fin p) : ℝ :=
  Real.cos (zpAngle p b - 2 * Real.pi * (r.val : ℝ) / 3)

/-- Cosine readout embedding `w_c = (1/3) cos(2π c/p)`. -/
def genWC (p : ℕ) (c : Fin p) : ℝ := (1 / 3 : ℝ) * Real.cos (zpAngle p c)

/-- Phase-shifted `sin` input embedding `u'_r(a) = cos(2π a/p - π/4 + 2π r/3)`. -/
def genUS (p : ℕ) (r : Fin 3) (a : Fin p) : ℝ :=
  Real.cos (zpAngle p a - Real.pi / 4 + 2 * Real.pi * (r.val : ℝ) / 3)

/-- Phase-shifted `sin` input embedding `v'_r(b) = cos(2π b/p - π/4 - 2π r/3)`. -/
def genVS (p : ℕ) (r : Fin 3) (b : Fin p) : ℝ :=
  Real.cos (zpAngle p b - Real.pi / 4 - 2 * Real.pi * (r.val : ℝ) / 3)

/-- Sine readout embedding `w'_s = (1/3) sin(2π c/p)`. -/
def genWS (p : ℕ) (c : Fin p) : ℝ := (1 / 3 : ℝ) * Real.sin (zpAngle p c)

/-- Explicit 6-neuron single-frequency quadratic Fourier circuit on `ℤ_p`. -/
def fourierGen (p : ℕ) (a b c : Fin p) : ℝ :=
  ∑ r : Fin 3,
    (((genUC p r a + genVC p r b) ^ 2 - 1) * genWC p c +
     ((genUS p r a + genVS p r b) ^ 2 - 1) * genWS p c)

/-- Total parameter `ℓ₂` norm squared of the 6-neuron single-frequency Fourier circuit. -/
def fourierGenNormSq (p : ℕ) : ℝ :=
  ∑ r : Fin 3,
    ((∑ a : Fin p, genUC p r a ^ 2) + (∑ b : Fin p, genVC p r b ^ 2) + (∑ c : Fin p, genWC p c ^ 2) +
     (∑ a : Fin p, genUS p r a ^ 2) + (∑ b : Fin p, genVS p r b ^ 2) + (∑ c : Fin p, genWS p c ^ 2))

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  have : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
  rw [this, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]; ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  have : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
  rw [this, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]; ring

private lemma three_phase_cos_sum (α β : ℝ) :
    ∑ r : Fin 3, ((Real.cos (α + 2 * Real.pi * (r.val : ℝ) / 3) +
      Real.cos (β - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 - 1) = 3 * Real.cos (α + β) := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, zero_div, add_zero, sub_zero, mul_one]
  rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring]
  simp only [Real.cos_add, Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hca : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hcb : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  nlinarith [hsq3, hca, hcb,
    mul_self_nonneg (Real.cos α * Real.sin β - Real.sin α * Real.cos β)]

private lemma three_phase_sin_sum (α β : ℝ) :
    ∑ r : Fin 3, ((Real.cos (α - Real.pi / 4 + 2 * Real.pi * (r.val : ℝ) / 3) +
      Real.cos (β - Real.pi / 4 - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 - 1) = 3 * Real.sin (α + β) := by
  have h := three_phase_cos_sum (α - Real.pi / 4) (β - Real.pi / 4)
  rw [h]
  congr 1
  rw [show (α - Real.pi / 4) + (β - Real.pi / 4) = (α + β) - Real.pi / 2 by ring]
  exact Real.cos_sub_pi_div_two (α + β)

private lemma fourierGen_eq_cos (p : ℕ) (a b c : Fin p) :
    fourierGen p a b c = Real.cos (2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ)) := by
  unfold fourierGen
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  change (∑ r : Fin 3, ((Real.cos (zpAngle p a + 2 * Real.pi * (r.val : ℝ) / 3) +
      Real.cos (zpAngle p b - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 - 1)) * ((1 / 3 : ℝ) * Real.cos (zpAngle p c)) +
    (∑ r : Fin 3, ((Real.cos (zpAngle p a - Real.pi / 4 + 2 * Real.pi * (r.val : ℝ) / 3) +
      Real.cos (zpAngle p b - Real.pi / 4 - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 - 1)) *
      ((1 / 3 : ℝ) * Real.sin (zpAngle p c)) = _
  rw [three_phase_cos_sum, three_phase_sin_sum]
  have hsub : Real.cos (zpAngle p a + zpAngle p b) * Real.cos (zpAngle p c) +
      Real.sin (zpAngle p a + zpAngle p b) * Real.sin (zpAngle p c) =
      Real.cos ((zpAngle p a + zpAngle p b) - zpAngle p c) := (Real.cos_sub _ _).symm
  have harg : (zpAngle p a + zpAngle p b) - zpAngle p c =
      2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ) := by
    unfold zpAngle; ring
  calc 3 * Real.cos (zpAngle p a + zpAngle p b) * ((1 / 3 : ℝ) * Real.cos (zpAngle p c)) +
        3 * Real.sin (zpAngle p a + zpAngle p b) * ((1 / 3 : ℝ) * Real.sin (zpAngle p c))
      = Real.cos (zpAngle p a + zpAngle p b) * Real.cos (zpAngle p c) +
        Real.sin (zpAngle p a + zpAngle p b) * Real.sin (zpAngle p c) := by ring
    _ = Real.cos ((zpAngle p a + zpAngle p b) - zpAngle p c) := hsub
    _ = Real.cos (2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ)) := by rw [harg]

private lemma cos_mod_margin {p : ℕ} (hp : 3 ≤ p) (a b c : Fin p) :
    (c.val = (a.val + b.val) % p → fourierGen p a b c = 1) ∧
    (c.val ≠ (a.val + b.val) % p → fourierGen p a b c ≤ Real.cos (2 * Real.pi / (p : ℝ))) ∧
    Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lt : Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
    have h0 : 0 < 2 * Real.pi / (p : ℝ) := by positivity
    have hlt_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hp_pos]; nlinarith
    have hanti := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le) ⟨h0.le, hlt_pi⟩ h0
    simpa [Real.cos_zero] using hanti
  refine ⟨?_, ?_, hcos_lt⟩
  · intro heq
    rw [fourierGen_eq_cos]
    have hab : a.val + b.val < 2 * p := by omega
    by_cases hlt : a.val + b.val < p
    · have hc : c.val = a.val + b.val := by rw [heq, Nat.mod_eq_of_lt hlt]
      have harg : 2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ) = 0 := by
        rw [hc]; push_cast; ring
      rw [harg, Real.cos_zero]
    · have hc : c.val = a.val + b.val - p := by
        rw [heq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsub : (a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ) = (p : ℝ) := by
        have hc_r : (c.val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (p : ℝ) := by
          rw [hc, Nat.cast_sub (by omega), Nat.cast_add]
        linarith
      have harg : 2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ) = 2 * Real.pi := by
        rw [hsub]; field_simp [hp_pos.ne']
      rw [harg, Real.cos_two_pi]
  · intro hne
    rw [fourierGen_eq_cos]
    set d : ℕ := (a.val + b.val + p - c.val) % p
    have hd_lt : d < p := Nat.mod_lt _ (by omega)
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hdiv : p ∣ (a.val + b.val + p - c.val) := Nat.dvd_of_mod_eq_zero hd0
      have hmod_eq : (a.val + b.val) % p = c.val % p := by
        obtain ⟨q, hq⟩ := hdiv
        have h1 : a.val + b.val + p = p * q + c.val := by omega
        have := congrArg (· % p) h1
        simp [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at this
        simpa using this
      rw [Nat.mod_eq_of_lt c.isLt] at hmod_eq
      exact hne hmod_eq.symm
    have hcos_shift : Real.cos (2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ)) =
        Real.cos (2 * Real.pi * (d : ℝ) / (p : ℝ)) := by
      have hq_nat : (a.val + b.val + p - c.val) = p * ((a.val + b.val + p - c.val) / p) + d :=
        (Nat.div_add_mod _ _).symm
      set q : ℕ := (a.val + b.val + p - c.val) / p
      have hsub_nat : (a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ) =
          (d : ℝ) + ((q : ℝ) - 1) * (p : ℝ) := by
        have hcast : ((a.val + b.val + p - c.val : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) + (d : ℝ) := by
          exact_mod_cast hq_nat
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add] at hcast
        linarith
      have harg : 2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ) =
          2 * Real.pi * (d : ℝ) / (p : ℝ) + (((q : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hsub_nat]; push_cast; field_simp [hp_pos.ne']
      rw [harg]
      exact Real.cos_add_int_mul_two_pi _ ((q : ℤ) - 1)
    rw [hcos_shift]
    by_cases hhalf : 2 * d ≤ p
    · have hlo : 2 * Real.pi / (p : ℝ) ≤ 2 * Real.pi * (d : ℝ) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ hp_pos.le
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      have hhi : 2 * Real.pi * (d : ℝ) / (p : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hp_pos]
        have : 2 * (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hhalf
        nlinarith
      have h0 : 0 ≤ 2 * Real.pi / (p : ℝ) := by positivity
      have h1_le_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hp_pos]; nlinarith
      exact Real.strictAntiOn_cos.antitoneOn ⟨h0, h1_le_pi⟩ ⟨by linarith, hhi⟩ hlo
    · set d' : ℕ := p - d
      have hd'_pos : 1 ≤ d' := by omega
      have hd'_half : 2 * d' ≤ p := by omega
      have hflip : Real.cos (2 * Real.pi * (d : ℝ) / (p : ℝ)) =
          Real.cos (2 * Real.pi * (d' : ℝ) / (p : ℝ)) := by
        have hd'_cast : (d' : ℝ) = (p : ℝ) - (d : ℝ) := by
          rw [show d' = p - d from rfl, Nat.cast_sub hd_lt.le]
        have harg : 2 * Real.pi * (d : ℝ) / (p : ℝ) = 2 * Real.pi - 2 * Real.pi * (d' : ℝ) / (p : ℝ) := by
          rw [hd'_cast]; field_simp [hp_pos.ne']
        rw [harg, Real.cos_two_pi_sub]
      rw [hflip]
      have hlo : 2 * Real.pi / (p : ℝ) ≤ 2 * Real.pi * (d' : ℝ) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ hp_pos.le
        have : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_pos
        nlinarith
      have hhi : 2 * Real.pi * (d' : ℝ) / (p : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hp_pos]
        have : 2 * (d' : ℝ) ≤ (p : ℝ) := by exact_mod_cast hd'_half
        nlinarith
      have h0 : 0 ≤ 2 * Real.pi / (p : ℝ) := by positivity
      have h1_le_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hp_pos]; nlinarith
      exact Real.strictAntiOn_cos.antitoneOn ⟨h0, h1_le_pi⟩ ⟨by linarith, hhi⟩ hlo

/-- **Theorem 3 (Single-Frequency `ℤ_p` Fourier Circuit vs. Lookup-Table Memorizer Grokking Crossover)**:
For every `p ≥ 5`:
1. The explicit 6-neuron quadratic circuit satisfies `fourierGen p a b c = cos(2π(a+b-c)/p)` on all
   `p³` triples `(a, b, c)`.
2. Exact 100% classification accuracy on all `p²` pairs `(a, b)` with positive margin
   `1 - cos(2π/p) > 0`.
3. Linear-in-`p` parameter `ℓ₂` norm squared: **`fourierGenNormSq p ≤ 13 * p`**.
4. For ANY training subset `S ⊆ Fin p × Fin p` and ANY unit-margin lookup-table memorizer
   `mem : Fin p × Fin p → Fin p → ℝ` (`mem z c = 0` outside `S`, `mem (a, b) ((a+b)%p) ≥ 1` on `S`):
   - `memNormSq S mem ≥ |S|`,
   - `mem` fails strict classification on every unseen pair `z ∈ Sᶜ`,
   - if `|S| ≥ α p²` (`α > 0`) and `p > 13 / α`, then strictly
     **`fourierGenNormSq p ≤ 13 * p < α * p² ≤ memNormSq S mem`**! -/
theorem zp_grokking_fourier_vs_memorizer_norm_crossover (p : ℕ) (hp : 5 ≤ p) :
    (∀ a b c : Fin p,
      fourierGen p a b c =
        Real.cos (2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ))) ∧
    (0 < 1 - Real.cos (2 * Real.pi / (p : ℝ)) ∧
     ∀ a b c : Fin p,
       (c.val = (a.val + b.val) % p → fourierGen p a b c = 1) ∧
       (c.val ≠ (a.val + b.val) % p →
         fourierGen p a b c ≤ Real.cos (2 * Real.pi / (p : ℝ)) ∧
         1 - Real.cos (2 * Real.pi / (p : ℝ)) ≤
           fourierGen p a b ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩ - fourierGen p a b c)) ∧
    fourierGenNormSq p ≤ 13 * (p : ℝ) ∧
    (∀ (S : Finset (Fin p × Fin p)) (mem : Fin p × Fin p → Fin p → ℝ),
      (∀ z ∉ S, ∀ c : Fin p, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) →
      (S.card : ℝ) ≤ ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2 ∧
      (∀ z ∉ S, ∀ c : Fin p, mem z c = mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ α : ℝ, 0 < α → α * (p : ℝ) ^ 2 ≤ (S.card : ℝ) → 13 / α < (p : ℝ) →
        fourierGenNormSq p < ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2)) := by
  have hp3 : 3 ≤ p := by omega
  have hcos_bd : ∀ θ : ℝ, Real.cos θ ^ 2 ≤ 1 := fun θ => by
    have := abs_le.mp (Real.abs_cos_le_one θ); nlinarith
  have hsin_bd : ∀ θ : ℝ, Real.sin θ ^ 2 ≤ 1 := fun θ => by
    have := abs_le.mp (Real.abs_sin_le_one θ); nlinarith
  have hnorm_le : fourierGenNormSq p ≤ 13 * (p : ℝ) := by
    unfold fourierGenNormSq
    have hr : ∀ r : Fin 3,
        (∑ a : Fin p, genUC p r a ^ 2) + (∑ b : Fin p, genVC p r b ^ 2) +
        (∑ c : Fin p, genWC p c ^ 2) + (∑ a : Fin p, genUS p r a ^ 2) +
        (∑ b : Fin p, genVS p r b ^ 2) + (∑ c : Fin p, genWS p c ^ 2) ≤ (38 / 9 : ℝ) * (p : ℝ) := by
      intro r
      have h1 : ∑ a : Fin p, genUC p r a ^ 2 ≤ (p : ℝ) := by
        calc ∑ a : Fin p, genUC p r a ^ 2 ≤ ∑ _a : Fin p, (1 : ℝ) :=
              Finset.sum_le_sum fun a _ => hcos_bd _
          _ = (p : ℝ) := by simp
      have h2 : ∑ b : Fin p, genVC p r b ^ 2 ≤ (p : ℝ) := by
        calc ∑ b : Fin p, genVC p r b ^ 2 ≤ ∑ _b : Fin p, (1 : ℝ) :=
              Finset.sum_le_sum fun b _ => hcos_bd _
          _ = (p : ℝ) := by simp
      have h3 : ∑ c : Fin p, genWC p c ^ 2 ≤ (1 / 9 : ℝ) * (p : ℝ) := by
        calc ∑ c : Fin p, genWC p c ^ 2 ≤ ∑ _c : Fin p, (1 / 9 : ℝ) := by
              refine Finset.sum_le_sum fun c _ => ?_
              unfold genWC; nlinarith [hcos_bd (zpAngle p c)]
          _ = (1 / 9 : ℝ) * (p : ℝ) := by simp [mul_comm]
      have h4 : ∑ a : Fin p, genUS p r a ^ 2 ≤ (p : ℝ) := by
        calc ∑ a : Fin p, genUS p r a ^ 2 ≤ ∑ _a : Fin p, (1 : ℝ) :=
              Finset.sum_le_sum fun a _ => hcos_bd _
          _ = (p : ℝ) := by simp
      have h5 : ∑ b : Fin p, genVS p r b ^ 2 ≤ (p : ℝ) := by
        calc ∑ b : Fin p, genVS p r b ^ 2 ≤ ∑ _b : Fin p, (1 : ℝ) :=
              Finset.sum_le_sum fun b _ => hcos_bd _
          _ = (p : ℝ) := by simp
      have h6 : ∑ c : Fin p, genWS p c ^ 2 ≤ (1 / 9 : ℝ) * (p : ℝ) := by
        calc ∑ c : Fin p, genWS p c ^ 2 ≤ ∑ _c : Fin p, (1 / 9 : ℝ) := by
              refine Finset.sum_le_sum fun c _ => ?_
              unfold genWS; nlinarith [hsin_bd (zpAngle p c)]
          _ = (1 / 9 : ℝ) * (p : ℝ) := by simp [mul_comm]
      linarith
    calc ∑ r : Fin 3, ((∑ a : Fin p, genUC p r a ^ 2) + (∑ b : Fin p, genVC p r b ^ 2) +
            (∑ c : Fin p, genWC p c ^ 2) + (∑ a : Fin p, genUS p r a ^ 2) +
            (∑ b : Fin p, genVS p r b ^ 2) + (∑ c : Fin p, genWS p c ^ 2))
        ≤ ∑ _r : Fin 3, ((38 / 9 : ℝ) * (p : ℝ)) := Finset.sum_le_sum fun r _ => hr r
      _ = (38 / 3 : ℝ) * (p : ℝ) := by simp; ring
      _ ≤ 13 * (p : ℝ) := by
          have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          linarith
  refine ⟨fourierGen_eq_cos p, ?_, hnorm_le, ?_⟩
  · have hlt := (cos_mod_margin hp3 ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩).2.2
    refine ⟨by linarith, fun a b c => ?_⟩
    have hm := cos_mod_margin hp3 a b c
    have htgt := (cos_mod_margin hp3 a b ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩).1 rfl
    refine ⟨hm.1, fun hne => ?_⟩
    have hle := hm.2.1 hne
    exact ⟨hle, by linarith⟩
  · intro S mem hzero hmem1
    have hmem_ge : (S.card : ℝ) ≤ ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2 := by
      calc (S.card : ℝ) = ∑ _z ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ z ∈ S, ∑ c : Fin p, (mem z c) ^ 2 := by
            refine Finset.sum_le_sum fun z hz => ?_
            set t : Fin p := ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩
            have ht1 : (1 : ℝ) ≤ (mem z t) ^ 2 := by nlinarith [hmem1 z hz]
            exact le_trans ht1 (Finset.single_le_sum (fun c _ => sq_nonneg (mem z c)) (Finset.mem_univ t))
        _ ≤ ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun z => Finset.sum_nonneg fun c _ => sq_nonneg _
    refine ⟨hmem_ge, fun z hz c => by rw [hzero z hz c, hzero z hz _], ?_⟩
    intro α hα hcard hpgt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have h13_lt : 13 < α * (p : ℝ) := by
      have := (div_lt_iff₀ hα).mp hpgt
      linarith
    have h13p_lt : 13 * (p : ℝ) < α * (p : ℝ) ^ 2 := by nlinarith
    linarith

/-! ### Section 4: Concrete Witnesses (`D42`) -/

/-- **Theorem 4 (Concrete `D42` Witnesses)**:
1. `TV¹` Representer on `[0, 1, 2, 3] → [0, 1, 0, 2]` (`TV¹ = 6`): EVERY width-`m` ReLU net fitting
   the 4 points has `(1/2) ∑ (a_k² + w_k²) ≥ 6`, while an explicit 2-neuron balanced net attains `6`.
2. 2-neuron coupled positive-cone ReLU Noether conservation & strict loss dissipation witness
   (`a_0 = 1, W_0 = (1, 0), a_1 = 1, W_1 = (0, 1), c = (2, 1)`).
3. `p = 5` single-frequency Fourier circuit: `fourierGen 5 2 4 1 = 1 > cos(2π/5) ≥ fourierGen 5 2 4 3`.
4. `p = 29, α = 1/2` Grokking norm crossover: `fourierGenNormSq 29 ≤ 377 < 420.5 ≤ memNormSq S mem`
   for any training set `S` of size `|S| ≥ 421`. -/
theorem relu_tv1_noether_grokking_d42_witness :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let y : Fin 4 → ℝ := ![0, 1, 0, 2]
    let cP : Fin 2 → ℝ := ![2, 1]
    let aP : Fin 2 → ℝ → ℝ := ![fun τ => 1 + τ / 4, fun _ => 1]
    let WP : Fin 2 → Fin 2 → ℝ → ℝ :=
      ![![fun τ => 1 + τ / 4, fun _ => 0], ![fun τ => τ / 4, fun _ => 1]]
    (discreteTV1 x y = 6 ∧
     (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) →
       (6 : ℝ) ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2)) ∧
     (∃ (a w b : Fin 2 → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) ∧
       (1 / 2 : ℝ) * ∑ j : Fin 2, (a j ^ 2 + w j ^ 2) = 6)) ∧
    ((∀ j : Fin 2, HasDerivAt (fun τ => aP j τ ^ 2 - ∑ i : Fin 2, WP j i τ ^ 2) 0 0) ∧
     HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin 2, (cP i - ∑ j : Fin 2, aP j τ * WP j i τ) ^ 2)
       (-3 / 4 : ℝ) 0) ∧
    (fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ = 1 ∧
     fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ ≤ Real.cos (2 * Real.pi / 5) ∧
     Real.cos (2 * Real.pi / 5) < 1) ∧
    (∀ (S : Finset (Fin 29 × Fin 29)) (mem : Fin 29 × Fin 29 → Fin 29 → ℝ),
      (∀ z ∉ S, ∀ c : Fin 29, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % 29, Nat.mod_lt _ (by norm_num)⟩) →
      421 ≤ S.card →
      fourierGenNormSq 29 < ∑ z : Fin 29 × Fin 29, ∑ c : Fin 29, (mem z c) ^ 2) := by
  let x : Fin 4 → ℝ := ![0, 1, 2, 3]
  let y : Fin 4 → ℝ := ![0, 1, 0, 2]
  let cP : Fin 2 → ℝ := ![2, 1]
  let aP : Fin 2 → ℝ → ℝ := ![fun τ => 1 + τ / 4, fun _ => 1]
  let WP : Fin 2 → Fin 2 → ℝ → ℝ :=
    ![![fun τ => 1 + τ / 4, fun _ => 0], ![fun τ => τ / 4, fun _ => 1]]
  have hx : ∀ i : Fin 3, x i.castSucc < x i.succ := by
    intro i; fin_cases i <;> norm_num [x]
  have htv : discreteTV1 x y = 6 := by
    unfold discreteTV1 secSlope
    rw [show (3 - 1 : ℕ) = 2 from rfl, Fin.sum_univ_two]
    norm_num [x, y]
  have hrep := relu_tv1_exact_representer_theorem (N := 3) (by norm_num) x y hx
  have hnoeth := relu_homogeneous_noether_and_positive_cone_flow.2.2 (m := 2) (d := 2) (by norm_num)
    cP aP WP 0
    (by
      intro j
      fin_cases j
      · have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).div_const 4)
        convert h using 1
        simp [Fin.sum_univ_two, cP, aP, WP]; norm_num
      · have h := hasDerivAt_const (0 : ℝ) (1 : ℝ)
        convert h using 1
        simp [Fin.sum_univ_two, cP, aP, WP])
    (by
      intro j i
      fin_cases j <;> fin_cases i
      · have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).div_const 4)
        convert h using 1
        simp [Fin.sum_univ_two, cP, aP, WP]; norm_num
      · convert hasDerivAt_const (0 : ℝ) (0 : ℝ) using 1
        simp [Fin.sum_univ_two, cP, aP, WP]
      · have h := (hasDerivAt_id (0 : ℝ)).div_const 4
        convert h using 1
        simp [Fin.sum_univ_two, cP, aP, WP]; norm_num
      · convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1
        simp [Fin.sum_univ_two, cP, aP, WP])
  have hg5 := zp_grokking_fourier_vs_memorizer_norm_crossover 5 (by norm_num)
  have hg29 := zp_grokking_fourier_vs_memorizer_norm_crossover 29 (by norm_num)
  refine ⟨⟨htv, ?_, ?_⟩, ⟨hnoeth.1, ?_⟩, ?_, ?_⟩
  · intro m a w b c d hfit
    have h := hrep.1 m a w b c d hfit
    linarith [h.1, h.2.1, htv]
  · obtain ⟨a, w, b, c, d, hfit, _, _, hnorm⟩ := hrep.2
    exact ⟨a, w, b, c, d, hfit, by linarith [hnorm, htv]⟩
  · convert hnoeth.2.1 using 1
    simp [Fin.sum_univ_two, cP, aP, WP]; norm_num
  · have hpos := (hg5.2.1.2 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨1, by norm_num⟩).1 (by norm_num)
    have hneg := ((hg5.2.1.2 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩).2 (by norm_num)).1
    exact ⟨hpos, hneg, by linarith [hg5.2.1.1]⟩
  · intro S mem hzero hmem1 hcard
    have hcard_r : (1 / 2 : ℝ) * (29 : ℝ) ^ 2 ≤ (S.card : ℝ) := by
      have : (421 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
      norm_num; linarith
    exact (hg29.2.2.2 S mem hzero hmem1).2.2 (1 / 2) (by norm_num) hcard_r (by norm_num)

end TheoryLab.NNSubRiemannian.D42
