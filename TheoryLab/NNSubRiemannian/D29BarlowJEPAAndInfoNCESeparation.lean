import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D24ContrastiveETFAndBYOL

/-!
# D41 (`D-8` | Level-2 Deepening toward `SOLID`: Self-Supervised, Contrastive & Predictive
# Representation Dynamics):
# Barlow Twins / VICReg Whitening & Cubic Anti-Collapse ODE,
# `MAE`/`JEPA` Masked-Prediction Spectral Optimality & EMA Tracking,
# and `InfoNCE` Temperature-Sharpness `K = 4` Square-vs-Tetrahedron Separation

Deepens the Level-2 Self-Supervised & Contrastive Dynamics frontier (`D-8`, extending `D36`):

1. **`barlow_vicreg_whitening_and_effective_rank`**:
   - **Barlow Twins cross-correlation objective**: `L_BT(λ, C) = ∑_i (1 - C_{ii})² + λ ∑_{i≠j} C_{ij}²`
     for `λ > 0` has `L_BT ≥ 0`, exact unique global minimizer `C = I`, and full rank `rank I = d`.
   - **VICReg variance-hinge collapse repulsion**: `V_γ(σ) = (1/d) ∑_i max(0, γ - σ_i)` with
     `σ_i(ε) = √(C_{ii} + ε)` (`γ > 0, ε ≥ 0`) vanishes iff `∀ i, σ_i ≥ γ` (in particular at
     `C = γ² I`, `ε = 0`, together with zero off-diagonal covariance); at `C = 0` (`ε < γ²`),
     `V_γ = γ - √ε > 0`, and for `ε > 0` the diagonal partial derivative is strictly negative
     `-1 / (2 d √(v + ε)) < 0` for `v < γ² - ε` (strict repulsion away from collapse), while
     vanishing when `v > γ² - ε`.
   - **Exact cubic auto-correlation singular-value ODE**: for any curve `s : ℝ → ℝ` solving
     `ṡ = -4 s (s² - 1)` (gradient flow of `L(s) = (1 - s²)²`):
     equilibria are `{0, 1, -1}`; `s(0) = 0` remains trapped at `0` for all `t ≥ 0`; for ANY
     `s(0) > 0`, `s(t)` never hits `0` and obeys the exact Bernoulli closed form
     `s(t)² = 1 / (1 + (s(0)⁻² - 1) exp(-8t))`, hence `s(t) > 0`, `s(t) → 1` as `t → ∞`,
     and `s` is strictly increasing whenever `0 < s(0) < 1` (unstable collapse equilibrium `0`).
   - **Roy–Vetterli entropy effective rank**: for any nonzero nonnegative spectrum `λ : Fin d → ℝ`
     (`0 < d`), `erank(λ) = exp(-∑ p_i log p_i)` satisfies `1 ≤ erank(λ) ≤ d`, with
     `erank(λ) = 1 ↔ ∃ i₀, p_{i₀} = 1` (rank-1 collapse) and
     `erank(λ) = d ↔ ∀ i j, λ_i = λ_j` (isotropic full rank).

2. **`mae_jepa_masked_prediction_and_ema_tracking`**:
   - **Linear masked-prediction normal equation & Pythagorean excess risk**: for arbitrary sample
     matrices `Y : Matrix (Fin m) (Fin N) ℝ`, `X : Matrix (Fin d) (Fin N) ℝ`, and any `W*`
     satisfying `(Y - W* X) Xᵀ = 0`, every `W` obeys
     `‖Y - W X‖_F² = ‖Y - W* X‖_F² + tr((W - W*) (X Xᵀ) (W - W*)ᵀ)`.
     When `Σ_X = X Xᵀ` is invertible, `W* = (Y Xᵀ) Σ_X⁻¹` solves the normal equation and is the
     unique global minimizer.
   - **Rank-`r` JEPA spectral-truncation optimality (Ky Fan / Eckart–Young)**: for any symmetric
     PSD covariance `Σ_Y : Matrix (Fin m) (Fin m) ℝ` and any `r ≤ m`, there exists a rank-`r`
     orthogonal projection `P_top` (onto a top-`r` eigenspace `T` of `Σ_Y`) such that EVERY
     orthogonal projection `P` (`Pᵀ = P, P² = P`) with `tr P ≤ r` satisfies
     `tr(P Σ_Y) ≤ tr(P_top Σ_Y) = ∑_{i ∈ T} σ_i` (equivalently residual
     `tr((I - P) Σ_Y) ≥ tr((I - P_top) Σ_Y)`). In particular, spectral truncation dominates every
     `r`-coordinate projection `diag(1_S)`. Also proves the ordered-eigenvalue form
     `∑_{i < r} λ_i` when `Σ_Y = U diag(λ) Uᵀ` with `Antitone λ`.
   - **Asymmetric EMA target-encoder geometric tracking**: in any real normed space `E`, for
     `W_t(k + 1) = τ • W_t(k) + (1 - τ) • W_o(k)` with `0 ≤ τ < 1`:
     exact identity `‖W_t(k) - w*‖ = τ^k ‖W_t(0) - w*‖` when `W_o ≡ w*`, and moving-encoder
     tracking bound `‖W_t(k) - W_o(k)‖ ≤ τ^k ‖W_t(0) - W_o(0)‖ + δ (1 - τ^k) / (1 - τ)` whenever
     `‖W_o(k + 1) - W_o(k)‖ ≤ δ`.

3. **`infonce_temperature_sharpness_and_square_vs_etf_separation`**:
   - For any `K ≥ 2` unit vectors `u : Fin K → E`, define normalized log-sum-exp uniformity
     `lseUniformity u τ = τ log (uniformity u τ / (K (K - 1)))`, hardest negative cosine `m_max`,
     and mean pairwise cosine `m_avg = (‖∑ u_i‖² - K) / (K (K - 1))`:
     - **`τ → 0⁺` hard-negative dominance**: `m_max - τ log(K(K-1)) ≤ lseUniformity u τ ≤ m_max`,
       hence `lseUniformity u τ → m_max` as `τ → 0⁺`.
     - **`τ → ∞` mean-cosine limit**: for all `τ ≥ 2`, `m_avg ≤ lseUniformity u τ ≤ m_avg + 2/τ`,
       hence `lseUniformity u τ → m_avg` as `τ → ∞`; moreover
       `m_avg = -1 / (K - 1) ↔ ∑_i u_i = 0` (every zero-mean configuration ties!).
   - **Exact `K = 4` square-vs-tetrahedron separation**:
     - `square4 = {±e₀, ±e₁} ⊂ ℝ²` (`finrank = 2 < 3`): unit, zero mean (`m_avg = -1/3`),
       `m_max = 0`, `uniformity square4 τ = 4 exp(-1/τ) + 8`,
       `infoNCE square4 square4 τ = 2 log(1 + exp(-1/τ))`.
     - `tetra4 ⊂ ℝ³` (regular Simplex ETF): unit, zero mean (`m_avg = -1/3`),
       `m_max = -1/3`, `uniformity tetra4 τ = 12 exp(-1/(3τ))`,
       `infoNCE tetra4 tetra4 τ = log(1 + 3 exp(-4/(3τ)))`.
     - Both share exact `τ → ∞` mean cosine `-1/3`, yet for ALL `τ > 0`:
       `12 exp(-1/(3τ)) < 4 exp(-1/τ) + 8` (exact factorization `4(a - 1)²(a + 2) > 0` with
       `a = exp(-1/(3τ))`) AND `infoNCE tetra4 tetra4 τ < infoNCE square4 square4 τ`, while
       `lseUniformity square4 → 0 > -1/3 ← lseUniformity tetra4` as `τ → 0⁺`!

4. **`ssl_barlow_jepa_infonce_d41_witness`**:
   - Concrete 2D Barlow Twins cubic ODE trajectory (`s₀ = 1/2`, `s(t) = 1/√(1 + 3 exp(-8t))`,
     strictly increasing, `→ 1`), `barlowLoss 1 I₂ = 0 < 1 = barlowLoss 1 diag(1, 0)`,
     `vicregVar 1 ![0, 0] = 1 > 0 = vicregVar 1 ![1, 1]`, and `erank ![1, 1] = 2 > 1 = erank ![1, 0]`.
   - Concrete 3-mode JEPA (`Σ_Y = diag(9, 4, 1), r = 2`): top-2 captures `13` vs bottom-2 `5`;
     plus non-diagonal `2×2` `[[5, 3], [3, 5]]` where rank-1 eigen-projection captures `8 > 5`.
   - Concrete EMA geometric tracking (`τ = 1/2, W_t 0 = 4, W_o ≡ 0 → W_t 3 = 1/2`).
   - Concrete `K = 4` square-vs-tetrahedron separation witness (all `τ > 0` and explicit `τ = 1`).
-/

namespace TheoryLab.NNSubRiemannian.D41

open BigOperators Filter Topology Matrix
open scoped RealInnerProductSpace
open TheoryLab.NNSubRiemannian.D36

/-! ### Part 1: Barlow Twins, VICReg Variance Hinge, Cubic ODE & Effective Rank -/

/-- Barlow Twins weighted cross-correlation loss `∑_i (1 - C_{ii})² + λ ∑_{i≠j} C_{ij}²`. -/
def barlowLoss {d : ℕ} (lam : ℝ) (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, (1 - C i i) ^ 2 +
    lam * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (C i j) ^ 2

/-- VICReg variance-hinge loss `(1 / d) ∑_i max(0, γ - σ_i)`. -/
noncomputable def vicregVar {d : ℕ} (γ : ℝ) (σ : Fin d → ℝ) : ℝ :=
  (1 / (d : ℝ)) * ∑ i : Fin d, max 0 (γ - σ i)

/-- VICReg off-diagonal covariance penalty `∑_{i≠j} C_{ij}²`. -/
def vicregCov {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (C i j) ^ 2

/-- Normalized eigenvalue probability vector `p_i = λ_i / ∑_j λ_j`. -/
noncomputable def specProb {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) : ℝ :=
  lam i / ∑ j : Fin d, lam j

/-- Shannon spectral entropy `H(p) = -∑_i p_i log p_i` (with Mathlib's `0 * log 0 = 0`). -/
noncomputable def specEntropy {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, specProb lam i * Real.log (specProb lam i)

/-- Roy–Vetterli entropy effective rank `erank(λ) = exp(H(p))`. -/
noncomputable def effectiveRank {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  Real.exp (specEntropy lam)

lemma barlow_cubic_ode_closed_form {s : ℝ → ℝ}
    (hs : ∀ t : ℝ, HasDerivAt s (-4 * s t * (s t ^ 2 - 1)) t) :
    (∀ r : ℝ, -4 * r * (r ^ 2 - 1) = 0 ↔ r = 0 ∨ r = 1 ∨ r = -1) ∧
    (s 0 = 0 → ∀ t : ℝ, 0 ≤ t → s t = 0) ∧
    (0 < s 0 →
      (∀ t : ℝ, 0 ≤ t → 0 < s t) ∧
      (∀ t : ℝ, 0 ≤ t → s t ^ 2 = 1 / (1 + (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t))) ∧
      Tendsto s atTop (𝓝 1) ∧
      (s 0 < 1 → StrictMonoOn s (Set.Ici 0))) := by
  have hu : ∀ t : ℝ, HasDerivAt (fun x => s x ^ 2) (8 * s t ^ 2 * (1 - s t ^ 2)) t := by
    intro t
    have h := (hs t).pow 2
    convert h using 1
    ring
  have hu_cont : Continuous (fun x => s x ^ 2) :=
    continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hs_cont : Continuous s :=
    continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  refine ⟨?_, ?_, ?_⟩
  -- (i) Equilibria
  · intro r
    constructor
    · intro h
      have hfac : r * (r - 1) * (r + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h01 | hm1
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> ring
  -- (ii) Collapse equilibrium s(0) = 0 stays trapped at 0 for t ≥ 0
  · intro h0 t ht
    let g : ℝ → ℝ := fun x => Real.exp (-8 * x) * s x ^ 2
    have hg : ∀ x : ℝ, HasDerivAt g (Real.exp (-8 * x) * (-8 * (s x ^ 2) ^ 2)) x := by
      intro x
      have he : HasDerivAt (fun y => Real.exp (-8 * y)) (-8 * Real.exp (-8 * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-8)).exp
      convert he.mul (hu x) using 1
      ring
    have hanti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt).continuousOn
        (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          rw [(hg x).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith [sq_nonneg (s x ^ 2)]))
    have hle : g t ≤ g 0 := hanti (Set.left_mem_Ici) ht ht
    have hsq_le : Real.exp (-8 * t) * s t ^ 2 ≤ 0 := by
      dsimp [g] at hle; rw [h0] at hle; simpa using hle
    have hsq_eq : s t ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_le (Real.exp_pos _)) (sq_nonneg _)
    nlinarith
  -- (iii) Positive initialization s(0) > 0: exact Bernoulli solution and attraction to 1
  · intro hpos
    have hu_pos : ∀ t : ℝ, 0 ≤ t → 0 < s t ^ 2 := by
      intro t ht
      obtain ⟨tm, _, htm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hu_cont.continuousOn
      set M : ℝ := s tm ^ 2
      have hM_nn : 0 ≤ M := sq_nonneg _
      let g : ℝ → ℝ := fun x => Real.exp (8 * M * x) * s x ^ 2
      have hg : ∀ x : ℝ, HasDerivAt g (Real.exp (8 * M * x) * (8 * s x ^ 2 * (M + 1 - s x ^ 2))) x := by
        intro x
        have he : HasDerivAt (fun y => Real.exp (8 * M * y)) (8 * M * Real.exp (8 * M * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul (8 * M)).exp
        convert he.mul (hu x) using 1
        ring
      have hmono : MonotoneOn g (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt).continuousOn
          (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg x).deriv]
            have hxIcc : x ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hx)
            have hleM : s x ^ 2 ≤ M := htm hxIcc
            exact mul_nonneg (Real.exp_pos _).le (by nlinarith [sq_nonneg (s x)]))
      have hge : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      have hg0_pos : 0 < g 0 := by dsimp [g]; simp [sq_pos_of_pos hpos]
      have hgt_pos : 0 < g t := lt_of_lt_of_le hg0_pos hge
      exact pos_of_mul_pos_right hgt_pos (Real.exp_pos _).le
    have hs_pos : ∀ t : ℝ, 0 ≤ t → 0 < s t := by
      intro t ht
      by_contra hle
      push_neg at hle
      have hneg : s t < 0 := lt_of_le_of_ne hle (fun hz => by have := hu_pos t ht; rw [hz] at this; norm_num at this)
      have h0mem : (0 : ℝ) ∈ Set.Icc (s t) (s 0) := ⟨hneg.le, hpos.le⟩
      obtain ⟨c, hc, hsc⟩ := intermediate_value_Icc' ht hs_cont.continuousOn h0mem
      have := hu_pos c hc.1
      rw [hsc] at this
      norm_num at this
    have hsq_form : ∀ t : ℝ, 0 ≤ t →
        s t ^ 2 = 1 / (1 + (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t)) := by
      let h : ℝ → ℝ := fun x => Real.exp (8 * x) * (1 / s x ^ 2 - 1)
      have hh : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt h 0 x := by
        intro x hx
        have hux_ne : s x ^ 2 ≠ 0 := (hu_pos x hx).ne'
        have he : HasDerivAt (fun y => Real.exp (8 * y)) (8 * Real.exp (8 * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul 8).exp
        have hinv : HasDerivAt (fun y => 1 / s y ^ 2 - 1)
            (-(8 * s x ^ 2 * (1 - s x ^ 2)) / (s x ^ 2) ^ 2) x := by
          convert ((hu x).inv hux_ne).sub_const 1 using 1
          funext y; simp [one_div]
        have hmul_d := he.mul hinv
        have hsx_ne : s x ≠ 0 := by intro h0; apply hux_ne; simp [h0]
        have hzero : 8 * Real.exp (8 * x) * (1 / s x ^ 2 - 1) +
            Real.exp (8 * x) * (-(8 * s x ^ 2 * (1 - s x ^ 2)) / (s x ^ 2) ^ 2) = 0 := by
          field_simp [hux_ne, hsx_ne]; ring
        rw [hzero] at hmul_d
        exact hmul_d
      have hconst : ∀ t : ℝ, 0 ≤ t → h t = h 0 := by
        intro t ht
        have hmono : MonotoneOn h (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hh x (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [(hh x (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hx))).deriv])
        have hanti : AntitoneOn h (Set.Ici 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hh x (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hx))).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [(hh x (Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using hx))).deriv])
        exact le_antisymm (hanti Set.left_mem_Ici ht ht) (hmono Set.left_mem_Ici ht ht)
      intro t ht
      have hht := hconst t ht
      dsimp [h] at hht
      simp only [mul_zero, Real.exp_zero, one_mul] at hht
      have hut_pos : 0 < s t ^ 2 := hu_pos t ht
      have hdenom_pos : 0 < 1 + (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t) := by
        have hmul : 1 / s t ^ 2 - 1 = (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t) := by
          have := congr_arg (fun z => Real.exp (-8 * t) * z) hht
          dsimp at this
          rw [← mul_assoc, ← Real.exp_add] at this
          simp only [show -8 * t + 8 * t = 0 by ring, Real.exp_zero, one_mul] at this
          linarith
        linarith [div_pos one_pos hut_pos]
      have hmul : 1 / s t ^ 2 = 1 + (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t) := by
        have := congr_arg (fun z => Real.exp (-8 * t) * z) hht
        dsimp at this
        rw [← mul_assoc, ← Real.exp_add] at this
        simp only [show -8 * t + 8 * t = 0 by ring, Real.exp_zero, one_mul] at this
        linarith
      rw [one_div, eq_comm]
      have hmul' : (s t ^ 2)⁻¹ = 1 + (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t) := by
        simpa [one_div] using hmul
      rw [← hmul', inv_inv]
    have htend_sq : Tendsto (fun t => s t ^ 2) atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun t : ℝ => Real.exp (-8 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-8 : ℝ) < 0))
      have hden : Tendsto (fun t : ℝ => 1 + ((s 0 ^ 2)⁻¹ - 1) * Real.exp (-8 * t)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hexp0.const_mul ((s 0 ^ 2)⁻¹ - 1))
      have hrhs : Tendsto (fun t : ℝ => (1 + ((s 0 ^ 2)⁻¹ - 1) * Real.exp (-8 * t))⁻¹) atTop (𝓝 1) := by
        simpa using hden.inv₀ one_ne_zero
      exact hrhs.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simpa [one_div] using (hsq_form t ht).symm)
    have htend : Tendsto s atTop (𝓝 1) := by
      have hsqrt : Tendsto (fun t => Real.sqrt (s t ^ 2)) atTop (𝓝 (Real.sqrt 1)) :=
        (Real.continuous_sqrt.tendsto 1).comp htend_sq
      rw [Real.sqrt_one] at hsqrt
      exact hsqrt.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact Real.sqrt_sq (hs_pos t ht).le)
    have hstrict : s 0 < 1 → StrictMonoOn s (Set.Ici 0) := by
      intro hlt1
      have hlt_all : ∀ t : ℝ, 0 ≤ t → s t ^ 2 < 1 := by
        intro t ht
        rw [hsq_form t ht]
        have hc_pos : 0 < 1 / s 0 ^ 2 - 1 := by
          have : s 0 ^ 2 < 1 := by nlinarith
          have hu0 : 0 < s 0 ^ 2 := sq_pos_of_pos hpos
          rw [sub_pos, lt_div_iff₀ hu0]
          linarith
        have hden_gt : 1 < 1 + (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t) := by
          linarith [mul_pos hc_pos (Real.exp_pos (-8 * t))]
        rw [div_lt_one (by linarith)]
        exact hden_gt
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hs_cont.continuousOn fun t ht => ?_
      have ht0 : 0 ≤ t := Set.Ioi_subset_Ici_self (by simpa [interior_Ici] using ht)
      rw [(hs t).deriv]
      have := hlt_all t ht0
      have := hs_pos t ht0
      nlinarith
    exact ⟨hs_pos, hsq_form, htend, hstrict⟩

/-- Theorem 1 (`D41`): Barlow Twins unique whitening minimizer & full rank, VICReg variance-hinge
collapse repulsion vs. vanishing at `γ² I`, cubic singular-value ODE exact solution & attraction,
and Roy–Vetterli entropy effective-rank bounds with exact equality characterizations. -/
theorem barlow_vicreg_whitening_and_effective_rank :
    (∀ (d : ℕ) {lam : ℝ}, 0 < lam → ∀ C : Matrix (Fin d) (Fin d) ℝ,
      0 ≤ barlowLoss lam C ∧
      (barlowLoss lam C = 0 ↔ C = 1) ∧
      (1 : Matrix (Fin d) (Fin d) ℝ).rank = d) ∧
    (∀ {d : ℕ}, 0 < d → ∀ {γ ε : ℝ}, 0 < γ → 0 ≤ ε →
      (∀ σ : Fin d → ℝ, 0 ≤ vicregVar γ σ ∧ (vicregVar γ σ = 0 ↔ ∀ i, γ ≤ σ i)) ∧
      vicregVar (d := d) γ (fun _ => Real.sqrt (γ ^ 2)) = 0 ∧
      vicregCov (γ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) = 0 ∧
      (ε < γ ^ 2 → 0 < vicregVar (d := d) γ (fun _ => Real.sqrt ε)) ∧
      (0 < ε →
        (∀ v : ℝ, 0 ≤ v → v < γ ^ 2 - ε →
          HasDerivAt (fun x => (1 / (d : ℝ)) * (γ - Real.sqrt (x + ε)))
            (-(1 / (2 * (d : ℝ) * Real.sqrt (v + ε)))) v ∧
          -(1 / (2 * (d : ℝ) * Real.sqrt (v + ε))) < 0))) ∧
    (∀ (s : ℝ → ℝ), (∀ t : ℝ, HasDerivAt s (-4 * s t * (s t ^ 2 - 1)) t) →
      (∀ r : ℝ, -4 * r * (r ^ 2 - 1) = 0 ↔ r = 0 ∨ r = 1 ∨ r = -1) ∧
      (s 0 = 0 → ∀ t : ℝ, 0 ≤ t → s t = 0) ∧
      (0 < s 0 →
        (∀ t : ℝ, 0 ≤ t → 0 < s t) ∧
        (∀ t : ℝ, 0 ≤ t → s t ^ 2 = 1 / (1 + (1 / s 0 ^ 2 - 1) * Real.exp (-8 * t))) ∧
        Tendsto s atTop (𝓝 1) ∧
        (s 0 < 1 → StrictMonoOn s (Set.Ici 0)))) ∧
    (∀ {d : ℕ}, 0 < d → ∀ lam : Fin d → ℝ, (∀ i, 0 ≤ lam i) → 0 < ∑ i, lam i →
      1 ≤ effectiveRank lam ∧
      effectiveRank lam ≤ d ∧
      (effectiveRank lam = 1 ↔ ∃ i₀ : Fin d, specProb lam i₀ = 1) ∧
      (effectiveRank lam = d ↔ ∀ i j : Fin d, lam i = lam j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (a) Barlow Twins loss & full rank
  · intro d lam hlam C
    have hdiag_nn : 0 ≤ ∑ i : Fin d, (1 - C i i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hoff_nn : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (C i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hnn : 0 ≤ barlowLoss lam C := by
      unfold barlowLoss; nlinarith
    have hiff : barlowLoss lam C = 0 ↔ C = 1 := by
      constructor
      · intro h0
        unfold barlowLoss at h0
        have hd0 : ∑ i : Fin d, (1 - C i i) ^ 2 = 0 := by nlinarith
        have ho0 : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (C i j) ^ 2 = 0 := by nlinarith
        ext i j
        by_cases hij : i = j
        · subst hij
          have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (1 - C k k))).mp hd0 i (Finset.mem_univ i)
          simp only [Matrix.one_apply_eq]
          nlinarith
        · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
            Finset.sum_nonneg fun l _ => sq_nonneg (C k l))).mp ho0 i (Finset.mem_univ i)
          have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (C i l))).mp hi j
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
          simp only [Matrix.one_apply_ne hij]
          nlinarith
      · rintro rfl
        unfold barlowLoss
        have h1 : ∑ i : Fin d, (1 - (1 : Matrix (Fin d) (Fin d) ℝ) i i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by simp
        have h2 : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            ((1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
            have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [Matrix.one_apply_ne hne]
        rw [h1, h2]; ring
    have hrank : (1 : Matrix (Fin d) (Fin d) ℝ).rank = d := by
      unfold Matrix.rank
      rw [show (1 : Matrix (Fin d) (Fin d) ℝ).mulVecLin = LinearMap.id by
        ext v i; simp,
        LinearMap.range_id, finrank_top, Module.finrank_fin_fun]
    exact ⟨hnn, hiff, hrank⟩
  -- (b) VICReg variance hinge repulsion vs vanishing
  · intro d hd γ ε hγ hε
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro σ
      have hnn : 0 ≤ vicregVar γ σ := by
        unfold vicregVar
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => le_max_left _ _)
      have hiff : vicregVar γ σ = 0 ↔ ∀ i, γ ≤ σ i := by
        unfold vicregVar
        rw [mul_eq_zero, or_iff_right (one_div_pos.mpr hd_pos).ne',
          Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left _ _)]
        constructor
        · intro h i
          have hi := h i (Finset.mem_univ i)
          have hle : γ - σ i ≤ 0 := le_trans (le_max_right _ _) hi.le
          linarith
        · intro h i _
          exact max_eq_left (by linarith [h i])
      exact ⟨hnn, hiff⟩
    · unfold vicregVar
      rw [Real.sqrt_sq hγ.le]
      simp
    · unfold vicregCov
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [Matrix.one_apply_ne hne]
    · intro hlt
      unfold vicregVar
      have hsq : Real.sqrt ε < γ := by
        rw [Real.sqrt_lt' hγ]; exact hlt
      have hterm : max 0 (γ - Real.sqrt ε) = γ - Real.sqrt ε := max_eq_right (by linarith)
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have : (1 / (d : ℝ)) * ((d : ℝ) * (γ - Real.sqrt ε)) = γ - Real.sqrt ε := by
        field_simp [hd_pos.ne']
      linarith
    · intro hε_pos v hv _hvlt
      have hvε_pos : 0 < v + ε := by linarith
      have hsq_pos : 0 < Real.sqrt (v + ε) := Real.sqrt_pos.mpr hvε_pos
      have hda : HasDerivAt (fun x => (1 / (d : ℝ)) * (γ - Real.sqrt (x + ε)))
          (-(1 / (2 * (d : ℝ) * Real.sqrt (v + ε)))) v := by
        have hadd : HasDerivAt (fun x => x + ε) 1 v := (hasDerivAt_id v).add_const ε
        have hsqrt : HasDerivAt (fun x => Real.sqrt (x + ε)) (1 / (2 * Real.sqrt (v + ε))) v := by
          simpa using hadd.sqrt hvε_pos.ne'
        have hsub : HasDerivAt (fun x => γ - Real.sqrt (x + ε)) (-(1 / (2 * Real.sqrt (v + ε)))) v := by
          simpa using hsqrt.const_sub γ
        convert hsub.const_mul (1 / (d : ℝ)) using 1
        field_simp [hd_pos.ne', hsq_pos.ne']
      refine ⟨hda, ?_⟩
      have hpos_den : 0 < 2 * (d : ℝ) * Real.sqrt (v + ε) := by positivity
      linarith [div_pos one_pos hpos_den]
  -- (c) Cubic singular-value ODE
  · intro s hs
    exact barlow_cubic_ode_closed_form hs
  -- (d) Roy–Vetterli entropy effective rank
  · intro d hd lam hlam hsum_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hp_nn : ∀ i : Fin d, 0 ≤ specProb lam i := fun i => div_nonneg (hlam i) hsum_pos.le
    have hp_sum : ∑ i : Fin d, specProb lam i = 1 := by
      unfold specProb; rw [← Finset.sum_div, div_self hsum_pos.ne']
    have hp_le1 : ∀ i : Fin d, specProb lam i ≤ 1 := fun i => by
      calc specProb lam i ≤ ∑ j : Fin d, specProb lam j :=
            Finset.single_le_sum (fun j _ => hp_nn j) (Finset.mem_univ i)
        _ = 1 := hp_sum
    have hterm_nn : ∀ i : Fin d, 0 ≤ -(specProb lam i * Real.log (specProb lam i)) := fun i => by
      by_cases h0 : specProb lam i = 0
      · simp [h0]
      · have hp_pos : 0 < specProb lam i := lt_of_le_of_ne (hp_nn i) (Ne.symm h0)
        have hlog_np : Real.log (specProb lam i) ≤ 0 := Real.log_nonpos hp_pos.le (hp_le1 i)
        nlinarith
    have hH_nn : 0 ≤ specEntropy lam := by
      unfold specEntropy; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun i _ => hterm_nn i
    have hlo : 1 ≤ effectiveRank lam := by
      unfold effectiveRank; exact Real.one_le_exp hH_nn
    -- Upper bound: H(p) - log d ≤ 0 with exact equality iff uniform
    let supp : Finset (Fin d) := Finset.univ.filter (fun i => 0 < specProb lam i)
    have hlog_diff_eq : specEntropy lam - Real.log (d : ℝ) =
        ∑ i ∈ supp, specProb lam i * Real.log (1 / ((d : ℝ) * specProb lam i)) := by
      have hsupp_sum : ∑ i ∈ supp, specProb lam i = 1 := by
        rw [← hp_sum]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hnp : specProb lam i ≤ 0 := by simpa [supp] using hi
        linarith [hp_nn i]
      have hH_supp : specEntropy lam = -∑ i ∈ supp, specProb lam i * Real.log (specProb lam i) := by
        unfold specEntropy
        congr 1
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have hnp : specProb lam i ≤ 0 := by simpa [supp] using hi
        have hz : specProb lam i = 0 := le_antisymm hnp (hp_nn i)
        simp [hz]
      rw [hH_supp]
      have hld : Real.log (d : ℝ) = ∑ i ∈ supp, specProb lam i * Real.log (d : ℝ) := by
        rw [← Finset.sum_mul, hsupp_sum, one_mul]
      rw [hld, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpi : 0 < specProb lam i := (Finset.mem_filter.mp hi).2
      rw [one_div, Real.log_inv, Real.log_mul hd_pos.ne' hpi.ne']
      ring
    have hterm_le : ∀ i ∈ supp,
        specProb lam i * Real.log (1 / ((d : ℝ) * specProb lam i)) ≤
        1 / (d : ℝ) - specProb lam i := by
      intro i hi
      have hpi : 0 < specProb lam i := (Finset.mem_filter.mp hi).2
      have harg_pos : 0 < 1 / ((d : ℝ) * specProb lam i) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
      calc specProb lam i * Real.log (1 / ((d : ℝ) * specProb lam i))
          ≤ specProb lam i * (1 / ((d : ℝ) * specProb lam i) - 1) := hmul
        _ = 1 / (d : ℝ) - specProb lam i := by field_simp [hd_pos.ne', hpi.ne']
    have hsupp_sum1 : ∑ i ∈ supp, specProb lam i = 1 := by
      rw [← hp_sum]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      exact le_antisymm (by simpa [supp] using hi) (hp_nn i)
    have hcard_le : (supp.card : ℝ) ≤ d := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ supp)
    have hH_le : specEntropy lam ≤ Real.log (d : ℝ) := by
      have hsum_le : specEntropy lam - Real.log (d : ℝ) ≤ (supp.card : ℝ) / (d : ℝ) - 1 := by
        rw [hlog_diff_eq]
        calc ∑ i ∈ supp, specProb lam i * Real.log (1 / ((d : ℝ) * specProb lam i))
            ≤ ∑ i ∈ supp, (1 / (d : ℝ) - specProb lam i) := Finset.sum_le_sum hterm_le
          _ = (supp.card : ℝ) / (d : ℝ) - 1 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsupp_sum1]
              ring
      have hfrac : (supp.card : ℝ) / (d : ℝ) - 1 ≤ 0 := by
        have := (div_le_one hd_pos).mpr hcard_le
        linarith
      linarith
    have hhi : effectiveRank lam ≤ d := by
      unfold effectiveRank
      calc Real.exp (specEntropy lam) ≤ Real.exp (Real.log (d : ℝ)) := Real.exp_le_exp.mpr hH_le
        _ = d := Real.exp_log hd_pos
    -- Equality erank = 1 ↔ ∃ i₀, p i₀ = 1
    have hiff_lo : effectiveRank lam = 1 ↔ ∃ i₀ : Fin d, specProb lam i₀ = 1 := by
      unfold effectiveRank
      rw [Real.exp_eq_one_iff]
      constructor
      · intro hH0
        unfold specEntropy at hH0
        have hsum0 : ∑ i : Fin d, -(specProb lam i * Real.log (specProb lam i)) = 0 := by
          rw [Finset.sum_neg_distrib]; linarith
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hsum0
        have h01 : ∀ i : Fin d, specProb lam i = 0 ∨ specProb lam i = 1 := by
          intro i
          have hi := hall0 i (Finset.mem_univ i)
          by_cases hz : specProb lam i = 0
          · exact Or.inl hz
          · right
            have hp_pos : 0 < specProb lam i := lt_of_le_of_ne (hp_nn i) (Ne.symm hz)
            have hlog0 : Real.log (specProb lam i) = 0 := by
              have : specProb lam i * Real.log (specProb lam i) = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left hz
            exact (Real.log_eq_zero.mp hlog0).resolve_left hp_pos.ne' |>.resolve_right (by linarith)
        by_contra hnone
        push_neg at hnone
        have hall_zero : ∀ i : Fin d, specProb lam i = 0 := fun i => (h01 i).resolve_right (hnone i)
        have : ∑ i : Fin d, specProb lam i = 0 := Finset.sum_eq_zero fun i _ => hall_zero i
        linarith
      · rintro ⟨i₀, hi₀⟩
        have hothers : ∀ j : Fin d, j ≠ i₀ → specProb lam j = 0 := by
          intro j hne
          have hpair : specProb lam i₀ + specProb lam j ≤ ∑ k : Fin d, specProb lam k := by
            have := Finset.add_le_sum (s := Finset.univ) (f := specProb lam)
              (fun k _ => hp_nn k) (Finset.mem_univ i₀) (Finset.mem_univ j) hne.symm
            exact this
          linarith [hp_nn j]
        unfold specEntropy
        rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hji : j = i₀
        · subst hji; simp [hi₀]
        · simp [hothers j hji]
    -- Equality erank = d ↔ ∀ i j, lam i = lam j
    have hiff_hi : effectiveRank lam = d ↔ ∀ i j : Fin d, lam i = lam j := by
      unfold effectiveRank
      have hexp_iff : Real.exp (specEntropy lam) = (d : ℝ) ↔ specEntropy lam = Real.log (d : ℝ) := by
        rw [← Real.exp_log hd_pos, Real.exp_eq_exp, Real.log_exp]
      rw [hexp_iff]
      constructor
      · intro heq
        have hdiff0 : ∑ i ∈ supp, specProb lam i * Real.log (1 / ((d : ℝ) * specProb lam i)) = 0 := by
          rw [← hlog_diff_eq, heq, sub_self]
        have hsum_rhs : ∑ i ∈ supp, (1 / (d : ℝ) - specProb lam i) = (supp.card : ℝ) / (d : ℝ) - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsupp_sum1]; ring
        have hfrac_le : (supp.card : ℝ) / (d : ℝ) - 1 ≤ 0 := by
          linarith [(div_le_one hd_pos).mpr hcard_le]
        have hsum_eq : ∑ i ∈ supp,
            ((1 / (d : ℝ) - specProb lam i) -
              specProb lam i * Real.log (1 / ((d : ℝ) * specProb lam i))) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_rhs, hdiff0, sub_zero]
          have hsum_ge : 0 ≤ ∑ i ∈ supp, (1 / (d : ℝ) - specProb lam i) := by
            linarith [Finset.sum_le_sum hterm_le]
          linarith
        have hcard_eq : supp.card = d := by
          have : (supp.card : ℝ) / (d : ℝ) - 1 = 0 := by
            have := Finset.sum_le_sum hterm_le
            linarith
          have : (supp.card : ℝ) = d := by field_simp [hd_pos.ne'] at this; linarith
          exact_mod_cast this
        have hsupp_univ : supp = Finset.univ :=
          Finset.eq_univ_of_card supp (by simpa [Fintype.card_fin] using hcard_eq)
        have hgap0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => by linarith [hterm_le i hi]).mp hsum_eq
        have hp_unif : ∀ i : Fin d, specProb lam i = 1 / (d : ℝ) := by
          intro i
          have hi : i ∈ supp := by rw [hsupp_univ]; exact Finset.mem_univ i
          have hpi : 0 < specProb lam i := (Finset.mem_filter.mp hi).2
          have hg0 := hgap0 i hi
          have hlog_eq : Real.log (1 / ((d : ℝ) * specProb lam i)) = 1 / ((d : ℝ) * specProb lam i) - 1 := by
            have h1 : specProb lam i * Real.log (1 / ((d : ℝ) * specProb lam i)) =
                specProb lam i * (1 / ((d : ℝ) * specProb lam i) - 1) := by
              have : 1 / (d : ℝ) - specProb lam i =
                  specProb lam i * (1 / ((d : ℝ) * specProb lam i) - 1) := by
                field_simp [hd_pos.ne', hpi.ne']
              linarith
            exact mul_left_cancel₀ hpi.ne' h1
          have hx_pos : 0 < 1 / ((d : ℝ) * specProb lam i) := by positivity
          have hx_eq : 1 / ((d : ℝ) * specProb lam i) = 1 := by
            by_contra hne
            have hlt : 1 / ((d : ℝ) * specProb lam i) < Real.exp (1 / ((d : ℝ) * specProb lam i) - 1) := by
              have := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
              linarith
            have hll := Real.log_lt_log hx_pos hlt
            rw [Real.log_exp] at hll
            linarith
          field_simp [hd_pos.ne', hpi.ne'] at hx_eq ⊢
          linarith
        intro i j
        have hi := hp_unif i; have hj := hp_unif j
        unfold specProb at hi hj
        have hdiv_eq : lam i / ∑ k : Fin d, lam k = lam j / ∑ k : Fin d, lam k := hi.trans hj.symm
        field_simp [hsum_pos.ne'] at hdiv_eq
        exact hdiv_eq
      · intro hconst
        have hsum_eq : ∑ j : Fin d, lam j = (d : ℝ) * lam ⟨0, hd⟩ := by
          have : ∀ j : Fin d, lam j = lam ⟨0, hd⟩ := fun j => hconst j ⟨0, hd⟩
          simp_rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hlam0_pos : 0 < lam ⟨0, hd⟩ := by nlinarith
        have hp_unif : ∀ i : Fin d, specProb lam i = 1 / (d : ℝ) := by
          intro i; unfold specProb
          rw [hconst i ⟨0, hd⟩, hsum_eq]
          field_simp [hd_pos.ne', hlam0_pos.ne']
        unfold specEntropy
        simp_rw [hp_unif, one_div, Real.log_inv, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hd_pos.ne']
    exact ⟨hlo, hhi, hiff_lo, hiff_hi⟩

/-! ### Part 2: `MAE`/`JEPA` Masked-Prediction Spectral Optimality & EMA Tracking -/

/-- Helper: for any orthogonal projection `Q` (`Qᵀ = Q`, `Q * Q = Q`), diagonal entries lie in
`[0, 1]`. -/
lemma orthProj_diag_mem_Icc {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : Qᵀ = Q) (hIdem : Q * Q = Q) (i : Fin m) :
    0 ≤ Q i i ∧ Q i i ≤ 1 := by
  have hdiag : Q i i = ∑ j : Fin m, Q i j ^ 2 := by
    have h := congr_fun (congr_fun hIdem.symm i) i
    simp only [Matrix.mul_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : Q j i = Q i j := by
      have := congr_fun (congr_fun hSymm i) j
      simpa [Matrix.transpose_apply] using this
    rw [hji]; ring
  have hnn : 0 ≤ Q i i := by rw [hdiag]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq_le : Q i i ^ 2 ≤ Q i i :=
    calc Q i i ^ 2 ≤ ∑ j : Fin m, Q i j ^ 2 :=
          Finset.single_le_sum (f := fun j => Q i j ^ 2)
            (fun j _ => sq_nonneg (Q i j)) (Finset.mem_univ i)
      _ = Q i i := hdiag.symm
  exact ⟨hnn, by nlinarith⟩

/-- Helper: existence of a top-`r` subset maximizing `σ` over `Fin m`. -/
lemma exists_top_finset {m : ℕ} (σ : Fin m → ℝ) :
    ∀ r : ℕ, r ≤ m →
      ∃ T : Finset (Fin m), T.card = r ∧ ∀ i ∈ T, ∀ j ∉ T, σ j ≤ σ i := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨∅, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    intro hkm
    obtain ⟨T, hcard, hdom⟩ := ih (Nat.le_of_succ_le hkm)
    have hrem_ne : (Finset.univ \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      rw [Finset.card_fin, hcard] at this
      omega
    obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image (Finset.univ \ T) σ hrem_ne
    have hx_nT : x ∉ T := (Finset.mem_sdiff.mp hx_mem).2
    refine ⟨insert x T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_nT, hcard]
    · intro i hi j hj
      have hj_nT : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
      have hj_rem : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_nT⟩
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · exact hx_max j hj_rem
      · exact hdom i hiT j hj_nT

/-- Helper: weighted sum over `q ∈ [0, 1]^m` with `∑ q ≤ r` is maximized by the top-`r` set `T`. -/
lemma kyfan_diag_bound {m r : ℕ} (σ q : Fin m → ℝ) (T : Finset (Fin m))
    (hσ_nn : ∀ i, 0 ≤ σ i) (hcard : T.card = r) (hdom : ∀ i ∈ T, ∀ j ∉ T, σ j ≤ σ i)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hqsum : ∑ i : Fin m, q i ≤ r) :
    ∑ i : Fin m, q i * σ i ≤ ∑ i ∈ T, σ i := by
  by_cases hT_empty : T = ∅
  · subst hT_empty
    have hr0 : r = 0 := by simpa using hcard.symm
    subst hr0
    simp only [Nat.cast_zero] at hqsum
    have hq_zero : ∀ i, q i = 0 := fun i =>
      le_antisymm (by
        have := Finset.single_le_sum (f := q) (fun j _ => hq0 j) (Finset.mem_univ i)
        linarith) (hq0 i)
    simp [hq_zero]
  · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
    obtain ⟨imin, himin_mem, himin_min⟩ := Finset.exists_min_image T σ hT_ne
    set c : ℝ := σ imin
    have hc_nn : 0 ≤ c := hσ_nn imin
    have hT_ge : ∀ i ∈ T, c ≤ σ i := fun i hi => himin_min i hi
    have hTc_le : ∀ j ∉ T, σ j ≤ c := fun j hj => hdom imin himin_mem j hj
    have hsplit_q : ∑ i : Fin m, q i * σ i =
        ∑ i ∈ T, q i * σ i + ∑ i ∈ Finset.univ \ T, q i * σ i := by
      have := (Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ)
        (f := fun i => q i * σ i) (Finset.subset_univ T)).symm
      linarith
    have hsplit_sum : ∑ i : Fin m, q i =
        ∑ i ∈ T, q i + ∑ i ∈ Finset.univ \ T, q i := by
      have := (Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ)
        (f := q) (Finset.subset_univ T)).symm
      linarith
    have h1 : ∑ i ∈ T, (1 - q i) * c ≤ ∑ i ∈ T, (1 - q i) * σ i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hT_ge i hi) (by linarith [hq1 i])
    have h2 : ∑ i ∈ Finset.univ \ T, q i * σ i ≤ ∑ i ∈ Finset.univ \ T, q i * c :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hTc_le i (Finset.mem_sdiff.mp hi).2) (hq0 i)
    have hsub : ∑ i ∈ T, (1 - q i) * c - ∑ i ∈ Finset.univ \ T, q i * c =
        c * ((r : ℝ) - ∑ i : Fin m, q i) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hcard, hsplit_sum]
      ring
    have hgap_nn : 0 ≤ ∑ i ∈ T, σ i - ∑ i : Fin m, q i * σ i := by
      have hrw : ∑ i ∈ T, σ i - ∑ i : Fin m, q i * σ i =
          ∑ i ∈ T, (1 - q i) * σ i - ∑ i ∈ Finset.univ \ T, q i * σ i := by
        rw [hsplit_q]
        have : ∑ i ∈ T, (1 - q i) * σ i = ∑ i ∈ T, σ i - ∑ i ∈ T, q i * σ i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      rw [hrw]
      have hcr : 0 ≤ c * ((r : ℝ) - ∑ i : Fin m, q i) := mul_nonneg hc_nn (by linarith)
      linarith
    linarith

/-- Theorem 2 (`D41`): Linear masked-prediction normal equation & Pythagorean excess risk,
arbitrary-dimension rank-`r` JEPA spectral-truncation optimality (Ky Fan / Eckart–Young) over ALL
orthogonal projections (including every coordinate projection), and asymmetric EMA target-encoder
geometric tracking in any real normed space. -/
theorem mae_jepa_masked_prediction_and_ema_tracking :
    -- (a) Normal equation, Pythagorean excess risk & invertibility uniqueness
    (∀ {m d N : ℕ} (Y : Matrix (Fin m) (Fin N) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
      (WStar : Matrix (Fin m) (Fin d) ℝ),
      (Y - WStar * X) * Xᵀ = 0 →
      (∀ W : Matrix (Fin m) (Fin d) ℝ,
        frobSq (Y - W * X) =
          frobSq (Y - WStar * X) + ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace ∧
        frobSq (Y - WStar * X) ≤ frobSq (Y - W * X)) ∧
      (IsUnit (X * Xᵀ).det →
        WStar = (Y * Xᵀ) * (X * Xᵀ)⁻¹ ∧
        ∀ W : Matrix (Fin m) (Fin d) ℝ,
          frobSq (Y - W * X) = frobSq (Y - WStar * X) ↔ W = WStar)) ∧
    -- (b) Rank-r JEPA spectral-truncation optimality over ALL orthogonal projections with tr P ≤ r
    (∀ {m r : ℕ} (SigmaY : Matrix (Fin m) (Fin m) ℝ),
      SigmaY.IsHermitian → (∀ x : Fin m → ℝ, 0 ≤ dotProduct x (SigmaY *ᵥ x)) → r ≤ m →
      ∃ (Ptop : Matrix (Fin m) (Fin m) ℝ) (T : Finset (Fin m)),
        Ptopᵀ = Ptop ∧ Ptop * Ptop = Ptop ∧ Ptop.trace = r ∧ T.card = r ∧
        (∀ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P → P * P = P → P.trace ≤ r →
          (P * SigmaY).trace ≤ (Ptop * SigmaY).trace ∧
          ((1 - Ptop) * SigmaY).trace ≤ ((1 - P) * SigmaY).trace) ∧
        (∀ S : Finset (Fin m), S.card ≤ r →
          ∑ i ∈ S, SigmaY i i ≤ (Ptop * SigmaY).trace)) ∧
    -- (c) Ordered-eigenvalue form when SigmaY = U diag(λ) Uᵀ with Antitone λ ≥ 0
    (∀ {m r : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → Antitone lam → (∀ i, 0 ≤ lam i) →
      ∀ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P → P * P = P → P.trace ≤ r →
        (P * (U * Matrix.diagonal lam * Uᵀ)).trace ≤
          ∑ i : Fin m, if i.val < r then lam i else 0) ∧
    -- (d) Asymmetric EMA target-encoder geometric tracking in any real normed space
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt Wo : ℕ → E) {τ : ℝ}, 0 ≤ τ → τ < 1 →
      (∀ k : ℕ, Wt (k + 1) = τ • Wt k + (1 - τ) • Wo k) →
      (∀ wStar : E, (∀ k : ℕ, Wo k = wStar) → ∀ k : ℕ,
        ‖Wt k - wStar‖ = τ ^ k * ‖Wt 0 - wStar‖) ∧
      (∀ δ : ℝ, 0 ≤ δ → (∀ k : ℕ, ‖Wo (k + 1) - Wo k‖ ≤ δ) → ∀ k : ℕ,
        ‖Wt k - Wo k‖ ≤ τ ^ k * ‖Wt 0 - Wo 0‖ + δ * (1 - τ ^ k) / (1 - τ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (a) Normal equation & Pythagorean excess risk
  · intro m d N Y X WStar hnorm
    have hpyth : ∀ W : Matrix (Fin m) (Fin d) ℝ,
        frobSq (Y - W * X) =
          frobSq (Y - WStar * X) + ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace := by
      intro W
      let R : Matrix (Fin m) (Fin N) ℝ := Y - WStar * X
      let D : Matrix (Fin m) (Fin d) ℝ := W - WStar
      have hsplit : Y - W * X = R - D * X := by
        dsimp [R, D]; rw [Matrix.sub_mul]; abel
      have hcross : frobInner R (D * X) = 0 := by
        rw [frobInner_eq_trace_mul_transpose]
        have hrw : R * (D * X)ᵀ = (R * Xᵀ) * Dᵀ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hrw, hnorm, Matrix.zero_mul, Matrix.trace_zero]
      have hsq_exp : frobSq (R - D * X) =
          frobSq R - 2 * frobInner R (D * X) + frobSq (D * X) := by
        unfold frobSq frobInner
        calc ∑ i : Fin m, ∑ j : Fin N, (R i j - (D * X) i j) ^ 2
            = ∑ i : Fin m, ∑ j : Fin N,
                (R i j ^ 2 - 2 * (R i j * (D * X) i j) + (D * X) i j ^ 2) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdx_tr : frobSq (D * X) = (D * (X * Xᵀ) * Dᵀ).trace := by
        have hself : frobSq (D * X) = frobInner (D * X) (D * X) := by
          unfold frobSq frobInner
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hself, frobInner_eq_trace_mul_transpose, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hsplit, hsq_exp, hcross, hdx_tr]
      ring
    refine ⟨fun W => ⟨hpyth W, ?_⟩, ?_⟩
    · rw [hpyth W]
      have hdx_nn : 0 ≤ ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace := by
        have hdx : ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace = frobSq ((W - WStar) * X) := by
          have hself : frobSq ((W - WStar) * X) = frobInner ((W - WStar) * X) ((W - WStar) * X) := by
            unfold frobSq frobInner
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hself, frobInner_eq_trace_mul_transpose, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        rw [hdx]
        unfold frobSq
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    · intro hunit
      have hW_eq : WStar = (Y * Xᵀ) * (X * Xᵀ)⁻¹ := by
        have hmul : WStar * (X * Xᵀ) = Y * Xᵀ := by
          rw [Matrix.sub_mul, Matrix.mul_assoc] at hnorm
          exact (sub_eq_zero.mp hnorm).symm
        calc WStar = WStar * ((X * Xᵀ) * (X * Xᵀ)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
          _ = (WStar * (X * Xᵀ)) * (X * Xᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = (Y * Xᵀ) * (X * Xᵀ)⁻¹ := by rw [hmul]
      refine ⟨hW_eq, fun W => ⟨?_, fun h => by rw [h]⟩⟩
      intro heq
      have htr0 : ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace = 0 := by
        linarith [hpyth W]
      have hfrob0 : frobSq ((W - WStar) * X) = 0 := by
        have hdx : ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace = frobSq ((W - WStar) * X) := by
          have hself : frobSq ((W - WStar) * X) = frobInner ((W - WStar) * X) ((W - WStar) * X) := by
            unfold frobSq frobInner
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hself, frobInner_eq_trace_mul_transpose, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        linarith
      have hWX0 : (W - WStar) * X = 0 := by
        ext i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          Finset.sum_nonneg fun l _ => sq_nonneg (((W - WStar) * X) k l))).mp hfrob0 i (Finset.mem_univ i)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
          sq_nonneg (((W - WStar) * X) i l))).mp hi j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hj
      have hWSigma0 : (W - WStar) * (X * Xᵀ) = 0 := by
        rw [← Matrix.mul_assoc, hWX0, Matrix.zero_mul]
      have hsub0 : W - WStar = 0 := by
        calc W - WStar = (W - WStar) * ((X * Xᵀ) * (X * Xᵀ)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
          _ = ((W - WStar) * (X * Xᵀ)) * (X * Xᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hWSigma0, Matrix.zero_mul]
      exact sub_eq_zero.mp hsub0
  -- (b) JEPA rank-r spectral-truncation optimality for arbitrary symmetric PSD SigmaY
  · intro m r SigmaY hHerm hPSD hr
    set U : Matrix (Fin m) (Fin m) ℝ := hHerm.eigenvectorUnitary.val
    set σ : Fin m → ℝ := hHerm.eigenvalues
    have hUtU : Uᵀ * U = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.prop
    have hUUt : U * Uᵀ = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.prop
    have hspec : SigmaY = U * Matrix.diagonal σ * Uᵀ := by
      have hs := hHerm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      change SigmaY = U * Matrix.diagonal (RCLike.ofReal ∘ σ) * Uᴴ at hs
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
    have hσ_nn : ∀ i : Fin m, 0 ≤ σ i := by
      intro i
      let ei : Fin m → ℝ := U *ᵥ Pi.single i 1
      have hSigma_ei : SigmaY *ᵥ ei = σ i • ei := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          show Uᵀ *ᵥ ei = Pi.single i 1 by
            dsimp [ei]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]]
        have hd : Matrix.diagonal σ *ᵥ (Pi.single i (1 : ℝ) : Fin m → ℝ) =
            σ i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
          funext j; by_cases hji : j = i <;> simp [Matrix.mulVec_diagonal, hji]
        rw [hd, Matrix.mulVec_smul]
      have hdot : dotProduct ei (SigmaY *ᵥ ei) = σ i := by
        rw [hSigma_ei, dotProduct_smul]
        have hei1 : dotProduct ei ei = 1 := by
          calc dotProduct (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single i 1)
              = dotProduct (Pi.single i (1 : ℝ)) (Uᵀ *ᵥ (U *ᵥ Pi.single i 1)) := by
                  symm; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            _ = dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1) := by
                  rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
            _ = 1 := by simp [dotProduct, Pi.single_apply]
        simp [hei1]
      rw [← hdot]
      exact hPSD ei
    obtain ⟨T, hcard, hdom⟩ := exists_top_finset σ r hr
    let indT : Fin m → ℝ := fun i => if i ∈ T then 1 else 0
    let Ptop : Matrix (Fin m) (Fin m) ℝ := U * Matrix.diagonal indT * Uᵀ
    have hPtop_symm : Ptopᵀ = Ptop := by
      dsimp [Ptop]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hPtop_idem : Ptop * Ptop = Ptop := by
      dsimp [Ptop]
      calc U * Matrix.diagonal indT * Uᵀ * (U * Matrix.diagonal indT * Uᵀ)
          = U * Matrix.diagonal indT * (Uᵀ * U) * Matrix.diagonal indT * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal indT * Matrix.diagonal indT) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal indT * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; by_cases hi : i ∈ T <;> simp [indT, hi]
              · simp [Matrix.diagonal_apply_ne _ hij]
    have hPtop_tr : Ptop.trace = r := by
      dsimp [Ptop]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
      simp [indT, hcard]
    have hPtop_val : (Ptop * SigmaY).trace = ∑ i ∈ T, σ i := by
      dsimp [Ptop]
      rw [hspec]
      calc (U * Matrix.diagonal indT * Uᵀ * (U * Matrix.diagonal σ * Uᵀ)).trace
          = (U * Matrix.diagonal indT * (Uᵀ * U) * Matrix.diagonal σ * Uᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (U * (Matrix.diagonal indT * Matrix.diagonal σ) * Uᵀ).trace := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᵀ * (U * (Matrix.diagonal indT * Matrix.diagonal σ))).trace := by
              rw [Matrix.trace_mul_comm]
        _ = ((Uᵀ * U) * (Matrix.diagonal indT * Matrix.diagonal σ)).trace := by
              rw [← Matrix.mul_assoc]
        _ = (Matrix.diagonal indT * Matrix.diagonal σ).trace := by
              rw [hUtU, Matrix.one_mul]
        _ = ∑ i ∈ T, σ i := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
              simp [indT]
    have hopt : ∀ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P → P * P = P → P.trace ≤ r →
        (P * SigmaY).trace ≤ (Ptop * SigmaY).trace ∧
        ((1 - Ptop) * SigmaY).trace ≤ ((1 - P) * SigmaY).trace := by
      intro P hPs hPi hPtr
      let Q : Matrix (Fin m) (Fin m) ℝ := Uᵀ * P * U
      have hQs : Qᵀ = Q := by
        dsimp [Q]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPs, Matrix.mul_assoc]
      have hQi : Q * Q = Q := by
        dsimp [Q]
        calc Uᵀ * P * U * (Uᵀ * P * U)
            = Uᵀ * P * (U * Uᵀ) * P * U := by simp only [Matrix.mul_assoc]
          _ = Uᵀ * (P * P) * U := by rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᵀ * P * U := by rw [hPi]
      have hQtr : ∑ i : Fin m, Q i i ≤ r := by
        have : Q.trace = P.trace := by
          dsimp [Q]
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
        change Q.trace ≤ r
        linarith
      have hQval : (P * SigmaY).trace = ∑ i : Fin m, Q i i * σ i := by
        rw [hspec]
        calc (P * (U * Matrix.diagonal σ * Uᵀ)).trace
            = ((P * (U * Matrix.diagonal σ)) * Uᵀ).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Uᵀ * (P * (U * Matrix.diagonal σ))).trace := by
                rw [Matrix.trace_mul_comm]
          _ = (Q * Matrix.diagonal σ).trace := by
                dsimp [Q]; simp only [Matrix.mul_assoc]
          _ = ∑ i : Fin m, Q i i * σ i := by
                rw [Matrix.trace]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [Matrix.diag_apply, Matrix.mul_diagonal]
      have hcap : (P * SigmaY).trace ≤ (Ptop * SigmaY).trace := by
        rw [hQval, hPtop_val]
        exact kyfan_diag_bound σ (fun i => Q i i) T hσ_nn hcard hdom
          (fun i => (orthProj_diag_mem_Icc hQs hQi i).1)
          (fun i => (orthProj_diag_mem_Icc hQs hQi i).2) hQtr
      have hres : ((1 - Ptop) * SigmaY).trace ≤ ((1 - P) * SigmaY).trace := by
        simp only [sub_mul, Matrix.one_mul, Matrix.trace_sub]
        linarith
      exact ⟨hcap, hres⟩
    have hcoord : ∀ S : Finset (Fin m), S.card ≤ r → ∑ i ∈ S, SigmaY i i ≤ (Ptop * SigmaY).trace := by
      intro S hScard
      let PS : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => if i ∈ S then (1 : ℝ) else 0)
      have hPS_s : PSᵀ = PS := Matrix.diagonal_transpose _
      have hPS_i : PS * PS = PS := by
        dsimp [PS]; rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        by_cases hi : i ∈ S <;> simp [hi]
      have hPS_tr : PS.trace ≤ r := by
        dsimp [PS]; rw [Matrix.trace_diagonal]
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast hScard
      have hPS_val : (PS * SigmaY).trace = ∑ i ∈ S, SigmaY i i := by
        rw [Matrix.trace]
        dsimp [PS]
        simp [Matrix.diag_apply, Matrix.diagonal_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [← hPS_val]
      exact (hopt PS hPS_s hPS_i hPS_tr).1
    exact ⟨Ptop, T, hPtop_symm, hPtop_idem, hPtop_tr, hcard, hopt, hcoord⟩
  -- (c) Ordered-eigenvalue form
  · intro m r U lam hUtU hUUt hanti hlam_nn P hPs hPi hPtr
    let Q : Matrix (Fin m) (Fin m) ℝ := Uᵀ * P * U
    have hQs : Qᵀ = Q := by
      dsimp [Q]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPs, Matrix.mul_assoc]
    have hQi : Q * Q = Q := by
      dsimp [Q]
      calc Uᵀ * P * U * (Uᵀ * P * U)
          = Uᵀ * P * (U * Uᵀ) * P * U := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (P * P) * U := by rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * P * U := by rw [hPi]
    have hQtr : ∑ i : Fin m, Q i i ≤ r := by
      have : Q.trace = P.trace := by
        dsimp [Q]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
      change Q.trace ≤ r; linarith
    have hQval : (P * (U * Matrix.diagonal lam * Uᵀ)).trace = ∑ i : Fin m, Q i i * lam i := by
      calc (P * (U * Matrix.diagonal lam * Uᵀ)).trace
          = ((P * (U * Matrix.diagonal lam)) * Uᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Uᵀ * (P * (U * Matrix.diagonal lam))).trace := by
              rw [Matrix.trace_mul_comm]
        _ = (Q * Matrix.diagonal lam).trace := by
              dsimp [Q]; simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin m, Q i i * lam i := by
              rw [Matrix.trace]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Matrix.diag_apply, Matrix.mul_diagonal]
    rw [hQval]
    let T : Finset (Fin m) := Finset.univ.filter (fun i => i.val < r)
    have hTr : ∑ i : Fin m, (if i.val < r then lam i else 0) = ∑ i ∈ T, lam i := by
      rw [Finset.sum_filter]
    rw [hTr]
    by_cases hrm : r ≤ m
    · have hcard : T.card = r := by
        have hbij : T.card = (Finset.range r).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ b _ hab; exact Fin.ext hab
          · intro k hk
            have hkr : k < r := Finset.mem_range.mp hk
            exact ⟨⟨k, lt_of_lt_of_le hkr hrm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hdom : ∀ i ∈ T, ∀ j ∉ T, lam j ≤ lam i := by
        intro i hi j hj
        have hir : i.val < r := (Finset.mem_filter.mp hi).2
        have hjr : r ≤ j.val := by simpa [T] using hj
        exact hanti (show i ≤ j from Nat.le_of_lt (lt_of_lt_of_le hir hjr))
      exact kyfan_diag_bound lam (fun i => Q i i) T hlam_nn hcard hdom
        (fun i => (orthProj_diag_mem_Icc hQs hQi i).1)
        (fun i => (orthProj_diag_mem_Icc hQs hQi i).2) hQtr
    · have hT_univ : T = Finset.univ := by
        ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [hT_univ]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (hlam_nn i) (orthProj_diag_mem_Icc hQs hQi i).2
  -- (d) Asymmetric EMA target-encoder geometric tracking
  · intro E _ _ Wt Wo τ hτ0 hτ1 hstep
    refine ⟨?_, ?_⟩
    · intro wStar hstat k
      have hdiff : Wt k - wStar = τ ^ k • (Wt 0 - wStar) := by
        induction k with
        | zero => simp
        | succ n ih =>
          rw [hstep n, hstat n]
          have hrw : τ • Wt n + (1 - τ) • wStar - wStar = τ • (Wt n - wStar) := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rw [hrw, ih, pow_succ', SemigroupAction.mul_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (pow_nonneg hτ0 k)]
    · intro δ _hδ hdrift k
      induction k with
      | zero => simp
      | succ n ih =>
        have htri : ‖Wt (n + 1) - Wo (n + 1)‖ ≤
            ‖Wt (n + 1) - Wo n‖ + ‖Wo n - Wo (n + 1)‖ := by
          have := norm_add_le (Wt (n + 1) - Wo n) (Wo n - Wo (n + 1))
          simpa [sub_add_sub_cancel] using this
        have hlag : ‖Wt (n + 1) - Wo n‖ = τ * ‖Wt n - Wo n‖ := by
          rw [hstep n]
          have hrw : τ • Wt n + (1 - τ) • Wo n - Wo n = τ • (Wt n - Wo n) := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rw [hrw, norm_smul, Real.norm_of_nonneg hτ0]
        have hdr : ‖Wo n - Wo (n + 1)‖ ≤ δ := by
          rw [norm_sub_rev]; exact hdrift n
        have h1τ_ne : (1 - τ) ≠ 0 := by linarith
        have hstep_alg : τ * (τ ^ n * ‖Wt 0 - Wo 0‖ + δ * (1 - τ ^ n) / (1 - τ)) + δ =
            τ ^ (n + 1) * ‖Wt 0 - Wo 0‖ + δ * (1 - τ ^ (n + 1)) / (1 - τ) := by
          rw [pow_succ']
          field_simp [h1τ_ne]
          ring
        calc ‖Wt (n + 1) - Wo (n + 1)‖
            ≤ τ * ‖Wt n - Wo n‖ + δ := by linarith
          _ ≤ τ * (τ ^ n * ‖Wt 0 - Wo 0‖ + δ * (1 - τ ^ n) / (1 - τ)) + δ := by
              nlinarith [mul_le_mul_of_nonneg_left ih hτ0]
          _ = τ ^ (n + 1) * ‖Wt 0 - Wo 0‖ + δ * (1 - τ ^ (n + 1)) / (1 - τ) := hstep_alg

/-! ### Part 3: `InfoNCE` Temperature Sharpness & `K = 4` Square-vs-Tetrahedron Separation -/

/-- Normalized log-sum-exp uniformity `τ log (U_τ(u) / (K (K - 1)))`. -/
noncomputable def lseUniformity {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin K → E) (τ : ℝ) : ℝ :=
  τ * Real.log (D36.uniformity u τ / ((K : ℝ) * ((K : ℝ) - 1)))

/-- Mean pairwise cosine similarity `1 / (K(K-1)) ∑_{i≠j} ⟪u_i, u_j⟫`. -/
noncomputable def meanPairCos {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin K → E) : ℝ :=
  (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫) / ((K : ℝ) * ((K : ℝ) - 1))

/-- The 4-point zero-mean square `{±e₀, ±e₁} ⊂ ℝ²` (`finrank = 2 < 4 - 1 = 3`). -/
noncomputable def square4 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 0]
  | 1 => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![-1, 0]
  | 2 => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, 1]
  | 3 => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, -1]

/-- The 4-point regular tetrahedron (Simplex ETF) in `ℝ³`. -/
noncomputable def tetra4 : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 1 => WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)]
  | 2 => WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3, -(1 / Real.sqrt 3)]
  | 3 => WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![-(1 / Real.sqrt 3), -(1 / Real.sqrt 3), 1 / Real.sqrt 3]

lemma inner_square4 (i j : Fin 4) :
    ⟪square4 i, square4 j⟫ =
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 => -1
      | _, _ => 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;> simp [square4, dotProduct, Fin.sum_univ_two]

lemma inner_tetra4 (i j : Fin 4) :
    ⟪tetra4 i, tetra4 j⟫ = if i = j then 1 else -(1 / 3 : ℝ) := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
    field_simp [h3_pos.ne']; linarith
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [tetra4, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [hsq]

lemma uniformity_square4 (τ : ℝ) :
    D36.uniformity square4 τ = 4 * Real.exp (-(1 / τ)) + 8 := by
  unfold D36.uniformity
  simp only [Fin.sum_univ_four]
  have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [h0, h1, h2, h3]
  simp [inner_square4, neg_div]
  ring

lemma uniformity_tetra4 (τ : ℝ) :
    D36.uniformity tetra4 τ = 12 * Real.exp (-(1 / (3 * τ))) := by
  unfold D36.uniformity
  have hterm : ∀ i j : Fin 4, j ∈ Finset.univ.erase i →
      Real.exp (⟪tetra4 i, tetra4 j⟫ / τ) = Real.exp (-(1 / (3 * τ))) := by
    intro i j hj
    rw [inner_tetra4, if_neg (Finset.ne_of_mem_erase hj).symm]
    congr 1; ring
  calc ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, Real.exp (⟪tetra4 i, tetra4 j⟫ / τ)
      = ∑ i : Fin 4, ∑ _j ∈ Finset.univ.erase i, Real.exp (-(1 / (3 * τ))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hterm i j hj
    _ = 12 * Real.exp (-(1 / (3 * τ))) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ _)]; ring

lemma infoNCE_square4 (τ : ℝ) :
    infoNCE square4 square4 τ = 2 * Real.log (1 + Real.exp (-(1 / τ))) := by
  unfold infoNCE
  have hterm : ∀ i : Fin 4,
      Real.exp (⟪square4 i, square4 i⟫ / τ) / ∑ j : Fin 4, Real.exp (⟪square4 j, square4 i⟫ / τ) =
      (1 + Real.exp (-(1 / τ)))⁻¹ ^ 2 := by
    intro i
    fin_cases i <;>
      simp only [Fin.sum_univ_four, inner_square4, neg_div, zero_div, Real.exp_zero]
    all_goals
      have hpos : 0 < Real.exp (1 / τ) := Real.exp_pos _
      have hneg : Real.exp (-(1 / τ)) = (Real.exp (1 / τ))⁻¹ := Real.exp_neg _
      have hpos1 : 0 < 1 + (Real.exp (1 / τ))⁻¹ := by positivity
      rw [hneg]
      field_simp [hpos.ne', hpos1.ne']
      ring
  simp_rw [hterm, Real.log_pow, Real.log_inv]
  simp

lemma infoNCE_tetra4 (τ : ℝ) :
    infoNCE tetra4 tetra4 τ = Real.log (1 + 3 * Real.exp (-(4 / (3 * τ)))) := by
  unfold infoNCE
  have hterm : ∀ i : Fin 4,
      Real.exp (⟪tetra4 i, tetra4 i⟫ / τ) / ∑ j : Fin 4, Real.exp (⟪tetra4 j, tetra4 i⟫ / τ) =
      (1 + 3 * Real.exp (-(4 / (3 * τ))))⁻¹ := by
    intro i
    have hsplit : ∑ j : Fin 4, Real.exp (⟪tetra4 j, tetra4 i⟫ / τ) =
        Real.exp (1 / τ) + 3 * Real.exp (-(1 / (3 * τ))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), inner_tetra4, if_pos rfl]
      congr 1
      calc ∑ j ∈ Finset.univ.erase i, Real.exp (⟪tetra4 j, tetra4 i⟫ / τ)
          = ∑ _j ∈ Finset.univ.erase i, Real.exp (-(1 / (3 * τ))) :=
            Finset.sum_congr rfl fun j hj => by
              rw [inner_tetra4, if_neg (Finset.ne_of_mem_erase hj)]; congr 1; ring
        _ = 3 * Real.exp (-(1 / (3 * τ))) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    rw [inner_tetra4, if_pos rfl, hsplit]
    have hexp_eq : Real.exp (-(1 / (3 * τ))) = Real.exp (1 / τ) * Real.exp (-(4 / (3 * τ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq, show Real.exp (1 / τ) + 3 * (Real.exp (1 / τ) * Real.exp (-(4 / (3 * τ)))) =
        Real.exp (1 / τ) * (1 + 3 * Real.exp (-(4 / (3 * τ)))) by ring]
    have hp : 0 < Real.exp (1 / τ) := Real.exp_pos _
    have hq : 0 < 1 + 3 * Real.exp (-(4 / (3 * τ))) := by positivity
    field_simp [hp.ne', hq.ne']
  simp_rw [hterm, Real.log_inv, neg_neg, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

lemma infonce_temp_limits_aux {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hK : 2 ≤ K) (u : Fin K → E) (hnorm : ∀ i, ‖u i‖ = 1) :
    ∃ mMax : ℝ,
      (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ ≤ mMax) ∧
      (∃ i₀ j₀ : Fin K, i₀ ≠ j₀ ∧ ⟪u i₀, u j₀⟫ = mMax) ∧
      (∀ τ : ℝ, 0 < τ →
        mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1)) ≤ lseUniformity u τ ∧
        lseUniformity u τ ≤ mMax) ∧
      Tendsto (lseUniformity u) (𝓝[>] 0) (𝓝 mMax) ∧
      (∀ τ : ℝ, 2 ≤ τ →
        meanPairCos u ≤ lseUniformity u τ ∧
        lseUniformity u τ ≤ meanPairCos u + 2 / τ) ∧
      Tendsto (lseUniformity u) atTop (𝓝 (meanPairCos u)) ∧
      meanPairCos u = (‖∑ i : Fin K, u i‖ ^ 2 - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 1)) ∧
      (meanPairCos u = -(1 / ((K : ℝ) - 1)) ↔ ∑ i : Fin K, u i = 0) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hM_pos : (0 : ℝ) < (K : ℝ) * ((K : ℝ) - 1) := mul_pos hK_pos hKm1_pos
  let pairs : Finset (Fin K × Fin K) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hpairs_card : (pairs.card : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
    have hc : pairs.card = ∑ i : Fin K, (Finset.univ.erase i).card := by
      rw [show pairs = Finset.univ.biUnion (fun i => (Finset.univ.erase i).map
          ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩) by
        ext ⟨i, j⟩; simp [pairs, ne_comm]]
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun i _ => Finset.card_map _
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hpi hpj
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hpi hpj
        obtain ⟨_, _, h1⟩ := hpi
        obtain ⟨_, _, h2⟩ := hpj
        exact hij (Prod.mk.inj (h1.trans h2.symm)).1
    have hsum : ∑ i : Fin K, (Finset.univ.erase i).card = K * (K - 1) := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
    rw [hc, hsum, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K)]; norm_num
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  have hsum_pairs : ∀ f : Fin K → Fin K → ℝ,
      ∑ p ∈ pairs, f p.1 p.2 = ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, f i j := by
    intro f
    rw [show pairs = Finset.univ.filter (fun p : Fin K × Fin K => p.1 ≠ p.2) from rfl,
      Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Finset.univ.filter (fun j : Fin K => i ≠ j)) = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [← Finset.sum_filter, this]
  obtain ⟨p0, hp0_mem, hp0_max⟩ :=
    Finset.exists_max_image pairs (fun p => ⟪u p.1, u p.2⟫) hpairs_ne
  set mMax : ℝ := ⟪u p0.1, u p0.2⟫
  have hle_max : ∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ ≤ mMax := fun i j hij =>
    hp0_max (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  have hex_max : ∃ i₀ j₀ : Fin K, i₀ ≠ j₀ ∧ ⟪u i₀, u j₀⟫ = mMax :=
    ⟨p0.1, p0.2, (Finset.mem_filter.mp hp0_mem).2, rfl⟩
  have hunif_pos : ∀ τ : ℝ, 0 < D36.uniformity u τ := by
    intro τ; unfold D36.uniformity; rw [← hsum_pairs]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) hpairs_ne
  -- τ → 0⁺ squeeze
  have hlo0 : ∀ τ : ℝ, 0 < τ →
      mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1)) ≤ lseUniformity u τ ∧
      lseUniformity u τ ≤ mMax := by
    intro τ hτ
    have hU_ge : Real.exp (mMax / τ) ≤ D36.uniformity u τ := by
      unfold D36.uniformity; rw [← hsum_pairs]
      exact Finset.single_le_sum (f := fun p => Real.exp (⟪u p.1, u p.2⟫ / τ))
        (fun _ _ => (Real.exp_pos _).le) hp0_mem
    have hU_le : D36.uniformity u τ ≤ ((K : ℝ) * ((K : ℝ) - 1)) * Real.exp (mMax / τ) := by
      unfold D36.uniformity; rw [← hsum_pairs]
      calc ∑ p ∈ pairs, Real.exp (⟪u p.1, u p.2⟫ / τ)
          ≤ ∑ _p ∈ pairs, Real.exp (mMax / τ) :=
            Finset.sum_le_sum fun p hp => Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (hp0_max p hp) hτ.le)
        _ = (pairs.card : ℝ) * Real.exp (mMax / τ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K : ℝ) * ((K : ℝ) - 1)) * Real.exp (mMax / τ) := by rw [hpairs_card]
    constructor
    · unfold lseUniformity
      have h1 := Real.log_le_log (div_pos (Real.exp_pos _) hM_pos)
        (div_le_div_of_nonneg_right hU_ge hM_pos.le)
      rw [Real.log_div (Real.exp_pos _).ne' hM_pos.ne', Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
      have : τ * (mMax / τ - Real.log ((K : ℝ) * ((K : ℝ) - 1))) =
          mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1)) := by field_simp [hτ.ne']
      linarith
    · unfold lseUniformity
      have hdiv : D36.uniformity u τ / ((K : ℝ) * ((K : ℝ) - 1)) ≤ Real.exp (mMax / τ) := by
        rw [div_le_iff₀ hM_pos]; linarith
      have h1 := Real.log_le_log (div_pos (hunif_pos τ) hM_pos) hdiv
      rw [Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
      have : τ * (mMax / τ) = mMax := by field_simp [hτ.ne']
      linarith
  have htend0 : Tendsto (lseUniformity u) (𝓝[>] 0) (𝓝 mMax) := by
    have hlower : Tendsto (fun τ : ℝ => mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1)))
        (𝓝[>] 0) (𝓝 mMax) := by
      have hc : Continuous (fun τ : ℝ => mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1))) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ hτ; exact (hlo0 τ hτ).1
    · filter_upwards [self_mem_nhdsWithin] with τ hτ; exact (hlo0 τ hτ).2
  -- τ → ∞ squeeze
  have hhi_inf : ∀ τ : ℝ, 2 ≤ τ →
      meanPairCos u ≤ lseUniformity u τ ∧
      lseUniformity u τ ≤ meanPairCos u + 2 / τ := by
    intro τ hτ2
    have hτ : 0 < τ := by linarith
    have hj := (exp_jensen_strict pairs hpairs_ne (fun p => ⟪u p.1, u p.2⟫ / τ)).1
    have havg_eq : (∑ p ∈ pairs, ⟪u p.1, u p.2⟫ / τ) / (pairs.card : ℝ) = meanPairCos u / τ := by
      rw [← Finset.sum_div, hpairs_card,
        show (∑ p ∈ pairs, ⟪u p.1, u p.2⟫) = ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫
          from hsum_pairs (fun i j => ⟪u i, u j⟫)]
      unfold meanPairCos; field_simp [hτ.ne', hM_pos.ne']
    rw [show (∑ x ∈ pairs, ⟪u x.1, u x.2⟫ / τ) / (pairs.card : ℝ) = meanPairCos u / τ from havg_eq,
      hpairs_card] at hj
    have hU_eq : ∑ p ∈ pairs, Real.exp (⟪u p.1, u p.2⟫ / τ) = D36.uniformity u τ := by
      unfold D36.uniformity; exact hsum_pairs (fun i j => Real.exp (⟪u i, u j⟫ / τ))
    rw [hU_eq] at hj
    have hlo_inf : meanPairCos u ≤ lseUniformity u τ := by
      unfold lseUniformity
      have hdiv : Real.exp (meanPairCos u / τ) ≤ D36.uniformity u τ / ((K : ℝ) * ((K : ℝ) - 1)) := by
        rw [le_div_iff₀ hM_pos]; linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hdiv
      rw [Real.log_exp] at hlog
      have := mul_le_mul_of_nonneg_left hlog hτ.le
      have : τ * (meanPairCos u / τ) = meanPairCos u := by field_simp [hτ.ne']
      linarith
    have hup_exp : ∀ x : ℝ, |x| ≤ 1 / 2 → Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
      intro x hx
      have hax := abs_le.mp hx
      have h1mx : 0 < 1 - x := by linarith
      have hle : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
        rw [le_div_iff₀ h1mx]
        have := mul_le_mul_of_nonneg_left hle (Real.exp_pos x).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
      have halg : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
        rw [div_le_iff₀ h1mx]
        nlinarith [sq_nonneg x]
      linarith
    have hU_up : D36.uniformity u τ ≤ ((K : ℝ) * ((K : ℝ) - 1)) * (1 + meanPairCos u / τ + 2 / τ ^ 2) := by
      unfold D36.uniformity; rw [← hsum_pairs]
      have hterm : ∀ p ∈ pairs,
          Real.exp (⟪u p.1, u p.2⟫ / τ) ≤ 1 + ⟪u p.1, u p.2⟫ / τ + 2 / τ ^ 2 := by
        intro p _
        have hcs : |⟪u p.1, u p.2⟫| ≤ 1 := by
          calc |⟪u p.1, u p.2⟫| ≤ ‖u p.1‖ * ‖u p.2‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hnorm p.1, hnorm p.2, one_mul]
        have habs : |⟪u p.1, u p.2⟫ / τ| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hτ, div_le_div_iff₀ hτ (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hsq : (⟪u p.1, u p.2⟫ / τ) ^ 2 ≤ 1 / τ ^ 2 := by
          rw [div_pow]
          have h1 : ⟪u p.1, u p.2⟫ ^ 2 ≤ 1 := by
            have := sq_le_sq.mpr (show |⟪u p.1, u p.2⟫| ≤ |1| by simpa using hcs)
            linarith
          exact div_le_div_of_nonneg_right h1 (sq_nonneg τ)
        have he := hup_exp (⟪u p.1, u p.2⟫ / τ) habs
        have h2sq : 2 * (1 / τ ^ 2) = 2 / τ ^ 2 := by ring
        linarith
      calc ∑ p ∈ pairs, Real.exp (⟪u p.1, u p.2⟫ / τ)
          ≤ ∑ p ∈ pairs, (1 + ⟪u p.1, u p.2⟫ / τ + 2 / τ ^ 2) := Finset.sum_le_sum hterm
        _ = (pairs.card : ℝ) * (1 + 2 / τ ^ 2) + (∑ p ∈ pairs, ⟪u p.1, u p.2⟫) / τ := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
            ring
        _ = ((K : ℝ) * ((K : ℝ) - 1)) * (1 + meanPairCos u / τ + 2 / τ ^ 2) := by
            rw [hpairs_card,
              show (∑ p ∈ pairs, ⟪u p.1, u p.2⟫) = ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫
                from hsum_pairs (fun i j => ⟪u i, u j⟫)]
            unfold meanPairCos; field_simp [hM_pos.ne', hτ.ne']; ring
    have hup_inf : lseUniformity u τ ≤ meanPairCos u + 2 / τ := by
      unfold lseUniformity
      have hdiv : D36.uniformity u τ / ((K : ℝ) * ((K : ℝ) - 1)) ≤ 1 + meanPairCos u / τ + 2 / τ ^ 2 := by
        rw [div_le_iff₀ hM_pos]; linarith
      have hlog1 : Real.log (D36.uniformity u τ / ((K : ℝ) * ((K : ℝ) - 1))) ≤
          (1 + meanPairCos u / τ + 2 / τ ^ 2) - 1 :=
        le_trans (Real.log_le_log (div_pos (hunif_pos τ) hM_pos) hdiv)
          (Real.log_le_sub_one_of_pos (lt_of_lt_of_le (div_pos (hunif_pos τ) hM_pos) hdiv))
      have hmul := mul_le_mul_of_nonneg_left hlog1 hτ.le
      have : τ * (meanPairCos u / τ + 2 / τ ^ 2) = meanPairCos u + 2 / τ := by
        field_simp [hτ.ne']
      linarith
    exact ⟨hlo_inf, hup_inf⟩
  have htend_inf : Tendsto (lseUniformity u) atTop (𝓝 (meanPairCos u)) := by
    have hupper : Tendsto (fun τ : ℝ => meanPairCos u + 2 / τ) atTop (𝓝 (meanPairCos u)) := by
      have h0 : Tendsto (fun τ : ℝ => 2 / τ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with τ hτ; exact (hhi_inf τ hτ).1
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with τ hτ; exact (hhi_inf τ hτ).2
  -- Mean cosine = (‖∑ u_i‖² - K) / (K(K-1))
  have hmean_eq : meanPairCos u = (‖∑ i : Fin K, u i‖ ^ 2 - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 1)) := by
    unfold meanPairCos
    congr 1
    have hnsq : ‖∑ i : Fin K, u i‖ ^ 2 = ∑ i : Fin K, ∑ j : Fin K, ⟪u i, u j⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
    have hsplit : ∑ i : Fin K, ∑ j : Fin K, ⟪u i, u j⟫ =
        (K : ℝ) + ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ := by
      have hrow : ∀ i : Fin K, ∑ j : Fin K, ⟪u i, u j⟫ =
          1 + ∑ j ∈ Finset.univ.erase i, ⟪u i, u j⟫ := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hnorm i]
        norm_num
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hzero_mean : meanPairCos u = -(1 / ((K : ℝ) - 1)) ↔ ∑ i : Fin K, u i = 0 := by
    rw [hmean_eq]
    constructor
    · intro h
      have h1 : ‖∑ i : Fin K, u i‖ ^ 2 - (K : ℝ) = -(K : ℝ) := by
        field_simp [hK_pos.ne', hKm1_pos.ne'] at h; linarith
      have hnsq0 : ‖∑ i : Fin K, u i‖ = 0 := by nlinarith [norm_nonneg (∑ i : Fin K, u i)]
      exact norm_eq_zero.mp hnsq0
    · intro h
      rw [h, norm_zero]
      field_simp [hK_pos.ne', hKm1_pos.ne']
      ring
  exact ⟨mMax, hle_max, hex_max, hlo0, htend0, hhi_inf, htend_inf, hmean_eq, hzero_mean⟩

/-- Theorem 3 (`D41`): `InfoNCE` temperature-sharpness limits (`τ → 0⁺` hard-negative dominance
vs. `τ → ∞` mean-cosine degeneracy at zero mean) and exact `K = 4` square-vs-tetrahedron
separation across ALL `τ > 0` in both `D36.uniformity` and `infoNCE`. -/
theorem infonce_temperature_sharpness_and_square_vs_etf_separation :
    (∀ {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      2 ≤ K → ∀ (u : Fin K → E), (∀ i, ‖u i‖ = 1) →
      ∃ mMax : ℝ,
        (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ ≤ mMax) ∧
        (∃ i₀ j₀ : Fin K, i₀ ≠ j₀ ∧ ⟪u i₀, u j₀⟫ = mMax) ∧
        (∀ τ : ℝ, 0 < τ →
          mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1)) ≤ lseUniformity u τ ∧
          lseUniformity u τ ≤ mMax) ∧
        Tendsto (lseUniformity u) (𝓝[>] 0) (𝓝 mMax) ∧
        (∀ τ : ℝ, 2 ≤ τ →
          meanPairCos u ≤ lseUniformity u τ ∧
          lseUniformity u τ ≤ meanPairCos u + 2 / τ) ∧
        Tendsto (lseUniformity u) atTop (𝓝 (meanPairCos u)) ∧
        meanPairCos u = (‖∑ i : Fin K, u i‖ ^ 2 - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 1)) ∧
        (meanPairCos u = -(1 / ((K : ℝ) - 1)) ↔ ∑ i : Fin K, u i = 0)) ∧
    -- Exact K = 4 square-vs-tetrahedron separation
    ((∀ i : Fin 4, ‖square4 i‖ = 1) ∧
      (∑ i : Fin 4, square4 i = 0) ∧
      meanPairCos square4 = -(1 / 3 : ℝ) ∧
      Tendsto (lseUniformity square4) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (lseUniformity square4) atTop (𝓝 (-(1 / 3 : ℝ))) ∧
      (∀ i : Fin 4, ‖tetra4 i‖ = 1) ∧
      (∑ i : Fin 4, tetra4 i = 0) ∧
      meanPairCos tetra4 = -(1 / 3 : ℝ) ∧
      Tendsto (lseUniformity tetra4) (𝓝[>] 0) (𝓝 (-(1 / 3 : ℝ))) ∧
      Tendsto (lseUniformity tetra4) atTop (𝓝 (-(1 / 3 : ℝ))) ∧
      (∀ τ : ℝ, 0 < τ →
        D36.uniformity square4 τ = 4 * Real.exp (-(1 / τ)) + 8 ∧
        D36.uniformity tetra4 τ = 12 * Real.exp (-(1 / (3 * τ))) ∧
        D36.uniformity tetra4 τ < D36.uniformity square4 τ ∧
        infoNCE tetra4 tetra4 τ < infoNCE square4 square4 τ)) := by
  refine ⟨fun hK u hnorm => infonce_temp_limits_aux hK u hnorm, ?_⟩
  -- K = 4 square-vs-tetrahedron separation
  have hsq_norm : ∀ i : Fin 4, ‖square4 i‖ = 1 := fun i => by
    have hsq : ‖square4 i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_square4]; fin_cases i <;> norm_num
    nlinarith [norm_nonneg (square4 i)]
  have hsq_sum0 : ∑ i : Fin 4, square4 i = 0 := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, square4]
  have hsq_g := infonce_temp_limits_aux (by norm_num : 2 ≤ 4) square4 hsq_norm
  obtain ⟨mSq, hmSq_le, ⟨iS, jS, hneS, hmSq_eq⟩, _, hmSq_t0, _, hmSq_tinf, _, hmSq_zm⟩ := hsq_g
  have hsq_mean : meanPairCos square4 = -(1 / 3 : ℝ) := by
    have := hmSq_zm.mpr hsq_sum0; norm_num at this; exact this
  have hmSq0 : mSq = 0 := by
    have hge : 0 ≤ mSq := by
      have := hmSq_le 0 2 (by decide); rw [inner_square4] at this; exact this
    have hle : mSq ≤ 0 := by
      rw [← hmSq_eq, inner_square4]; fin_cases iS <;> fin_cases jS <;> first | exact (hneS rfl).elim | norm_num
    linarith
  have hte_norm : ∀ i : Fin 4, ‖tetra4 i‖ = 1 := fun i => by
    have hsq : ‖tetra4 i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_tetra4, if_pos rfl]
    nlinarith [norm_nonneg (tetra4 i)]
  have hte_sum0 : ∑ i : Fin 4, tetra4 i = 0 := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, tetra4]
  have hte_g := infonce_temp_limits_aux (by norm_num : 2 ≤ 4) tetra4 hte_norm
  obtain ⟨mTe, _hmTe_le, ⟨iT, jT, hneT, hmTe_eq⟩, _, hmTe_t0, _, hmTe_tinf, _, hmTe_zm⟩ := hte_g
  have hte_mean : meanPairCos tetra4 = -(1 / 3 : ℝ) := by
    have := hmTe_zm.mpr hte_sum0; norm_num at this; exact this
  have hmTe : mTe = -(1 / 3 : ℝ) := by
    rw [← hmTe_eq, inner_tetra4, if_neg hneT]
  refine ⟨hsq_norm, hsq_sum0, hsq_mean, hmSq0 ▸ hmSq_t0, hsq_mean ▸ hmSq_tinf,
    hte_norm, hte_sum0, hte_mean, hmTe ▸ hmTe_t0, hte_mean ▸ hmTe_tinf, ?_⟩
  intro τ hτ
  rw [uniformity_square4, uniformity_tetra4, infoNCE_square4, infoNCE_tetra4]
  set a : ℝ := Real.exp (-(1 / (3 * τ)))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt1 : a < 1 := by
    dsimp [a]; exact Real.exp_lt_one_iff.mpr (by linarith [div_pos one_pos (by linarith : 0 < 3 * τ)])
  have ha3 : Real.exp (-(1 / τ)) = a ^ 3 := by
    dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hgap_poly : 12 * a < 4 * a ^ 3 + 8 := by
    have hfac : 4 * a ^ 3 + 8 - 12 * a = 4 * (a - 1) ^ 2 * (a + 2) := by ring
    nlinarith [sq_pos_of_neg (by linarith : a - 1 < 0)]
  have hunif_lt : 12 * a < 4 * Real.exp (-(1 / τ)) + 8 := by rw [ha3]; exact hgap_poly
  have hnce_lt : Real.log (1 + 3 * Real.exp (-(4 / (3 * τ)))) <
      2 * Real.log (1 + Real.exp (-(1 / τ))) := by
    have h2log : 2 * Real.log (1 + Real.exp (-(1 / τ))) =
        Real.log ((1 + Real.exp (-(1 / τ))) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [h2log]
    apply Real.log_lt_log (by positivity)
    have h4 : Real.exp (-(4 / (3 * τ))) = a ^ 4 := by
      dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h4, ha3]
    have : (1 + a ^ 3) ^ 2 - (1 + 3 * a ^ 4) = a ^ 3 * (a ^ 3 - 3 * a + 2) := by ring
    have hfac2 : a ^ 3 - 3 * a + 2 = (a - 1) ^ 2 * (a + 2) := by ring
    nlinarith [pow_pos ha_pos 3, sq_pos_of_neg (by linarith : a - 1 < 0)]
  exact ⟨rfl, rfl, hunif_lt, hnce_lt⟩

/-! ### Part 4: Concrete Finite-Dimensional Witnesses -/

/-- Theorem 4 (`D41`): Concrete witnesses covering Barlow Twins cubic ODE & rank-2 vs rank-1
effective rank, VICReg collapse repulsion, 3-mode & non-diagonal 2D JEPA spectral optimality,
EMA tracking, and `K = 4` square-vs-tetrahedron separation. -/
theorem ssl_barlow_jepa_infonce_d41_witness :
    -- 1. Barlow Twins loss, VICReg variance hinge, cubic ODE & effective rank
    (barlowLoss 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      barlowLoss 1 (Matrix.diagonal ![1, (0 : ℝ)]) = 1 ∧
      vicregVar 1 ![(0 : ℝ), 0] = 1 ∧
      vicregVar 1 ![(1 : ℝ), 1] = 0 ∧
      effectiveRank ![(1 : ℝ), 1] = 2 ∧
      effectiveRank ![(1 : ℝ), 0] = 1 ∧
      (let s : ℝ → ℝ := fun t => 1 / Real.sqrt (1 + 3 * Real.exp (-8 * t))
       s 0 = 1 / 2 ∧
       (∀ t : ℝ, HasDerivAt s (-4 * s t * (s t ^ 2 - 1)) t) ∧
       StrictMonoOn s (Set.Ici 0) ∧
       Tendsto s atTop (𝓝 1))) ∧
    -- 2. JEPA spectral truncation: 3-mode diagonal & non-diagonal 2×2 [[5,3],[3,5]]
    (((Matrix.diagonal ![(1 : ℝ), 1, 0]) * Matrix.diagonal ![9, 4, 1]).trace = 13 ∧
      ((Matrix.diagonal ![(0 : ℝ), 1, 1]) * Matrix.diagonal ![9, 4, 1]).trace = 5 ∧
      let Sigma2 : Matrix (Fin 2) (Fin 2) ℝ := !![5, 3; 3, 5]
      let Peig : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
      let Pcoord : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
      Peigᵀ = Peig ∧ Peig * Peig = Peig ∧ Peig.trace = 1 ∧
      (Peig * Sigma2).trace = 8 ∧ (Pcoord * Sigma2).trace = 5) ∧
    -- 3. EMA tracking (τ = 1/2, Wt 0 = 4, Wo ≡ 0 → Wt 3 = 1/2)
    ((let Wt : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * 4
      (∀ k : ℕ, Wt (k + 1) = (1 / 2 : ℝ) • Wt k + (1 - 1 / 2) • (0 : ℝ)) ∧
      ‖Wt 3 - 0‖ = 1 / 2)) ∧
    -- 4. K = 4 square vs tetrahedron at τ = 1
    (D36.uniformity tetra4 1 < D36.uniformity square4 1 ∧
      infoNCE tetra4 tetra4 1 < infoNCE square4 square4 1 ∧
      meanPairCos square4 = meanPairCos tetra4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Barlow / VICReg / cubic ODE / erank
  · have hb1 : barlowLoss 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      unfold barlowLoss
      simp [Fin.sum_univ_two]
      norm_num
    have hb2 : barlowLoss 1 (Matrix.diagonal ![1, (0 : ℝ)]) = 1 := by
      unfold barlowLoss
      simp [Fin.sum_univ_two]
    have hv0 : vicregVar 1 ![(0 : ℝ), 0] = 1 := by
      unfold vicregVar; simp [Fin.sum_univ_two]; norm_num
    have hv1 : vicregVar 1 ![(1 : ℝ), 1] = 0 := by
      unfold vicregVar; simp [Fin.sum_univ_two]
    have her2 : effectiveRank ![(1 : ℝ), 1] = 2 := by
      unfold effectiveRank specEntropy specProb
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
        show -((2 : ℝ)⁻¹ * -Real.log 2) + -((2 : ℝ)⁻¹ * -Real.log 2) = Real.log 2 by ring,
        Real.exp_log (by norm_num)]
    have her1 : effectiveRank ![(1 : ℝ), 0] = 1 := by
      unfold effectiveRank specEntropy specProb
      simp [Fin.sum_univ_two]
    refine ⟨hb1, hb2, hv0, hv1, her2, her1, ?_⟩
    dsimp only
    let s : ℝ → ℝ := fun t => 1 / Real.sqrt (1 + 3 * Real.exp (-8 * t))
    have hden_pos : ∀ t : ℝ, 0 < 1 + 3 * Real.exp (-8 * t) := fun t => by positivity
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs0 : s 0 = 1 / 2 := by
      dsimp [s]; norm_num [hs4]
    have hode : ∀ t : ℝ, HasDerivAt s (-4 * s t * (s t ^ 2 - 1)) t := by
      intro t
      have he : HasDerivAt (fun x => 1 + 3 * Real.exp (-8 * x))
          (-24 * Real.exp (-8 * t)) t := by
        have h1 : HasDerivAt (fun x => Real.exp (-8 * x)) (-8 * Real.exp (-8 * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-8)).exp
        convert (h1.const_mul 3).const_add 1 using 1; ring
      have hsq : HasDerivAt (fun x => Real.sqrt (1 + 3 * Real.exp (-8 * x)))
          ((-24 * Real.exp (-8 * t)) / (2 * Real.sqrt (1 + 3 * Real.exp (-8 * t)))) t :=
        he.sqrt (hden_pos t).ne'
      have hsrt_pos : 0 < Real.sqrt (1 + 3 * Real.exp (-8 * t)) := Real.sqrt_pos.mpr (hden_pos t)
      have hinv := hsq.inv hsrt_pos.ne'
      have hs_eq : s = (fun x => (Real.sqrt (1 + 3 * Real.exp (-8 * x)))⁻¹) := by
        funext x; simp [s, one_div]
      rw [hs_eq]
      convert hinv using 1
      have hst_sq : (Real.sqrt (1 + 3 * Real.exp (-(8 * t)))) ^ 2 = 1 + 3 * Real.exp (-(8 * t)) := by
        rw [show -(8 * t) = -8 * t by ring]
        exact Real.sq_sqrt (hden_pos t).le
      field_simp [hsrt_pos.ne', (hden_pos t).ne']
      nlinarith [hst_sq]
    have hcf := (barlow_cubic_ode_closed_form hode).2.2 (by rw [hs0]; norm_num)
    exact ⟨hs0, hode, hcf.2.2.2 (by rw [hs0]; norm_num), hcf.2.2.1⟩
  -- 2. JEPA witnesses
  · refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]; simp [Fin.sum_univ_three]; norm_num
    · rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]; simp [Fin.sum_univ_three]; norm_num
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      · simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
      · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  -- 3. EMA witness
  · dsimp only
    exact ⟨fun k => by simp [pow_succ']; ring, by norm_num⟩
  -- 4. K = 4 witness at τ = 1
  · have h := infonce_temperature_sharpness_and_square_vs_etf_separation.{0}.2
    exact ⟨(h.2.2.2.2.2.2.2.2.2.2 1 one_pos).2.2.1,
      (h.2.2.2.2.2.2.2.2.2.2 1 one_pos).2.2.2,
      by rw [h.2.2.1, h.2.2.2.2.2.2.2.1]⟩

end TheoryLab.NNSubRiemannian.D41
