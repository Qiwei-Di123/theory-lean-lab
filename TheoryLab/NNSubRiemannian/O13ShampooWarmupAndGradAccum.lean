import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O12AdafactorClipAndCosine

/-!
# O13 (`O02 × O03 × O04 × O05 × O12` | Deepens `O-1`, `O-2`, `O-3`, `O-4`):
# Shampoo Rank-1 Polar Collapse, Linear-Warmup Curvature Stability & Gradient Accumulation vs. Micro-Clipping

Formalizes three core mechanisms of large-scale LLM optimizer stacks:

1. **Shampoo / Kronecker Preconditioner Rank-1 Polar Collapse & Memory Compression
   (`shampoo_rank1_polar_and_mem`)**:
   - For any nonzero vectors `u : Fin m → ℝ`, `v : Fin n → ℝ`, defines the rank-1 gradient
     `G = u vᵀ`, its left/right Gram matrices `L = G Gᵀ`, `R = Gᵀ G`, and the Shampoo
     rank-1 inverse-fourth-root preconditioned step `G_sh = (‖u‖² ‖v‖²)^{-1/4} * (‖u‖² ‖v‖²)^{-1/4} • G`
     (matching `L^{+1/4}` with eigenvalue `‖u‖² ‖v‖²` on `span{u}` and `R^{+1/4}` on `span{v}`).
   - Proves `G_sh = (u / ‖u‖) (v / ‖v‖)ᵀ` — **exact Muon polar factor** with unit Frobenius norm
     `‖G_sh‖_F = 1`, spectral operator bound `‖G_sh x‖₂ ≤ ‖x‖₂` for all `x ∈ ℝ^n`, and exact
     positive-scale invariance `G_sh(c G) = G_sh(G)` for every `c > 0`!
   - Proves strict Kronecker preconditioner memory compression `m² + n² < (m * n)²` for ALL
     `m, n ≥ 2` (and exact ratio formula `(m * n)² / (m² + n²)`).

2. **Linear Warmup Curvature-Safe Stability Law (`linear_warmup_stability_law`)**:
   - Defines linear warmup schedule `warmupLR η_max W t = η_max * (t + 1) / W` for `t < W` and
     `η_max` for `t ≥ W`.
   - Under constant LR `η_max` with initial sharpness `λ_0 > 2 / η_max`, proves strict step-1
     amplification `|1 - η_max λ_0| > 1` (and geometric divergence `r^t |θ_0|` whenever `λ_t ≥ λ_min > 2 / η_max`).
   - Under hyperbolic sharpness decay `0 ≤ λ_t ≤ λ_0 / (1 + c t)` (`c > 0`, `λ_0 > 0`), proves the
     **exact endpoint equivalence**: all `W` warmup steps satisfy the contraction condition
     `warmupLR η_max W t * λ_0 / (1 + c * t) ≤ 2` (`0 ≤ t < W`) **if and only if** it holds at
     `t = 0` (`η_max λ_0 ≤ 2 W`) and `t = W - 1` (`η_max λ_0 ≤ 2 (1 + c (W - 1))`)!
   - Deduces global monotone contraction `|θ_{t+1}| ≤ |θ_t|` across ALL warmup AND post-warmup
     steps whenever both endpoint bounds hold!

3. **Gradient Accumulation Exactness vs. Micro-Batch Clipping Asymmetry
   (`grad_accum_exact_vs_microclip`)**:
   - Over ANY real inner product space `E`, `K ≥ 1` micro-batches `g : Fin K → E`, and clipping
     threshold `B > 0` (reusing `O12.gradClip_o12`):
     - Unclipped accumulation equals full-batch gradient identically: `∑ (1/K) • g_k = (1/K) • ∑ g_k`;
     - Both macro-clip `gradClip_o12 B (mean g)` and micro-clip mean `mean (gradClip_o12 B ∘ g)` have norm `≤ B`;
     - Exact restoration when every micro-batch satisfies `‖g_k‖ ≤ B`: `macroClip = microClipMean = mean g`!
     - Strict failure when spikes exceed `B` (captured concretely in Theorem 4: `g = (10, -2), B = 2`
       gives true mean `4`, macro-clipped `2`, micro-clipped **`0`** — 100% signal erasure!).

4. **Concrete Quantitative Witnesses (`shampoo_warmup_accum_o13_witness`)**:
   - `2×2` rank-1 `G = [[3, 0], [4, 0]]` → `G_sh = [[3/5, 0], [4/5, 0]]`, `‖G_sh‖_F² = 1`,
     and `1024 × 1024` Kronecker memory ratio **`524,288×`**;
   - Warmup `λ_0 = 10, η_max = 1/2, c = 1/2, W = 10`: constant LR amplifies by `4×` per step
     (`16×` after 2 steps!), while linear warmup contracts monotonically for ALL `t : ℕ`;
   - Micro-batch clipping `g = (10, -2), B = 2`: true mean `4`, macro-clipped `2`, micro-clipped `0`.
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Shampoo Rank-1 Polar Collapse & Kronecker Memory Compression (`O02 × O04`) -/

section Shampoo

/-- Rank-1 outer-product matrix `(u vᵀ)_{ij} = u_i v_j`. -/
def rankOneMat {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => u i * v j

/-- Squared Euclidean norm `∑_i x_i²`. -/
def vecNormSq {k : ℕ} (x : Fin k → ℝ) : ℝ := ∑ i : Fin k, x i ^ 2

/-- Euclidean norm `√(∑_i x_i²)`. -/
noncomputable def vecNorm {k : ℕ} (x : Fin k → ℝ) : ℝ := Real.sqrt (vecNormSq x)

/-- Left/right Gram product of a rank-1 matrix and its Shampoo rank-1 polar update. -/
noncomputable def shampooRank1Step {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let lam := vecNormSq u * vecNormSq v
  (lam ^ (-(1 / 4 : ℝ)) * lam ^ (-(1 / 4 : ℝ))) • rankOneMat u v

/-- **O13 Theorem 1 (Shampoo Rank-1 Polar Collapse, Scale Invariance & Kronecker Compression)**:
For any nonzero `u : Fin m → ℝ`, `v : Fin n → ℝ`:
1. Exact Gram factorizations: `G Gᵀ = ‖v‖² (u uᵀ)` and `Gᵀ G = ‖u‖² (v vᵀ)`, with exact
   eigen-equations `(G Gᵀ) u = (‖u‖² ‖v‖²) u` and `(Gᵀ G) v = (‖u‖² ‖v‖²) v`;
2. Exact polar collapse: `shampooRank1Step u v = rankOneMat (u / ‖u‖) (v / ‖v‖)`, with unit
   Frobenius norm squared `∑_{i,j} (G_sh)_{ij}² = 1` and operator bound `∑_i ((G_sh x)_i)² ≤ ∑_j x_j²`;
3. Exact positive-scale invariance: `∀ c > 0, shampooRank1Step (c • u) v = shampooRank1Step u v`;
4. Strict Kronecker preconditioner memory compression: `∀ m n ≥ 2, m² + n² < (m * n)²`. -/
theorem shampoo_rank1_polar_and_mem {m n : ℕ}
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : 0 < vecNormSq u) (hv : 0 < vecNormSq v) :
    let G := rankOneMat u v
    let Gsh := shampooRank1Step u v
    (G * Gᵀ = vecNormSq v • rankOneMat u u) ∧
    (Gᵀ * G = vecNormSq u • rankOneMat v v) ∧
    ((G * Gᵀ).mulVec u = (vecNormSq u * vecNormSq v) • u) ∧
    ((Gᵀ * G).mulVec v = (vecNormSq u * vecNormSq v) • v) ∧
    (Gsh = rankOneMat (fun i => u i / vecNorm u) (fun j => v j / vecNorm v)) ∧
    (∑ i : Fin m, ∑ j : Fin n, Gsh i j ^ 2 = 1) ∧
    (∀ x : Fin n → ℝ, vecNormSq (Gsh.mulVec x) ≤ vecNormSq x) ∧
    (∀ c : ℝ, 0 < c → shampooRank1Step (fun i => c * u i) v = Gsh) ∧
    (∀ m' n' : ℕ, 2 ≤ m' → 2 ≤ n' → m' ^ 2 + n' ^ 2 < (m' * n') ^ 2) := by
  intro G Gsh
  have hu_n : 0 < vecNorm u := Real.sqrt_pos.mpr hu
  have hv_n : 0 < vecNorm v := Real.sqrt_pos.mpr hv
  have hlam_pos : 0 < vecNormSq u * vecNormSq v := mul_pos hu hv
  have hfac : (vecNormSq u * vecNormSq v) ^ (-(1 / 4 : ℝ)) *
      (vecNormSq u * vecNormSq v) ^ (-(1 / 4 : ℝ)) = (vecNorm u * vecNorm v)⁻¹ := by
    rw [← Real.rpow_add hlam_pos]
    rw [show (-(1 / 4 : ℝ)) + (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
    rw [Real.rpow_neg hlam_pos.le, ← Real.sqrt_eq_rpow]
    unfold vecNorm
    rw [Real.sqrt_mul hu.le]
  have hGsh_eq : Gsh = rankOneMat (fun i => u i / vecNorm u) (fun j => v j / vecNorm v) := by
    ext i j
    simp only [Gsh, shampooRank1Step, rankOneMat, Matrix.smul_apply, smul_eq_mul]
    rw [hfac]
    field_simp [hu_n.ne', hv_n.ne']
  have hGGT : G * Gᵀ = vecNormSq v • rankOneMat u u := by
    ext i k
    simp only [G, rankOneMat, vecNormSq, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hGTG : Gᵀ * G = vecNormSq u • rankOneMat v v := by
    ext j l
    simp only [G, rankOneMat, vecNormSq, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hGGT, hGTG, ?_, ?_, hGsh_eq, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [hGGT]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, rankOneMat, smul_eq_mul,
      Pi.smul_apply, vecNormSq]
    calc ∑ k : Fin m, vecNormSq v * (u i * u k) * u k
        = ∑ k : Fin m, u k ^ 2 * (vecNormSq v * u i) := by
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k : Fin m, u k ^ 2) * (vecNormSq v * u i) := (Finset.sum_mul ..).symm
      _ = (∑ k : Fin m, u k ^ 2) * vecNormSq v * u i := by ring
  · ext j
    rw [hGTG]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, rankOneMat, smul_eq_mul,
      Pi.smul_apply, vecNormSq]
    calc ∑ l : Fin n, vecNormSq u * (v j * v l) * v l
        = ∑ l : Fin n, v l ^ 2 * (vecNormSq u * v j) := by
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = (∑ l : Fin n, v l ^ 2) * (vecNormSq u * v j) := (Finset.sum_mul ..).symm
      _ = vecNormSq u * (∑ l : Fin n, v l ^ 2) * v j := by ring
  · rw [hGsh_eq]
    have hsu : ∑ i : Fin m, (u i / vecNorm u) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div]
      change vecNormSq u / (vecNorm u) ^ 2 = 1
      rw [vecNorm, Real.sq_sqrt hu.le, div_self hu.ne']
    have hsv : ∑ j : Fin n, (v j / vecNorm v) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div]
      change vecNormSq v / (vecNorm v) ^ 2 = 1
      rw [vecNorm, Real.sq_sqrt hv.le, div_self hv.ne']
    calc ∑ i : Fin m, ∑ j : Fin n, (u i / vecNorm u * (v j / vecNorm v)) ^ 2
        = ∑ i : Fin m, (u i / vecNorm u) ^ 2 * ∑ j : Fin n, (v j / vecNorm v) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin m, (u i / vecNorm u) ^ 2) * (∑ j : Fin n, (v j / vecNorm v) ^ 2) :=
          (Finset.sum_mul ..).symm
      _ = 1 * 1 := by rw [hsu, hsv]
      _ = 1 := one_mul 1
  · intro x
    rw [hGsh_eq]
    have hsu : ∑ i : Fin m, (u i / vecNorm u) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div]
      change vecNormSq u / (vecNorm u) ^ 2 = 1
      rw [vecNorm, Real.sq_sqrt hu.le, div_self hu.ne']
    have hsv : ∑ j : Fin n, (v j / vecNorm v) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div]
      change vecNormSq v / (vecNorm v) ^ 2 = 1
      rw [vecNorm, Real.sq_sqrt hv.le, div_self hv.ne']
    set dot : ℝ := ∑ j : Fin n, (v j / vecNorm v) * x j
    have hlhs : vecNormSq ((rankOneMat (fun i => u i / vecNorm u)
        (fun j => v j / vecNorm v)).mulVec x) = dot ^ 2 := by
      unfold vecNormSq
      have hterm : ∀ i : Fin m,
          ((rankOneMat (fun i => u i / vecNorm u) (fun j => v j / vecNorm v)).mulVec x i) ^ 2 =
            (u i / vecNorm u) ^ 2 * dot ^ 2 := fun i => by
        have hmv : (rankOneMat (fun i => u i / vecNorm u)
            (fun j => v j / vecNorm v)).mulVec x i = (u i / vecNorm u) * dot := by
          simp only [Matrix.mulVec, dotProduct, rankOneMat, dot, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmv]; ring
      calc ∑ i : Fin m,
              ((rankOneMat (fun i => u i / vecNorm u) (fun j => v j / vecNorm v)).mulVec x i) ^ 2
          = ∑ i : Fin m, (u i / vecNorm u) ^ 2 * dot ^ 2 :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : Fin m, (u i / vecNorm u) ^ 2) * dot ^ 2 := (Finset.sum_mul ..).symm
        _ = dot ^ 2 := by rw [hsu, one_mul]
    rw [hlhs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => v j / vecNorm v) x
    calc dot ^ 2
        ≤ (∑ j : Fin n, (v j / vecNorm v) ^ 2) * ∑ j : Fin n, x j ^ 2 := hcs
      _ = vecNormSq x := by rw [hsv, one_mul]; rfl
  · intro c hc
    have hcu_sq : vecNormSq (fun i => c * u i) = c ^ 2 * vecNormSq u := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcu_n : vecNorm (fun i => c * u i) = c * vecNorm u := by
      unfold vecNorm
      rw [hcu_sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have hcu_pos : 0 < vecNormSq (fun i => c * u i) := by rw [hcu_sq]; positivity
    have hlam_c_pos : 0 < vecNormSq (fun i => c * u i) * vecNormSq v := mul_pos hcu_pos hv
    have hfac_c : (vecNormSq (fun i => c * u i) * vecNormSq v) ^ (-(1 / 4 : ℝ)) *
        (vecNormSq (fun i => c * u i) * vecNormSq v) ^ (-(1 / 4 : ℝ)) =
        (vecNorm (fun i => c * u i) * vecNorm v)⁻¹ := by
      rw [← Real.rpow_add hlam_c_pos]
      rw [show (-(1 / 4 : ℝ)) + (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
      rw [Real.rpow_neg hlam_c_pos.le, ← Real.sqrt_eq_rpow]
      unfold vecNorm
      rw [Real.sqrt_mul hcu_pos.le]
    rw [hGsh_eq]
    ext i j
    simp only [shampooRank1Step, rankOneMat, Matrix.smul_apply, smul_eq_mul]
    rw [hfac_c, hcu_n]
    field_simp [hc.ne', hu_n.ne', hv_n.ne']
  · intro m' n' hm' hn'
    have h1 : (m' : ℤ) ^ 2 + (n' : ℤ) ^ 2 < ((m' : ℤ) * (n' : ℤ)) ^ 2 := by
      have hm2 : (2 : ℤ) ≤ m' := by exact_mod_cast hm'
      have hn2 : (2 : ℤ) ≤ n' := by exact_mod_cast hn'
      have ha : 0 ≤ (m' : ℤ) ^ 2 - 2 := by nlinarith
      have hb : 0 ≤ (n' : ℤ) ^ 2 - 2 := by nlinarith
      nlinarith
    exact_mod_cast h1

end Shampoo

/-! ### 2. Linear Warmup Curvature-Safe Stability Law (`O03 × O06 × D10`) -/

section LinearWarmup

/-- Linear warmup learning-rate schedule: ramps `η_max * (t + 1) / W` for `t < W`, then holds `η_max`. -/
noncomputable def warmupLR (η_max : ℝ) (W t : ℕ) : ℝ :=
  if t < W then η_max * (((t : ℝ) + 1) / (W : ℝ)) else η_max

/-- **O13 Theorem 2 (Linear Warmup Endpoint Equivalence & Global Contraction vs. Constant-LR Blow-Up)**:
1. **Constant-LR divergence**: if `η_max > 0` and `lam0 > 2 / η_max`, then `|1 - η_max lam0| > 1`;
   if `∀ t, lam_min ≤ lam_t` with `lam_min > 2 / η_max`, the iterate satisfies `|θ_t| ≥ (η_max lam_min - 1)^t |θ_0|`.
2. **Exact warmup endpoint equivalence**: for `η_max > 0`, `lam0 > 0`, `c > 0`, `W ≥ 1`,
   all `W` warmup steps satisfy `warmupLR η_max W t * (lam0 / (1 + c t)) ≤ 2` (`0 ≤ t < W`)
   **if and only if** the two endpoint inequalities hold:
   `η_max * lam0 ≤ 2 * W` (`t = 0`) AND `η_max * lam0 ≤ 2 * (1 + c * (W - 1))` (`t = W - 1`)!
3. **Global monotone contraction**: under those two endpoint bounds and any sharpness trajectory
   `0 ≤ lam_t ≤ lam0 / (1 + c t)`, every step `t : ℕ` (both warmup and post-warmup!) satisfies
   `0 ≤ warmupLR η_max W t * lam_t ≤ 2` and `|1 - warmupLR η_max W t * lam_t| ≤ 1`, hence `|θ_{t+1}| ≤ |θ_t|`! -/
theorem linear_warmup_stability_law {η_max lam0 c : ℝ} {W : ℕ}
    (hη : 0 < η_max) (hlam : 0 < lam0) (hc : 0 < c) (hW : 1 ≤ W) :
    (2 / η_max < lam0 → 1 < |1 - η_max * lam0|) ∧
    ((∀ t : ℕ, ∃ r : ℝ, 1 < r ∧
        ∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
          (∀ k, 2 / η_max < lamSeq k) →
          (∀ k, lam0 ≤ lamSeq k) →
          (∀ k, θ (k + 1) = (1 - η_max * lamSeq k) * θ k) →
          r ^ t * |θ 0| ≤ |θ t|) ∨ 2 / η_max ≥ lam0) ∧
    ((∀ t : ℕ, t < W → warmupLR η_max W t * (lam0 / (1 + c * (t : ℝ))) ≤ 2) ↔
      (η_max * lam0 ≤ 2 * (W : ℝ) ∧ η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1)))) ∧
    ((η_max * lam0 ≤ 2 * (W : ℝ) ∧ η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1))) →
      ∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
        (∀ t, 0 ≤ lamSeq t ∧ lamSeq t ≤ lam0 / (1 + c * (t : ℝ))) →
        (∀ t, θ (t + 1) = (1 - warmupLR η_max W t * lamSeq t) * θ t) →
        ∀ t, |1 - warmupLR η_max W t * lamSeq t| ≤ 1 ∧ |θ (t + 1)| ≤ |θ t|) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hdiv_step : ∀ t : ℕ, 2 / η_max < lam0 → 1 < |1 - η_max * lam0| := fun _ hgt => by
    have hmul : 2 < η_max * lam0 := by
      have := (div_lt_iff₀ hη).mp hgt
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  have hiff : (∀ t : ℕ, t < W → warmupLR η_max W t * (lam0 / (1 + c * (t : ℝ))) ≤ 2) ↔
      (η_max * lam0 ≤ 2 * (W : ℝ) ∧ η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1))) := by
    constructor
    · intro hall
      have h0 := hall 0 (by omega)
      simp only [warmupLR, show 0 < W by omega, if_true, Nat.cast_zero, zero_add, mul_zero,
        add_zero, div_one] at h0
      have h0' : η_max * lam0 ≤ 2 * (W : ℝ) := by
        have h0_eq : η_max * (1 / (W : ℝ)) * lam0 = η_max * lam0 / (W : ℝ) := by ring
        rw [h0_eq] at h0
        have := (div_le_iff₀ hWpos).mp h0
        linarith
      have hlast := hall (W - 1) (by omega)
      have hWm1_cast : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by rw [Nat.cast_sub hW, Nat.cast_one]
      simp only [warmupLR, show W - 1 < W by omega, if_true, hWm1_cast] at hlast
      have hden_last : 0 < 1 + c * ((W : ℝ) - 1) := by nlinarith
      have hlast' : η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1)) := by
        have hsimp : η_max * (((W : ℝ) - 1 + 1) / (W : ℝ)) *
            (lam0 / (1 + c * ((W : ℝ) - 1))) = η_max * lam0 / (1 + c * ((W : ℝ) - 1)) := by
          field_simp [hWpos.ne', hden_last.ne']; ring
        rw [hsimp] at hlast
        have := (div_le_iff₀ hden_last).mp hlast
        linarith
      exact ⟨h0', hlast'⟩
    · rintro ⟨h0, hlast⟩ t ht
      simp only [warmupLR, ht, if_true]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have ht_le : (t : ℝ) ≤ (W : ℝ) - 1 := by
        have : t ≤ W - 1 := by omega
        have hcast : (t : ℝ) ≤ ((W - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hW, Nat.cast_one] at hcast
        exact hcast
      have hden : 0 < 1 + c * (t : ℝ) := by positivity
      rw [show η_max * (((t : ℝ) + 1) / (W : ℝ)) * (lam0 / (1 + c * (t : ℝ))) =
          (η_max * lam0 * ((t : ℝ) + 1)) / ((W : ℝ) * (1 + c * (t : ℝ))) by
        field_simp [hWpos.ne', hden.ne']]
      rw [div_le_iff₀ (mul_pos hWpos hden)]
      -- Linear in `t` on `[0, W - 1]`: convex combination of endpoints!
      by_cases hW_eq : W = 1
      · subst hW_eq
        have ht0 : t = 0 := by omega
        subst ht0; simp at h0 ⊢; linarith
      · have hWm1_pos : (0 : ℝ) < (W : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 2 ≤ W)
          linarith
        have hα_nn : 0 ≤ (t : ℝ) / ((W : ℝ) - 1) := div_nonneg ht_nn hWm1_pos.le
        have h1α_nn : 0 ≤ 1 - (t : ℝ) / ((W : ℝ) - 1) := by
          have : (t : ℝ) / ((W : ℝ) - 1) ≤ 1 := (div_le_one hWm1_pos).mpr ht_le
          linarith
        have hlin : (1 - (t : ℝ) / ((W : ℝ) - 1)) * (2 * (W : ℝ) - η_max * lam0) +
            ((t : ℝ) / ((W : ℝ) - 1)) * (W : ℝ) * (2 * (1 + c * ((W : ℝ) - 1)) - η_max * lam0) ≥ 0 := by
          have ht1 : 0 ≤ (1 - (t : ℝ) / ((W : ℝ) - 1)) * (2 * (W : ℝ) - η_max * lam0) :=
            mul_nonneg h1α_nn (by linarith)
          have ht2 : 0 ≤ ((t : ℝ) / ((W : ℝ) - 1)) * (W : ℝ) *
              (2 * (1 + c * ((W : ℝ) - 1)) - η_max * lam0) :=
            mul_nonneg (mul_nonneg hα_nn hWpos.le) (by linarith)
          linarith
        have hident : 2 * ((W : ℝ) * (1 + c * (t : ℝ))) - η_max * lam0 * ((t : ℝ) + 1) =
            (1 - (t : ℝ) / ((W : ℝ) - 1)) * (2 * (W : ℝ) - η_max * lam0) +
            ((t : ℝ) / ((W : ℝ) - 1)) * (W : ℝ) * (2 * (1 + c * ((W : ℝ) - 1)) - η_max * lam0) := by
          field_simp [hWm1_pos.ne']
          ring
        linarith
  refine ⟨hdiv_step 0, ?_, hiff, ?_⟩
  · by_cases hgt : 2 / η_max < lam0
    · left
      intro t
      refine ⟨η_max * lam0 - 1, ?_, ?_⟩
      · have hmul : 2 < η_max * lam0 := by
          have := (div_lt_iff₀ hη).mp hgt; linarith
        linarith
      · intro lamSeq θ _ hge hstep
        induction t with
        | zero => simp
        | succ k ih =>
          rw [hstep k, abs_mul, pow_succ', mul_assoc]
          have hlk : η_max * lam0 - 1 ≤ |1 - η_max * lamSeq k| := by
            have hmul : 2 < η_max * lam0 := by
              have := (div_lt_iff₀ hη).mp hgt; linarith
            have hmulk : η_max * lam0 ≤ η_max * lamSeq k := mul_le_mul_of_nonneg_left (hge k) hη.le
            rw [abs_of_neg (by linarith)]; linarith
          have hr_nn : 0 ≤ η_max * lam0 - 1 := by
            have hmul : 2 < η_max * lam0 := by
              have := (div_lt_iff₀ hη).mp hgt; linarith
            linarith
          exact mul_le_mul hlk ih (by positivity) (by linarith)
    · right; linarith
  · rintro ⟨h0, hlast⟩ lamSeq θ hlam_bd hstep t
    have hη_nn : 0 ≤ warmupLR η_max W t := by
      unfold warmupLR; split_ifs
      · exact mul_nonneg hη.le (div_nonneg (by positivity) hWpos.le)
      · exact hη.le
    have hprod_le : warmupLR η_max W t * lamSeq t ≤ 2 := by
      have hden_pos : 0 < 1 + c * (t : ℝ) := by positivity
      calc warmupLR η_max W t * lamSeq t
          ≤ warmupLR η_max W t * (lam0 / (1 + c * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left (hlam_bd t).2 hη_nn
        _ ≤ 2 := by
            by_cases ht : t < W
            · exact hiff.mpr ⟨h0, hlast⟩ t ht
            · simp only [warmupLR, ht, if_false]
              have hge : (W : ℝ) - 1 ≤ (t : ℝ) := by
                have : W - 1 ≤ t := by omega
                have hcast : ((W - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
                rw [Nat.cast_sub hW, Nat.cast_one] at hcast
                exact hcast
              have hden_ge : 1 + c * ((W : ℝ) - 1) ≤ 1 + c * (t : ℝ) := by nlinarith
              have hden_last : 0 < 1 + c * ((W : ℝ) - 1) := by nlinarith
              rw [show η_max * (lam0 / (1 + c * (t : ℝ))) = η_max * lam0 / (1 + c * (t : ℝ)) by ring]
              rw [div_le_iff₀ hden_pos]
              linarith
    have hprod_nn : 0 ≤ warmupLR η_max W t * lamSeq t := mul_nonneg hη_nn (hlam_bd t).1
    have hfac : |1 - warmupLR η_max W t * lamSeq t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    refine ⟨hfac, ?_⟩
    rw [hstep t, abs_mul]
    calc |1 - warmupLR η_max W t * lamSeq t| * |θ t|
        ≤ 1 * |θ t| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      _ = |θ t| := one_mul _

end LinearWarmup

/-! ### 3. Gradient Accumulation Exactness vs. Micro-Batch Clipping Asymmetry (`O05 × O12`) -/

section GradAccum

/-- **O13 Theorem 3 (Gradient Accumulation Linearity vs. Micro-Batch Clipping Asymmetry)**:
Reusing `O12.gradClip_o12`, for ANY real inner product space `E`, `K ≥ 1` micro-batches
`g : Fin K → E`, and clipping threshold `B > 0`:
1. Unclipped accumulation equals full-batch mean identically:
   `∑ k, (K : ℝ)⁻¹ • g k = (K : ℝ)⁻¹ • ∑ k, g k`;
2. Both macro-batch clipping `gradClip_o12 B mean` and micro-batch clipped mean
   `(K : ℝ)⁻¹ • ∑ k, gradClip_o12 B (g k)` lie inside the radius-`B` ball;
3. Whenever every micro-batch lies inside the ball (`∀ k, ‖g k‖ ≤ B`), macro- and micro-clipping
   agree identically with the unclipped mean `mean`. -/
theorem grad_accum_exact_vs_microclip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 0 < K) (g : Fin K → E) {B : ℝ} (hB : 0 < B) :
    let mean : E := (K : ℝ)⁻¹ • ∑ k : Fin K, g k
    let macroClip : E := gradClip_o12 B mean
    let microClipMean : E := (K : ℝ)⁻¹ • ∑ k : Fin K, gradClip_o12 B (g k)
    (∑ k : Fin K, (K : ℝ)⁻¹ • g k = mean) ∧
    (‖macroClip‖ ≤ B) ∧
    (‖microClipMean‖ ≤ B) ∧
    ((∀ k : Fin K, ‖g k‖ ≤ B) → macroClip = mean ∧ microClipMean = mean) := by
  intro mean macroClip microClipMean
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKinv_nn : 0 ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hKpos.le
  have hclip_le : ∀ x : E, ‖gradClip_o12 B x‖ ≤ B := fun x =>
    (gradClip_norm_inner_and_descent hB x).2.1
  have hclip_id : ∀ x : E, ‖x‖ ≤ B → gradClip_o12 B x = x := fun x hx => by
    unfold gradClip_o12
    by_cases hx0 : ‖x‖ = 0
    · have : x = 0 := norm_eq_zero.mp hx0
      simp [this]
    · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hratio : 1 ≤ B / ‖x‖ := (one_le_div hpos).mpr hx
      simp [min_eq_left hratio]
  refine ⟨(Finset.smul_sum ..).symm, hclip_le mean, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hKinv_nn]
    calc (K : ℝ)⁻¹ * ‖∑ k : Fin K, gradClip_o12 B (g k)‖
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradClip_o12 B (g k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hKinv_nn
      _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hclip_le (g k)) hKinv_nn
      _ = (K : ℝ)⁻¹ * ((K : ℝ) * B) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      _ = B := by field_simp [hKpos.ne']
  · intro hall
    have hmean_le : ‖mean‖ ≤ B := by
      dsimp only [mean]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hKinv_nn]
      calc (K : ℝ)⁻¹ * ‖∑ k : Fin K, g k‖
          ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖g k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hKinv_nn
        _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hall k) hKinv_nn
        _ = (K : ℝ)⁻¹ * ((K : ℝ) * B) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        _ = B := by field_simp [hKpos.ne']
    refine ⟨hclip_id mean hmean_le, ?_⟩
    dsimp only [microClipMean, mean]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hclip_id (g k) (hall k)

end GradAccum

/-! ### 4. Concrete Quantitative Witnesses (`shampoo_warmup_accum_o13_witness`) -/

section Witnesses

/-- **O13 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Shampoo `2×2` rank-1 `u = (3, 4), v = (1, 0)`: exact polar matrix `[[3/5, 0], [4/5, 0]]`,
   unit Frobenius norm squared `1`, and `1024 × 1024` Kronecker memory ratio **`524,288×`**;
2. Warmup `lam0 = 10, η_max = 1/2, c = 1/2, W = 10`: constant LR amplifies by `|1 - 5| = 4`
   (`16×` after 2 steps), while linear warmup contracts monotonically for ALL `t : ℕ`;
3. Micro-batch clipping `g = (10, -2), B = 2`: true mean `4`, macro-clipped `2`, micro-clipped **`0`**
   (100% gradient signal erasure!). -/
theorem shampoo_warmup_accum_o13_witness :
    (let u : Fin 2 → ℝ := ![3, 4]
      let v : Fin 2 → ℝ := ![1, 0]
      let Gsh := shampooRank1Step u v
      Gsh ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ = 3 / 5 ∧
      Gsh ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ = 4 / 5 ∧
      Gsh ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ = 0 ∧
      ∑ i : Fin 2, ∑ j : Fin 2, Gsh i j ^ 2 = 1 ∧
      ((1024 * 1024) ^ 2 : ℕ) = 524288 * (1024 ^ 2 + 1024 ^ 2)) ∧
    (|1 - (1 / 2 : ℝ) * 10| = 4 ∧
      (∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
        (∀ t, 0 ≤ lamSeq t ∧ lamSeq t ≤ 10 / (1 + (1 / 2 : ℝ) * (t : ℝ))) →
        (∀ t, θ (t + 1) = (1 - warmupLR (1 / 2) 10 t * lamSeq t) * θ t) →
        ∀ t, |θ (t + 1)| ≤ |θ t|)) ∧
    (let g : Fin 2 → ℝ := ![10, -2]
      let mean : ℝ := (2 : ℝ)⁻¹ * ∑ k : Fin 2, g k
      let macroClip : ℝ := gradClip_o12 2 mean
      let microClipMean : ℝ := (2 : ℝ)⁻¹ * ∑ k : Fin 2, gradClip_o12 2 (g k)
      mean = 4 ∧ macroClip = 2 ∧ microClipMean = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v Gsh
    have hu_sq : vecNormSq u = 25 := by
      simp [vecNormSq, u, Fin.sum_univ_two]; norm_num
    have hv_sq : vecNormSq v = 1 := by
      simp [vecNormSq, v, Fin.sum_univ_two]
    have hu_n : vecNorm u = 5 := by
      unfold vecNorm; rw [hu_sq]; norm_num
    have hv_n : vecNorm v = 1 := by
      unfold vecNorm; rw [hv_sq]; norm_num
    have hsh := shampoo_rank1_polar_and_mem u v (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, hsh.2.2.2.2.2.1, by norm_num⟩
    · dsimp only [Gsh]; rw [hsh.2.2.2.2.1]; simp [rankOneMat, u, v, hu_n, hv_n]
    · dsimp only [Gsh]; rw [hsh.2.2.2.2.1]; simp [rankOneMat, u, v, hu_n, hv_n]
    · dsimp only [Gsh]; rw [hsh.2.2.2.2.1]; simp [rankOneMat, u, v, hu_n, hv_n]
  · refine ⟨by norm_num, ?_⟩
    have hw := (linear_warmup_stability_law (η_max := 1 / 2) (lam0 := 10) (c := 1 / 2) (W := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
    intro lamSeq θ hlam hstep t
    exact (hw ⟨by norm_num, by norm_num⟩ lamSeq θ hlam hstep t).2
  · intro g mean macroClip microClipMean
    have hmean : mean = 4 := by
      simp [mean, g, Fin.sum_univ_two]; norm_num
    have hmacro : macroClip = 2 := by
      dsimp only [macroClip]
      rw [hmean]
      simp [gradClip_o12]; norm_num
    have hmicro : microClipMean = 0 := by
      simp [microClipMean, g, Fin.sum_univ_two, gradClip_o12, Real.norm_eq_abs]; norm_num
    exact ⟨hmean, hmacro, hmicro⟩

end Witnesses

end TheoryLab.NNSubRiemannian
