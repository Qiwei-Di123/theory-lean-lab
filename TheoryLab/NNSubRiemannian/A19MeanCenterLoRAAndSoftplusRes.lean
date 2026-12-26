import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A17ResCosAttnAndConv1D
import TheoryLab.NNSubRiemannian.A18SphereSoftplusGQA

/-!
# A19 (`A03 × A05 × A10 × A15 × A17 × A18 × O19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`):
# `LayerNorm` Mean-Centering Orthogonal Projection, `LoRA` `BA` Submultiplicative Norm Bound & `Softplus`-Residual Chain Envelope

Formalizes three high-dimensional architecture & adapter stability theorems:

1. **`d`-Dimensional `LayerNorm` Mean-Centering Orthogonal Projection (`layernorm_center_proj`)**:
   - On `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), defines `vecMean x = (d : ℝ)⁻¹ * ∑ i : Fin d, x i`,
     `onesVec d = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => 1)`, and
     `centerVec x = x - vecMean x • onesVec d`.
   - Proves:
     - Zero mean: `vecMean (centerVec x) = 0`;
     - Exact shift invariance: `centerVec (x + c • onesVec d) = centerVec x`;
     - Exact idempotence: `centerVec (centerVec x) = centerVec x`;
     - Exact orthogonality to constants: `⟪centerVec x, onesVec d⟫_ℝ = 0`;
     - Exact Pythagorean variance decomposition: **`‖x‖² = ‖centerVec x‖² + d * (vecMean x)²`**;
     - Global `1`-Lipschitz contraction: **`‖centerVec x - centerVec y‖ ≤ ‖x - y‖`**.

2. **`LoRA` Low-Rank `B A` Frobenius Submultiplicativity (`lora_ba_frobenius_submult`)**:
   - For ANY dimensions `m, r, n : ℕ`, matrices `B : Fin m → Fin r → ℝ`, `A : Fin r → Fin n → ℝ`,
     and vector `x : Fin n → ℝ`, proves:
     - Matrix Frobenius submultiplicativity:
       `∑ i, ∑ j, (∑ k, B i k * A k j)² ≤ (∑ i, ∑ k, B i k²) * (∑ k, ∑ j, A k j²)`;
     - Operator-action norm bound:
       **`∑ i, (∑ k, B i k * (∑ j, A k j * x j))² ≤ (∑ i, ∑ k, B i k²) * (∑ k, ∑ j, A k j²) * (∑ j, x j²)`**.

3. **`L`-Layer `Softplus`-Residual Chain Lipschitz Envelope (`softplus_reschain_envelope`)**:
   - Reuses `A17.resChain`, `A17.residual_chain_lipschitz_envelope`, `A18.softplus`, and
     `A18.softplus_relu_sandwich_and_deriv`.
   - For ALL `α : ℝ` (positive, zero, OR negative!) and ALL depths `L : ℕ`:
     - Exact `L`-layer Lipschitz bound:
       **`|resChain (fun _ => α) (fun _ => softplus) L x - resChain (fun _ => α) (fun _ => softplus) L y| ≤ (1 + |α|)^L * |x - y|`**;
     - Exponential envelope: `≤ Real.exp (L * |α|) * |x - y|`;
     - Depth-independent `1/L` branch scaling (`α = c / L`, `L ≥ 1`):
       `≤ Real.exp |c| * |x - y|`!

4. **Concrete Quantitative Witnesses (`center_lora_softplus_a19_witness`)**:
   - `ℝ³` centering of `(1, 4, 7)`: `‖x‖² = 66 = 18 + 48`, `⟪centerVec x, 1⟫_ℝ = 0`;
   - Rank-1 `2×2` `LoRA` (`B = [[3], [4]]`, `A = [[1, 2]]`): strict bound at `x = (1, 1)` (`225 ≤ 250`)
     and exact equality sharpness at `x = (1, 2)` (`625 = 25 * 5 * 5`);
   - `L = 4, α = 1/4` (and `α = -1/4`) `Softplus`-residual chain: `(1 + |α|)^4 = 625 / 256`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `d`-Dimensional `LayerNorm` Mean-Centering Orthogonal Projection (`A06 × A14 × A18`) -/

section LayerNormCenter

/-- Coordinate mean `(1/d) ∑_i x_i` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecMean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, x i

/-- All-ones constant vector `1 ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => (1 : ℝ))

/-- `LayerNorm` mean-centering projection `x - mean(x) • 1`. -/
noncomputable def centerVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - vecMean x • onesVec d

/-- **A19 Theorem 1 (`d`-Dimensional `LayerNorm` Mean-Centering Orthogonal Projection)**:
On `EuclideanSpace ℝ (Fin d)` for ANY `d ≥ 1` and ANY `x, y : EuclideanSpace ℝ (Fin d)`:
1. Zero mean: `vecMean (centerVec x) = 0`;
2. Constant-shift invariance: `∀ c : ℝ, centerVec (x + c • onesVec d) = centerVec x`;
3. Idempotence: `centerVec (centerVec x) = centerVec x`;
4. Orthogonality to constants: `⟪centerVec x, onesVec d⟫_ℝ = 0`;
5. Pythagorean variance decomposition: **`‖x‖² = ‖centerVec x‖² + d * (vecMean x)²`**;
6. Global `1`-Lipschitz contraction: **`‖centerVec x - centerVec y‖ ≤ ‖x - y‖`**. -/
theorem layernorm_center_proj {d : ℕ} (hd : 1 ≤ d) :
    (∀ x : EuclideanSpace ℝ (Fin d), vecMean (centerVec x) = 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ), centerVec (x + c • onesVec d) = centerVec x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), centerVec (centerVec x) = centerVec x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), inner ℝ (centerVec x) (onesVec d) = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = ‖centerVec x‖ ^ 2 + (d : ℝ) * (vecMean x) ^ 2) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖centerVec x - centerVec y‖ ≤ ‖x - y‖) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hmean_ones : vecMean (onesVec d) = 1 := by
    unfold vecMean onesVec
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hd_ne]
  have hmean_sub : ∀ u v : EuclideanSpace ℝ (Fin d), vecMean (u - v) = vecMean u - vecMean v := by
    intro u v
    unfold vecMean
    have hsum : ∑ i : Fin d, (u - v) i = (∑ i : Fin d, u i) - ∑ i : Fin d, v i := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [hsum]; ring
  have hmean_add : ∀ u v : EuclideanSpace ℝ (Fin d), vecMean (u + v) = vecMean u + vecMean v := by
    intro u v
    unfold vecMean
    have hsum : ∑ i : Fin d, (u + v) i = (∑ i : Fin d, u i) + ∑ i : Fin d, v i := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [hsum]; ring
  have hmean_smul : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin d)), vecMean (c • u) = c * vecMean u := by
    intro c u
    unfold vecMean
    have hsum : ∑ i : Fin d, (c • u) i = c * ∑ i : Fin d, u i := by
      rw [Finset.mul_sum]; rfl
    rw [hsum]; ring
  have hzero : ∀ x : EuclideanSpace ℝ (Fin d), vecMean (centerVec x) = 0 := by
    intro x
    unfold centerVec
    rw [hmean_sub, hmean_smul, hmean_ones]; ring
  have hshift : ∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      centerVec (x + c • onesVec d) = centerVec x := by
    intro x c
    unfold centerVec
    rw [hmean_add, hmean_smul, hmean_ones, mul_one, add_smul]
    abel
  have hidem : ∀ x : EuclideanSpace ℝ (Fin d), centerVec (centerVec x) = centerVec x := by
    intro x
    unfold centerVec at *
    have hz : vecMean (x - vecMean x • onesVec d) = 0 := hzero x
    rw [hz, zero_smul, sub_zero]
  have horth : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ (centerVec x) (onesVec d) = 0 := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    have hsum : ∑ i : Fin d, (onesVec d) i * (centerVec x) i = (d : ℝ) * vecMean (centerVec x) := by
      unfold vecMean
      simp [onesVec]
      field_simp [hd_ne]
    rw [hsum, hzero x, mul_zero]
  have hones_sq : ‖onesVec d‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold onesVec
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpyth : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = ‖centerVec x‖ ^ 2 + (d : ℝ) * (vecMean x) ^ 2 := by
    intro x
    have hx_eq : x = centerVec x + vecMean x • onesVec d := by
      unfold centerVec; abel
    conv_lhs => rw [hx_eq]
    rw [norm_add_sq_real, inner_smul_right, horth x, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hones_sq]
    ring
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖centerVec x - centerVec y‖ ≤ ‖x - y‖ := by
    intro x y
    have hsub : centerVec x - centerVec y = centerVec (x - y) := by
      unfold centerVec
      rw [hmean_sub, sub_smul]
      abel
    rw [hsub]
    have hp := hpyth (x - y)
    have hnn : 0 ≤ (d : ℝ) * (vecMean (x - y)) ^ 2 :=
      mul_nonneg hd_pos.le (sq_nonneg _)
    nlinarith [norm_nonneg (centerVec (x - y)), norm_nonneg (x - y)]
  exact ⟨hzero, hshift, hidem, horth, hpyth, hlip⟩

end LayerNormCenter

/-! ### 2. `LoRA` Low-Rank `B A` Frobenius Submultiplicativity (`A10 × M11`) -/

section LoRANorm

/-- **A19 Theorem 2 (`LoRA` Low-Rank `B A` Frobenius Submultiplicativity & Operator Bound)**:
For ANY dimensions `m, r, n : ℕ`, matrices `B : Fin m → Fin r → ℝ`, `A : Fin r → Fin n → ℝ`,
and vector `x : Fin n → ℝ`:
1. Matrix Frobenius submultiplicativity:
   `∑ i, ∑ j, (∑ k, B i k * A k j)² ≤ (∑ i, ∑ k, B i k²) * (∑ k, ∑ j, A k j²)`;
2. Low-rank action norm bound:
   **`∑ i, (∑ k, B i k * (∑ j, A k j * x j))² ≤ (∑ i, ∑ k, B i k²) * (∑ k, ∑ j, A k j²) * (∑ j, x j²)`**. -/
theorem lora_ba_frobenius_submult {m r n : ℕ}
    (B : Fin m → Fin r → ℝ) (A : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (∑ k : Fin r, B i k * A k j) ^ 2 ≤
      (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) * (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2)) ∧
    (∑ i : Fin m, (∑ k : Fin r, B i k * (∑ j : Fin n, A k j * x j)) ^ 2 ≤
      (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) *
        (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) *
        (∑ j : Fin n, x j ^ 2)) := by
  refine ⟨?_, ?_⟩
  · calc ∑ i : Fin m, ∑ j : Fin n, (∑ k : Fin r, B i k * A k j) ^ 2
        ≤ ∑ i : Fin m, ∑ j : Fin n,
            (∑ k : Fin r, B i k ^ 2) * (∑ k : Fin r, A k j ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) (fun k => A k j)
      _ = ∑ i : Fin m, (∑ k : Fin r, B i k ^ 2) * (∑ j : Fin n, ∑ k : Fin r, A k j ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) * (∑ j : Fin n, ∑ k : Fin r, A k j ^ 2) := by
            rw [← Finset.sum_mul]
      _ = (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) * (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) := by
            congr 1; exact Finset.sum_comm
  · let y : Fin r → ℝ := fun k => ∑ j : Fin n, A k j * x j
    have hy_bound : ∑ k : Fin r, y k ^ 2 ≤
        (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
      calc ∑ k : Fin r, (∑ j : Fin n, A k j * x j) ^ 2
          ≤ ∑ k : Fin r, (∑ j : Fin n, A k j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A k) x
        _ = (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
              rw [← Finset.sum_mul]
    have hB_nn : 0 ≤ ∑ i : Fin m, ∑ k : Fin r, B i k ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ i : Fin m, (∑ k : Fin r, B i k * y k) ^ 2
        ≤ ∑ i : Fin m, (∑ k : Fin r, B i k ^ 2) * (∑ k : Fin r, y k ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) y
      _ = (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) * (∑ k : Fin r, y k ^ 2) := by
            rw [← Finset.sum_mul]
      _ ≤ (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) *
            ((∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) * (∑ j : Fin n, x j ^ 2)) :=
            mul_le_mul_of_nonneg_left hy_bound hB_nn
      _ = (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) *
            (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) *
            (∑ j : Fin n, x j ^ 2) := by ring

end LoRANorm

/-! ### 3. `L`-Layer `Softplus`-Residual Chain Lipschitz Envelope (`A03 × A17 × A18`) -/

section SoftplusResChain

/-- **A19 Theorem 3 (`L`-Layer `Softplus`-Residual Chain Lipschitz Envelope)**:
Reusing `A17.resChain`, `A17.residual_chain_lipschitz_envelope`, `A18.softplus`, and
`A18.softplus_relu_sandwich_and_deriv`:
For ALL `α : ℝ` (positive, zero, OR negative), ALL `L : ℕ`, and ALL `x, y : ℝ`:
1. Exact product bound:
   `|resChain (fun _ => α) (fun _ => softplus) L x - resChain (fun _ => α) (fun _ => softplus) L y| ≤ (1 + |α|) ^ L * |x - y|`;
2. Exponential envelope:
   `|resChain (fun _ => α) (fun _ => softplus) L x - resChain (fun _ => α) (fun _ => softplus) L y| ≤ Real.exp ((L : ℝ) * |α|) * |x - y|`;
3. Depth-independent `1/L` branch scaling (`α = c / L`, `L ≥ 1`, ANY `c : ℝ`):
   `|resChain (fun _ => c / L) (fun _ => softplus) L x - resChain (fun _ => c / L) (fun _ => softplus) L y| ≤ Real.exp |c| * |x - y|`! -/
theorem softplus_reschain_envelope :
    (∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        (1 + |α|) ^ L * |x - y|) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        Real.exp ((L : ℝ) * |α|) * |x - y|) ∧
    (∀ (c : ℝ) (L : ℕ) (x y : ℝ), 1 ≤ L →
      |resChain (fun _ => c / (L : ℝ)) (fun _ => softplus) L x -
        resChain (fun _ => c / (L : ℝ)) (fun _ => softplus) L y| ≤
        Real.exp |c| * |x - y|) := by
  have hsp_lip : ∀ u v : ℝ, ‖softplus u - softplus v‖ ≤ (1 : ℝ) * ‖u - v‖ := by
    intro u v
    simpa [Real.norm_eq_abs] using softplus_relu_sandwich_and_deriv.2.2.2.2 u v
  have hpow : ∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        (1 + |α|) ^ L * |x - y| := by
    intro α L x y
    by_cases hα : 0 ≤ α
    · have hA17 := (residual_chain_lipschitz_envelope (E := ℝ)
        (fun _ => α) (fun _ => 1) (fun _ => softplus)
        (fun _ => hα) (fun _ => zero_le_one) (fun _ => hsp_lip) x y).1 L
      simpa [Real.norm_eq_abs, abs_of_nonneg hα, Finset.prod_const, Finset.card_range] using hA17
    · induction L with
      | zero => simp [resChain]
      | succ k ih =>
        have hrew : resChain (fun _ => α) (fun _ => softplus) (k + 1) x -
            resChain (fun _ => α) (fun _ => softplus) (k + 1) y =
            (resChain (fun _ => α) (fun _ => softplus) k x -
              resChain (fun _ => α) (fun _ => softplus) k y) +
            α * (softplus (resChain (fun _ => α) (fun _ => softplus) k x) -
              softplus (resChain (fun _ => α) (fun _ => softplus) k y)) := by
          simp only [resChain, smul_eq_mul]; ring
        have hstep : |resChain (fun _ => α) (fun _ => softplus) (k + 1) x -
            resChain (fun _ => α) (fun _ => softplus) (k + 1) y| ≤
            (1 + |α|) * |resChain (fun _ => α) (fun _ => softplus) k x -
              resChain (fun _ => α) (fun _ => softplus) k y| := by
          rw [hrew]
          have htri := abs_add_le
            (resChain (fun _ => α) (fun _ => softplus) k x -
              resChain (fun _ => α) (fun _ => softplus) k y)
            (α * (softplus (resChain (fun _ => α) (fun _ => softplus) k x) -
              softplus (resChain (fun _ => α) (fun _ => softplus) k y)))
          rw [abs_mul] at htri
          have hsl := softplus_relu_sandwich_and_deriv.2.2.2.2
            (resChain (fun _ => α) (fun _ => softplus) k x)
            (resChain (fun _ => α) (fun _ => softplus) k y)
          nlinarith [abs_nonneg α]
        calc |resChain (fun _ => α) (fun _ => softplus) (k + 1) x -
                resChain (fun _ => α) (fun _ => softplus) (k + 1) y|
            ≤ (1 + |α|) * |resChain (fun _ => α) (fun _ => softplus) k x -
                resChain (fun _ => α) (fun _ => softplus) k y| := hstep
          _ ≤ (1 + |α|) * ((1 + |α|) ^ k * |x - y|) :=
                mul_le_mul_of_nonneg_left ih (by linarith [abs_nonneg α])
          _ = (1 + |α|) ^ (k + 1) * |x - y| := by rw [pow_succ']; ring
  have hexp : ∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        Real.exp ((L : ℝ) * |α|) * |x - y| := by
    intro α L x y
    have h1 : (1 + |α|) ^ L ≤ (Real.exp |α|) ^ L :=
      pow_le_pow_left₀ (by linarith [abs_nonneg α]) (by linarith [Real.add_one_le_exp |α|]) L
    rw [← Real.exp_nat_mul] at h1
    exact le_trans (hpow α L x y) (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  refine ⟨hpow, hexp, ?_⟩
  intro c L x y hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hexp (c / (L : ℝ)) L x y
  have hsimp : (L : ℝ) * |c / (L : ℝ)| = |c| := by
    rw [abs_div, abs_of_pos hL_pos]; field_simp [hL_pos.ne']
  rwa [hsimp] at h

end SoftplusResChain

/-! ### 4. Concrete Quantitative Witnesses (`center_lora_softplus_a19_witness`) -/

section Witnesses

/-- **A19 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `ℝ³` centering of `(1, 4, 7)`: `vecMean = 4`, `⟪centerVec x, 1⟫_ℝ = 0`,
   `‖x‖² = 66`, `‖centerVec x‖² = 18`, `66 = 18 + 48`;
2. Rank-1 `2×2` `LoRA` (`B = [[3], [4]]`, `A = [[1, 2]]`):
   at `x = (1, 1)` gives `225 ≤ 250`, and at `x = (1, 2)` achieves exact sharpness `625 = 25 * 5 * 5`;
3. `L = 4, α = 1/4` and `α = -1/4` `Softplus`-residual chain: exact envelope factor `625 / 256`! -/
theorem center_lora_softplus_a19_witness :
    (let x : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 4, 7]
     vecMean x = 4 ∧
     inner ℝ (centerVec x) (onesVec 3) = 0 ∧
     ‖x‖ ^ 2 = 66 ∧
     ‖centerVec x‖ ^ 2 = 18 ∧
     ‖x‖ ^ 2 = ‖centerVec x‖ ^ 2 + 48) ∧
    (let B : Fin 2 → Fin 1 → ℝ := ![![3], ![4]]
     let A : Fin 1 → Fin 2 → ℝ := ![![1, 2]]
     let x₁ : Fin 2 → ℝ := ![1, 1]
     let x₂ : Fin 2 → ℝ := ![1, 2]
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₁ j)) ^ 2 = 225) ∧
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₁ j)) ^ 2 ≤ 250) ∧
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₂ j)) ^ 2 =
       (∑ i : Fin 2, ∑ k : Fin 1, B i k ^ 2) *
         (∑ k : Fin 1, ∑ j : Fin 2, A k j ^ 2) *
         (∑ j : Fin 2, x₂ j ^ 2))) ∧
    (∀ x y : ℝ,
      |resChain (fun _ => (1 / 4 : ℝ)) (fun _ => softplus) 4 x -
        resChain (fun _ => (1 / 4 : ℝ)) (fun _ => softplus) 4 y| ≤ (625 / 256 : ℝ) * |x - y| ∧
      |resChain (fun _ => (-1 / 4 : ℝ)) (fun _ => softplus) 4 x -
        resChain (fun _ => (-1 / 4 : ℝ)) (fun _ => softplus) 4 y| ≤ (625 / 256 : ℝ) * |x - y|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hmean : vecMean x = 4 := by
      unfold vecMean; simp [x, Fin.sum_univ_three]; norm_num
    have horth := (layernorm_center_proj (d := 3) (by norm_num)).2.2.2.1 x
    have hxsq : ‖x‖ ^ 2 = 66 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_three]; norm_num
    have hcsq : ‖centerVec x‖ ^ 2 = 18 := by
      unfold centerVec onesVec
      rw [hmean, EuclideanSpace.norm_sq_eq]
      simp [x, Fin.sum_univ_three]; norm_num
    exact ⟨hmean, horth, hxsq, hcsq, by linarith⟩
  · intro B A x₁ x₂
    have h1_eq : ∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₁ j)) ^ 2 = 225 := by
      simp [B, A, x₁, Fin.sum_univ_two]; norm_num
    have h1_le := (lora_ba_frobenius_submult B A x₁).2
    have hrhs1 : (∑ i : Fin 2, ∑ k : Fin 1, B i k ^ 2) *
        (∑ k : Fin 1, ∑ j : Fin 2, A k j ^ 2) *
        (∑ j : Fin 2, x₁ j ^ 2) = 250 := by
      simp [B, A, x₁, Fin.sum_univ_two]; norm_num
    have h2_eq : ∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₂ j)) ^ 2 =
        (∑ i : Fin 2, ∑ k : Fin 1, B i k ^ 2) *
          (∑ k : Fin 1, ∑ j : Fin 2, A k j ^ 2) *
          (∑ j : Fin 2, x₂ j ^ 2) := by
      simp [B, A, x₂, Fin.sum_univ_two]; norm_num
    exact ⟨h1_eq, by linarith, h2_eq⟩
  · intro x y
    have hp := softplus_reschain_envelope.1 (1 / 4 : ℝ) 4 x y
    have hn := softplus_reschain_envelope.1 (-1 / 4 : ℝ) 4 x y
    have hcp : (1 + |(1 / 4 : ℝ)|) ^ 4 = 625 / 256 := by norm_num
    have hcn : (1 + |(-1 / 4 : ℝ)|) ^ 4 = 625 / 256 := by norm_num
    rw [hcp] at hp
    rw [hcn] at hn
    exact ⟨hp, hn⟩

end Witnesses

end TheoryLab.NNSubRiemannian
