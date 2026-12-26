import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A18SphereSoftplusGQA
import TheoryLab.NNSubRiemannian.A19MeanCenterLoRAAndSoftplusRes
import TheoryLab.NNSubRiemannian.A20RoPEMHAAndVecSoftplus

/-!
# A21 (`A03 × A05 × A09 × A10 × A15 × A17 × A18 × A19 × A20 × O21` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`):
# `LoRA` Multi-Adapter Convex Merging (Pythagorean Diversity Gain), `RoPE + QK-Norm` Infinite-Context Logit Cap & `unitProj × vecSoftplus` Block Envelope

Composes `A18`, `A19`, and `A20` into three unified Transformer-block geometry theorems:

1. **`LoRA` Multi-Adapter Convex Merging (`lora_soup_pythagorean_and_bound`)**:
   - Reuses `A19.lora_ba_frobenius_submult`.
   - For ANY `M, m, r, n : ℕ`, convex weights `w : Fin M → ℝ` (`0 ≤ w_s, ∑ w_s = 1`),
     adapters `(B_s, A_s)`, and input `x : Fin n → ℝ`:
     - Exact Pythagorean variance identity:
       **`∑_s w_s ‖(B_s A_s) x‖² = ‖W̄ x‖² + ∑_s w_s ‖(B_s A_s - W̄) x‖²`**;
     - Strict norm shrinkage / Jensen: `‖W̄ x‖² ≤ ∑_s w_s ‖(B_s A_s) x‖²`;
     - Uniform Frobenius envelope: **`‖W̄ x‖² ≤ (∑_s w_s ‖B_s‖_F² ‖A_s‖_F²) * ‖x‖²`**!

2. **`RoPE + QK-Norm` Combined Scale/Position Invariance & Hard Logit Cap
   (`rope_qknorm_logit_invariance_and_cap`)**:
   - Reuses `A20.ropeApply`, `A20.ropeInner`, `A20.ropeSqNorm`, and `A20.rope_nd_isometry_and_relpos`.
   - For ANY `F : ℕ`, frequencies `ω : Fin F → ℝ`, `γ > 0`, positions `p₁, p₂ : ℝ`, and
     nonzero `q, k : Fin F → ℝ × ℝ`:
     - Bilateral positive-scale AND absolute-position invariance:
       **`ropeCosLogit γ ω p₁ p₂ (a • q) (b • k) = ropeCosLogit γ ω (p₁ - p₂) 0 q k`** (`a, b > 0`);
     - Context-length-independent hard Cauchy–Schwarz cap: **`|ropeCosLogit γ ω p₁ p₂ q k| ≤ γ`**!

3. **`unitProj × vecSoftplus` Transformer Block Lipschitz Envelope (`unitproj_vecsoftplus_block_envelope`)**:
   - Composes `A18.hilbert_unit_sphere_lip` with `A20.coord_softplus_reschain_hilbert`.
   - For ANY `d, L : ℕ`, `α : ℝ`, and `1 ≤ ‖x‖, 1 ≤ ‖y‖` in `EuclideanSpace ℝ (Fin d)`:
     **`‖resChain α vecSoftplus L (unitProj x) - resChain α vecSoftplus L (unitProj y)‖ ≤ (1 + |α|)^L * ‖x - y‖ ≤ exp(L * |α|) * ‖x - y‖`**!

4. **Concrete Quantitative Witnesses (`soup_ropeattn_block_a21_witness`)**:
   - 2-adapter `2×2` `LoRA` soup: exact Pythagorean **`4 = 2 + 2`**;
   - `F = 2` `RoPE + QK-Norm` invariance & cap `≤ 1`;
   - `ℝ³` `unitProj + vecSoftplus` `L = 2, α = 1/2` bound **`9 / 4`**.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `LoRA` Multi-Adapter Convex Merging (`A10 × A19 × D14`) -/

section LoRASoup

/-- Forward action `(B A) x` of a rank-`r` LoRA adapter. -/
def loraAct {m r n : ℕ} (B : Fin m → Fin r → ℝ) (A : Fin r → Fin n → ℝ)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ k : Fin r, B i k * (∑ j : Fin n, A k j * x j)

/-- Convexly merged (`Model Soup`) LoRA adapter output `∑_s w_s (B_s A_s) x`. -/
def loraSoupAct {M m r n : ℕ} (w : Fin M → ℝ)
    (B : Fin M → Fin m → Fin r → ℝ) (A : Fin M → Fin r → Fin n → ℝ)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ s : Fin M, w s * loraAct (B s) (A s) x i

/-- **A21 Theorem 1 (`LoRA` Multi-Adapter Convex Merging: Pythagorean Diversity & Frobenius Bound)**:
Reusing `A19.lora_ba_frobenius_submult`, for ANY `M, m, r, n : ℕ`, convex weights
`w : Fin M → ℝ` (`0 ≤ w_s, ∑ w_s = 1`), adapters `(B_s, A_s)`, and input `x : Fin n → ℝ`:
1. Exact Pythagorean diversity identity:
   `∑_s w_s * ∑_i (loraAct (B_s) (A_s) x i)² = ∑_i (loraSoupAct w B A x i)² + ∑_s w_s * ∑_i (loraAct (B_s) (A_s) x i - loraSoupAct w B A x i)²`;
2. Jensen contraction: `∑_i (loraSoupAct w B A x i)² ≤ ∑_s w_s * ∑_i (loraAct (B_s) (A_s) x i)²`;
3. Uniform Frobenius envelope:
   `∑_i (loraSoupAct w B A x i)² ≤ (∑_s w_s * (∑_{i,k} B_s(i,k)²) * (∑_{k,j} A_s(k,j)²)) * (∑_j x_j²)`! -/
theorem lora_soup_pythagorean_and_bound {M m r n : ℕ}
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (B : Fin M → Fin m → Fin r → ℝ) (A : Fin M → Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
      (∑ i : Fin m, loraSoupAct w B A x i ^ 2) +
        ∑ s : Fin M, w s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2) ∧
    (∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      ∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2) ∧
    (∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      (∑ s : Fin M, w s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2)) := by
  have hpyth_coord : ∀ i : Fin m,
      ∑ s : Fin M, w s * loraAct (B s) (A s) x i ^ 2 =
        loraSoupAct w B A x i ^ 2 +
          ∑ s : Fin M, w s * (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 := by
    intro i
    set μ : ℝ := loraSoupAct w B A x i
    have hpt : ∀ s : Fin M, w s * loraAct (B s) (A s) x i ^ 2 =
        w s * μ ^ 2 + 2 * μ * (w s * (loraAct (B s) (A s) x i - μ)) +
          w s * (loraAct (B s) (A s) x i - μ) ^ 2 := fun s => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsw, one_mul,
      ← Finset.mul_sum]
    have hcross : ∑ s : Fin M, w s * (loraAct (B s) (A s) x i - μ) = 0 := by
      have : ∀ s : Fin M, w s * (loraAct (B s) (A s) x i - μ) =
          w s * loraAct (B s) (A s) x i - w s * μ := fun s => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsw, one_mul]
      change μ - μ = 0; ring
    rw [hcross, mul_zero, add_zero]
  have hpyth : ∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
      (∑ i : Fin m, loraSoupAct w B A x i ^ 2) +
        ∑ s : Fin M, w s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 := by
    have hswap1 : ∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
        ∑ i : Fin m, ∑ s : Fin M, w s * loraAct (B s) (A s) x i ^ 2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hswap2 : ∑ s : Fin M, w s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 =
        ∑ i : Fin m, ∑ s : Fin M,
          w s * (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap1, hswap2]
    simp_rw [hpyth_coord]
    rw [Finset.sum_add_distrib]
  have hvar_nn : 0 ≤ ∑ s : Fin M, w s * ∑ i : Fin m,
      (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hjen : ∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      ∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 := by linarith
  have hfrob : ∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      (∑ s : Fin M, w s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2) := by
    have hbound : ∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 ≤
        ∑ s : Fin M, w s *
          ((∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
            (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2) *
            (∑ j : Fin n, x j ^ 2)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (lora_ba_frobenius_submult (B s) (A s) x).2 (hw0 s)
    have hrhs : ∑ s : Fin M, w s *
          ((∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
            (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2) *
            (∑ j : Fin n, x j ^ 2)) =
        (∑ s : Fin M, w s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  exact ⟨hpyth, hjen, hfrob⟩

end LoRASoup

/-! ### 2. `RoPE + QK-Norm` Combined Scale/Position Invariance & Hard Logit Cap -/

section RoPEQKNorm

/-- Scale-positive action `a • v` on `F` 2D RoPE pairs. -/
def ropeScale {F : ℕ} (a : ℝ) (v : Fin F → ℝ × ℝ) (j : Fin F) : ℝ × ℝ :=
  (a * (v j).1, a * (v j).2)

/-- Combined `RoPE + QK-Norm` cosine attention logit. -/
noncomputable def ropeCosLogit {F : ℕ} (γ : ℝ) (ω : Fin F → ℝ) (p₁ p₂ : ℝ)
    (q k : Fin F → ℝ × ℝ) : ℝ :=
  γ * (ropeInner (ropeApply ω p₁ q) (ropeApply ω p₂ k) /
    (Real.sqrt (ropeSqNorm q) * Real.sqrt (ropeSqNorm k)))

/-- **A21 Theorem 2 (`RoPE + QK-Norm` Scale/Position Invariance & Context-Free Logit Cap)**:
Reusing `A20.ropeApply`, `A20.ropeInner`, `A20.ropeSqNorm`, and `A20.rope_nd_isometry_and_relpos`:
For ANY `F : ℕ`, frequencies `ω : Fin F → ℝ`, `γ > 0`, positions `p₁, p₂ : ℝ`, and nonzero
`q, k : Fin F → ℝ × ℝ` (`0 < ropeSqNorm q, 0 < ropeSqNorm k`):
1. Bilateral positive-scale AND absolute-position invariance:
   `ropeCosLogit γ ω p₁ p₂ (ropeScale a q) (ropeScale b k) = ropeCosLogit γ ω (p₁ - p₂) 0 q k`;
2. Context-length-independent hard Cauchy–Schwarz cap: **`|ropeCosLogit γ ω p₁ p₂ q k| ≤ γ`**! -/
theorem rope_qknorm_logit_invariance_and_cap {F : ℕ} (ω : Fin F → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p₁ p₂ : ℝ) (q k : Fin F → ℝ × ℝ)
    (hq : 0 < ropeSqNorm q) (hk : 0 < ropeSqNorm k) :
    (∀ a b : ℝ, 0 < a → 0 < b →
      ropeCosLogit γ ω p₁ p₂ (ropeScale a q) (ropeScale b k) =
        ropeCosLogit γ ω (p₁ - p₂) 0 q k) ∧
    |ropeCosLogit γ ω p₁ p₂ q k| ≤ γ := by
  have hr := rope_nd_isometry_and_relpos ω
  have hsq_scale : ∀ (a : ℝ) (v : Fin F → ℝ × ℝ), ropeSqNorm (ropeScale a v) = a ^ 2 * ropeSqNorm v := by
    intro a v; unfold ropeSqNorm ropeScale
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hcs_rope : ∀ u v : Fin F → ℝ × ℝ,
      |ropeInner u v| ≤ Real.sqrt (ropeSqNorm u) * Real.sqrt (ropeSqNorm v) := by
    intro u v
    let fu : Fin F ⊕ Fin F → ℝ := Sum.elim (fun j => (u j).1) (fun j => (u j).2)
    let fv : Fin F ⊕ Fin F → ℝ := Sum.elim (fun j => (v j).1) (fun j => (v j).2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin F ⊕ Fin F)) fu fv
    have hlhs : ∑ x : Fin F ⊕ Fin F, fu x * fv x = ropeInner u v := by
      rw [Fintype.sum_sum_type]; simp [fu, fv, ropeInner, ← Finset.sum_add_distrib]
    have hru : ∑ x : Fin F ⊕ Fin F, fu x ^ 2 = ropeSqNorm u := by
      rw [Fintype.sum_sum_type]; simp [fu, ropeSqNorm, ← Finset.sum_add_distrib]
    have hrv : ∑ x : Fin F ⊕ Fin F, fv x ^ 2 = ropeSqNorm v := by
      rw [Fintype.sum_sum_type]; simp [fv, ropeSqNorm, ← Finset.sum_add_distrib]
    rw [hlhs, hru, hrv] at hcs
    have hnn_u : 0 ≤ ropeSqNorm u := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn_v : 0 ≤ ropeSqNorm v := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq_rhs : (Real.sqrt (ropeSqNorm u) * Real.sqrt (ropeSqNorm v)) ^ 2 =
        ropeSqNorm u * ropeSqNorm v := by
      rw [mul_pow, Real.sq_sqrt hnn_u, Real.sq_sqrt hnn_v]
    have hsq_lhs : |ropeInner u v| ^ 2 = ropeInner u v ^ 2 := sq_abs _
    nlinarith [abs_nonneg (ropeInner u v),
      mul_nonneg (Real.sqrt_nonneg (ropeSqNorm u)) (Real.sqrt_nonneg (ropeSqNorm v))]
  refine ⟨?_, ?_⟩
  · intro a b ha hb
    unfold ropeCosLogit
    rw [hr.2.2.2.2 p₁ p₂ (ropeScale a q) (ropeScale b k),
      hr.2.2.2.2 (p₁ - p₂) 0 q k, sub_zero]
    have hnum : ropeInner (ropeApply ω (p₁ - p₂) (ropeScale a q)) (ropeScale b k) =
        (a * b) * ropeInner (ropeApply ω (p₁ - p₂) q) k := by
      unfold ropeInner ropeApply ropeScale
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hdq : Real.sqrt (ropeSqNorm (ropeScale a q)) = a * Real.sqrt (ropeSqNorm q) := by
      rw [hsq_scale, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    have hdk : Real.sqrt (ropeSqNorm (ropeScale b k)) = b * Real.sqrt (ropeSqNorm k) := by
      rw [hsq_scale, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    rw [hnum, hdq, hdk]
    congr 1
    field_simp [ha.ne', hb.ne', (Real.sqrt_pos.mpr hq).ne', (Real.sqrt_pos.mpr hk).ne']
  · unfold ropeCosLogit
    have hden_pos : 0 < Real.sqrt (ropeSqNorm q) * Real.sqrt (ropeSqNorm k) :=
      mul_pos (Real.sqrt_pos.mpr hq) (Real.sqrt_pos.mpr hk)
    rw [abs_mul, abs_of_pos hγ, abs_div, abs_of_pos hden_pos]
    have hcs := hcs_rope (ropeApply ω p₁ q) (ropeApply ω p₂ k)
    rw [hr.1 p₁ q, hr.1 p₂ k] at hcs
    have hdiv : |ropeInner (ropeApply ω p₁ q) (ropeApply ω p₂ k)| /
        (Real.sqrt (ropeSqNorm q) * Real.sqrt (ropeSqNorm k)) ≤ 1 :=
      (div_le_one hden_pos).mpr hcs
    nlinarith

end RoPEQKNorm

/-! ### 3. `unitProj × vecSoftplus` Transformer Block Envelope (`A18 × A20`) -/

section BlockEnvelope

/-- **A21 Theorem 3 (`unitProj × vecSoftplus` Transformer Block Lipschitz Envelope)**:
Composing `A18.hilbert_unit_sphere_lip` with `A20.coord_softplus_reschain_hilbert`:
Over ANY dimension `d : ℕ`, depth `L : ℕ`, branch scaling `α : ℝ`, and `x, y ∈ EuclideanSpace ℝ (Fin d)`
with `1 ≤ ‖x‖` and `1 ≤ ‖y‖`:
1. `‖resChain α vecSoftplus L (unitProj x) - resChain α vecSoftplus L (unitProj y)‖ ≤ (1 + |α|)^L * ‖x - y‖`;
2. `‖resChain α vecSoftplus L (unitProj x) - resChain α vecSoftplus L (unitProj y)‖ ≤ exp (L * |α|) * ‖x - y‖`. -/
theorem unitproj_vecsoftplus_block_envelope {d : ℕ} (α : ℝ) (L : ℕ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj x) -
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj y)‖ ≤
      (1 + |α|) ^ L * ‖x - y‖ ∧
    ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj x) -
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj y)‖ ≤
      Real.exp ((L : ℝ) * |α|) * ‖x - y‖ := by
  have hsp := (hilbert_unit_sphere_lip (E := EuclideanSpace ℝ (Fin d)) hx hy).2.2.2
  have hv := coord_softplus_reschain_hilbert (d := d)
  have hpow : (0 : ℝ) ≤ (1 + |α|) ^ L := pow_nonneg (by linarith [abs_nonneg α]) L
  refine ⟨le_trans (hv.2.1 α L (unitProj x) (unitProj y))
      (mul_le_mul_of_nonneg_left hsp hpow),
    le_trans (hv.2.2.1 α L (unitProj x) (unitProj y))
      (mul_le_mul_of_nonneg_left hsp (Real.exp_pos _).le)⟩

end BlockEnvelope

/-! ### 4. Concrete Quantitative Witnesses (`soup_ropeattn_block_a21_witness`) -/

section Witnesses

/-- **A21 Theorem 4 (Concrete Quantitative Witnesses)**:
1. 2-adapter `2×2` `LoRA` soup (`w = (1/2, 1/2)`, outputs `(2, 0)` and `(0, 2)`): exact Pythagorean
   **`4 = 2 + 2`**;
2. `F = 2` `RoPE + QK-Norm` bilateral scale+position invariance & hard cap **`≤ 1`**;
3. `ℝ³` `unitProj + vecSoftplus` `L = 2, α = 1/2` bound **`9 / 4`**! -/
theorem soup_ropeattn_block_a21_witness :
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let B : Fin 2 → Fin 2 → Fin 1 → ℝ := fun s i _ => if s = i then 1 else 0
     let A : Fin 2 → Fin 1 → Fin 2 → ℝ := fun s _ j => if s = j then 2 else 0
     let x : Fin 2 → ℝ := ![1, 1]
     ∑ s : Fin 2, w s * ∑ i : Fin 2, loraAct (B s) (A s) x i ^ 2 = 4 ∧
     ∑ i : Fin 2, loraSoupAct w B A x i ^ 2 = 2 ∧
     ∑ s : Fin 2, w s * ∑ i : Fin 2, (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 = 2) ∧
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let k : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeCosLogit 1 ω 3 1 (ropeScale 5 q) (ropeScale 7 k) = ropeCosLogit 1 ω 2 0 q k ∧
     |ropeCosLogit 1 ω 3 1 q k| ≤ 1) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ → 1 ≤ ‖y‖ →
      ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj x) -
        resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj y)‖ ≤
        (9 / 4 : ℝ) * ‖x - y‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w B A x
    have h1 : ∑ s : Fin 2, w s * ∑ i : Fin 2, loraAct (B s) (A s) x i ^ 2 = 4 := by
      simp [w, loraAct, B, A, x, Fin.sum_univ_two]; norm_num
    have h2 : ∑ i : Fin 2, loraSoupAct w B A x i ^ 2 = 2 := by
      simp [loraSoupAct, loraAct, w, B, A, x, Fin.sum_univ_two]; norm_num
    have hpyth := (lora_soup_pythagorean_and_bound w
      (fun s => by fin_cases s <;> norm_num [w])
      (by simp [w, Fin.sum_univ_two]; norm_num) B A x).1
    exact ⟨h1, h2, by linarith⟩
  · intro ω q k
    have hq : 0 < ropeSqNorm q := by unfold ropeSqNorm; simp [q, Fin.sum_univ_two]; norm_num
    have hk : 0 < ropeSqNorm k := by unfold ropeSqNorm; simp [k, Fin.sum_univ_two]; norm_num
    have hr := rope_qknorm_logit_invariance_and_cap ω (γ := 1) (by norm_num) 3 1 q k hq hk
    have hinv := hr.1 5 7 (by norm_num) (by norm_num)
    norm_num at hinv
    exact ⟨hinv, hr.2⟩
  · intro x y hx hy
    have h := (unitproj_vecsoftplus_block_envelope (d := 3) (1 / 2 : ℝ) 2 hx hy).1
    have hc : (1 + |(1 / 2 : ℝ)|) ^ 2 = 9 / 4 := by norm_num
    rwa [hc] at h

end Witnesses

end TheoryLab.NNSubRiemannian
