import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A17ResCosAttnAndConv1D
import TheoryLab.NNSubRiemannian.A18SphereSoftplusGQA
import TheoryLab.NNSubRiemannian.A19MeanCenterLoRAAndSoftplusRes

/-!
# A20 (`A01 × A03 × A05 × A10 × A15 × A17 × A18 × A19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **20th `A` Milestone**):
# `F`-Pair `RoPE` Orthogonal Group Isometry, `MHA` Output-Projection × `LayerNorm` Centering Bound & `d`-Dimensional `Softplus`-Residual Envelope

Formalizes three high-dimensional architecture geometry theorems upgrading `A05`, `A09`, and `A19`:

1. **`F`-Pair `RoPE` (`SO(2)^F`) Exact Isometry, Group Law & Relative-Position Invariance
   (`rope_nd_isometry_and_relpos`)**:
   - For ANY `F : ℕ`, frequencies `ω : Fin F → ℝ`, and positions `p₁, p₂ : ℝ`, defines `ropeApply ω p v`,
     `ropeSqNorm v`, and `ropeInner q k`.
   - Proves exact norm preservation (`ropeSqNorm (ropeApply ω p v) = ropeSqNorm v`),
     identity & additive group law (`ropeApply ω p₁ (ropeApply ω p₂ v) = ropeApply ω (p₁ + p₂) v`,
     inverse `-p`), AND exact relative-position inner-product invariance:
     **`ropeInner (ropeApply ω p₁ q) (ropeApply ω p₂ k) = ropeInner (ropeApply ω (p₁ - p₂) q) k`**!

2. **`Multi-Head` Concat-Projection × `A19.centerVec` Norm Bound (`mha_concat_and_center_bound`)**:
   - Reuses `A19.centerVec` and `A19.layernorm_center_proj`.
   - For ANY `d, H, dh : ℕ` (`1 ≤ d`), output matrix `W_O : Fin d → Fin H → Fin dh → ℝ`, and
     head outputs `z : Fin H → Fin dh → ℝ`:
     **`‖centerVec (concatProj W_O z)‖² ≤ ‖concatProj W_O z‖² ≤ (∑_{i,h,j} W_O(i,h,j)²) * (∑_{h,j} z(h,j)²)`**!

3. **`d`-Dimensional `Softplus`-Residual Chain Envelope (`coord_softplus_reschain_hilbert`)**:
   - Upgrades `A19.softplus_reschain_envelope` from 1D scalar `ℝ` to ANY `d`-dimensional
     `EuclideanSpace ℝ (Fin d)`!
   - Reusing `A17.resChain`, `A17.residual_chain_lipschitz_envelope`, `A18.softplus`, and
     `A18.softplus_relu_sandwich_and_deriv`, proves coordinatewise `vecSoftplus` is globally
     `1`-Lipschitz and for ALL `α : ℝ` (positive, zero, OR negative), ALL `L : ℕ`, and ALL `x, y`:
     - **`‖resChain (fun _ => α) (fun _ => vecSoftplus) L x - resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤ (1 + |α|) ^ L * ‖x - y‖`**;
     - Exponential envelope **`≤ exp (L * |α|) * ‖x - y‖`**;
     - Depth-independent `1/L` branch scaling (`α = c / L`, `1 ≤ L`): **`≤ exp |c| * ‖x - y‖`**!

4. **Concrete Quantitative Witnesses (`rope_mha_vsp_a20_witness`)**:
   - `F = 2` `RoPE` exact norm preservation & relative-position shift (`ω = (1, 2), p₁ = 3, p₂ = 1`);
   - `H = 2, dh = 2, d = 2` `MHA` concat-projection + `A19.centerVec` strict energy bound;
   - `ℝ³` `L = 3, α = -1/2` `vecSoftplus`-residual bound **`27 / 8`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `F`-Pair `RoPE` (`SO(2)^F`) Exact Isometry, Group Law & Relative-Position Invariance -/

section RoPEGroup

/-- Rotary position embedding `SO(2)^F` acting on `F` 2D frequency pairs. -/
noncomputable def ropeApply {F : ℕ} (ω : Fin F → ℝ) (pos : ℝ) (v : Fin F → ℝ × ℝ) (k : Fin F) :
    ℝ × ℝ :=
  (Real.cos (pos * ω k) * (v k).1 - Real.sin (pos * ω k) * (v k).2,
   Real.sin (pos * ω k) * (v k).1 + Real.cos (pos * ω k) * (v k).2)

/-- Squared Euclidean norm on `F` 2D RoPE pairs. -/
def ropeSqNorm {F : ℕ} (v : Fin F → ℝ × ℝ) : ℝ :=
  ∑ k : Fin F, ((v k).1 ^ 2 + (v k).2 ^ 2)

/-- Euclidean inner product on `F` 2D RoPE pairs. -/
def ropeInner {F : ℕ} (q k : Fin F → ℝ × ℝ) : ℝ :=
  ∑ j : Fin F, ((q j).1 * (k j).1 + (q j).2 * (k j).2)

/-- **A20 Theorem 1 (`F`-Pair `RoPE` Exact Isometry, Group Law & Relative-Position Invariance)**:
For ANY `F : ℕ` and frequencies `ω : Fin F → ℝ`:
1. Exact norm preservation: `ropeSqNorm (ropeApply ω p v) = ropeSqNorm v`;
2. Identity: `ropeApply ω 0 v = v`;
3. Additive group law: `ropeApply ω p₁ (ropeApply ω p₂ v) = ropeApply ω (p₁ + p₂) v`;
4. Exact inverse: `ropeApply ω (-p) (ropeApply ω p v) = v`;
5. Exact relative-position inner-product invariance:
   **`ropeInner (ropeApply ω p₁ q) (ropeApply ω p₂ k) = ropeInner (ropeApply ω (p₁ - p₂) q) k`**! -/
theorem rope_nd_isometry_and_relpos {F : ℕ} (ω : Fin F → ℝ) :
    (∀ (p : ℝ) (v : Fin F → ℝ × ℝ), ropeSqNorm (ropeApply ω p v) = ropeSqNorm v) ∧
    (∀ v : Fin F → ℝ × ℝ, ropeApply ω 0 v = v) ∧
    (∀ (p₁ p₂ : ℝ) (v : Fin F → ℝ × ℝ),
      ropeApply ω p₁ (ropeApply ω p₂ v) = ropeApply ω (p₁ + p₂) v) ∧
    (∀ (p : ℝ) (v : Fin F → ℝ × ℝ), ropeApply ω (-p) (ropeApply ω p v) = v) ∧
    (∀ (p₁ p₂ : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner (ropeApply ω p₁ q) (ropeApply ω p₂ k) = ropeInner (ropeApply ω (p₁ - p₂) q) k) := by
  have hid : ∀ v : Fin F → ℝ × ℝ, ropeApply ω 0 v = v := by
    intro v; funext j; unfold ropeApply; simp
  have hcomp : ∀ (p₁ p₂ : ℝ) (v : Fin F → ℝ × ℝ),
      ropeApply ω p₁ (ropeApply ω p₂ v) = ropeApply ω (p₁ + p₂) v := by
    intro p₁ p₂ v; funext j; unfold ropeApply
    have hadd : (p₁ + p₂) * ω j = p₁ * ω j + p₂ * ω j := by ring
    ext
    · simp only [hadd, Real.cos_add, Real.sin_add]; ring
    · simp only [hadd, Real.cos_add, Real.sin_add]; ring
  have hinv : ∀ (p : ℝ) (v : Fin F → ℝ × ℝ), ropeApply ω (-p) (ropeApply ω p v) = v := by
    intro p v; rw [hcomp, neg_add_cancel, hid]
  refine ⟨?_, hid, hcomp, hinv, ?_⟩
  · intro p v; unfold ropeSqNorm ropeApply
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsc := Real.sin_sq_add_cos_sq (p * ω j)
    nlinarith
  · intro p₁ p₂ q k; unfold ropeInner ropeApply
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (p₁ - p₂) * ω j = p₁ * ω j - p₂ * ω j := by ring
    simp only [hsub, Real.cos_sub, Real.sin_sub]
    ring

end RoPEGroup

/-! ### 2. `Multi-Head` Concat-Projection × `A19.centerVec` Norm Bound -/

section MHAConcat

/-- Multi-head attention output projection `concatProj W_O z ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def concatProj {d H dh : ℕ}
    (W_O : Fin d → Fin H → Fin dh → ℝ) (z : Fin H → Fin dh → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => ∑ h : Fin H, ∑ j : Fin dh, W_O i h j * z h j)

/-- **A20 Theorem 2 (`MHA` Concat-Projection × `A19.centerVec` Norm Bound)**:
Reusing `A19.centerVec` and `A19.layernorm_center_proj`, for ANY `d, H, dh : ℕ` (`1 ≤ d`),
output projection `W_O : Fin d → Fin H → Fin dh → ℝ`, and head values `z : Fin H → Fin dh → ℝ`:
`‖centerVec (concatProj W_O z)‖² ≤ ‖concatProj W_O z‖²` AND
`‖concatProj W_O z‖² ≤ (∑_{i,h,j} W_O(i,h,j)²) * (∑_{h,j} z(h,j)²)`. -/
theorem mha_concat_and_center_bound {d H dh : ℕ} (hd : 1 ≤ d)
    (W_O : Fin d → Fin H → Fin dh → ℝ) (z : Fin H → Fin dh → ℝ) :
    ‖centerVec (concatProj W_O z)‖ ^ 2 ≤ ‖concatProj W_O z‖ ^ 2 ∧
    ‖concatProj W_O z‖ ^ 2 ≤
      (∑ i : Fin d, ∑ h : Fin H, ∑ j : Fin dh, W_O i h j ^ 2) *
        (∑ h : Fin H, ∑ j : Fin dh, z h j ^ 2) := by
  have hpyth := (layernorm_center_proj hd).2.2.2.2.1 (concatProj W_O z)
  have hcenter : ‖centerVec (concatProj W_O z)‖ ^ 2 ≤ ‖concatProj W_O z‖ ^ 2 := by
    have hnn : 0 ≤ (d : ℝ) * (vecMean (concatProj W_O z)) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)
    linarith
  have hcs_row : ∀ i : Fin d,
      (∑ h : Fin H, ∑ j : Fin dh, W_O i h j * z h j) ^ 2 ≤
        (∑ h : Fin H, ∑ j : Fin dh, W_O i h j ^ 2) *
          (∑ h : Fin H, ∑ j : Fin dh, z h j ^ 2) := by
    intro i
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin H × Fin dh))
      (fun hj => W_O i hj.1 hj.2) (fun hj => z hj.1 hj.2)
    simpa only [Fintype.sum_prod_type] using h1
  have hnorm : ‖concatProj W_O z‖ ^ 2 ≤
      (∑ i : Fin d, ∑ h : Fin H, ∑ j : Fin dh, W_O i h j ^ 2) *
        (∑ h : Fin H, ∑ j : Fin dh, z h j ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(concatProj W_O z) i‖ ^ 2
        = ∑ i : Fin d, (∑ h : Fin H, ∑ j : Fin dh, W_O i h j * z h j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [concatProj, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin d,
            (∑ h : Fin H, ∑ j : Fin dh, W_O i h j ^ 2) *
              (∑ h : Fin H, ∑ j : Fin dh, z h j ^ 2) :=
            Finset.sum_le_sum fun i _ => hcs_row i
      _ = (∑ i : Fin d, ∑ h : Fin H, ∑ j : Fin dh, W_O i h j ^ 2) *
            (∑ h : Fin H, ∑ j : Fin dh, z h j ^ 2) :=
            (Finset.sum_mul _ _ _).symm
  exact ⟨hcenter, hnorm⟩

end MHAConcat

/-! ### 3. `d`-Dimensional `Softplus`-Residual Chain Envelope (`A03 × A17 × A18 × A19`) -/

section VecSoftplusRes

/-- Coordinatewise `softplus` activation on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecSoftplus {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => softplus (x i))

/-- **A20 Theorem 3 (`d`-Dimensional `Softplus`-Residual Chain Envelope)**:
Upgrades `A19.softplus_reschain_envelope` to ANY `d : ℕ` on `EuclideanSpace ℝ (Fin d)`,
reusing `A17.resChain`, `A17.residual_chain_lipschitz_envelope`, `A18.softplus`, and
`A18.softplus_relu_sandwich_and_deriv`:
1. Coordinatewise `1`-Lipschitzness: `‖vecSoftplus x - vecSoftplus y‖ ≤ ‖x - y‖`;
2. Exact product bound for ALL `α : ℝ` (pos, zero, OR negative) and ALL `L : ℕ`:
   `‖resChain (fun _ => α) (fun _ => vecSoftplus) L x - resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤ (1 + |α|) ^ L * ‖x - y‖`;
3. Exponential envelope: `≤ exp (L * |α|) * ‖x - y‖`;
4. Depth-independent `1/L` branch scaling (`α = c / L`, `1 ≤ L`): `≤ exp |c| * ‖x - y‖`! -/
theorem coord_softplus_reschain_hilbert {d : ℕ} :
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖vecSoftplus x - vecSoftplus y‖ ≤ ‖x - y‖) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        (1 + |α|) ^ L * ‖x - y‖) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        Real.exp ((L : ℝ) * |α|) * ‖x - y‖) ∧
    (∀ (c : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)), 1 ≤ L →
      ‖resChain (fun _ => c / (L : ℝ)) (fun _ => vecSoftplus) L x -
        resChain (fun _ => c / (L : ℝ)) (fun _ => vecSoftplus) L y‖ ≤
        Real.exp |c| * ‖x - y‖) := by
  have h1d := softplus_relu_sandwich_and_deriv.2.2.2.2
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖vecSoftplus x - vecSoftplus y‖ ≤ ‖x - y‖ := by
    intro x y
    have hsq : ‖vecSoftplus x - vecSoftplus y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |softplus (x i) - softplus (y i)| ≤ |x i - y i| := h1d (x i) (y i)
      change ‖softplus (x i) - softplus (y i)‖ ^ 2 ≤ ‖x i - y i‖ ^ 2
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (softplus (x i) - softplus (y i)), abs_nonneg (x i - y i)]
    nlinarith [norm_nonneg (vecSoftplus x - vecSoftplus y), norm_nonneg (x - y)]
  have hpow : ∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        (1 + |α|) ^ L * ‖x - y‖ := by
    intro α L x y
    by_cases hα : 0 ≤ α
    · have hA17 := (residual_chain_lipschitz_envelope (E := EuclideanSpace ℝ (Fin d))
        (fun _ => α) (fun _ => 1) (fun _ => vecSoftplus)
        (fun _ => hα) (fun _ => zero_le_one)
        (fun _ u v => by simpa only [one_mul] using hlip u v) x y).1 L
      simpa [abs_of_nonneg hα, Finset.prod_const, Finset.card_range] using hA17
    · induction L with
      | zero => simp [resChain]
      | succ k ih =>
        have hrew : resChain (fun _ => α) (fun _ => vecSoftplus) (k + 1) x -
            resChain (fun _ => α) (fun _ => vecSoftplus) (k + 1) y =
            (resChain (fun _ => α) (fun _ => vecSoftplus) k x -
              resChain (fun _ => α) (fun _ => vecSoftplus) k y) +
            α • (vecSoftplus (resChain (fun _ => α) (fun _ => vecSoftplus) k x) -
              vecSoftplus (resChain (fun _ => α) (fun _ => vecSoftplus) k y)) := by
          simp only [resChain, smul_sub]; abel
        have hstep : ‖resChain (fun _ => α) (fun _ => vecSoftplus) (k + 1) x -
            resChain (fun _ => α) (fun _ => vecSoftplus) (k + 1) y‖ ≤
            (1 + |α|) * ‖resChain (fun _ => α) (fun _ => vecSoftplus) k x -
              resChain (fun _ => α) (fun _ => vecSoftplus) k y‖ := by
          rw [hrew]
          have htri := norm_add_le
            (resChain (fun _ => α) (fun _ => vecSoftplus) k x -
              resChain (fun _ => α) (fun _ => vecSoftplus) k y)
            (α • (vecSoftplus (resChain (fun _ => α) (fun _ => vecSoftplus) k x) -
              vecSoftplus (resChain (fun _ => α) (fun _ => vecSoftplus) k y)))
          rw [norm_smul, Real.norm_eq_abs] at htri
          have hsl := hlip
            (resChain (fun _ => α) (fun _ => vecSoftplus) k x)
            (resChain (fun _ => α) (fun _ => vecSoftplus) k y)
          nlinarith [abs_nonneg α]
        calc ‖resChain (fun _ => α) (fun _ => vecSoftplus) (k + 1) x -
                resChain (fun _ => α) (fun _ => vecSoftplus) (k + 1) y‖
            ≤ (1 + |α|) * ‖resChain (fun _ => α) (fun _ => vecSoftplus) k x -
                resChain (fun _ => α) (fun _ => vecSoftplus) k y‖ := hstep
          _ ≤ (1 + |α|) * ((1 + |α|) ^ k * ‖x - y‖) :=
                mul_le_mul_of_nonneg_left ih (by linarith [abs_nonneg α])
          _ = (1 + |α|) ^ (k + 1) * ‖x - y‖ := by rw [pow_succ']; ring
  have hexp : ∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        Real.exp ((L : ℝ) * |α|) * ‖x - y‖ := by
    intro α L x y
    have h1 : (1 + |α|) ^ L ≤ (Real.exp |α|) ^ L :=
      pow_le_pow_left₀ (by linarith [abs_nonneg α]) (by linarith [Real.add_one_le_exp |α|]) L
    rw [← Real.exp_nat_mul] at h1
    exact le_trans (hpow α L x y) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  refine ⟨hlip, hpow, hexp, ?_⟩
  intro c L x y hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hexp (c / (L : ℝ)) L x y
  have hsimp : (L : ℝ) * |c / (L : ℝ)| = |c| := by
    rw [abs_div, abs_of_pos hL_pos]; field_simp [hL_pos.ne']
  rwa [hsimp] at h

end VecSoftplusRes

/-! ### 4. Concrete Quantitative Witnesses (`rope_mha_vsp_a20_witness`) -/

section Witnesses

/-- **A20 Theorem 4 (Concrete Quantitative Witnesses — 20th `A` Milestone!)**:
1. `F = 2` `RoPE` (`ω = (1, 2), p₁ = 3, p₂ = 1`): exact norm preservation & relative-position shift;
2. `H = 2, dh = 2, d = 2` `MHA` concat-projection + `A19.centerVec` norm bound (`≤ ‖W_O‖_F² * ‖z‖_F²`);
3. `ℝ³` `L = 3, α = -1/2` `vecSoftplus`-residual bound **`27 / 8`**! -/
theorem rope_mha_vsp_a20_witness :
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let k : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeSqNorm (ropeApply ω 3 q) = 30 ∧
     ropeInner (ropeApply ω 3 q) (ropeApply ω 1 k) = ropeInner (ropeApply ω 2 q) k) ∧
    (let W_O : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i h j =>
       if i = h then (if j = 0 then 1 else 0) else 0
     let z : Fin 2 → Fin 2 → ℝ := fun h j => if j = 0 then (if h = 0 then 2 else 4) else 0
     ‖centerVec (concatProj W_O z)‖ ^ 2 = 2 ∧
     ‖concatProj W_O z‖ ^ 2 = 20 ∧
     ‖centerVec (concatProj W_O z)‖ ^ 2 ≤
       (∑ i : Fin 2, ∑ h : Fin 2, ∑ j : Fin 2, W_O i h j ^ 2) *
         (∑ h : Fin 2, ∑ j : Fin 2, z h j ^ 2)) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3),
      ‖resChain (fun _ => (-1 / 2 : ℝ)) (fun _ => vecSoftplus) 3 x -
        resChain (fun _ => (-1 / 2 : ℝ)) (fun _ => vecSoftplus) 3 y‖ ≤
        (27 / 8 : ℝ) * ‖x - y‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ω q k
    have hr := rope_nd_isometry_and_relpos ω
    have hn : ropeSqNorm (ropeApply ω 3 q) = 30 := by
      rw [hr.1 3 q]; unfold ropeSqNorm; simp [q, Fin.sum_univ_two]; norm_num
    have hs : ropeInner (ropeApply ω 3 q) (ropeApply ω 1 k) = ropeInner (ropeApply ω 2 q) k := by
      have := hr.2.2.2.2 3 1 q k; norm_num at this; exact this
    exact ⟨hn, hs⟩
  · intro W_O z
    have hmha := mha_concat_and_center_bound (d := 2) (by norm_num) W_O z
    have hproj_sq : ‖concatProj W_O z‖ ^ 2 = 20 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [concatProj, W_O, z, Fin.sum_univ_two]; norm_num
    have hcent_sq : ‖centerVec (concatProj W_O z)‖ ^ 2 = 2 := by
      unfold centerVec vecMean onesVec
      rw [EuclideanSpace.norm_sq_eq]
      simp [concatProj, W_O, z, Fin.sum_univ_two]; norm_num
    exact ⟨hcent_sq, hproj_sq, le_trans hmha.1 hmha.2⟩
  · intro x y
    have hv := (coord_softplus_reschain_hilbert (d := 3)).2.1 (-1 / 2 : ℝ) 3 x y
    have hc : (1 + |(-1 / 2 : ℝ)|) ^ 3 = 27 / 8 := by norm_num
    rwa [hc] at hv

end Witnesses

end TheoryLab.NNSubRiemannian
