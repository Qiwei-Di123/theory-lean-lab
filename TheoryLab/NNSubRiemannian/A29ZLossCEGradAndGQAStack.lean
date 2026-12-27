import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A26LogSmaxFullBlockAndMoE
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A29 (`A04 × A08 × A22 × A26 × A28 × M22` | Deepens `A-1`, `A-4`, `A-5` — opens Round 21, 148th Lean file):
# `PaLM/OLMo` `Z-Loss` Logit-Drift Regularizer, Exact `CE` Softmax Gradient `ℓ₁/ℓ₂` Bounds & `GQA` (`H_kv ≤ H`) `Concat-MHA + SwiGLU` Full Causal Stack

Opens Round 21 (`A29 → O30 → D29 → M30`) by formalizing three core primitives of modern
frontier LLMs (`PaLM`, `OLMo`, `Llama-3`, `Qwen-2.5`):

1. **`PaLM/OLMo` `Z-Loss` Shift-Centering & Exact Gradient Geometry (`palm_olmo_zloss_geometry`)**:
   - Defines `zLoss α_z z = α_z * (lseVec z) ^ 2` (`α_z > 0`, `V ≥ 1`).
   - Proves exact BF16 logit-drift bound `|lseVec z| ≤ √(zLoss α_z z / α_z)`, exact shift breaking
     `zLoss α_z (z + c 1) = α_z * (lseVec z + c) ^ 2`, unique shift minimizer `c* = -lseVec z`,
     exact coordinatewise derivative `2 * α_z * lseVec z * smaxVec z j`, and exact `ℓ₁` gradient
     norm `∑ j, |g_j| = 2 * α_z * |lseVec z|`!

2. **Exact Softmax `Cross-Entropy` Gradient Identities & Vocab-Independent `ℓ₁/ℓ₂` Bounds (`ce_softmax_grad_and_bounds`)**:
   - For ANY `V ≥ 1`, simplex target `p`, and logits `z`:
     - exact coordinatewise derivative `smaxVec z j - p j`;
     - exact zero-sum shift-orthogonality `∑ j, (smaxVec z j - p j) = 0`;
     - exact `ℓ₁ = 2 TV` identity `∑ j, |smaxVec z j - p j| = 2 * tvDist (smaxVec z) p ≤ 2`;
     - vocab-independent `ℓ₂` bound `∑ j, (smaxVec z j - p j) ^ 2 ≤ 2`;
     - exact optimality `(∀ j, smaxVec z j - p j = 0) ↔ smaxVec z = p`!

3. **`Grouped-Query Attention (GQA)` `Concat + SwiGLU` Full Causal Stack (`gqa_concat_swiglu_stack_bound`)**:
   - For query heads `H`, KV heads `H_kv`, arbitrary sharing map `grp : Fin H → Fin H_kv`, and
     shared values `V_kv`: proves exact KV-cache memory ratio `(H_kv * d_v) / (H * d_v) = H_kv / H`,
     uniform depth bound **`‖h_L i‖ ≤ ‖h₀ i‖ + L_tot_cat * √H * B_v + D * G * U`**, and exact
     future-token zero isolation across all `H` query heads, `H_kv` KV heads, and `L` layers!

4. **Concrete Quantitative Witnesses (`zloss_cegrad_gqa_a29_witness`)**:
   - `V = 4, α_z = 1/4, z = ![2, 2, 2, 2]`: `lseVec = 2 + log 4`, unique minimizer, `‖∇ zLoss‖₁ = (2 + log 4) / 2`;
   - `V = 4, p = ![0, 0, 0, 1], z = ![0, 0, 0, 0]`: `‖∇ CE‖₁ = 3/2 ≤ 2`, `‖∇ CE‖₂² = 3/4 ≤ 2`;
   - `H = 4, H_kv = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4`: 2× KV saving (`1/2`),
     **`‖h_4 i‖ ≤ ‖h₀ i‖ + 4`** + mutating token `2` to `(999, 999)` leaves tokens `0, 1` identical!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `PaLM/OLMo` `Z-Loss` Shift-Centering & Exact Gradient Geometry (`A22 × A26`) -/

section ZLossGeometry

/-- `PaLM/OLMo` auxiliary logit-drift regularizer `zLoss α_z z = α_z * (log ∑ exp z_j)²`. -/
noncomputable def zLoss {V : ℕ} (α_z : ℝ) (z : Fin V → ℝ) : ℝ :=
  α_z * (lseVec z) ^ 2

/-- Coordinatewise derivative of `lseVec` at `z` along coordinate `j` equals `smaxVec z j`. -/
lemma hasDerivAt_lseVec_coord {V : ℕ} (hV : 1 ≤ V) (z : Fin V → ℝ) (j : Fin V) :
    HasDerivAt (fun t : ℝ => lseVec (Function.update z j (z j + t))) (smaxVec z j) 0 := by
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hsum_eq : ∀ t : ℝ,
      ∑ k : Fin V, Real.exp (Function.update z j (z j + t) k) =
        Real.exp (z j + t) + ∑ k ∈ Finset.univ.erase j, Real.exp (z k) := by
    intro t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hden_eq : Real.exp (z j + 0) + ∑ k ∈ Finset.univ.erase j, Real.exp (z k) =
      ∑ k : Fin V, Real.exp (z k) := by
    simpa only [add_zero, Function.update_eq_self] using (hsum_eq 0).symm
  have hden_pos : 0 < ∑ k : Fin V, Real.exp (z k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (z j + t)) (Real.exp (z j)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add (z j)).exp
    simpa only [id_eq, add_zero, mul_one] using h1
  have hsum_d : HasDerivAt (fun t : ℝ => ∑ k : Fin V, Real.exp (Function.update z j (z j + t) k))
      (Real.exp (z j)) 0 := by
    have h1 := hexp_d.add_const (∑ k ∈ Finset.univ.erase j, Real.exp (z k))
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hsum_eq)
  have hlog_d := hsum_d.log (by rw [show ∑ k : Fin V, Real.exp (Function.update z j (z j + 0) k) =
      ∑ k : Fin V, Real.exp (z k) by rw [hsum_eq 0, hden_eq]]; exact hden_pos.ne')
  have hsmax_eq : Real.exp (z j) / ∑ k : Fin V, Real.exp (Function.update z j (z j + 0) k) =
      smaxVec z j := by
    rw [hsum_eq 0, hden_eq]; rfl
  rw [hsmax_eq] at hlog_d
  exact hlog_d

/-- **A29 Theorem 1 (`PaLM/OLMo` `Z-Loss` Drift Control, Shift-Centering & Exact Gradient Geometry)**:
Proves `|lseVec z| ≤ √(zLoss / α_z)`, exact shift breaking with unique minimizer `c* = -lseVec z`,
exact coordinatewise gradient `2 α_z lse(z) smax(z)_j`, and exact `ℓ₁` norm `2 α_z |lse(z)|`. -/
theorem palm_olmo_zloss_geometry {V : ℕ} (hV : 1 ≤ V) {α_z : ℝ} (hα : 0 < α_z)
    (z : Fin V → ℝ) :
    |lseVec z| ≤ Real.sqrt (zLoss α_z z / α_z) ∧
    (∀ c : ℝ, zLoss α_z (fun j => z j + c) = α_z * (lseVec z + c) ^ 2) ∧
    zLoss α_z (fun j => z j - lseVec z) = 0 ∧
    (∀ c : ℝ, c ≠ -lseVec z → 0 < zLoss α_z (fun j => z j + c)) ∧
    (∀ j : Fin V,
      HasDerivAt (fun t : ℝ => zLoss α_z (Function.update z j (z j + t)))
        (2 * α_z * lseVec z * smaxVec z j) 0) ∧
    ∑ j : Fin V, |2 * α_z * lseVec z * smaxVec z j| = 2 * α_z * |lseVec z| := by
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ j : Fin V, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hsmax_nn : ∀ j : Fin V, 0 ≤ smaxVec z j := fun j =>
    div_nonneg (Real.exp_pos _).le hZpos.le
  have hsmax_sum : ∑ j : Fin V, smaxVec z j = 1 := by
    unfold smaxVec; rw [← Finset.sum_div, div_self hZpos.ne']
  have hdrift : |lseVec z| ≤ Real.sqrt (zLoss α_z z / α_z) := by
    have hdiv : zLoss α_z z / α_z = (lseVec z) ^ 2 := by
      unfold zLoss; field_simp [hα.ne']
    rw [hdiv, Real.sqrt_sq_eq_abs]
  have hshift : ∀ c : ℝ, zLoss α_z (fun j => z j + c) = α_z * (lseVec z + c) ^ 2 := by
    intro c; unfold zLoss lseVec
    have hsum : ∑ j : Fin V, Real.exp (z j + c) = (∑ j : Fin V, Real.exp (z j)) * Real.exp c := by
      simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
    rw [hsum, Real.log_mul hZpos.ne' (Real.exp_pos c).ne', Real.log_exp]
  have hmin : zLoss α_z (fun j => z j - lseVec z) = 0 := by
    have h1 := hshift (-lseVec z)
    have hsub : (fun j : Fin V => z j - lseVec z) = (fun j => z j + -lseVec z) := by
      funext j; ring
    rw [hsub, h1]; ring
  have huniq : ∀ c : ℝ, c ≠ -lseVec z → 0 < zLoss α_z (fun j => z j + c) := by
    intro c hc
    rw [hshift c]
    exact mul_pos hα (sq_pos_of_ne_zero (fun h => hc (by linarith)))
  have hgrad : ∀ j : Fin V,
      HasDerivAt (fun t : ℝ => zLoss α_z (Function.update z j (z j + t)))
        (2 * α_z * lseVec z * smaxVec z j) 0 := by
    intro j
    have hl := hasDerivAt_lseVec_coord hV z j
    have hpow := (hl.pow 2).const_mul α_z
    simp only [Function.update_eq_self, add_zero, Nat.cast_ofNat] at hpow
    convert hpow using 1
    ring
  have hl1 : ∑ j : Fin V, |2 * α_z * lseVec z * smaxVec z j| = 2 * α_z * |lseVec z| := by
    have hstep : ∀ j : Fin V, |2 * α_z * lseVec z * smaxVec z j| =
        (2 * α_z * |lseVec z|) * smaxVec z j := fun j => by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * α_z), abs_of_nonneg (hsmax_nn j)]
    simp_rw [hstep]
    rw [← Finset.mul_sum, hsmax_sum, mul_one]
  exact ⟨hdrift, hshift, hmin, huniq, hgrad, hl1⟩

end ZLossGeometry

/-! ### 2. Exact Softmax `Cross-Entropy` Gradient Identities & `ℓ₁/ℓ₂` Bounds (`A04 × A26`) -/

section CEGradientBounds

/-- **A29 Theorem 2 (Exact Softmax `Cross-Entropy` Gradient, Zero-Sum Orthogonality & `ℓ₁/ℓ₂` Bounds)**:
For ANY `V ≥ 1`, simplex target `p`, and logits `z`: exact coordinatewise derivative `smax(z)_j - p_j`,
zero-sum shift-orthogonality, `‖∇ CE‖₁ = 2 TV(smax(z), p) ≤ 2`, `‖∇ CE‖₂² ≤ 2`, and `∇ CE = 0 ↔ smax(z) = p`. -/
theorem ce_softmax_grad_and_bounds {V : ℕ} (hV : 1 ≤ V)
    (p z : Fin V → ℝ) (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    (∀ j : Fin V,
      HasDerivAt (fun t : ℝ => ceLoss p (Function.update z j (z j + t)))
        (smaxVec z j - p j) 0) ∧
    (∑ j : Fin V, (smaxVec z j - p j) = 0) ∧
    (∑ j : Fin V, |smaxVec z j - p j| = 2 * tvDist (smaxVec z) p) ∧
    (2 * tvDist (smaxVec z) p ≤ 2) ∧
    (∑ j : Fin V, (smaxVec z j - p j) ^ 2 ≤ 2) ∧
    ((∀ j : Fin V, smaxVec z j - p j = 0) ↔ smaxVec z = p) := by
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ j : Fin V, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hsmax_nn : ∀ j : Fin V, 0 ≤ smaxVec z j := fun j =>
    div_nonneg (Real.exp_pos _).le hZpos.le
  have hsmax_sum : ∑ j : Fin V, smaxVec z j = 1 := by
    unfold smaxVec; rw [← Finset.sum_div, div_self hZpos.ne']
  have hsmax_le1 : ∀ j : Fin V, smaxVec z j ≤ 1 := fun j => by
    calc smaxVec z j ≤ ∑ i : Fin V, smaxVec z i :=
          Finset.single_le_sum (fun i _ => hsmax_nn i) (Finset.mem_univ j)
      _ = 1 := hsmax_sum
  have hp_le1 : ∀ j : Fin V, p j ≤ 1 := fun j => by
    calc p j ≤ ∑ i : Fin V, p i :=
          Finset.single_le_sum (fun i _ => hp_nn i) (Finset.mem_univ j)
      _ = 1 := hp_sum
  have hce_eq : ∀ u : Fin V → ℝ, ceLoss p u = lseVec u - ∑ i : Fin V, p i * u i := by
    intro u; unfold ceLoss logSmax
    have hsplit : ∑ i : Fin V, p i * (u i - lseVec u) =
        (∑ i : Fin V, p i * u i) - (∑ i : Fin V, p i) * lseVec u := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, hp_sum, one_mul]; ring
  have hgrad : ∀ j : Fin V,
      HasDerivAt (fun t : ℝ => ceLoss p (Function.update z j (z j + t)))
        (smaxVec z j - p j) 0 := by
    intro j
    have hlin_eq : ∀ t : ℝ, ∑ i : Fin V, p i * Function.update z j (z j + t) i =
        (∑ i : Fin V, p i * z i) + p j * t := by
      intro t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun i => p i * z i) (Finset.mem_univ j),
          Function.update_self]
      have her : ∑ i ∈ Finset.univ.erase j, p i * Function.update z j (z j + t) i =
          ∑ i ∈ Finset.univ.erase j, p i * z i :=
        Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [her]; ring
    have hlin_d : HasDerivAt (fun t : ℝ => ∑ i : Fin V, p i * Function.update z j (z j + t) i)
        (p j) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (∑ i : Fin V, p i * z i) + p j * t) (p j) 0 := by
        simpa only [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (p j)).const_add
          (∑ i : Fin V, p i * z i)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hlin_eq)
    have hdiff := (hasDerivAt_lseVec_coord hV z j).sub hlin_d
    exact hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hce_eq _)
  have hzero_sum : ∑ j : Fin V, (smaxVec z j - p j) = 0 := by
    rw [Finset.sum_sub_distrib, hsmax_sum, hp_sum, sub_self]
  have htv_eq : ∑ j : Fin V, |smaxVec z j - p j| = 2 * tvDist (smaxVec z) p := by
    unfold tvDist; ring
  have hl1_le : ∑ j : Fin V, |smaxVec z j - p j| ≤ 2 := by
    calc ∑ j : Fin V, |smaxVec z j - p j|
        ≤ ∑ j : Fin V, (smaxVec z j + p j) := Finset.sum_le_sum fun j _ => by
          calc |smaxVec z j - p j| ≤ |smaxVec z j| + |p j| := abs_sub _ _
            _ = smaxVec z j + p j := by
                rw [abs_of_nonneg (hsmax_nn j), abs_of_nonneg (hp_nn j)]
      _ = (∑ j : Fin V, smaxVec z j) + ∑ j : Fin V, p j := Finset.sum_add_distrib
      _ = 2 := by rw [hsmax_sum, hp_sum]; norm_num
  have h2tv_le : 2 * tvDist (smaxVec z) p ≤ 2 := by linarith [htv_eq, hl1_le]
  have hl2_le : ∑ j : Fin V, (smaxVec z j - p j) ^ 2 ≤ 2 := by
    calc ∑ j : Fin V, (smaxVec z j - p j) ^ 2
        = ∑ j : Fin V, |smaxVec z j - p j| ^ 2 := Finset.sum_congr rfl fun j _ => (sq_abs _).symm
      _ ≤ ∑ j : Fin V, |smaxVec z j - p j| := Finset.sum_le_sum fun j _ => by
          have habs_le1 : |smaxVec z j - p j| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hsmax_nn j, hsmax_le1 j, hp_nn j, hp_le1 j]
          nlinarith [abs_nonneg (smaxVec z j - p j)]
      _ ≤ 2 := hl1_le
  have hopt : (∀ j : Fin V, smaxVec z j - p j = 0) ↔ smaxVec z = p := by
    constructor
    · intro h; funext j; linarith [h j]
    · intro h j; rw [h]; ring
  exact ⟨hgrad, hzero_sum, htv_eq, h2tv_le, hl2_le, hopt⟩

end CEGradientBounds

/-! ### 3. `Grouped-Query Attention (GQA)` `Concat + SwiGLU` Full Causal Stack (`A08 × A28`) -/

section GQAConcatSwiGLU

/-- Lift `H_kv` shared KV-head value functions to `H` query heads via grouping map `grp`. -/
def gqaLift {H H_kv T d d_v : ℕ} (grp : Fin H → Fin H_kv)
    (V_kv : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v)) :
    ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
  fun ℓ u hd j => V_kv ℓ u (grp hd) j

/-- **A29 Theorem 3 (`GQA` `Concat + SwiGLU` Full Causal Stack & KV-Cache Reduction)**:
Composes `gqaLift` into `A28.full_mha_concat_swiglu_stack_bound`, proving exact KV-cache
compression `H_kv / H`, dimension-free uniform depth bound, and exact future-token isolation. -/
theorem gqa_concat_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v)
    (grp : Fin H → Fin H_kv)
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V_kv : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hk j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_kv ℓ u hk j‖ ≤ B_v)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hk : Fin H_kv, ∀ j : Fin T, j ≤ i → V_kv ℓ u' hk j = V_kv ℓ u hk j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V := gqaLift grp V_kv
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (((H_kv * d_v : ℕ) : ℝ) / ((H * d_v : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j) := by
  intro α V mlp h h'
  have hkv_ratio : ((H_kv * d_v : ℕ) : ℝ) / ((H * d_v : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ) := by
    push_cast
    have hdv_ne : (d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hdv_ne, hH_ne]
  have hstack := full_mha_concat_swiglu_stack_bound hε hL hLcat hBv hG hU hD
    z V W_O_cat hWO W_gate W_up W_down hWg hWu hWd
    (fun ℓ u hd j hu => hV_bound ℓ u (grp hd) j hu)
    hz_causal
    (fun ℓ u u' i hu hd j hj => hV_causal ℓ u u' i hu (grp hd) j hj)
    h₀ h₀'
  exact ⟨hkv_ratio, hstack.1, hstack.2⟩

end GQAConcatSwiGLU

/-! ### 4. Concrete Quantitative Witnesses (`zloss_cegrad_gqa_a29_witness`) -/

section Witnesses

/-- **A29 Theorem 4 (Concrete Quantitative Witnesses — Opens Round 21, 148th Lean File!)**:
1. `V = 4, α_z = 1/4, z = ![2, 2, 2, 2]`: `lseVec = 2 + log 4`, `zLoss (1/4) (z - lseVec) = 0`,
   `‖∇ zLoss‖₁ = (2 + log 4) / 2`;
2. `V = 4, p = ![0, 0, 0, 1], z = ![0, 0, 0, 0]`: `‖∇ CE‖₁ = 3/2 ≤ 2` and `‖∇ CE‖₂² = 3/4 ≤ 2`;
3. `H = 4, H_kv = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4` (`grp hd = hd / 2`):
   KV ratio `= 1/2`, **`‖h_4 i‖ ≤ ‖h₀ i‖ + 4`** + token `0, 1` isolated under token-`2` mutation `(999, 999)`! -/
theorem zloss_cegrad_gqa_a29_witness :
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     lseVec z = 2 + Real.log 4 ∧
     zLoss (1 / 4) (fun j => z j - lseVec z) = 0 ∧
     ∑ j : Fin 4, |2 * (1 / 4 : ℝ) * lseVec z * smaxVec z j| = (2 + Real.log 4) / 2) ∧
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     ∑ j : Fin 4, |smaxVec z j - p j| = 3 / 2 ∧
     ∑ j : Fin 4, (smaxVec z j - p j) ^ 2 = 3 / 4 ∧
     2 * tvDist (smaxVec z) p ≤ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun := fun x => e ![x (0, 0), x (0, 1)]
           map_add' := fun x y => by ext j; fin_cases j <;> simp [e]
           map_smul' := fun r x => by ext j; fin_cases j <;> simp [e] }
     let W_gu : ℕ → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
       fun _ =>
         { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 0, x 1, 0]
           map_add' := fun x y => by ext j; fin_cases j <;> simp
           map_smul' := fun r x => by ext j; fin_cases j <;> simp }
     let W_d : ℕ → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun := fun x => e ![2 * x 0, 2 * x 1]
           map_add' := fun x y => by ext j; fin_cases j <;> simp [e] <;> ring
           map_smul' := fun r x => by ext j; fin_cases j <;> simp [e] <;> ring }
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun ℓ u => swigluFFN (W_gu ℓ) (W_gu ℓ) (W_d ℓ) u
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 4 → Fin 3 → ℝ :=
       fun _ u i _ j => inner ℝ (u i) (u j)
     let V_kv : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u _ j => u j
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (((2 * 2 : ℕ) : ℝ) / ((4 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ j : Fin 3, j ≤ 1 →
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp h₀' 4 j =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp h₀ 4 j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hlse : lseVec z = 2 + Real.log 4 := by
      unfold lseVec
      have hsum : ∑ j : Fin 4, Real.exp (z j) = 4 * Real.exp 2 := by
        rw [Fin.sum_univ_four]; simp [z]; ring
      rw [hsum, Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp]; ring
    have hg := palm_olmo_zloss_geometry (V := 4) (α_z := 1 / 4) (by norm_num) (by norm_num) z
    have hlse_nn : 0 ≤ 2 + Real.log 4 := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
    refine ⟨hlse, hg.2.2.1, ?_⟩
    rw [hg.2.2.2.2.2, hlse, abs_of_nonneg hlse_nn]; ring
  · intro p z
    have hZ : ∑ j : Fin 4, Real.exp (z j) = 4 := by
      rw [Fin.sum_univ_four]; simp [z]; norm_num
    have hs : ∀ j : Fin 4, smaxVec z j = 1 / 4 := fun j => by
      unfold smaxVec; rw [hZ]; fin_cases j <;> simp [z]
    have hce := ce_softmax_grad_and_bounds (V := 4) (by norm_num) p z
      (fun i => by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_four]; simp [p])
    refine ⟨?_, ?_, hce.2.2.2.1⟩
    · rw [Fin.sum_univ_four]; simp [hs, p]; norm_num
    · rw [Fin.sum_univ_four]; simp [hs, p]; norm_num
  · intro e grp W_O_cat W_gu W_d mlp z V_kv h₀ h₀'
    have hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ 1 * ‖u‖ := fun _ u => by
      have hsq : ‖W_O_cat 0 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [W_O_cat, e]
        nlinarith [sq_nonneg (u (1, 0)), sq_nonneg (u (1, 1)), sq_nonneg (u (2, 0)),
          sq_nonneg (u (2, 1)), sq_nonneg (u (3, 0)), sq_nonneg (u (3, 1))]
      nlinarith [norm_nonneg (W_O_cat 0 u), norm_nonneg u]
    have hWg : ∀ ℓ u, ‖W_gu ℓ u‖ ≤ 1 * ‖u‖ := fun _ u => by
      have hsq : ‖W_gu 0 u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        simp [W_gu]
      nlinarith [norm_nonneg (W_gu 0 u), norm_nonneg u]
    have hWd : ∀ ℓ w, ‖W_d ℓ w‖ ≤ 2 * ‖w‖ := fun _ w => by
      have hsq : ‖W_d 0 w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
        simp [W_d, e, abs_mul]; nlinarith [sq_nonneg (w 2), sq_abs (w 0), sq_abs (w 1)]
      nlinarith [norm_nonneg (W_d 0 w), norm_nonneg w]
    have hg := gqa_concat_swiglu_stack_bound (H := 4) (H_kv := 2) (T := 3) (d := 2) (d_v := 2)
      (d_ff := 3) (L := 4) (by norm_num) (by norm_num) grp
      (ε := 1 / 4) (L_tot_cat := 1) (B_v := 1) (G := 1) (U := 1) (D := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      z V_kv W_O_cat hWO W_gu W_gu W_d hWg hWg hWd
      (fun _ u _ j hu => (hu j).le)
      (fun _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      (fun _ u u' i hu _ j hj => by dsimp only [V_kv]; rw [hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp x 4 =
        fullMHACatBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) z (gqaLift grp V_kv)
          W_O_cat mlp x 4 :=
      fun x => congrArg (fun α => fullMHACatBlockStack (1 / 4) α α z (gqaLift grp V_kv)
        W_O_cat mlp x 4) h14.symm
    refine ⟨by norm_num, fun i => ?_, fun j hj => ?_⟩
    · rw [hst h₀]
      have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
        norm_num
      exact le_of_eq_of_le (by congr 1) ((hg.2.1 i).trans_eq (by rw [h4]; ring))
    · rw [hst h₀', hst h₀]
      exact hg.2.2 4 1 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) j hj

end Witnesses

end TheoryLab.NNSubRiemannian
