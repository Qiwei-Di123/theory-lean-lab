import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.O31MuonZLossHessianAndSWAStack

/-!
# A31 (`A30 × O31 × A29 × A26 × A24` | Deepens `A-1`, `A-4`, `A-5` — **opens Round 23, 156th Lean file!**):
# `SWA` Attention Score-to-Output Exact Jacobian (`B_v / √2` Popoviciu Lipschitz Bound & Stale/Future Masking) & Inverse-Temperature `β²` Fisher–Hessian Sharpness Scaling

Opens Round 23 (`A31 → O32 → D31 → M32`) by proving:

1. **Exact `SWA` Attention Score-to-Output Directional Jacobian & Sharp `B_v / √2` Lipschitz Law
   (`swa_attn_score_jacobian_and_lipschitz`)**:
   - For any `W, T, d : ℕ`, query `i : Fin T`, scores `z`, values `V` (`‖V j‖ ≤ B_v` inside
     `Win = {j | i.val ≤ j.val + W ∧ j.val ≤ i.val}`), and score perturbation `u : Fin T → ℝ`:
     - Exact directional derivative for all `t : ℝ` (and at `t = 0`),
       `d/ds [swaCausalAttnOut W (z + s • u) V i]|_{s=0} = ∑ j ∈ Win, (p j * (u j - μ)) • V j`,
       plus exact centered form `∑ j ∈ Win, (p j * (u j - μ)) • (V j - y)` where
       `p = swaCausalSmax W z i`, `μ = ∑ j ∈ Win, p j * u j`, `y = swaCausalAttnOut W z V i`.
     - Exact shift nullspace (`u = fun _ => c ⇒ D = 0`) and exact stale/future masking
       (`(∀ j ∈ Win, u j = 0) ⇒ D = 0`).
     - Sharp Cauchy–Schwarz + Popoviciu norm law:
       `‖D‖ ≤ B_v * √(Var_p(u)) ≤ (B_v / √2) * √(∑ j ∈ Win, (u j)²)`.

2. **Inverse-Temperature `β²` Softmax `CE` Fisher–Hessian & `Z-Loss` Curvature Scaling
   (`temp_ce_fisher_and_zloss_scaling`)**:
   - For any `V ≥ 1`, `β > 0`, `α_z > 0`, `∑ i, p_tgt i = 1`, `z, v : Fin V → ℝ`:
     - Exact 1st and 2nd directional derivatives of `ceLoss p_tgt (β • (z + s • v))`,
       identifying the Hessian quadratic form as `β² * ceFisherQuad (β • z) v`;
     - Sharp spectral interval `0 ≤ β² * ceFisherQuad (β • z) v ≤ (β² / 2) * ∑ i, (v i)²`;
     - Exact `Z-Loss` shift curvature scaling
       `d/dc [zLoss α_z (β • (z + c 1))] = 2 α_z β (lseVec (β • z) + β c)` and
       `d²/dc² = 2 α_z β² > 0`;
     - Exact combined `CE + Z-Loss` Hessian scaling
       `ceFisherQuad (β • z) (β • v) + zLossHessQuad α_z (β • z) (β • v) = β² * (ceFisherQuad (β • z) v + zLossHessQuad α_z (β • z) v)`,
       so global PSD holds for ALL `v` whenever `2 * α_z * |lseVec (β • z)| ≤ 1`
       (and even under the weaker `0 ≤ 1 + 2 * α_z * lseVec (β • z)`).

3. **Concrete Quantitative Witnesses (`swa_jac_temp_fisher_a31_witness`)**:
   - `T = 4, W = 1, i = 2, d = 2, z = ![0, 0, 0, 0], u = ![999, 1, -1, 999],
      V = ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]`:
     exact `D = e ![1, 0]`, sharp Popoviciu tightness `‖D‖ = 1 = (1 / √2) * √(1² + (-1)²)`,
     and stale/future `999` completely masked.
   - `V = 2, β = 2, z = ![0, 0], v = ![1, -1]`: exact `4 = (2² / 2) * 2` sharpness amplification.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `SWA` Attention Score-to-Output Directional Jacobian & Sharp `B_v / √2` Law -/

section SWAScoreJacobian

/-- Window finset `{k : Fin T | i.val ≤ k.val + W ∧ k.val ≤ i.val}` for causal SWA query `i`. -/
def swaWin {T : ℕ} (W : ℕ) (i : Fin T) : Finset (Fin T) :=
  Finset.univ.filter (fun k : Fin T => i.val ≤ k.val + W ∧ k.val ≤ i.val)

/-- Directional derivative of `swaCausalSmax W (z + s • u) i j` at `s = t`. -/
lemma hasDerivAt_swaCausalSmax_dir {T : ℕ} (W : ℕ) (z u : Fin T → ℝ) (i j : Fin T) (t : ℝ) :
    HasDerivAt (fun s : ℝ => swaCausalSmax W (fun k => z k + s * u k) i j)
      (swaCausalSmax W (fun k => z k + t * u k) i j *
        (u j - ∑ k ∈ swaWin W i, swaCausalSmax W (fun m => z m + t * u m) i k * u k)) t := by
  let Win := swaWin W i
  by_cases hj : i.val ≤ j.val + W ∧ j.val ≤ i.val
  · have hWin_ne : Win.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩⟩
    set Z : ℝ := ∑ k ∈ Win, Real.exp (z k + t * u k)
    have hZpos : 0 < Z := Finset.sum_pos (fun k _ => Real.exp_pos _) hWin_ne
    have hterm : ∀ k : Fin T,
        HasDerivAt (fun s : ℝ => Real.exp (z k + s * u k)) (Real.exp (z k + t * u k) * u k) t := by
      intro k
      have hlin : HasDerivAt (fun s : ℝ => z k + s * u k) (u k) t := by
        simpa only [one_mul] using ((hasDerivAt_id t).mul_const (u k)).const_add (z k)
      exact hlin.exp
    have hsum : HasDerivAt (fun s : ℝ => ∑ k ∈ Win, Real.exp (z k + s * u k))
        (∑ k ∈ Win, Real.exp (z k + t * u k) * u k) t :=
      HasDerivAt.fun_sum (u := Win) (fun k _ => hterm k)
    have hq := (hterm j).div hsum hZpos.ne'
    have hsm_eq : ∀ k : Fin T, k ∈ Win →
        swaCausalSmax W (fun m => z m + t * u m) i k = Real.exp (z k + t * u k) / Z := by
      intro k hk
      unfold swaCausalSmax
      rw [if_pos (Finset.mem_filter.mp hk).2]; rfl
    have hμ : (∑ k ∈ Win, Real.exp (z k + t * u k) * u k) / Z =
        ∑ k ∈ Win, swaCausalSmax W (fun m => z m + t * u m) i k * u k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hsm_eq k hk]; ring
    have hval : (Real.exp (z j + t * u j) * u j * Z -
        Real.exp (z j + t * u j) * ∑ k ∈ Win, Real.exp (z k + t * u k) * u k) / Z ^ 2 =
        swaCausalSmax W (fun k => z k + t * u k) i j *
          (u j - ∑ k ∈ Win, swaCausalSmax W (fun m => z m + t * u m) i k * u k) := by
      have hj_mem : j ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hsm_eq j hj_mem, ← hμ]
      field_simp [hZpos.ne']
    have hq' := hq.congr_deriv hval
    have heq : (fun s : ℝ => swaCausalSmax W (fun k => z k + s * u k) i j) =
        fun s : ℝ => Real.exp (z j + s * u j) / ∑ k ∈ Win, Real.exp (z k + s * u k) := by
      funext s; unfold swaCausalSmax; exact if_pos hj
    rw [heq]; exact hq'
  · have hzero : swaCausalSmax W (fun k => z k + t * u k) i j = 0 := by
      unfold swaCausalSmax; exact if_neg hj
    have heq : (fun s : ℝ => swaCausalSmax W (fun k => z k + s * u k) i j) = fun _ => (0 : ℝ) := by
      funext s; unfold swaCausalSmax; exact if_neg hj
    rw [heq, hzero, zero_mul]
    exact hasDerivAt_const t (0 : ℝ)

/-- **A31 Theorem 1 (Exact `SWA` Attention Score-to-Output Directional Jacobian & Sharp `B_v / √2` Lipschitz Law)**:
For ANY `W, T, d : ℕ`, query `i : Fin T`, scores `z`, values `V`, perturbation `u`, and value bound
`B_v` on `Win = swaWin W i`:
1. Exact directional derivative of `s ↦ swaCausalAttnOut W (z + s • u) V i` for all `t : ℝ`;
2. Exact centered identity `D = ∑ j ∈ Win, (p j * (u j - μ)) • V j = ∑ j ∈ Win, (p j * (u j - μ)) • (V j - y)`;
3. Exact shift nullspace (`u = fun _ => c ⇒ D = 0`);
4. Exact stale & future perturbation masking (`(∀ j ∈ Win, u j = 0) ⇒ D = 0`);
5. Sharp Cauchy–Schwarz variance bound `‖D‖ ≤ B_v * √(∑ j ∈ Win, p j * (u j - μ)²)`;
6. Sharp Popoviciu Lipschitz law `B_v * √(∑ j ∈ Win, p j * (u j - μ)²) ≤ (B_v / √2) * √(∑ j ∈ Win, (u j)²)`. -/
theorem swa_attn_score_jacobian_and_lipschitz {T d : ℕ} (W : ℕ) (i : Fin T)
    (z u : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d)) {B_v : ℝ}
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let y : EuclideanSpace ℝ (Fin d) := swaCausalAttnOut W z V i
    let D : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Win, (p j * (u j - μ)) • V j
    (∀ t : ℝ,
      let pt := swaCausalSmax W (fun k => z k + t * u k) i
      let μt := ∑ k ∈ Win, pt k * u k
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) V i)
        (∑ j ∈ Win, (pt j * (u j - μt)) • V j) t) ∧
    (D = ∑ j ∈ Win, (p j * (u j - μ)) • (V j - y)) ∧
    ((∀ c : ℝ, u = (fun _ => c) → D = 0)) ∧
    ((∀ j ∈ Win, u j = 0) → D = 0) ∧
    (‖D‖ ≤ B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)) ∧
    (B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) ≤
      (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) := by
  intro Win p μ y D
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hWin_ne : Win.Nonempty := ⟨i, hi_mem⟩
  have hBv_nn : 0 ≤ B_v := le_trans (norm_nonneg (V i)) (hV i hi_mem)
  have hiso := swa_causal_softmax_isolation_and_window W z V i
  have hp_nn : ∀ j : Fin T, 0 ≤ p j := hiso.2.1.1
  have hp_zero : ∀ j : Fin T, j ∉ Win → p j = 0 := by
    intro j hj
    unfold p swaCausalSmax
    have hnot : ¬ (i.val ≤ j.val + W ∧ j.val ≤ i.val) := fun h =>
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    exact if_neg hnot
  have hps_win : ∑ j ∈ Win, p j = 1 := by
    calc ∑ j ∈ Win, p j = ∑ j : Fin T, p j := by
          refine Finset.sum_subset (Finset.subset_univ Win) fun j _ hj => hp_zero j hj
      _ = 1 := hiso.2.1.2
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) V i)
        (∑ j ∈ Win,
          (swaCausalSmax W (fun k => z k + t * u k) i j *
            (u j - ∑ k ∈ Win, swaCausalSmax W (fun m => z m + t * u m) i k * u k)) • V j) t := by
    intro t
    have hterm : ∀ j ∈ Win,
        HasDerivAt (fun s : ℝ => swaCausalSmax W (fun k => z k + s * u k) i j • V j)
          ((swaCausalSmax W (fun k => z k + t * u k) i j *
            (u j - ∑ k ∈ Win, swaCausalSmax W (fun m => z m + t * u m) i k * u k)) • V j) t :=
      fun j _ => (hasDerivAt_swaCausalSmax_dir W z u i j t).smul_const (V j)
    have hsum := HasDerivAt.fun_sum (u := Win) hterm
    have heq : (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) V i) =
        fun s : ℝ => ∑ j ∈ Win, swaCausalSmax W (fun k => z k + s * u k) i j • V j := by
      funext s; unfold swaCausalAttnOut
      symm
      refine Finset.sum_subset (Finset.subset_univ Win) fun j _ hj => ?_
      have h0 : swaCausalSmax W (fun k => z k + s * u k) i j = 0 := by
        unfold swaCausalSmax
        exact if_neg (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      rw [h0, zero_smul]
    rw [heq]; exact hsum
  have hcenter_sum : ∑ j ∈ Win, p j * (u j - μ) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hps_win, one_mul]
    change μ - μ = 0; ring
  have hcentered : D = ∑ j ∈ Win, (p j * (u j - μ)) • (V j - y) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hcenter_sum, zero_smul, sub_zero]
  have hshift : ∀ c : ℝ, u = (fun _ => c) → D = 0 := by
    intro c huc
    have hμc : μ = c := by
      change ∑ j ∈ Win, p j * u j = c
      rw [huc, ← Finset.sum_mul, hps_win, one_mul]
    dsimp only [D]
    exact Finset.sum_eq_zero fun j _ => by rw [huc, hμc]; simp
  have hmask : (∀ j ∈ Win, u j = 0) → D = 0 := by
    intro hu0
    have hμ0 : μ = 0 := Finset.sum_eq_zero fun j hj => by rw [hu0 j hj, mul_zero]
    dsimp only [D]
    exact Finset.sum_eq_zero fun j hj => by rw [hu0 j hj, hμ0]; simp
  have hvar_nn : 0 ≤ ∑ j ∈ Win, p j * (u j - μ) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (sq_nonneg _)
  have hcs_norm : ‖D‖ ≤ B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) := by
    have htri : ‖D‖ ≤ B_v * ∑ j ∈ Win, p j * |u j - μ| := by
      calc ‖∑ j ∈ Win, (p j * (u j - μ)) • V j‖
          ≤ ∑ j ∈ Win, ‖(p j * (u j - μ)) • V j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Win, p j * |u j - μ| * ‖V j‖ := Finset.sum_congr rfl fun j _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn j)]
        _ ≤ ∑ j ∈ Win, p j * |u j - μ| * B_v := Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hV j hj) (mul_nonneg (hp_nn j) (abs_nonneg _))
        _ = B_v * ∑ j ∈ Win, p j * |u j - μ| := by
            rw [← Finset.sum_mul, mul_comm]
    have hcs_sq : (∑ j ∈ Win, p j * |u j - μ|) ^ 2 ≤ ∑ j ∈ Win, p j * (u j - μ) ^ 2 := by
      have hrewrite : ∑ j ∈ Win, p j * |u j - μ| =
          ∑ j ∈ Win, Real.sqrt (p j) * (Real.sqrt (p j) * |u j - μ|) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hp_nn j)]
      rw [hrewrite]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Win
        (fun j => Real.sqrt (p j)) (fun j => Real.sqrt (p j) * |u j - μ|)
      have hs1 : ∑ j ∈ Win, (Real.sqrt (p j)) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hp_nn j)]
        exact hps_win
      have hs2 : ∑ j ∈ Win, (Real.sqrt (p j) * |u j - μ|) ^ 2 =
          ∑ j ∈ Win, p j * (u j - μ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (hp_nn j), sq_abs]
      rw [hs1, hs2, one_mul] at hcs
      exact hcs
    have hsum_nn : 0 ≤ ∑ j ∈ Win, p j * |u j - μ| :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (abs_nonneg _)
    have hle_sqrt : ∑ j ∈ Win, p j * |u j - μ| ≤ Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) := by
      have hsq_eq : (Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)) ^ 2 =
          ∑ j ∈ Win, p j * (u j - μ) ^ 2 := Real.sq_sqrt hvar_nn
      nlinarith [Real.sqrt_nonneg (∑ j ∈ Win, p j * (u j - μ) ^ 2)]
    exact le_trans htri (mul_le_mul_of_nonneg_left hle_sqrt hBv_nn)
  have hpop : B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) ≤
      (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := by
    obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image Win u hWin_ne
    obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image Win u hWin_ne
    set m : ℝ := (u a + u b) / 2
    have hshift_var : ∑ j ∈ Win, p j * (u j - m) ^ 2 =
        ∑ j ∈ Win, p j * (u j - μ) ^ 2 + (μ - m) ^ 2 := by
      have h1 : ∀ j : Fin T,
          p j * (u j - m) ^ 2 =
            p j * (u j - μ) ^ 2 + 2 * (μ - m) * (p j * (u j - μ)) + (μ - m) ^ 2 * p j :=
        fun j => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcenter_sum, hps_win]
      ring
    have hvar_pop : ∑ j ∈ Win, p j * (u j - μ) ^ 2 ≤ (u b - u a) ^ 2 / 4 := by
      calc ∑ j ∈ Win, p j * (u j - μ) ^ 2
          ≤ ∑ j ∈ Win, p j * (u j - m) ^ 2 := by linarith [hshift_var, sq_nonneg (μ - m)]
        _ ≤ ∑ j ∈ Win, p j * ((u b - u a) ^ 2 / 4) := Finset.sum_le_sum fun j hj => by
            apply mul_le_mul_of_nonneg_left _ (hp_nn j)
            have hlo : u a ≤ u j := ha_min j hj
            have hhi : u j ≤ u b := hb_max j hj
            dsimp only [m]; nlinarith
        _ = (∑ j ∈ Win, p j) * ((u b - u a) ^ 2 / 4) := (Finset.sum_mul _ _ _).symm
        _ = (u b - u a) ^ 2 / 4 := by rw [hps_win, one_mul]
    have hvar_half : ∑ j ∈ Win, p j * (u j - μ) ^ 2 ≤ (1 / 2) * ∑ j ∈ Win, (u j) ^ 2 := by
      by_cases hab : a = b
      · subst hab
        have hnn : 0 ≤ ∑ j ∈ Win, (u j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
        nlinarith [hvar_pop]
      · have hsub : ({a, b} : Finset (Fin T)) ⊆ Win := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact ha_mem
          · rw [Finset.mem_singleton.mp hk']; exact hb_mem
        have hpair : (u a) ^ 2 + (u b) ^ 2 ≤ ∑ j ∈ Win, (u j) ^ 2 := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg (u j))
          simpa [Finset.sum_pair hab] using hle
        nlinarith [hvar_pop, hpair, sq_nonneg (u a + u b)]
    have hsum_u_nn : 0 ≤ ∑ j ∈ Win, (u j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsqrt_le : Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) ≤
        Real.sqrt (∑ j ∈ Win, (u j) ^ 2) / Real.sqrt 2 := by
      have h1 : Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) ≤
          Real.sqrt ((∑ j ∈ Win, (u j) ^ 2) / 2) :=
        Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_div hsum_u_nn] at h1
    calc B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)
        ≤ B_v * (Real.sqrt (∑ j ∈ Win, (u j) ^ 2) / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hsqrt_le hBv_nn
      _ = (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := by ring
  exact ⟨hderiv, hcentered, hshift, hmask, hcs_norm, hpop⟩

end SWAScoreJacobian

/-! ### 2. Inverse-Temperature `β²` Softmax `CE` Fisher–Hessian & `Z-Loss` Curvature Scaling -/

section TempFisherScaling

/-- **A31 Theorem 2 (Inverse-Temperature `β²` Softmax `CE` Fisher–Hessian & `Z-Loss` Curvature Scaling)**:
For ANY `V ≥ 1`, inverse temperature `β > 0`, `α_z > 0`, `∑ i, p_tgt i = 1`, `z, v : Fin V → ℝ`:
1. Exact homogeneity `ceFisherQuad (β • z) (β • v) = β² * ceFisherQuad (β • z) v`;
2. Exact 1st and 2nd directional derivatives of `s ↦ ceLoss p_tgt (β • (z + s • v))`,
   identifying `β² * ceFisherQuad (β • z) v` as its exact Hessian quadratic form;
3. Sharp spectral bounds `0 ≤ β² * ceFisherQuad (β • z) v ≤ (β² / 2) * ∑ i, (v i)²`;
4. Exact `Z-Loss` shift curvature scaling `d/dc = 2 α_z β (lseVec (β • z) + β c)` and
   `d²/dc² = 2 α_z β² > 0`;
5. Exact combined `CE + Z-Loss` Hessian scaling
   `ceFisherQuad (β • z) (β • v) + zLossHessQuad α_z (β • z) (β • v) = β² * (ceFisherQuad (β • z) v + zLossHessQuad α_z (β • z) v)`,
   giving global PSD for ALL `v` whenever `2 * α_z * |lseVec (β • z)| ≤ 1`
   (and even under `0 ≤ 1 + 2 * α_z * lseVec (β • z)`). -/
theorem temp_ce_fisher_and_zloss_scaling {V : ℕ} (hV : 1 ≤ V)
    {β α_z : ℝ} (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let zβ : Fin V → ℝ := fun k => β * z k
    let vβ : Fin V → ℝ := fun k => β * v k
    (ceFisherQuad zβ vβ = β ^ 2 * ceFisherQuad zβ v) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => β * (z k + s * v k)))
        (∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i) t) ∧
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i)
      (β ^ 2 * ceFisherQuad zβ v) 0 ∧
    (0 ≤ β ^ 2 * ceFisherQuad zβ v) ∧
    (β ^ 2 * ceFisherQuad zβ v ≤ (β ^ 2 / 2) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => β * (z j + s)))
        (2 * α_z * β * (lseVec zβ + β * c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * β * (lseVec zβ + β * s))
        (2 * α_z * β ^ 2) c ∧
      0 < 2 * α_z * β ^ 2) ∧
    (ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ =
      β ^ 2 * (ceFisherQuad zβ v + zLossHessQuad α_z zβ v)) ∧
    (0 ≤ 1 + 2 * α_z * lseVec zβ →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ) ∧
    (2 * α_z * |lseVec zβ| ≤ 1 →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ) := by
  intro zβ vβ
  have hhom : ceFisherQuad zβ vβ = β ^ 2 * ceFisherQuad zβ v := by
    unfold ceFisherQuad
    have hs1 : ∑ i : Fin V, smaxVec zβ i * (vβ i) ^ 2 =
        β ^ 2 * ∑ i : Fin V, smaxVec zβ i * (v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [vβ]; ring
    have hs2 : ∑ i : Fin V, smaxVec zβ i * vβ i = β * ∑ i : Fin V, smaxVec zβ i * v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [vβ]; ring
    rw [hs1, hs2]; ring
  have hce := ce_fisher_hessian_and_zloss_shift_curvature hV hα p_tgt zβ vβ hp_sum
  have hz_eq : ∀ s : ℝ, (fun k => β * (z k + s * v k)) = (fun k => zβ k + s * vβ k) := by
    intro s; funext k; dsimp only [zβ, vβ]; ring
  have hd1 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => β * (z k + s * v k)))
        (∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i) t := by
    intro t
    have hfun : (fun s : ℝ => ceLoss p_tgt (fun k => β * (z k + s * v k))) =
        fun s : ℝ => ceLoss p_tgt (fun k => zβ k + s * vβ k) := by
      funext s; rw [hz_eq s]
    rw [hfun]; exact hce.1 t
  have hd2 : HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i)
      (β ^ 2 * ceFisherQuad zβ v) 0 := by
    rw [← hhom]; exact hce.2.1
  have hpsd : 0 ≤ β ^ 2 * ceFisherQuad zβ v := by rw [← hhom]; exact hce.2.2.2.2.1
  have hup : β ^ 2 * ceFisherQuad zβ v ≤ (β ^ 2 / 2) * ∑ i : Fin V, (v i) ^ 2 := by
    have h1 : ceFisherQuad zβ vβ ≤ (1 / 2) * ∑ i : Fin V, (vβ i) ^ 2 := hce.2.2.2.2.2.1
    have h2 : ∑ i : Fin V, (vβ i) ^ 2 = β ^ 2 * ∑ i : Fin V, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [vβ]; ring
    rw [← hhom]; linarith
  have hzcurv : ∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => β * (z j + s)))
        (2 * α_z * β * (lseVec zβ + β * c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * β * (lseVec zβ + β * s))
        (2 * α_z * β ^ 2) c ∧
      0 < 2 * α_z * β ^ 2 := by
    intro c
    have hshift : ∀ s : ℝ, zLoss α_z (fun j => β * (z j + s)) = α_z * (lseVec zβ + β * s) ^ 2 := by
      intro s
      have harg : (fun j : Fin V => β * (z j + s)) = fun j : Fin V => zβ j + β * s := by
        funext j; dsimp only [zβ]; ring
      rw [harg]
      exact (palm_olmo_zloss_geometry hV hα zβ).2.1 (β * s)
    have hlin : HasDerivAt (fun s : ℝ => lseVec zβ + β * s) β c := by
      simpa only [mul_one] using ((hasDerivAt_id c).const_mul β).const_add (lseVec zβ)
    have hd1z : HasDerivAt (fun s : ℝ => zLoss α_z (fun j => β * (z j + s)))
        (2 * α_z * β * (lseVec zβ + β * c)) c := by
      have hpow := (hlin.pow 2).const_mul α_z
      have hpow' := hpow.congr_deriv (by ring :
        α_z * (↑(2 : ℕ) * (lseVec zβ + β * c) ^ (2 - 1) * β) =
          2 * α_z * β * (lseVec zβ + β * c))
      exact hpow'.congr_of_eventuallyEq (Filter.Eventually.of_forall hshift)
    have hd2z : HasDerivAt (fun s : ℝ => 2 * α_z * β * (lseVec zβ + β * s))
        (2 * α_z * β ^ 2) c :=
      (hlin.const_mul (2 * α_z * β)).congr_deriv (by ring)
    exact ⟨hd1z, hd2z, by positivity⟩
  have hcomb_hom : ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ =
      β ^ 2 * (ceFisherQuad zβ v + zLossHessQuad α_z zβ v) := by
    have hz_hom : zLossHessQuad α_z zβ vβ = β ^ 2 * zLossHessQuad α_z zβ v := by
      unfold zLossHessQuad
      have hμ : ∑ i : Fin V, smaxVec zβ i * vβ i = β * ∑ i : Fin V, smaxVec zβ i * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [vβ]; ring
      rw [hμ, hhom]; ring
    rw [hhom, hz_hom]; ring
  have hcomb_psd : 0 ≤ 1 + 2 * α_z * lseVec zβ →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ :=
    (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt zβ vβ hp_sum).2.2.2.2.2.1
  have hcomb_psd_abs : 2 * α_z * |lseVec zβ| ≤ 1 →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ := fun habs =>
    hcomb_psd (by nlinarith [neg_abs_le (lseVec zβ)])
  exact ⟨hhom, hd1, hd2, hpsd, hup, hzcurv, hcomb_hom, hcomb_psd, hcomb_psd_abs⟩

end TempFisherScaling

/-! ### 3. Concrete Quantitative Witnesses (`swa_jac_temp_fisher_a31_witness`) -/

section Witnesses

/-- **A31 Theorem 3 (Concrete Quantitative Witnesses — Opens Round 23, 156th Lean File!)**:
1. `T = 4, W = 1, i = 2, d = 2, z = ![0, 0, 0, 0], u = ![999, 1, -1, 999],
    V = ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]`:
   exact Jacobian `D = e ![1, 0]`, sharp Popoviciu tightness
   `‖D‖ = 1 = (1 / √2) * √(∑ j ∈ Win, (u j)²)`, and stale/future `999` completely masked!
2. `V = 2, β = 2, z = ![0, 0], v = ![1, -1]`:
   exact `β² * ceFisherQuad (β • z) v = 4 = (2² / 2) * ∑ (v i)²` sharpness amplification! -/
theorem swa_jac_temp_fisher_a31_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let Win := swaWin (T := 4) 1 2
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     let D := ∑ j ∈ Win, (p j * (u j - μ)) • V j
     HasDerivAt (fun s : ℝ => swaCausalAttnOut 1 (fun k => z k + s * u k) V 2) D 0 ∧
     D = e ![1, 0] ∧
     ‖D‖ = 1 ∧
     (1 / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) = 1 ∧
     ‖D‖ = (1 / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (let z : Fin 2 → ℝ := ![0, 0]
     let v : Fin 2 → ℝ := ![1, -1]
     let z2 : Fin 2 → ℝ := fun k => (2 : ℝ) * z k
     (2 : ℝ) ^ 2 * ceFisherQuad z2 v = 4 ∧
     (2 : ℝ) ^ 2 * ceFisherQuad z2 v = ((2 : ℝ) ^ 2 / 2) * ∑ i : Fin 2, (v i) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro e Win z u V p μ D
    have hWin : Win = ({1, 2} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> decide
    have hV_bound : ∀ j ∈ Win, ‖V j‖ ≤ (1 : ℝ) := by
      intro j hj
      rw [hWin] at hj
      have hj' : j = 1 ∨ j = 2 := by simpa using hj
      rcases hj' with rfl | rfl
      · have hsq : ‖V 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]
        nlinarith [norm_nonneg (V 1)]
      · have hsq : ‖V 2‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]
        nlinarith [norm_nonneg (V 2)]
    have hjac := swa_attn_score_jacobian_and_lipschitz 1 2 z u V hV_bound
    have hZ : ∑ k ∈ Win, Real.exp (z k) = 2 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      simp [z]; norm_num
    have hp1 : p 1 = 1 / 2 := by
      change swaCausalSmax 1 z 2 1 = 1 / 2
      unfold swaCausalSmax
      rw [if_pos (by decide : (2 : Fin 4).val ≤ (1 : Fin 4).val + 1 ∧ (1 : Fin 4).val ≤ (2 : Fin 4).val)]
      change Real.exp (z 1) / ∑ k ∈ Win, Real.exp (z k) = 1 / 2
      rw [hZ]; simp [z]
    have hp2 : p 2 = 1 / 2 := by
      change swaCausalSmax 1 z 2 2 = 1 / 2
      unfold swaCausalSmax
      rw [if_pos (by decide : (2 : Fin 4).val ≤ (2 : Fin 4).val + 1 ∧ (2 : Fin 4).val ≤ (2 : Fin 4).val)]
      change Real.exp (z 2) / ∑ k ∈ Win, Real.exp (z k) = 1 / 2
      rw [hZ]; simp [z]
    have hμ : μ = 0 := by
      change ∑ j ∈ Win, p j * u j = 0
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hp1, hp2]
      simp [u]
    have hD : D = e ![1, 0] := by
      change ∑ j ∈ Win, (p j * (u j - μ)) • V j = e ![1, 0]
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hp1, hp2, hμ]
      ext c; fin_cases c <;> simp [u, V, e] <;> norm_num
    have hD_norm : ‖D‖ = 1 := by
      rw [hD]
      have hsq : ‖e ![1, 0]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e]
      nlinarith [norm_nonneg (e ![1, 0])]
    have hu_sq : ∑ j ∈ Win, (u j) ^ 2 = 2 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      simp [u]; norm_num
    have hrhs : (1 / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) = 1 := by
      rw [hu_sq]
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
    have hd0 : HasDerivAt (fun s : ℝ => swaCausalAttnOut 1 (fun k => z k + s * u k) V 2) D 0 := by
      have hz0 : (fun k : Fin 4 => z k + (0 : ℝ) * u k) = z := by funext k; ring
      simpa only [hz0] using hjac.1 0
    exact ⟨hd0, hD, hD_norm, hrhs, by rw [hD_norm, hrhs]⟩
  · intro z v z2
    have hZ : ∑ i : Fin 2, Real.exp (z2 i) = 2 := by
      rw [Fin.sum_univ_two]; simp [z2, z]; norm_num
    have hs : ∀ i : Fin 2, smaxVec z2 i = 1 / 2 := fun i => by
      unfold smaxVec; rw [hZ]; fin_cases i <;> simp [z2, z]
    have hq : ceFisherQuad z2 v = 1 := by
      unfold ceFisherQuad
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [hs, v]; norm_num
    have h4 : (2 : ℝ) ^ 2 * ceFisherQuad z2 v = 4 := by rw [hq]; norm_num
    have hrhs : ((2 : ℝ) ^ 2 / 2) * ∑ i : Fin 2, (v i) ^ 2 = 4 := by
      rw [Fin.sum_univ_two]; simp [v]; norm_num
    exact ⟨h4, by rw [h4, hrhs]⟩

end Witnesses

end TheoryLab.NNSubRiemannian
