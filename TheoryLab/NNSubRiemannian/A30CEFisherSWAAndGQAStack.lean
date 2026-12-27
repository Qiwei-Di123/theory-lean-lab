import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack

/-!
# A30 (`A04 × A12 × A23 × A28 × A29` | Deepens `A-1`, `A-4`, `A-5` — **30th `A` milestone, opens Round 22, 152nd Lean file!**):
# Softmax `CE` Exact Fisher–Hessian `Var_p(v)` PSD/Popoviciu Curvature, `Z-Loss` Shift-Hessian `2 α_z` & `Sliding-Window (SWA)` `GQA + SwiGLU` Causal Stack

Opens Round 22 (`A30 → O31 → D30 → M31`) by proving:

1. **Softmax `CE` Exact Fisher–Hessian Identity & Sharp Spectral Bounds (`ce_fisher_hessian_and_zloss_shift_curvature`)**:
   - Defines `ceFisherQuad z v = ∑ i, p i * (v i) ^ 2 - (∑ i, p i * v i) ^ 2` where `p = smaxVec z`.
   - Proves `ceFisherQuad z v` literally equals the second directional derivative
     `d²/dt² [ceLoss p_tgt (z + t • v)] |_{t=0}` (with exact first derivative `∑ i, (smaxVec (z + t • v) i - p_tgt i) * v i` for all `t`).
   - Proves exact variance identity `ceFisherQuad z v = ∑ i, p i * (v i - μ) ^ 2`, exact shift
     nullspace `ceFisherQuad z (fun _ => c) = 0`, PSD `0 ≤ ceFisherQuad z v`, and exact sharp
     `1/2`-smoothness quadratic ceiling `ceFisherQuad z v ≤ (1 / 2) * ∑ i, (v i) ^ 2` via Popoviciu.
   - Proves exact shift-curvature contrast: `CE` loses strong convexity along `v = 1`
     (`ceFisherQuad z (fun _ => 1) = 0`), while `Z-Loss` restores exact positive second derivative
     `d²/dc² [zLoss α_z (z + c 1)] = 2 * α_z > 0` for all `c : ℝ`.

2. **`Sliding-Window Attention (SWA)` `GQA + SwiGLU` Full Causal Stack (`swa_causal_softmax_isolation_and_window`, `swa_gqa_swiglu_stack_bound`)**:
   - Defines `swaCausalSmax W z i j` restricting causal softmax to `i.val ≤ j.val + W ∧ j.val ≤ i.val`.
   - Proves exact masking outside the window (`i < j ∨ j.val + W < i.val`), simplex preservation,
     shift invariance, convex-hull norm bound, and exact single-layer future + stale-history isolation.
   - Proves exact KV-cache cap `min T (W + 1) * H_kv * d_v` with ratio
     `= (min T (W + 1) / T) * (H_kv / H) ≤ ((W + 1) / T) * (H_kv / H)`, uniform depth bound
     `‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * √H * B_v + D * G * U`, multi-layer future-token zero isolation,
     AND multi-layer `K * W` stale-history receptive-field isolation!

3. **Concrete Quantitative Witnesses (`ce_fisher_swa_gqa_a30_witness`)**:
   - `V = 2, z = ![0, 0], v = ![1, -1]`: sharp tightness `ceFisherQuad = 1 = (1/2) * ‖v‖₂²`;
   - `V = 4, α_z = 1/4`: exact `Z-Loss` shift curvature `= 1/2 > 0`;
   - `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4`: KV cache `8` vs full `40`
     (ratio `= 1/5`), `‖h 4 i‖ ≤ ‖h₀ i‖ + 4`, mutating stale token `0` leaves layer-1 SWA output at
     token `2` unchanged, and mutating future token `4` leaves all `L = 4` layers of token `0..3` unchanged!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Softmax `CE` Exact Fisher–Hessian Identity & `Z-Loss` Shift Curvature (`A04 × A23 × A29`) -/

section CEFisherHessian

/-- Exact Fisher / Hessian quadratic form of softmax cross-entropy at logits `z` along direction `v`. -/
noncomputable def ceFisherQuad {V : ℕ} (z v : Fin V → ℝ) : ℝ :=
  ∑ i : Fin V, smaxVec z i * (v i) ^ 2 - (∑ i : Fin V, smaxVec z i * v i) ^ 2

/-- Directional derivative of `lseVec` along `t ↦ z + t • v`. -/
lemma hasDerivAt_lseVec_dir {V : ℕ} (hV : 1 ≤ V) (z v : Fin V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lseVec (fun k => z k + s * v k))
      (∑ k : Fin V, smaxVec (fun j => z j + t * v j) k * v k) t := by
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ k : Fin V, Real.exp (z k + t * v k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ k : Fin V,
      HasDerivAt (fun s : ℝ => Real.exp (z k + s * v k)) (Real.exp (z k + t * v k) * v k) t := by
    intro k
    have hlin : HasDerivAt (fun s : ℝ => z k + s * v k) (v k) t := by
      simpa only [one_mul] using ((hasDerivAt_id t).mul_const (v k)).const_add (z k)
    exact hlin.exp
  have hsum : HasDerivAt (fun s : ℝ => ∑ k : Fin V, Real.exp (z k + s * v k))
      (∑ k : Fin V, Real.exp (z k + t * v k) * v k) t := by
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
  have hlog := hsum.log hZpos.ne'
  have hval : (∑ k : Fin V, Real.exp (z k + t * v k) * v k) /
      (∑ k : Fin V, Real.exp (z k + t * v k)) =
      ∑ k : Fin V, smaxVec (fun j => z j + t * v j) k * v k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold smaxVec; ring
  rw [hval] at hlog
  exact hlog

/-- Directional derivative of `smaxVec` coordinate `i` along `t ↦ z + t • v`. -/
lemma hasDerivAt_smaxVec_dir {V : ℕ} (hV : 1 ≤ V) (z v : Fin V → ℝ) (i : Fin V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => smaxVec (fun k => z k + s * v k) i)
      (smaxVec (fun k => z k + t * v k) i *
        (v i - ∑ k : Fin V, smaxVec (fun j => z j + t * v j) k * v k)) t := by
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  set Z : ℝ := ∑ k : Fin V, Real.exp (z k + t * v k)
  have hZpos : 0 < Z := Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ k : Fin V,
      HasDerivAt (fun s : ℝ => Real.exp (z k + s * v k)) (Real.exp (z k + t * v k) * v k) t := by
    intro k
    have hlin : HasDerivAt (fun s : ℝ => z k + s * v k) (v k) t := by
      simpa only [one_mul] using ((hasDerivAt_id t).mul_const (v k)).const_add (z k)
    exact hlin.exp
  have hsum : HasDerivAt (fun s : ℝ => ∑ k : Fin V, Real.exp (z k + s * v k))
      (∑ k : Fin V, Real.exp (z k + t * v k) * v k) t := by
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
  have hq := (hterm i).div hsum hZpos.ne'
  have hval : (Real.exp (z i + t * v i) * v i * Z -
      Real.exp (z i + t * v i) * ∑ k : Fin V, Real.exp (z k + t * v k) * v k) / Z ^ 2 =
      smaxVec (fun k => z k + t * v k) i *
        (v i - ∑ k : Fin V, smaxVec (fun j => z j + t * v j) k * v k) := by
    have hμ : (∑ k : Fin V, Real.exp (z k + t * v k) * v k) / Z =
        ∑ k : Fin V, smaxVec (fun j => z j + t * v j) k * v k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold smaxVec; ring
    have hsm : smaxVec (fun k => z k + t * v k) i = Real.exp (z i + t * v i) / Z := rfl
    rw [hsm, ← hμ]
    field_simp [hZpos.ne']
  rw [hval] at hq
  exact hq

/-- **A30 Theorem 1 (Softmax `CE` Exact Fisher–Hessian Identity, Popoviciu `1/2`-Smoothness & `Z-Loss` Shift Curvature)**:
1. Exact first and second directional derivatives of `ceLoss p_tgt (z + t • v)`, identifying
   `ceFisherQuad z v` as the exact Hessian quadratic form;
2. Exact variance identity `ceFisherQuad z v = ∑ i, smaxVec z i * (v i - μ) ^ 2`;
3. Exact shift nullspace `ceFisherQuad z (fun _ => c) = 0` and PSD `0 ≤ ceFisherQuad z v`;
4. Sharp `1/2`-smoothness quadratic ceiling `ceFisherQuad z v ≤ (1 / 2) * ∑ i, (v i) ^ 2` via Popoviciu;
5. Exact `Z-Loss` shift curvature `d/dc [zLoss α_z (z + c 1)] = 2 α_z (lseVec z + c)` and
   `d²/dc² [zLoss α_z (z + c 1)] = 2 α_z > 0` for all `c : ℝ`. -/
theorem ce_fisher_hessian_and_zloss_shift_curvature {V : ℕ} (hV : 1 ≤ V)
    {α_z : ℝ} (hα : 0 < α_z)
    (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let p := smaxVec z
    let μ : ℝ := ∑ j : Fin V, p j * v j
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => z k + s * v k))
        (∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i) t) ∧
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i)
      (ceFisherQuad z v) 0 ∧
    (ceFisherQuad z v = ∑ i : Fin V, p i * (v i - μ) ^ 2) ∧
    (∀ c : ℝ, ceFisherQuad z (fun _ => c) = 0) ∧
    (0 ≤ ceFisherQuad z v) ∧
    (ceFisherQuad z v ≤ (1 / 2) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => z j + s)) (2 * α_z * (lseVec z + c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * (lseVec z + s)) (2 * α_z) c ∧
      0 < 2 * α_z) := by
  intro p μ
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ i : Fin V, Real.exp (z i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hp_nn : ∀ i : Fin V, 0 ≤ p i := fun i =>
    div_nonneg (Real.exp_pos _).le hZpos.le
  have hps : ∑ i : Fin V, p i = 1 := by
    change ∑ i : Fin V, Real.exp (z i) / ∑ k : Fin V, Real.exp (z k) = 1
    rw [← Finset.sum_div, div_self hZpos.ne']
  have hce_eq : ∀ u : Fin V → ℝ, ceLoss p_tgt u = lseVec u - ∑ i : Fin V, p_tgt i * u i := by
    intro u; unfold ceLoss logSmax
    have hsplit : ∑ i : Fin V, p_tgt i * (u i - lseVec u) =
        (∑ i : Fin V, p_tgt i * u i) - (∑ i : Fin V, p_tgt i) * lseVec u := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, hp_sum, one_mul]; ring
  have hderiv1 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => z k + s * v k))
        (∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i) t := by
    intro t
    have hlin_term : ∀ i : Fin V,
        HasDerivAt (fun s : ℝ => p_tgt i * (z i + s * v i)) (p_tgt i * v i) t := by
      intro i
      have h1 : HasDerivAt (fun s : ℝ => z i + s * v i) (v i) t := by
        simpa only [one_mul] using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
      exact h1.const_mul (p_tgt i)
    have hlin : HasDerivAt (fun s : ℝ => ∑ i : Fin V, p_tgt i * (z i + s * v i))
        (∑ i : Fin V, p_tgt i * v i) t := by
      exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hlin_term i)
    have hdiff := (hasDerivAt_lseVec_dir hV z v t).sub hlin
    have hval : (∑ k : Fin V, smaxVec (fun j => z j + t * v j) k * v k) -
        ∑ i : Fin V, p_tgt i * v i =
        ∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hval] at hdiff
    exact hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hce_eq _)
  have hderiv2 : HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i)
      (ceFisherQuad z v) 0 := by
    have hterm : ∀ i : Fin V,
        HasDerivAt (fun t : ℝ => (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i)
          ((p i * (v i - μ)) * v i) 0 := by
      intro i
      have hs := (hasDerivAt_smaxVec_dir hV z v i 0).sub_const (p_tgt i)
      have hm := hs.mul_const (v i)
      have hz0 : (fun k : Fin V => z k + (0 : ℝ) * v k) = z := by funext k; ring
      simpa only [hz0] using hm
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    have hval : ∑ i : Fin V, p i * (v i - μ) * v i = ceFisherQuad z v := by
      unfold ceFisherQuad
      have hexp : ∀ i : Fin V, p i * (v i - μ) * v i = p i * (v i) ^ 2 - μ * (p i * v i) :=
        fun i => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change ∑ i : Fin V, p i * (v i) ^ 2 - μ * μ = ∑ i : Fin V, p i * (v i) ^ 2 - μ ^ 2
      ring
    simpa only [hval] using hsum
  have hvar : ceFisherQuad z v = ∑ i : Fin V, p i * (v i - μ) ^ 2 := by
    unfold ceFisherQuad
    have hexp : ∀ i : Fin V,
        p i * (v i - μ) ^ 2 = p i * (v i) ^ 2 - 2 * μ * (p i * v i) + μ ^ 2 * p i :=
      fun i => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hps]
    change ∑ i : Fin V, p i * (v i) ^ 2 - μ ^ 2 =
      ∑ i : Fin V, p i * (v i) ^ 2 - 2 * μ * μ + μ ^ 2 * 1
    ring
  have hnull : ∀ c : ℝ, ceFisherQuad z (fun _ => c) = 0 := by
    intro c; unfold ceFisherQuad
    change (∑ i : Fin V, p i * c ^ 2) - (∑ i : Fin V, p i * c) ^ 2 = 0
    rw [← Finset.sum_mul, ← Finset.sum_mul, hps, one_mul, one_mul]; ring
  have hpsd : 0 ≤ ceFisherQuad z v := by
    rw [hvar]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (sq_nonneg _)
  have hhalf : ceFisherQuad z v ≤ (1 / 2) * ∑ i : Fin V, (v i) ^ 2 := by
    obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    set m : ℝ := (v a + v b) / 2
    have hshift_var : ∑ i : Fin V, p i * (v i - m) ^ 2 =
        ∑ i : Fin V, p i * (v i - μ) ^ 2 + (μ - m) ^ 2 := by
      have h1 : ∀ i : Fin V,
          p i * (v i - m) ^ 2 =
            p i * (v i - μ) ^ 2 + 2 * (μ - m) * (p i * (v i - μ)) + (μ - m) ^ 2 * p i :=
        fun i => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hps]
      have hcenter : ∑ i : Fin V, p i * (v i - μ) = 0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul]
        change μ - μ = 0; ring
      rw [hcenter]; ring
    have hpop : ceFisherQuad z v ≤ (v b - v a) ^ 2 / 4 := by
      calc ceFisherQuad z v = ∑ i : Fin V, p i * (v i - μ) ^ 2 := hvar
        _ ≤ ∑ i : Fin V, p i * (v i - m) ^ 2 := by linarith [hshift_var, sq_nonneg (μ - m)]
        _ ≤ ∑ i : Fin V, p i * ((v b - v a) ^ 2 / 4) := Finset.sum_le_sum fun i hi => by
            apply mul_le_mul_of_nonneg_left _ (hp_nn i)
            have hlo : v a ≤ v i := ha_min i hi
            have hhi : v i ≤ v b := hb_max i hi
            dsimp only [m]
            nlinarith
        _ = (∑ i : Fin V, p i) * ((v b - v a) ^ 2 / 4) := (Finset.sum_mul _ _ _).symm
        _ = (v b - v a) ^ 2 / 4 := by rw [hps, one_mul]
    by_cases hab : a = b
    · subst hab
      have hnn : 0 ≤ ∑ i : Fin V, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [hpop]
    · have hpair : (v a) ^ 2 + (v b) ^ 2 ≤ ∑ i : Fin V, (v i) ^ 2 := by
        have hsub : ({a, b} : Finset (Fin V)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => sq_nonneg (v i))
        simpa [Finset.sum_pair hab] using hle
      nlinarith [hpop, hpair, sq_nonneg (v a + v b)]
  have hzcurv : ∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => z j + s)) (2 * α_z * (lseVec z + c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * (lseVec z + s)) (2 * α_z) c ∧
      0 < 2 * α_z := by
    intro c
    have hshift : ∀ s : ℝ, zLoss α_z (fun j => z j + s) = α_z * (lseVec z + s) ^ 2 :=
      (palm_olmo_zloss_geometry hV hα z).2.1
    have hd1 : HasDerivAt (fun s : ℝ => zLoss α_z (fun j => z j + s))
        (2 * α_z * (lseVec z + c)) c := by
      have h1 : HasDerivAt (fun s : ℝ => α_z * (lseVec z + s) ^ 2)
          (2 * α_z * (lseVec z + c)) c := by
        have hpow := (((hasDerivAt_id c).const_add (lseVec z)).pow 2).const_mul α_z
        simpa only [id_eq, Nat.cast_ofNat, mul_one] using
          (hpow.congr_deriv (by ring : α_z * (2 * (lseVec z + c) ^ (2 - 1) * 1) =
            2 * α_z * (lseVec z + c)))
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hshift)
    have hd2 : HasDerivAt (fun s : ℝ => 2 * α_z * (lseVec z + s)) (2 * α_z) c := by
      have h1 := ((hasDerivAt_id c).const_add (lseVec z)).const_mul (2 * α_z)
      simpa only [id_eq, mul_one] using h1
    exact ⟨hd1, hd2, by linarith⟩
  exact ⟨hderiv1, hderiv2, hvar, hnull, hpsd, hhalf, hzcurv⟩

end CEFisherHessian

/-! ### 2. `Sliding-Window Attention (SWA)` `GQA + SwiGLU` Full Causal Stack (`A12 × A29`) -/

section SWAGQAStack

/-- Causal sliding-window softmax attention weight (`i - W ≤ j ≤ i`, written as `i ≤ j + W ∧ j ≤ i` to avoid `ℕ` truncation). -/
noncomputable def swaCausalSmax {T : ℕ} (W : ℕ) (z : Fin T → ℝ) (i j : Fin T) : ℝ :=
  if i.val ≤ j.val + W ∧ j.val ≤ i.val then
    Real.exp (z j) /
      ∑ k ∈ Finset.univ.filter (fun k : Fin T => i.val ≤ k.val + W ∧ k.val ≤ i.val), Real.exp (z k)
  else 0

/-- Single-head causal sliding-window attention output at query position `i`. -/
noncomputable def swaCausalAttnOut {T d : ℕ} (W : ℕ) (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin T, swaCausalSmax W z i j • V j

/-- **A30 Theorem 2a (Sliding-Window Causal Softmax Simplex, Convex Hull & Future+Stale Isolation)**:
For ANY `T, d, W : ℕ` and query index `i : Fin T`:
1. Zero outside the window (`i < j ∨ j.val + W < i.val`);
2. Exact simplex preservation (`0 ≤ p_j` and `∑ j, p_j = 1`);
3. Exact shift invariance;
4. Exact future AND stale-history zero isolation (depends only on `i.val ≤ j.val + W ∧ j.val ≤ i.val`);
5. Window convex-hull bound `‖swaCausalAttnOut W z V i‖ ≤ B`. -/
theorem swa_causal_softmax_isolation_and_window {T d : ℕ} (W : ℕ) (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    (∀ j : Fin T, (i < j ∨ j.val + W < i.val) → swaCausalSmax W z i j = 0) ∧
    ((∀ j : Fin T, 0 ≤ swaCausalSmax W z i j) ∧ ∑ j : Fin T, swaCausalSmax W z i j = 1) ∧
    (∀ c : ℝ, swaCausalSmax W (fun j => z j + c) i = swaCausalSmax W z i) ∧
    (∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z' j = z j) →
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → V' j = V j) →
      swaCausalSmax W z' i = swaCausalSmax W z i ∧
      swaCausalAttnOut W z' V' i = swaCausalAttnOut W z V i) ∧
    (∀ B : ℝ, (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → ‖V j‖ ≤ B) →
      ‖swaCausalAttnOut W z V i‖ ≤ B) := by
  let Win := Finset.univ.filter (fun k : Fin T => i.val ≤ k.val + W ∧ k.val ≤ i.val)
  have hWin_ne : Win.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩⟩
  have hZpos : 0 < ∑ k ∈ Win, Real.exp (z k) := Finset.sum_pos (fun k _ => Real.exp_pos _) hWin_ne
  have hmask : ∀ j : Fin T, (i < j ∨ j.val + W < i.val) → swaCausalSmax W z i j = 0 := by
    intro j hj; unfold swaCausalSmax
    exact if_neg (by rcases hj with h | h <;> intro ⟨h1, h2⟩ <;> omega)
  have hnn : ∀ j : Fin T, 0 ≤ swaCausalSmax W z i j := fun j => by
    unfold swaCausalSmax; split_ifs
    · exact div_nonneg (Real.exp_pos _).le hZpos.le
    · exact le_rfl
  have hsum1 : ∑ j : Fin T, swaCausalSmax W z i j = 1 := by
    unfold swaCausalSmax
    have hfilt : ∑ j : Fin T, (if i.val ≤ j.val + W ∧ j.val ≤ i.val then
        Real.exp (z j) / ∑ k ∈ Win, Real.exp (z k) else 0) =
        ∑ j ∈ Win, (Real.exp (z j) / ∑ k ∈ Win, Real.exp (z k)) := by
      rw [← Finset.sum_filter]
    rw [hfilt, ← Finset.sum_div, div_self hZpos.ne']
  have hshift : ∀ c : ℝ, swaCausalSmax W (fun j => z j + c) i = swaCausalSmax W z i := by
    intro c; funext j; unfold swaCausalSmax
    split_ifs
    · have hsum : ∑ k ∈ Win, Real.exp (z k + c) = (∑ k ∈ Win, Real.exp (z k)) * Real.exp c := by
        simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
      rw [Real.exp_add, hsum, mul_div_mul_right _ _ (Real.exp_pos c).ne']
    · rfl
  have hiso : ∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z' j = z j) →
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → V' j = V j) →
      swaCausalSmax W z' i = swaCausalSmax W z i ∧
      swaCausalAttnOut W z' V' i = swaCausalAttnOut W z V i := by
    intro z' V' hz' hV'
    have hden : ∑ k ∈ Win, Real.exp (z' k) = ∑ k ∈ Win, Real.exp (z k) :=
      Finset.sum_congr rfl fun k hk => by rw [hz' k (Finset.mem_filter.mp hk).2]
    have hsm : swaCausalSmax W z' i = swaCausalSmax W z i := by
      funext j; unfold swaCausalSmax
      by_cases hj : i.val ≤ j.val + W ∧ j.val ≤ i.val
      · rw [if_pos hj, if_pos hj, hz' j hj, hden]
      · rw [if_neg hj, if_neg hj]
    refine ⟨hsm, ?_⟩
    unfold swaCausalAttnOut
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i.val ≤ j.val + W ∧ j.val ≤ i.val
    · rw [hsm, hV' j hj]
    · have hz1 : swaCausalSmax W z' i j = 0 := by unfold swaCausalSmax; exact if_neg hj
      have hz2 : swaCausalSmax W z i j = 0 := by unfold swaCausalSmax; exact if_neg hj
      rw [hz1, hz2, zero_smul, zero_smul]
  have hhull : ∀ B : ℝ, (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → ‖V j‖ ≤ B) →
      ‖swaCausalAttnOut W z V i‖ ≤ B := by
    intro B hB
    calc ‖∑ j : Fin T, swaCausalSmax W z i j • V j‖
        ≤ ∑ j : Fin T, ‖swaCausalSmax W z i j • V j‖ := norm_sum_le _ _
      _ = ∑ j : Fin T, swaCausalSmax W z i j * ‖V j‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn j)]
      _ ≤ ∑ j : Fin T, swaCausalSmax W z i j * B := Finset.sum_le_sum fun j _ => by
          by_cases hj : i.val ≤ j.val + W ∧ j.val ≤ i.val
          · exact mul_le_mul_of_nonneg_left (hB j hj) (hnn j)
          · have h0 : swaCausalSmax W z i j = 0 := by unfold swaCausalSmax; exact if_neg hj
            rw [h0, zero_mul, zero_mul]
      _ = (∑ j : Fin T, swaCausalSmax W z i j) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hsum1, one_mul]
  exact ⟨hmask, ⟨hnn, hsum1⟩, hshift, hiso, hhull⟩

/-- Concatenated multi-head sliding-window causal attention output vector in `ℝ^{H × d_v}`. -/
noncomputable def concatSWACausalHeads {H T d_v : ℕ} (W : ℕ)
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (i : Fin T) : EuclideanSpace ℝ (Fin H × Fin d_v) :=
  (WithLp.equiv 2 (Fin H × Fin d_v → ℝ)).symm (fun p => swaCausalAttnOut W (z p.1) (V p.1) i p.2)

/-- Single `Pre-Norm` `SWA` concatenated `MHA + MLP` Transformer block. -/
noncomputable def swaMHACatBlockStep {H T d d_v : ℕ} (W : ℕ) (ε α β : ℝ)
    (z : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Fin T → EuclideanSpace ℝ (Fin d) :=
  let u := rmsNormEpsSeq ε x
  let y : Fin T → EuclideanSpace ℝ (Fin d) :=
    fun i => x i + α • W_O_cat (concatSWACausalHeads W (z u i) (V u) i)
  fun i => y i + β • mlp (rmsNormEpsVec ε (y i))

/-- `L`-layer stack of `Pre-Norm` `SWA` concatenated `MHA + MLP` Transformer blocks. -/
noncomputable def swaMHACatBlockStack {H T d d_v : ℕ} (W : ℕ) (ε α β : ℝ)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) : ℕ → Fin T → EuclideanSpace ℝ (Fin d)
  | 0 => h₀
  | ℓ + 1 => swaMHACatBlockStep W ε α β (z ℓ) (V ℓ) (W_O_cat ℓ) (mlp ℓ)
      (swaMHACatBlockStack W ε α β z V W_O_cat mlp h₀ ℓ)

/-- **A30 Theorem 2b (`Sliding-Window Attention` `GQA + SwiGLU` Full Causal Stack)**:
Proves:
1. Exact KV-cache cap ratio `(min T (W + 1) * H_kv * d_v) / (T * H * d_v) = (min T (W + 1) / T) * (H_kv / H)`;
2. Explicit upper bound `≤ ((W + 1) / T) * (H_kv / H)`;
3. Uniform dimension-free depth bound `‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * √H * B_v + D * G * U`;
4. Exact multi-layer future-token zero isolation (`j ≤ i`);
5. Exact multi-layer receptive-field / stale-history isolation (`i.val ≤ j.val + K * W ∧ j.val ≤ i.val`)! -/
theorem swa_gqa_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v)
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
    (hz_window : ∀ ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_window : ∀ ℓ u u' (i : Fin T),
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hk : Fin H_kv, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → V_kv ℓ u' hk j = V_kv ℓ u hk j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V := gqaLift grp V_kv
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := swaMHACatBlockStack W ε α α z V W_O_cat mlp h₀
    let h' := swaMHACatBlockStack W ε α α z V W_O_cat mlp h₀'
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j) ∧
    (∀ K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' K i = h K i) := by
  intro α V mlp h h'
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdv_ne : (d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkv_eq : ((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ)) := by
    push_cast; field_simp [hT_ne, hH_ne, hdv_ne]
  have hkv_le : ((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ)) := by
    rw [hkv_eq]
    have hmin_le : ((min T (W + 1) : ℕ) : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.min_le_right T (W + 1)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmin_le (Nat.cast_nonneg T))
      (by positivity)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos one_pos hLpos
  have hnorm_lt : ∀ x : EuclideanSpace ℝ (Fin d), ‖rmsNormEpsVec ε x‖ < 1 :=
    (rmsnorm_eps_contraction_and_leakage (E := EuclideanSpace ℝ (Fin d)) hε).1
  have hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ D * G * U := by
    intro ℓ u hu
    have hb := (swiglu_ffn_dim_free_bound (W_gate ℓ) (W_up ℓ) (W_down ℓ) hG hU hD
      (hWg ℓ) (hWu ℓ) (hWd ℓ)).2.2 u
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hDGU : 0 ≤ D * G * U := by positivity
    calc ‖mlp ℓ u‖ ≤ D * G * U * ‖u‖ ^ 2 := hb
      _ ≤ D * G * U * 1 := mul_le_mul_of_nonneg_left hu2 hDGU
      _ = D * G * U := mul_one _
  have hcat_cap : ∀ ℓ (x : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T),
      ‖W_O_cat ℓ (concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i)‖ ≤
        L_tot_cat * Real.sqrt (H : ℝ) * B_v := by
    intro ℓ x i
    have hnorm_sq : ‖concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i‖ ^ 2 ≤
        (H : ℝ) * B_v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hhd_sq : ∀ hd : Fin H,
          ∑ j : Fin d_v, ‖concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i)
            (V ℓ (rmsNormEpsSeq ε x)) i (hd, j)‖ ^ 2 ≤ B_v ^ 2 := by
        intro hd
        have heq : ∑ j : Fin d_v, ‖concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i)
            (V ℓ (rmsNormEpsSeq ε x)) i (hd, j)‖ ^ 2 =
            ‖swaCausalAttnOut W (z ℓ (rmsNormEpsSeq ε x) i hd) (V ℓ (rmsNormEpsSeq ε x) hd) i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; rfl
        rw [heq]
        have hcap := (swa_causal_softmax_isolation_and_window W (z ℓ (rmsNormEpsSeq ε x) i hd)
          (V ℓ (rmsNormEpsSeq ε x) hd) i).2.2.2.2 B_v
          (fun j _ => hV_bound ℓ _ (grp hd) j (fun k => hnorm_lt (x k)))
        exact pow_le_pow_left₀ (norm_nonneg _) hcap 2
      calc ∑ hd : Fin H, ∑ j : Fin d_v, ‖concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i)
              (V ℓ (rmsNormEpsSeq ε x)) i (hd, j)‖ ^ 2
          ≤ ∑ _hd : Fin H, B_v ^ 2 := Finset.sum_le_sum fun hd _ => hhd_sq hd
        _ = (H : ℝ) * B_v ^ 2 := by simp
    have hcat_le : ‖concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i‖ ≤
        Real.sqrt (H : ℝ) * B_v := by
      have hrhs_sq : (Real.sqrt (H : ℝ) * B_v) ^ 2 = (H : ℝ) * B_v ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
      have hrhs_nn : 0 ≤ Real.sqrt (H : ℝ) * B_v := by positivity
      nlinarith [norm_nonneg (concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i)
        (V ℓ (rmsNormEpsSeq ε x)) i)]
    calc ‖W_O_cat ℓ (concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i)‖
        ≤ L_tot_cat * ‖concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) i)
            (V ℓ (rmsNormEpsSeq ε x)) i‖ := hWO ℓ _
      _ ≤ L_tot_cat * (Real.sqrt (H : ℝ) * B_v) := mul_le_mul_of_nonneg_left hcat_le hLcat
      _ = L_tot_cat * Real.sqrt (H : ℝ) * B_v := by ring
  have hstep_le : ∀ ℓ i, ‖h (ℓ + 1) i‖ ≤
      ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) := by
    intro ℓ i
    let u := rmsNormEpsSeq ε (h ℓ)
    let y : Fin T → EuclideanSpace ℝ (Fin d) :=
      fun j => h ℓ j + α • W_O_cat ℓ (concatSWACausalHeads W (z ℓ u j) (V ℓ u) j)
    have hy_le : ‖y i‖ ≤ ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v) := by
      calc ‖h ℓ i + α • W_O_cat ℓ (concatSWACausalHeads W (z ℓ u i) (V ℓ u) i)‖
          ≤ ‖h ℓ i‖ + ‖α • W_O_cat ℓ (concatSWACausalHeads W (z ℓ u i) (V ℓ u) i)‖ := norm_add_le _ _
        _ = ‖h ℓ i‖ + α * ‖W_O_cat ℓ (concatSWACausalHeads W (z ℓ u i) (V ℓ u) i)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        _ ≤ ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v) := by
            linarith [mul_le_mul_of_nonneg_left (hcat_cap ℓ (h ℓ) i) hα_pos.le]
    have hm_le : ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤ D * G * U :=
      hmlp_bound ℓ _ (hnorm_lt (y i))
    change ‖y i + α • mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤
      ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U)
    calc ‖y i + α • mlp ℓ (rmsNormEpsVec ε (y i))‖
        ≤ ‖y i‖ + ‖α • mlp ℓ (rmsNormEpsVec ε (y i))‖ := norm_add_le _ _
      _ = ‖y i‖ + α * ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      _ ≤ ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) := by
          linarith [mul_le_mul_of_nonneg_left hm_le hα_pos.le]
  have hcum : ∀ K i, ‖h K i‖ ≤
      ‖h₀ i‖ + (K : ℝ) * (α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U)) := by
    intro K
    induction K with
    | zero => intro i; simp [h, swaMHACatBlockStack]
    | succ k ih => intro i; push_cast; linarith [hstep_le k i, ih i]
  have hbound : ∀ i : Fin T,
      ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U := by
    intro i
    have hL_eq : (L : ℝ) * (α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U)) =
        L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U := by
      dsimp only [α]; field_simp [hLpos.ne']
    linarith [hcum L i]
  have hstep_iso : ∀ ℓ (x x' : Fin T → EuclideanSpace ℝ (Fin d)) (j : Fin T),
      (∀ k : Fin T, (j.val ≤ k.val + W ∧ k.val ≤ j.val) → x' k = x k) →
      swaMHACatBlockStep W ε α α (z ℓ) (V ℓ) (W_O_cat ℓ) (mlp ℓ) x' j =
      swaMHACatBlockStep W ε α α (z ℓ) (V ℓ) (W_O_cat ℓ) (mlp ℓ) x j := by
    intro ℓ x x' j hwin
    have hu_eq : ∀ k : Fin T, (j.val ≤ k.val + W ∧ k.val ≤ j.val) →
        rmsNormEpsSeq ε x' k = rmsNormEpsSeq ε x k := by
      intro k hk; unfold rmsNormEpsSeq; rw [hwin k hk]
    have hcat_eq : concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x') j) (V ℓ (rmsNormEpsSeq ε x')) j =
        concatSWACausalHeads W (z ℓ (rmsNormEpsSeq ε x) j) (V ℓ (rmsNormEpsSeq ε x)) j := by
      ext ⟨hd, c⟩
      change swaCausalAttnOut W (z ℓ (rmsNormEpsSeq ε x') j hd) (V ℓ (rmsNormEpsSeq ε x') hd) j c =
        swaCausalAttnOut W (z ℓ (rmsNormEpsSeq ε x) j hd) (V ℓ (rmsNormEpsSeq ε x) hd) j c
      have hout := ((swa_causal_softmax_isolation_and_window W (z ℓ (rmsNormEpsSeq ε x) j hd)
        (V ℓ (rmsNormEpsSeq ε x) hd) j).2.2.2.1
        (z ℓ (rmsNormEpsSeq ε x') j hd) (V ℓ (rmsNormEpsSeq ε x') hd)
        (fun k hk => hz_window ℓ _ _ j hu_eq hd k hk)
        (fun k hk => hV_window ℓ _ _ j hu_eq (grp hd) k hk)).2
      exact congrArg (fun v => v c) hout
    have hxj : x' j = x j := hwin j ⟨by omega, le_rfl⟩
    unfold swaMHACatBlockStep
    dsimp only
    rw [hxj, hcat_eq]
  have hfut : ∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j := by
    intro K
    induction K with
    | zero => intro i hp j hj; exact hp j hj
    | succ ℓ ih =>
      intro i hp j hj
      exact hstep_iso ℓ (h ℓ) (h' ℓ) j (fun k hk => ih i hp k (le_trans hk.2 hj))
  have hrf : ∀ K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' K i = h K i := by
    intro K
    induction K with
    | zero =>
      intro i hp
      exact hp i ⟨by simp, le_rfl⟩
    | succ ℓ ih =>
      intro i hp
      refine hstep_iso ℓ (h ℓ) (h' ℓ) i fun k hk => ih k fun j hj => hp j ⟨?_, le_trans hj.2 hk.2⟩
      have hmul : (ℓ + 1) * W = ℓ * W + W := Nat.succ_mul ℓ W
      omega
  exact ⟨hkv_eq, hkv_le, hbound, hfut, hrf⟩

end SWAGQAStack

/-! ### 3. Concrete Quantitative Witnesses (`ce_fisher_swa_gqa_a30_witness`) -/

section Witnesses

/-- **A30 Theorem 3 (Concrete Quantitative Witnesses — 30th `A` Milestone, Opens Round 22, 152nd Lean File!)**:
1. `V = 2, z = ![0, 0], v = ![1, -1]`: sharp tightness `ceFisherQuad z v = 1 = (1/2) * ∑ v_i²`;
2. `V = 4, α_z = 1/4, z = ![2, 2, 2, 2]`: exact `Z-Loss` shift curvature `d²/dc² = 1/2 > 0`;
3. `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4`:
   - KV cache `8` vs full `40` (ratio `= 1/5`);
   - Uniform bound `‖h 4 i‖ ≤ ‖h₀ i‖ + 4`;
   - Mutating stale token `0` to `(999, 999)` leaves layer-1 SWA attention output at token `2` unchanged;
   - Mutating future token `4` to `(999, 999)` leaves all `L = 4` layers of tokens `0..3` unchanged! -/
theorem ce_fisher_swa_gqa_a30_witness :
    (let z : Fin 2 → ℝ := ![0, 0]
     let v : Fin 2 → ℝ := ![1, -1]
     ceFisherQuad z v = 1 ∧
     ceFisherQuad z v = (1 / 2) * ∑ i : Fin 2, (v i) ^ 2) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     ∀ c : ℝ,
       HasDerivAt (fun s : ℝ => zLoss (1 / 4) (fun j => z j + s))
         ((1 / 2) * (lseVec z + c)) c ∧
       HasDerivAt (fun s : ℝ => (1 / 2) * (lseVec z + s)) (1 / 2) c) ∧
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
     let z : ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ u i _ j => inner ℝ (u i) (u j)
     let V_kv : ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u _ j => u j
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_stale : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_fut : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![999, 999]]
     min 5 (1 + 1) * 2 * 2 = 8 ∧
     5 * 4 * 2 = 40 ∧
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     (∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (swaCausalAttnOut 1 (z 0 h_stale 2 0) (V_kv 0 h_stale 0) 2 =
       swaCausalAttnOut 1 (z 0 h₀ 2 0) (V_kv 0 h₀ 0) 2) ∧
     (∀ j : Fin 5, j ≤ 3 →
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp h_fut 4 j =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp h₀ 4 j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z v
    have hZ : ∑ i : Fin 2, Real.exp (z i) = 2 := by
      rw [Fin.sum_univ_two]; simp [z]; norm_num
    have hs : ∀ i : Fin 2, smaxVec z i = 1 / 2 := fun i => by
      unfold smaxVec; rw [hZ]; fin_cases i <;> simp [z]
    have hq : ceFisherQuad z v = 1 := by
      unfold ceFisherQuad
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [hs, v]; norm_num
    have hv : (1 / 2 : ℝ) * ∑ i : Fin 2, (v i) ^ 2 = 1 := by
      rw [Fin.sum_univ_two]; simp [v]; norm_num
    exact ⟨hq, by rw [hq, hv]⟩
  · intro z c
    have h1 := (ce_fisher_hessian_and_zloss_shift_curvature (V := 4) (α_z := 1 / 4)
      (by norm_num) (by norm_num) (fun _ => (1 / 4 : ℝ)) z (fun _ => 1)
      (by rw [Fin.sum_univ_four]; norm_num)).2.2.2.2.2.2 c
    exact ⟨by simpa only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using h1.1,
           by simpa only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using h1.2.1⟩
  · intro e grp W_O_cat W_gu W_d mlp z V_kv h₀ h_stale h_fut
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
        simp [W_d, e]; nlinarith [sq_nonneg (w 2), sq_abs (w 0), sq_abs (w 1)]
      nlinarith [norm_nonneg (W_d 0 w), norm_nonneg w]
    have hg := swa_gqa_swiglu_stack_bound (H := 4) (H_kv := 2) (T := 5) (d := 2) (d_v := 2)
      (d_ff := 3) (L := 4) 1 (by norm_num) (by norm_num) (by norm_num) grp
      (ε := 1 / 4) (L_tot_cat := 1) (B_v := 1) (G := 1) (U := 1) (D := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      z V_kv W_O_cat hWO W_gu W_gu W_d hWg hWg hWd
      (fun _ u _ j hu => (hu j).le)
      (fun _ u u' i hu _ j hj => by
        dsimp only [z]; rw [hu i ⟨by omega, le_rfl⟩, hu j hj])
      (fun _ u u' i hu _ j hj => by
        dsimp only [V_kv]; rw [hu j hj])
      h₀ h_fut
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ (x : Fin 5 → EuclideanSpace ℝ (Fin 2)),
        swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) z (gqaLift grp V_kv) W_O_cat mlp x 4 =
        swaMHACatBlockStack 1 (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ))
          z (gqaLift grp V_kv) W_O_cat mlp x 4 :=
      fun x => congrArg (fun α => swaMHACatBlockStack 1 (1 / 4) α α z (gqaLift grp V_kv)
        W_O_cat mlp x 4) h14.symm
    have hstale_eq : swaCausalAttnOut 1 (z 0 h_stale 2 0) (V_kv 0 h_stale 0) 2 =
        swaCausalAttnOut 1 (z 0 h₀ 2 0) (V_kv 0 h₀ 0) 2 := by
      have hwin : ∀ j : Fin 5, ((2 : Fin 5).val ≤ j.val + 1 ∧ j.val ≤ (2 : Fin 5).val) →
          h_stale j = h₀ j := by
        intro j hj; fin_cases j <;> simp_all [h_stale, h₀]
      exact ((swa_causal_softmax_isolation_and_window 1 (z 0 h₀ 2 0) (V_kv 0 h₀ 0) 2).2.2.2.1
        (z 0 h_stale 2 0) (V_kv 0 h_stale 0)
        (fun j hj => by dsimp only [z]; rw [hwin 2 ⟨by omega, le_rfl⟩, hwin j hj])
        (fun j hj => by dsimp only [V_kv]; rw [hwin j hj])).2
    refine ⟨by norm_num, by norm_num, by norm_num, fun i => ?_, hstale_eq, fun j hj => ?_⟩
    · rw [hst h₀]
      have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by norm_num
      exact le_of_eq_of_le (by congr 1) ((hg.2.2.1 i).trans_eq (by rw [h4]; ring))
    · rw [hst h_fut, hst h₀]
      exact hg.2.2.2.1 4 3 (fun k hk => by fin_cases k <;> simp_all [h₀, h_fut]) j hj

end Witnesses

end TheoryLab.NNSubRiemannian
