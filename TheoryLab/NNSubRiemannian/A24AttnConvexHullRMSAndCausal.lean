import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A24 (`A01 × A03 × A05 × A16 × A18 × A22 × A23 × D23 × M24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 16):
# `Attention` Output Convex-Hull & `TV` Sensitivity, `RMSNorm` `ε > 0` Global Contraction & Exact Radial Leakage, and `Causal-Masked` Future-Token Zero Isolation

Opens Round 16 (`A24 → O25 → D24 → M25`) with three core Transformer architecture theorems:

1. **`Softmax` Attention Output Convex-Hull Bound, `1`-Lipschitz Value Mixing & `TV` Logit Sensitivity
   (`attn_convex_hull_value_and_tv_sensitivity`)**:
   - Reuses `M22.smaxVec` and `M16.tvDist`.
   - Defines `smaxAttnOut z V = ∑ j, smaxVec z j • V j`.
   - For ANY `T ≥ 1, d : ℕ`, logits `z, w`, value vectors `V, V' : Fin T → EuclideanSpace ℝ (Fin d)`,
     and bounds `‖V j‖ ≤ B`, `‖V j - V' j‖ ≤ B'`:
     - Exact convex-hull norm cap: **`‖smaxAttnOut z V‖ ≤ B`**;
     - Exact `1`-Lipschitz value mixing: **`‖smaxAttnOut z V - smaxAttnOut z V'‖ ≤ B'`**;
     - Exact `TV` logit sensitivity: **`‖smaxAttnOut z V - smaxAttnOut w V‖ ≤ 2 * B * tvDist (smaxVec z) (smaxVec w)`**;
     - Exact shift invariance: **`smaxAttnOut (fun j => z j + c) V = smaxAttnOut z V`**.

2. **`RMSNorm` `ε > 0` Global Strict Ball Contraction, Exact Radial Leakage & `ε → 0⁺` Recovery
   (`rmsnorm_eps_contraction_and_leakage`)**:
   - Over ANY real inner-product space `E` and `ε > 0`, defines `rmsNormEpsVec ε x = (√(‖x‖² + ε))⁻¹ • x`.
   - Uniform strict bound: **`‖rmsNormEpsVec ε x‖ < 1`** for ALL `x : E` (even `x = 0`!);
   - Exact radial derivative (even at `x = 0`!):
     **`HasDerivAt (t ↦ rmsNormEpsVec ε ((1 + t) • x)) ((ε / (‖x‖² + ε)) • rmsNormEpsVec ε x) 0`**;
   - Exact `ε → 0⁺` recovery (`x ≠ 0`): **`Tendsto (ε ↦ ‖rmsNormEpsVec ε x‖) (nhdsWithin 0 (Ioi 0)) (nhds 1)`**.

3. **Exact `Causal-Masked` `Softmax` Row-Stochasticity & Future-Token Zero Isolation
   (`causal_softmax_isolation_and_shift`)**:
   - Defines `causalSmax z i j` and `causalAttnOut z V i`.
   - For ANY `T, d : ℕ`, query index `i : Fin T`, logits `z, z'`, values `V, V'`, shift `c`:
     - Strict future masking `i < j → causalSmax z i j = 0`;
     - Exact row-stochasticity `(∀ j, 0 ≤ causalSmax z i j) ∧ ∑ j, causalSmax z i j = 1`;
     - Exact shift invariance `causalSmax (z + c) i = causalSmax z i`;
     - **Exact future-token isolation**: `(∀ j ≤ i, z' j = z j) ∧ (∀ j ≤ i, V' j = V j) →`
       `causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i`;
     - Past convex-hull envelope: `(∀ j ≤ i, ‖V j‖ ≤ B) → ‖causalAttnOut z V i‖ ≤ B`.

4. **Concrete Quantitative Witnesses (`attn_rmsnorm_causal_a24_witness`)**:
   - `T = 3, d = 2` attention convex-hull (`B = 5`) & TV sensitivity (`≤ 10 * tvDist`);
   - `ℝ²` `rmsNormEpsVec (1/4) (3, 4)`: strict norm `< 1` and exact radial leakage **`1 / 101`**;
   - `T = 4, d = 2` causal query `i = 1`: perturbing future token `k = 3` (`z₃: 0 → 1000`, `V₃: (0,0) → (999,999)`)
     leaves `causalAttnOut` **100% identical** and `causalSmax z 1 3 = 0`!
-/

open scoped BigOperators
open Real Filter

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Softmax` Attention Output Convex-Hull & `TV` Sensitivity -/

section AttnSensitivity

/-- Single-query softmax attention output `∑_j softmax(z)_j V_j`. -/
noncomputable def smaxAttnOut {T d : ℕ} (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin T, smaxVec z j • V j

/-- **A24 Theorem 1 (Attention Convex-Hull Bound, `1`-Lipschitz Value Mixing & `TV` Logit Sensitivity)**:
Reusing `M22.smaxVec` and `M16.tvDist`. -/
theorem attn_convex_hull_value_and_tv_sensitivity {T d : ℕ} (hT : 1 ≤ T)
    (z w : Fin T → ℝ) (V V' : Fin T → EuclideanSpace ℝ (Fin d)) (B B' : ℝ)
    (hV : ∀ j, ‖V j‖ ≤ B) (hVV' : ∀ j, ‖V j - V' j‖ ≤ B') :
    ‖smaxAttnOut z V‖ ≤ B ∧
    ‖smaxAttnOut z V - smaxAttnOut z V'‖ ≤ B' ∧
    ‖smaxAttnOut z V - smaxAttnOut w V‖ ≤ 2 * B * tvDist (smaxVec z) (smaxVec w) ∧
    (∀ c : ℝ, smaxAttnOut (fun j => z j + c) V = smaxAttnOut z V) := by
  have hdual_z := (lse_entropy_legendre_duality hT z).1
  have hp_pos : ∀ j : Fin T, 0 < smaxVec z j := hdual_z.1
  have hsp : ∑ j : Fin T, smaxVec z j = 1 := hdual_z.2
  have hne : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ j : Fin T, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (V ⟨0, by omega⟩)) (hV ⟨0, by omega⟩)
  have hhull : ‖smaxAttnOut z V‖ ≤ B := by
    unfold smaxAttnOut
    calc ‖∑ j : Fin T, smaxVec z j • V j‖
        ≤ ∑ j : Fin T, ‖smaxVec z j • V j‖ := norm_sum_le _ _
      _ = ∑ j : Fin T, smaxVec z j * ‖V j‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_smul, Real.norm_of_nonneg (hp_pos j).le]
      _ ≤ ∑ j : Fin T, smaxVec z j * B :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hV j) (hp_pos j).le
      _ = (∑ j : Fin T, smaxVec z j) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hsp, one_mul]
  have hval : ‖smaxAttnOut z V - smaxAttnOut z V'‖ ≤ B' := by
    have hsub : smaxAttnOut z V - smaxAttnOut z V' = ∑ j : Fin T, smaxVec z j • (V j - V' j) := by
      unfold smaxAttnOut; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
    rw [hsub]
    calc ‖∑ j : Fin T, smaxVec z j • (V j - V' j)‖
        ≤ ∑ j : Fin T, ‖smaxVec z j • (V j - V' j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin T, smaxVec z j * ‖V j - V' j‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_smul, Real.norm_of_nonneg (hp_pos j).le]
      _ ≤ ∑ j : Fin T, smaxVec z j * B' :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hVV' j) (hp_pos j).le
      _ = (∑ j : Fin T, smaxVec z j) * B' := (Finset.sum_mul _ _ _).symm
      _ = B' := by rw [hsp, one_mul]
  have htv : ‖smaxAttnOut z V - smaxAttnOut w V‖ ≤ 2 * B * tvDist (smaxVec z) (smaxVec w) := by
    have hsub : smaxAttnOut z V - smaxAttnOut w V = ∑ j : Fin T, (smaxVec z j - smaxVec w j) • V j := by
      unfold smaxAttnOut; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [hsub]
    calc ‖∑ j : Fin T, (smaxVec z j - smaxVec w j) • V j‖
        ≤ ∑ j : Fin T, ‖(smaxVec z j - smaxVec w j) • V j‖ := norm_sum_le _ _
      _ = ∑ j : Fin T, |smaxVec z j - smaxVec w j| * ‖V j‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin T, |smaxVec z j - smaxVec w j| * B :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hV j) (abs_nonneg _)
      _ = (∑ j : Fin T, |smaxVec z j - smaxVec w j|) * B := (Finset.sum_mul _ _ _).symm
      _ = 2 * B * tvDist (smaxVec z) (smaxVec w) := by unfold tvDist; ring
  have hshift : ∀ c : ℝ, smaxAttnOut (fun j => z j + c) V = smaxAttnOut z V := by
    intro c; unfold smaxAttnOut smaxVec
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfac : ∑ k : Fin T, Real.exp (z k + c) = (∑ k : Fin T, Real.exp (z k)) * Real.exp c := by
      simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
    rw [Real.exp_add, hfac]
    have hrat : Real.exp (z j) * Real.exp c / ((∑ k : Fin T, Real.exp (z k)) * Real.exp c) =
        Real.exp (z j) / ∑ k : Fin T, Real.exp (z k) := by
      field_simp [hZpos.ne', (Real.exp_pos c).ne']
    rw [hrat]
  exact ⟨hhull, hval, htv, hshift⟩

end AttnSensitivity

/-! ### 2. `RMSNorm` `ε > 0` Global Strict Contraction & Radial Leakage -/

section RMSNormEps

/-- Smooth `ε`-regularized `RMSNorm` scaling `x / √(‖x‖² + ε)` in any real normed space `E`. -/
noncomputable def rmsNormEpsVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (x : E) : E :=
  (Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ • x

/-- **A24 Theorem 2 (`RMSNorm` `ε > 0` Global Contraction, Exact Radial Leakage & `ε → 0⁺` Recovery)**:
Over ANY real inner-product space `E` and `ε > 0`:
1. Global strict unit-ball bound: `‖rmsNormEpsVec ε x‖ < 1` for ALL `x : E`;
2. Exact radial derivative (even at `x = 0`!):
   `HasDerivAt (t ↦ rmsNormEpsVec ε ((1 + t) • x)) ((ε / (‖x‖² + ε)) • rmsNormEpsVec ε x) 0`;
3. Exact `ε → 0⁺` norm recovery (`x ≠ 0`):
   `Tendsto (ε ↦ ‖rmsNormEpsVec ε x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)`. -/
theorem rmsnorm_eps_contraction_and_leakage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ x : E, ‖rmsNormEpsVec ε x‖ < 1) ∧
    (∀ x : E, HasDerivAt (fun t : ℝ => rmsNormEpsVec ε ((1 + t) • x))
      ((ε / (‖x‖ ^ 2 + ε)) • rmsNormEpsVec ε x) 0) ∧
    (∀ x : E, x ≠ 0 →
      Tendsto (fun e : ℝ => ‖rmsNormEpsVec e x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hden_pos : 0 < ‖x‖ ^ 2 + ε := by positivity
    have hsqrt_pos : 0 < Real.sqrt (‖x‖ ^ 2 + ε) := Real.sqrt_pos.mpr hden_pos
    unfold rmsNormEpsVec
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), inv_mul_eq_div,
      div_lt_one hsqrt_pos]
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ < Real.sqrt (‖x‖ ^ 2 + ε) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  · intro x
    set r2 := ‖x‖ ^ 2
    have hd_pos : 0 < r2 + ε := by positivity
    have hs_pos : 0 < Real.sqrt (r2 + ε) := Real.sqrt_pos.mpr hd_pos
    have hfun : (fun t : ℝ => rmsNormEpsVec ε ((1 + t) • x)) =
        fun t : ℝ => ((1 + t) / Real.sqrt ((1 + t) ^ 2 * r2 + ε)) • x := by
      funext t
      unfold rmsNormEpsVec
      rw [smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1; ring
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ)) using 1; simp
    have hsq : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * r2 + ε) (2 * r2) 0 := by
      have hp : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) 2 0 := by
        convert hlin.pow 2 using 1; norm_num
      convert (hp.mul_const r2).add_const ε using 1
    have hden_d : HasDerivAt (fun t : ℝ => Real.sqrt ((1 + t) ^ 2 * r2 + ε))
        (r2 / Real.sqrt (r2 + ε)) 0 := by
      have h0 := (Real.hasDerivAt_sqrt (by simpa using hd_pos.ne')).comp 0 hsq
      convert h0 using 1
      simp; field_simp [hs_pos.ne']
    have hquot : HasDerivAt (fun t : ℝ => (1 + t) / Real.sqrt ((1 + t) ^ 2 * r2 + ε))
        (ε / ((r2 + ε) * Real.sqrt (r2 + ε))) 0 := by
      have hq := hlin.div hden_d (by simpa using hs_pos.ne')
      convert hq using 1
      simp only [add_zero, one_pow, one_mul, Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne', hs_pos.ne']
      rw [Real.sq_sqrt hd_pos.le]; ring
    have hsm := hquot.smul_const x
    convert hsm using 1
    unfold rmsNormEpsVec
    rw [smul_smul]
    congr 1; field_simp [hd_pos.ne', hs_pos.ne']; rfl
  · intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcont : ContinuousAt (fun e : ℝ => ‖x‖ / Real.sqrt (‖x‖ ^ 2 + e)) 0 := by
      refine continuousAt_const.div ?_ (by simpa [Real.sqrt_sq hnx.le] using hnx.ne')
      exact (Real.continuous_sqrt.continuousAt).comp
        (continuousAt_const.add continuousAt_id)
    have hlim : Tendsto (fun e : ℝ => ‖x‖ / Real.sqrt (‖x‖ ^ 2 + e)) (nhds 0) (nhds 1) := by
      have h := hcont.tendsto
      simp [Real.sqrt_sq hnx.le, div_self hnx.ne'] at h
      exact h
    have hsub := hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine hsub.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ?_)
    have he_pos : 0 < e := he
    dsimp only; unfold rmsNormEpsVec
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), inv_mul_eq_div]

end RMSNormEps

/-! ### 3. Exact `Causal-Masked` `Softmax` Row-Stochasticity & Future-Token Isolation -/

section CausalSoftmax

/-- Causal-masked softmax attention weight for query `i` attending to key `j`. -/
noncomputable def causalSmax {T : ℕ} (z : Fin T → ℝ) (i j : Fin T) : ℝ :=
  if j ≤ i then
    Real.exp (z j) / ∑ k ∈ Finset.univ.filter (fun k : Fin T => k ≤ i), Real.exp (z k)
  else 0

/-- Causal-masked single-head attention output at query position `i`. -/
noncomputable def causalAttnOut {T d : ℕ} (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin T, causalSmax z i j • V j

/-- **A24 Theorem 3 (Exact `Causal-Masked` `Softmax` Row-Stochasticity & Future-Token Isolation)**:
For ANY `T, d : ℕ`, query index `i : Fin T`, logits `z, z'`, values `V, V'`, shift `c`, and past bound `B`:
1. Strict future mask: `i < j → causalSmax z i j = 0`;
2. Exact row-stochasticity: `(∀ j, 0 ≤ causalSmax z i j) ∧ ∑ j, causalSmax z i j = 1`;
3. Exact shift invariance: `causalSmax (fun j => z j + c) i = causalSmax z i`;
4. Exact future-token zero isolation:
   `(∀ j ≤ i, z' j = z j) → (∀ j ≤ i, V' j = V j) →`
   `causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i`;
5. Past convex-hull bound: `(∀ j ≤ i, ‖V j‖ ≤ B) → ‖causalAttnOut z V i‖ ≤ B`. -/
theorem causal_softmax_isolation_and_shift {T d : ℕ} (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    (∀ j : Fin T, i < j → causalSmax z i j = 0) ∧
    ((∀ j : Fin T, 0 ≤ causalSmax z i j) ∧ ∑ j : Fin T, causalSmax z i j = 1) ∧
    (∀ c : ℝ, causalSmax (fun j => z j + c) i = causalSmax z i) ∧
    (∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, j ≤ i → z' j = z j) → (∀ j : Fin T, j ≤ i → V' j = V j) →
      causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i) ∧
    (∀ B : ℝ, (∀ j : Fin T, j ≤ i → ‖V j‖ ≤ B) → ‖causalAttnOut z V i‖ ≤ B) := by
  let P := Finset.univ.filter (fun k : Fin T => k ≤ i)
  have hPne : P.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  have hZpos : 0 < ∑ k ∈ P, Real.exp (z k) := Finset.sum_pos (fun k _ => Real.exp_pos _) hPne
  have hmask : ∀ j : Fin T, i < j → causalSmax z i j = 0 := fun j hij => by
    unfold causalSmax; exact if_neg (not_le_of_gt hij)
  have hnn : ∀ j : Fin T, 0 ≤ causalSmax z i j := fun j => by
    unfold causalSmax; split_ifs
    · exact div_nonneg (Real.exp_pos _).le hZpos.le
    · exact le_rfl
  have hsum1 : ∑ j : Fin T, causalSmax z i j = 1 := by
    unfold causalSmax
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hZpos.ne'
  have hshift : ∀ c : ℝ, causalSmax (fun j => z j + c) i = causalSmax z i := by
    intro c; funext j; unfold causalSmax
    split_ifs with hji
    · have hfac : ∑ k ∈ P, Real.exp (z k + c) = (∑ k ∈ P, Real.exp (z k)) * Real.exp c := by
        simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
      rw [Real.exp_add]
      change Real.exp (z j) * Real.exp c / ∑ k ∈ P, Real.exp (z k + c) =
        Real.exp (z j) / ∑ k ∈ P, Real.exp (z k)
      rw [hfac]; field_simp [hZpos.ne', (Real.exp_pos c).ne']
    · rfl
  have hiso : ∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, j ≤ i → z' j = z j) → (∀ j : Fin T, j ≤ i → V' j = V j) →
      causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i := by
    intro z' V' hz' hV'
    have hZ_eq : ∑ k ∈ P, Real.exp (z' k) = ∑ k ∈ P, Real.exp (z k) :=
      Finset.sum_congr rfl fun k hk => by rw [hz' k (Finset.mem_filter.mp hk).2]
    have hcs_eq : causalSmax z' i = causalSmax z i := by
      funext j; unfold causalSmax
      split_ifs with hji
      · rw [hz' j hji]; change Real.exp (z j) / ∑ k ∈ P, Real.exp (z' k) = _
        rw [hZ_eq]
      · rfl
    have hout_eq : causalAttnOut z' V' i = causalAttnOut z V i := by
      unfold causalAttnOut; rw [hcs_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j ≤ i
      · rw [hV' j hji]
      · have h0 : causalSmax z i j = 0 := hmask j (lt_of_not_ge hji)
        rw [h0, zero_smul, zero_smul]
    exact ⟨hcs_eq, hout_eq⟩
  have hhull : ∀ B : ℝ, (∀ j : Fin T, j ≤ i → ‖V j‖ ≤ B) → ‖causalAttnOut z V i‖ ≤ B := by
    intro B hB
    unfold causalAttnOut
    calc ‖∑ j : Fin T, causalSmax z i j • V j‖
        ≤ ∑ j : Fin T, ‖causalSmax z i j • V j‖ := norm_sum_le _ _
      _ = ∑ j : Fin T, causalSmax z i j * ‖V j‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_smul, Real.norm_of_nonneg (hnn j)]
      _ ≤ ∑ j : Fin T, causalSmax z i j * B := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hji : j ≤ i
          · exact mul_le_mul_of_nonneg_left (hB j hji) (hnn j)
          · rw [hmask j (lt_of_not_ge hji), zero_mul, zero_mul]
      _ = (∑ j : Fin T, causalSmax z i j) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hsum1, one_mul]
  exact ⟨hmask, ⟨hnn, hsum1⟩, hshift, hiso, hhull⟩

end CausalSoftmax

/-! ### 4. Concrete Quantitative Witnesses (`attn_rmsnorm_causal_a24_witness`) -/

section Witnesses

/-- **A24 Theorem 4 (Concrete Quantitative Witnesses — Round 16 Opening)**:
1. `T = 3, d = 2` attention convex-hull (`B = 5`) and `TV` logit sensitivity (`≤ 10 * tvDist`);
2. `ℝ²` `rmsNormEpsVec (1/4) (3, 4)`: strict norm `< 1` and exact radial leakage **`1 / 101`**;
3. `T = 4, d = 2` causal query `i = 1`: perturbing future token `k = 3` (`z₃: 0 → 1000`, `V₃: (0,0) → (999,999)`)
   leaves `causalAttnOut` **100% identical** and `causalSmax z 1 3 = 0`! -/
theorem attn_rmsnorm_causal_a24_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let V : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3]]
     ‖smaxAttnOut (![0, 1, 2] : Fin 3 → ℝ) V‖ ≤ 5 ∧
     ‖smaxAttnOut (![0, 1, 2] : Fin 3 → ℝ) V - smaxAttnOut (![2, 1, 0] : Fin 3 → ℝ) V‖ ≤
       10 * tvDist (smaxVec (![0, 1, 2] : Fin 3 → ℝ)) (smaxVec (![2, 1, 0] : Fin 3 → ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     ‖rmsNormEpsVec (1 / 4) x‖ < 1 ∧
     HasDerivAt (fun t : ℝ => rmsNormEpsVec (1 / 4) ((1 + t) • x))
       ((1 / 101 : ℝ) • rmsNormEpsVec (1 / 4) x) 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 4 → ℝ := ![1, 2, 0, 0]
     let z' : Fin 4 → ℝ := ![1, 2, 0, 1000]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![0, 0]]
     let V' : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![999, 999]]
     causalSmax z 1 3 = 0 ∧ causalAttnOut z' V' 1 = causalAttnOut z V 1) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let V : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3]]
    have hV : ∀ j : Fin 3, ‖V j‖ ≤ 5 := by
      intro j
      have hsq : ‖V j‖ ^ 2 = 25 := by
        fin_cases j <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V j)]
    have ha := attn_convex_hull_value_and_tv_sensitivity (T := 3) (d := 2) (by norm_num)
      (![0, 1, 2] : Fin 3 → ℝ) (![2, 1, 0] : Fin 3 → ℝ) V V 5 0 hV
      (fun j => by simp)
    exact ⟨ha.1, by linarith [ha.2.2.1]⟩
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
    have hx_sq : ‖x‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e]; norm_num
    have hr := rmsnorm_eps_contraction_and_leakage (E := EuclideanSpace ℝ (Fin 2)) (ε := 1 / 4)
      (by norm_num)
    have hd := hr.2.1 x
    rw [hx_sq] at hd; norm_num at hd
    exact ⟨hr.1 x, hd⟩
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let z : Fin 4 → ℝ := ![1, 2, 0, 0]
    let z' : Fin 4 → ℝ := ![1, 2, 0, 1000]
    let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![0, 0]]
    let V' : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![999, 999]]
    have hc := causal_softmax_isolation_and_shift z V 1
    exact ⟨hc.1 3 (by decide),
      (hc.2.2.2.1 z' V' (fun j hj => by fin_cases j <;> simp_all [z, z'])
        (fun j hj => by fin_cases j <;> simp_all [V, V'])).2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
