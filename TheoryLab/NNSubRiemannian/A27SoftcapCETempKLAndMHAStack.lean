import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A25MultiHeadPreNormAndRoPECausal
import TheoryLab.NNSubRiemannian.A26LogSmaxFullBlockAndMoE
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A27 (`A01 × A04 × A05 × A11 × A23 × A25 × A26` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 19, 140th Lean file milestone!):
# Gemma-2 `Soft-Capped` Cross-Entropy, Temperature-Scaled `CE = H + KL` Decomposition & Full `MHA + MLP` Causal Transformer Stack

Opens Round 19 (`A27 → O28 → D27 → M28`) — our **140th Lean file** — by uniting Gemma-2 soft-capping
(matching `A11.logitSoftcap`), exact information-theoretic Cross-Entropy decomposition (`A04 × A26`),
and full multi-head causal Transformer blocks (`A25 × A26`).
*(Note: `logitSoftcap27` is restated locally as `logitSoftcap27 c z = c * Real.tanh (z / c)` to avoid a
transitive `onesVec` declaration clash between `A01` imported by `A11` and `A19` imported by `A24`.)*

1. **`Soft-Capped` `Log-Softmax` & `Cross-Entropy` Bounds (`softcap_ce_bounds_and_lipschitz`)**:
   - Using `logitSoftcap27 c z = c * Real.tanh (z / c)` (`c > 0`, identical to `A11.logitSoftcap`),
     proves for ANY vocab size `V ≥ 1`, simplex target `p`, and perturbation `∀ j, |z j - w j| ≤ δ`:
     - Strict range `|logitSoftcap27 c z| < c` and global `1`-Lipschitzness;
     - Uniform loss bounds `0 ≤ ceLoss p (logitSoftcap27 c ∘ z) ≤ Real.log V + 2 * c`;
     - Vocab-independent `2`-Lipschitz stability `|ceLoss p (logitSoftcap27 c ∘ z) - ceLoss p (logitSoftcap27 c ∘ w)| ≤ 2 * δ`
       and `|logSmax (logitSoftcap27 c ∘ z) i - logSmax (logitSoftcap27 c ∘ w) i| ≤ 2 * δ`.

2. **Temperature-Scaled `Cross-Entropy` & Exact `H(p) + KL(p ‖ smaxVec)` Decomposition (`temp_ce_and_entropy_kl_decomp`)**:
   - Defines `finEnt p = -∑ i, p i * Real.log (p i)` and `klDivVec p q = ∑ i, p i * Real.log (p i / q i)`.
   - Proves exact decomposition `ceLoss p z = finEnt p + klDivVec p (smaxVec z)`, Gibbs inequality
     `0 ≤ klDivVec p (smaxVec z)` (`finEnt p ≤ ceLoss p z`), shift invariance, argmax floor
     `-Real.log V ≤ logSmax (β • z) i*`, and temperature-scaled Lipschitz bound
     `|ceLoss p (β • z) - ceLoss p (β • w)| ≤ 2 * β * δ` for any `β > 0`.

3. **Full `Pre-Norm` `Multi-Head` Causal-Attention (`H` heads) + `MLP` Transformer Stack (`full_mha_mlp_stack_bound`, `full_mha_mlp_concat_stack_bound`)**:
   - Interleaves `H`-head `RMSNorm-ε → Causal-MHA` (branch scale `α`, per-head operator norms `L_head h`,
     total `L_tot = ∑ h, L_head h`, unit-ball values `B_v`) with tokenwise `RMSNorm-ε → MLP`
     (branch scale `β`, unit-ball bound `B_mlp`).
   - Proves `α = β = 1 / L` uniform depth-independent bound
     **`‖h_L i‖ ≤ ‖h₀ i‖ + L_tot * B_v + B_mlp`**, concatenated `W_O_cat` `√H` variant
     **`‖h_L i‖ ≤ ‖h₀ i‖ + L_tot_cat * √H * B_v + B_mlp`**, and exact future-token zero isolation
     across ALL `L` layers!

4. **Concrete Quantitative Witnesses (`softcap_temp_mha_a27_witness`)**:
   - `V = 4, c = 2` with extreme logit `100`: `ceLoss ≤ log 4 + 4` and `|Δ ceLoss| ≤ 1/2` (`δ = 1/4`);
   - `V = 2, p = (1/2, 1/2)`: `z = (0, 0)` gives `ceLoss = log 2 = finEnt p`, `klDivVec = 0`;
     `z = (1, 0)` gives `finEnt p < ceLoss`;
   - `H = 2, L = 4` `MHA + MLP` causal stack: `‖h_4 i‖ ≤ ‖h₀ i‖ + 4` + future token `2` isolated!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Gemma-2 `Soft-Capped` `Log-Softmax` & `Cross-Entropy` Bounds (`A11 × A26`) -/

section SoftcapCE

/-- Gemma-2 attention/logit soft-capping map `c * tanh(z / c)` (matches `A11.logitSoftcap`). -/
noncomputable def logitSoftcap27 (c z : ℝ) : ℝ := c * Real.tanh (z / c)

private lemma softcap27_bounds_and_lip {c : ℝ} (hc : 0 < c) :
    (∀ z : ℝ, |logitSoftcap27 c z| < c) ∧
    (∀ x y : ℝ, |logitSoftcap27 c x - logitSoftcap27 c y| ≤ |x - y|) := by
  have habs_tanh : ∀ y : ℝ, |Real.tanh y| < 1 := fun y => by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y),
      div_lt_one (Real.cosh_pos y)]
    have hsq : Real.sinh y ^ 2 < Real.cosh y ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq y]
    simpa [abs_of_pos (Real.cosh_pos y)] using sq_lt_sq.mp hsq
  have hderiv : ∀ z : ℝ, HasDerivAt (logitSoftcap27 c) ((Real.cosh (z / c))⁻¹ ^ 2) z := fun z => by
    have hdiv : HasDerivAt (fun t => t / c) c⁻¹ z := by simpa using (hasDerivAt_id z).div_const c
    have htanh : HasDerivAt Real.tanh ((Real.cosh (z / c))⁻¹ ^ 2) (z / c) := by
      rw [show (Real.tanh : ℝ → ℝ) = fun t => Real.sinh t / Real.cosh t by
        funext t; exact Real.tanh_eq_sinh_div_cosh t]
      have hq := (Real.hasDerivAt_sinh (z / c)).div (Real.hasDerivAt_cosh (z / c))
        (Real.cosh_pos _).ne'
      convert hq using 1
      have hcs := Real.cosh_sq_sub_sinh_sq (z / c)
      field_simp [(Real.cosh_pos _).ne']; linarith
    have hcomp := (htanh.comp z hdiv).const_mul c
    convert hcomp using 1
    field_simp [hc.ne']
  have hbound_d : ∀ z : ℝ, ‖(Real.cosh (z / c))⁻¹ ^ 2‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcge : 1 ≤ Real.cosh (z / c) := Real.one_le_cosh _
    have hinv : (Real.cosh (z / c))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcge
    nlinarith [inv_pos.mpr (Real.cosh_pos (z / c))]
  refine ⟨fun z => ?_, fun x y => ?_⟩
  · unfold logitSoftcap27
    rw [abs_mul, abs_of_pos hc]
    calc c * |Real.tanh (z / c)| < c * 1 := mul_lt_mul_of_pos_left (habs_tanh _) hc
      _ = c := mul_one c
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := logitSoftcap27 c) (s := Set.univ) (C := 1)
      (fun z _ => (hderiv z).hasDerivWithinAt)
      (fun z _ => hbound_d z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hmv

/-- **A27 Theorem 1 (`Soft-Capped` `Log-Softmax` & `Cross-Entropy` Bounds & `2`-Lipschitzness)**:
Applying Gemma-2 `logitSoftcap27 c` (identical to `A11.logitSoftcap`) before `A26.logSmax`/`A26.ceLoss`
caps the loss uniformly at `log V + 2c` (regardless of raw logit magnitude!) while preserving
vocab-independent `2`-Lipschitz perturbation stability. -/
theorem softcap_ce_bounds_and_lipschitz {V : ℕ} (hV : 1 ≤ V) {c δ : ℝ} (hc : 0 < c)
    (z w p : Fin V → ℝ)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    let zs : Fin V → ℝ := fun j => logitSoftcap27 c (z j)
    let ws : Fin V → ℝ := fun j => logitSoftcap27 c (w j)
    (∀ j : Fin V, |zs j| < c) ∧
    (∀ x y : ℝ, |logitSoftcap27 c x - logitSoftcap27 c y| ≤ |x - y|) ∧
    0 ≤ ceLoss p zs ∧
    ceLoss p zs ≤ Real.log (V : ℝ) + 2 * c ∧
    (∀ i : Fin V, |logSmax zs i - logSmax ws i| ≤ 2 * δ) ∧
    |ceLoss p zs - ceLoss p ws| ≤ 2 * δ := by
  intro zs ws
  have _ : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha11 := softcap27_bounds_and_lip hc
  have hrange : ∀ j : Fin V, |zs j| < c := fun j => ha11.1 (z j)
  have hlip1 : ∀ x y : ℝ, |logitSoftcap27 c x - logitSoftcap27 c y| ≤ |x - y| := ha11.2
  have hdiff_s : ∀ j : Fin V, |zs j - ws j| ≤ δ := fun j =>
    le_trans (hlip1 (z j) (w j)) (hdiff j)
  have hce26 := log_softmax_shift_and_lipschitz hV zs ws p hdiff_s hp_nn hp_sum
  have hce_nn : 0 ≤ ceLoss p zs := by
    unfold ceLoss
    have hsum_np : ∑ i : Fin V, p i * logSmax zs i ≤ 0 :=
      Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hp_nn i) (hce26.2.2.1 i).2
    linarith
  have hZpos : 0 < ∑ j : Fin V, Real.exp (zs j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ_le : ∑ j : Fin V, Real.exp (zs j) ≤ (V : ℝ) * Real.exp c := by
    calc ∑ j : Fin V, Real.exp (zs j)
        ≤ ∑ _j : Fin V, Real.exp c :=
          Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ((abs_lt.mp (hrange j)).2.le)
      _ = (V : ℝ) * Real.exp c := by simp
  have hlse_le : lseVec zs ≤ Real.log (V : ℝ) + c := by
    unfold lseVec
    calc Real.log (∑ j : Fin V, Real.exp (zs j))
        ≤ Real.log ((V : ℝ) * Real.exp c) := Real.log_le_log hZpos hZ_le
      _ = Real.log (V : ℝ) + Real.log (Real.exp c) :=
          Real.log_mul hVpos.ne' (Real.exp_pos c).ne'
      _ = Real.log (V : ℝ) + c := by rw [Real.log_exp]
  have hls_lb : ∀ i : Fin V, -(Real.log (V : ℝ) + 2 * c) ≤ logSmax zs i := by
    intro i; unfold logSmax
    have hzi : -c < zs i := (abs_lt.mp (hrange i)).1
    linarith
  have hce_ub : ceLoss p zs ≤ Real.log (V : ℝ) + 2 * c := by
    unfold ceLoss
    calc -∑ i : Fin V, p i * logSmax zs i
        = ∑ i : Fin V, p i * (-logSmax zs i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin V, p i * (Real.log (V : ℝ) + 2 * c) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by linarith [hls_lb i]) (hp_nn i)
      _ = (∑ i : Fin V, p i) * (Real.log (V : ℝ) + 2 * c) := (Finset.sum_mul _ _ _).symm
      _ = Real.log (V : ℝ) + 2 * c := by rw [hp_sum, one_mul]
  exact ⟨hrange, hlip1, hce_nn, hce_ub, hce26.2.2.2.2.2.1, hce26.2.2.2.2.2.2⟩

end SoftcapCE

/-! ### 2. Temperature-Scaled `Cross-Entropy` & Exact `H(p) + KL(p ‖ smaxVec)` Decomposition (`A04 × A26`) -/

section TempCEKL

/-- **A27 Theorem 2 (Exact `CE = H + KL` Decomposition, Gibbs Inequality & Temperature Scaling)**:
Reusing `M20.finEnt` and `D15.klDiv` for ANY vocab size `V ≥ 1`, simplex target `p` (even with zero
entries!), logits `z, w`, and inverse temperature `β > 0`:
1. Exact identity `ceLoss p z = finEnt p + klDiv p (smaxVec z)`;
2. Gibbs inequality `0 ≤ klDiv p (smaxVec z)` and hence `finEnt p ≤ ceLoss p z`;
3. Temperature shift invariance `ceLoss p (fun j => β * (z j + c)) = ceLoss p (fun j => β * z j)`;
4. Argmax floor `-Real.log V ≤ logSmax (fun j => β * z j) iStar`;
5. Temperature-scaled Lipschitz bound `|ceLoss p (fun j => β * z j) - ceLoss p (fun j => β * w j)| ≤ 2 * β * δ`. -/
theorem temp_ce_and_entropy_kl_decomp {V : ℕ} (hV : 1 ≤ V) {β δ : ℝ} (hβ : 0 < β)
    (p z w : Fin V → ℝ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ) :
    ceLoss p z = finEnt p + klDiv p (smaxVec z) ∧
    0 ≤ klDiv p (smaxVec z) ∧
    finEnt p ≤ ceLoss p z ∧
    (∀ c : ℝ, ceLoss p (fun j => β * (z j + c)) = ceLoss p (fun j => β * z j)) ∧
    (∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) →
      -Real.log (V : ℝ) ≤ logSmax (fun j => β * z j) iStar) ∧
    |ceLoss p (fun j => β * z j) - ceLoss p (fun j => β * w j)| ≤ 2 * β * δ := by
  have _ : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hZz : 0 < ∑ j : Fin V, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hsmax_pos : ∀ i : Fin V, 0 < smaxVec z i := fun i =>
    div_pos (Real.exp_pos _) hZz
  have hsmax_sum : ∑ i : Fin V, smaxVec z i = 1 := by
    unfold smaxVec; rw [← Finset.sum_div, div_self hZz.ne']
  have hlog_smax : ∀ i : Fin V, Real.log (smaxVec z i) = logSmax z i := by
    intro i
    have heq := (log_softmax_shift_and_lipschitz hV z z p (δ := 0) (fun j => by simp)
      hp_nn hp_sum).2.2.1 i |>.1
    rw [← heq, Real.log_exp]
  have hdecomp : ceLoss p z = finEnt p + klDiv p (smaxVec z) := by
    unfold ceLoss finEnt klDiv
    rw [show -∑ i : Fin V, p i * Real.log (p i) +
        ∑ i : Fin V, p i * Real.log (p i / smaxVec z i) =
        -(∑ i : Fin V, (p i * Real.log (p i) - p i * Real.log (p i / smaxVec z i))) by
      rw [Finset.sum_sub_distrib]; ring]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hpos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
      rw [Real.log_div hpos.ne' (hsmax_pos i).ne', hlog_smax i]; ring
  have hgibbs : 0 ≤ klDiv p (smaxVec z) := by
    unfold klDiv
    have hpt : ∀ i : Fin V, p i - smaxVec z i ≤ p i * Real.log (p i / smaxVec z i) := by
      intro i
      by_cases hpi : p i = 0
      · simp only [hpi, zero_sub, zero_mul]
        linarith [hsmax_pos i]
      · have hpos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
        have hqpos : 0 < smaxVec z i := hsmax_pos i
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
        have hinv : Real.log (p i / smaxVec z i) = -Real.log (smaxVec z i / p i) := by
          rw [Real.log_div hpos.ne' hqpos.ne', Real.log_div hqpos.ne' hpos.ne']; ring
        rw [hinv]
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hmul
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_sub_distrib, hp_sum, hsmax_sum, sub_self] at hsum
    exact hsum
  have hdiff_β : ∀ j : Fin V, |β * z j - β * w j| ≤ β * δ := by
    intro j
    rw [show β * z j - β * w j = β * (z j - w j) by ring, abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (hdiff j) hβ.le
  have hceβ := log_softmax_shift_and_lipschitz hV (fun j => β * z j) (fun j => β * w j) p
    hdiff_β hp_nn hp_sum
  have hshiftβ : ∀ c : ℝ, ceLoss p (fun j => β * (z j + c)) = ceLoss p (fun j => β * z j) := by
    intro c
    have hrew : (fun j => β * (z j + c)) = (fun j => β * z j + β * c) := by
      funext j; ring
    rw [hrew]; exact hceβ.2.1 (β * c)
  have hfloorβ : ∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) →
      -Real.log (V : ℝ) ≤ logSmax (fun j => β * z j) iStar := by
    intro iStar hmax
    exact hceβ.2.2.2.1 iStar fun j => mul_le_mul_of_nonneg_left (hmax j) hβ.le
  have hlipβ : |ceLoss p (fun j => β * z j) - ceLoss p (fun j => β * w j)| ≤ 2 * β * δ := by
    linarith [hceβ.2.2.2.2.2.2]
  exact ⟨hdecomp, hgibbs, by linarith, hshiftβ, hfloorβ, hlipβ⟩

end TempCEKL

/-! ### 3. Full `Pre-Norm` `Multi-Head` Causal-Attention (`H` heads) + `MLP` Transformer Stack (`A25 × A26`) -/

section FullMHAMLPStack

/-- Multi-head causal-masked attention output at query position `i`. -/
noncomputable def mhaCausalOut {H T d_v d_o : ℕ}
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (i : Fin T) : EuclideanSpace ℝ (Fin d_o) :=
  ∑ h : Fin H, W_O h (causalAttnOut (z h) (V h) i)

/-- Concatenated multi-head causal-masked attention vector in `EuclideanSpace ℝ (Fin H × Fin d_v)`. -/
noncomputable def concatCausalHeads {H T d_v : ℕ}
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (i : Fin T) : EuclideanSpace ℝ (Fin H × Fin d_v) :=
  (WithLp.equiv 2 (Fin H × Fin d_v → ℝ)).symm (fun p => causalAttnOut (z p.1) (V p.1) i p.2)

/-- Single `Pre-Norm` `Causal-MHA + MLP` Transformer block. -/
noncomputable def fullMHABlockStep {H T d d_v : ℕ} (ε α β : ℝ)
    (z : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Fin T → EuclideanSpace ℝ (Fin d) :=
  let u := rmsNormEpsSeq ε x
  let y : Fin T → EuclideanSpace ℝ (Fin d) := fun i => x i + α • mhaCausalOut (z u i) (V u) W_O i
  fun i => y i + β • mlp (rmsNormEpsVec ε (y i))

/-- `L`-layer stack of full `Pre-Norm` `Causal-MHA + MLP` Transformer blocks. -/
noncomputable def fullMHABlockStack {H T d d_v : ℕ} (ε α β : ℝ)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) : ℕ → Fin T → EuclideanSpace ℝ (Fin d)
  | 0 => h₀
  | ℓ + 1 => fullMHABlockStep ε α β (z ℓ) (V ℓ) (W_O ℓ) (mlp ℓ)
      (fullMHABlockStack ε α β z V W_O mlp h₀ ℓ)

/-- **A27 Theorem 3a (`α = β = 1 / L` Full `MHA + MLP` Causal Stack Uniform Bound & Future Isolation)**:
For ANY `H, T, d, d_v : ℕ`, depth `L ≥ 1`, `ε > 0`, per-head operator norms `0 ≤ L_head h`,
`L_tot = ∑ h, L_head h`, unit-ball values `‖V ℓ u h j‖ ≤ B_v`, and unit-ball MLP `‖mlp ℓ u‖ ≤ B_mlp`:
1. Per-layer growth `‖h (ℓ+1) i‖ ≤ ‖h ℓ i‖ + (1/L) * (L_tot * B_v + B_mlp)`;
2. Depth-uniform bound `‖h L i‖ ≤ ‖h₀ i‖ + L_tot * B_v + B_mlp`;
3. Exact `L`-layer future-token zero isolation across ALL `H` heads and ALL interleaved `MHA + MLP` layers! -/
theorem full_mha_mlp_stack_bound {H T d d_v L : ℕ} {ε B_v B_mlp : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let h := fullMHABlockStack ε α α z V W_O mlp h₀
    let h' := fullMHABlockStack ε α α z V W_O mlp h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + α * (L_tot * B_v + B_mlp)) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot * B_v + B_mlp) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j) := by
  intro α L_tot h h'
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos one_pos hLpos
  have hnorm_lt : ∀ x : EuclideanSpace ℝ (Fin d), ‖rmsNormEpsVec ε x‖ < 1 :=
    (rmsnorm_eps_contraction_and_leakage (E := EuclideanSpace ℝ (Fin d)) hε).1
  have hmha_cap : ∀ ℓ (x : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T),
      ‖mhaCausalOut (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) (W_O ℓ) i‖ ≤
        L_tot * B_v := by
    intro ℓ x i
    unfold mhaCausalOut
    calc ‖∑ hd : Fin H, W_O ℓ hd (causalAttnOut (z ℓ (rmsNormEpsSeq ε x) i hd)
            (V ℓ (rmsNormEpsSeq ε x) hd) i)‖
        ≤ ∑ hd : Fin H, ‖W_O ℓ hd (causalAttnOut (z ℓ (rmsNormEpsSeq ε x) i hd)
            (V ℓ (rmsNormEpsSeq ε x) hd) i)‖ := norm_sum_le _ _
      _ ≤ ∑ hd : Fin H, L_head hd * ‖causalAttnOut (z ℓ (rmsNormEpsSeq ε x) i hd)
            (V ℓ (rmsNormEpsSeq ε x) hd) i‖ :=
          Finset.sum_le_sum fun hd _ => hWO ℓ hd _
      _ ≤ ∑ hd : Fin H, L_head hd * B_v :=
          Finset.sum_le_sum fun hd _ =>
            mul_le_mul_of_nonneg_left
              ((causal_softmax_isolation_and_shift (z ℓ (rmsNormEpsSeq ε x) i hd)
                (V ℓ (rmsNormEpsSeq ε x) hd) i).2.2.2.2 B_v
                (fun j _ => hV_bound ℓ _ hd j (fun k => hnorm_lt (x k))))
              (hLh_nn hd)
      _ = L_tot * B_v := (Finset.sum_mul _ _ _).symm
  have hstep_le : ∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + α * (L_tot * B_v + B_mlp) := by
    intro ℓ i
    let u := rmsNormEpsSeq ε (h ℓ)
    let y : Fin T → EuclideanSpace ℝ (Fin d) :=
      fun j => h ℓ j + α • mhaCausalOut (z ℓ u j) (V ℓ u) (W_O ℓ) j
    have hy_le : ‖y i‖ ≤ ‖h ℓ i‖ + α * (L_tot * B_v) := by
      calc ‖h ℓ i + α • mhaCausalOut (z ℓ u i) (V ℓ u) (W_O ℓ) i‖
          ≤ ‖h ℓ i‖ + ‖α • mhaCausalOut (z ℓ u i) (V ℓ u) (W_O ℓ) i‖ := norm_add_le _ _
        _ = ‖h ℓ i‖ + α * ‖mhaCausalOut (z ℓ u i) (V ℓ u) (W_O ℓ) i‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        _ ≤ ‖h ℓ i‖ + α * (L_tot * B_v) := by
            linarith [mul_le_mul_of_nonneg_left (hmha_cap ℓ (h ℓ) i) hα_pos.le]
    have hm_le : ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤ B_mlp :=
      hmlp_bound ℓ _ (hnorm_lt (y i))
    change ‖y i + α • mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤ ‖h ℓ i‖ + α * (L_tot * B_v + B_mlp)
    calc ‖y i + α • mlp ℓ (rmsNormEpsVec ε (y i))‖
        ≤ ‖y i‖ + ‖α • mlp ℓ (rmsNormEpsVec ε (y i))‖ := norm_add_le _ _
      _ = ‖y i‖ + α * ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      _ ≤ ‖h ℓ i‖ + α * (L_tot * B_v + B_mlp) := by
          linarith [mul_le_mul_of_nonneg_left hm_le hα_pos.le]
  have hcum : ∀ K i, ‖h K i‖ ≤ ‖h₀ i‖ + (K : ℝ) * (α * (L_tot * B_v + B_mlp)) := by
    intro K
    induction K with
    | zero => intro i; simp [h, fullMHABlockStack]
    | succ k ih =>
      intro i; push_cast
      linarith [hstep_le k i, ih i]
  have hinvL : ∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot * B_v + B_mlp := by
    intro i
    have hL_eq : (L : ℝ) * (α * (L_tot * B_v + B_mlp)) = L_tot * B_v + B_mlp := by
      dsimp only [α]; field_simp [hLpos.ne']
    linarith [hcum L i]
  have hiso : ∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) →
      ∀ j : Fin T, j ≤ i → h' K j = h K j := by
    intro K
    induction K with
    | zero => intro i hp j hj; exact hp j hj
    | succ ℓ ih =>
      intro i hp j hj
      have hu_eq : ∀ k : Fin T, k ≤ j → rmsNormEpsSeq ε (h' ℓ) k = rmsNormEpsSeq ε (h ℓ) k := by
        intro k hk; unfold rmsNormEpsSeq; rw [ih i hp k (le_trans hk hj)]
      have hmha_eq : mhaCausalOut (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j) (V ℓ (rmsNormEpsSeq ε (h' ℓ))) (W_O ℓ) j =
          mhaCausalOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) j) (V ℓ (rmsNormEpsSeq ε (h ℓ))) (W_O ℓ) j := by
        unfold mhaCausalOut
        refine Finset.sum_congr rfl fun hd _ => ?_
        congr 1
        exact ((causal_softmax_isolation_and_shift (z ℓ (rmsNormEpsSeq ε (h ℓ)) j hd)
          (V ℓ (rmsNormEpsSeq ε (h ℓ)) hd) j).2.2.2.1
          (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j hd) (V ℓ (rmsNormEpsSeq ε (h' ℓ)) hd)
          (fun k hk => hz_causal ℓ _ _ j hu_eq hd k hk)
          (fun k hk => hV_causal ℓ _ _ j hu_eq hd k hk)).2
      have hhj : h' ℓ j = h ℓ j := ih i hp j hj
      change (h' ℓ j + α • mhaCausalOut (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h' ℓ))) (W_O ℓ) j) +
            α • mlp ℓ (rmsNormEpsVec ε (h' ℓ j + α • mhaCausalOut (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h' ℓ))) (W_O ℓ) j)) =
          (h ℓ j + α • mhaCausalOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h ℓ))) (W_O ℓ) j) +
            α • mlp ℓ (rmsNormEpsVec ε (h ℓ j + α • mhaCausalOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h ℓ))) (W_O ℓ) j))
      rw [hhj, hmha_eq]
  exact ⟨hstep_le, hinvL, hiso⟩

/-- Single concatenated `Pre-Norm` `Causal-MHA + MLP` Transformer block using joint `W_O_cat`. -/
noncomputable def fullMHACatBlockStep {H T d d_v : ℕ} (ε α β : ℝ)
    (z : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Fin T → EuclideanSpace ℝ (Fin d) :=
  let u := rmsNormEpsSeq ε x
  let y : Fin T → EuclideanSpace ℝ (Fin d) := fun i => x i + α • W_O_cat (concatCausalHeads (z u i) (V u) i)
  fun i => y i + β • mlp (rmsNormEpsVec ε (y i))

/-- `L`-layer stack of concatenated `Pre-Norm` `Causal-MHA + MLP` Transformer blocks. -/
noncomputable def fullMHACatBlockStack {H T d d_v : ℕ} (ε α β : ℝ)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) : ℕ → Fin T → EuclideanSpace ℝ (Fin d)
  | 0 => h₀
  | ℓ + 1 => fullMHACatBlockStep ε α β (z ℓ) (V ℓ) (W_O_cat ℓ) (mlp ℓ)
      (fullMHACatBlockStack ε α β z V W_O_cat mlp h₀ ℓ)

/-- **A27 Theorem 3b (Concatenated `W_O_cat` `√H` Full `MHA + MLP` Causal Stack Uniform Bound & Isolation)**:
Tightens the multi-head factor to `L_tot_cat * √H * B_v + B_mlp` under a joint concatenated projection
`‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖` (`0 ≤ L_tot_cat`, `0 ≤ B_v`). -/
theorem full_mha_mlp_concat_stack_bound {H T d d_v L : ℕ} {ε L_tot_cat B_v B_mlp : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j) := by
  intro α h h'
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos one_pos hLpos
  have hnorm_lt : ∀ x : EuclideanSpace ℝ (Fin d), ‖rmsNormEpsVec ε x‖ < 1 :=
    (rmsnorm_eps_contraction_and_leakage (E := EuclideanSpace ℝ (Fin d)) hε).1
  have hcat_cap : ∀ ℓ (x : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T),
      ‖W_O_cat ℓ (concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i)‖ ≤
        L_tot_cat * Real.sqrt (H : ℝ) * B_v := by
    intro ℓ x i
    have hnorm_sq : ‖concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i‖ ^ 2 ≤
        (H : ℝ) * B_v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hhd_sq : ∀ hd : Fin H,
          ∑ j : Fin d_v, ‖concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i)
            (V ℓ (rmsNormEpsSeq ε x)) i (hd, j)‖ ^ 2 ≤ B_v ^ 2 := by
        intro hd
        have heq : ∑ j : Fin d_v, ‖concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i)
            (V ℓ (rmsNormEpsSeq ε x)) i (hd, j)‖ ^ 2 =
            ‖causalAttnOut (z ℓ (rmsNormEpsSeq ε x) i hd) (V ℓ (rmsNormEpsSeq ε x) hd) i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; rfl
        rw [heq]
        have hcap := (causal_softmax_isolation_and_shift (z ℓ (rmsNormEpsSeq ε x) i hd)
          (V ℓ (rmsNormEpsSeq ε x) hd) i).2.2.2.2 B_v
          (fun j _ => hV_bound ℓ _ hd j (fun k => hnorm_lt (x k)))
        exact pow_le_pow_left₀ (norm_nonneg _) hcap 2
      calc ∑ hd : Fin H, ∑ j : Fin d_v, ‖concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i)
              (V ℓ (rmsNormEpsSeq ε x)) i (hd, j)‖ ^ 2
          ≤ ∑ _hd : Fin H, B_v ^ 2 := Finset.sum_le_sum fun hd _ => hhd_sq hd
        _ = (H : ℝ) * B_v ^ 2 := by simp
    have hcat_le : ‖concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i‖ ≤
        Real.sqrt (H : ℝ) * B_v := by
      have hrhs_sq : (Real.sqrt (H : ℝ) * B_v) ^ 2 = (H : ℝ) * B_v ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
      have hrhs_nn : 0 ≤ Real.sqrt (H : ℝ) * B_v := by positivity
      nlinarith [norm_nonneg (concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i)]
    calc ‖W_O_cat ℓ (concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i)‖
        ≤ L_tot_cat * ‖concatCausalHeads (z ℓ (rmsNormEpsSeq ε x) i) (V ℓ (rmsNormEpsSeq ε x)) i‖ := hWO ℓ _
      _ ≤ L_tot_cat * (Real.sqrt (H : ℝ) * B_v) := mul_le_mul_of_nonneg_left hcat_le hLcat
      _ = L_tot_cat * Real.sqrt (H : ℝ) * B_v := by ring
  have hstep_le : ∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp) := by
    intro ℓ i
    let u := rmsNormEpsSeq ε (h ℓ)
    let y : Fin T → EuclideanSpace ℝ (Fin d) :=
      fun j => h ℓ j + α • W_O_cat ℓ (concatCausalHeads (z ℓ u j) (V ℓ u) j)
    have hy_le : ‖y i‖ ≤ ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v) := by
      calc ‖h ℓ i + α • W_O_cat ℓ (concatCausalHeads (z ℓ u i) (V ℓ u) i)‖
          ≤ ‖h ℓ i‖ + ‖α • W_O_cat ℓ (concatCausalHeads (z ℓ u i) (V ℓ u) i)‖ := norm_add_le _ _
        _ = ‖h ℓ i‖ + α * ‖W_O_cat ℓ (concatCausalHeads (z ℓ u i) (V ℓ u) i)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        _ ≤ ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v) := by
            linarith [mul_le_mul_of_nonneg_left (hcat_cap ℓ (h ℓ) i) hα_pos.le]
    have hm_le : ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤ B_mlp :=
      hmlp_bound ℓ _ (hnorm_lt (y i))
    change ‖y i + α • mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤
      ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp)
    calc ‖y i + α • mlp ℓ (rmsNormEpsVec ε (y i))‖
        ≤ ‖y i‖ + ‖α • mlp ℓ (rmsNormEpsVec ε (y i))‖ := norm_add_le _ _
      _ = ‖y i‖ + α * ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      _ ≤ ‖h ℓ i‖ + α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp) := by
          linarith [mul_le_mul_of_nonneg_left hm_le hα_pos.le]
  have hcum : ∀ K i, ‖h K i‖ ≤ ‖h₀ i‖ + (K : ℝ) * (α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp)) := by
    intro K
    induction K with
    | zero => intro i; simp [h, fullMHACatBlockStack]
    | succ k ih => intro i; push_cast; linarith [hstep_le k i, ih i]
  refine ⟨fun i => ?_, ?_⟩
  · have hL_eq : (L : ℝ) * (α * (L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp)) =
        L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp := by
      dsimp only [α]; field_simp [hLpos.ne']
    linarith [hcum L i]
  · intro K
    induction K with
    | zero => intro i hp j hj; exact hp j hj
    | succ ℓ ih =>
      intro i hp j hj
      have hu_eq : ∀ k : Fin T, k ≤ j → rmsNormEpsSeq ε (h' ℓ) k = rmsNormEpsSeq ε (h ℓ) k := by
        intro k hk; unfold rmsNormEpsSeq; rw [ih i hp k (le_trans hk hj)]
      have hcat_eq : concatCausalHeads (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j) (V ℓ (rmsNormEpsSeq ε (h' ℓ))) j =
          concatCausalHeads (z ℓ (rmsNormEpsSeq ε (h ℓ)) j) (V ℓ (rmsNormEpsSeq ε (h ℓ))) j := by
        ext p
        have hc := ((causal_softmax_isolation_and_shift (z ℓ (rmsNormEpsSeq ε (h ℓ)) j p.1)
          (V ℓ (rmsNormEpsSeq ε (h ℓ)) p.1) j).2.2.2.1
          (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j p.1) (V ℓ (rmsNormEpsSeq ε (h' ℓ)) p.1)
          (fun k hk => hz_causal ℓ _ _ j hu_eq p.1 k hk)
          (fun k hk => hV_causal ℓ _ _ j hu_eq p.1 k hk)).2
        change causalAttnOut _ _ j p.2 = causalAttnOut _ _ j p.2
        rw [hc]
      have hhj : h' ℓ j = h ℓ j := ih i hp j hj
      change (h' ℓ j + α • W_O_cat ℓ (concatCausalHeads (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h' ℓ))) j)) +
            α • mlp ℓ (rmsNormEpsVec ε (h' ℓ j + α • W_O_cat ℓ (concatCausalHeads (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h' ℓ))) j))) =
          (h ℓ j + α • W_O_cat ℓ (concatCausalHeads (z ℓ (rmsNormEpsSeq ε (h ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h ℓ))) j)) +
            α • mlp ℓ (rmsNormEpsVec ε (h ℓ j + α • W_O_cat ℓ (concatCausalHeads (z ℓ (rmsNormEpsSeq ε (h ℓ)) j)
              (V ℓ (rmsNormEpsSeq ε (h ℓ))) j)))
      rw [hhj, hcat_eq]

end FullMHAMLPStack

/-! ### 4. Concrete Quantitative Witnesses (`softcap_temp_mha_a27_witness`) -/

section Witnesses

/-- **A27 Theorem 4 (Concrete Quantitative Witnesses — 140th Lean File Milestone!)**:
1. `V = 4, c = 2` with extreme logit `100`: `ceLoss ≤ log 4 + 4` and `|Δ ceLoss| ≤ 1/2` (`δ = 1/4`);
2. `V = 2, p = (1/2, 1/2)`: `z = (0, 0)` yields `finEnt p = log 2`, `klDivVec = 0`, `ceLoss = log 2`;
   `z = (1, 0)` yields `finEnt p < ceLoss`;
3. `H = 2, L = 4` `MHA + MLP` causal stack (`α = β = 1/4, L_head = (1/2, 1/2), B_v = 2, B_mlp = 2`):
   `‖h 4 i‖ ≤ ‖h₀ i‖ + 4` and mutating token `2` to `(999, 999)` leaves tokens `0, 1` identical! -/
theorem softcap_temp_mha_a27_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 100]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 399 / 4]
     ceLoss p (fun j => logitSoftcap27 2 (z j)) ≤ Real.log 4 + 4 ∧
     |ceLoss p (fun j => logitSoftcap27 2 (z j)) - ceLoss p (fun j => logitSoftcap27 2 (w j))| ≤ 1 / 2) ∧
    (let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let z0 : Fin 2 → ℝ := ![0, 0]
     let z1 : Fin 2 → ℝ := ![1, 0]
     finEnt p = Real.log 2 ∧
     klDiv p (smaxVec z0) = 0 ∧
     ceLoss p z0 = Real.log 2 ∧
     finEnt p < ceLoss p z1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ u i _ j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u _ j => (2 : ℝ) • u j
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun _ u => (2 : ℝ) • u
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀ 4 i‖ ≤ ‖h₀ i‖ + 4) ∧
     (∀ j : Fin 3, j ≤ 1 →
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀' 4 j =
         fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀ 4 j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p z w
    have hsc := softcap_ce_bounds_and_lipschitz (V := 4) (c := 2) (δ := 1 / 4)
      (by norm_num) (by norm_num) z w p
      (fun j => by fin_cases j <;> norm_num [z, w])
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p])
    norm_num at hsc
    exact ⟨by linarith [hsc.2.2.2.1], by linarith [hsc.2.2.2.2.2]⟩
  · intro p z0 z1
    have hent : finEnt p = Real.log 2 := by
      unfold finEnt; rw [Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    have hsm0 : ∀ i : Fin 2, smaxVec z0 i = 1 / 2 := by
      intro i; unfold smaxVec; rw [Fin.sum_univ_two]
      fin_cases i <;> norm_num [z0]
    have hkl0 : klDiv p (smaxVec z0) = 0 := by
      unfold klDiv; rw [Fin.sum_univ_two, hsm0 0, hsm0 1]
      simp [p]
    have hce0 : ceLoss p z0 = Real.log 2 := by
      have hd := (temp_ce_and_entropy_kl_decomp (V := 2) (β := 1) (δ := 0)
        (by norm_num) (by norm_num) p z0 z0
        (fun i => by fin_cases i <;> norm_num [p])
        (by rw [Fin.sum_univ_two]; norm_num [p])
        (fun j => by simp)).1
      linarith
    have hce1 : ceLoss p z1 = Real.log (Real.exp 1 + 1) - 1 / 2 := by
      unfold ceLoss logSmax lseVec
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [p, z1, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
      ring
    have hlt : finEnt p < ceLoss p z1 := by
      rw [hent, hce1]
      have he : (1 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hsq : (2 * Real.exp (1 / 2 : ℝ)) ^ 2 < (Real.exp 1 + 1) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos 1]
      have hineq : 2 * Real.exp (1 / 2 : ℝ) < Real.exp 1 + 1 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos 1]
      have hlog : Real.log (2 * Real.exp (1 / 2 : ℝ)) < Real.log (Real.exp 1 + 1) :=
        Real.log_lt_log (by positivity) hineq
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
      linarith
    exact ⟨hent, hkl0, hce0, hlt⟩
  · intro e W_O z V mlp h₀ h₀'
    have hm := full_mha_mlp_stack_bound (H := 2) (T := 3) (d := 2) (d_v := 2) (L := 4)
      (ε := 1 / 4) (B_v := 2) (B_mlp := 2)
      (by norm_num) (by norm_num) z V W_O (fun _ => 1 / 2)
      (fun _ => by norm_num)
      (fun _ _ u => by simp [W_O, norm_smul])
      mlp
      (fun _ u _ j hu => by simp only [V, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [hu j])
      (fun _ u hu => by simp only [mlp, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
      (fun _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      (fun _ u u' i hu _ j hj => by dsimp only [V]; rw [hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp x 4 =
        fullMHABlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) z V W_O mlp x 4 :=
      fun x => congrArg (fun α => fullMHABlockStack (1 / 4) α α z V W_O mlp x 4) h14.symm
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · rw [hst h₀]
      have htot : (∑ _hd : Fin 2, (1 / 2 : ℝ)) = 1 := by rw [Fin.sum_univ_two]; norm_num
      linarith [hm.2.1 i]
    · rw [hst h₀', hst h₀]
      exact hm.2.2 4 1 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) j hj

end Witnesses

end TheoryLab.NNSubRiemannian
