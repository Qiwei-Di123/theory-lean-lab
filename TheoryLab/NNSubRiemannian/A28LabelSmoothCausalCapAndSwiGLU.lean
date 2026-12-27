import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A28 (`A11 × A24 × A25 × A26 × A27 × M20 × D15` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 20, 144th Lean file):
# `Label-Smoothing` Cross-Entropy & Entropy Bounds, Causal `Soft-Capped` Attention Anti-Collapse & Dimension-Free Llama `SwiGLU` FFN Norm Bound

Opens Round 20 (`A28 → O29 → D28 → M29`) by coupling label smoothing, Gemma-2 causal attention
anti-collapse, and dimension-free Llama `SwiGLU` blocks directly onto `A27`'s concatenated
`MHA + MLP` causal Transformer stack:

1. **`Label-Smoothing` Cross-Entropy Decomposition & Stability (`label_smoothing_ce_and_stability`)**:
   - Defines `smoothLabel α p i = (1 - α) * p i + α / V` (`α ∈ [0, 1]`, `V ≥ 1`).
   - Proves exact simplex preservation, exact linear decomposition
     `ceLoss (smoothLabel α p) z = (1 - α) * ceLoss p z + α * (-(∑ i, logSmax z i) / V)`,
     exact `CE = H + KL` (`M20.finEnt` + `D15.klDiv`) and Gibbs inequality `0 ≤ klDiv`,
     vocab-independent `2`-Lipschitz stability `|Δ ceLoss| ≤ 2 * δ`, and Gemma-2 soft-cap cap
     `ceLoss (smoothLabel α p) (logitSoftcap27 c ∘ z) ≤ Real.log V + 2 * c`!

2. **Causal `Soft-Capped` Attention Anti-Collapse Cap (`causal_softcap_max_weight_cap`)**:
   - For ANY `T : ℕ`, cap `c > 0`, logits `z`, query `i : Fin T` (`1 ≤ i.val`), and key `j ≤ i`:
     proves **`causalSmax (logitSoftcap27 c ∘ z) i j ≤ exp (2 * c) / (exp (2 * c) + i.val) < 1`**,
     preventing one-hot causal attention collapse across arbitrary context lengths!

3. **Dimension-Free Llama `SwiGLU` FFN Bound Inside `Full-MHA-Concat` Stack (`swiglu_ffn_dim_free_and_concat_stack`)**:
   - Restates `silu28 x = x * (1 + exp (-x))⁻¹` (matching `A11.silu`, avoiding the transitive `onesVec`
     clash between `A01` and `A19`).
   - Proves `|silu28 x| ≤ |x|`, the **dimension-free** Hadamard norm bound
     `‖swigluVec28 g v‖₂ ≤ ‖g‖₂ * ‖v‖₂`, and `‖swigluFFN u‖ ≤ D * G * U * ‖u‖²` (zero `√d_ff` factor!).
   - Plugs directly into `A27.full_mha_mlp_concat_stack_bound` to give
     **`‖h_L i‖ ≤ ‖h₀ i‖ + L_tot_cat * √H * B_v + D * G * U`** + exact future-token isolation!

4. **Concrete Quantitative Witnesses (`label_smooth_softcap_swiglu_a28_witness`)**:
   - `V = 4, α = 1/4, δ = 1/4 →` simplex check + `|Δ ceLoss_smooth| ≤ 1/2`;
   - `T = 3, c = 1, i = 2, j = 2` with extreme logit `100 → causalSmax ≤ e² / (e² + 2) < 1`;
   - `H = 2, L = 4` `Concat-MHA + SwiGLU` stack (`G = U = 1, D = 2, L_tot_cat = 1, B_v = √2`):
     **`‖h_4 i‖ ≤ ‖h₀ i‖ + 4`** + mutating token `2` to `(999, 999)` leaves tokens `0, 1` identical!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Label-Smoothing` Cross-Entropy Decomposition & Stability (`A26 × A27 × M20 × D15`) -/

section LabelSmoothing

/-- Label-smoothed target distribution `(1 - α) p_i + α / V`. -/
noncomputable def smoothLabel {V : ℕ} (α : ℝ) (p : Fin V → ℝ) (i : Fin V) : ℝ :=
  (1 - α) * p i + α / (V : ℝ)

/-- **A28 Theorem 1 (`Label-Smoothing` Cross-Entropy Decomposition, `CE = H + KL` & Soft-Cap Stability)**:
Preserves the simplex, decomposes linearly into data CE + uniform log-probability penalty,
satisfies `CE = H + KL` + Gibbs inequality, and keeps vocab-independent `2`-Lipschitzness. -/
theorem label_smoothing_ce_and_stability {V : ℕ} (hV : 1 ≤ V) {α c δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p z w : Fin V → ℝ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ) :
    let ps := smoothLabel α p
    (∀ i : Fin V, 0 ≤ ps i) ∧
    (∑ i : Fin V, ps i = 1) ∧
    ceLoss ps z = (1 - α) * ceLoss p z + α * (-(∑ i : Fin V, logSmax z i) / (V : ℝ)) ∧
    ceLoss ps z = finEnt ps + klDiv ps (smaxVec z) ∧
    0 ≤ klDiv ps (smaxVec z) ∧
    |ceLoss ps z - ceLoss ps w| ≤ 2 * δ ∧
    ceLoss ps (fun j => logitSoftcap27 c (z j)) ≤ Real.log (V : ℝ) + 2 * c := by
  intro ps
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hps_nn : ∀ i : Fin V, 0 ≤ ps i := fun i => by
    unfold ps smoothLabel
    have h1 : 0 ≤ (1 - α) * p i := mul_nonneg (by linarith) (hp_nn i)
    have h2 : 0 ≤ α / (V : ℝ) := div_nonneg hα0 hVpos.le
    linarith
  have hps_sum : ∑ i : Fin V, ps i = 1 := by
    unfold ps smoothLabel
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hVpos.ne']
    ring
  have hlin : ceLoss ps z = (1 - α) * ceLoss p z + α * (-(∑ i : Fin V, logSmax z i) / (V : ℝ)) := by
    unfold ceLoss ps smoothLabel
    have hsp : ∑ i : Fin V, ((1 - α) * p i + α / (V : ℝ)) * logSmax z i =
        (1 - α) * ∑ i : Fin V, p i * logSmax z i + (α / (V : ℝ)) * ∑ i : Fin V, logSmax z i := by
      have : ∀ i : Fin V, ((1 - α) * p i + α / (V : ℝ)) * logSmax z i =
          (1 - α) * (p i * logSmax z i) + (α / (V : ℝ)) * logSmax z i := fun i => by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsp]; field_simp [hVpos.ne']; ring
  have hkl := temp_ce_and_entropy_kl_decomp hV (β := 1) (δ := δ) (by norm_num) ps z w
    hps_nn hps_sum hdiff
  have hlip := (log_softmax_shift_and_lipschitz hV z w ps hdiff hps_nn hps_sum).2.2.2.2.2.2
  have hsc := (softcap_ce_bounds_and_lipschitz hV hc z w ps hdiff hps_nn hps_sum).2.2.2.1
  exact ⟨hps_nn, hps_sum, hlin, hkl.1, hkl.2.1, hlip, hsc⟩

end LabelSmoothing

/-! ### 2. Causal `Soft-Capped` Attention Anti-Collapse Cap (`A11 × A24 × A27`) -/

section CausalSoftcapCap

/-- **A28 Theorem 2 (Causal `Soft-Capped` Attention Anti-Collapse Weight Cap)**:
Applying Gemma-2 `logitSoftcap27 c` inside `A24.causalSmax` strictly caps every attention weight
at position `i ≥ 1` by `exp (2c) / (exp (2c) + i) < 1`, preventing one-hot collapse for any logits! -/
theorem causal_softcap_max_weight_cap {T : ℕ} {c : ℝ} (hc : 0 < c)
    (z : Fin T → ℝ) (i j : Fin T) (hi : 1 ≤ i.val) (hj : j ≤ i) :
    let zs : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    causalSmax zs i j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) ∧
    Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) < 1 := by
  intro zs
  have hlt_c : ∀ k : Fin T, |zs k| < c := fun k =>
    (softcap_ce_bounds_and_lipschitz (V := 1) (c := c) (δ := 0) (by norm_num) hc
      (fun _ => z k) (fun _ => z k) (fun _ => 1) (fun _ => by simp)
      (fun _ => by norm_num) (by simp)).1 0
  set P : Finset (Fin T) := Finset.univ.filter (fun k : Fin T => k ≤ i)
  have hP_eq : P = Finset.Iic i := by ext k; simp [P]
  have hcard : P.card = i.val + 1 := by rw [hP_eq, Fin.card_Iic]
  have hj_mem : j ∈ P := by simp [P, hj]
  have hcard_er : (P.erase j).card = i.val := by
    rw [Finset.card_erase_of_mem hj_mem, hcard]; omega
  have hsum_lb : Real.exp (zs j) + (i.val : ℝ) * Real.exp (-c) ≤ ∑ k ∈ P, Real.exp (zs k) := by
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have her : (i.val : ℝ) * Real.exp (-c) ≤ ∑ k ∈ P.erase j, Real.exp (zs k) := by
      calc (i.val : ℝ) * Real.exp (-c)
          = ∑ _k ∈ P.erase j, Real.exp (-c) := by rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
        _ ≤ ∑ k ∈ P.erase j, Real.exp (zs k) :=
            Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr ((abs_lt.mp (hlt_c k)).1.le)
    linarith
  have hden_pos : 0 < ∑ k ∈ P, Real.exp (zs k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨j, hj_mem⟩
  have hnum_le : Real.exp (zs j) ≤ Real.exp c := Real.exp_le_exp.mpr ((abs_lt.mp (hlt_c j)).2.le)
  have h2c : Real.exp c / Real.exp (-c) = Real.exp (2 * c) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hipos : (0 : ℝ) < (i.val : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcap : causalSmax zs i j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) := by
    unfold causalSmax; rw [if_pos hj]
    have hstep1 : Real.exp (zs j) / ∑ k ∈ P, Real.exp (zs k) ≤
        Real.exp (zs j) / (Real.exp (zs j) + (i.val : ℝ) * Real.exp (-c)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsum_lb
    have hstep2 : Real.exp (zs j) / (Real.exp (zs j) + (i.val : ℝ) * Real.exp (-c)) ≤
        Real.exp c / (Real.exp c + (i.val : ℝ) * Real.exp (-c)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hipos (Real.exp_pos (-c))]
    have hstep3 : Real.exp c / (Real.exp c + (i.val : ℝ) * Real.exp (-c)) =
        Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) := by
      have hm := Real.exp_pos (-c)
      rw [← h2c]
      field_simp [hm.ne']
    exact le_trans hstep1 (hstep2.trans_eq hstep3)
  have hlt1 : Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨hcap, hlt1⟩

end CausalSoftcapCap

/-! ### 3. Dimension-Free Llama `SwiGLU` FFN Bound Inside `Full-MHA-Concat` Stack (`A11 × A27`) -/

section SwiGLUConcatStack

/-- `SiLU` activation `x / (1 + exp (-x))` (matches `A11.silu`). -/
noncomputable def silu28 (x : ℝ) : ℝ := x * (1 + Real.exp (-x))⁻¹

/-- Coordinatewise `SwiGLU` gated vector `silu(g) ⊙ v`. -/
noncomputable def swigluVec28 {d_ff : ℕ}
    (g v : EuclideanSpace ℝ (Fin d_ff)) : EuclideanSpace ℝ (Fin d_ff) :=
  (WithLp.equiv 2 (Fin d_ff → ℝ)).symm (fun k => silu28 (g k) * v k)

/-- Llama-style `SwiGLU` feed-forward layer `u ↦ W_down (silu(W_gate u) ⊙ W_up u)`. -/
noncomputable def swigluFFN {d d_ff : ℕ}
    (W_gate W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff))
    (W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  W_down (swigluVec28 (W_gate u) (W_up u))

/-- **A28 Theorem 3a (Dimension-Free `SwiGLU` FFN Operator Bound)**:
Proves `|silu28 x| ≤ |x|`, the dimension-free Hadamard inequality `‖silu(g) ⊙ v‖₂ ≤ ‖g‖₂ * ‖v‖₂`,
and hence `‖swigluFFN u‖ ≤ D * G * U * ‖u‖²` with zero `√d_ff` dependence! -/
theorem swiglu_ffn_dim_free_bound {d d_ff : ℕ}
    (W_gate W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff))
    (W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {G U D : ℝ} (hG : 0 ≤ G) (_hU : 0 ≤ U) (hD : 0 ≤ D)
    (hWg : ∀ u, ‖W_gate u‖ ≤ G * ‖u‖)
    (hWu : ∀ u, ‖W_up u‖ ≤ U * ‖u‖)
    (hWd : ∀ w, ‖W_down w‖ ≤ D * ‖w‖) :
    (∀ x : ℝ, |silu28 x| ≤ |x|) ∧
    (∀ g v : EuclideanSpace ℝ (Fin d_ff), ‖swigluVec28 g v‖ ≤ ‖g‖ * ‖v‖) ∧
    (∀ u : EuclideanSpace ℝ (Fin d), ‖swigluFFN W_gate W_up W_down u‖ ≤ D * G * U * ‖u‖ ^ 2) := by
  have hsilu : ∀ x : ℝ, |silu28 x| ≤ |x| := fun x => by
    unfold silu28
    have hpos : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    have hinv_le : (1 + Real.exp (-x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-x)])
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc |x| * (1 + Real.exp (-x))⁻¹ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg x)
      _ = |x| := mul_one _
  have hhad : ∀ g v : EuclideanSpace ℝ (Fin d_ff), ‖swigluVec28 g v‖ ≤ ‖g‖ * ‖v‖ := by
    intro g v
    have hsq : ‖swigluVec28 g v‖ ^ 2 ≤ (‖g‖ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d_ff, ‖swigluVec28 g v k‖ ^ 2
          = ∑ k : Fin d_ff, |silu28 (g k)| ^ 2 * |v k| ^ 2 :=
            Finset.sum_congr rfl fun k _ => by
              change |silu28 (g k) * v k| ^ 2 = _; rw [abs_mul, mul_pow]
        _ ≤ ∑ k : Fin d_ff, ‖g k‖ ^ 2 * ‖v k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hsilu (g k)) 2)
                (sq_nonneg _)
        _ ≤ ∑ k : Fin d_ff, (∑ j : Fin d_ff, ‖g j‖ ^ 2) * ‖v k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun j _ => sq_nonneg ‖g j‖) (Finset.mem_univ k))
                (sq_nonneg _)
        _ = (∑ j : Fin d_ff, ‖g j‖ ^ 2) * (∑ k : Fin d_ff, ‖v k‖ ^ 2) := (Finset.mul_sum _ _ _).symm
    nlinarith [norm_nonneg (swigluVec28 g v), mul_nonneg (norm_nonneg g) (norm_nonneg v)]
  refine ⟨hsilu, hhad, fun u => ?_⟩
  unfold swigluFFN
  calc ‖W_down (swigluVec28 (W_gate u) (W_up u))‖
      ≤ D * ‖swigluVec28 (W_gate u) (W_up u)‖ := hWd _
    _ ≤ D * (‖W_gate u‖ * ‖W_up u‖) := mul_le_mul_of_nonneg_left (hhad _ _) hD
    _ ≤ D * ((G * ‖u‖) * (U * ‖u‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hWg u) (hWu u) (norm_nonneg _) (mul_nonneg hG (norm_nonneg u))) hD
    _ = D * G * U * ‖u‖ ^ 2 := by ring

/-- **A28 Theorem 3b (`Concat-MHA + SwiGLU` Full Causal Stack Uniform Bound & Isolation)**:
Plugs the dimension-free `SwiGLU` bound directly into `A27.full_mha_mlp_concat_stack_bound`. -/
theorem full_mha_concat_swiglu_stack_bound {H T d d_v d_ff L : ℕ}
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j) := by
  intro α mlp h h'
  have hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ D * G * U := by
    intro ℓ u hu
    have hb := (swiglu_ffn_dim_free_bound (W_gate ℓ) (W_up ℓ) (W_down ℓ) hG hU hD
      (hWg ℓ) (hWu ℓ) (hWd ℓ)).2.2 u
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hDGU : 0 ≤ D * G * U := by positivity
    calc ‖mlp ℓ u‖ ≤ D * G * U * ‖u‖ ^ 2 := hb
      _ ≤ D * G * U * 1 := mul_le_mul_of_nonneg_left hu2 hDGU
      _ = D * G * U := mul_one _
  exact full_mha_mlp_concat_stack_bound hε hL hLcat hBv z V W_O_cat hWO mlp
    hV_bound hmlp_bound hz_causal hV_causal h₀ h₀'

end SwiGLUConcatStack

/-! ### 4. Concrete Quantitative Witnesses (`label_smooth_softcap_swiglu_a28_witness`) -/

section Witnesses

/-- **A28 Theorem 4 (Concrete Quantitative Witnesses — Opens Round 20, 144th Lean File!)**:
1. `V = 4, α = 1/4, δ = 1/4`: simplex check + `|Δ ceLoss_smooth| ≤ 1/2`;
2. `T = 3, c = 1, i = 2, j = 2` with extreme logit `100`: `causalSmax ≤ e² / (e² + 2) < 1`;
3. `H = 2, L = 4` `Concat-MHA + SwiGLU` stack (`G = U = 1, D = 2, L_tot_cat = 1, B_v = √2`):
   **`‖h 4 i‖ ≤ ‖h₀ i‖ + 4`** + mutating token `2` to `(999, 999)` leaves tokens `0, 1` identical! -/
theorem label_smooth_softcap_swiglu_a28_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     (∑ i : Fin 4, smoothLabel (1 / 4) p i = 1) ∧
     |ceLoss (smoothLabel (1 / 4) p) z - ceLoss (smoothLabel (1 / 4) p) w| ≤ 1 / 2) ∧
    (let z : Fin 3 → ℝ := ![0, 0, 100]
     causalSmax (fun k => logitSoftcap27 1 (z k)) 2 2 ≤ Real.exp 2 / (Real.exp 2 + 2) ∧
     Real.exp 2 / (Real.exp 2 + 2) < 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun := fun x => e ![x (0, 0), x (0, 1)]
           map_add' := fun x y => by ext j; fin_cases j <;> simp [e]
           map_smul' := fun r x => by ext j; fin_cases j <;> simp [e] }
     let W_g : ℕ → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := fun _ => LinearMap.id
     let W_d : ℕ → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (2 : ℝ) • LinearMap.id
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun ℓ u => swigluFFN (W_g ℓ) (W_g ℓ) (W_d ℓ) u
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ u i _ j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u _ j => Real.sqrt 2 • u j
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O_cat mlp h₀ 4 i‖ ≤ ‖h₀ i‖ + 4) ∧
     (∀ j : Fin 3, j ≤ 1 →
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O_cat mlp h₀' 4 j =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O_cat mlp h₀ 4 j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p z w
    have hls := label_smoothing_ce_and_stability (V := 4) (α := 1 / 4) (c := 2) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) p z w
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p])
      (fun j => by fin_cases j <;> norm_num [z, w])
    exact ⟨hls.2.1, by linarith [hls.2.2.2.2.2.1]⟩
  · intro z
    have hc := causal_softcap_max_weight_cap (T := 3) (c := 1) (by norm_num) z 2 2 (by decide) le_rfl
    norm_num at hc; exact hc
  · intro e W_O_cat W_g W_d mlp z V h₀ h₀'
    have hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ 1 * ‖u‖ := fun _ u => by
      have hsq : ‖W_O_cat 0 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
          Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [W_O_cat, e]
        nlinarith [sq_nonneg (u (1, 0)), sq_nonneg (u (1, 1))]
      nlinarith [norm_nonneg (W_O_cat 0 u), norm_nonneg u]
    have hm := full_mha_concat_swiglu_stack_bound (H := 2) (T := 3) (d := 2) (d_v := 2) (d_ff := 2)
      (L := 4) (ε := 1 / 4) (L_tot_cat := 1) (B_v := Real.sqrt 2) (G := 1) (U := 1) (D := 2)
      (by norm_num) (by norm_num) (by norm_num) (Real.sqrt_nonneg 2)
      (by norm_num) (by norm_num) (by norm_num)
      z V W_O_cat hWO W_g W_g W_d
      (fun _ u => by simp [W_g])
      (fun _ u => by simp [W_g])
      (fun _ w => by simp [W_d, norm_smul])
      (fun _ u _ j hu => by
        simp only [V, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
        have := mul_le_mul_of_nonneg_left (hu j).le (Real.sqrt_nonneg 2)
        linarith)
      (fun _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      (fun _ u u' i hu _ j hj => by dsimp only [V]; rw [hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O_cat mlp x 4 =
        fullMHACatBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) z V W_O_cat mlp x 4 :=
      fun x => congrArg (fun α => fullMHACatBlockStack (1 / 4) α α z V W_O_cat mlp x 4) h14.symm
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · rw [hst h₀]
      have hsq2 : Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
      exact le_of_eq_of_le (by congr 1) ((hm.1 i).trans_eq (by norm_num [hsq2]; ring))
    · rw [hst h₀', hst h₀]
      exact hm.2 4 1 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) j hj

end Witnesses

end TheoryLab.NNSubRiemannian
