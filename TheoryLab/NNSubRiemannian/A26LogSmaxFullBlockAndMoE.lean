import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A25MultiHeadPreNormAndRoPECausal
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A26 (`A04 × A07 × A11 × A22 × A23 × A24 × A25` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round 18, 136th Lean file):
# `Log-Softmax` / Cross-Entropy `2`-Lipschitz Margin Bounds, Full `Pre-Norm` `Attn + MLP` Transformer Block Stack & `MoE` Top-1 Routing Margin Suppression

Opens Round 18 (`A26 → O27 → D26 → M27`) by lifting our verified Attention/Norm stack into full
`Pre-Norm` Transformer blocks (`Causal-Attn + Tokenwise MLP/SwiGLU`), `MoE` routing, and `Log-Softmax`
Cross-Entropy loss geometry:

1. **`Log-Softmax` & Cross-Entropy `ℓ_∞` Lipschitz Stability (`log_softmax_shift_and_lipschitz`)**:
   - Defines `logSmax z i = z i - lseVec z` and `ceLoss p z = -∑ i, p i * logSmax z i`.
   - For ANY vocab size `V ≥ 1`, logits `z, w`, constant `c`, target simplex `p` (`0 ≤ p i`, `∑ p i = 1`),
     and `∀ j, |z j - w j| ≤ δ`:
     - Exact shift invariance: `logSmax (z + c) i = logSmax z i` and `ceLoss p (z + c) = ceLoss p z`;
     - Exact probability link: `exp (logSmax z i) = smaxVec z i`, non-positivity `logSmax z i ≤ 0`,
       and argmax floor `(∀ j, z j ≤ z i*) → -log V ≤ logSmax z i*`;
     - Exact `ℓ_∞` `1`-Lipschitz `LSE`: `|lseVec z - lseVec w| ≤ δ`;
     - Sharp `2`-Lipschitz `log-softmax` & Cross-Entropy: **`|logSmax z i - logSmax w i| ≤ 2 * δ`**
       and **`|ceLoss p z - ceLoss p w| ≤ 2 * δ`**!

2. **Full `Pre-Norm` `Causal-Attn + MLP` Transformer Block Stack (`full_transformer_block_stack_bound`, `full_transformer_block_invL_bound`)**:
   - Interleaves `A25.prenormCausalStep` (`RMSNorm-ε → Causal-Attn`, scale `α`) with a second `Pre-Norm`
     residual branch `y ↦ y + β • mlp (RMSNorm-ε y)` (covering `MLP`, `SwiGLU`, `GEGLU`, and tokenwise `MoE`).
   - Proves exact per-layer norm increment `‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ + |β| * B_mlp ℓ`,
     `L`-layer cumulative bound, uniform `α = β = 1 / L` bound **`‖h L i‖ ≤ ‖h₀ i‖ + B_attn_max + B_mlp_max`**,
     and exact causal future-token isolation through ALL `L` interleaved `Attn + MLP` layers!

3. **`MoE` Soft-Gating Convex-Hull, `TV` Sensitivity & Top-1 Margin Concentration (`moe_gating_hull_and_margin_gap`)**:
   - For ANY `E ≥ 1` experts with weights `w = smaxVec g` and `‖f e‖ ≤ B_e`:
     - Convex-hull cap `‖moeOut g f‖ ≤ B_e` and logit `TV` sensitivity `≤ 2 * B_e * tvDist (smaxVec g) (smaxVec g')`;
     - Top-1 margin dominance: `(∀ e ≠ e*, g e + Δ ≤ g e*) → 1 / (1 + (E - 1) * exp (-Δ)) ≤ smaxVec g e*`;
     - Residual distance to top-1 expert: **`‖moeOut g f - f e*‖ ≤ 2 * B_e * (1 - smaxVec g e*)`**!

4. **Concrete Quantitative Witnesses (`logsmax_fullblock_moe_a26_witness`)**:
   - `V = 4` `CE` perturbation `δ = 1/4 → |Δ ceLoss| ≤ 1/2` & `-log 4 ≤ logSmax`;
   - `L = 4, α = β = 1/4, B_attn = 2, B_mlp = 2` full block stack: `‖h_4 i‖ ≤ ‖h₀ i‖ + 4` and
     mutating future token `2` to `(999, 999)` leaves tokens `0, 1` identical;
   - `E = 4` `MoE` router with margin `Δ = log 3 → w e* ≥ 1/2` and residual `≤ B_e`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Log-Softmax` & Cross-Entropy `ℓ_∞` Lipschitz Stability (`A04 × A22`) -/

section LogSoftmaxCE

/-- Log-softmax log-probability `z_i - log (∑_j exp z_j)`. -/
noncomputable def logSmax {V : ℕ} (z : Fin V → ℝ) (i : Fin V) : ℝ :=
  z i - lseVec z

/-- Cross-entropy loss `-∑_i p_i log softmax(z)_i`. -/
noncomputable def ceLoss {V : ℕ} (p z : Fin V → ℝ) : ℝ :=
  -∑ i : Fin V, p i * logSmax z i

/-- **A26 Theorem 1 (`Log-Softmax` & Cross-Entropy Shift Invariance, Floor & `2`-Lipschitz Stability)**:
Reusing `M22.lseVec` and `M22.smaxVec` for arbitrary vocab size `V ≥ 1`. -/
theorem log_softmax_shift_and_lipschitz {V : ℕ} (hV : 1 ≤ V)
    (z w p : Fin V → ℝ) {δ : ℝ}
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    (∀ c : ℝ, ∀ i : Fin V, logSmax (fun j => z j + c) i = logSmax z i) ∧
    (∀ c : ℝ, ceLoss p (fun j => z j + c) = ceLoss p z) ∧
    (∀ i : Fin V, Real.exp (logSmax z i) = smaxVec z i ∧ logSmax z i ≤ 0) ∧
    (∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) → -Real.log (V : ℝ) ≤ logSmax z iStar) ∧
    |lseVec z - lseVec w| ≤ δ ∧
    (∀ i : Fin V, |logSmax z i - logSmax w i| ≤ 2 * δ) ∧
    |ceLoss p z - ceLoss p w| ≤ 2 * δ := by
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZz : 0 < ∑ j : Fin V, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hZw : 0 < ∑ j : Fin V, Real.exp (w j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hshift_lse : ∀ c : ℝ, lseVec (fun j => z j + c) = lseVec z + c := by
    intro c; unfold lseVec
    have hfac : ∑ j : Fin V, Real.exp (z j + c) = (∑ j : Fin V, Real.exp (z j)) * Real.exp c := by
      simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
    rw [hfac, Real.log_mul hZz.ne' (Real.exp_pos c).ne', Real.log_exp]
  have hshift_ls : ∀ c : ℝ, ∀ i : Fin V, logSmax (fun j => z j + c) i = logSmax z i := by
    intro c i; unfold logSmax; rw [hshift_lse c]; ring
  have hshift_ce : ∀ c : ℝ, ceLoss p (fun j => z j + c) = ceLoss p z := by
    intro c; unfold ceLoss; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hshift_ls c i]
  have hexp_and_np : ∀ i : Fin V, Real.exp (logSmax z i) = smaxVec z i ∧ logSmax z i ≤ 0 := by
    intro i
    have hexp : Real.exp (logSmax z i) = smaxVec z i := by
      unfold logSmax lseVec smaxVec
      rw [Real.exp_sub, Real.exp_log hZz]
    have hle : Real.exp (z i) ≤ ∑ j : Fin V, Real.exp (z j) :=
      Finset.single_le_sum (fun j _ => (Real.exp_pos (z j)).le) (Finset.mem_univ i)
    have hlog_le : z i ≤ lseVec z := by
      unfold lseVec
      calc z i = Real.log (Real.exp (z i)) := (Real.log_exp _).symm
        _ ≤ Real.log (∑ j : Fin V, Real.exp (z j)) := Real.log_le_log (Real.exp_pos _) hle
    exact ⟨hexp, by unfold logSmax; linarith⟩
  have hfloor : ∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) →
      -Real.log (V : ℝ) ≤ logSmax z iStar := by
    intro iStar hmax
    have hZ_le : ∑ j : Fin V, Real.exp (z j) ≤ (V : ℝ) * Real.exp (z iStar) := by
      calc ∑ j : Fin V, Real.exp (z j)
          ≤ ∑ _j : Fin V, Real.exp (z iStar) :=
            Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (hmax j)
        _ = (V : ℝ) * Real.exp (z iStar) := by simp
    have hlse_le : lseVec z ≤ Real.log (V : ℝ) + z iStar := by
      unfold lseVec
      calc Real.log (∑ j : Fin V, Real.exp (z j))
          ≤ Real.log ((V : ℝ) * Real.exp (z iStar)) := Real.log_le_log hZz hZ_le
        _ = Real.log (V : ℝ) + Real.log (Real.exp (z iStar)) :=
            Real.log_mul hVpos.ne' (Real.exp_pos _).ne'
        _ = Real.log (V : ℝ) + z iStar := by rw [Real.log_exp]
    unfold logSmax; linarith
  have hlse_lip_one : ∀ a b : Fin V → ℝ, (∀ j : Fin V, a j ≤ b j + δ) → lseVec a ≤ lseVec b + δ := by
    intro a b hab
    have hZa : 0 < ∑ j : Fin V, Real.exp (a j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
    have hZb : 0 < ∑ j : Fin V, Real.exp (b j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
    have hsum_le : ∑ j : Fin V, Real.exp (a j) ≤ (∑ j : Fin V, Real.exp (b j)) * Real.exp δ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (hab j)
    unfold lseVec
    calc Real.log (∑ j : Fin V, Real.exp (a j))
        ≤ Real.log ((∑ j : Fin V, Real.exp (b j)) * Real.exp δ) := Real.log_le_log hZa hsum_le
      _ = Real.log (∑ j : Fin V, Real.exp (b j)) + Real.log (Real.exp δ) :=
          Real.log_mul hZb.ne' (Real.exp_pos δ).ne'
      _ = Real.log (∑ j : Fin V, Real.exp (b j)) + δ := by rw [Real.log_exp]
  have hlse_lip : |lseVec z - lseVec w| ≤ δ := by
    have h1 := hlse_lip_one z w fun j => by linarith [(abs_le.mp (hdiff j)).2]
    have h2 := hlse_lip_one w z fun j => by linarith [(abs_le.mp (hdiff j)).1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hls_lip : ∀ i : Fin V, |logSmax z i - logSmax w i| ≤ 2 * δ := by
    intro i
    have hrew : logSmax z i - logSmax w i = (z i - w i) - (lseVec z - lseVec w) := by
      unfold logSmax; ring
    rw [hrew]
    calc |(z i - w i) - (lseVec z - lseVec w)|
        ≤ |z i - w i| + |lseVec z - lseVec w| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hdiff i) hlse_lip
      _ = 2 * δ := by ring
  have hce_lip : |ceLoss p z - ceLoss p w| ≤ 2 * δ := by
    have hrew : ceLoss p z - ceLoss p w = -∑ i : Fin V, p i * (logSmax z i - logSmax w i) := by
      unfold ceLoss
      rw [show (-∑ i : Fin V, p i * logSmax z i) - (-∑ i : Fin V, p i * logSmax w i) =
          -((∑ i : Fin V, p i * logSmax z i) - ∑ i : Fin V, p i * logSmax w i) by ring,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, abs_neg]
    calc |∑ i : Fin V, p i * (logSmax z i - logSmax w i)|
        ≤ ∑ i : Fin V, |p i * (logSmax z i - logSmax w i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin V, p i * |logSmax z i - logSmax w i| :=
          Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hp_nn i)]
      _ ≤ ∑ i : Fin V, p i * (2 * δ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hls_lip i) (hp_nn i)
      _ = (∑ i : Fin V, p i) * (2 * δ) := (Finset.sum_mul _ _ _).symm
      _ = 2 * δ := by rw [hp_sum, one_mul]
  exact ⟨hshift_ls, hshift_ce, hexp_and_np, hfloor, hlse_lip, hls_lip, hce_lip⟩

end LogSoftmaxCE

/-! ### 2. Full `Pre-Norm` `Causal-Attn + MLP` Transformer Block Stack (`A25 × A03 × A24`) -/

section FullTransformerStack

/-- Single full `Pre-Norm` Transformer block:
first `RMSNorm-ε → Causal-Attn` (scale `α`), then `RMSNorm-ε → tokenwise MLP/SwiGLU/MoE` (scale `β`). -/
noncomputable def fullBlockStep {T d : ℕ} (ε α β : ℝ)
    (z : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Fin T → EuclideanSpace ℝ (Fin d) :=
  let y := prenormCausalStep ε α z V x
  fun i => y i + β • mlp (rmsNormEpsVec ε (y i))

/-- `L`-layer stack of full `Pre-Norm` `Causal-Attn + MLP` Transformer blocks. -/
noncomputable def fullBlockStack {T d : ℕ} (ε α β : ℝ)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) : ℕ → Fin T → EuclideanSpace ℝ (Fin d)
  | 0 => h₀
  | ℓ + 1 => fullBlockStep ε α β (z ℓ) (V ℓ) (mlp ℓ) (fullBlockStack ε α β z V mlp h₀ ℓ)

/-- **A26 Theorem 2a (Full `Pre-Norm` `Attn + MLP` Stack Growth & Exact Future-Token Isolation)**:
Couples `A24.rmsnorm_eps_contraction_and_leakage`, `A24.causal_softmax_isolation_and_shift`,
and `A25.prenormCausalStep` with arbitrary tokenwise `MLP`/`SwiGLU`/`MoE` sublayers. -/
theorem full_transformer_block_stack_bound {T d : ℕ} {ε α β : ℝ} (hε : 0 < ε)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B_attn B_mlp : ℕ → ℝ)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B_attn ℓ)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let h := fullBlockStack ε α β z V mlp h₀
    let h' := fullBlockStack ε α β z V mlp h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ + |β| * B_mlp ℓ) ∧
    (∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * (∑ ℓ ∈ Finset.range L, B_attn ℓ) +
      |β| * (∑ ℓ ∈ Finset.range L, B_mlp ℓ)) ∧
    (∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' L j = h L j) := by
  intro h h'
  have hnorm_lt : ∀ x : EuclideanSpace ℝ (Fin d), ‖rmsNormEpsVec ε x‖ < 1 :=
    (rmsnorm_eps_contraction_and_leakage (E := EuclideanSpace ℝ (Fin d)) hε).1
  have hstep_le : ∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ + |β| * B_mlp ℓ := by
    intro ℓ i
    let y := prenormCausalStep ε α (z ℓ) (V ℓ) (h ℓ)
    have hy_le : ‖y i‖ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ := by
      have h1 := (prenorm_causal_stack_growth_and_isolation (α := α) hε
        (fun _ => z ℓ) (fun _ => V ℓ) (fun _ => B_attn ℓ)
        (fun _ => hV_bound ℓ) (fun _ => hz_causal ℓ) (fun _ => hV_causal ℓ) (h ℓ) (h ℓ)).1 0 i
      exact h1
    have hm_le : ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤ B_mlp ℓ :=
      hmlp_bound ℓ _ (hnorm_lt (y i))
    change ‖y i + β • mlp ℓ (rmsNormEpsVec ε (y i))‖ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ + |β| * B_mlp ℓ
    calc ‖y i + β • mlp ℓ (rmsNormEpsVec ε (y i))‖
        ≤ ‖y i‖ + ‖β • mlp ℓ (rmsNormEpsVec ε (y i))‖ := norm_add_le _ _
      _ = ‖y i‖ + |β| * ‖mlp ℓ (rmsNormEpsVec ε (y i))‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ + |β| * B_mlp ℓ := by
          linarith [mul_le_mul_of_nonneg_left hm_le (abs_nonneg β)]
  have hcum : ∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * (∑ ℓ ∈ Finset.range L, B_attn ℓ) +
      |β| * (∑ ℓ ∈ Finset.range L, B_mlp ℓ) := by
    intro L
    induction L with
    | zero => intro i; simp [h, fullBlockStack]
    | succ ℓ ih =>
      intro i
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      linarith [hstep_le ℓ i, ih i]
  have hiso : ∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) →
      ∀ j : Fin T, j ≤ i → h' L j = h L j := by
    intro L
    induction L with
    | zero => intro i hp j hj; exact hp j hj
    | succ ℓ ih =>
      intro i hp j hj
      have hprev : ∀ k : Fin T, k ≤ j → h' ℓ k = h ℓ k :=
        fun k hk => ih i hp k (le_trans hk hj)
      have hy_eq : prenormCausalStep ε α (z ℓ) (V ℓ) (h' ℓ) j =
          prenormCausalStep ε α (z ℓ) (V ℓ) (h ℓ) j := by
        have h1 := (prenorm_causal_stack_growth_and_isolation (α := α) hε
          (fun _ => z ℓ) (fun _ => V ℓ) (fun _ => B_attn ℓ)
          (fun _ => hV_bound ℓ) (fun _ => hz_causal ℓ) (fun _ => hV_causal ℓ)
          (h ℓ) (h' ℓ)).2.2 1 j hprev j le_rfl
        exact h1
      change prenormCausalStep ε α (z ℓ) (V ℓ) (h' ℓ) j +
          β • mlp ℓ (rmsNormEpsVec ε (prenormCausalStep ε α (z ℓ) (V ℓ) (h' ℓ) j)) =
        prenormCausalStep ε α (z ℓ) (V ℓ) (h ℓ) j +
          β • mlp ℓ (rmsNormEpsVec ε (prenormCausalStep ε α (z ℓ) (V ℓ) (h ℓ) j))
      rw [hy_eq]
  exact ⟨hstep_le, hcum, hiso⟩

/-- **A26 Theorem 2b (`α = β = 1 / L` Uniform Depth-Independent Full Transformer Stack Bound)**:
With residual branch scaling `α = β = 1 / L` (`1 ≤ L`), proves
`‖h L i‖ ≤ ‖h₀ i‖ + B_attn_max + B_mlp_max` independently of depth `L`. -/
theorem full_transformer_block_invL_bound {T d L : ℕ} {ε B_attn_max B_mlp_max : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B_attn B_mlp : ℕ → ℝ)
    (hBa : ∀ ℓ, ℓ < L → B_attn ℓ ≤ B_attn_max)
    (hBm : ∀ ℓ, ℓ < L → B_mlp ℓ ≤ B_mlp_max)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B_attn ℓ)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    ‖fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) z V mlp h₀ L i‖ ≤
      ‖h₀ i‖ + B_attn_max + B_mlp_max := by
  have hcum := (full_transformer_block_stack_bound (α := 1 / (L : ℝ)) (β := 1 / (L : ℝ)) hε
    z V mlp B_attn B_mlp hV_bound hmlp_bound hz_causal hV_causal h₀ h₀).2.1 L i
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsa : ∑ ℓ ∈ Finset.range L, B_attn ℓ ≤ (L : ℝ) * B_attn_max := by
    calc ∑ ℓ ∈ Finset.range L, B_attn ℓ
        ≤ ∑ _ℓ ∈ Finset.range L, B_attn_max :=
          Finset.sum_le_sum fun ℓ hℓ => hBa ℓ (Finset.mem_range.mp hℓ)
      _ = (L : ℝ) * B_attn_max := by simp
  have hsm : ∑ ℓ ∈ Finset.range L, B_mlp ℓ ≤ (L : ℝ) * B_mlp_max := by
    calc ∑ ℓ ∈ Finset.range L, B_mlp ℓ
        ≤ ∑ _ℓ ∈ Finset.range L, B_mlp_max :=
          Finset.sum_le_sum fun ℓ hℓ => hBm ℓ (Finset.mem_range.mp hℓ)
      _ = (L : ℝ) * B_mlp_max := by simp
  have ha : |1 / (L : ℝ)| * (∑ ℓ ∈ Finset.range L, B_attn ℓ) ≤ B_attn_max := by
    rw [abs_of_pos (div_pos one_pos hLpos)]
    calc (1 / (L : ℝ)) * ∑ ℓ ∈ Finset.range L, B_attn ℓ
        ≤ (1 / (L : ℝ)) * ((L : ℝ) * B_attn_max) :=
          mul_le_mul_of_nonneg_left hsa (div_pos one_pos hLpos).le
      _ = B_attn_max := by field_simp [hLpos.ne']
  have hm : |1 / (L : ℝ)| * (∑ ℓ ∈ Finset.range L, B_mlp ℓ) ≤ B_mlp_max := by
    rw [abs_of_pos (div_pos one_pos hLpos)]
    calc (1 / (L : ℝ)) * ∑ ℓ ∈ Finset.range L, B_mlp ℓ
        ≤ (1 / (L : ℝ)) * ((L : ℝ) * B_mlp_max) :=
          mul_le_mul_of_nonneg_left hsm (div_pos one_pos hLpos).le
      _ = B_mlp_max := by field_simp [hLpos.ne']
  linarith

end FullTransformerStack

/-! ### 3. `MoE` Soft-Gating Convex-Hull, `TV` Sensitivity & Top-1 Margin Concentration (`A07 × A24`) -/

section MoEGating

/-- Soft-gated Mixture-of-Experts output `∑_e softmax(g)_e f_e`. -/
noncomputable def moeOut {E d : ℕ} (g : Fin E → ℝ)
    (f : Fin E → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  smaxAttnOut g f

/-- **A26 Theorem 3 (`MoE` Convex-Hull, `TV` Sensitivity & Top-1 Routing Margin Suppression)**:
For ANY `E ≥ 1` experts with bounded outputs `‖f e‖ ≤ B_e`:
1. Convex-hull cap `‖moeOut g f‖ ≤ B_e`;
2. Logit `TV` sensitivity `‖moeOut g f - moeOut g' f‖ ≤ 2 * B_e * tvDist (smaxVec g) (smaxVec g')`;
3. Top-1 margin dominance: `(∀ e ≠ eStar, g e + Δ ≤ g eStar) → 1 / (1 + (E - 1) * exp (-Δ)) ≤ smaxVec g eStar`;
4. Residual bound to top-1 expert: `‖moeOut g f - f eStar‖ ≤ 2 * B_e * (1 - smaxVec g eStar)`. -/
theorem moe_gating_hull_and_margin_gap {E d : ℕ} (hE : 1 ≤ E)
    (g g' : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (eStar : Fin E) {B_e Δ : ℝ} (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hgap : ∀ e : Fin E, e ≠ eStar → g e + Δ ≤ g eStar) :
    ‖moeOut g f‖ ≤ B_e ∧
    ‖moeOut g f - moeOut g' f‖ ≤ 2 * B_e * tvDist (smaxVec g) (smaxVec g') ∧
    1 / (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) ≤ smaxVec g eStar ∧
    ‖moeOut g f - f eStar‖ ≤ 2 * B_e * (1 - smaxVec g eStar) := by
  have ha := attn_convex_hull_value_and_tv_sensitivity hE g g' f f B_e 0 hF (fun _ => by simp)
  have hdual := (lse_entropy_legendre_duality hE g).1
  have hw_pos : ∀ e : Fin E, 0 < smaxVec g e := hdual.1
  have hsw : ∑ e : Fin E, smaxVec g e = 1 := hdual.2
  have _ : Nonempty (Fin E) := ⟨eStar⟩
  have hZpos : 0 < ∑ e : Fin E, Real.exp (g e) :=
    Finset.sum_pos (fun e _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ_le : ∑ e : Fin E, Real.exp (g e) ≤
      Real.exp (g eStar) * (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) := by
    have hsplit : ∑ e : Fin E, Real.exp (g e) =
        Real.exp (g eStar) + ∑ e ∈ Finset.univ.erase eStar, Real.exp (g e) :=
      (Finset.add_sum_erase Finset.univ (fun e => Real.exp (g e)) (Finset.mem_univ eStar)).symm
    have hrest : ∑ e ∈ Finset.univ.erase eStar, Real.exp (g e) ≤
        ((E : ℝ) - 1) * (Real.exp (g eStar) * Real.exp (-Δ)) := by
      calc ∑ e ∈ Finset.univ.erase eStar, Real.exp (g e)
          ≤ ∑ _e ∈ Finset.univ.erase eStar, Real.exp (g eStar - Δ) := by
            refine Finset.sum_le_sum fun e he => Real.exp_le_exp.mpr ?_
            linarith [hgap e (Finset.ne_of_mem_erase he)]
        _ = ((Finset.univ.erase eStar).card : ℝ) * Real.exp (g eStar - Δ) := by
            simp [Finset.sum_const]
        _ = ((E : ℝ) - 1) * (Real.exp (g eStar) * Real.exp (-Δ)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ eStar), Finset.card_fin,
              Nat.cast_sub hE, Nat.cast_one,
              show g eStar - Δ = g eStar + (-Δ) by ring, Real.exp_add]
    rw [hsplit]; linarith
  have hden_pos : 0 < 1 + ((E : ℝ) - 1) * Real.exp (-Δ) := by
    have hE1 : (0 : ℝ) ≤ (E : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
      linarith
    have : 0 ≤ ((E : ℝ) - 1) * Real.exp (-Δ) := mul_nonneg hE1 (Real.exp_pos _).le
    linarith
  have hdom : 1 / (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) ≤ smaxVec g eStar := by
    unfold smaxVec
    rw [div_le_div_iff₀ hden_pos hZpos]
    linarith
  have hres : ‖moeOut g f - f eStar‖ ≤ 2 * B_e * (1 - smaxVec g eStar) := by
    have hsub : moeOut g f - f eStar =
        ∑ e : Fin E, smaxVec g e • (f e - f eStar) := by
      unfold moeOut smaxAttnOut
      have h1 : f eStar = ∑ e : Fin E, smaxVec g e • f eStar := by
        rw [← Finset.sum_smul, hsw, one_smul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => (smul_sub _ _ _).symm
    have hsplit : ∑ e ∈ Finset.univ.erase eStar, smaxVec g e = 1 - smaxVec g eStar := by
      have h := Finset.add_sum_erase Finset.univ (smaxVec g) (Finset.mem_univ eStar)
      linarith
    rw [hsub]
    calc ‖∑ e : Fin E, smaxVec g e • (f e - f eStar)‖
        = ‖∑ e ∈ Finset.univ.erase eStar, smaxVec g e • (f e - f eStar)‖ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eStar)]; simp
      _ ≤ ∑ e ∈ Finset.univ.erase eStar, ‖smaxVec g e • (f e - f eStar)‖ := norm_sum_le _ _
      _ = ∑ e ∈ Finset.univ.erase eStar, smaxVec g e * ‖f e - f eStar‖ :=
          Finset.sum_congr rfl fun e _ => by rw [norm_smul, Real.norm_of_nonneg (hw_pos e).le]
      _ ≤ ∑ e ∈ Finset.univ.erase eStar, smaxVec g e * (2 * B_e) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw_pos e).le
          calc ‖f e - f eStar‖ ≤ ‖f e‖ + ‖f eStar‖ := norm_sub_le _ _
            _ ≤ B_e + B_e := add_le_add (hF e) (hF eStar)
            _ = 2 * B_e := by ring
      _ = (∑ e ∈ Finset.univ.erase eStar, smaxVec g e) * (2 * B_e) := (Finset.sum_mul _ _ _).symm
      _ = 2 * B_e * (1 - smaxVec g eStar) := by rw [hsplit]; ring
  exact ⟨ha.1, ha.2.2.1, hdom, hres⟩

end MoEGating

/-! ### 4. Concrete Quantitative Witnesses (`logsmax_fullblock_moe_a26_witness`) -/

section Witnesses

/-- **A26 Theorem 4 (Concrete Quantitative Witnesses — Round 18 Opening)**:
1. `V = 4` `CE` perturbation `δ = 1/4 → |Δ ceLoss| ≤ 1/2` and `-log 4 ≤ logSmax z 3`;
2. `L = 4, α = β = 1/4, ε = 1/4, B_attn = 2, B_mlp = 2` full `Attn + MLP` block stack:
   `‖h 4 i‖ ≤ ‖h₀ i‖ + 4` and mutating token `2` to `(999, 999)` leaves tokens `0, 1` identical;
3. `E = 4` `MoE` router with gap `Δ = log 3 → w e* ≥ 1/2` and residual `≤ B_e = 5`! -/
theorem logsmax_fullblock_moe_a26_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     |ceLoss p z - ceLoss p w| ≤ 1 / 2 ∧ -Real.log 4 ≤ logSmax z 3) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ u i j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u j => (2 : ℝ) • u j
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun _ u => (2 : ℝ) • u
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let h := fullBlockStack (1 / 4) (1 / 4) (1 / 4) z V mlp h₀
     let h' := fullBlockStack (1 / 4) (1 / 4) (1 / 4) z V mlp h₀'
     (∀ i : Fin 3, ‖h 4 i‖ ≤ ‖h₀ i‖ + 4) ∧ h' 4 0 = h 4 0 ∧ h' 4 1 = h 4 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let g : Fin 4 → ℝ := ![Real.log 3, 0, 0, 0]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     (1 / 2 : ℝ) ≤ smaxVec g 0 ∧ ‖moeOut g f - f 0‖ ≤ 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p z w
    have hce := log_softmax_shift_and_lipschitz (V := 4) (by norm_num) z w p (δ := 1 / 4)
      (fun j => by fin_cases j <;> norm_num [z, w])
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p])
    refine ⟨by linarith [hce.2.2.2.2.2.2], ?_⟩
    simpa using hce.2.2.2.1 3 (fun j => by fin_cases j <;> simp [z] <;> norm_num)
  · intro e z V mlp h₀ h₀' h h'
    have hV_bound : ∀ ℓ u j, (∀ k : Fin 3, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ (2 : ℝ) := by
      intro _ u j hu; simp [V, norm_smul]; linarith [hu j]
    have hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ (2 : ℝ) := by
      intro _ u hu; simp [mlp, norm_smul]; linarith
    have hz_causal : ∀ ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → z ℓ u' i j = z ℓ u i j := by
      intro _ u u' i hu j hj; simp only [z]; rw [hu i le_rfl, hu j hj]
    have hV_causal : ∀ ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → V ℓ u' j = V ℓ u j := by
      intro _ u u' i hu j hj; simp only [V]; rw [hu j hj]
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have hb := full_transformer_block_invL_bound (T := 3) (d := 2) (L := 4)
        (ε := 1 / 4) (B_attn_max := 2) (B_mlp_max := 2) (by norm_num) (by norm_num)
        z V mlp (fun _ => 2) (fun _ => 2) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
        hV_bound hmlp_bound hz_causal hV_causal h₀ i
      have hα : fullBlockStack (1 / 4) (1 / 4) (1 / 4) z V mlp h₀ 4 i =
          fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) z V mlp h₀ 4 i :=
        congrArg (fun α => fullBlockStack (1 / 4) α α z V mlp h₀ 4 i) h14.symm
      dsimp only [h]
      rw [hα]
      exact le_of_eq_of_le (by congr 1) (hb.trans_eq (by ring))
    · exact (full_transformer_block_stack_bound (α := 1 / 4) (β := 1 / 4) (by norm_num)
        z V mlp (fun _ => 2) (fun _ => 2) hV_bound hmlp_bound hz_causal hV_causal h₀ h₀').2.2
        4 1 (fun j hj => by fin_cases j <;> simp_all [h₀, h₀']) 0 (by decide)
    · exact (full_transformer_block_stack_bound (α := 1 / 4) (β := 1 / 4) (by norm_num)
        z V mlp (fun _ => 2) (fun _ => 2) hV_bound hmlp_bound hz_causal hV_causal h₀ h₀').2.2
        4 1 (fun j hj => by fin_cases j <;> simp_all [h₀, h₀']) 1 (by decide)
  · intro e g f
    have hF : ∀ j : Fin 4, ‖f j‖ ≤ 5 := fun j => by
      have hsq : ‖f j‖ ^ 2 = 25 := by
        fin_cases j <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, e]; norm_num)
      nlinarith [norm_nonneg (f j)]
    have hgap : ∀ j : Fin 4, j ≠ 0 → g j + Real.log 3 ≤ g 0 := fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · simp [g]
      · simp [g]
      · simp [g]
    have hm := moe_gating_hull_and_margin_gap (E := 4) (d := 2) (by norm_num)
      g g f 0 (B_e := 5) (Δ := Real.log 3) hF hgap
    have hexp : Real.exp (-Real.log 3) = 1 / 3 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
    have hdom : (1 / 2 : ℝ) ≤ smaxVec g 0 := by
      have h := hm.2.2.1; rw [hexp] at h; norm_num at h; exact h
    exact ⟨hdom, by linarith [hm.2.2.2]⟩

end Witnesses

end TheoryLab.NNSubRiemannian
