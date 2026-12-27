import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A25MultiHeadPreNormAndRoPECausal
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble
import TheoryLab.NNSubRiemannian.M23PerplexityTempTVDriftAndUnified
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak

/-!
# O26 (`O02 × O20 × O25 × A24 × A25 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# `Multi-Head` `KL-Prox` Score-Noise Robustness, `Muon`-Trained `Pre-Norm` Causal Stack Step-and-Depth-Uniform Output Bound & Position-Independent `RoPE` Attention Perturbation

Couples `A25` (`mhaOut`, `prenormCausalStack`, `rope_relative_pos_causal_invariance`),
`O25` (`attn_klprox_score_robustness`, `muon_multistep_spectral_envelope`),
`M23` (`boltzmann_klprox_tv_drift`), `O20` (`klProxDist`), and `E08` (`SpecLe`):

1. **`Multi-Head` `KL-Prox` Score-Noise Robustness (`mha_klprox_score_robustness`)**:
   - Composes `A25.mha_convex_hull_value_and_tv_sensitivity` with `M23.boltzmann_klprox_tv_drift`
     for ANY `H ≥ 1, T ≥ 1, d_v, d_o : ℕ`, positive priors `q h`, `η h > 0`, `0 ≤ L h`,
     `‖W_O h u‖ ≤ L h * ‖u‖`, `‖V h j‖ ≤ B`, and `|g h j - g' h j| ≤ δ h`:
     - Heterogeneous bound: **`‖Δ mhaOut‖ ≤ 2 * B * ∑ h, L h * √(η h * δ h)`**;
     - Uniform bound (`η h = η₀, δ h = δ₀`): **`‖Δ mhaOut‖ ≤ 2 * B * (∑ h, L h) * √(η₀ * δ₀)`**.

2. **`Muon`-Trained `Pre-Norm` Causal Stack Uniform Step-and-Depth Bound (`muon_prenorm_causal_stack_bound`)**:
   - Couples `O25.muon_multistep_spectral_envelope` with `A25.prenorm_causal_stack_invL_uniform_bound`.
   - If every layer's value matrix `W_V ℓ` follows a `Muon` update inside the `1 / λ` absorbing ball
     (`SpecLe (W_V ℓ 0) R₀`, `R₀ ≤ 1 / λ`, `SpecLe (U ℓ t) 1`, `0 < η, 0 < λ, η * λ ≤ 1`), then
     for ALL depths `L ≥ 1` (with `α = 1 / L`), ALL training steps `t : ℕ`, and ALL queries `i : Fin T`:
     - **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / λ`** (simultaneously step-independent and depth-independent!);
     - Exact causal future-token zero isolation through all `L` layers at every training step `t`!

3. **`RoPE` Position-Independent `QK` Perturbation & `KL-Prox` Stability (`rope_qk_perturbation_and_klprox_stability`)**:
   - Over ANY real inner-product space `E` and additive rotary group `R_pos : ℤ → (E ≃ₗᵢ[ℝ] E)`:
     - **`|⟪R_pos p q, R_pos r k⟫ - ⟪R_pos p q', R_pos r k'⟫| ≤ ‖q - q'‖ * ‖k‖ + ‖q'‖ * ‖k - k'‖`**
       independently of positions `p, r : ℤ`;
     - Composed with `O25.attn_klprox_score_robustness`: uniform `KL-Prox` attention output drift
       **`≤ 2 * B * √(η * δ)`** independently of context length and global position shift `Δ`!

4. **Concrete Quantitative Witnesses (`mha_muon_rope_o26_witness`)**:
   - `H = 2, T = 2, d_v = d_o = 2, B = 5, L_h = 1/2, η = 1/8, δ = 2` → **`‖Δ mhaOut‖ ≤ 5`**;
   - `L = 4, α = 1/4, ε = 1/4, λ = 1/2, η = 1/2`, `W_V ℓ 0 = 2 I₂`, `U ℓ t = I₂` →
     **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 2`** for ALL `t : ℕ` (exact boundary of absorbing ball!) plus future-token isolation;
   - `2D` rotary group `rot90Pow`: score perturbation at `p = 1000000, r = 999997` matches `p = 3, r = 0` identically!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Multi-Head` `KL-Prox` Score-Noise Robustness (`A25 × M23 × O25`) -/

section MHAKLProx

private lemma klProxDist_eq_smaxVec' {T : ℕ} (q g : Fin T → ℝ) (η : ℝ) (hq : ∀ j, 0 < q j) :
    klProxDist q g η = smaxVec (fun j => Real.log (q j) - η * g j) := by
  funext j; unfold klProxDist klProxZ smaxVec
  have hterm : ∀ k : Fin T, Real.exp (Real.log (q k) - η * g k) = q k * Real.exp (-η * g k) := by
    intro k
    rw [show Real.log (q k) - η * g k = Real.log (q k) + (-η * g k) by ring, Real.exp_add,
      Real.exp_log (hq k)]
  simp_rw [hterm]

/-- **O26 Theorem 1 (`Multi-Head` `KL-Prox` Score-Noise Robustness)**:
Composes `A25.mha_convex_hull_value_and_tv_sensitivity` with `M23.boltzmann_klprox_tv_drift`
for arbitrary unnormalized positive priors `q h`, per-head step sizes `η h > 0`, and noise caps `δ h`. -/
theorem mha_klprox_score_robustness {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (q g g' : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L η δ : Fin H → ℝ) (B : ℝ)
    (hq : ∀ h j, 0 < q h j)
    (hη : ∀ h, 0 < η h)
    (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hdiff : ∀ h j, |g h j - g' h j| ≤ δ h) :
    ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j)) -
      (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j))‖ ≤
      2 * B * ∑ h : Fin H, L h * Real.sqrt (η h * δ h) ∧
    (∀ η₀ δ₀ : ℝ, 0 < η₀ → (∀ h, η h = η₀) → (∀ h, δ h = δ₀) →
      ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j)) -
        (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j))‖ ≤
        2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * δ₀)) := by
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (V ⟨0, by omega⟩ ⟨0, by omega⟩))
    (hV ⟨0, by omega⟩ ⟨0, by omega⟩)
  let z : Fin H → Fin T → ℝ := fun h j => Real.log (q h j) - η h * g h j
  let w : Fin H → Fin T → ℝ := fun h j => Real.log (q h j) - η h * g' h j
  have hmha := (mha_convex_hull_value_and_tv_sensitivity hH hT z w V V W_O L B 0
    hL_nn hWO hV (fun _ _ => by simp)).2.2.1
  have hlhs : mhaOut z V W_O =
      ∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j) := by
    unfold mhaOut smaxAttnOut
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← klProxDist_eq_smaxVec' (q h) (g h) (η h) (hq h)]
  have hrhs : mhaOut w V W_O =
      ∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j) := by
    unfold mhaOut smaxAttnOut
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← klProxDist_eq_smaxVec' (q h) (g' h) (η h) (hq h)]
  rw [hlhs, hrhs] at hmha
  have htv_sum : ∑ h : Fin H, L h * tvDist (smaxVec (z h)) (smaxVec (w h)) ≤
      ∑ h : Fin H, L h * Real.sqrt (η h * δ h) := by
    refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hL_nn h)
    have hdrift := (boltzmann_klprox_tv_drift hT (q h) (g h) (g' h) (η h) (δ h)
      (hq h) (hη h) (hdiff h)).2.2.1
    rw [← klProxDist_eq_smaxVec' (q h) (g h) (η h) (hq h),
      ← klProxDist_eq_smaxVec' (q h) (g' h) (η h) (hq h)]
    exact hdrift
  have hmain :
      ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j)) -
        (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j))‖ ≤
      2 * B * ∑ h : Fin H, L h * Real.sqrt (η h * δ h) :=
    le_trans hmha (mul_le_mul_of_nonneg_left htv_sum (by linarith))
  refine ⟨hmain, fun η₀ δ₀ _ hη_eq hδ_eq => ?_⟩
  have hsum_eq : ∑ h : Fin H, L h * Real.sqrt (η h * δ h) =
      (∑ h : Fin H, L h) * Real.sqrt (η₀ * δ₀) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by rw [hη_eq h, hδ_eq h]
  rw [hsum_eq] at hmain
  linarith

end MHAKLProx

/-! ### 2. `Muon`-Trained `Pre-Norm` Causal Stack Uniform Step-and-Depth Bound (`O25 × A25 × E08`) -/

section MuonPreNormStack

/-- Linear map on `EuclideanSpace ℝ (Fin d)` induced by matrix-vector multiplication `M.mulVec`. -/
noncomputable def matToEuclLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e := (WithLp.equiv 2 (Fin d → ℝ)).symm
  { toFun := fun u => e (M.mulVec (WithLp.equiv 2 (Fin d → ℝ) u))
    map_add' := fun u v => by
      ext j; simp [e, Matrix.mulVec_add]
    map_smul' := fun c u => by
      ext j; simp [e, Matrix.mulVec_smul] }

/-- `E08.SpecLe M c` implies the Euclidean operator bound `‖matToEuclLin M u‖ ≤ c * ‖u‖`. -/
lemma specLe_norm_matToEuclLin {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hM : SpecLe M c) (u : EuclideanSpace ℝ (Fin d)) :
    ‖matToEuclLin M u‖ ≤ c * ‖u‖ := by
  have hsq : ‖matToEuclLin M u‖ ^ 2 ≤ (c * ‖u‖) ^ 2 := by
    have hlhs : ‖matToEuclLin M u‖ ^ 2 =
        dotProduct (M.mulVec (WithLp.equiv 2 (Fin d → ℝ) u))
          (M.mulVec (WithLp.equiv 2 (Fin d → ℝ) u)) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [matToEuclLin, dotProduct, sq]
    have hrhs : ‖u‖ ^ 2 =
        dotProduct (WithLp.equiv 2 (Fin d → ℝ) u) (WithLp.equiv 2 (Fin d → ℝ) u) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hlhs, mul_pow, hrhs]
    exact hM.2 (WithLp.equiv 2 (Fin d → ℝ) u)
  have hc_nn : 0 ≤ c := hM.1
  nlinarith [norm_nonneg (matToEuclLin M u), mul_nonneg hc_nn (norm_nonneg u)]

/-- **O26 Theorem 2 (`Muon`-Trained `Pre-Norm` Causal Stack Step-and-Depth-Uniform Bound)**:
Combines `O25.muon_multistep_spectral_envelope` with `A25.prenorm_causal_stack_invL_uniform_bound`:
when every layer's value matrix `W_V ℓ` obeys a `Muon` update inside the `1 / λ` absorbing ball,
the `L`-layer `α = 1 / L` `Pre-Norm` causal stack satisfies `‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / λ`
uniformly across ALL steps `t : ℕ`, ALL depths `L ≥ 1`, and ALL queries `i`, with exact future isolation! -/
theorem muon_prenorm_causal_stack_bound {T d L : ℕ} {ε η lam R₀ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : R₀ ≤ 1 / lam)
    (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η * lam) • W_V ℓ t + η • U ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let h := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀
    let h' := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀'
    (∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + 1 / lam) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro V_step h h'
  have hspec : ∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_V ℓ) (U ℓ) hη hlam hηlam
      (hW0 ℓ) (hU ℓ) (hstep ℓ)).2 hR₀ t
  have hV_bound : ∀ t ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u j‖ ≤ 1 / lam := by
    intro t ℓ u j hu
    calc ‖matToEuclLin (W_V ℓ t) (u j)‖
        ≤ (1 / lam) * ‖u j‖ := specLe_norm_matToEuclLin (hspec t ℓ) (u j)
      _ ≤ (1 / lam) * 1 := mul_le_mul_of_nonneg_left (hu j).le (div_pos one_pos hlam).le
      _ = 1 / lam := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V_step t ℓ u' j = V_step t ℓ u j := by
    intro t ℓ u u' i hu j hj; dsimp only [V_step]; rw [hu j hj]
  refine ⟨hspec, ?_, ?_⟩
  · intro t i
    exact prenorm_causal_stack_invL_uniform_bound hε hL (z t) (V_step t)
      (fun _ => 1 / lam) (fun _ _ => le_rfl) (hV_bound t) (hz_causal t) (hV_causal t) h₀ i
  · intro t i hp j hj
    exact (prenorm_causal_stack_growth_and_isolation (α := 1 / (L : ℝ)) hε (z t) (V_step t)
      (fun _ => 1 / lam) (hV_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.2 L i hp j hj

end MuonPreNormStack

/-! ### 3. `RoPE` Position-Independent `QK` Perturbation & `KL-Prox` Stability (`A25 × O25`) -/

section RoPEPerturbation

/-- **O26 Theorem 3 (`RoPE` Position-Independent `QK` Score Perturbation & `KL-Prox` Stability)**:
Over ANY real inner-product space `E` and additive rotary group `R_pos : ℤ → (E ≃ₗᵢ[ℝ] E)`,
query/key perturbations obey a bound completely independent of sequence positions `p, r : ℤ`
and compose directly with `O25.attn_klprox_score_robustness`. -/
theorem rope_qk_perturbation_and_klprox_stability {T d : ℕ} (hT : 1 ≤ T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (q q' : E) (k k' : Fin T → E)
    (s η δ B : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hδ : ∀ j, |s| * (‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖) ≤ δ) :
    (∀ p r : ℤ, ∀ u u' v v' : E,
      |inner ℝ (R_pos p u) (R_pos r v) - inner ℝ (R_pos p u') (R_pos r v')| ≤
        ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖) ∧
    (∀ Δ : ℤ,
      let g : Fin T → ℝ := fun j => s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q) (R_pos (pos j + Δ) (k j))
      let g' : Fin T → ℝ := fun j => s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
      ‖(∑ j : Fin T, klProxDist q_pr g η j • V j) - (∑ j : Fin T, klProxDist q_pr g' η j • V j)‖ ≤
        2 * B * Real.sqrt (η * δ)) := by
  have hrel : ∀ p r : ℤ, ∀ u v : E, inner ℝ (R_pos p u) (R_pos r v) = inner ℝ (R_pos (p - r) u) v :=
    fun p r u v =>
      (rope_relative_pos_causal_invariance (T := 1) (d := d) R_pos hadd hzero s
        (fun _ => u) (fun _ => v) (fun _ => 0) (fun _ => p) ⟨0, by omega⟩).1 p r u v
  have hpert : ∀ p r : ℤ, ∀ u u' v v' : E,
      |inner ℝ (R_pos p u) (R_pos r v) - inner ℝ (R_pos p u') (R_pos r v')| ≤
        ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
    intro p r u u' v v'
    rw [hrel p r u v, hrel p r u' v']
    have hsplit : inner ℝ (R_pos (p - r) u) v - inner ℝ (R_pos (p - r) u') v' =
        inner ℝ (R_pos (p - r) (u - u')) v + inner ℝ (R_pos (p - r) u') (v - v') := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    calc |inner ℝ (R_pos (p - r) (u - u')) v + inner ℝ (R_pos (p - r) u') (v - v')|
        ≤ |inner ℝ (R_pos (p - r) (u - u')) v| + |inner ℝ (R_pos (p - r) u') (v - v')| :=
          abs_add_le _ _
      _ ≤ ‖R_pos (p - r) (u - u')‖ * ‖v‖ + ‖R_pos (p - r) u'‖ * ‖v - v'‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
          rw [(R_pos (p - r)).norm_map, (R_pos (p - r)).norm_map]
  refine ⟨hpert, fun Δ => ?_⟩
  intro g g'
  have hdiff : ∀ j : Fin T, |g j - g' j| ≤ δ := by
    intro j
    dsimp only [g, g']
    rw [← mul_sub, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (hpert _ _ q q' (k j) (k' j)) (abs_nonneg s)) (hδ j)
  exact attn_klprox_score_robustness hT q_pr g g' V η δ B hq_pr hη hdiff hV

end RoPEPerturbation

/-! ### 4. Concrete Quantitative Witnesses (`mha_muon_rope_o26_witness`) -/

section Witnesses

/-- Concrete `2D` `90°` rotation equiv generating a `ℤ`-indexed rotary group. -/
private noncomputable def rot90E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  { toFun := fun x => e ![-(x 1), x 0]
    invFun := fun x => e ![x 1, -(x 0)]
    map_add' := fun x y => by
      ext j; fin_cases j
      · simp [e]; ring
      · simp [e]
    map_smul' := fun c x => by ext j; fin_cases j <;> simp [e]
    left_inv := fun x => by ext j; fin_cases j <;> simp [e]
    right_inv := fun x => by ext j; fin_cases j <;> simp [e]
    norm_map' := fun x => by
      change ‖e ![-(x 1), x 0]‖ = ‖x‖
      have hsq : ‖e ![-(x 1), x 0]‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [e]; ring
      nlinarith [norm_nonneg (e ![-(x 1), x 0]), norm_nonneg x] }

/-- `ℤ`-indexed rotary group `m ↦ rot90E ^ m`. -/
private noncomputable def rot90Group : ℤ → (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  fun m =>
    { rot90E.toLinearEquiv ^ m with
      norm_map' := by
        induction m using Int.induction_on with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          have hstep : rot90E.toLinearEquiv ^ ((k : ℤ) + 1) =
              rot90E.toLinearEquiv * rot90E.toLinearEquiv ^ (k : ℤ) := by
            rw [add_comm, zpow_add, zpow_one]
          change ‖(rot90E.toLinearEquiv ^ ((k : ℤ) + 1)) x‖ = ‖x‖
          rw [hstep, LinearEquiv.mul_apply]
          change ‖rot90E ((rot90E.toLinearEquiv ^ (k : ℤ)) x)‖ = ‖x‖
          rw [rot90E.norm_map, ih x]
        | pred k ih =>
          intro x
          have hstep : rot90E.toLinearEquiv ^ (-(k : ℤ) - 1) =
              rot90E.symm.toLinearEquiv * rot90E.toLinearEquiv ^ (-(k : ℤ)) := by
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
          change ‖(rot90E.toLinearEquiv ^ (-(k : ℤ) - 1)) x‖ = ‖x‖
          rw [hstep, LinearEquiv.mul_apply]
          change ‖rot90E.symm ((rot90E.toLinearEquiv ^ (-(k : ℤ))) x)‖ = ‖x‖
          rw [rot90E.symm.norm_map, ih x] }

/-- **O26 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `H = 2, T = 2, d_v = d_o = 2, B = 5, L_h = 1/2, η = 1/8, δ = 2` → **`‖Δ mhaOut‖ ≤ 5`**;
2. `L = 4, α = 1/4, ε = 1/4, λ = 1/2, η = 1/2`, `W_V ℓ 0 = 2 I₂`, `U ℓ t = I₂` →
   **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 2`** for ALL `t : ℕ` plus causal isolation of future token `2`;
3. `2D` rotary group `rot90Group` satisfies identical inner product and perturbation bound
   at `p = 1000000, r = 999997` and `p = 3, r = 0`! -/
theorem mha_muon_rope_o26_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
     let g : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 0]
     let g' : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 2]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![-4, 3]], ![e ![0, 5], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     ‖(∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g h) (1 / 8) j • V h j)) -
       (∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g' h) (1 / 8) j • V h j))‖ ≤ 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 i‖ ≤ ‖h₀ i‖ + 2) ∧
     (∀ t : ℕ,
       prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀' 4 0 =
         prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 0)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : EuclideanSpace ℝ (Fin 2) := e ![1, 2]
     let k : EuclideanSpace ℝ (Fin 2) := e ![3, -1]
     inner ℝ (rot90Group 1000000 q) (rot90Group 999997 k) =
       inner ℝ (rot90Group 3 q) (rot90Group 0 k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e q g g' V W_O
    have hV : ∀ h j : Fin 2, ‖V h j‖ ≤ 5 := fun h j => by
      have hsq : ‖V h j‖ ^ 2 = 25 := by
        fin_cases h <;> fin_cases j <;>
          (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V h j)]
    have hWO : ∀ (h : Fin 2) u, ‖W_O h u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := fun _ u => by
      simp [W_O, norm_smul]
    have hm := (mha_klprox_score_robustness (H := 2) (T := 2) (d_v := 2) (d_o := 2)
      (by norm_num) (by norm_num) q g g' V W_O (fun _ => 1 / 2) (fun _ => 1 / 8) (fun _ => 2) 5
      (fun _ j => by fin_cases j <;> norm_num [q])
      (fun _ => by norm_num)
      (fun _ => by norm_num)
      hWO hV
      (fun _ j => by fin_cases j <;> norm_num [g, g'])).2 (1 / 8) 2 (by norm_num) (fun _ => rfl) (fun _ => rfl)
    have hsum : ∑ _h : Fin 2, (1 / 2 : ℝ) = 1 := by rw [Fin.sum_univ_two]; norm_num
    have hs : Real.sqrt ((1 / 8 : ℝ) * 2) = 1 / 2 := by
      rw [show (1 / 8 : ℝ) * 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsum, hs] at hm; linarith
  · intro e W_V U V_step z h₀ h₀'
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp [Matrix.one_mulVec]
    have hSpec2I : SpecLe ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
      have h := specLe_smul (2 : ℝ) hSpecI; norm_num at h; exact h
    have hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ _
      dsimp only [W_V, U]
      rw [smul_smul, ← add_smul]
      congr 1; norm_num
    have hz_causal : ∀ t ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → z t ℓ u' i j = z t ℓ u i j := by
      intro _ _ u u' i hu j hj; dsimp only [z]; rw [hu i le_rfl, hu j hj]
    have hm := muon_prenorm_causal_stack_bound (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η := 1 / 2) (lam := 1 / 2) (R₀ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      W_V U (fun _ => hSpec2I) (by norm_num) (fun _ _ => hSpecI) hstep z hz_causal h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have h2 : (1 / (1 / 2 : ℝ)) = (2 : ℝ) := by norm_num
    refine ⟨fun t i => ?_, fun t => ?_⟩
    · have hb := hm.2.1 t i
      have hα : prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 i =
          prenormCausalStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t) h₀ 4 i :=
        congrArg (fun α => prenormCausalStack (1 / 4) α (z t) (V_step t) h₀ 4 i) h14.symm
      rw [hα, ← h2]
      exact le_of_eq_of_le (by congr 1) hb
    · have hi := hm.2.2 t 1 (fun j hj => by fin_cases j <;> simp_all [h₀, h₀']) 0 (by decide)
      have hα1 : prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀' 4 0 =
          prenormCausalStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t) h₀' 4 0 :=
        congrArg (fun α => prenormCausalStack (1 / 4) α (z t) (V_step t) h₀' 4 0) h14.symm
      have hα2 : prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 0 =
          prenormCausalStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t) h₀ 4 0 :=
        congrArg (fun α => prenormCausalStack (1 / 4) α (z t) (V_step t) h₀ 4 0) h14.symm
      rw [hα1, hα2]
      exact hi
  · intro e q k
    have hadd : ∀ a b : ℤ, ∀ x : EuclideanSpace ℝ (Fin 2),
        rot90Group a (rot90Group b x) = rot90Group (a + b) x := by
      intro a b x
      change (rot90E.toLinearEquiv ^ a) ((rot90E.toLinearEquiv ^ b) x) =
        (rot90E.toLinearEquiv ^ (a + b)) x
      rw [← LinearEquiv.mul_apply, ← zpow_add]
    have hzero : ∀ x : EuclideanSpace ℝ (Fin 2), rot90Group 0 x = x := fun x => by
      change (rot90E.toLinearEquiv ^ (0 : ℤ)) x = x; simp
    have hrel := (rope_relative_pos_causal_invariance (T := 1) (d := 2) rot90Group hadd hzero
      1 (fun _ => q) (fun _ => k) (fun _ => 0) (fun _ => 0) ⟨0, by omega⟩).1
    rw [hrel 1000000 999997 q k, hrel 3 0 q k]
    norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
