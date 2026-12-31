import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A44PreNormAttnExactGradGD

/-!
# A46 (`A-3` | `A39 × A41 × A43 × A44`):
# Arbitrary-Dimension Large-Logit Post-Norm Self-Attention Contraction,
# Universal `2 / sinh(2t)` Hilbert-Cone Collapse & Sharp Small-`t` Failure

Closes the open Post-Norm half of `FRAMEWORK.md` **`A-3`** (*"open: arbitrary-`d` large-logit
Post-Norm"*), lifting `A44.postNorm_attn_learnedB_contraction` from its hardcoded
`d = 2, ε = 1/4, α = 20, 97/100` instance to **arbitrary dimension `d ≥ 1`**, **arbitrary
sequence length `T ≥ 1`**, **arbitrary depth `L : ℕ`**, **arbitrary `α ≥ 20`**, and **arbitrary
`ε ∈ (0, 1/4]`** (plus exact `ε = 0` global convergence for ALL `α > 0` and completely
**unbounded** `B_ℓ`!):

1. **Universal `tanh` Log-Derivative & Hilbert-Cone Ratio Calculus**:
   - `sinh_div_self_strictMonoOn`: `x ↦ sinh x / x` is strictly increasing on `(0, ∞)`;
   - `tanh_div_self_strictAntiOn`: `x ↦ tanh x / x` is strictly decreasing on `(0, ∞)`;
   - `tanh_sech2_div_tanh_eq`: `sech²(t) / tanh(t) = 2 / sinh(2 t)` for all `t ≠ 0`
     (giving the exact sharp asymptotic contraction threshold `t > ½ arsinh 2 ≈ 0.7218` and
     the universal `1_d`-ray rate `2 / sinh 2 ≈ 0.5514 < 1`);
   - `tanh_ratio_antitone` & `tanh_cone_ratio_bound`: exact shrinking of the Hilbert projective
     cone ratio `c ↦ tanh(s_lo) / tanh(s_lo / c) < c` for ALL `c > 1, s_lo > 0`.
2. **Global Positive-Cone Rank Collapse at `ε = 0, W_ℓ = α I_d`
   (`postNorm_global_cone_collapse_of_W_eq_alpha_id`)**:
   - For ALL `d ≥ 1`, ALL `T ≥ 1`, ALL `α > 0`, ANY per-layer `B : ℕ → Matrix (Fin d) (Fin d) ℝ`
     (zero bound on `‖B_ℓ‖`!), and ANY strictly positive initial state `X₀` (`∀ i k, 0 < X₀ i k`),
     every entry of `postNormAttnStack 0 B (fun _ => α • 1) ℓ X₀ i k` converges to `1` as `ℓ → ∞`!
3. **General-`d`, Large-`α` Non-Uniform Learned-`(B, W)` Post-Norm Contraction
   (`postNorm_cone_invariance_general_d`, `postNorm_attn_learnedB_contraction_general_d`,
   `postNorm_depth_L_token_collapse_and_sensitivity`)**:
   - Uses the dimension-free Euclidean token-max norm `tokMax2` (zero `√d` loss!) and the
     attention-invariant Hilbert cone `InPosCone (6 / 5) (99 / 100)`;
   - For ALL `d, T ≥ 1`, `α ≥ 20`, `0 < ε ≤ 1/4`, row-`ℓ₁` & operator perturbations
     `≤ α / 100` around `α I_d`, and non-uniform `‖matCLM B_ℓ‖ ≤ 1 / (500 d)`:
     leaves `InPosCone (6 / 5) (99 / 100)` invariant (for unbounded `B_ℓ`!) and contracts
     `tokMax2` by **`≤ 9 / 10 < 1`**, yielding exponential `≤ (9/10)^L` input-sensitivity
     vanishing and `≤ 2 (9/10)^L` pairwise token rank collapse for ALL `L : ℕ`.
4. **Sharp Small-`t` Expansion Counterexample & `d = 4, T = 3` Witness
   (`postNorm_small_t_expansion_counterexample`, `a46_postNorm_general_d_witness`)**:
   - Proves via exact `HasDerivAt` at `d = 2, T = 1, α = 1000, ε = 1/4, x = (1/2, 1/2)` along
     `(1, -1)` that the ratio strictly exceeds `3 / 2 > 1` (proving `t > ½ arsinh 2` is sharp!);
   - Concrete `d = 4, T = 3` witness with non-uniform `B` (`attnProb 0 0 < attnProb 0 1`),
     non-scalar `W`, all-`L` exponential collapse, and wild-ratio `ε = 0` convergence to `1`.
-/

open scoped BigOperators Matrix
open Real Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O40
open TheoryLab.NNSubRiemannian.A39PrePostNorm
open TheoryLab.NNSubRiemannian.A41TrainedPrePost
open TheoryLab.NNSubRiemannian.A43AttnPrePost
open TheoryLab.NNSubRiemannian.A44AttnExactGD

namespace TheoryLab.NNSubRiemannian.A46PostNormGeneralD

/-! ### 1. Core Definitions -/

/-- Positive Hilbert cone `K_c` intersected with RMS bounds `s_lo ≤ s_0(X_i) ≤ 1`. -/
def InPosCone {T d : ℕ} (c s_lo : ℝ) (X : Fin T → Euc d) : Prop :=
  (∀ i k, 0 < X i k) ∧
  (∀ i k₁ k₂, X i k₁ ≤ c * X i k₂) ∧
  (∀ i, s_lo ^ 2 * (d : ℝ) ≤ ‖X i‖ ^ 2 ∧ ‖X i‖ ^ 2 ≤ (d : ℝ))

/-- Euclidean token-wise max norm `max_i ‖X_i‖₂` (dimension-free for `RMSNorm_ε` projections). -/
noncomputable def tokMax2 {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun i => ‖X i‖)

lemma le_tokMax2 {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) (i : Fin T) :
    ‖X i‖ ≤ tokMax2 hT X :=
  Finset.le_sup' (f := fun j => ‖X j‖) (Finset.mem_univ i)

lemma tokMax2_nonneg {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) :
    0 ≤ tokMax2 hT X :=
  (norm_nonneg (X ⟨0, hT⟩)).trans (le_tokMax2 hT X ⟨0, hT⟩)

lemma tokMax2_le_iff {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) {M : ℝ} :
    tokMax2 hT X ≤ M ↔ ∀ i : Fin T, ‖X i‖ ≤ M :=
  by simp [tokMax2]

/-- One multi-token Post-Norm self-attention layer `X_i ↦ RMSNorm_ε(X_i + W tanh(P_B(X) X_i))`. -/
noncomputable def postNormAttnLayer {T d : ℕ} (ε : ℝ)
    (B W : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Euc d) (i : Fin T) : Euc d :=
  rmsNormEps ε (X i + matCLM W (tanhVec (attnAvg B X i)))

/-- Stacked `L`-layer Post-Norm self-attention network with per-layer `(B_ℓ, W_ℓ)`. -/
noncomputable def postNormAttnStack {T d : ℕ} (ε : ℝ)
    (B W : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → (Fin T → Euc d) → (Fin T → Euc d)
  | 0, X => X
  | ℓ + 1, X => postNormAttnLayer ε (B ℓ) (W ℓ) (postNormAttnStack ε B W ℓ X)

/-- Cone shrinkage ratio for componentwise `tanh` on `[s_lo / c, ∞)`. -/
noncomputable def cTanh (s_lo c : ℝ) : ℝ :=
  Real.tanh s_lo / Real.tanh (s_lo / c)

/-- One-step Hilbert-cone ratio map for exact `W = α I_d, ε = 0` Post-Norm layers. -/
noncomputable def stepCone (α s_lo c : ℝ) : ℝ :=
  let t := Real.tanh (s_lo / c) / c
  (c + α * t * cTanh s_lo c) / (1 + α * t)

lemma coord_le_norm {d : ℕ} (v : Euc d) (k : Fin d) : |v k| ≤ ‖v‖ := by
  have hsq : |v k| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq]
    refine Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k) |> fun h => ?_
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsr

lemma inPosCone_coord_bounds {T d : ℕ} {c s_lo : ℝ} {X : Fin T → Euc d}
    (hd : 0 < d) (hc : 1 ≤ c) (hs : 0 < s_lo) (hX : InPosCone c s_lo X) (i : Fin T) (k : Fin d) :
    s_lo / c ≤ X i k ∧ X i k ≤ c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc_pos : 0 < c := by linarith
  have hlo : s_lo / c ≤ X i k := by
    by_contra hlt
    push_neg at hlt
    have hck : ∀ r : Fin d, X i r < s_lo := fun r => by
      calc X i r ≤ c * X i k := hX.2.1 i r k
        _ < c * (s_lo / c) := mul_lt_mul_of_pos_left hlt hc_pos
        _ = s_lo := mul_div_cancel₀ s_lo hc_pos.ne'
    have hsum : ‖X i‖ ^ 2 < s_lo ^ 2 * (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      calc ∑ r : Fin d, ‖X i r‖ ^ 2
          < ∑ _r : Fin d, s_lo ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne fun r _ => by
              rw [Real.norm_eq_abs, abs_of_pos (hX.1 i r)]
              nlinarith [hX.1 i r, hck r]
        _ = s_lo ^ 2 * (d : ℝ) := by simp [mul_comm]
    linarith [(hX.2.2 i).1]
  have hhi : X i k ≤ c := by
    by_contra hgt
    push_neg at hgt
    have hck : ∀ r : Fin d, 1 < X i r := fun r => by
      have h1 : X i k ≤ c * X i r := hX.2.1 i k r
      nlinarith
    have hsum : (d : ℝ) < ‖X i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      calc (d : ℝ) = ∑ _r : Fin d, (1 : ℝ) := by simp
        _ < ∑ r : Fin d, ‖X i r‖ ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne fun r _ => by
              rw [Real.norm_eq_abs, abs_of_pos (hX.1 i r)]
              nlinarith [hck r]
    linarith [(hX.2.2 i).2]
  exact ⟨hlo, hhi⟩

/-! ### 2. Universal `tanh` Log-Derivative & Hilbert-Cone Ratio Calculus -/

lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

lemma sinh_div_self_strictMonoOn :
    StrictMonoOn (fun x : ℝ => Real.sinh x / x) (Set.Ioi 0) := by
  have haux : ∀ x : ℝ, 0 < x → Real.sinh x < x * Real.cosh x := fun x hx => by
    let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hg_d : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t => by
      have h1 : HasDerivAt (fun s => s * Real.cosh s)
          (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (Real.hasDerivAt_sinh t)
      convert h2 using 1; ring
    have hg_mono : StrictMonoOn g (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hg_d t).deriv]
          exact mul_pos ht (Real.sinh_pos_iff.mpr ht))
    have h0 : g 0 = 0 := by simp [g]
    have hlt := hg_mono (Set.left_mem_Ici) hx.le hx
    dsimp only [g] at hlt
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx.out.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hd : HasDerivAt (fun t : ℝ => Real.sinh t / t) _ x :=
      (Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne'
    rw [hd.deriv]
    apply div_pos _ (sq_pos_of_pos hx)
    have := haux x hx
    linarith

lemma tanh_sech2_div_tanh_eq {t : ℝ} (ht : t ≠ 0) :
    (Real.cosh t ^ 2)⁻¹ / Real.tanh t = 2 / Real.sinh (2 * t) := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hs : Real.sinh t ≠ 0 := mt Real.sinh_eq_zero.mp ht
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
  field_simp [hc, hs]

lemma tanh_div_self_strictAntiOn :
    StrictAntiOn (fun x : ℝ => Real.tanh x / x) (Set.Ioi 0) := by
  have haux : ∀ x : ℝ, 0 < x → 2 * x < Real.sinh (2 * x) := fun x hx => by
    let g : ℝ → ℝ := fun t => Real.sinh t - t
    have hg_d : ∀ t : ℝ, HasDerivAt g (Real.cosh t - 1) t := fun t =>
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    have hmono : StrictMonoOn g (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hg_d t).deriv]
          have hcosh : 1 < Real.cosh t := by
            have := Real.cosh_sq_sub_sinh_sq t
            have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
            nlinarith [Real.cosh_pos t]
          linarith)
    have hlt := hmono (Set.left_mem_Ici) (by linarith : (0 : ℝ) ≤ 2 * x) (by linarith)
    dsimp only [g] at hlt
    simp only [Real.sinh_zero, sub_self] at hlt
    linarith
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_tanh' x).div (hasDerivAt_id x) hx.out.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hd : HasDerivAt (fun t : ℝ => Real.tanh t / t) _ x :=
      (hasDerivAt_tanh' x).div (hasDerivAt_id x) hx.ne'
    rw [hd.deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hx)
    have hx0 : 0 < x := hx
    have hsh : 0 < Real.sinh (2 * x) := Real.sinh_pos_iff.mpr (by linarith)
    have ht_pos : 0 < Real.tanh x := tanh_pos_of_pos hx0
    have heq := tanh_sech2_div_tanh_eq hx0.ne'
    have hratio : (Real.cosh x ^ 2)⁻¹ / Real.tanh x < 1 / x := by
      rw [heq, div_lt_div_iff₀ hsh hx0]
      linarith [haux x hx0]
    have hmul : (Real.cosh x ^ 2)⁻¹ * x < Real.tanh x := by
      have h1 := (div_lt_div_iff₀ ht_pos hx0).mp hratio
      linarith
    linarith

lemma tanh_ratio_antitone {c u v : ℝ} (hc : 1 ≤ c) (hu : 0 < u) (huv : u ≤ v) :
    Real.tanh (c * v) / Real.tanh v ≤ Real.tanh (c * u) / Real.tanh u := by
  let φ : ℝ → ℝ := fun t => Real.tanh (c * t) / Real.tanh t
  have hφ_d : ∀ t : ℝ, 0 < t →
      HasDerivAt φ
        (((Real.cosh (c * t) ^ 2)⁻¹ * c * Real.tanh t -
          Real.tanh (c * t) * (Real.cosh t ^ 2)⁻¹) / Real.tanh t ^ 2) t := fun t ht => by
    have h1 : HasDerivAt (fun s => Real.tanh (c * s)) ((Real.cosh (c * t) ^ 2)⁻¹ * c) t := by
      have hc' := (hasDerivAt_tanh' (c * t)).comp t ((hasDerivAt_id t).const_mul c)
      convert hc' using 1; ring
    have h2 : HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := hasDerivAt_tanh' t
    have ht_ne : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
    exact h1.div h2 ht_ne
  have hanti : AntitoneOn φ (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hφ_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hφ_d t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        rw [(hφ_d t ht).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        have ht_pos : 0 < t := ht
        have hct : 0 < c * t := mul_pos (by linarith) ht_pos
        have htc : 0 < Real.tanh (c * t) := tanh_pos_of_pos hct
        have ht0 : 0 < Real.tanh t := tanh_pos_of_pos ht_pos
        have hs1 : 0 < Real.sinh (2 * t) := Real.sinh_pos_iff.mpr (by linarith)
        have hs2 : 0 < Real.sinh (2 * (c * t)) := Real.sinh_pos_iff.mpr (by linarith)
        have hmon : Real.sinh (2 * t) / (2 * t) ≤ Real.sinh (2 * (c * t)) / (2 * (c * t)) :=
          sinh_div_self_strictMonoOn.monotoneOn
            (Set.mem_Ioi.mpr (by linarith))
            (Set.mem_Ioi.mpr (by linarith))
            (by nlinarith)
        have hcmp : c * Real.sinh (2 * t) ≤ Real.sinh (2 * (c * t)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)] at hmon
          nlinarith
        have hrat : c * (2 / Real.sinh (2 * (c * t))) ≤ 2 / Real.sinh (2 * t) := by
          rw [mul_div_assoc', div_le_div_iff₀ hs2 hs1]
          linarith
        rw [← tanh_sech2_div_tanh_eq hct.ne', ← tanh_sech2_div_tanh_eq ht_pos.ne'] at hrat
        have h1 : c * (Real.cosh (c * t) ^ 2)⁻¹ / Real.tanh (c * t) ≤
            (Real.cosh t ^ 2)⁻¹ / Real.tanh t := by
          rwa [← mul_div_assoc] at hrat
        have h2 := (div_le_div_iff₀ htc ht0).mp h1
        linarith)
  exact hanti hu (hu.trans_le huv) huv

lemma tanh_cone_ratio_bound {d : ℕ} {c s_lo : ℝ} {y : Euc d}
    (hc : 1 ≤ c) (hs : 0 < s_lo)
    (hy_lo : ∀ k, s_lo / c ≤ y k)
    (hy_rat : ∀ k₁ k₂, y k₁ ≤ c * y k₂) (k₁ k₂ : Fin d) :
    Real.tanh (y k₁) ≤ cTanh s_lo c * Real.tanh (y k₂) := by
  have hc_pos : 0 < c := by linarith
  have hu_pos : 0 < s_lo / c := div_pos hs hc_pos
  have h2_pos : 0 < y k₂ := hu_pos.trans_le (hy_lo k₂)
  have ht2_pos : 0 < Real.tanh (y k₂) := tanh_pos_of_pos h2_pos
  have hmono_t : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
      rw [(hasDerivAt_tanh' t).deriv]; positivity
  have h1 : Real.tanh (y k₁) / Real.tanh (y k₂) ≤ Real.tanh (c * y k₂) / Real.tanh (y k₂) :=
    div_le_div_of_nonneg_right (hmono_t (hy_rat k₁ k₂)) ht2_pos.le
  have h2 := tanh_ratio_antitone hc hu_pos (hy_lo k₂)
  have h3 : Real.tanh (c * (s_lo / c)) / Real.tanh (s_lo / c) = cTanh s_lo c := by
    rw [mul_div_cancel₀ s_lo hc_pos.ne']; rfl
  have hle : Real.tanh (y k₁) / Real.tanh (y k₂) ≤ cTanh s_lo c := h1.trans (h2.trans_eq h3)
  exact (div_le_iff₀ ht2_pos).mp hle

lemma cTanh_ge_one_and_lt {s_lo c : ℝ} (hs : 0 < s_lo) (hc : 1 ≤ c) :
    1 ≤ cTanh s_lo c ∧ (1 < c → cTanh s_lo c < c) := by
  have hc_pos : 0 < c := by linarith
  have hmono_t : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
      rw [(hasDerivAt_tanh' t).deriv]; positivity
  have hd_pos : 0 < Real.tanh (s_lo / c) := tanh_pos_of_pos (div_pos hs hc_pos)
  constructor
  · unfold cTanh
    rw [one_le_div hd_pos]
    exact hmono_t (div_le_self hs.le hc)
  · intro hlt
    have hdiv_lt : s_lo / c < s_lo := div_lt_self hs hlt
    have hanti := tanh_div_self_strictAntiOn
      (Set.mem_Ioi.mpr (div_pos hs hc_pos)) (Set.mem_Ioi.mpr hs) hdiv_lt
    unfold cTanh
    rw [div_lt_iff₀ hd_pos]
    have hmul := mul_lt_mul_of_pos_right hanti hs
    field_simp [hs.ne', hc_pos.ne'] at hmul
    linarith

lemma tanh_a46_rational_bounds :
    (67 / 100 : ℝ) ≤ Real.tanh (33 / 40) ∧
    Real.tanh (99 / 100) ≤ (77 / 100 : ℝ) ∧
    (Real.cosh (33 / 40) ^ 2)⁻¹ ≤ (56 / 100 : ℝ) := by
  have h1 : (67 / 100 : ℝ) ≤ Real.tanh (33 / 40) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 33 / 20) 6
    have hexp_lo : (507 : ℝ) / 100 ≤ Real.exp (33 / 20) := by
      have : (∑ i ∈ Finset.range 6, (33 / 20 : ℝ) ^ i / i.factorial) ≥ 507 / 100 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have ht_eq : Real.tanh (33 / 40) = (Real.exp (33 / 20) - 1) / (Real.exp (33 / 20) + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hmul : Real.exp (33 / 40) * Real.exp (33 / 40) = Real.exp (33 / 20) := by
        rw [← Real.exp_add]; norm_num
      have hneg : Real.exp (-(33 / 40 : ℝ)) = (Real.exp (33 / 40))⁻¹ := Real.exp_neg _
      rw [hneg]
      have hp : 0 < Real.exp (33 / 40) := Real.exp_pos _
      field_simp [hp.ne']
      rw [show Real.exp (33 / 40) ^ 2 = Real.exp (33 / 20) by rw [sq, hmul]]; ring
    rw [ht_eq, le_div_iff₀ (by linarith [Real.exp_pos (33 / 20)])]
    linarith
  have h2 : Real.tanh (99 / 100) ≤ (77 / 100 : ℝ) := by
    have hmono_t : Monotone Real.tanh :=
      monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
        rw [(hasDerivAt_tanh' t).deriv]; positivity
    have hle1 : Real.tanh (99 / 100) ≤ Real.tanh 1 := hmono_t (by norm_num)
    have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2_lt : Real.exp 2 < 7.6 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have ht1 : Real.tanh 1 = (Real.exp 2 - 1) / (Real.exp 2 + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hmul : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg]
      have hp : 0 < Real.exp 1 := Real.exp_pos 1
      field_simp [hp.ne']
      rw [show Real.exp 1 ^ 2 = Real.exp 2 by rw [sq, hmul]]; ring
    have ht1_le : Real.tanh 1 ≤ 77 / 100 := by
      rw [ht1, div_le_iff₀ (by linarith [Real.exp_pos 2])]
      linarith
    exact hle1.trans ht1_le
  have h3 : (Real.cosh (33 / 40) ^ 2)⁻¹ ≤ (56 / 100 : ℝ) := by
    rw [sech_sq_eq_one_sub_tanh_sq]
    nlinarith [h1]
  exact ⟨h1, h2, h3⟩

/-! ### 3. Global Positive-Cone Rank Collapse (`ε = 0, W_ℓ = α I_d`, Unbounded `B_ℓ`) -/

lemma rmsNormZero_preserves_cone_and_norm {d : ℕ} (hd : 0 < d) {c : ℝ} {z : Euc d}
    (hz_pos : ∀ k, 0 < z k) (hz_rat : ∀ k₁ k₂, z k₁ ≤ c * z k₂) :
    (∀ k, 0 < rmsNormEps 0 z k) ∧
    (∀ k₁ k₂, rmsNormEps 0 z k₁ ≤ c * rmsNormEps 0 z k₂) ∧
    ‖rmsNormEps 0 z‖ ^ 2 = (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hzn_pos : 0 < ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun k _ => by
      rw [Real.norm_eq_abs, abs_of_pos (hz_pos k)]; exact sq_pos_of_pos (hz_pos k)) hne
  have hs_pos : 0 < Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ z z + (d : ℝ) * 0) := by
    rw [real_inner_self_eq_norm_sq, mul_zero, add_zero]
    exact div_pos (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_pos.mpr hzn_pos)
  have hcoord : ∀ k, rmsNormEps 0 z k =
      (Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ z z + (d : ℝ) * 0)) * z k := fun k => by
    simp [rmsNormEps]
  refine ⟨fun k => by rw [hcoord k]; exact mul_pos hs_pos (hz_pos k),
    fun k₁ k₂ => by
      rw [hcoord k₁, hcoord k₂]
      have := mul_le_mul_of_nonneg_left (hz_rat k₁ k₂) hs_pos.le
      linarith,
    ?_⟩
  unfold rmsNormEps
  rw [real_inner_self_eq_norm_sq, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt hd_pos.le,
    Real.sq_sqrt hzn_pos.le]
  have hnz : ‖z‖ ≠ 0 := fun h => by rw [h] at hzn_pos; norm_num at hzn_pos
  field_simp [hnz]

lemma attnAvg_coord {T d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Euc d)
    (i : Fin T) (k : Fin d) :
    attnAvg B X i k = ∑ j : Fin T, attnProb B X i j * X j k := by
  unfold attnAvg
  rw [← inner_stdBasis k, inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, inner_stdBasis]

lemma attnAvg_preserves_cone_and_lower {T d : ℕ} (hT : 0 < T) {c a : ℝ}
    (B : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Euc d)
    (hX_lo : ∀ j k, a ≤ X j k) (hX_rat : ∀ j k₁ k₂, X j k₁ ≤ c * X j k₂) :
    (∀ i k, a ≤ attnAvg B X i k) ∧
    (∀ i k₁ k₂, attnAvg B X i k₁ ≤ c * attnAvg B X i k₂) := by
  constructor
  · intro i k
    rw [attnAvg_coord]
    calc a = ∑ j : Fin T, attnProb B X i j * a := by
          rw [← Finset.sum_mul, attnProb_sum_one hT, one_mul]
      _ ≤ ∑ j : Fin T, attnProb B X i j * X j k :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hX_lo j k) (attnProb_pos hT B X i j).le
  · intro i k₁ k₂
    rw [attnAvg_coord, attnAvg_coord, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      have hp := (attnProb_pos hT B X i j).le
      have hr := hX_rat j k₁ k₂
      nlinarith

lemma stepCone_bounds {α c : ℝ} (hα : 0 < α) (hc : 1 ≤ c) :
    1 ≤ stepCone α 1 c ∧
    stepCone α 1 c ≤ c ∧
    (1 < c → stepCone α 1 c < c) := by
  have hc_pos : 0 < c := by linarith
  have ht_pos : 0 < Real.tanh (1 / c) / c :=
    div_pos (tanh_pos_of_pos (div_pos one_pos hc_pos)) hc_pos
  have hden_pos : 0 < 1 + α * (Real.tanh (1 / c) / c) := by positivity
  have ⟨hct_ge1, hct_lt⟩ := cTanh_ge_one_and_lt one_pos hc
  have hαt_pos : 0 < α * (Real.tanh (1 / c) / c) := mul_pos hα ht_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold stepCone
    rw [one_le_div hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hct_ge1 hαt_pos.le
    linarith
  · unfold stepCone
    rw [div_le_iff₀ hden_pos]
    have hct_le : cTanh 1 c ≤ c := by
      rcases eq_or_lt_of_le hc with rfl | hlt
      · simp [cTanh, div_self (tanh_pos_of_pos one_pos).ne']
      · exact (hct_lt hlt).le
    have h1 := mul_le_mul_of_nonneg_left hct_le hαt_pos.le
    linarith
  · intro hlt
    unfold stepCone
    rw [div_lt_iff₀ hden_pos]
    have h1 := mul_lt_mul_of_pos_left (hct_lt hlt) hαt_pos
    linarith

lemma postNorm_step_cone_W_eq_alpha_id {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {α c : ℝ}
    (hα : 0 < α) (hc : 1 ≤ c) (B : Matrix (Fin d) (Fin d) ℝ)
    {X : Fin T → Euc d} (hX : InPosCone c 1 X) :
    InPosCone (stepCone α 1 c) 1 (postNormAttnLayer 0 B (α • 1) X) := by
  have hc_pos : 0 < c := by linarith
  have hcb := fun i k => inPosCone_coord_bounds hd hc one_pos hX i k
  have ⟨hy_lo, hy_rat⟩ := attnAvg_preserves_cone_and_lower hT B X
    (fun j k => (hcb j k).1) hX.2.1
  have hmono_t : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
      rw [(hasDerivAt_tanh' t).deriv]; positivity
  have ht_pos : 0 < Real.tanh (1 / c) := tanh_pos_of_pos (div_pos one_pos hc_pos)
  have hz_pos : ∀ i k, 0 < (X i + matCLM (α • 1) (tanhVec (attnAvg B X i))) k := fun i k => by
    have hv : 0 < Real.tanh (attnAvg B X i k) :=
      ht_pos.trans_le (hmono_t (hy_lo i k))
    simp only [PiLp.add_apply, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    linarith [hX.1 i k, mul_pos hα hv]
  have hz_rat : ∀ i k₁ k₂,
      (X i + matCLM (α • 1) (tanhVec (attnAvg B X i))) k₁ ≤
        stepCone α 1 c * (X i + matCLM (α • 1) (tanhVec (attnAvg B X i))) k₂ := fun i k₁ k₂ => by
    simp only [PiLp.add_apply, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    set x1 := X i k₁; set x2 := X i k₂
    set v1 := Real.tanh (attnAvg B X i k₁); set v2 := Real.tanh (attnAvg B X i k₂)
    have hx2_pos : 0 < x2 := hX.1 i k₂
    have hx2_le : x2 ≤ c := (hcb i k₂).2
    have hv2_lo : Real.tanh (1 / c) ≤ v2 := hmono_t (hy_lo i k₂)
    have hv2_pos : 0 < v2 := ht_pos.trans_le hv2_lo
    have hv_rat : v1 ≤ cTanh 1 c * v2 :=
      tanh_cone_ratio_bound hc one_pos (hy_lo i) (hy_rat i) k₁ k₂
    have hx_rat : x1 ≤ c * x2 := hX.2.1 i k₁ k₂
    have ht_le : Real.tanh (1 / c) / c ≤ v2 / x2 := by
      rw [div_le_div_iff₀ hc_pos hx2_pos]
      nlinarith
    have hct_le : cTanh 1 c ≤ c := by
      rcases eq_or_lt_of_le hc with rfl | hlt
      · simp [cTanh, div_self (tanh_pos_of_pos one_pos).ne']
      · exact ((cTanh_ge_one_and_lt one_pos hc).2 hlt).le
    have hfrac : (c + α * (v2 / x2) * cTanh 1 c) / (1 + α * (v2 / x2)) ≤ stepCone α 1 c := by
      unfold stepCone
      have hd1 : 0 < 1 + α * (v2 / x2) := by positivity
      have hd2 : 0 < 1 + α * (Real.tanh (1 / c) / c) := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hct_le) (mul_nonneg hα.le (sub_nonneg.mpr ht_le))]
    have h1 : x1 + α * v1 ≤ ((c + α * (v2 / x2) * cTanh 1 c) / (1 + α * (v2 / x2))) * (x2 + α * v2) := by
      have hd1 : 0 < 1 + α * (v2 / x2) := by positivity
      have heq : (1 + α * (v2 / x2)) * x2 = x2 + α * v2 := by field_simp [hx2_pos.ne']
      rw [div_mul_eq_mul_div, le_div_iff₀ hd1]
      calc (x1 + α * v1) * (1 + α * (v2 / x2))
          ≤ (c * x2 + α * (cTanh 1 c * v2)) * (1 + α * (v2 / x2)) := by
            have := add_le_add hx_rat (mul_le_mul_of_nonneg_left hv_rat hα.le)
            nlinarith
        _ = (c + α * (v2 / x2) * cTanh 1 c) * ((1 + α * (v2 / x2)) * x2) := by
            field_simp [hx2_pos.ne']
        _ = (c + α * (v2 / x2) * cTanh 1 c) * (x2 + α * v2) := by rw [heq]
    exact h1.trans (mul_le_mul_of_nonneg_right hfrac (by positivity))
  have hnorm_all := fun i => rmsNormZero_preserves_cone_and_norm hd (hz_pos i) (hz_rat i)
  refine ⟨fun i k => (hnorm_all i).1 k,
    fun i k₁ k₂ => (hnorm_all i).2.1 k₁ k₂,
    fun i => by unfold postNormAttnLayer; rw [(hnorm_all i).2.2]; simp⟩

/-- **A46 Theorem 1 (Global `ε = 0` Post-Norm Positive-Cone Rank Collapse)**:
For ALL `d ≥ 1`, ALL `T ≥ 1`, ALL `α > 0`, **ANY** per-layer attention-logit matrices
`B : ℕ → Matrix (Fin d) (Fin d) ℝ` (completely unbounded!), and **ANY** strictly positive
initial sequence `X₀` (`∀ i k, 0 < X₀ i k`), every entry of every token converges to `1`
under `postNormAttnStack 0 B (fun _ => α • 1) ℓ X₀` as `ℓ → ∞`! -/
theorem postNorm_global_cone_collapse_of_W_eq_alpha_id {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {α : ℝ} (hα : 0 < α) (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X₀ : Fin T → Euc d) (hX₀ : ∀ i k, 0 < X₀ i k) :
    ∀ (i : Fin T) (k : Fin d),
      Tendsto (fun ℓ => postNormAttnStack 0 B (fun _ => α • 1) ℓ X₀ i k) atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  -- Initial finite cone ratio c₀ ≥ 1
  let pairNE : (Finset.univ : Finset (Fin T × Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, hT⟩, ⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.sup' pairNE (fun p => X₀ p.1 p.2.1 / X₀ p.1 p.2.2)
  have hc₀_ge1 : 1 ≤ c₀ := by
    have h := Finset.le_sup' (f := fun p : Fin T × Fin d × Fin d => X₀ p.1 p.2.1 / X₀ p.1 p.2.2)
      (Finset.mem_univ (⟨0, hT⟩, ⟨0, hd⟩, ⟨0, hd⟩))
    have h1 : X₀ ⟨0, hT⟩ ⟨0, hd⟩ / X₀ ⟨0, hT⟩ ⟨0, hd⟩ = 1 := div_self (hX₀ _ _).ne'
    linarith
  have hX₀_rat : ∀ i k₁ k₂, X₀ i k₁ ≤ c₀ * X₀ i k₂ := fun i k₁ k₂ => by
    have h := Finset.le_sup' (f := fun p : Fin T × Fin d × Fin d => X₀ p.1 p.2.1 / X₀ p.1 p.2.2)
      (Finset.mem_univ (i, k₁, k₂))
    exact (div_le_iff₀ (hX₀ i k₂)).mp h
  -- Layer 1 lands in InPosCone c₀ 1 (even without assuming unit RMS on X₀!)
  have hX1 : InPosCone c₀ 1 (postNormAttnStack 0 B (fun _ => α • 1) 1 X₀) := by
    have hmono_t : Monotone Real.tanh :=
      monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
        rw [(hasDerivAt_tanh' t).deriv]; positivity
    have hpos_min : 0 < Finset.univ.inf' ⟨(⟨0, hT⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
        (fun p : Fin T × Fin d => X₀ p.1 p.2) := by
      rw [Finset.lt_inf'_iff]; intro p _; exact hX₀ p.1 p.2
    let a0 := Finset.univ.inf' ⟨(⟨0, hT⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
      (fun p : Fin T × Fin d => X₀ p.1 p.2)
    have ⟨hy_lo, hy_rat⟩ := attnAvg_preserves_cone_and_lower hT (a := a0) (B 0) X₀
      (fun j k => Finset.inf'_le (f := fun p : Fin T × Fin d => X₀ p.1 p.2) (Finset.mem_univ (j, k)))
      hX₀_rat
    have hz_pos : ∀ i k, 0 < (X₀ i + matCLM (α • 1) (tanhVec (attnAvg (B 0) X₀ i))) k := fun i k => by
      have hv : 0 < Real.tanh (attnAvg (B 0) X₀ i k) :=
        tanh_pos_of_pos (hpos_min.trans_le (hy_lo i k))
      simp only [PiLp.add_apply, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
      linarith [hX₀ i k, mul_pos hα hv]
    have hz_rat : ∀ i k₁ k₂,
        (X₀ i + matCLM (α • 1) (tanhVec (attnAvg (B 0) X₀ i))) k₁ ≤
          c₀ * (X₀ i + matCLM (α • 1) (tanhVec (attnAvg (B 0) X₀ i))) k₂ := fun i k₁ k₂ => by
      simp only [PiLp.add_apply, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
      have hv_rat : Real.tanh (attnAvg (B 0) X₀ i k₁) ≤
          c₀ * Real.tanh (attnAvg (B 0) X₀ i k₂) := by
        have h1 := tanh_cone_ratio_bound hc₀_ge1 (mul_pos hpos_min (by linarith : 0 < c₀))
          (fun k => by rw [mul_div_cancel_right₀ _ (by linarith : c₀ ≠ 0)]; exact hy_lo i k)
          (hy_rat i) k₁ k₂
        have hct : cTanh (a0 * c₀) c₀ ≤ c₀ := by
          rcases eq_or_lt_of_le hc₀_ge1 with h | hlt
          · rw [← h]; unfold cTanh; rw [mul_one, div_one, div_self (tanh_pos_of_pos hpos_min).ne']
          · exact ((cTanh_ge_one_and_lt (mul_pos hpos_min (by linarith)) hc₀_ge1).2 hlt).le
        exact h1.trans (mul_le_mul_of_nonneg_right hct
          (tanh_pos_of_pos (hpos_min.trans_le (hy_lo i k₂))).le)
      nlinarith [hX₀_rat i k₁ k₂]
    have hnorm_all := fun i => rmsNormZero_preserves_cone_and_norm hd (hz_pos i) (hz_rat i)
    exact ⟨fun i k => (hnorm_all i).1 k, fun i k₁ k₂ => (hnorm_all i).2.1 k₁ k₂,
      fun i => by
        show 1 ^ 2 * (d : ℝ) ≤ ‖rmsNormEps 0 (X₀ i + matCLM (α • 1) (tanhVec (attnAvg (B 0) X₀ i)))‖ ^ 2 ∧
          ‖rmsNormEps 0 (X₀ i + matCLM (α • 1) (tanhVec (attnAvg (B 0) X₀ i)))‖ ^ 2 ≤ (d : ℝ)
        rw [(hnorm_all i).2.2]; simp⟩
  -- Recursive cone sequence cseq n
  let cseq : ℕ → ℝ := fun n => (stepCone α 1)^[n] c₀
  have hcseq_ge1 : ∀ n, 1 ≤ cseq n := fun n => by
    induction n with
    | zero => exact hc₀_ge1
    | succ n ih =>
      simp only [cseq, Function.iterate_succ_apply']
      exact (stepCone_bounds hα ih).1
  have hcseq_anti : Antitone cseq :=
    antitone_nat_of_succ_le fun n => by
      simp only [cseq, Function.iterate_succ_apply']
      exact (stepCone_bounds hα (hcseq_ge1 n)).2.1
  have hX_cone : ∀ n, InPosCone (cseq n) 1 (postNormAttnStack 0 B (fun _ => α • 1) (n + 1) X₀) := by
    intro n
    induction n with
    | zero => exact hX1
    | succ n ih =>
      simp only [cseq, Function.iterate_succ_apply', postNormAttnStack]
      exact postNorm_step_cone_W_eq_alpha_id hT hd hα (hcseq_ge1 n) (B (n + 1)) ih
  -- Limit c_* ≥ 1 must satisfy stepCone α 1 c_* = c_*, forcing c_* = 1
  have hbdd : BddBelow (Set.range cseq) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hcseq_ge1 n⟩
  have htend : Tendsto cseq atTop (𝓝 (⨅ n, cseq n)) := tendsto_atTop_ciInf hcseq_anti hbdd
  set cstar := ⨅ n, cseq n
  have hcstar_ge1 : 1 ≤ cstar := le_ciInf hcseq_ge1
  have hcont_step : ContinuousAt (stepCone α 1) cstar := by
    have hc_pos : 0 < cstar := by linarith
    have ht_ne : Real.tanh (1 / cstar) ≠ 0 :=
      (tanh_pos_of_pos (div_pos one_pos hc_pos)).ne'
    have hden_ne : 1 + α * (Real.tanh (1 / cstar) / cstar) ≠ 0 := by
      have : 0 < Real.tanh (1 / cstar) / cstar :=
        div_pos (tanh_pos_of_pos (div_pos one_pos hc_pos)) hc_pos
      linarith [mul_pos hα this]
    have htanh_c : Continuous Real.tanh :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tanh' t).continuousAt
    have hdiv_c : ContinuousAt (fun x => Real.tanh (1 / x)) cstar :=
      htanh_c.continuousAt.comp (continuousAt_const.div continuousAt_id hc_pos.ne')
    have ht_c : ContinuousAt (fun x => Real.tanh (1 / x) / x) cstar :=
      hdiv_c.div continuousAt_id hc_pos.ne'
    have hct_c : ContinuousAt (cTanh 1) cstar := continuousAt_const.div hdiv_c ht_ne
    exact (continuousAt_id.add ((continuousAt_const.mul ht_c).mul hct_c)).div
      (continuousAt_const.add (continuousAt_const.mul ht_c)) hden_ne
  have hfixed : stepCone α 1 cstar = cstar := by
    have h1 : Tendsto (fun n => cseq (n + 1)) atTop (𝓝 (stepCone α 1 cstar)) := by
      have : (fun n => cseq (n + 1)) = fun n => stepCone α 1 (cseq n) := by
        ext n; simp [cseq, Function.iterate_succ_apply']
      rw [this]
      exact hcont_step.tendsto.comp htend
    have h2 : Tendsto (fun n => cseq (n + 1)) atTop (𝓝 cstar) :=
      htend.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hcstar_eq1 : cstar = 1 := by
    by_contra hne
    have hgt : 1 < cstar := lt_of_le_of_ne hcstar_ge1 (Ne.symm hne)
    linarith [(stepCone_bounds hα hcstar_ge1).2.2 hgt]
  have htend1 : Tendsto cseq atTop (𝓝 1) := hcstar_eq1 ▸ htend
  have hinv1 : Tendsto (fun n => 1 / cseq n) atTop (𝓝 1) := by
    simpa [one_div] using htend1.inv₀ one_ne_zero
  intro i k
  have hshift : Tendsto (fun n => postNormAttnStack 0 B (fun _ => α • 1) (n + 1) X₀ i k) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hinv1 htend1
      (fun n => (inPosCone_coord_bounds hd (hcseq_ge1 n) one_pos (hX_cone n) i k).1)
      (fun n => (inPosCone_coord_bounds hd (hcseq_ge1 n) one_pos (hX_cone n) i k).2)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-! ### 4. General-`d`, Large-`α` Non-Uniform Learned-`(B, W)` Post-Norm Contraction -/

set_option maxHeartbeats 400000 in
lemma attnLogits_diff_le_tokMax2 {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {c_B : ℝ}
    (hc_B : 0 ≤ c_B) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ‖matCLM B‖ ≤ c_B / (d : ℝ))
    {X X' : Fin T → Euc d}
    (hX : ∀ i, ‖X i‖ ≤ Real.sqrt (d : ℝ))
    (hX' : ∀ i, ‖X' i‖ ≤ Real.sqrt (d : ℝ)) (i j : Fin T) :
    |attnLogits B X' i j - attnLogits B X i j| ≤
      2 * (c_B / Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsr_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hfac : (c_B / (d : ℝ)) * Real.sqrt (d : ℝ) = c_B / Real.sqrt (d : ℝ) := by
    rw [eq_div_iff hsr_pos.ne', mul_assoc, ← sq, Real.sq_sqrt hd_pos.le,
      div_mul_cancel₀ c_B hd_pos.ne']
  have hsub : attnLogits B X' i j - attnLogits B X i j =
      inner ℝ (X' i - X i) (matCLM B (X' j)) + inner ℝ (X i) (matCLM B (X' j - X j)) := by
    unfold attnLogits; rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have hΔ_nn : 0 ≤ tokMax2 hT (fun r => X' r - X r) := tokMax2_nonneg hT (fun r => X' r - X r)
  have hmb1 : ‖matCLM B (X' j)‖ ≤ c_B / Real.sqrt (d : ℝ) := by
    calc ‖matCLM B (X' j)‖ ≤ ‖matCLM B‖ * ‖X' j‖ := (matCLM B).le_opNorm (X' j)
      _ ≤ (c_B / (d : ℝ)) * Real.sqrt (d : ℝ) :=
          mul_le_mul hB (hX' j) (norm_nonneg _) (by positivity)
      _ = c_B / Real.sqrt (d : ℝ) := hfac
  have hmb2 : ‖matCLM B (X' j - X j)‖ ≤ (c_B / (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) :=
    ((matCLM B).le_opNorm (X' j - X j)).trans
      (mul_le_mul hB (le_tokMax2 hT (fun r => X' r - X r) j) (norm_nonneg _) (by positivity))
  have ht1 : |inner ℝ (X' i - X i) (matCLM B (X' j))| ≤
      (c_B / Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) := by
    calc |inner ℝ (X' i - X i) (matCLM B (X' j))|
        ≤ ‖X' i - X i‖ * ‖matCLM B (X' j)‖ := abs_real_inner_le_norm _ _
      _ ≤ tokMax2 hT (fun r => X' r - X r) * (c_B / Real.sqrt (d : ℝ)) :=
          mul_le_mul (le_tokMax2 hT (fun r => X' r - X r) i) hmb1 (norm_nonneg _) hΔ_nn
      _ = (c_B / Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) := mul_comm _ _
  have ht2 : |inner ℝ (X i) (matCLM B (X' j - X j))| ≤
      (c_B / Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) := by
    calc |inner ℝ (X i) (matCLM B (X' j - X j))|
        ≤ ‖X i‖ * ‖matCLM B (X' j - X j)‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (d : ℝ) * ((c_B / (d : ℝ)) * tokMax2 hT (fun r => X' r - X r)) :=
          mul_le_mul (hX i) hmb2 (norm_nonneg _) hsr_pos.le
      _ = ((c_B / (d : ℝ)) * Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) := by ring
      _ = (c_B / Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) := by rw [hfac]
  rw [hsub]
  exact (abs_add_le _ _).trans (by linarith)

set_option maxHeartbeats 400000 in
lemma norm_attnAvg_sub_le_tokMax2 {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {c_B : ℝ}
    (hc_B : 0 ≤ c_B) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ‖matCLM B‖ ≤ c_B / (d : ℝ))
    {X X' : Fin T → Euc d}
    (hX : ∀ i, ‖X i‖ ≤ Real.sqrt (d : ℝ))
    (hX' : ∀ i, ‖X' i‖ ≤ Real.sqrt (d : ℝ)) (i : Fin T) :
    ‖attnAvg B X' i - attnAvg B X i‖ ≤ (1 + 2 * c_B) * tokMax2 hT (fun r => X' r - X r) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsr_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hΔ_nn : 0 ≤ tokMax2 hT (fun r => X' r - X r) := tokMax2_nonneg hT (fun r => X' r - X r)
  have hsplit : attnAvg B X' i - attnAvg B X i =
      (∑ j : Fin T, (attnProb B X' i j - attnProb B X i j) • X' j) +
      (∑ j : Fin T, attnProb B X i j • (X' j - X j)) := by
    unfold attnAvg
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_smul, smul_sub]; abel
  have hl1 : ∑ j : Fin T, |attnProb B X' i j - attnProb B X i j| ≤
      2 * (c_B / Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r) :=
    smProb_l1_sub_le_sharp hT (attnLogits B X i) (attnLogits B X' i)
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hc_B hsr_pos.le)) hΔ_nn)
      (fun j => attnLogits_diff_le_tokMax2 hT hd hc_B B hB hX hX' i j)
  have hT1 : ‖∑ j : Fin T, (attnProb B X' i j - attnProb B X i j) • X' j‖ ≤
      2 * c_B * tokMax2 hT (fun r => X' r - X r) := by
    calc ‖∑ j : Fin T, (attnProb B X' i j - attnProb B X i j) • X' j‖
        ≤ ∑ j : Fin T, |attnProb B X' i j - attnProb B X i j| * ‖X' j‖ :=
          (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ => by
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin T, |attnProb B X' i j - attnProb B X i j| * Real.sqrt (d : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hX' j) (abs_nonneg _)
      _ = (∑ j : Fin T, |attnProb B X' i j - attnProb B X i j|) * Real.sqrt (d : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (c_B / Real.sqrt (d : ℝ)) * tokMax2 hT (fun r => X' r - X r)) *
            Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_right hl1 hsr_pos.le
      _ = 2 * c_B * tokMax2 hT (fun r => X' r - X r) := by
          field_simp [hsr_pos.ne']
  have hT2 : ‖∑ j : Fin T, attnProb B X i j • (X' j - X j)‖ ≤
      tokMax2 hT (fun r => X' r - X r) := by
    calc ‖∑ j : Fin T, attnProb B X i j • (X' j - X j)‖
        ≤ ∑ j : Fin T, attnProb B X i j * ‖X' j - X j‖ :=
          (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (attnProb_pos hT B X i j)]
      _ ≤ ∑ j : Fin T, attnProb B X i j * tokMax2 hT (fun r => X' r - X r) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (le_tokMax2 hT (fun r => X' r - X r) j) (attnProb_pos hT B X i j).le
      _ = tokMax2 hT (fun r => X' r - X r) := by
          rw [← Finset.sum_mul, attnProb_sum_one hT, one_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

lemma norm_tanhVec_sub_le_of_lower {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {u u' : Euc d} (hu : ∀ k, a ≤ u k) (hu' : ∀ k, a ≤ u' k) :
    ‖tanhVec u' - tanhVec u‖ ≤ (Real.cosh a ^ 2)⁻¹ * ‖u' - u‖ := by
  have hcoord : ∀ k, |Real.tanh (u' k) - Real.tanh (u k)| ≤
      (Real.cosh a ^ 2)⁻¹ * |u' k - u k| := fun k => by
    have hlo : a ≤ min (u k) (u' k) := le_min (hu k) (hu' k)
    have hconv : Convex ℝ (Set.Ici a) := convex_Ici a
    have hbound : ∀ t ∈ Set.Ici a, ‖(Real.cosh t ^ 2)⁻¹‖ ≤ (Real.cosh a ^ 2)⁻¹ := fun t ht => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hc_le : Real.cosh a ≤ Real.cosh t := by
        have hmono : MonotoneOn Real.cosh (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            Real.continuous_cosh.continuousOn
            Real.differentiable_cosh.differentiableOn
            (fun s hs => by
              rw [Real.deriv_cosh]
              rw [interior_Ici] at hs
              exact (Real.sinh_pos_iff.mpr hs).le)
        exact hmono ha (ha.trans ht) ht
      exact inv_anti₀ (sq_pos_of_pos (Real.cosh_pos a))
        (by nlinarith [Real.cosh_pos a, Real.cosh_pos t])
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.tanh) (f' := fun t => (Real.cosh t ^ 2)⁻¹)
      (fun t _ => (hasDerivAt_tanh' t).hasDerivWithinAt)
      hbound (hu k) (hu' k)
    simpa only [Real.norm_eq_abs] using this
  have hsq : ‖tanhVec u' - tanhVec u‖ ^ 2 ≤ ((Real.cosh a ^ 2)⁻¹ * ‖u' - u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [PiLp.sub_apply, tanhVec, Real.norm_eq_abs]
    have hc := hcoord k
    nlinarith [abs_nonneg (Real.tanh (u' k) - Real.tanh (u k)),
      abs_nonneg (u' k - u k),
      inv_nonneg.mpr (sq_nonneg (Real.cosh a))]
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr

/-- **A46 Theorem 2 (Arbitrary-`d`, Unbounded-`B` Hilbert-Cone Invariance)**:
For ALL `d ≥ 1`, `T ≥ 1`, `0 ≤ ε ≤ 1/4`, `α ≥ 20`, **ANY** `B : Matrix (Fin d) (Fin d) ℝ`
(no bound on `‖B‖`!), and ANY `W` with row-`ℓ₁` deviation `∀ k, ∑ r, |(W - α • 1) k r| ≤ α / 100`,
the Post-Norm layer leaves `InPosCone (6 / 5) (99 / 100)` strictly invariant, with uniform
pre-norm lower bound `z_{ik} ≥ 14`. -/
theorem postNorm_cone_invariance_general_d {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : Matrix (Fin d) (Fin d) ℝ)
    (hW_row : ∀ k : Fin d, ∑ r : Fin d, |(W - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    {X : Fin T → Euc d} (hX : InPosCone (6 / 5) (99 / 100) X) :
    (∀ i k, (14 : ℝ) ≤ (X i + matCLM W (tanhVec (attnAvg B X i))) k) ∧
    InPosCone (6 / 5) (99 / 100) (postNormAttnLayer ε B W X) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htb := tanh_a46_rational_bounds
  have hcb := fun i k => inPosCone_coord_bounds hd (by norm_num : (1 : ℝ) ≤ 6 / 5)
    (by norm_num : (0 : ℝ) < 99 / 100) hX i k
  have ⟨hy_lo, hy_rat⟩ := attnAvg_preserves_cone_and_lower hT (a := (33 / 40 : ℝ)) B X
    (fun j k => by
      have := (hcb j k).1
      norm_num at this; exact this)
    hX.2.1
  have hmono_t : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
      rw [(hasDerivAt_tanh' t).deriv]; positivity
  -- ct_hi = 77 / 67 bounds cTanh (99/100) (6/5)
  have hct_hi : cTanh (99 / 100) (6 / 5) ≤ 77 / 67 := by
    unfold cTanh
    rw [show (99 / 100 : ℝ) / (6 / 5) = 33 / 40 by norm_num]
    rw [div_le_div_iff₀ (tanh_pos_of_pos (by norm_num)) (by norm_num)]
    nlinarith [htb.1, htb.2.1]
  have hv_lo : ∀ i k, (67 / 100 : ℝ) ≤ Real.tanh (attnAvg B X i k) := fun i k =>
    htb.1.trans (hmono_t (hy_lo i k))
  have hv_rat : ∀ i k₁ k₂,
      Real.tanh (attnAvg B X i k₁) ≤ (77 / 67 : ℝ) * Real.tanh (attnAvg B X i k₂) := fun i k₁ k₂ => by
    have h1 := tanh_cone_ratio_bound (by norm_num : (1 : ℝ) ≤ 6 / 5)
      (by norm_num : (0 : ℝ) < 99 / 100)
      (fun k => by rw [show (99 / 100 : ℝ) / (6 / 5) = 33 / 40 by norm_num]; exact hy_lo i k)
      (hy_rat i) k₁ k₂
    have hv2_pos : 0 < Real.tanh (attnAvg B X i k₂) := (by norm_num : (0 : ℝ) < 67 / 100).trans_le (hv_lo i k₂)
    exact h1.trans (mul_le_mul_of_nonneg_right hct_hi hv2_pos.le)
  -- Bounds on W (tanh(attnAvg B X i))
  set ΔW := W - α • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hΔW_k : ∀ i k, |matCLM ΔW (tanhVec (attnAvg B X i)) k| ≤
      (α / 100) * (77 / 67) * Real.tanh (attnAvg B X i k) := fun i k => by
    rw [matCLM_apply]
    calc |∑ r : Fin d, ΔW k r * Real.tanh (attnAvg B X i r)|
        ≤ ∑ r : Fin d, |ΔW k r * Real.tanh (attnAvg B X i r)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin d, |ΔW k r| * Real.tanh (attnAvg B X i r) :=
          Finset.sum_congr rfl fun r _ => by
            rw [abs_mul, abs_of_pos ((by norm_num : (0 : ℝ) < 67 / 100).trans_le (hv_lo i r))]
      _ ≤ ∑ r : Fin d, |ΔW k r| * ((77 / 67 : ℝ) * Real.tanh (attnAvg B X i k)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hv_rat i r k) (abs_nonneg _)
      _ = (∑ r : Fin d, |ΔW k r|) * ((77 / 67 : ℝ) * Real.tanh (attnAvg B X i k)) := by
          rw [← Finset.sum_mul]
      _ ≤ (α / 100) * ((77 / 67 : ℝ) * Real.tanh (attnAvg B X i k)) :=
          mul_le_mul_of_nonneg_right (hW_row k)
            (mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) < 67 / 100).trans_le (hv_lo i k)).le)
      _ = (α / 100) * (77 / 67) * Real.tanh (attnAvg B X i k) := by ring
  have hW_eq : W = α • (1 : Matrix (Fin d) (Fin d) ℝ) + ΔW := by ext r s; simp [ΔW]
  have hz_coord_lo : ∀ i k,
      α * (1 - (77 / 6700 : ℝ)) * Real.tanh (attnAvg B X i k) + X i k ≤
        (X i + matCLM W (tanhVec (attnAvg B X i))) k := fun i k => by
    rw [hW_eq, matCLM_add, matCLM_smul, matCLM_one]
    simp only [PiLp.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    have h1 := (abs_le.mp (hΔW_k i k)).1
    simp only [ΔW, tanhVec] at h1
    have h2 : α * (1 - 77 / 6700) * Real.tanh (attnAvg B X i k) =
        α * Real.tanh (attnAvg B X i k) - (α / 100) * (77 / 67) * Real.tanh (attnAvg B X i k) := by ring
    linarith
  have hz_coord_hi : ∀ i k,
      (X i + matCLM W (tanhVec (attnAvg B X i))) k ≤
        α * (1 + (77 / 6700 : ℝ)) * Real.tanh (attnAvg B X i k) + X i k := fun i k => by
    rw [hW_eq, matCLM_add, matCLM_smul, matCLM_one]
    simp only [PiLp.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    have h1 := (abs_le.mp (hΔW_k i k)).2
    simp only [ΔW, tanhVec] at h1
    have h2 : α * (1 + 77 / 6700) * Real.tanh (attnAvg B X i k) =
        α * Real.tanh (attnAvg B X i k) + (α / 100) * (77 / 67) * Real.tanh (attnAvg B X i k) := by ring
    linarith
  have hz14 : ∀ i k, (14 : ℝ) ≤ (X i + matCLM W (tanhVec (attnAvg B X i))) k := fun i k => by
    have h1 := hz_coord_lo i k
    have hv := hv_lo i k
    have hx := (hcb i k).1
    norm_num at hx
    nlinarith
  have hz_rat : ∀ i k₁ k₂,
      (X i + matCLM W (tanhVec (attnAvg B X i))) k₁ ≤
        (6 / 5 : ℝ) * (X i + matCLM W (tanhVec (attnAvg B X i))) k₂ := fun i k₁ k₂ => by
    have hhi1 := hz_coord_hi i k₁
    have hlo2 := hz_coord_lo i k₂
    have hvr := hv_rat i k₁ k₂
    have hxr := hX.2.1 i k₁ k₂
    have hv2_nn : 0 ≤ Real.tanh (attnAvg B X i k₂) :=
      (by norm_num : (0 : ℝ) ≤ 67 / 100).trans (hv_lo i k₂)
    nlinarith
  refine ⟨hz14, ?_, ?_, ?_⟩
  · intro i k
    have hzn : 0 < ‖X i + matCLM W (tanhVec (attnAvg B X i))‖ ^ 2 + (d : ℝ) * ε := by
      have hsq : (14 : ℝ) ^ 2 * (d : ℝ) ≤ ‖X i + matCLM W (tanhVec (attnAvg B X i))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc (14 : ℝ) ^ 2 * (d : ℝ) = ∑ _r : Fin d, (14 : ℝ) ^ 2 := by simp [mul_comm]
          _ ≤ ∑ r : Fin d, ‖(X i + matCLM W (tanhVec (attnAvg B X i))) r‖ ^ 2 :=
              Finset.sum_le_sum fun r _ => by
                rw [Real.norm_eq_abs, abs_of_pos (by linarith [hz14 i r])]
                nlinarith [hz14 i r]
      nlinarith
    simp only [postNormAttnLayer, rmsNormEps, real_inner_self_eq_norm_sq,
      PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_pos.mpr hzn))
      (by linarith [hz14 i k])
  · intro i k₁ k₂
    have hzn : 0 < ‖X i + matCLM W (tanhVec (attnAvg B X i))‖ ^ 2 + (d : ℝ) * ε := by
      have hsq : (14 : ℝ) ^ 2 * (d : ℝ) ≤ ‖X i + matCLM W (tanhVec (attnAvg B X i))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc (14 : ℝ) ^ 2 * (d : ℝ) = ∑ _r : Fin d, (14 : ℝ) ^ 2 := by simp [mul_comm]
          _ ≤ ∑ r : Fin d, ‖(X i + matCLM W (tanhVec (attnAvg B X i))) r‖ ^ 2 :=
              Finset.sum_le_sum fun r _ => by
                rw [Real.norm_eq_abs, abs_of_pos (by linarith [hz14 i r])]
                nlinarith [hz14 i r]
      nlinarith
    simp only [postNormAttnLayer, rmsNormEps, real_inner_self_eq_norm_sq,
      PiLp.smul_apply, smul_eq_mul]
    have hs_nn : 0 ≤ Real.sqrt (d : ℝ) /
        Real.sqrt (‖X i + matCLM W (tanhVec (attnAvg B X i))‖ ^ 2 + (d : ℝ) * ε) := by positivity
    have := mul_le_mul_of_nonneg_left (hz_rat i k₁ k₂) hs_nn
    linarith
  · intro i
    set z := X i + matCLM W (tanhVec (attnAvg B X i))
    have hsq14 : (14 : ℝ) ^ 2 * (d : ℝ) ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (14 : ℝ) ^ 2 * (d : ℝ) = ∑ _r : Fin d, (14 : ℝ) ^ 2 := by simp [mul_comm]
        _ ≤ ∑ r : Fin d, ‖z r‖ ^ 2 :=
            Finset.sum_le_sum fun r _ => by
              rw [Real.norm_eq_abs, abs_of_pos (by linarith [hz14 i r])]
              nlinarith [hz14 i r]
    have hzn_pos : 0 < ‖z‖ ^ 2 + (d : ℝ) * ε := by nlinarith
    have heq : ‖postNormAttnLayer ε B W X i‖ ^ 2 =
        ((d : ℝ) * ‖z‖ ^ 2) / (‖z‖ ^ 2 + (d : ℝ) * ε) := by
      unfold postNormAttnLayer rmsNormEps
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt hd_pos.le,
        Real.sq_sqrt hzn_pos.le]
      ring
    rw [heq]
    constructor
    · rw [le_div_iff₀ hzn_pos]
      nlinarith [hsq14, mul_le_mul_of_nonneg_left hε1 hd_pos.le]
    · rw [div_le_iff₀ hzn_pos]
      nlinarith [mul_nonneg hd_pos.le hε0]

/-- **A46 Theorem 3 (Arbitrary-`d`, Arbitrary-`T`, Arbitrary-`α ≥ 20` Non-Uniform Learned-`B`
Post-Norm Self-Attention Contraction)**:
For ALL `d ≥ 1`, ALL `T ≥ 1`, ALL `0 < ε ≤ 1/4`, ALL `α ≥ 20`, ALL non-uniform `B` with
`‖matCLM B‖ ≤ 1 / (500 d)`, and ALL `W` with row-`ℓ₁` and operator deviation `≤ α / 100`
from `α I_d`:
1. `postNormAttnLayer ε B W` leaves `InPosCone (6 / 5) (99 / 100)` invariant;
2. Every pair `X, X' ∈ InPosCone (6 / 5) (99 / 100)` contracts in the dimension-free
   Euclidean norm `tokMax2` with universal factor **`≤ 9 / 10 < 1`**, completely independent
   of `d`, `T`, `L`, `α`, and `ε`! -/
theorem postNorm_attn_learnedB_contraction_general_d {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : Matrix (Fin d) (Fin d) ℝ)
    (hB : ‖matCLM B‖ ≤ 1 / (500 * (d : ℝ)))
    (hW_row : ∀ k : Fin d, ∑ r : Fin d, |(W - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    (hW_op : ‖matCLM (W - α • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ α / 100) :
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X →
      InPosCone (6 / 5) (99 / 100) (postNormAttnLayer ε B W X)) ∧
    (∀ X X' : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → InPosCone (6 / 5) (99 / 100) X' →
      tokMax2 hT (fun i => postNormAttnLayer ε B W X' i - postNormAttnLayer ε B W X i) ≤
        (9 / 10 : ℝ) * tokMax2 hT (fun i => X' i - X i)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hinv : ∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → _ :=
    fun X hX => postNorm_cone_invariance_general_d hT hd hε0.le hε1 hα B W hW_row hX
  refine ⟨fun X hX => (hinv X hX).2, fun X X' hX hX' => ?_⟩
  rw [tokMax2_le_iff]
  intro i
  set z := X i + matCLM W (tanhVec (attnAvg B X i))
  set z' := X' i + matCLM W (tanhVec (attnAvg B X' i))
  have hz_lo : ∀ k, (14 : ℝ) ≤ z k := (hinv X hX).1 i
  have hz'_lo : ∀ k, (14 : ℝ) ≤ z' k := (hinv X' hX').1 i
  -- Exact lower bound on z_k scaling linearly with α!
  have htb := tanh_a46_rational_bounds
  have hmono_t : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
      rw [(hasDerivAt_tanh' t).deriv]; positivity
  have hc_lin : ∀ (Y : Fin T → Euc d), InPosCone (6 / 5) (99 / 100) Y →
      ∀ k, (33 / 40 : ℝ) + α * (66 / 100 : ℝ) ≤
        (Y i + matCLM W (tanhVec (attnAvg B Y i))) k := fun Y hY k => by
    have hcb := fun r s => inPosCone_coord_bounds hd (by norm_num : (1 : ℝ) ≤ 6 / 5)
      (by norm_num : (0 : ℝ) < 99 / 100) hY r s
    have ⟨hy_lo, hy_rat⟩ := attnAvg_preserves_cone_and_lower hT (a := (33 / 40 : ℝ)) B Y
      (fun r s => by have := (hcb r s).1; norm_num at this; exact this) hY.2.1
    have hct_hi : cTanh (99 / 100) (6 / 5) ≤ 77 / 67 := by
      unfold cTanh
      rw [show (99 / 100 : ℝ) / (6 / 5) = 33 / 40 by norm_num]
      rw [div_le_div_iff₀ (tanh_pos_of_pos (by norm_num)) (by norm_num)]
      nlinarith [htb.1, htb.2.1]
    have hv_lo : ∀ r, (67 / 100 : ℝ) ≤ Real.tanh (attnAvg B Y i r) := fun r =>
      htb.1.trans (hmono_t (hy_lo i r))
    have hv_rat : ∀ r s, Real.tanh (attnAvg B Y i r) ≤ (77 / 67 : ℝ) * Real.tanh (attnAvg B Y i s) :=
      fun r s => by
        have h1 := tanh_cone_ratio_bound (by norm_num : (1 : ℝ) ≤ 6 / 5)
          (by norm_num : (0 : ℝ) < 99 / 100)
          (fun t => by rw [show (99 / 100 : ℝ) / (6 / 5) = 33 / 40 by norm_num]; exact hy_lo i t)
          (hy_rat i) r s
        exact h1.trans (mul_le_mul_of_nonneg_right hct_hi
          ((by norm_num : (0 : ℝ) < 67 / 100).trans_le (hv_lo s)).le)
    set ΔW := W - α • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hΔk : |matCLM ΔW (tanhVec (attnAvg B Y i)) k| ≤
        (α / 100) * (77 / 67) * Real.tanh (attnAvg B Y i k) := by
      rw [matCLM_apply]
      calc |∑ r : Fin d, ΔW k r * Real.tanh (attnAvg B Y i r)|
          ≤ ∑ r : Fin d, |ΔW k r| * Real.tanh (attnAvg B Y i r) :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun r _ => by
              rw [abs_mul, abs_of_pos ((by norm_num : (0 : ℝ) < 67 / 100).trans_le (hv_lo r))]
        _ ≤ ∑ r : Fin d, |ΔW k r| * ((77 / 67 : ℝ) * Real.tanh (attnAvg B Y i k)) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hv_rat r k) (abs_nonneg _)
        _ = (∑ r : Fin d, |ΔW k r|) * ((77 / 67 : ℝ) * Real.tanh (attnAvg B Y i k)) := by
            rw [← Finset.sum_mul]
        _ ≤ (α / 100) * (77 / 67) * Real.tanh (attnAvg B Y i k) := by
            have := mul_le_mul_of_nonneg_right (hW_row k)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 77 / 67) ((by norm_num : (0 : ℝ) < 67 / 100).trans_le (hv_lo k)).le)
            linarith
    have hWeq : W = α • (1 : Matrix (Fin d) (Fin d) ℝ) + ΔW := by ext r s; simp [ΔW]
    rw [hWeq, matCLM_add, matCLM_smul, matCLM_one]
    simp only [PiLp.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    have h1 := (abs_le.mp hΔk).1
    simp only [ΔW, tanhVec] at h1
    have hx := (hcb i k).1; norm_num at hx
    nlinarith [hv_lo k]
  -- Mean value theorem on convex positive box S = {w : ∀ k, c₀ ≤ w k}
  let c₀ : ℝ := 33 / 40 + α * (66 / 100)
  have hc₀_pos : 0 < c₀ := by positivity
  let S : Set (Euc d) := {w | ∀ k : Fin d, c₀ ≤ w k}
  have hS_conv : Convex ℝ S := fun w₁ hw₁ w₂ hw₂ a b ha hb hab k => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hw₁ k, hw₂ k]
  have hS_bound : ∀ w ∈ S, ‖rmsNormEpsDerivCLM ε w‖ ≤ 1 / c₀ := fun w hw => by
    have hsq : c₀ ^ 2 * (d : ℝ) ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc c₀ ^ 2 * (d : ℝ) = ∑ _r : Fin d, c₀ ^ 2 := by simp [mul_comm]
        _ ≤ ∑ r : Fin d, ‖w r‖ ^ 2 :=
            Finset.sum_le_sum fun r _ => by
              rw [Real.norm_eq_abs, abs_of_pos (hc₀_pos.trans_le (hw r))]
              nlinarith [hw r]
    refine (rmsNormEpsDerivCLM_opNorm_le_div hd hε0 hc₀_pos.le hsq).trans ?_
    exact one_div_le_one_div_of_le hc₀_pos (by
      have := Real.sqrt_le_sqrt (show c₀ ^ 2 ≤ c₀ ^ 2 + ε by linarith)
      rwa [Real.sqrt_sq hc₀_pos.le] at this)
  have hrn_lip : ‖rmsNormEps ε z' - rmsNormEps ε z‖ ≤ (1 / c₀) * ‖z' - z‖ :=
    hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ => (hasFDerivAt_rmsNormEps hd hε0 w).hasFDerivWithinAt)
      hS_bound (hc_lin X hX) (hc_lin X' hX')
  have _ := hz_lo; have _ := hz'_lo
  -- Bound ‖z' - z‖
  have hX_norm : ∀ r, ‖X r‖ ≤ Real.sqrt (d : ℝ) := fun r => by
    have := Real.sqrt_le_sqrt (hX.2.2 r).2; rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hX'_norm : ∀ r, ‖X' r‖ ≤ Real.sqrt (d : ℝ) := fun r => by
    have := Real.sqrt_le_sqrt (hX'.2.2 r).2; rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hy_lip : ‖attnAvg B X' i - attnAvg B X i‖ ≤
      (1 + 2 * (1 / 500 : ℝ)) * tokMax2 hT (fun r => X' r - X r) :=
    norm_attnAvg_sub_le_tokMax2 hT hd (by norm_num) B
      (by convert hB using 1; ring) hX_norm hX'_norm i
  have htv_lip : ‖tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i)‖ ≤
      (56 / 100 : ℝ) * ‖attnAvg B X' i - attnAvg B X i‖ := by
    have hloX : ∀ k, (33 / 40 : ℝ) ≤ attnAvg B X i k :=
      (attnAvg_preserves_cone_and_lower hT B X (fun r s => by
        have := (inPosCone_coord_bounds hd (by norm_num : (1 : ℝ) ≤ 6 / 5)
          (by norm_num : (0 : ℝ) < 99 / 100) hX r s).1
        norm_num at this; exact this) hX.2.1).1 i
    have hloX' : ∀ k, (33 / 40 : ℝ) ≤ attnAvg B X' i k :=
      (attnAvg_preserves_cone_and_lower hT B X' (fun r s => by
        have := (inPosCone_coord_bounds hd (by norm_num : (1 : ℝ) ≤ 6 / 5)
          (by norm_num : (0 : ℝ) < 99 / 100) hX' r s).1
        norm_num at this; exact this) hX'.2.1).1 i
    exact (norm_tanhVec_sub_le_of_lower (by norm_num) hloX hloX').trans
      (mul_le_mul_of_nonneg_right htb.2.2 (norm_nonneg _))
  have hW_op_le : ‖matCLM W‖ ≤ α * (101 / 100) := by
    have hWeq : W = α • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (W - α • (1 : Matrix (Fin d) (Fin d) ℝ)) := by ext r s; simp
    rw [hWeq, matCLM_add, matCLM_smul, matCLM_one]
    have h1 : ‖α • ContinuousLinearMap.id ℝ (Euc d)‖ ≤ α := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euc d)]
    linarith [norm_add_le (α • ContinuousLinearMap.id ℝ (Euc d))
      (matCLM (W - α • (1 : Matrix (Fin d) (Fin d) ℝ)))]
  have hz_diff : ‖z' - z‖ ≤
      (1 + α * (101 / 100) * (56 / 100) * (1 + 2 * (1 / 500 : ℝ))) *
        tokMax2 hT (fun r => X' r - X r) := by
    have heq : z' - z = (X' i - X i) +
        matCLM W (tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i)) := by
      dsimp only [z, z']; rw [map_sub]; abel
    rw [heq]
    have hW_t : ‖matCLM W (tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i))‖ ≤
        α * (101 / 100) * (56 / 100) * (1 + 2 * (1 / 500 : ℝ)) *
          tokMax2 hT (fun r => X' r - X r) := by
      calc ‖matCLM W (tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i))‖
          ≤ ‖matCLM W‖ * ‖tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (α * (101 / 100)) * ((56 / 100) * ((1 + 2 * (1 / 500 : ℝ)) *
              tokMax2 hT (fun r => X' r - X r))) :=
            mul_le_mul hW_op_le (htv_lip.trans (mul_le_mul_of_nonneg_left hy_lip (by norm_num)))
              (norm_nonneg _) (by positivity)
        _ = α * (101 / 100) * (56 / 100) * (1 + 2 * (1 / 500 : ℝ)) *
              tokMax2 hT (fun r => X' r - X r) := by ring
    linarith [norm_add_le (X' i - X i)
      (matCLM W (tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i))),
      le_tokMax2 hT (fun r => X' r - X r) i]
  have hcoef : (1 / c₀) * (1 + α * (101 / 100) * (56 / 100) * (1 + 2 * (1 / 500 : ℝ))) ≤ 9 / 10 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hc₀_pos (by norm_num : (0 : ℝ) < 10)]
    dsimp only [c₀]
    linarith
  calc ‖postNormAttnLayer ε B W X' i - postNormAttnLayer ε B W X i‖
      = ‖rmsNormEps ε z' - rmsNormEps ε z‖ := rfl
    _ ≤ (1 / c₀) * ‖z' - z‖ := hrn_lip
    _ ≤ (1 / c₀) * ((1 + α * (101 / 100) * (56 / 100) * (1 + 2 * (1 / 500 : ℝ))) *
          tokMax2 hT (fun r => X' r - X r)) :=
        mul_le_mul_of_nonneg_left hz_diff (by positivity)
    _ = ((1 / c₀) * (1 + α * (101 / 100) * (56 / 100) * (1 + 2 * (1 / 500 : ℝ)))) *
          tokMax2 hT (fun r => X' r - X r) := by ring
    _ ≤ (9 / 10 : ℝ) * tokMax2 hT (fun r => X' r - X r) :=
        mul_le_mul_of_nonneg_right hcoef (tokMax2_nonneg hT _)

/-- **A46 Theorem 4 (Depth-`L` Exponential Sensitivity Vanishing & Token Rank Collapse)**:
Stacking `L` arbitrary non-uniform Post-Norm layers satisfying the `A46` ball hypotheses
preserves `InPosCone (6 / 5) (99 / 100)` and simultaneously gives:
1. Exponential input-sensitivity collapse `tokMax2 (net_L X' - net_L X) ≤ (9/10)^L tokMax2 (X' - X)`;
2. Exponential pairwise **token rank collapse** across all `i, j ∈ Fin T`! -/
theorem postNorm_depth_L_token_collapse_and_sensitivity {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, ‖matCLM (B ℓ)‖ ≤ 1 / (500 * (d : ℝ)))
    (hW_row : ∀ ℓ (k : Fin d),
      ∑ r : Fin d, |(W ℓ - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    (hW_op : ∀ ℓ, ‖matCLM (W ℓ - α • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ α / 100)
    (L : ℕ) :
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X →
      InPosCone (6 / 5) (99 / 100) (postNormAttnStack ε B W L X)) ∧
    (∀ X X' : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → InPosCone (6 / 5) (99 / 100) X' →
      tokMax2 hT (fun i => postNormAttnStack ε B W L X' i - postNormAttnStack ε B W L X i) ≤
        (9 / 10 : ℝ) ^ L * tokMax2 hT (fun i => X' i - X i)) ∧
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → ∀ i j : Fin T,
      ‖postNormAttnStack ε B W L X i - postNormAttnStack ε B W L X j‖ ≤
        2 * (9 / 10 : ℝ) ^ L * tokMax2 hT (fun r => X r - X ⟨0, hT⟩)) := by
  have hstep := fun ℓ => postNorm_attn_learnedB_contraction_general_d hT hd hε0 hε1 hα
    (B ℓ) (W ℓ) (hB ℓ) (hW_row ℓ) (hW_op ℓ)
  have hinv_L : ∀ (ℓ : ℕ) (X : Fin T → Euc d), InPosCone (6 / 5) (99 / 100) X →
      InPosCone (6 / 5) (99 / 100) (postNormAttnStack ε B W ℓ X) := by
    intro ℓ; induction ℓ with
    | zero => intro X hX; exact hX
    | succ ℓ ih => intro X hX; exact (hstep ℓ).1 _ (ih X hX)
  have hcont_L : ∀ (ℓ : ℕ) (X X' : Fin T → Euc d), InPosCone (6 / 5) (99 / 100) X → InPosCone (6 / 5) (99 / 100) X' →
      tokMax2 hT (fun i => postNormAttnStack ε B W ℓ X' i - postNormAttnStack ε B W ℓ X i) ≤
        (9 / 10 : ℝ) ^ ℓ * tokMax2 hT (fun i => X' i - X i) := by
    intro ℓ; induction ℓ with
    | zero => intro X X' _ _; simp [postNormAttnStack]
    | succ ℓ ih =>
      intro X X' hX hX'
      calc tokMax2 hT (fun i =>
              postNormAttnLayer ε (B ℓ) (W ℓ) (postNormAttnStack ε B W ℓ X') i -
              postNormAttnLayer ε (B ℓ) (W ℓ) (postNormAttnStack ε B W ℓ X) i)
          ≤ (9 / 10 : ℝ) * tokMax2 hT (fun i =>
              postNormAttnStack ε B W ℓ X' i - postNormAttnStack ε B W ℓ X i) :=
            (hstep ℓ).2 _ _ (hinv_L ℓ X hX) (hinv_L ℓ X' hX')
        _ ≤ (9 / 10 : ℝ) * ((9 / 10 : ℝ) ^ ℓ * tokMax2 hT (fun i => X' i - X i)) :=
            mul_le_mul_of_nonneg_left (ih X X' hX hX') (by norm_num)
        _ = (9 / 10 : ℝ) ^ (ℓ + 1) * tokMax2 hT (fun i => X' i - X i) := by
            rw [pow_succ']; ring
  -- Constant-token sequences stay constant under every Post-Norm attention layer!
  have hconst_layer : ∀ ℓ (v : Euc d) (i j : Fin T),
      postNormAttnLayer ε (B ℓ) (W ℓ) (fun _ => v) i =
      postNormAttnLayer ε (B ℓ) (W ℓ) (fun _ => v) j := by
    intro ℓ v i j
    have havg : ∀ r, attnAvg (B ℓ) (fun _ => v) r = v := fun r => by
      unfold attnAvg
      rw [← Finset.sum_smul, attnProb_sum_one hT, one_smul]
    simp [postNormAttnLayer, havg]
  have hconst_stack : ∀ ℓ (v : Euc d) (i j : Fin T),
      postNormAttnStack ε B W ℓ (fun _ => v) i =
      postNormAttnStack ε B W ℓ (fun _ => v) j := by
    intro ℓ; induction ℓ with
    | zero => intro v i j; rfl
    | succ ℓ ih =>
      intro v i j
      have heq : (postNormAttnStack ε B W ℓ (fun _ : Fin T => v) : Fin T → Euc d) =
          fun _ : Fin T => postNormAttnStack ε B W ℓ (fun _ : Fin T => v) ⟨0, hT⟩ := by
        funext r; exact ih v r ⟨0, hT⟩
      simp only [postNormAttnStack]
      rw [heq]
      exact hconst_layer ℓ _ i j
  refine ⟨hinv_L L, hcont_L L, fun X hX i j => ?_⟩
  let Xc : Fin T → Euc d := fun _ => X ⟨0, hT⟩
  have hXc : InPosCone (6 / 5) (99 / 100) Xc :=
    ⟨fun _ k => hX.1 ⟨0, hT⟩ k, fun _ k₁ k₂ => hX.2.1 ⟨0, hT⟩ k₁ k₂, fun _ => hX.2.2 ⟨0, hT⟩⟩
  have hc_eq := hconst_stack L (X ⟨0, hT⟩) i j
  have hi := (le_tokMax2 hT (fun r => postNormAttnStack ε B W L X r -
      postNormAttnStack ε B W L Xc r) i).trans (hcont_L L Xc X hXc hX)
  have hj := (le_tokMax2 hT (fun r => postNormAttnStack ε B W L X r -
      postNormAttnStack ε B W L Xc r) j).trans (hcont_L L Xc X hXc hX)
  have htri : ‖postNormAttnStack ε B W L X i - postNormAttnStack ε B W L X j‖ ≤
      ‖postNormAttnStack ε B W L X i - postNormAttnStack ε B W L Xc i‖ +
      ‖postNormAttnStack ε B W L X j - postNormAttnStack ε B W L Xc j‖ := by
    have heq : postNormAttnStack ε B W L X i - postNormAttnStack ε B W L X j =
        (postNormAttnStack ε B W L X i - postNormAttnStack ε B W L Xc i) -
        (postNormAttnStack ε B W L X j - postNormAttnStack ε B W L Xc j) := by
      rw [hc_eq]; abel
    rw [heq]
    exact norm_sub_le _ _
  linarith

/-! ### 5. Sharp Small-`t` Expansion Counterexample & Concrete `d = 4, T = 3` Witness -/

/-- **A46 Theorem 5 (Sharp Threshold Counterexample at `t = 1/2 < ½ arsinh 2`)**:
At `d = 2, T = 1, α = 1000, ε = 1/4, B = 0, W = 1000 • 1`, perturbing `x = (1/2, 1/2)` along
the orthogonal direction `v = (1, -1)` strictly **expands** by factor `> 3/2 > 1` (reflecting
`2 / sinh(1) ≈ 1.7018 > 1`), proving the lower coordinate threshold `t > ½ arsinh 2 ≈ 0.7218`
in `A46` is mathematically essential! -/
theorem postNorm_small_t_expansion_counterexample :
    ∃ (δ : ℝ), 0 < δ ∧
      let x0 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2, 1 / 2]
      let x1 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 - δ]
      let W : Matrix (Fin 2) (Fin 2) ℝ := (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let layer := postNormAttnLayer (T := 1) (1 / 4) (0 : Matrix (Fin 2) (Fin 2) ℝ) W
      (3 / 2 : ℝ) * tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) <
        tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i) := by
  -- 1D scalar profile g(t) = (½ + t + 1000 tanh(½ + t)) / √(½((z+)^2 + (z-)^2) + 1/4)
  let z : ℝ → ℝ := fun t => (1 / 2 + t) + 1000 * Real.tanh (1 / 2 + t)
  let denom : ℝ → ℝ := fun t => Real.sqrt (((z t) ^ 2 + (z (-t)) ^ 2) / 2 + 1 / 4)
  let g : ℝ → ℝ := fun t => z t / denom t
  have hz_d : ∀ t : ℝ, HasDerivAt z (1 + 1000 * (Real.cosh (1 / 2 + t) ^ 2)⁻¹) t := fun t => by
    have hlin : HasDerivAt (fun s => 1 / 2 + s) 1 t := (hasDerivAt_id t).const_add _
    have ht := (hasDerivAt_tanh' (1 / 2 + t)).comp t hlin
    convert hlin.add (ht.const_mul 1000) using 1; ring
  have hz_pos0 : 0 < z 0 := by
    dsimp only [z]; linarith [tanh_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hden0_pos : 0 < denom 0 := Real.sqrt_pos.mpr (by positivity)
  have hden_d0 : HasDerivAt denom 0 0 := by
    have hinner : HasDerivAt (fun t => ((z t) ^ 2 + (z (-t)) ^ 2) / 2 + 1 / 4) 0 0 := by
      have h1 : HasDerivAt (fun t => (z t) ^ 2) (2 * z 0 * (1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹)) 0 := by
        simpa [pow_one] using (hz_d 0).pow 2
      have hneg : HasDerivAt (fun t => z (-t)) (-(1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹)) 0 := by
        have := (hz_d (-(0 : ℝ))).comp 0 (hasDerivAt_neg (0 : ℝ))
        simpa using this
      have h2 : HasDerivAt (fun t => (z (-t)) ^ 2)
          (-(2 * z 0 * (1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹))) 0 := by
        convert hneg.pow 2 using 1; ring
      have h3 := ((h1.add h2).div_const 2).add_const (1 / 4)
      convert h3 using 1; ring
    have hsr := hinner.sqrt (by positivity)
    convert hsr using 1; ring
  have hg_d0 : HasDerivAt g ((1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹) / denom 0) 0 := by
    have h := (hz_d 0).div hden_d0 hden0_pos.ne'
    convert h using 1; field_simp [hden0_pos.ne']; ring
  -- Show exact derivative ratio > 3 / 2 using e - 1/e < 8/3
  have hderiv_gt : (3 / 2 : ℝ) < (1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹) / denom 0 := by
    have ht_lo : (45 / 100 : ℝ) ≤ Real.tanh (1 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      have he_lo : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have ht_eq : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hm : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [Real.exp_neg]
        have hp : 0 < Real.exp (1 / 2) := Real.exp_pos _
        field_simp [hp.ne']
        rw [show Real.exp (1 / 2) ^ 2 = Real.exp 1 by rw [sq, hm]]; ring
      rw [ht_eq, le_div_iff₀ (by linarith [Real.exp_pos 1])]; linarith
    have hsech_lo : (168 / 100 : ℝ) * Real.tanh (1 / 2) ≤ (Real.cosh (1 / 2) ^ 2)⁻¹ := by
      -- Tighter bound: e - 1/e < 2.38 => 2 / sinh 1 = 4 / (e - 1/e) > 4 / 2.38 > 1.68!
      have hr : (168 / 100 : ℝ) < (Real.cosh (1 / 2) ^ 2)⁻¹ / Real.tanh (1 / 2) := by
        rw [tanh_sech2_div_tanh_eq (by norm_num : (1 / 2 : ℝ) ≠ 0),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sinh_eq]
        have hsh_pos : 0 < (Real.exp 1 - Real.exp (-1)) / 2 := by
          rw [← Real.sinh_eq]; exact Real.sinh_pos_iff.mpr one_pos
        rw [lt_div_iff₀ hsh_pos]
        have he_lt : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
        have he_gt : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [Real.exp_neg]
        have hinv : (367 / 1000 : ℝ) < (Real.exp 1)⁻¹ := by
          rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 367 / 1000) (Real.exp_pos 1)]; norm_num; linarith
        linarith
      exact ((lt_div_iff₀ (tanh_pos_of_pos (by norm_num))).mp hr).le
    have hden_eq : denom 0 = Real.sqrt (z 0 ^ 2 + 1 / 4) := by
      simp [denom, neg_zero]
    have hz0_ge : (400 : ℝ) ≤ z 0 := by dsimp only [z]; linarith [ht_lo]
    have hden_hi : denom 0 ≤ z 0 + 1 / 100 := by
      rw [hden_eq]
      have := Real.sqrt_le_sqrt (show z 0 ^ 2 + 1 / 4 ≤ (z 0 + 1 / 100) ^ 2 by nlinarith [hz0_ge])
      rwa [Real.sqrt_sq (by linarith)] at this
    rw [lt_div_iff₀ hden0_pos]
    dsimp only [z] at hden_hi ⊢
    nlinarith [ht_lo, hsech_lo]
  -- Extract δ > 0 from the definition of derivative at 0
  -- Derivative of g(-t) = z(-t) / denom(t) at 0 equals -g'(0) < -3/2, giving both coords > (3/2) t
  let gneg : ℝ → ℝ := fun t => z (-t) / denom t
  have hgneg_d0 : HasDerivAt gneg (-((1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹) / denom 0)) 0 := by
    have hzneg_d0 : HasDerivAt (fun t => z (-t)) (-(1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹)) 0 := by
      have := (hz_d (-(0 : ℝ))).comp 0 (hasDerivAt_neg (0 : ℝ))
      simpa using this
    have h := hzneg_d0.div hden_d0 hden0_pos.ne'
    convert h using 1; field_simp [hden0_pos.ne']; ring
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg_d0
  have hslope_n := hasDerivAt_iff_tendsto_slope.mp hgneg_d0
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (3 / 2 : ℝ) < (g t - g 0) / t := by
    have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (3 / 2 : ℝ) < slope g 0 t :=
      hslope.eventually (Ioi_mem_nhds hderiv_gt)
    refine (hpos.filter_mono (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).mono fun t ht => ?_
    simpa [slope_def_field] using ht
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (gneg t - gneg 0) / t < -(3 / 2 : ℝ) := by
    have hneg_lt : -((1 + 1000 * (Real.cosh (1 / 2) ^ 2)⁻¹) / denom 0) < -(3 / 2 : ℝ) := by linarith
    have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope gneg 0 t < -(3 / 2 : ℝ) :=
      hslope_n.eventually (Iio_mem_nhds hneg_lt)
    refine (hpos.filter_mono (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).mono fun t ht => ?_
    simpa [slope_def_field] using ht
  obtain ⟨δ, hδ_pos, hδ_gt⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
  have hδ2_pos : 0 < δ / 2 := by linarith [hδ_pos]
  have hpair := hδ_gt (show δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 from ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ2_pos]; linarith [hδ_pos], hδ2_pos⟩)
  refine ⟨δ / 2, hδ2_pos, ?_⟩
  set t := δ / 2
  have ht_pos : 0 < t := by linarith
  have hdiff_g : (3 / 2 : ℝ) * t < g t - g 0 := (lt_div_iff₀ ht_pos).mp hpair.1
  have hdiff_gn : (3 / 2 : ℝ) * t < g 0 - gneg t := by
    have h := (div_lt_iff₀ ht_pos).mp hpair.2
    have hg0 : gneg 0 = g 0 := by simp [gneg, g]
    linarith
  -- Evaluate tokMax2 on x1 - x0 and layer x1 - layer x0
  let x0 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2, 1 / 2]
  let x1 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + t, 1 / 2 - t]
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let layer := postNormAttnLayer (T := 1) (1 / 4) (0 : Matrix (Fin 2) (Fin 2) ℝ) W
  have hx0_sq : ‖x1 0 - x0 0‖ ^ 2 = (Real.sqrt 2 * t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
    simp [x1, x0, Real.norm_eq_abs]; ring
  have hx0_eq : ‖x1 0 - x0 0‖ = Real.sqrt 2 * t := by
    nlinarith [norm_nonneg (x1 0 - x0 0), mul_nonneg (Real.sqrt_nonneg 2) ht_pos.le, hx0_sq]
  have hx_norm : tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) = Real.sqrt 2 * t := by
    apply le_antisymm
    · rw [tokMax2_le_iff]; intro i; fin_cases i; exact hx0_eq.le
    · rw [← hx0_eq]; exact le_tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) 0
  have hlayer_eval : ∀ (s : ℝ),
      let xs : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s]
      layer xs 0 0 = g s ∧ layer xs 0 1 = gneg s := fun s => by
    have havg : attnAvg (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ : Fin 1 => WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s]) 0 =
        WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s] := by
      unfold attnAvg; simp [attnProb, smProb]
    have hnorm_eq : Real.sqrt (‖(WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s] : Euc 2) +
        matCLM W (tanhVec (WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s]))‖ ^ 2 + (2 : ℝ) * (1 / 4)) =
        Real.sqrt 2 * denom s := by
      dsimp only [denom]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [W, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        tanhVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, z]
      rw [show (1 / 2 : ℝ) - s = 1 / 2 + -s by ring]
      ring
    have hsr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hcoord0 : ((WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s] : Euc 2) +
        matCLM W (tanhVec (WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s]))) 0 = z s := by
      simp [W, matCLM_smul, matCLM_one, tanhVec, z]
    have hcoord1 : ((WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s] : Euc 2) +
        matCLM W (tanhVec (WithLp.toLp 2 ![1 / 2 + s, 1 / 2 - s]))) 1 = z (-s) := by
      simp [W, matCLM_smul, matCLM_one, tanhVec, z]; ring_nf
    constructor
    · simp only [layer, postNormAttnLayer, rmsNormEps, havg, real_inner_self_eq_norm_sq,
        PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat, hnorm_eq, hcoord0, g]
      field_simp [hsr]
    · simp only [layer, postNormAttnLayer, rmsNormEps, havg, real_inner_self_eq_norm_sq,
        PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat, hnorm_eq, hcoord1, gneg]
      field_simp [hsr]
  have h1_ev := hlayer_eval t
  have h0_ev := hlayer_eval 0
  have hgt_y : Real.sqrt 2 * ((3 / 2 : ℝ) * t) < ‖layer x1 0 - layer x0 0‖ := by
    have hx0_eq' : (fun _ : Fin 1 => WithLp.toLp 2 ![1 / 2 + (0 : ℝ), 1 / 2 - 0]) = x0 := by
      funext i; ext k; fin_cases k <;> simp [x0]
    have h00 : layer x0 0 0 = g 0 := by
      rw [← hx0_eq']; exact h0_ev.1
    have h01 : layer x0 0 1 = g 0 := by
      rw [← hx0_eq']; simpa [gneg, g, neg_zero] using h0_ev.2
    have hsq : (Real.sqrt 2 * ((3 / 2 : ℝ) * t)) ^ 2 < ‖layer x1 0 - layer x0 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h10 : layer x1 0 0 = g t := h1_ev.1
      have h11 : layer x1 0 1 = gneg t := h1_ev.2
      rw [h10, h11, h00, h01]
      have h1 : ((3 / 2 : ℝ) * t) ^ 2 < (g t - g 0) ^ 2 := by nlinarith [hdiff_g, ht_pos]
      have h2 : ((3 / 2 : ℝ) * t) ^ 2 < (gneg t - g 0) ^ 2 := by nlinarith [hdiff_gn, ht_pos]
      linarith
    nlinarith [norm_nonneg (layer x1 0 - layer x0 0),
      mul_nonneg (Real.sqrt_nonneg 2) (by linarith [ht_pos] : 0 ≤ (3 / 2 : ℝ) * t)]
  dsimp only
  change (3 / 2 : ℝ) * tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) <
    tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i)
  rw [hx_norm]
  have := hgt_y.trans_le (le_tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i) 0)
  linarith

/-- **A46 Theorem 6 (Concrete `d = 4, T = 3` Non-Uniform Post-Norm Witness)**:
Explicitly witnesses all four `A46` results simultaneously on `d = 4, T = 3`:
1. Non-uniform learned attention (`attnProb B 0 0 < attnProb B 0 1` on `X₀ ∈ InPosCone (6/5) (99/100)`);
2. Non-scalar perturbed `W = 40 • 1 + (1/4) diag(1, -1, 1/2, -1/2)` yielding ALL-`L` invariance
   and exponential token rank collapse `≤ 2 (9/10)^L tokMax2(...)` (breaking `A44`'s `d = 2` cap!);
3. Exact `ε = 0, α = 1, W = I₄` global entrywise convergence `→ 1` from a skewed positive state;
4. Small-`t` expansion failure (`> 3/2`) at `t = 1/2`. -/
theorem a46_postNorm_general_d_witness :
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal (fun k : Fin 4 => ![1, -1, 1 / 2, -1 / 2] k / 2000)
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      (40 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        Matrix.diagonal (fun k : Fin 4 => ![1, -1, 1 / 2, -1 / 2] k / 4)
    let X₀ : Fin 3 → Euc 4 := fun i =>
      match i with
      | 0 => WithLp.toLp 2 ![1, 1, 1, 1]
      | 1 => WithLp.toLp 2 ![104 / 100, 95 / 100, 1, 1]
      | 2 => WithLp.toLp 2 ![95 / 100, 104 / 100, 1, 1]
    (InPosCone (6 / 5) (99 / 100) X₀ ∧
      attnProb B X₀ 0 0 < attnProb B X₀ 0 1) ∧
    (∀ (L : ℕ) (i j : Fin 3),
      ‖postNormAttnStack (1 / 10) (fun _ => B) (fun _ => W) L X₀ i -
        postNormAttnStack (1 / 10) (fun _ => B) (fun _ => W) L X₀ j‖ ≤
      2 * (9 / 10 : ℝ) ^ L *
        tokMax2 (by norm_num : 0 < 3) (fun r => X₀ r - X₀ 0)) ∧
    (∀ (i : Fin 3) (k : Fin 4),
      Tendsto (fun ℓ =>
        postNormAttnStack 0 (fun _ => B) (fun _ => (1 : ℝ) • 1) ℓ
          (fun _ => WithLp.toLp 2 ![1, 10, 2, 5]) i k) atTop (𝓝 1)) ∧
    (∃ δ : ℝ, 0 < δ ∧
      let x0 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2, 1 / 2]
      let x1 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 - δ]
      let layer := postNormAttnLayer (T := 1) (1 / 4) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (3 / 2 : ℝ) * tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) <
        tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i)) := by
  intro B W X₀
  have hX₀ : InPosCone (6 / 5) (99 / 100) X₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i k; fin_cases i <;> fin_cases k <;> norm_num [X₀]
    · intro i k₁ k₂; fin_cases i <;> fin_cases k₁ <;> fin_cases k₂ <;> norm_num [X₀]
    · intro i; fin_cases i <;>
        (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [X₀]; norm_num)
  have hB_op : ‖matCLM B‖ ≤ 1 / (500 * (4 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hsq : ‖matCLM B v‖ ^ 2 ≤ ((1 / (500 * (4 : ℝ))) * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hdiag : matCLM B v k = (![1, -1, 1 / 2, -1 / 2] k / 2000) * v k := by
        simp [matCLM_apply, B, Matrix.diagonal_apply]
      rw [hdiag, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (v k))
      fin_cases k <;> norm_num
    nlinarith [norm_nonneg (matCLM B v), norm_nonneg v]
  have hW_row : ∀ k : Fin 4,
      ∑ r : Fin 4, |(W - (40 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) k r| ≤ 40 / 100 := fun k => by
    have hsub : W - (40 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.diagonal (fun j : Fin 4 => ![1, -1, 1 / 2, -1 / 2] j / 4) := by
      dsimp only [W]; abel
    rw [hsub]
    fin_cases k <;> simp [Matrix.diagonal_apply, Fin.sum_univ_four] <;> norm_num
  have hW_op : ‖matCLM (W - (40 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))‖ ≤ 40 / 100 := by
    have hsub : W - (40 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.diagonal (fun j : Fin 4 => ![1, -1, 1 / 2, -1 / 2] j / 4) := by
      dsimp only [W]; abel
    rw [hsub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hsq : ‖matCLM (Matrix.diagonal (fun j : Fin 4 => ![1, -1, 1 / 2, -1 / 2] j / 4)) v‖ ^ 2 ≤
        ((40 / 100 : ℝ) * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hdiag : matCLM (Matrix.diagonal (fun j : Fin 4 => ![1, -1, 1 / 2, -1 / 2] j / 4)) v k =
          (![1, -1, 1 / 2, -1 / 2] k / 4) * v k := by
        simp [matCLM_apply, Matrix.diagonal_apply]
      rw [hdiag, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (v k))
      fin_cases k <;> norm_num
    nlinarith [norm_nonneg (matCLM (Matrix.diagonal
      (fun j : Fin 4 => ![1, -1, 1 / 2, -1 / 2] j / 4)) v), norm_nonneg v]
  have hattn_lt : attnProb B X₀ 0 0 < attnProb B X₀ 0 1 := by
    unfold attnProb smProb
    have hden : 0 < ∑ r : Fin 3, Real.exp (attnLogits B X₀ 0 r) :=
      Finset.sum_pos (fun r _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hden
    have hev : ∀ j : Fin 3, attnLogits B X₀ 0 j =
        ∑ k : Fin 4, (![1, -1, 1 / 2, -1 / 2] k / 2000) * X₀ j k * X₀ 0 k := fun j => by
      simp [attnLogits, PiLp.inner_apply, matCLM_apply, B, Matrix.diagonal_apply, mul_comm, mul_assoc]
    rw [hev 0, hev 1, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [X₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp]
    norm_num
  refine ⟨⟨hX₀, hattn_lt⟩, ?_, ?_, postNorm_small_t_expansion_counterexample⟩
  · intro L i j
    exact (postNorm_depth_L_token_collapse_and_sensitivity
      (by norm_num : 0 < 3) (by norm_num : 0 < 4)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4)
      (by norm_num : (20 : ℝ) ≤ 40)
      (fun _ => B) (fun _ => W) (fun _ => hB_op) (fun _ => hW_row) (fun _ => hW_op) L).2.2
      X₀ hX₀ i j
  · exact postNorm_global_cone_collapse_of_W_eq_alpha_id
      (by norm_num : 0 < 3) (by norm_num : 0 < 4) one_pos (fun _ => B)
      (fun _ => WithLp.toLp 2 ![1, 10, 2, 5]) (fun _ k => by fin_cases k <;> norm_num)

end TheoryLab.NNSubRiemannian.A46PostNormGeneralD
