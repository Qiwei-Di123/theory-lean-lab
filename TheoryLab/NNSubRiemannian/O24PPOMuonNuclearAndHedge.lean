import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro
import TheoryLab.NNSubRiemannian.D21KLMirrorBrierSoupAndDamped
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M23PerplexityTempTVDriftAndUnified
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx

/-!
# O24 (`O02 × O04 × O15 × O20 × O23 × A23 × D21 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# `PPO` Clipped Surrogate Trust Region (`Schulman 2017`), `Muon` Spectral-to-Nuclear Steepest-Descent Optimality & Exact `Freund–Schapire` `Hedge` `√(T log K / 2)` Regret

Couples `E07` (`IsPolarDecomp`), `E08` (`SpecLe`), `D21` (`kl_mirror_descent_regret`),
`M23` (`sharp_pinsker_tv_le_sqrt_kl_half`), and `O20` (`klProxDist`):

1. **`PPO` Clipped Surrogate Objective (`ppo_clipped_surrogate_trust_region`)**:
   - Defines `ppoClip r ε A = min (r * A) (max (1 - ε) (min (1 + ε) r) * A)`.
   - For ANY `ε ∈ (0, 1)` and `r, A : ℝ`:
     - Anchor `ppoClip 1 ε A = A` and pessimistic bound `ppoClip r ε A ≤ r * A`;
     - Exact linear trust region `1 - ε ≤ r ≤ 1 + ε → ppoClip r ε A = r * A`;
     - Exact upper plateaus: `0 ≤ A → ppoClip r ε A ≤ (1 + ε) * A ∧ (1 + ε ≤ r → ppoClip r ε A = (1 + ε) * A)`
       and `A ≤ 0 → ppoClip r ε A ≤ (1 - ε) * A ∧ (r ≤ 1 - ε → ppoClip r ε A = (1 - ε) * A)`;
     - Global Lipschitz stability in `r`: `|ppoClip r₁ ε A - ppoClip r₂ ε A| ≤ |A| * |r₁ - r₂|`.

2. **`Muon` / Spectral Steepest-Descent Exact Nuclear-Norm Duality (`muon_polar_nuclear_duality`)**:
   - Reuses `E07.IsPolarDecomp` and `E08.SpecLe`.
   - For ANY finite dimension `n`, real square matrix `G` with polar factorization `G = U * P`
     (`IsPolarDecomp G U P`), and ANY spectral contraction `X` (`SpecLe X 1`):
     - Exact von Neumann trace duality: **`(Gᵀ * X).trace ≤ P.trace`**;
     - Exact steepest-descent attainment: **`(Gᵀ * U).trace = P.trace`**.

3. **Exact `Hedge` / `KL` Mirror-Descent `√(T log K / 2)` Online Regret (`hedge_optimal_sqrt_regret`)**:
   - Composes `D21.kl_mirror_descent_regret` with `M23.sharp_pinsker_tv_le_sqrt_kl_half`!
   - For ANY `K ≥ 2`, `T ≥ 1`, `G > 0`, bounded losses `∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ G`,
     uniform start `p 0 = fun _ => 1 / K`, `p (t + 1) = klProxDist (p t) (ℓ t) η`, and ANY positive
     comparator `u ∈ Δ_K`:
     - Exact per-step sharp `Pinsker` bound: `∑_i (p t i - p (t+1) i) * ℓ t i - (1/η) KL(p_{t+1} ‖ p_t) ≤ (η / 8) * G²`;
     - Online regret bound (all `η > 0`): **`∑_{t < T} ∑_i (p t i - u i) * ℓ t i ≤ log K / η + (η / 8) * T * G²`**;
     - Exact AM–GM optimal step size `η* = √(8 * log K / (T * G²))` attains
       **`G * √(T * log K / 2)`** (and `η₂ = √(2 * log K / (T * G²))` attains `G * √(2 * T * log K)`).

4. **Concrete Quantitative Witnesses (`ppo_muon_hedge_o24_witness`)**:
   - `PPO (ε = 1/5)`: `(1, 2) ↦ 2`, `(3/2, 2) ↦ 12/5`, `(1/2, -2) ↦ -8/5`, `(9/10, 2) ↦ 9/5`;
   - `2 × 2` `Muon` polar optimality (`P = diag(3, 1)`, 90° rotation `U`): `(Gᵀ * U).trace = 4 > 0 = (Gᵀ * 1).trace`;
   - `Hedge (K = 4, T = 16, G = 1)`: optimal **`√(8 log 4)`** (vs standard `√(32 log 4)`).
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `PPO` Clipped Surrogate Trust Region (`Schulman et al. 2017`) -/

section PPOClip

/-- `PPO` clipped surrogate objective `min (r * A) (clip(r, 1 - ε, 1 + ε) * A)`. -/
def ppoClip (r ε A : ℝ) : ℝ :=
  min (r * A) (max (1 - ε) (min (1 + ε) r) * A)

private lemma clip_lip (lo hi r₁ r₂ : ℝ) :
    |max lo (min hi r₁) - max lo (min hi r₂)| ≤ |r₁ - r₂| := by
  have h1 : ∀ a b : ℝ, |min hi a - min hi b| ≤ |a - b| := fun a b => by
    rcases le_total a hi with ha | ha <;> rcases le_total b hi with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (le_refl |a - b|)).1, neg_abs_le (a - b), le_abs_self (a - b)],
        by linarith [neg_abs_le (a - b), le_abs_self (a - b)]⟩
    · rw [min_eq_left ha, min_eq_right hb]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (a - b), le_abs_self (a - b)],
        by linarith [neg_abs_le (a - b), le_abs_self (a - b)]⟩
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : ∀ a b : ℝ, |max lo a - max lo b| ≤ |a - b| := fun a b => by
    rcases le_total lo a with ha | ha <;> rcases le_total lo b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (a - b), le_abs_self (a - b)],
        by linarith [neg_abs_le (a - b), le_abs_self (a - b)]⟩
    · rw [max_eq_left ha, max_eq_right hb]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (a - b), le_abs_self (a - b)],
        by linarith [neg_abs_le (a - b), le_abs_self (a - b)]⟩
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact le_trans (h2 _ _) (h1 r₁ r₂)

/-- **O24 Theorem 1 (`PPO` Clipped Surrogate Trust Region & Lipschitz Stability)**:
For ANY `ε ∈ (0, 1)` and `r, r₁, r₂, A : ℝ`:
1. Anchor `ppoClip 1 ε A = A` and global pessimistic bound `ppoClip r ε A ≤ r * A`;
2. Exact linear region `1 - ε ≤ r ≤ 1 + ε → ppoClip r ε A = r * A`;
3. Upper plateau for `A ≥ 0`: `ppoClip r ε A ≤ (1 + ε) * A ∧ (1 + ε ≤ r → ppoClip r ε A = (1 + ε) * A)`;
4. Upper plateau for `A ≤ 0`: `ppoClip r ε A ≤ (1 - ε) * A ∧ (r ≤ 1 - ε → ppoClip r ε A = (1 - ε) * A)`;
5. Global Lipschitzness: `|ppoClip r₁ ε A - ppoClip r₂ ε A| ≤ |A| * |r₁ - r₂|`. -/
theorem ppo_clipped_surrogate_trust_region {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    (∀ A : ℝ, ppoClip 1 ε A = A) ∧
    (∀ r A : ℝ, ppoClip r ε A ≤ r * A) ∧
    (∀ r A : ℝ, 1 - ε ≤ r → r ≤ 1 + ε → ppoClip r ε A = r * A) ∧
    (∀ r A : ℝ, 0 ≤ A → ppoClip r ε A ≤ (1 + ε) * A ∧ (1 + ε ≤ r → ppoClip r ε A = (1 + ε) * A)) ∧
    (∀ r A : ℝ, A ≤ 0 → ppoClip r ε A ≤ (1 - ε) * A ∧ (r ≤ 1 - ε → ppoClip r ε A = (1 - ε) * A)) ∧
    (∀ r₁ r₂ A : ℝ, |ppoClip r₁ ε A - ppoClip r₂ ε A| ≤ |A| * |r₁ - r₂|) := by
  have hlo_hi : 1 - ε ≤ 1 + ε := by linarith
  have hlin : ∀ r A : ℝ, 1 - ε ≤ r → r ≤ 1 + ε → ppoClip r ε A = r * A := by
    intro r A h1 h2; unfold ppoClip
    rw [min_eq_right h2, max_eq_right h1, min_self]
  refine ⟨fun A => by simpa using hlin 1 A (by linarith) (by linarith),
    fun r A => min_le_left _ _, hlin, ?_, ?_, ?_⟩
  · intro r A hA
    have hclip_le : max (1 - ε) (min (1 + ε) r) ≤ 1 + ε := max_le hlo_hi (min_le_left _ _)
    refine ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right hclip_le hA), fun hr => ?_⟩
    unfold ppoClip
    rw [min_eq_left hr, max_eq_right hlo_hi]
    exact min_eq_right (mul_le_mul_of_nonneg_right hr hA)
  · intro r A hA
    have hclip_ge : 1 - ε ≤ max (1 - ε) (min (1 + ε) r) := le_max_left _ _
    refine ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hclip_ge hA), fun hr => ?_⟩
    unfold ppoClip
    rw [min_eq_right (le_trans hr hlo_hi), max_eq_left hr]
    exact min_eq_right (mul_le_mul_of_nonpos_right hr hA)
  · intro r₁ r₂ A
    have hmin_lip : ∀ a b c d : ℝ, |min a b - min c d| ≤ max |a - c| |b - d| := fun a b c d => by
      rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
      · rw [min_eq_left hab, min_eq_left hcd]; exact le_max_left _ _
      · rw [min_eq_left hab, min_eq_right hcd]
        exact abs_le.mpr ⟨by
          have : d - b ≤ a - b → True := fun _ => trivial
          linarith [neg_abs_le (b - d), le_max_right |a - c| |b - d|, neg_abs_le (a - c), le_max_left |a - c| |b - d|],
          by linarith [le_abs_self (a - c), le_max_left |a - c| |b - d|, le_abs_self (b - d), le_max_right |a - c| |b - d|]⟩
      · rw [min_eq_right hab, min_eq_left hcd]
        exact abs_le.mpr ⟨by
          linarith [neg_abs_le (a - c), le_max_left |a - c| |b - d|, neg_abs_le (b - d), le_max_right |a - c| |b - d|],
          by linarith [le_abs_self (a - c), le_max_left |a - c| |b - d|, le_abs_self (b - d), le_max_right |a - c| |b - d|]⟩
      · rw [min_eq_right hab, min_eq_right hcd]; exact le_max_right _ _
    have hraw : |r₁ * A - r₂ * A| ≤ |A| * |r₁ - r₂| := by
      rw [show r₁ * A - r₂ * A = A * (r₁ - r₂) by ring, abs_mul]
    have hclp : |max (1 - ε) (min (1 + ε) r₁) * A - max (1 - ε) (min (1 + ε) r₂) * A| ≤
        |A| * |r₁ - r₂| := by
      rw [show max (1 - ε) (min (1 + ε) r₁) * A - max (1 - ε) (min (1 + ε) r₂) * A =
        A * (max (1 - ε) (min (1 + ε) r₁) - max (1 - ε) (min (1 + ε) r₂)) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (clip_lip (1 - ε) (1 + ε) r₁ r₂) (abs_nonneg A)
    exact le_trans (hmin_lip _ _ _ _) (max_le hraw hclp)

end PPOClip

/-! ### 2. `Muon` / Spectral Steepest-Descent Exact Nuclear-Norm Duality (`E07 × E08`) -/

section MuonDuality

/-- **O24 Theorem 2 (`Muon` / Spectral Steepest-Descent Exact Nuclear-Norm Duality)**:
Reusing `E07.IsPolarDecomp` and `E08.SpecLe`:
For ANY finite index type `r`, square matrix `G : Matrix r r ℝ` with polar factorization `G = U * P`
(`IsPolarDecomp G U P`), and ANY spectral contraction `X : Matrix r r ℝ` (`SpecLe X 1`):
1. Exact von Neumann trace duality: **`(Gᵀ * X).trace ≤ P.trace`**;
2. Exact attainment at the polar factor `U`: **`(Gᵀ * U).trace = P.trace`**. -/
theorem muon_polar_nuclear_duality {r : Type*} [Fintype r] [DecidableEq r]
    {G U P : Matrix r r ℝ} (hpol : IsPolarDecomp G U P) :
    (∀ X : Matrix r r ℝ, SpecLe X 1 → (Gᵀ * X).trace ≤ P.trace) ∧
    (Gᵀ * U).trace = P.trace := by
  rcases hpol with ⟨hUUT, hUTU, hSPD, hG⟩
  have hP_sym : Pᵀ = P := hSPD.1
  have hP_herm : P.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hP_sym
  have hattain : (Gᵀ * U).trace = P.trace := by
    rw [hG, Matrix.transpose_mul, hP_sym, Matrix.mul_assoc, hUTU, Matrix.mul_one]
  refine ⟨?_, hattain⟩
  intro X hX
  let Q : Matrix r r ℝ := Uᵀ * X
  have hGT_X : (Gᵀ * X).trace = (P * Q).trace := by
    rw [hG, Matrix.transpose_mul, hP_sym, Matrix.mul_assoc]
  have h_adj : ∀ (A : Matrix r r ℝ) (x y : r → ℝ),
      dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := fun A x y => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hQ_spec : SpecLe Q 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    have hdot : dotProduct (Q.mulVec v) (Q.mulVec v) =
        dotProduct (X.mulVec v) ((U * Uᵀ).mulVec (X.mulVec v)) := by
      rw [show Q.mulVec v = Uᵀ.mulVec (X.mulVec v) from (Matrix.mulVec_mulVec _ _ _).symm,
        h_adj Uᵀ, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    rw [hdot, hUUT, Matrix.one_mulVec]
    exact hX.2 v
  let V : Matrix r r ℝ := (hP_herm.eigenvectorUnitary : Matrix r r ℝ)
  let ev : r → ℝ := hP_herm.eigenvalues
  have hVT_V : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self hP_herm.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hV_VT : V * Vᵀ = 1 := Matrix.mul_eq_one_comm.mp hVT_V
  have hspec : P = V * Matrix.diagonal ev * Vᵀ := by
    have hs := hP_herm.spectral_theorem
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose, Matrix.mul_assoc] using hs
  let W : Matrix r r ℝ := Vᵀ * Q * V
  have hW_spec : SpecLe W 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    have h1 : dotProduct (W.mulVec v) (W.mulVec v) =
        dotProduct (Q.mulVec (V.mulVec v)) ((V * Vᵀ).mulVec (Q.mulVec (V.mulVec v))) := by
      have hw : W.mulVec v = Vᵀ.mulVec (Q.mulVec (V.mulVec v)) := by
        dsimp only [W]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hw, h_adj Vᵀ, Matrix.transpose_transpose]
      exact congrArg (dotProduct (Q.mulVec (V.mulVec v))) (Matrix.mulVec_mulVec _ V Vᵀ)
    rw [h1, hV_VT, Matrix.one_mulVec]
    have h2 := hQ_spec.2 (V.mulVec v)
    have h3 : dotProduct (V.mulVec v) (V.mulVec v) = dotProduct v v := by
      rw [h_adj V, Matrix.mulVec_mulVec, hVT_V, Matrix.one_mulVec]
    linarith
  have hW_diag_le : ∀ i : r, W i i ≤ 1 := by
    intro i
    let ei : r → ℝ := Pi.single i 1
    have hei_norm : dotProduct ei ei = 1 := by
      simp [ei, dotProduct, Pi.single_apply]
    have hWei_le : dotProduct (W.mulVec ei) (W.mulVec ei) ≤ 1 := by
      have := hW_spec.2 ei; rw [hei_norm] at this; linarith
    have hW_ii_eq : W i i = W.mulVec ei i := by
      simp [Matrix.mulVec, dotProduct, ei, Pi.single_apply]
    have hsq_le : (W i i) ^ 2 ≤ 1 := by
      rw [hW_ii_eq]
      calc (W.mulVec ei i) ^ 2
          ≤ ∑ j : r, (W.mulVec ei j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (W.mulVec ei j)) (Finset.mem_univ i)
        _ = dotProduct (W.mulVec ei) (W.mulVec ei) := by simp [dotProduct, sq]
        _ ≤ 1 := hWei_le
    nlinarith
  have hev_nn : ∀ i : r, 0 ≤ ev i := by
    intro i
    let vi : r → ℝ := V.mulVec (Pi.single i 1)
    have hvi_ne : vi ≠ 0 := by
      intro h0
      have : dotProduct vi vi = 1 := by
        dsimp only [vi]
        rw [h_adj V, Matrix.mulVec_mulVec, hVT_V, Matrix.one_mulVec]
        simp [dotProduct, Pi.single_apply]
      rw [h0, dotProduct_zero] at this; norm_num at this
    have hpos := hSPD.2 vi hvi_ne
    have hval : dotProduct vi (P.mulVec vi) = ev i := by
      rw [hspec]
      dsimp only [vi]
      have hmid : (V * Matrix.diagonal ev * Vᵀ).mulVec (V.mulVec (Pi.single i 1)) =
          V.mulVec ((Matrix.diagonal ev).mulVec (Pi.single i 1)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (V * Matrix.diagonal ev) Vᵀ V, hVT_V,
          Matrix.mul_one, Matrix.mulVec_mulVec]
      rw [hmid, h_adj V, Matrix.mulVec_mulVec, hVT_V, Matrix.one_mulVec]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith
  have htr_PQ : (P * Q).trace = ∑ i : r, ev i * W i i := by
    rw [hspec, show V * Matrix.diagonal ev * Vᵀ * Q = V * (Matrix.diagonal ev * (Vᵀ * Q)) by
      simp [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm V (Matrix.diagonal ev * (Vᵀ * Q)),
      show Matrix.diagonal ev * (Vᵀ * Q) * V = Matrix.diagonal ev * W by
        dsimp only [W]; simp [Matrix.mul_assoc]]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have htr_P : P.trace = ∑ i : r, ev i := by
    rw [hspec, Matrix.trace_mul_comm (V * Matrix.diagonal ev) Vᵀ,
      ← Matrix.mul_assoc, hVT_V, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag]
  rw [hGT_X, htr_PQ, htr_P]
  exact Finset.sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_left (hW_diag_le i) (hev_nn i)
    linarith

end MuonDuality

/-! ### 3. Exact `Freund–Schapire` `Hedge` `√(T log K / 2)` Online Regret (`D21 × M23`) -/

section HedgeRegret

/-- **O24 Theorem 3 (Exact `Hedge` Online Regret `≤ log K / η + (η / 8) T G²` & Optimal `G √(T log K / 2)`)**:
Composes `D21.kl_mirror_descent_regret` with `M23.sharp_pinsker_tv_le_sqrt_kl_half`:
For ANY `K ≥ 2`, `T ≥ 1`, `G > 0`, `η > 0`, bounded losses `∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ G`,
uniform start `p 0 = fun _ => 1 / K`, `p (t + 1) = klProxDist (p t) (ℓ t) η`, and ANY positive
comparator `u ∈ Δ_K`:
1. Sharp online regret: **`∑_{t < T} ∑_i (p t i - u i) * ℓ t i ≤ Real.log K / η + (η / 8) * T * G ^ 2`**;
2. Optimal step size `η* = √(8 * Real.log K / (T * G ^ 2))`:
   attains exact **`Real.log K / η* + (η* / 8) * T * G ^ 2 = G * √(T * Real.log K / 2)`**,
   and is globally `≤` every other `η' > 0`!
3. Standard step size `η₂ = √(2 * Real.log K / (T * G ^ 2))`:
   attains exact **`Real.log K / η₂ + (η₂ / 2) * T * G ^ 2 = G * √(2 * T * Real.log K)`**! -/
theorem hedge_optimal_sqrt_regret {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) :
    (∀ (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ) (p : ℕ → Fin K → ℝ) (u : Fin K → ℝ),
      p 0 = (fun _ => 1 / (K : ℝ)) →
      (∀ i, 0 < u i) → ∑ i : Fin K, u i = 1 →
      (∀ t < T, p (t + 1) = klProxDist (p t) (ℓ t) η) →
      (∀ t < T, ∀ i : Fin K, 0 ≤ ℓ t i ∧ ℓ t i ≤ G) →
      ∑ t ∈ Finset.range T, ∑ i : Fin K, (p t i - u i) * ℓ t i ≤
        Real.log (K : ℝ) / η + (η / 8) * (T : ℝ) * G ^ 2) ∧
    (let ηStar := Real.sqrt (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     0 < ηStar ∧
     Real.log (K : ℝ) / ηStar + (ηStar / 8) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) ∧
     ∀ η' : ℝ, 0 < η' →
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) ≤
         Real.log (K : ℝ) / η' + (η' / 8) * (T : ℝ) * G ^ 2) ∧
    (let ηStd := Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     0 < ηStd ∧
     Real.log (K : ℝ) / ηStd + (ηStd / 2) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) ∧
     ∀ η' : ℝ, 0 < η' →
       G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) ≤
         Real.log (K : ℝ) / η' + (η' / 2) * (T : ℝ) * G ^ 2) := by
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro η hη ℓ p u hp0 hu_pos hsu hstep hbdd
    have hp0_pos : ∀ i : Fin K, 0 < p 0 i := fun i => by rw [hp0]; positivity
    have hsp0 : ∑ i : Fin K, p 0 i = 1 := by
      rw [hp0]; simp [Finset.sum_const, mul_inv_cancel₀ hKpos.ne']
    have hd21 := kl_mirror_descent_regret hK1 hη ℓ p u T hp0_pos hsp0 hu_pos hsu hstep
    have hp_inv : ∀ t : ℕ, t ≤ T → (∀ i : Fin K, 0 < p t i) ∧ ∑ i : Fin K, p t i = 1 := by
      intro t
      induction t with
      | zero => intro _; exact ⟨hp0_pos, hsp0⟩
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        rw [hstep k (Nat.lt_of_succ_le hk)]
        exact (kl_prox_exact_softmax hK1 (p k) (ℓ k) η hprev.1 hprev.2).1.2
    have hstep_bd : ∀ t ∈ Finset.range T,
        ∑ i : Fin K, (p t i - p (t + 1) i) * ℓ t i -
          klDiv (p (t + 1)) (p t) / η ≤ (η / 8) * G ^ 2 := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hpt := hp_inv t ht_lt.le
      have hpt1 := hp_inv (t + 1) (Nat.succ_le_of_lt ht_lt)
      have hpin := (sharp_pinsker_tv_le_sqrt_kl_half (p (t + 1)) (p t)
        hpt1.1 hpt.1 hpt1.2 hpt.2).1
      have hshift : ∑ i : Fin K, (p t i - p (t + 1) i) * ℓ t i =
          ∑ i : Fin K, (p t i - p (t + 1) i) * (ℓ t i - G / 2) := by
        have hsub : ∀ i : Fin K, (p t i - p (t + 1) i) * (ℓ t i - G / 2) =
            (p t i - p (t + 1) i) * ℓ t i - (G / 2) * (p t i - p (t + 1) i) := fun i => by ring
        simp_rw [hsub]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hpt.2, hpt1.2,
          sub_self, mul_zero, sub_zero]
      have hlin_le : ∑ i : Fin K, (p t i - p (t + 1) i) * ℓ t i ≤ G * tvDist (p (t + 1)) (p t) := by
        rw [hshift]
        have h1 : ∑ i : Fin K, (p t i - p (t + 1) i) * (ℓ t i - G / 2) ≤
            ∑ i : Fin K, |p (t + 1) i - p t i| * (G / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hb := hbdd t ht_lt i
          have hℓ_abs : |ℓ t i - G / 2| ≤ G / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc (p t i - p (t + 1) i) * (ℓ t i - G / 2)
              ≤ |(p t i - p (t + 1) i) * (ℓ t i - G / 2)| := le_abs_self _
            _ = |p (t + 1) i - p t i| * |ℓ t i - G / 2| := by rw [abs_mul, abs_sub_comm]
            _ ≤ |p (t + 1) i - p t i| * (G / 2) := mul_le_mul_of_nonneg_left hℓ_abs (abs_nonneg _)
        have h2 : ∑ i : Fin K, |p (t + 1) i - p t i| * (G / 2) = G * tvDist (p (t + 1)) (p t) := by
          rw [← Finset.sum_mul]; unfold tvDist; ring
        linarith
      have hkl_lb : 2 * (tvDist (p (t + 1)) (p t)) ^ 2 / η ≤ klDiv (p (t + 1)) (p t) / η :=
        div_le_div_of_nonneg_right hpin hη.le
      have hamgm : G * tvDist (p (t + 1)) (p t) - 2 * (tvDist (p (t + 1)) (p t)) ^ 2 / η ≤
          (η / 8) * G ^ 2 := by
        have hsq_nn : 0 ≤ (2 / η) * (tvDist (p (t + 1)) (p t) - η * G / 4) ^ 2 :=
          mul_nonneg (div_nonneg (by norm_num) hη.le) (sq_nonneg _)
        have hexp : (2 / η) * (tvDist (p (t + 1)) (p t) - η * G / 4) ^ 2 =
            2 * (tvDist (p (t + 1)) (p t)) ^ 2 / η - G * tvDist (p (t + 1)) (p t) + (η / 8) * G ^ 2 := by
          field_simp [hη.ne']; ring
        linarith
      linarith
    have hsplit : ∑ t ∈ Finset.range T, ∑ i : Fin K, (p t i - u i) * ℓ t i =
        (∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i) +
        (∑ t ∈ Finset.range T, ∑ i : Fin K, (p t i - p (t + 1) i) * ℓ t i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have htel : ∑ t ∈ Finset.range T,
        (∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i + klDiv (p (t + 1)) (p t) / η) =
        (klDiv u (p 0) - klDiv u (p T)) / η := by
      have hsum_eq : ∀ t ∈ Finset.range T,
          ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i + klDiv (p (t + 1)) (p t) / η =
          klDiv u (p t) / η - klDiv u (p (t + 1)) / η := by
        intro t ht
        have hstep_id := hd21.1 t (Finset.mem_range.mp ht)
        have hdiv := congrArg (fun x => x / η) hstep_id
        dsimp only at hdiv
        rw [mul_div_cancel_left₀ _ hη.ne'] at hdiv
        field_simp [hη.ne'] at hdiv ⊢
        linarith
      rw [Finset.sum_congr rfl hsum_eq]
      clear hsum_eq hstep_bd hsplit hd21 hp_inv hstep hbdd hT hTpos
      induction T with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]; ring
    have hkl0_le : klDiv u (p 0) ≤ Real.log (K : ℝ) := by
      rw [hp0]
      have hrew : klDiv u (fun _ => 1 / (K : ℝ)) =
          (∑ i : Fin K, u i * Real.log (u i)) + Real.log (K : ℝ) := by
        unfold klDiv
        have hterm : ∀ i : Fin K, u i * Real.log (u i / (1 / (K : ℝ))) =
            u i * Real.log (u i) + u i * Real.log (K : ℝ) := fun i => by
          rw [one_div, div_inv_eq_mul, Real.log_mul (hu_pos i).ne' hKpos.ne']; ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsu, one_mul]
      rw [hrew]
      have hnonpos : ∑ i : Fin K, u i * Real.log (u i) ≤ 0 :=
        Finset.sum_nonpos fun i _ => by
          have hle1 : u i ≤ 1 :=
            le_trans (Finset.single_le_sum (fun j _ => (hu_pos j).le) (Finset.mem_univ i)) hsu.le
          exact mul_nonpos_of_nonneg_of_nonpos (hu_pos i).le (Real.log_nonpos (hu_pos i).le hle1)
      linarith
    have hklT_nn : 0 ≤ klDiv u (p T) := by
      have hpT := hp_inv T le_rfl
      have hle : ∑ i : Fin K, u i * Real.log (p T i / u i) ≤
          ∑ i : Fin K, u i * (p T i / u i - 1) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hpT.1 i) (hu_pos i)))
            (hu_pos i).le
      have hrhs : ∑ i : Fin K, u i * (p T i / u i - 1) = 0 := by
        have : ∀ i : Fin K, u i * (p T i / u i - 1) = p T i - u i := fun i => by
          rw [mul_sub, mul_div_cancel₀ _ (hu_pos i).ne', mul_one]
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, hpT.2, hsu, sub_self]
      have hneg : ∑ i : Fin K, u i * Real.log (p T i / u i) = -klDiv u (p T) := by
        unfold klDiv; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_neg, ← Real.log_inv, inv_div]
      linarith
    have hsum_bd : ∑ t ∈ Finset.range T,
        (∑ i : Fin K, (p t i - p (t + 1) i) * ℓ t i - klDiv (p (t + 1)) (p t) / η) ≤
        (η / 8) * (T : ℝ) * G ^ 2 := by
      calc ∑ t ∈ Finset.range T,
              (∑ i : Fin K, (p t i - p (t + 1) i) * ℓ t i - klDiv (p (t + 1)) (p t) / η)
          ≤ ∑ _t ∈ Finset.range T, (η / 8) * G ^ 2 := Finset.sum_le_sum hstep_bd
        _ = (T : ℝ) * ((η / 8) * G ^ 2) := by simp [Finset.sum_const]
        _ = (η / 8) * (T : ℝ) * G ^ 2 := by ring
    have hcomb : ∑ t ∈ Finset.range T, ∑ i : Fin K, (p t i - u i) * ℓ t i =
        (∑ t ∈ Finset.range T,
          (∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i + klDiv (p (t + 1)) (p t) / η)) +
        (∑ t ∈ Finset.range T,
          (∑ i : Fin K, (p t i - p (t + 1) i) * ℓ t i - klDiv (p (t + 1)) (p t) / η)) := by
      rw [hsplit]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have htel_le : (klDiv u (p 0) - klDiv u (p T)) / η ≤ Real.log (K : ℝ) / η :=
      div_le_div_of_nonneg_right (by linarith) hη.le
    linarith
  · dsimp only
    set ηStar := Real.sqrt (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
    have hpos : 0 < ηStar := Real.sqrt_pos.mpr (by positivity)
    have hsq : ηStar ^ 2 = 8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2) :=
      Real.sq_sqrt (by positivity)
    have heq : Real.log (K : ℝ) / ηStar + (ηStar / 8) * (T : ℝ) * G ^ 2 =
        G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) := by
      have hterm : Real.log (K : ℝ) / ηStar = (ηStar / 8) * (T : ℝ) * G ^ 2 := by
        field_simp [hpos.ne']
        have h1 : ηStar ^ 2 * ((T : ℝ) * G ^ 2) = 8 * Real.log (K : ℝ) := by
          rw [hsq]; field_simp [hTpos.ne', hG.ne']
        linarith
      have hsq_eq : (2 * ((ηStar / 8) * (T : ℝ) * G ^ 2)) ^ 2 =
          (G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2)) ^ 2 := by
        rw [mul_pow G, Real.sq_sqrt (by positivity)]
        calc (2 * ((ηStar / 8) * (T : ℝ) * G ^ 2)) ^ 2
            = ηStar ^ 2 * ((T : ℝ) ^ 2 * G ^ 4 / 16) := by ring
          _ = (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2)) * ((T : ℝ) ^ 2 * G ^ 4 / 16) := by rw [hsq]
          _ = G ^ 2 * ((T : ℝ) * Real.log (K : ℝ) / 2) := by field_simp [hTpos.ne', hG.ne']; ring
      have hnn1 : 0 ≤ 2 * ((ηStar / 8) * (T : ℝ) * G ^ 2) := by positivity
      have hnn2 : 0 ≤ G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) := by positivity
      rw [hterm]; nlinarith
    refine ⟨hpos, heq, fun η' hη' => ?_⟩
    have hsq_min : 0 ≤ (Real.sqrt (Real.log (K : ℝ) / η') -
        Real.sqrt ((η' / 8) * (T : ℝ) * G ^ 2)) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (Real.log (K : ℝ) / η') -
        Real.sqrt ((η' / 8) * (T : ℝ) * G ^ 2)) ^ 2 =
        Real.log (K : ℝ) / η' + (η' / 8) * (T : ℝ) * G ^ 2 -
        2 * Real.sqrt ((Real.log (K : ℝ) / η') * ((η' / 8) * (T : ℝ) * G ^ 2)) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        mul_assoc, ← Real.sqrt_mul (by positivity)]
      ring
    have hprod : 2 * Real.sqrt ((Real.log (K : ℝ) / η') * ((η' / 8) * (T : ℝ) * G ^ 2)) =
        G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) := by
      have hi : (Real.log (K : ℝ) / η') * ((η' / 8) * (T : ℝ) * G ^ 2) =
          (G ^ 2 / 4) * ((T : ℝ) * Real.log (K : ℝ) / 2) := by field_simp [hη'.ne']; ring
      rw [hi, Real.sqrt_mul (by positivity),
        show G ^ 2 / 4 = (G / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      ring
    linarith
  · dsimp only
    set ηStd := Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
    have hpos : 0 < ηStd := Real.sqrt_pos.mpr (by positivity)
    have hsq : ηStd ^ 2 = 2 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2) :=
      Real.sq_sqrt (by positivity)
    have heq : Real.log (K : ℝ) / ηStd + (ηStd / 2) * (T : ℝ) * G ^ 2 =
        G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) := by
      have hterm : Real.log (K : ℝ) / ηStd = (ηStd / 2) * (T : ℝ) * G ^ 2 := by
        field_simp [hpos.ne']
        have h1 : ηStd ^ 2 * ((T : ℝ) * G ^ 2) = 2 * Real.log (K : ℝ) := by
          rw [hsq]; field_simp [hTpos.ne', hG.ne']
        linarith
      have hsq_eq : (2 * ((ηStd / 2) * (T : ℝ) * G ^ 2)) ^ 2 =
          (G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ))) ^ 2 := by
        rw [mul_pow G, Real.sq_sqrt (by positivity)]
        calc (2 * ((ηStd / 2) * (T : ℝ) * G ^ 2)) ^ 2
            = ηStd ^ 2 * ((T : ℝ) ^ 2 * G ^ 4) := by ring
          _ = (2 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2)) * ((T : ℝ) ^ 2 * G ^ 4) := by rw [hsq]
          _ = G ^ 2 * (2 * (T : ℝ) * Real.log (K : ℝ)) := by field_simp [hTpos.ne', hG.ne']
      have hnn1 : 0 ≤ 2 * ((ηStd / 2) * (T : ℝ) * G ^ 2) := by positivity
      have hnn2 : 0 ≤ G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) := by positivity
      rw [hterm]; nlinarith
    refine ⟨hpos, heq, fun η' hη' => ?_⟩
    have hsq_min : 0 ≤ (Real.sqrt (Real.log (K : ℝ) / η') -
        Real.sqrt ((η' / 2) * (T : ℝ) * G ^ 2)) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (Real.log (K : ℝ) / η') -
        Real.sqrt ((η' / 2) * (T : ℝ) * G ^ 2)) ^ 2 =
        Real.log (K : ℝ) / η' + (η' / 2) * (T : ℝ) * G ^ 2 -
        2 * Real.sqrt ((Real.log (K : ℝ) / η') * ((η' / 2) * (T : ℝ) * G ^ 2)) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        mul_assoc, ← Real.sqrt_mul (by positivity)]
      ring
    have hprod : 2 * Real.sqrt ((Real.log (K : ℝ) / η') * ((η' / 2) * (T : ℝ) * G ^ 2)) =
        G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) := by
      have hi : (Real.log (K : ℝ) / η') * ((η' / 2) * (T : ℝ) * G ^ 2) =
          (G / 2) ^ 2 * (2 * (T : ℝ) * Real.log (K : ℝ)) := by field_simp [hη'.ne']
      rw [hi, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring
    linarith

end HedgeRegret

/-! ### 4. Concrete Quantitative Witnesses (`ppo_muon_hedge_o24_witness`) -/

section Witnesses

/-- **O24 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `PPO (ε = 1/5)`: `(1, 2) ↦ 2`, `(3/2, 2) ↦ 12/5`, `(1/2, -2) ↦ -8/5`, `(9/10, 2) ↦ 9/5`;
2. `2 × 2` `Muon` polar optimality (`P = diag(3, 1)`, 90° rotation `U`):
   `(Gᵀ * U).trace = 4 > 0 = (Gᵀ * 1).trace`;
3. `Hedge (K = 4, T = 16, G = 1)`: optimal **`√(8 * log 4)`** (vs standard **`√(32 * log 4)`**)! -/
theorem ppo_muon_hedge_o24_witness :
    (ppoClip 1 (1 / 5) 2 = 2 ∧
     ppoClip (3 / 2) (1 / 5) 2 = 12 / 5 ∧
     ppoClip (1 / 2) (1 / 5) (-2) = -(8 / 5) ∧
     ppoClip (9 / 10) (1 / 5) 2 = 9 / 5) ∧
    (let U : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
     let P : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 0], ![0, 1]]
     let G : Matrix (Fin 2) (Fin 2) ℝ := U * P
     IsPolarDecomp G U P ∧ (Gᵀ * U).trace = 4 ∧ (Gᵀ * 1).trace = 0 ∧
     (∀ X : Matrix (Fin 2) (Fin 2) ℝ, SpecLe X 1 → (Gᵀ * X).trace ≤ 4)) ∧
    (let ηStar := Real.sqrt (8 * Real.log 4 / 16)
     let ηStd := Real.sqrt (2 * Real.log 4 / 16)
     Real.log 4 / ηStar + (ηStar / 8) * 16 = Real.sqrt (8 * Real.log 4) ∧
     Real.log 4 / ηStd + (ηStd / 2) * 16 = Real.sqrt (32 * Real.log 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hp := ppo_clipped_surrogate_trust_region (ε := 1 / 5) (by norm_num) (by norm_num)
    refine ⟨hp.1 2, ?_, ?_, ?_⟩
    · rw [(hp.2.2.2.1 (3 / 2) 2 (by norm_num)).2 (by norm_num)]; norm_num
    · rw [(hp.2.2.2.2.1 (1 / 2) (-2) (by norm_num)).2 (by norm_num)]; norm_num
    · rw [hp.2.2.1 (9 / 10) 2 (by norm_num) (by norm_num)]; norm_num
  · dsimp only
    let U : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 0], ![0, 1]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := U * P
    have hUUT : U * Uᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    have hUTU : Uᵀ * U = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    have hSPD : IsSPD P := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P], fun v hv => ?_⟩
      have hd : dotProduct v (P.mulVec v) = 3 * (v 0) ^ 2 + (v 1) ^ 2 := by
        simp [P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hd]
      by_contra hle; push_neg at hle
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (funext fun i => by fin_cases i <;> assumption)
    have hpol : IsPolarDecomp G U P := ⟨hUUT, hUTU, hSPD, rfl⟩
    have hm := muon_polar_nuclear_duality hpol
    have htrP : P.trace = 4 := by simp [P, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    have htr1 : (Gᵀ * 1).trace = 0 := by
      simp [G, U, P, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨hpol, by rw [hm.2, htrP], htr1, fun X hX => by linarith [hm.1 X hX, htrP]⟩
  · dsimp only
    have hh := hedge_optimal_sqrt_regret (K := 4) (T := 16) (G := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have h1 := hh.2.1.2.1
    have h2 := hh.2.2.2.1
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
    rw [h4, h16] at h1 h2
    simp only [one_pow, mul_one, one_mul] at h1 h2
    exact ⟨by simpa [show (16 : ℝ) * Real.log 4 / 2 = 8 * Real.log 4 by ring] using h1,
      by simpa [show (2 : ℝ) * 16 * Real.log 4 = 32 * Real.log 4 by ring] using h2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
