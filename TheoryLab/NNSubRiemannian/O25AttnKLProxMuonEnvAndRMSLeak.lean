import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble
import TheoryLab.NNSubRiemannian.M23PerplexityTempTVDriftAndUnified
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx

/-!
# O25 (`O02 × O15 × O18 × O20 × O23 × O24 × A24 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# `Attention` Robustness Under `KL-Prox` Score Noise, Multi-Step `Muon` Spectral-Norm Absorbing Ball & `RMSNorm-ε` Radial-Leakage Monotone Decay

Couples `A24` (`smaxAttnOut`, `rmsnorm_eps_contraction_and_leakage`), `M23` (`boltzmann_klprox_tv_drift`),
`O20` (`klProxDist`), and `E08` (`SpecLe`):

1. **`Attention` Output Stability Under Perturbed `Boltzmann / KL-Prox` Scores (`attn_klprox_score_robustness`)**:
   - Composes `A24.attn_convex_hull_value_and_tv_sensitivity` with `M23.boltzmann_klprox_tv_drift`.
   - For ANY `T ≥ 1, d : ℕ`, strictly positive prior `q` (normalization NOT needed!), `η > 0`,
     values `‖V j‖ ≤ B`, and score noise `∀ j, |g j - g' j| ≤ δ`:
     **`‖∑ j, klProxDist q g η j • V j - ∑ j, klProxDist q g' η j • V j‖ ≤ 2 * B * √(η * δ)`**!

2. **Multi-Step `Muon` `Momentum + Polar` Spectral-Norm Envelope & `1 / λ` Absorbing Ball (`muon_multistep_spectral_envelope`)**:
   - Reuses `E08.SpecLe` and `E08.specLe_iff_sqrt`.
   - For ANY rectangular matrix dimensions `m, n`, `η > 0, λ > 0, η * λ ≤ 1`, initial bound
     `SpecLe (W 0) R₀`, and updates `W (t + 1) = (1 - η * λ) • W t + η • U t` with `SpecLe (U t) 1`:
     - Exact finite-`t` spectral envelope:
       **`SpecLe (W t) ((1 - η * λ) ^ t * R₀ + (1 - (1 - η * λ) ^ t) / λ)`**;
     - Step-size-independent invariant ball:
       **`R₀ ≤ 1 / λ → ∀ t, SpecLe (W t) (1 / λ)`**!

3. **`RMSNorm-ε` Radial-Leakage Monotone Decay (`rmsnorm_eps_leakage_monotone_decay`)**:
   - Composes `A24.rmsnorm_eps_contraction_and_leakage`: for ANY real inner-product space `E`, `ε > 0`,
     and `x, y : E`:
     - Strict leakage bounds: **`0 < ε / (‖x‖² + ε) ∧ (x ≠ 0 → ε / (‖x‖² + ε) < 1)`**;
     - Exact norm monotonicity: **`‖x‖ ≤ ‖y‖ → ε / (‖y‖² + ε) ≤ ε / (‖x‖² + ε)`** (strict when `‖x‖ < ‖y‖`);
     - Coupled exact radial derivative `HasDerivAt (t ↦ rmsNormEpsVec ε ((1 + t) • x)) ((ε / (‖x‖² + ε)) • rmsNormEpsVec ε x) 0`!

4. **Concrete Quantitative Witnesses (`attn_muon_rmsnorm_o25_witness`)**:
   - `T = 2, d = 2, B = 5, η = 1/8, δ = 2 → ‖Δ attnOut‖ ≤ 5` (strictly `< 2 B = 10`!);
   - `2 × 2` `Muon` (`λ = 1/2, η = 1/2, R₀ = 4`): `t = 0 → 4`, `t = 1 → 7/2`, `t = 2 → 25/8` strictly decreasing toward `2`!
   - `ℝ²` `ε = 1/4`: leakage drops strictly `1/101` (`x = (3, 4), ‖x‖ = 5`) `→ 1/401` (`y = (6, 8), ‖y‖ = 10`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Attention` Output Stability Under `KL-Prox` Score Noise (`A24 × M23`) -/

section AttnKLProx

private lemma klProxDist_eq_smaxVec {T : ℕ} (q g : Fin T → ℝ) (η : ℝ) (hq : ∀ j, 0 < q j) :
    klProxDist q g η = smaxVec (fun j => Real.log (q j) - η * g j) := by
  funext j; unfold klProxDist klProxZ smaxVec
  have hterm : ∀ k : Fin T, Real.exp (Real.log (q k) - η * g k) = q k * Real.exp (-η * g k) := by
    intro k
    rw [show Real.log (q k) - η * g k = Real.log (q k) + (-η * g k) by ring, Real.exp_add,
      Real.exp_log (hq k)]
  simp_rw [hterm]

/-- **O25 Theorem 1 (`Attention` Output Stability Under Perturbed `KL-Prox` Scores)**:
Composes `A24.attn_convex_hull_value_and_tv_sensitivity` with `M23.boltzmann_klprox_tv_drift`. -/
theorem attn_klprox_score_robustness {T d : ℕ} (hT : 1 ≤ T)
    (q g g' : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d)) (η δ B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hdiff : ∀ j, |g j - g' j| ≤ δ)
    (hV : ∀ j, ‖V j‖ ≤ B) :
    ‖(∑ j : Fin T, klProxDist q g η j • V j) - (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
      2 * B * Real.sqrt (η * δ) := by
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (V ⟨0, by omega⟩)) (hV ⟨0, by omega⟩)
  have h1 := klProxDist_eq_smaxVec q g η hq
  have h2 := klProxDist_eq_smaxVec q g' η hq
  have ha24 := (attn_convex_hull_value_and_tv_sensitivity hT
    (fun j => Real.log (q j) - η * g j) (fun j => Real.log (q j) - η * g' j) V V B 0
    hV (fun j => by simp)).2.2.1
  unfold smaxAttnOut at ha24
  rw [← h1, ← h2] at ha24
  have hm23 := (boltzmann_klprox_tv_drift hT q g g' η δ hq hη hdiff).2.2.1
  exact le_trans ha24 (mul_le_mul_of_nonneg_left hm23 (by linarith))

end AttnKLProx

/-! ### 2. Multi-Step `Muon` `Momentum + Polar` Spectral-Norm Envelope (`E08 × O24`) -/

section MuonEnvelope

private lemma specLe_add_smul {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} {a b α β : ℝ}
    (hA : SpecLe A a) (hB : SpecLe B b) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    SpecLe (α • A + β • B) (α * a + β * b) := by
  rw [specLe_iff_sqrt] at hA hB ⊢
  refine ⟨by nlinarith [hA.1, hB.1], fun v => ?_⟩
  have hsq_nn : ∀ x : m → ℝ, 0 ≤ dotProduct x x := dotProduct_self_nonneg
  have htri : ∀ x y : m → ℝ,
      Real.sqrt (dotProduct (x + y) (x + y)) ≤
        Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y) := by
    intro x y
    have hcs : (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
      simpa [dotProduct, sq] using h
    have hcross : dotProduct x y ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
      have hr_nn : 0 ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by positivity
      have hr_sq : (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 =
          dotProduct x x * dotProduct y y := by
        rw [mul_pow, Real.sq_sqrt (hsq_nn x), Real.sq_sqrt (hsq_nn y)]
      nlinarith
    have hexp : dotProduct (x + y) (x + y) = dotProduct x x + 2 * dotProduct x y + dotProduct y y := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
    have hsq_le : dotProduct (x + y) (x + y) ≤
        (Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (hsq_nn x), Real.sq_sqrt (hsq_nn y)]; linarith
    calc Real.sqrt (dotProduct (x + y) (x + y))
        ≤ Real.sqrt ((Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y) := Real.sqrt_sq (by positivity)
  have hsm : ∀ (c : ℝ) (x : m → ℝ), 0 ≤ c →
      Real.sqrt (dotProduct (c • x) (c • x)) = c * Real.sqrt (dotProduct x x) := by
    intro c x hc
    have h1 : dotProduct (c • x) (c • x) = c ^ 2 * dotProduct x x := by
      simp [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hmul_eq : (α • A + β • B).mulVec v = α • (A.mulVec v) + β • (B.mulVec v) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [hmul_eq]
  calc Real.sqrt (dotProduct (α • A.mulVec v + β • B.mulVec v) (α • A.mulVec v + β • B.mulVec v))
      ≤ Real.sqrt (dotProduct (α • A.mulVec v) (α • A.mulVec v)) +
        Real.sqrt (dotProduct (β • B.mulVec v) (β • B.mulVec v)) := htri _ _
    _ = α * Real.sqrt (dotProduct (A.mulVec v) (A.mulVec v)) +
        β * Real.sqrt (dotProduct (B.mulVec v) (B.mulVec v)) := by rw [hsm α _ hα, hsm β _ hβ]
    _ ≤ α * (a * Real.sqrt (dotProduct v v)) + β * (b * Real.sqrt (dotProduct v v)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hA.2 v) hα) (mul_le_mul_of_nonneg_left (hB.2 v) hβ)
    _ = (α * a + β * b) * Real.sqrt (dotProduct v v) := by ring

/-- **O25 Theorem 2 (Multi-Step `Muon` `Momentum + Polar` Spectral Envelope & `1 / λ` Absorbing Ball)**:
Reusing `E08.SpecLe` for arbitrary rectangular matrices `m × n`. -/
theorem muon_multistep_spectral_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t) :
    (∀ t : ℕ, SpecLe (W t) ((1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam)) ∧
    (R₀ ≤ 1 / lam → ∀ t : ℕ, SpecLe (W t) (1 / lam)) := by
  have h1m_nn : 0 ≤ 1 - η * lam := by linarith
  have henv : ∀ t : ℕ,
      SpecLe (W t) ((1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam) := by
    intro t
    induction t with
    | zero => simpa using hW0
    | succ k ih =>
      rw [hstep k]
      have hcomb := specLe_add_smul ih (hU k) h1m_nn hη.le
      have hval : (1 - η * lam) * ((1 - η * lam) ^ k * R₀ + (1 - (1 - η * lam) ^ k) / lam) + η * 1 =
          (1 - η * lam) ^ (k + 1) * R₀ + (1 - (1 - η * lam) ^ (k + 1)) / lam := by
        field_simp [hlam.ne']; ring
      rwa [hval] at hcomb
  refine ⟨henv, fun hR₀ t => ?_⟩
  have hpow_nn : 0 ≤ (1 - η * lam) ^ t := pow_nonneg h1m_nn t
  have hle : (1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam ≤ 1 / lam := by
    have hmul := mul_le_mul_of_nonneg_left hR₀ hpow_nn
    have heq : (1 - η * lam) ^ t * (1 / lam) + (1 - (1 - η * lam) ^ t) / lam = 1 / lam := by
      field_simp [hlam.ne']; ring
    linarith
  exact specLe_mono (henv t) hle

end MuonEnvelope

/-! ### 3. `RMSNorm-ε` Radial-Leakage Monotone Decay (`A24`) -/

section RMSLeakage

/-- **O25 Theorem 3 (`RMSNorm-ε` Exact Radial-Leakage Strict Bounds & Norm Monotonicity)**:
Reusing `A24.rmsnorm_eps_contraction_and_leakage` over ANY real inner-product space `E`. -/
theorem rmsnorm_eps_leakage_monotone_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ x : E, 0 < ε / (‖x‖ ^ 2 + ε) ∧ (x ≠ 0 → ε / (‖x‖ ^ 2 + ε) < 1)) ∧
    (∀ x y : E, ‖x‖ ≤ ‖y‖ → ε / (‖y‖ ^ 2 + ε) ≤ ε / (‖x‖ ^ 2 + ε)) ∧
    (∀ x y : E, ‖x‖ < ‖y‖ → ε / (‖y‖ ^ 2 + ε) < ε / (‖x‖ ^ 2 + ε)) ∧
    (∀ x : E, HasDerivAt (fun t : ℝ => rmsNormEpsVec ε ((1 + t) • x))
      ((ε / (‖x‖ ^ 2 + ε)) • rmsNormEpsVec ε x) 0) := by
  refine ⟨?_, ?_, ?_, (rmsnorm_eps_contraction_and_leakage hε).2.1⟩
  · intro x
    have hd : 0 < ‖x‖ ^ 2 + ε := by positivity
    refine ⟨div_pos hε hd, fun hx => ?_⟩
    have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    exact (div_lt_one hd).mpr (by linarith)
  · intro x y hxy
    have hdx : 0 < ‖x‖ ^ 2 + ε := by positivity
    have hle : ‖x‖ ^ 2 + ε ≤ ‖y‖ ^ 2 + ε := by nlinarith [norm_nonneg x, norm_nonneg y]
    exact div_le_div_of_nonneg_left hε.le hdx hle
  · intro x y hxy
    have hdx : 0 < ‖x‖ ^ 2 + ε := by positivity
    have hlt : ‖x‖ ^ 2 + ε < ‖y‖ ^ 2 + ε := by nlinarith [norm_nonneg x, norm_nonneg y]
    exact div_lt_div_of_pos_left hε hdx hlt

end RMSLeakage

/-! ### 4. Concrete Quantitative Witnesses (`attn_muon_rmsnorm_o25_witness`) -/

section Witnesses

/-- **O25 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `T = 2, d = 2, B = 5, η = 1/8, δ = 2`: `‖Δ attnOut‖ ≤ 5` (strictly `< 2 B = 10`!);
2. `Muon` (`λ = 1/2, η = 1/2, R₀ = 4`): envelope shrinks `4 → 7/2 → 25/8` toward `2`;
3. `ℝ²` `ε = 1/4`: leakage drops strictly `1/101` (`x = (3, 4)`) `→ 1/401` (`y = (6, 8)`)! -/
theorem attn_muon_rmsnorm_o25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     ‖(∑ j : Fin 2, klProxDist q ![0, 0] (1 / 8) j • V j) -
       (∑ j : Fin 2, klProxDist q ![0, 2] (1 / 8) j • V j)‖ ≤ 5) ∧
    (let env : ℕ → ℝ := fun t => (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t * 4 +
       (1 - (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t) / (1 / 2)
     env 0 = 4 ∧ env 1 = 7 / 2 ∧ env 2 = 25 / 8 ∧ env 2 < env 1 ∧ env 1 < env 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     let y : EuclideanSpace ℝ (Fin 2) := e ![6, 8]
     (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4) = 1 / 101 ∧
     (1 / 4 : ℝ) / (‖y‖ ^ 2 + 1 / 4) = 1 / 401 ∧
     (1 / 4 : ℝ) / (‖y‖ ^ 2 + 1 / 4) < (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
    have hV : ∀ j : Fin 2, ‖V j‖ ≤ 5 := fun j => by
      have hsq : ‖V j‖ ^ 2 = 25 := by
        fin_cases j <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V j)]
    have h := attn_klprox_score_robustness (T := 2) (d := 2) (by norm_num)
      q ![0, 0] ![0, 2] V (1 / 8) 2 5
      (fun j => by fin_cases j <;> norm_num [q]) (by norm_num)
      (fun j => by fin_cases j <;> norm_num) hV
    have hs : Real.sqrt ((1 / 8 : ℝ) * 2) = 1 / 2 := by
      rw [show (1 / 8 : ℝ) * 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs] at h; linarith
  · dsimp only; norm_num
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
    let y : EuclideanSpace ℝ (Fin 2) := e ![6, 8]
    have hx : ‖x‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e]; norm_num
    have hy : ‖y‖ ^ 2 = 100 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y, e]; norm_num
    rw [hx, hy]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
