import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.D23HoeffdingChernoffAndGibbs
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak

/-!
# D24 (`D04 × D22 × D23 × O25 × A24 × M23 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **130th Lean File Milestone!**):
# Multi-Step `Muon` Exponential Spectral Convergence Rate, High-Probability `Attention` Stability Under i.i.d. Score Noise & `RMSNorm-ε` Geometric Radial-Leakage Decay

Couples `O25` (`muon_multistep_spectral_envelope`, `attn_klprox_score_robustness`,
`rmsnorm_eps_leakage_monotone_decay`) with `D23` (`hoeffding_chernoff_tail_and_iid_mgf`):

1. **Multi-Step `Muon` Excess Spectral-Norm Exponential Rate & Ball Entry Time (`muon_excess_spectral_exp_rate`)**:
   - Reusing `O25.muon_multistep_spectral_envelope` and `E08.SpecLe` for ANY rectangular `m × n`,
     `η > 0, lam > 0, η * lam ≤ 1`, and `R₀ ≥ 1 / lam`:
     - Exact excess envelope identity: `env t - 1 / lam = (1 - η * lam) ^ t * (R₀ - 1 / lam)`;
     - Exponential contraction: `SpecLe (W t) (1 / lam + exp (-(t * η * lam)) * (R₀ - 1 / lam))`;
     - Ball entry certificate: `ε > 0 → R₀ - 1 / lam ≤ ε * exp (t * η * lam) → SpecLe (W t) (1 / lam + ε)`!

2. **High-Probability `Attention` Stability Under i.i.d. Averaged Score Noise (`attn_klprox_iid_score_noise_concentration`)**:
   - Composes `O25.attn_klprox_score_robustness` with `D23.hoeffding_chernoff_tail_and_iid_mgf`
     (using per-token score perturbation bound `∀ j, |g j - g' j| ≤ |ξ̄(x)|` so non-constant shifts are covered!).
   - For ANY `T ≥ 1, n ≥ 1, K ≥ 1, d : ℕ`, positive prior `q`, `η > 0`, `‖V j‖ ≤ B`, and i.i.d.
     bounded noise `ξ ∈ [-δ, δ]` (`δ > 0`) with mean `μ`:
     - Good event `|ξ̄(x) - μ| ≤ ε` implies **`‖Δ attnOut‖ ≤ 2 * B * √(η * (|μ| + ε))`**;
     - Bad-event probability **`P_n(ε ≤ |ξ̄ - μ|) ≤ 2 * exp (-n * ε² / (2 * δ²))`**;
     - Good-event probability **`1 - 2 * exp (-n * ε² / (2 * δ²)) ≤ P_n(|ξ̄ - μ| < ε)`**!

3. **`RMSNorm-ε` `O(1/R²)` Tail & Geometric Leakage Decay (`rmsnorm_eps_tail_and_geometric_decay`)**:
   - Over ANY real inner-product space `E` and `ε > 0`:
     - `R > 0 → R ≤ ‖x‖ → ε / (‖x‖² + ε) ≤ ε / R²`;
     - `α > 0 → x ≠ 0 → ∀ t : ℕ, ε / (‖(1 + α)^t • x‖² + ε) < ((1 + α)^(2 * t))⁻¹ * (ε / ‖x‖²)`!

4. **Concrete Quantitative Witnesses (`muon_attn_rms_d24_witness`)**:
   - `Muon` (`λ = 1/2, η = 1/2, R₀ = 4, t = 2`): `env 2 - 2 = 9/8 ≤ 2 * exp (-1/2)`;
   - `Attention + Hoeffding` (`n = 8, K = 2, δ = 1, μ = 0, ε = 1/2, B = 5, η = 1/8`):
     good-event drift **`≤ 5/2`** outside failure probability **`≤ 2 * exp (-1)`**;
   - `ℝ²` `RMSNorm-ε` (`ε = 1/4, x = (3, 4), α = 1, t = 1`): leakage **`1/401 < 1/400`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Multi-Step `Muon` Excess Spectral-Norm Exponential Rate (`O25 × D04`) -/

section MuonExpRate

/-- **D24 Theorem 1 (Multi-Step `Muon` Excess Spectral-Norm Exponential Convergence & Entry Time)**:
Reuses `O25.muon_multistep_spectral_envelope` and `E08.SpecLe` for arbitrary rectangular matrices. -/
theorem muon_excess_spectral_exp_rate {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hR₀ : 1 / lam ≤ R₀) :
    let env : ℕ → ℝ := fun t => (1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam
    (∀ t : ℕ, env t - 1 / lam = (1 - η * lam) ^ t * (R₀ - 1 / lam)) ∧
    (∀ t : ℕ, SpecLe (W t) (1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam))) ∧
    (∀ t : ℕ, ∀ ε : ℝ, 0 < ε →
      R₀ - 1 / lam ≤ ε * Real.exp ((t : ℝ) * (η * lam)) →
      SpecLe (W t) (1 / lam + ε)) := by
  intro env
  have henv := (muon_multistep_spectral_envelope W U hη hlam hηlam hW0 hU hstep).1
  have h1m_nn : 0 ≤ 1 - η * lam := by linarith
  have hdiff_nn : 0 ≤ R₀ - 1 / lam := by linarith
  have hid : ∀ t : ℕ, env t - 1 / lam = (1 - η * lam) ^ t * (R₀ - 1 / lam) := by
    intro t; dsimp only [env]; field_simp [hlam.ne']; ring
  have hpow_exp : ∀ t : ℕ, (1 - η * lam) ^ t ≤ Real.exp (-((t : ℝ) * (η * lam))) := by
    intro t
    have h1 : 1 - η * lam ≤ Real.exp (-(η * lam)) := by
      have := Real.add_one_le_exp (-(η * lam)); linarith
    calc (1 - η * lam) ^ t
        ≤ (Real.exp (-(η * lam))) ^ t := pow_le_pow_left₀ h1m_nn h1 t
      _ = Real.exp ((t : ℝ) * (-(η * lam))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-((t : ℝ) * (η * lam))) := by ring_nf
  have hexp_spec : ∀ t : ℕ,
      SpecLe (W t) (1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)) := by
    intro t
    have hle : env t ≤ 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam) := by
      have hmul := mul_le_mul_of_nonneg_right (hpow_exp t) hdiff_nn
      linarith [hid t]
    exact specLe_mono (henv t) hle
  refine ⟨hid, hexp_spec, fun t ε _hε hcond => ?_⟩
  have hle : 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam) ≤ 1 / lam + ε := by
    have hmul := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * (η * lam)))).le
    have hcancel : Real.exp (-((t : ℝ) * (η * lam))) * (ε * Real.exp ((t : ℝ) * (η * lam))) = ε := by
      calc Real.exp (-((t : ℝ) * (η * lam))) * (ε * Real.exp ((t : ℝ) * (η * lam)))
          = ε * (Real.exp (-((t : ℝ) * (η * lam))) * Real.exp ((t : ℝ) * (η * lam))) := by ring
        _ = ε * Real.exp (-((t : ℝ) * (η * lam)) + (t : ℝ) * (η * lam)) := by rw [← Real.exp_add]
        _ = ε := by simp
    linarith
  exact specLe_mono (hexp_spec t) hle

end MuonExpRate

/-! ### 2. High-Probability `Attention` Stability Under i.i.d. Score Noise (`O25 × D23 × A24`) -/

section AttnHoeffding

/-- **D24 Theorem 2 (High-Probability `Attention` Output Stability Under i.i.d. Averaged Score Noise)**:
Composes `O25.attn_klprox_score_robustness` with `D23.hoeffding_chernoff_tail_and_iid_mgf`. -/
theorem attn_klprox_iid_score_noise_concentration {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin T → ℝ, (∀ j, |g j - g' j| ≤ |ξbar x|) →
        ‖(∑ j : Fin T, klProxDist q g η j • V j) -
          (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
          2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) := by
  intro μ ξbar
  have hgood : ∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin T → ℝ, (∀ j, |g j - g' j| ≤ |ξbar x|) →
        ‖(∑ j : Fin T, klProxDist q g η j • V j) -
          (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
          2 * B * Real.sqrt (η * (|μ| + ε)) := by
    intro x hx g' hg'
    have hbound : |ξbar x| ≤ |μ| + ε := by
      have htri : |ξbar x| = |(ξbar x - μ) + μ| := by ring_nf
      rw [htri]
      exact le_trans (abs_add_le _ _) (by linarith)
    have hdiff : ∀ j : Fin T, |g j - g' j| ≤ |μ| + ε := fun j => le_trans (hg' j) hbound
    exact attn_klprox_score_robustness hT q g g' V η (|μ| + ε) B hq hη hdiff hV
  have htail0 := (hoeffding_chernoff_tail_and_iid_mgf hK hn p ξ (-δ) δ ε hp hsp (by linarith) hξ hε).2.2.2
  have hexp_eq : -2 * (n : ℝ) * ε ^ 2 / (δ - -δ) ^ 2 = -(n : ℝ) * ε ^ 2 / (2 * δ ^ 2) := by
    field_simp [hδ.ne']; ring
  have htail : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) := by
    rwa [hexp_eq] at htail0
  have htot : ∑ x : Fin n → Fin K, ∏ k : Fin n, p (x k) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin K) => p i)]
    simp [hsp]
  have hpart : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k)) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Fin K => |ξbar x - μ| < ε) (fun x => ∏ k : Fin n, p (x k))
    have hfilt : Finset.univ.filter (fun x : Fin n → Fin K => ¬ |ξbar x - μ| < ε) =
        Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|) := by
      ext x; simp [not_lt]
    rw [hfilt, htot] at h
    exact h
  exact ⟨hgood, htail, by linarith⟩

end AttnHoeffding

/-! ### 3. `RMSNorm-ε` `O(1/R²)` Tail & Geometric Radial-Leakage Decay (`O25 × A24`) -/

section RMSGeomDecay

/-- **D24 Theorem 3 (`RMSNorm-ε` `O(1/R²)` Tail & Strict Geometric Leakage Decay)**:
Over ANY real inner-product space `E` and `ε > 0`. -/
theorem rmsnorm_eps_tail_and_geometric_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ R : ℝ, 0 < R → ∀ x : E, R ≤ ‖x‖ → ε / (‖x‖ ^ 2 + ε) ≤ ε / R ^ 2) ∧
    (∀ α : ℝ, 0 < α → ∀ x : E, x ≠ 0 → ∀ t : ℕ,
      ε / (‖((1 + α) ^ t) • x‖ ^ 2 + ε) < ((1 + α) ^ (2 * t))⁻¹ * (ε / ‖x‖ ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro R hR x hx
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    have hle : R ^ 2 ≤ ‖x‖ ^ 2 + ε := by nlinarith [norm_nonneg x]
    exact div_le_div_of_nonneg_left hε.le hR2 hle
  · intro α hα x hx t
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ha_pos : 0 < 1 + α := by linarith
    have hpow_pos : 0 < (1 + α) ^ t := pow_pos ha_pos t
    have hnorm_sq : ‖((1 + α) ^ t) • x‖ ^ 2 = (1 + α) ^ (2 * t) * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hpow_pos.le, mul_pow, ← pow_mul, mul_comm t 2]
    have hden1 : 0 < (1 + α) ^ (2 * t) * ‖x‖ ^ 2 := mul_pos (pow_pos ha_pos (2 * t)) (sq_pos_of_pos hnx)
    have hlt : ε / ((1 + α) ^ (2 * t) * ‖x‖ ^ 2 + ε) < ε / ((1 + α) ^ (2 * t) * ‖x‖ ^ 2) :=
      div_lt_div_of_pos_left hε hden1 (by linarith)
    rw [hnorm_sq]
    have hrhs : ε / ((1 + α) ^ (2 * t) * ‖x‖ ^ 2) = ((1 + α) ^ (2 * t))⁻¹ * (ε / ‖x‖ ^ 2) := by
      field_simp [hden1.ne']
    rwa [← hrhs]

end RMSGeomDecay

/-! ### 4. Concrete Quantitative Witnesses (`muon_attn_rms_d24_witness`) -/

section Witnesses

/-- **D24 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `Muon` (`λ = 1/2, η = 1/2, R₀ = 4, t = 2`): `env 2 - 2 = 9/8 ≤ 2 * exp (-1/2)`;
2. `Attention + Hoeffding` (`n = 8, K = 2, δ = 1, μ = 0, ε = 1/2, B = 5, η = 1/8`):
   good-event drift **`≤ 5/2`** outside failure probability **`≤ 2 * exp (-1)`**;
3. `ℝ²` `RMSNorm-ε` (`ε = 1/4, x = (3, 4), α = 1, t = 1`): **`1/401 < 1/400`**! -/
theorem muon_attn_rms_d24_witness :
    (let env : ℕ → ℝ := fun t => (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t * 4 +
       (1 - (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t) / (1 / 2)
     env 2 - 2 = 9 / 8 ∧ env 2 - 2 ≤ 2 * Real.exp (-(1 / 2 : ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 2 → ℝ, (∀ j, |![(0 : ℝ), 0] j - g' j| ≤ |ξbar x|) →
         ‖(∑ j : Fin 2, klProxDist q ![0, 0] (1 / 8) j • V j) -
           (∑ j : Fin 2, klProxDist q g' (1 / 8) j • V j)‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     (1 / 4 : ℝ) / (‖((1 + 1 : ℝ) ^ 1) • x‖ ^ 2 + 1 / 4) = 1 / 401 ∧
     (1 / 4 : ℝ) / (‖((1 + 1 : ℝ) ^ 1) • x‖ ^ 2 + 1 / 4) < ((1 + 1 : ℝ) ^ 2)⁻¹ * ((1 / 4 : ℝ) / ‖x‖ ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨by norm_num, ?_⟩
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    have h2 : (9 / 16 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      calc (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp ((2 : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (-(1 / 2 : ℝ)) := by norm_num
    linarith
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ξ : Fin 2 → ℝ := ![-1, 1]
    have hV : ∀ j : Fin 2, ‖V j‖ ≤ 5 := fun j => by
      have hsq : ‖V j‖ ^ 2 = 25 := by
        fin_cases j <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V j)]
    have hμ : ∑ i : Fin 2, p i * ξ i = 0 := by rw [Fin.sum_univ_two]; norm_num [p, ξ]
    have hconc := attn_klprox_iid_score_noise_concentration (T := 2) (d := 2) (n := 8) (K := 2)
      (by norm_num) (by norm_num) (by norm_num)
      q ![0, 0] V p ξ (1 / 8) 1 (1 / 2) 5
      (fun j => by fin_cases j <;> norm_num [q]) (by norm_num) hV
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_two]; norm_num [p])
      (by norm_num)
      (fun i => by fin_cases i <;> norm_num [ξ])
      (by norm_num)
    refine ⟨?_, ?_⟩
    · intro x hx g' hg'
      have hx' : |(∑ k : Fin 8, ξ (x k)) / (8 : ℝ) - ∑ i : Fin 2, p i * ξ i| ≤ 1 / 2 := by
        rw [hμ, sub_zero]; exact hx
      have h := hconc.1 x hx' g' hg'
      rw [hμ, abs_zero, zero_add] at h
      have hs : Real.sqrt ((1 / 8 : ℝ) * (1 / 2)) = 1 / 4 := by
        rw [show (1 / 8 : ℝ) * (1 / 2) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs] at h; linarith
    · have htail := hconc.2.1
      rw [hμ] at htail
      have hexp : -((8 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -1 := by norm_num
      rw [hexp] at htail
      simp_rw [sub_zero] at htail
      exact htail
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
    have hx : ‖x‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e]; norm_num
    have h2x : ‖((1 + 1 : ℝ) ^ 1) • x‖ ^ 2 = 100 := by
      rw [norm_smul, mul_pow, hx]; norm_num
    rw [h2x, hx]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
