import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak

/-!
# M25 (`M22 × M23 × M24 × A24 × O25 × D24` | Deepens `M-1`, `M-4`, `M-5` — closes Round 16):
# `PAC` Attention Score-Noise Sample Complexity, Logarithmic `Muon` Ball-Entry Scaling & Unified Round-16 Production Stability Certificate

Closes Round 16 (`A24 → O25 → D24 → M25`) by coupling all 4 Round-16 modules:

1. **`PAC`-Style Sample Complexity for `Attention` Score-Noise Tolerance (`pac_attn_score_noise_sample_complexity`)**:
   - Composes `D24.attn_klprox_iid_score_noise_concentration`: for ANY `T ≥ 1, n ≥ 1, K ≥ 1, d : ℕ`,
     positive prior `q`, `η > 0`, `‖V j‖ ≤ B`, bounded noise `ξ ∈ [-δ, δ]` (`δ > 0`) with mean `μ`,
     tolerance `ε > 0`, failure budget `γ ∈ (0, 1)`, and `2 * δ² * log (2 / γ) / ε² ≤ n`:
     - Good event `|ξ̄(x) - μ| ≤ ε` gives **`‖Δ attnOut‖ ≤ 2 * B * √(η * (|μ| + ε))`**;
     - Bad-event probability **`≤ γ`**, good-event probability **`≥ 1 - γ`**!

2. **Logarithmic `Muon` Ball-Entry Step Complexity Law (`muon_log_ball_entry_scaling`)**:
   - Composes `D24.muon_excess_spectral_exp_rate`: for ANY rectangular `m × n`,
     `η > 0, lam > 0, η * lam ≤ 1`, `R₀ > 1 / lam`, and `ε > 0`:
     - For ALL `t : ℕ` with **`log ((R₀ - 1 / lam) / ε) / (η * lam) ≤ t`**, **`SpecLe (W t) (1 / lam + ε)`**!

3. **Unified Round-16 End-to-End Stability Certificate (`unified_round16_stability_certificate`)**:
   - Directly couples `A24.causal_softmax_isolation_and_shift`,
     `O25.muon_multistep_spectral_envelope`,
     `D24.rmsnorm_eps_tail_and_geometric_decay`, and
     `M24.pac_finite_class_sample_complexity`!

4. **Concrete Quantitative Witnesses (`pac_muon_unified_m25_witness`)**:
   - `δ = 1, ε = 1/2, γ = 1/10 → n = 24` satisfies `2 * δ² * log (2 / γ) / ε² ≤ 24` (via `Real.exp_one_gt_d9`, proving `20 ≤ exp 3`);
   - `Muon` (`λ = 1/2, η = 1/2, R₀ = 4, ε = 1/2`) → `t = 6` achieves `SpecLe (W 6) (5/2)` (proving `4 ≤ exp (3/2)`);
   - `ℝ²` `RMSNorm-ε` (`ε = 1/4, R = 5`) tail `≤ 1 / 100`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `PAC` Sample Complexity for `Attention` Score-Noise Tolerance (`D24 × M24`) -/

section PACAttn

/-- **M25 Theorem 1 (`PAC`-Style Sample Complexity for `Attention` Score-Noise Tolerance)**:
Composes `D24.attn_klprox_iid_score_noise_concentration` to yield explicit `O(δ² log(2 / γ) / ε²)`
sample complexity guaranteeing `‖Δ attnOut‖ ≤ 2 B √(η (|μ| + ε))` with probability `≥ 1 - γ`. -/
theorem pac_attn_score_noise_sample_complexity {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε γ B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ)
    (hε : 0 < ε) (hγ0 : 0 < γ) (_hγ1 : γ < 1)
    (hsamp : 2 * δ ^ 2 * Real.log (2 / γ) / ε ^ 2 ≤ (n : ℝ)) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin T → ℝ, (∀ j, |g j - g' j| ≤ |ξbar x|) →
        ‖(∑ j : Fin T, klProxDist q g η j • V j) -
          (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
          2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ γ) ∧
    (1 - γ ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) := by
  intro μ ξbar
  have hd24 := attn_klprox_iid_score_noise_concentration hT hn hK q g V p ξ η δ ε B
    hq hη hV hp hsp hδ hξ hε
  have hmul : 2 * δ ^ 2 * Real.log (2 / γ) ≤ (n : ℝ) * ε ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hsamp
    linarith
  have hexp_arg : -(n : ℝ) * ε ^ 2 / (2 * δ ^ 2) ≤ Real.log (γ / 2) := by
    have hlog_eq : Real.log (γ / 2) = -Real.log (2 / γ) := by
      rw [Real.log_div hγ0.ne' (by norm_num), Real.log_div (by norm_num) hγ0.ne']; ring
    rw [hlog_eq]
    have hden : 0 < 2 * δ ^ 2 := by positivity
    have hdiv : Real.log (2 / γ) ≤ (n : ℝ) * ε ^ 2 / (2 * δ ^ 2) :=
      (le_div_iff₀ hden).mpr (by linarith)
    have hrhs : -((n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) = -(n : ℝ) * ε ^ 2 / (2 * δ ^ 2) := by ring
    linarith
  have h2exp : 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤ γ := by
    calc 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))
        ≤ 2 * Real.exp (Real.log (γ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
      _ = 2 * (γ / 2) := by rw [Real.exp_log (by linarith)]
      _ = γ := by ring
  exact ⟨hd24.1, le_trans hd24.2.1 h2exp, by linarith [hd24.2.2]⟩

end PACAttn

/-! ### 2. Logarithmic `Muon` Ball-Entry Step Complexity Law (`D24 × O25`) -/

section MuonLogEntry

/-- **M25 Theorem 2 (Logarithmic `Muon` Ball-Entry Step Complexity Law)**:
Composes `D24.muon_excess_spectral_exp_rate` for arbitrary rectangular matrices `m × n`. -/
theorem muon_log_ball_entry_scaling {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hR₀ : 1 / lam < R₀) (hε : 0 < ε) :
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε) / (η * lam) ≤ (t : ℝ) →
      SpecLe (W t) (1 / lam + ε) := by
  intro t ht
  have hrate := (muon_excess_spectral_exp_rate W U hη hlam hηlam hW0 hU hstep hR₀.le).2.2
  have hlog_le : Real.log ((R₀ - 1 / lam) / ε) ≤ (t : ℝ) * (η * lam) :=
    (div_le_iff₀ (mul_pos hη hlam)).mp ht
  have hdiv_le : (R₀ - 1 / lam) / ε ≤ Real.exp ((t : ℝ) * (η * lam)) := by
    calc (R₀ - 1 / lam) / ε
        = Real.exp (Real.log ((R₀ - 1 / lam) / ε)) :=
          (Real.exp_log (div_pos (by linarith) hε)).symm
      _ ≤ Real.exp ((t : ℝ) * (η * lam)) := Real.exp_le_exp.mpr hlog_le
  have hcond : R₀ - 1 / lam ≤ ε * Real.exp ((t : ℝ) * (η * lam)) := by
    have := (div_le_iff₀ hε).mp hdiv_le; linarith
  exact hrate t ε hε hcond

end MuonLogEntry

/-! ### 3. Unified Round-16 End-to-End Stability Certificate (`A24 × O25 × D24 × M24`) -/

section UnifiedRound16

/-- **M25 Theorem 3 (Unified Round-16 `Causal-Attention × Muon × RMSNorm-ε × PAC` Certificate)**:
Simultaneously certifies zero future-token leakage, invariant `1/λ` `Muon` absorbing ball,
`O(1/R²)` `RMSNorm-ε` radial-leakage tail decay, and finite-class `PAC` generalization. -/
theorem unified_round16_stability_certificate
    {T d H K n : ℕ} {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z z' : Fin T → ℝ) (V V' : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T)
    (hz_past : ∀ j : Fin T, j ≤ i → z' j = z j) (hV_past : ∀ j : Fin T, j ≤ i → V' j = V j)
    (W U : ℕ → Matrix m₁ m₂ ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    {ε_rms R : ℝ} (hε_rms : 0 < ε_rms) (hR : 0 < R) (x_rms : E) (hx_rms : R ≤ ‖x_rms‖)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p : Fin K → ℝ) (ℓ : Fin H → Fin K → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp : ∀ k, 0 < p k) (hsp : ∑ k : Fin K, p k = 1)
    (hab : a < b) (hℓ : ∀ h k, a ≤ ℓ h k ∧ ℓ h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H : ℝ)) + Real.log (1 / δ_pac)) / (2 * ε_pac ^ 2) ≤ (n : ℝ)) :
    (causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i) ∧
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (ε_rms / (‖x_rms‖ ^ 2 + ε_rms) ≤ ε_rms / R ^ 2) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
        ∃ h : Fin H, ε_pac ≤ |(∑ j : Fin n, ℓ h (x j)) / (n : ℝ) - ∑ k : Fin K, p k * ℓ h k|),
      ∏ j : Fin n, p (x j) ≤ δ_pac) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (causal_softmax_isolation_and_shift z V i).2.2.2.1 z' V' hz_past hV_past
  · exact (muon_multistep_spectral_envelope W U hη hlam hηlam hW0 hU hstep).2 hR₀
  · exact (rmsnorm_eps_tail_and_geometric_decay hε_rms).1 R hR x_rms hx_rms
  · exact (pac_finite_class_sample_complexity hH hK hn p ℓ a b ε_pac δ_pac
      hp hsp hab hℓ hε_pac hδ0 hδ1 hsamp).2

end UnifiedRound16

/-! ### 4. Concrete Quantitative Witnesses (`pac_muon_unified_m25_witness`) -/

section Witnesses

/-- **M25 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `δ = 1, ε = 1/2, γ = 1/10 → n = 24` satisfies the `PAC` attention sample complexity condition;
2. `Muon` (`λ = 1/2, η = 1/2, R₀ = 4, ε = 1/2`) → `t = 6` satisfies the log ball-entry condition (`SpecLe (W 6) (5/2)`);
3. `ℝ²` `RMSNorm-ε` (`ε = 1/4, x = (3, 4), R = 5`) tail satisfies `1/101 ≤ 1/100`! -/
theorem pac_muon_unified_m25_witness :
    (2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (24 : ℝ)) ∧
    (Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) ≤ (6 : ℝ)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4) ≤ (1 / 4 : ℝ) / (5 : ℝ) ^ 2) := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have h3 : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hlog : Real.log (20 : ℝ) ≤ 3 := by
      calc Real.log (20 : ℝ) ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h20
        _ = 3 := Real.log_exp 3
    have heq : 2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 8 * Real.log 20 := by
      norm_num; ring
    rw [heq]; linarith
  · have h4 : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hlog : Real.log (4 : ℝ) ≤ 3 / 2 := by
      calc Real.log (4 : ℝ) ≤ Real.log (Real.exp (3 / 2 : ℝ)) := Real.log_le_log (by norm_num) h4
        _ = 3 / 2 := Real.log_exp _
    have heq : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) =
        4 * Real.log 4 := by
      norm_num; ring
    rw [heq]; linarith
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
    have hx : ‖x‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e]; norm_num
    have h5 : (5 : ℝ) ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    exact (rmsnorm_eps_tail_and_geometric_decay (by norm_num : (0 : ℝ) < 1 / 4)).1 5 (by norm_num) x h5

end Witnesses

end TheoryLab.NNSubRiemannian
