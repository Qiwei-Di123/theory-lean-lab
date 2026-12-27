import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A26LogSmaxFullBlockAndMoE
import TheoryLab.NNSubRiemannian.D23HoeffdingChernoffAndGibbs
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE
import TheoryLab.NNSubRiemannian.O27MoEKLProxMuonFullStackAndCE

/-!
# D26 (`D23 × D24 × O27 × A26` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 138th Lean file):
# High-Probability `MoE` Router Concentration, Dual-Ball `Muon` Full `Attn + MLP` Stack Exponential Entry Rate & Vocab-Independent `CE` Exponential Stability

Couples `O27`, `D24`, `D23`, and `A26`:

1. **High-Probability `MoE` Router Output Stability (`moe_iid_router_noise_concentration`)**:
   - Composes `O27.moe_klprox_router_robustness` with `D23.hoeffding_chernoff_tail_and_iid_mgf`:
     on the good event `|ξ̄(x) - μ| ≤ ε`, **`‖Δ moeOut‖ ≤ 2 * B_e * √(η * (|μ| + ε))`**,
     outside failure probability **`≤ 2 * exp (-n * ε² / (2 * δ²))`**.

2. **Dual-Ball `Muon` Full `Attn + MLP` Stack Exponential Entry Rate (`muon_full_stack_dual_entry_bound`)**:
   - When BOTH `W_V ℓ 0` starts outside `1 / λ_a` (`1 / λ_a ≤ R_a`) AND `W_M ℓ 0` starts outside
     `1 / λ_m` (`1 / λ_m ≤ R_m`), proves for ALL `t : ℕ`, `L ≥ 1` (`α = β = 1 / L`), and `i`:
     - **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + B_a(t) + B_m(t)`** where `B_a(t) = 1/λ_a + exp(-t η_a λ_a)(R_a - 1/λ_a)`
       and `B_m(t) = 1/λ_m + exp(-t η_m λ_m)(R_m - 1/λ_m)`;
     - Dual entry certificate `‖h_L(t, i)‖ ≤ ‖h₀ i‖ + (1/λ_a + ε_a) + (1/λ_m + ε_m)`;
     - Exact causal future-token isolation at every step `t` and depth `L`!

3. **Vocab-Independent `Cross-Entropy` Exponential Stability Under `Muon` LM-Head (`ce_loss_muon_exp_stability`)**:
   - For arbitrary rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) starting outside
     `1 / λ_lm` (`1 / λ_lm ≤ R₀`), proves for ALL `t : ℕ`:
     **`|ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h * (1 / λ_lm + exp (-t η λ_lm) * (R₀ - 1 / λ_lm))`**
     independently of vocab size `V`!

4. **Concrete Quantitative Witnesses (`moe_muon_ce_d26_witness`)**:
   - `E = 4, n = 8, δ = 1, μ = 0, ε = 1/2, B_e = 5, η = 1/8 → ‖Δ moeOut‖ ≤ 5/2` outside `≤ 2 * exp (-1)`;
   - `L = 4, λ_a = 1/2, R_a = 4, λ_m = 1/4, R_m = 6, η_a = η_m = 1/2, t = 2` →
     **`‖h_4(2, i)‖ ≤ ‖h₀ i‖ + (2 + 2 * exp (-1/2)) + (4 + 2 * exp (-1/4))`** + causal isolation;
   - `V = 4, d = 2, λ_lm = 1/2, R₀ = 4, η = 1/2, ε_h = 1/4, t = 2` →
     **`|Δ ceLoss| ≤ 1 + exp (-1/2)`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma hoeffding_two_sided_d26 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (p ξ : Fin K → ℝ) (δ ε : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) := by
  intro μ ξbar
  have htail0 := (hoeffding_chernoff_tail_and_iid_mgf hK hn p ξ (-δ) δ ε hp hsp (by linarith) hξ hε).2.2.2
  have hexp_eq : -2 * (n : ℝ) * ε ^ 2 / (δ - -δ) ^ 2 = -(n : ℝ) * ε ^ 2 / (2 * δ ^ 2) := by
    field_simp [hδ.ne']; ring
  have htail : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) := by
    rwa [hexp_eq] at htail0
  have htot : ∑ x : Fin n → Fin K, ∏ k : Fin n, p (x k) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin K) => p i)]; simp [hsp]
  have hpart : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k)) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Fin K => |ξbar x - μ| < ε) (fun x => ∏ k : Fin n, p (x k))
    have hfilt : Finset.univ.filter (fun x : Fin n → Fin K => ¬ |ξbar x - μ| < ε) =
        Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|) := by
      ext x; simp [not_lt]
    rw [hfilt, htot] at h; exact h
  exact ⟨htail, by linarith⟩

/-! ### 1. High-Probability `MoE` Router Output Stability (`O27 × D23`) -/

section MoEConc

/-- **D26 Theorem 1 (High-Probability `MoE` Router Stability Under i.i.d. Score Noise)**:
Composes `O27.moe_klprox_router_robustness` with `D23.hoeffding_chernoff_tail_and_iid_mgf`. -/
theorem moe_iid_router_noise_concentration {E d n K : ℕ}
    (hE : 1 ≤ E) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε B_e : ℝ)
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin E → ℝ, (∀ e, |g e - g' e| ≤ |ξbar x|) →
        ‖(∑ e : Fin E, klProxDist q g η e • f e) -
          (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤
          2 * B_e * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) := by
  intro μ ξbar
  have hgood : ∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin E → ℝ, (∀ e, |g e - g' e| ≤ |ξbar x|) →
        ‖(∑ e : Fin E, klProxDist q g η e • f e) -
          (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤
          2 * B_e * Real.sqrt (η * (|μ| + ε)) := by
    intro x hx g' hg'
    have hbound : |ξbar x| ≤ |μ| + ε := by
      have htri : |ξbar x| = |(ξbar x - μ) + μ| := by ring_nf
      rw [htri]; exact le_trans (abs_add_le _ _) (by linarith)
    exact attn_klprox_score_robustness hE q g g' f η (|μ| + ε) B_e hq hη
      (fun e => le_trans (hg' e) hbound) hF
  have ht := hoeffding_two_sided_d26 hn hK p ξ δ ε hp hsp hδ hξ hε
  exact ⟨hgood, ht.1, ht.2⟩

end MoEConc

/-! ### 2. Dual-Ball `Muon` Full `Attn + MLP` Stack Exponential Entry Rate (`D24 × O27 × A26`) -/

section MuonDualStackRate

/-- **D26 Theorem 2 (Dual-Ball `Muon` Full `Attn + MLP` Stack Exponential Rate From Outside)**:
Extends `O27.muon_full_transformer_stack_bound` to initializations `1 / λ_a ≤ R_a`, `1 / λ_m ≤ R_m`
outside BOTH absorbing balls via `D24.muon_excess_spectral_exp_rate`. -/
theorem muon_full_stack_dual_entry_bound {T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : 1 / lam_a ≤ R_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m ≤ R_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀
    let h' := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀'
    let B_a : ℕ → ℝ := fun t => 1 / lam_a + Real.exp (-((t : ℝ) * (η_a * lam_a))) * (R_a - 1 / lam_a)
    let B_m : ℕ → ℝ := fun t => 1 / lam_m + Real.exp (-((t : ℝ) * (η_m * lam_m))) * (R_m - 1 / lam_m)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_a t + B_m t) ∧
    (∀ t : ℕ, ∀ ε_a ε_m : ℝ, 0 < ε_a → 0 < ε_m →
      R_a - 1 / lam_a ≤ ε_a * Real.exp ((t : ℝ) * (η_a * lam_a)) →
      R_m - 1 / lam_m ≤ ε_m * Real.exp ((t : ℝ) * (η_m * lam_m)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + (1 / lam_a + ε_a) + (1 / lam_m + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro V_step mlp_step h h' B_a B_m
  have hspecV : ∀ t ℓ, SpecLe (W_V ℓ t) (B_a t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_V ℓ) (U_V ℓ) hη_a hlam_a hηlam_a
      (hWV0 ℓ) (hUV ℓ) (hstepV ℓ) hRa).2.1 t
  have hspecM : ∀ t ℓ, SpecLe (W_M ℓ t) (B_m t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_M ℓ) (U_M ℓ) hη_m hlam_m hηlam_m
      (hWM0 ℓ) (hUM ℓ) (hstepM ℓ) hRm).2.1 t
  have hV_bound : ∀ t ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u j‖ ≤ B_a t := by
    intro t ℓ u j hu
    calc ‖matToEuclLin (W_V ℓ t) (u j)‖
        ≤ B_a t * ‖u j‖ := specLe_norm_matToEuclLin (hspecV t ℓ) (u j)
      _ ≤ B_a t * 1 := mul_le_mul_of_nonneg_left (hu j).le (hspecV t 0).1
      _ = B_a t := mul_one _
  have hM_bound : ∀ t ℓ u, ‖u‖ < 1 → ‖mlp_step t ℓ u‖ ≤ B_m t := by
    intro t ℓ u hu
    calc ‖matToEuclLin (W_M ℓ t) u‖
        ≤ B_m t * ‖u‖ := specLe_norm_matToEuclLin (hspecM t ℓ) u
      _ ≤ B_m t * 1 := mul_le_mul_of_nonneg_left hu.le (hspecM t 0).1
      _ = B_m t := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V_step t ℓ u' j = V_step t ℓ u j := by
    intro t ℓ u u' i hu j hj; dsimp only [V_step]; rw [hu j hj]
  have hout : ∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_a t + B_m t := fun t i =>
    full_transformer_block_invL_bound hε hL (z t) (V_step t) (mlp_step t)
      (fun _ => B_a t) (fun _ => B_m t) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ i
  have hcancel : ∀ (t : ℕ) (r Δ ε₀ : ℝ), Δ ≤ ε₀ * Real.exp ((t : ℝ) * r) →
      Real.exp (-((t : ℝ) * r)) * Δ ≤ ε₀ := by
    intro t r Δ ε₀ hcond
    have hm := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * r))).le
    have hc : Real.exp (-((t : ℝ) * r)) * (ε₀ * Real.exp ((t : ℝ) * r)) = ε₀ := by
      calc Real.exp (-((t : ℝ) * r)) * (ε₀ * Real.exp ((t : ℝ) * r))
          = ε₀ * (Real.exp (-((t : ℝ) * r)) * Real.exp ((t : ℝ) * r)) := by ring
        _ = ε₀ * Real.exp (-((t : ℝ) * r) + (t : ℝ) * r) := by rw [← Real.exp_add]
        _ = ε₀ := by simp
    linarith
  refine ⟨hout, fun t ε_a ε_m _ _ hca hcm i => ?_, fun t i hp j hj => ?_⟩
  · have h1 : B_a t ≤ 1 / lam_a + ε_a := by
      dsimp only [B_a]; linarith [hcancel t (η_a * lam_a) (R_a - 1 / lam_a) ε_a hca]
    have h2 : B_m t ≤ 1 / lam_m + ε_m := by
      dsimp only [B_m]; linarith [hcancel t (η_m * lam_m) (R_m - 1 / lam_m) ε_m hcm]
    linarith [hout t i]
  · exact (full_transformer_block_stack_bound (α := 1 / (L : ℝ)) (β := 1 / (L : ℝ)) hε
      (z t) (V_step t) (mlp_step t) (fun _ => B_a t) (fun _ => B_m t)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.2 L i hp j hj

end MuonDualStackRate

/-! ### 3. Vocab-Independent `CE` Exponential Stability Under `Muon` LM-Head (`D24 × O27 × A26`) -/

section CEMuonExp

/-- **D26 Theorem 3 (Vocab-Independent `Cross-Entropy` Exponential Stability Under `Muon` LM-Head)**:
For arbitrary rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) starting outside `1 / lam`,
proves `|Δ ceLoss(t)| ≤ 2 * ε_h * (1 / lam + exp (-t η lam) * (R₀ - 1 / lam))` independently of `V`! -/
theorem ce_loss_muon_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B_t : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B_t t)) ∧
    (∀ t : ℕ, |ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h * B_t t) := by
  intro z z' B_t
  have hspec : ∀ t : ℕ, SpecLe (W_lm t) (B_t t) :=
    (muon_excess_spectral_exp_rate W_lm U_lm hη hlam hηlam hW0 hU hstep hR₀).2.1
  refine ⟨hspec, fun t => ?_⟩
  have hlogit : ∀ j : Fin V, |z t j - z' t j| ≤ ε_h * B_t t := by
    intro j
    set v : Fin d → ℝ := WithLp.equiv 2 (Fin d → ℝ) (h - h')
    have hsub : z t j - z' t j = (W_lm t).mulVec v j := by
      dsimp only [z, z', v]
      have : (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h - WithLp.equiv 2 (Fin d → ℝ) h') =
          (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h) -
            (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h') := Matrix.mulVec_sub _ _ _
      exact (congrFun this j).symm
    have hsq_coord : ((W_lm t).mulVec v j) ^ 2 ≤ dotProduct ((W_lm t).mulVec v) ((W_lm t).mulVec v) := by
      have h1 := Finset.single_le_sum (fun i _ => mul_self_nonneg ((W_lm t).mulVec v i)) (Finset.mem_univ j)
      simpa [dotProduct, sq] using h1
    have hvv : dotProduct v v = ‖h - h'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq]
    have hsq_le : ((W_lm t).mulVec v j) ^ 2 ≤ (ε_h * B_t t) ^ 2 := by
      calc ((W_lm t).mulVec v j) ^ 2
          ≤ dotProduct ((W_lm t).mulVec v) ((W_lm t).mulVec v) := hsq_coord
        _ ≤ (B_t t) ^ 2 * dotProduct v v := (hspec t).2 v
        _ = (B_t t) ^ 2 * ‖h - h'‖ ^ 2 := by rw [hvv]
        _ ≤ (B_t t) ^ 2 * ε_h ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (sq_nonneg _)
        _ = (ε_h * B_t t) ^ 2 := by ring
    have hε_nn : 0 ≤ ε_h := le_trans (norm_nonneg _) hdiff
    have hB_nn : 0 ≤ B_t t := (hspec t).1
    rw [hsub]
    have : |(W_lm t).mulVec v j| ^ 2 ≤ (ε_h * B_t t) ^ 2 := by simpa [sq_abs] using hsq_le
    nlinarith [abs_nonneg ((W_lm t).mulVec v j), mul_nonneg hε_nn hB_nn]
  have hce := (log_softmax_shift_and_lipschitz hV (z t) (z' t) p hlogit hp_nn hp_sum).2.2.2.2.2.2
  linarith

end CEMuonExp

/-! ### 4. Concrete Quantitative Witnesses (`moe_muon_ce_d26_witness`) -/

section Witnesses

/-- **D26 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `E = 4, n = 8, δ = 1, μ = 0, ε = 1/2, B_e = 5, η = 1/8 → ‖Δ moeOut‖ ≤ 5/2` outside `≤ 2 * exp (-1)`;
2. `L = 4, λ_a = 1/2, R_a = 4, λ_m = 1/4, R_m = 6, η_a = η_m = 1/2, t = 2` →
   **`‖h_4(2, i)‖ ≤ ‖h₀ i‖ + (2 + 2 * exp (-1/2)) + (4 + 2 * exp (-1/4))`** + causal isolation;
3. `V = 4, d = 2, λ_lm = 1/2, R₀ = 4, η = 1/2, ε_h = 1/4, t = 2` →
   **`|Δ ceLoss| ≤ 1 + exp (-1/2)`**! -/
theorem moe_muon_ce_d26_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
     let g : Fin 4 → ℝ := ![0, 0, 0, 0]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 4 → ℝ, (∀ e', |g e' - g' e'| ≤ |ξbar x|) →
         ‖(∑ e' : Fin 4, klProxDist q g (1 / 8) e' • f e') -
           (∑ e' : Fin 4, klProxDist q g' (1 / 8) e' • f e')‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ))) + (4 + 2 * Real.exp (-(1 / 4 : ℝ)))) ∧
     fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀' 4 0 =
       fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cL : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       fun t => Matrix.of fun i j => if i.val = j.val then cL t else 0
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![1, 5 / 4]
     |ceLoss p ((W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)) -
       ceLoss p ((W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h'))| ≤ 1 + Real.exp (-(1 / 2 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e q g f p ξ ξbar
    have hF : ∀ j : Fin 4, ‖f j‖ ≤ 5 := fun j => by
      have hsq : ‖f j‖ ^ 2 = 25 := by
        fin_cases j <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, e]; norm_num)
      nlinarith [norm_nonneg (f j)]
    have hμ : ∑ i : Fin 2, p i * ξ i = 0 := by rw [Fin.sum_univ_two]; norm_num [p, ξ]
    have hc := moe_iid_router_noise_concentration (E := 4) (d := 2) (n := 8) (K := 2)
      (by norm_num) (by norm_num) (by norm_num) q g f p ξ (1 / 8) 1 (1 / 2) 5
      (fun j => by fin_cases j <;> norm_num [q]) (by norm_num) hF
      (fun i => by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_two]; norm_num [p])
      (by norm_num) (fun i => by fin_cases i <;> norm_num [ξ]) (by norm_num)
    refine ⟨fun x hx g' hg' => ?_, ?_⟩
    · have h1 := hc.1 x (by rwa [hμ, sub_zero]) g' hg'
      have hs : Real.sqrt ((1 / 8 : ℝ) * (|(0 : ℝ)| + 1 / 2)) = 1 / 4 := by
        rw [show (1 / 8 : ℝ) * (|(0 : ℝ)| + 1 / 2) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hμ, hs] at h1; linarith
    · have h2 := hc.2.1; rw [hμ] at h2; simp only [sub_zero] at h2
      have heq : -(8 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -1 := by norm_num
      simpa only [heq, Nat.cast_ofNat] using h2
  · intro e cA cM W_V W_M V_step mlp_step z h₀ h₀'
    let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hWV0 : SpecLe (W_V 0 0) 4 := by
      have hc0 : cA 0 = 4 := by norm_num [cA]
      dsimp only [W_V]; rw [hc0]; have h := specLe_smul (4 : ℝ) hSpecI; norm_num at h; exact h
    have hWM0 : SpecLe (W_M 0 0) 6 := by
      have hc0 : cM 0 = 6 := by norm_num [cM]
      dsimp only [W_M]; rw [hc0]; have h := specLe_smul (6 : ℝ) hSpecI; norm_num at h; exact h
    have hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ t; dsimp only [W_V, U]; rw [smul_smul, ← add_smul]; congr 1; dsimp only [cA]; ring
    have hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 4)) • W_M ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ t; dsimp only [W_M, U]; rw [smul_smul, ← add_smul]; congr 1; dsimp only [cM]; ring
    have hz_causal : ∀ t ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → z t ℓ u' i j = z t ℓ u i j := by
      intro _ _ u u' i hu j hj; dsimp only [z]; rw [hu i le_rfl, hu j hj]
    have hm := muon_full_stack_dual_entry_bound (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η_a := 1 / 2) (lam_a := 1 / 2) (R_a := 4)
      (η_m := 1 / 2) (lam_m := 1 / 4) (R_m := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_V U W_M U (fun _ => hWV0) (by norm_num) (fun _ _ => hSpecI) hstepV
      (fun _ => hWM0) (by norm_num) (fun _ _ => hSpecI) hstepM z hz_causal h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hBa : (1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 2)))) * (4 - 1 / (1 / 2 : ℝ))) =
        2 + 2 * Real.exp (-(1 / 2 : ℝ)) := by norm_num; ring
    have hBm : (1 / (1 / 4 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 4)))) * (6 - 1 / (1 / 4 : ℝ))) =
        4 + 2 * Real.exp (-(1 / 4 : ℝ)) := by norm_num; ring
    refine ⟨fun i => ?_, ?_⟩
    · have hb := hm.1 2 i
      have hα : fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 i =
          fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2) (mlp_step 2) h₀ 4 i :=
        congrArg (fun α => fullBlockStack (1 / 4) α α (z 2) (V_step 2) (mlp_step 2) h₀ 4 i) h14.symm
      rw [hα]
      exact le_of_eq_of_le (by congr 1) (hb.trans_eq (by dsimp only; rw [hBa, hBm]))
    · have hi := hm.2.2 2 1 (fun j hj => by fin_cases j <;> simp_all [h₀, h₀']) 0 (by decide)
      have hα1 : fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀' 4 0 =
          fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2) (mlp_step 2) h₀' 4 0 :=
        congrArg (fun α => fullBlockStack (1 / 4) α α (z 2) (V_step 2) (mlp_step 2) h₀' 4 0) h14.symm
      have hα2 : fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 0 =
          fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2) (mlp_step 2) h₀ 4 0 :=
        congrArg (fun α => fullBlockStack (1 / 4) α α (z 2) (V_step 2) (mlp_step 2) h₀ 4 0) h14.symm
      rw [hα1, hα2]; exact hi
  · intro e cL W_lm p h h'
    let U_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
      fun _ => Matrix.of fun i j => if i.val = j.val then (1 : ℝ) else 0
    have hSpecU : SpecLe (U_lm 0) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp [U_lm, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mulVec]
    have hSpecW : SpecLe (W_lm 0) 4 := by
      have hc0 : cL 0 = 4 := by norm_num [cL]
      refine ⟨by norm_num, fun v => ?_⟩
      simp [W_lm, hc0, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mulVec]; linarith
    have hstep : ∀ k, W_lm (k + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_lm k + (1 / 2 : ℝ) • U_lm k := by
      intro k; ext i j; simp [W_lm, U_lm]; split_ifs
      · dsimp only [cL]; ring
      · norm_num
    have hhh' : ‖h - h'‖ ≤ 1 / 4 := by
      have hsq : ‖h - h'‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h, h', e]; norm_num
      nlinarith [norm_nonneg (h - h')]
    have hce := (ce_loss_muon_exp_stability (V := 4) (d := 2) (by norm_num)
      W_lm U_lm (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε_h := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hSpecW (by norm_num) (fun _ => hSpecU) hstep
      p (fun i => by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_four]; simp [p])
      h h' hhh').2 2
    have hBt : (1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 2)))) * (4 - 1 / (1 / 2 : ℝ))) =
        2 + 2 * Real.exp (-(1 / 2 : ℝ)) := by norm_num; ring
    dsimp only at hce
    rw [hBt] at hce
    linarith

end Witnesses

end TheoryLab.NNSubRiemannian
