import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A25MultiHeadPreNormAndRoPECausal
import TheoryLab.NNSubRiemannian.D23HoeffdingChernoffAndGibbs
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE

/-!
# D25 (`D23 × D24 × O26 × A25 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`):
# High-Probability `Multi-Head` Attention Score-Noise Concentration, `Muon` `Pre-Norm` Stack Exponential Entry Rate (From Outside `1/λ`) & Position-Independent `RoPE` `Hoeffding` Stability

Couples `O26` (`mha_klprox_score_robustness`, `specLe_norm_matToEuclLin`, `rope_qk_perturbation_and_klprox_stability`),
`D24` (`muon_excess_spectral_exp_rate`), `D23` (`hoeffding_chernoff_tail_and_iid_mgf`), and
`A25` (`prenorm_causal_stack_invL_uniform_bound`, `prenorm_causal_stack_growth_and_isolation`):

1. **High-Probability `Multi-Head` Attention Stability Under i.i.d. Score Noise (`mha_iid_score_noise_concentration`)**:
   - For ANY `H ≥ 1, T ≥ 1, n ≥ 1, K ≥ 1, d_v, d_o : ℕ`, positive priors `q h`, `η₀ > 0`,
     `0 ≤ L h`, `‖W_O h u‖ ≤ L h * ‖u‖`, `‖V h j‖ ≤ B`, and i.i.d. bounded noise `ξ ∈ [-δ, δ]`
     (`δ > 0`) with mean `μ`:
     - Good event `|ξ̄(x) - μ| ≤ ε` implies **`‖Δ mhaOut‖ ≤ 2 * B * (∑ h, L h) * √(η₀ * (|μ| + ε))`**;
     - Bad-event probability **`≤ 2 * exp (-n * ε² / (2 * δ²))`**;
     - Good-event probability **`≥ 1 - 2 * exp (-n * ε² / (2 * δ²))`**.

2. **Multi-Step `Muon` `Pre-Norm` Causal Stack Exponential Rate From Outside `1 / λ` (`muon_prenorm_stack_entry_bound`)**:
   - Even when `W_V ℓ 0` starts *outside* the `1 / λ` absorbing ball (`1 / λ ≤ R₀`), proves for ALL
     `t : ℕ`, `L ≥ 1` (`α = 1 / L`), and `i : Fin T`:
     - **`SpecLe (W_V ℓ t) (1 / lam + exp (-(t * η * lam)) * (R₀ - 1 / lam))`**;
     - **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / lam + exp (-(t * η * lam)) * (R₀ - 1 / lam)`**;
     - Entry bound: `ε_m > 0 → R₀ - 1 / lam ≤ ε_m * exp (t * η * lam) → ‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / lam + ε_m`;
     - Exact causal future-token isolation at every step `t` and depth `L`!

3. **High-Probability `RoPE` Position-Independent `KL-Prox` Stability (`rope_iid_qk_noise_concentration`)**:
   - Uniform over ALL `pos : Fin T → ℤ` and ALL global context shifts `Δ : ℤ`!
   - Good event `|ξ̄(x) - μ| ≤ ε` implies **`‖Δ attnOut(Δ)‖ ≤ 2 * B * √(η * (|μ| + ε))`** outside
     failure probability **`≤ 2 * exp (-n * ε² / (2 * δ²))`**.

4. **Concrete Quantitative Witnesses (`mha_muon_rope_d25_witness`)**:
   - `H = 2, n = 8, δ = 1, μ = 0, ε = 1/2, B = 5, L_h = 1/2, η₀ = 1/8 → ‖Δ mhaOut‖ ≤ 5/2` outside `≤ 2 * exp (-1)`;
   - `L = 4, α = 1/4, ε = 1/4, λ = 1/2, η = 1/2, R₀ = 4, t = 2` (starting outside ball `4 > 2`):
     `‖h_4(2, i)‖ ≤ ‖h₀ i‖ + 2 + 2 * exp (-1/2)` and future token isolation;
   - `RoPE` `n = 8` concentration witness with `pos = ![1000000, 1000001]`, `Δ = 500000`:
     `‖Δ attnOut‖ ≤ 5/2` outside `≤ 2 * exp (-1)`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. High-Probability `Multi-Head` Attention Score-Noise Concentration (`O26 × D23`) -/

section MHAConc

private lemma hoeffding_two_sided_sym {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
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
  exact ⟨htail, by linarith⟩

/-- **D25 Theorem 1 (High-Probability `Multi-Head` Attention Stability Under i.i.d. Score Noise)**:
Composes `O26.mha_klprox_score_robustness` with `D23.hoeffding_chernoff_tail_and_iid_mgf`. -/
theorem mha_iid_score_noise_concentration {H T d_v d_o n K : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (p ξ : Fin K → ℝ) (η₀ δ ε B : ℝ)
    (hq : ∀ h j, 0 < q h j) (hη₀ : 0 < η₀) (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖) (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin H → Fin T → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
        ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) η₀ j • V h j)) -
          (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) η₀ j • V h j))‖ ≤
          2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) := by
  intro μ ξbar
  have hgood : ∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin H → Fin T → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
        ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) η₀ j • V h j)) -
          (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) η₀ j • V h j))‖ ≤
          2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * (|μ| + ε)) := by
    intro x hx g' hg'
    have hbound : |ξbar x| ≤ |μ| + ε := by
      have htri : |ξbar x| = |(ξbar x - μ) + μ| := by ring_nf
      rw [htri]
      exact le_trans (abs_add_le _ _) (by linarith)
    exact (mha_klprox_score_robustness hH hT q g g' V W_O L (fun _ => η₀) (fun _ => |μ| + ε) B
      hq (fun _ => hη₀) hL_nn hWO hV (fun h j => le_trans (hg' h j) hbound)).2
      η₀ (|μ| + ε) hη₀ (fun _ => rfl) (fun _ => rfl)
  have ht := hoeffding_two_sided_sym hn hK p ξ δ ε hp hsp hδ hξ hε
  exact ⟨hgood, ht.1, ht.2⟩

end MHAConc

/-! ### 2. `Muon` `Pre-Norm` Causal Stack Exponential Rate From Outside `1 / λ` (`D24 × O26 × A25`) -/

section MuonStackRate

/-- **D25 Theorem 2 (`Muon` `Pre-Norm` Causal Stack Exponential Convergence From Outside `1 / λ`)**:
Extends `O26.muon_prenorm_causal_stack_bound` to arbitrary initializations `1 / λ ≤ R₀` outside the
absorbing ball using `D24.muon_excess_spectral_exp_rate`. -/
theorem muon_prenorm_stack_entry_bound {T d L : ℕ} {ε η lam R₀ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : 1 / lam ≤ R₀)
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
    let B_t : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t ℓ, SpecLe (W_V ℓ t) (B_t t)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_t t) ∧
    (∀ t : ℕ, ∀ ε_m : ℝ, 0 < ε_m → R₀ - 1 / lam ≤ ε_m * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + (1 / lam + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro V_step h h' B_t
  have hspec : ∀ t ℓ, SpecLe (W_V ℓ t) (B_t t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_V ℓ) (U ℓ) hη hlam hηlam
      (hW0 ℓ) (hU ℓ) (hstep ℓ) hR₀).2.1 t
  have hB_nn : ∀ t, 0 ≤ B_t t := fun t => (hspec t 0).1
  have hV_bound : ∀ t ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u j‖ ≤ B_t t := by
    intro t ℓ u j hu
    calc ‖matToEuclLin (W_V ℓ t) (u j)‖
        ≤ B_t t * ‖u j‖ := specLe_norm_matToEuclLin (hspec t ℓ) (u j)
      _ ≤ B_t t * 1 := mul_le_mul_of_nonneg_left (hu j).le (hB_nn t)
      _ = B_t t := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V_step t ℓ u' j = V_step t ℓ u j := by
    intro t ℓ u u' i hu j hj; dsimp only [V_step]; rw [hu j hj]
  have hout : ∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_t t := fun t i =>
    prenorm_causal_stack_invL_uniform_bound hε hL (z t) (V_step t)
      (fun _ => B_t t) (fun _ _ => le_rfl) (hV_bound t) (hz_causal t) (hV_causal t) h₀ i
  have hentry : ∀ t : ℕ, ∀ ε_m : ℝ, 0 < ε_m →
      R₀ - 1 / lam ≤ ε_m * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + (1 / lam + ε_m) := by
    intro t ε_m _ hcond i
    have hmul := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * (η * lam)))).le
    have hcancel : Real.exp (-((t : ℝ) * (η * lam))) * (ε_m * Real.exp ((t : ℝ) * (η * lam))) = ε_m := by
      calc Real.exp (-((t : ℝ) * (η * lam))) * (ε_m * Real.exp ((t : ℝ) * (η * lam)))
          = ε_m * (Real.exp (-((t : ℝ) * (η * lam))) * Real.exp ((t : ℝ) * (η * lam))) := by ring
        _ = ε_m * Real.exp (-((t : ℝ) * (η * lam)) + (t : ℝ) * (η * lam)) := by rw [← Real.exp_add]
        _ = ε_m := by simp
    have hBt_le : B_t t ≤ 1 / lam + ε_m := by dsimp only [B_t]; linarith
    linarith [hout t i]
  have hiso : ∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) →
      ∀ j : Fin T, j ≤ i → h' t L j = h t L j := fun t i hp j hj =>
    (prenorm_causal_stack_growth_and_isolation (α := 1 / (L : ℝ)) hε (z t) (V_step t)
      (fun _ => B_t t) (hV_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.2 L i hp j hj
  exact ⟨hspec, hout, hentry, hiso⟩

end MuonStackRate

/-! ### 3. High-Probability `RoPE` Position-Independent `KL-Prox` Stability (`O26 × D23`) -/

section RoPEConc

/-- **D25 Theorem 3 (High-Probability `RoPE` Position-Independent `KL-Prox` Stability)**:
Composes `O26.rope_qk_perturbation_and_klprox_stability` with `D23.hoeffding_chernoff_tail_and_iid_mgf`,
yielding uniform high-probability stability over ALL positions `pos : Fin T → ℤ` and shifts `Δ : ℤ`. -/
theorem rope_iid_qk_noise_concentration {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (q : E) (k : Fin T → E)
    (p ξ : Fin K → ℝ) (s η δ ε B : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ m : Fin n, ξ (x m)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ (q' : E) (k' : Fin T → E),
        (∀ j, |s| * (‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖) ≤ |ξbar x|) →
        ∀ Δ : ℤ,
          let g : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q) (R_pos (pos j + Δ) (k j))
          let g' : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
          ‖(∑ j : Fin T, klProxDist q_pr g η j • V j) -
            (∑ j : Fin T, klProxDist q_pr g' η j • V j)‖ ≤
            2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ m : Fin n, p (x m) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ m : Fin n, p (x m)) := by
  intro μ ξbar
  have hgood : ∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ (q' : E) (k' : Fin T → E),
        (∀ j, |s| * (‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖) ≤ |ξbar x|) →
        ∀ Δ : ℤ,
          let g : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q) (R_pos (pos j + Δ) (k j))
          let g' : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
          ‖(∑ j : Fin T, klProxDist q_pr g η j • V j) -
            (∑ j : Fin T, klProxDist q_pr g' η j • V j)‖ ≤
            2 * B * Real.sqrt (η * (|μ| + ε)) := by
    intro x hx q' k' hqk Δ
    have hbound : |ξbar x| ≤ |μ| + ε := by
      have htri : |ξbar x| = |(ξbar x - μ) + μ| := by ring_nf
      rw [htri]
      exact le_trans (abs_add_le _ _) (by linarith)
    exact (rope_qk_perturbation_and_klprox_stability hT R_pos hadd hzero q_pr V pos
      q q' k k' s η (|μ| + ε) B hq_pr hη hV
      (fun j => le_trans (hqk j) hbound)).2 Δ
  have ht := hoeffding_two_sided_sym hn hK p ξ δ ε hp hsp hδ hξ hε
  exact ⟨hgood, ht.1, ht.2⟩

end RoPEConc

/-! ### 4. Concrete Quantitative Witnesses (`mha_muon_rope_d25_witness`) -/

section Witnesses

private noncomputable def rot90D : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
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

private noncomputable def rot90DGroup : ℤ → (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  fun m =>
    if m % 4 = 0 then LinearIsometryEquiv.refl ℝ _
    else if m % 4 = 1 then rot90D
    else if m % 4 = 2 then LinearIsometryEquiv.neg ℝ
    else rot90D.symm

private lemma rot90DGroup_coord (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    let r := m % 4
    (rot90DGroup m x) 0 = (if r = 0 then x 0 else if r = 1 then -(x 1) else if r = 2 then -(x 0) else x 1) ∧
    (rot90DGroup m x) 1 = (if r = 0 then x 1 else if r = 1 then x 0 else if r = 2 then -(x 1) else -(x 0)) := by
  dsimp only
  by_cases h0 : m % 4 = 0
  · simp only [rot90DGroup, if_pos h0]; exact ⟨rfl, rfl⟩
  · by_cases h1 : m % 4 = 1
    · simp only [rot90DGroup, if_neg h0, if_pos h1]; exact ⟨by simp [rot90D], by simp [rot90D]⟩
    · by_cases h2 : m % 4 = 2
      · simp only [rot90DGroup, if_neg h0, if_neg h1, if_pos h2]; exact ⟨by simp, by simp⟩
      · simp only [rot90DGroup, if_neg h0, if_neg h1, if_neg h2]
        exact ⟨by change (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 1, -(x 0)] 0 = x 1; simp,
          by change (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 1, -(x 0)] 1 = -(x 0); simp⟩

private lemma rot90DGroup_add (a b : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot90DGroup a (rot90DGroup b x) = rot90DGroup (a + b) x := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Int.add_emod a b 4
  have h1 := rot90DGroup_coord a (rot90DGroup b x)
  have h2 := rot90DGroup_coord b x
  have h3 := rot90DGroup_coord (a + b) x
  ext j; fin_cases j
  · dsimp only [Fin.zero_eta, Fin.isValue] at *
    rw [h1.1, h2.1, h2.2, h3.1, hab]
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      simp [ha, hb]
  · dsimp only [Fin.mk_one, Fin.isValue] at *
    rw [h1.2, h2.1, h2.2, h3.2, hab]
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      simp [ha, hb]

private lemma rot90DGroup_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rot90DGroup 0 x = x := by
  simp [rot90DGroup]

/-- **D25 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `H = 2, n = 8, δ = 1, μ = 0, ε = 1/2, B = 5, L_h = 1/2, η₀ = 1/8 → ‖Δ mhaOut‖ ≤ 5/2`
   outside failure probability `≤ 2 * exp (-1)`;
2. `L = 4, α = 1/4, ε = 1/4, λ = 1/2, η = 1/2, R₀ = 4, t = 2` (starting outside `1/λ = 2`!):
   `‖h_4(2, i)‖ ≤ ‖h₀ i‖ + (2 + 2 * exp (-1/2))` plus future-token isolation;
3. `RoPE` `n = 8` concentration witness at `pos = ![1000000, 1000001]`, `Δ = 500000`:
   `‖Δ attnOut‖ ≤ 5/2` outside failure probability `≤ 2 * exp (-1)`! -/
theorem mha_muon_rope_d25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
     let g : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 0]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![-4, 3]], ![e ![0, 5], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 2 → Fin 2 → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
         ‖(∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g h) (1 / 8) j • V h j)) -
           (∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g' h) (1 / 8) j • V h j))‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let coeff : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => coeff t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ)))) ∧
     prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀' 4 0 =
       prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q_pr : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     let pos : Fin 2 → ℤ := ![1000000, 1000001]
     let q : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
     let k : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ m : Fin 8, ξ (x m)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ (q' : EuclideanSpace ℝ (Fin 2)) (k' : Fin 2 → EuclideanSpace ℝ (Fin 2)),
         (∀ j, ‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖ ≤ |ξbar x|) →
         let g : Fin 2 → ℝ := fun j =>
           inner ℝ (rot90DGroup (pos 0 + 500000) q) (rot90DGroup (pos j + 500000) (k j))
         let g' : Fin 2 → ℝ := fun j =>
           inner ℝ (rot90DGroup (pos 0 + 500000) q') (rot90DGroup (pos j + 500000) (k' j))
         ‖(∑ j : Fin 2, klProxDist q_pr g (1 / 8) j • V j) -
           (∑ j : Fin 2, klProxDist q_pr g' (1 / 8) j • V j)‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ m : Fin 8, p (x m) ≤ 2 * Real.exp (-1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e q g V W_O p ξ ξbar
    have hV : ∀ h j : Fin 2, ‖V h j‖ ≤ 5 := fun h j => by
      have hsq : ‖V h j‖ ^ 2 = 25 := by
        fin_cases h <;> fin_cases j <;>
          (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V h j)]
    have hWO : ∀ (h : Fin 2) u, ‖W_O h u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := fun _ u => by
      simp [W_O, norm_smul]
    have hμ : ∑ i : Fin 2, p i * ξ i = 0 := by rw [Fin.sum_univ_two]; norm_num [p, ξ]
    have hc := mha_iid_score_noise_concentration (H := 2) (T := 2) (d_v := 2) (d_o := 2)
      (n := 8) (K := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      q g V W_O (fun _ => 1 / 2) p ξ (1 / 8) 1 (1 / 2) 5
      (fun _ j => by fin_cases j <;> norm_num [q]) (by norm_num) (fun _ => by norm_num) hWO hV
      (fun i => by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_two]; norm_num [p])
      (by norm_num) (fun i => by fin_cases i <;> norm_num [ξ]) (by norm_num)
    refine ⟨fun x hx g' hg' => ?_, ?_⟩
    · have h1 := hc.1 x (by rwa [hμ, sub_zero]) g' hg'
      have hsum : ∑ _h : Fin 2, (1 / 2 : ℝ) = 1 := by rw [Fin.sum_univ_two]; norm_num
      have hs : Real.sqrt ((1 / 8 : ℝ) * (|(0 : ℝ)| + 1 / 2)) = 1 / 4 := by
        rw [show (1 / 8 : ℝ) * (|(0 : ℝ)| + 1 / 2) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hμ, hsum, hs] at h1; linarith
    · have h2 := hc.2.1
      rw [hμ] at h2
      simp only [sub_zero] at h2
      have heq : -(8 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -1 := by norm_num
      simpa only [heq, Nat.cast_ofNat] using h2
  · intro e coeff W_V U V_step z h₀ h₀'
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hSpec4I : SpecLe (W_V 0 0) 4 := by
      have hc0 : coeff 0 = 4 := by norm_num [coeff]
      dsimp only [W_V]; rw [hc0]
      have h := specLe_smul (4 : ℝ) hSpecI; norm_num at h; exact h
    have hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ t; dsimp only [W_V, U]
      rw [smul_smul, ← add_smul]
      congr 1; dsimp only [coeff]; ring
    have hz_causal : ∀ t ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → z t ℓ u' i j = z t ℓ u i j := by
      intro _ _ u u' i hu j hj; dsimp only [z]; rw [hu i le_rfl, hu j hj]
    have hm := muon_prenorm_stack_entry_bound (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      W_V U (fun _ => hSpec4I) (by norm_num) (fun _ _ => hSpecI) hstep z hz_causal h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hBt : (1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 2)))) * (4 - 1 / (1 / 2 : ℝ))) =
        2 + 2 * Real.exp (-(1 / 2 : ℝ)) := by norm_num; ring
    refine ⟨fun i => ?_, ?_⟩
    · have hb := hm.2.1 2 i
      have hα : prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 i =
          prenormCausalStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2) h₀ 4 i :=
        congrArg (fun α => prenormCausalStack (1 / 4) α (z 2) (V_step 2) h₀ 4 i) h14.symm
      rw [hα]
      exact le_of_eq_of_le (by congr 1) (hb.trans_eq (by dsimp only; rw [hBt]))
    · have hi := hm.2.2.2 2 1 (fun j hj => by fin_cases j <;> simp_all [h₀, h₀']) 0 (by decide)
      have hα1 : prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀' 4 0 =
          prenormCausalStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2) h₀' 4 0 :=
        congrArg (fun α => prenormCausalStack (1 / 4) α (z 2) (V_step 2) h₀' 4 0) h14.symm
      have hα2 : prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 0 =
          prenormCausalStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2) h₀ 4 0 :=
        congrArg (fun α => prenormCausalStack (1 / 4) α (z 2) (V_step 2) h₀ 4 0) h14.symm
      rw [hα1, hα2]
      exact hi
  · intro e q_pr V pos q k p ξ ξbar
    have hV : ∀ j : Fin 2, ‖V j‖ ≤ 5 := fun j => by
      have hsq : ‖V j‖ ^ 2 = 25 := by
        fin_cases j <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V j)]
    have hμ : ∑ i : Fin 2, p i * ξ i = 0 := by rw [Fin.sum_univ_two]; norm_num [p, ξ]
    have hc := rope_iid_qk_noise_concentration (T := 2) (d := 2) (n := 8) (K := 2)
      (by norm_num) (by norm_num) (by norm_num) rot90DGroup rot90DGroup_add rot90DGroup_zero
      q_pr V pos q k p ξ 1 (1 / 8) 1 (1 / 2) 5
      (fun j => by fin_cases j <;> norm_num [q_pr]) (by norm_num) hV
      (fun i => by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_two]; norm_num [p])
      (by norm_num) (fun i => by fin_cases i <;> norm_num [ξ]) (by norm_num)
    refine ⟨fun x hx q' k' hqk => ?_, ?_⟩
    · have h1 := hc.1 x (by rwa [hμ, sub_zero]) q' k' (fun j => by simpa using hqk j) 500000
      have hs : Real.sqrt ((1 / 8 : ℝ) * (|(0 : ℝ)| + 1 / 2)) = 1 / 4 := by
        rw [show (1 / 8 : ℝ) * (|(0 : ℝ)| + 1 / 2) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hμ, hs] at h1
      dsimp only at h1 ⊢
      have hg_eq : (fun j : Fin 2 => 1 * inner ℝ (rot90DGroup (pos 0 + 500000) q) (rot90DGroup (pos j + 500000) (k j))) =
          (fun j : Fin 2 => inner ℝ (rot90DGroup (pos 0 + 500000) q) (rot90DGroup (pos j + 500000) (k j))) := by
        funext j; rw [one_mul]
      have hg'_eq : (fun j : Fin 2 => 1 * inner ℝ (rot90DGroup (pos 0 + 500000) q') (rot90DGroup (pos j + 500000) (k' j))) =
          (fun j : Fin 2 => inner ℝ (rot90DGroup (pos 0 + 500000) q') (rot90DGroup (pos j + 500000) (k' j))) := by
        funext j; rw [one_mul]
      change ‖(∑ j : Fin 2, klProxDist q_pr (fun j => 1 * inner ℝ (rot90DGroup (pos 0 + 500000) q) (rot90DGroup (pos j + 500000) (k j))) (1 / 8) j • V j) -
        (∑ j : Fin 2, klProxDist q_pr (fun j => 1 * inner ℝ (rot90DGroup (pos 0 + 500000) q') (rot90DGroup (pos j + 500000) (k' j))) (1 / 8) j • V j)‖ ≤ _ at h1
      rw [hg_eq, hg'_eq] at h1
      exact le_trans h1 (by norm_num)
    · have h2 := hc.2.1
      rw [hμ] at h2
      simp only [sub_zero] at h2
      have heq : -(8 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -1 := by norm_num
      simpa only [heq, Nat.cast_ofNat] using h2

end Witnesses

end TheoryLab.NNSubRiemannian
