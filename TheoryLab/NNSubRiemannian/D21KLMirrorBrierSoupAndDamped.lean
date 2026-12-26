import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro
import TheoryLab.NNSubRiemannian.D18BrierAndPolyakRuppert
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O21ProxComplexityAndRoPEGauge
import TheoryLab.NNSubRiemannian.M20TP3DPrefixAndMI

/-!
# D21 (`D15 × D18 × D19 × D20 × O20 × O21 × O22 × M20` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`):
# `KL` Mirror-Descent Telescoping Regret (`log K / η`), Exact `Brier` Ensemble Diversity Gain & Damped Resolvent Linear Rate

Formalizes three learning-dynamics & ensemble theorems uniting `D15`, `D18`, `O20`, `O21`, and `M20`:

1. **`KL` Mirror-Descent (`Exponentiated Gradient`) Lookahead Regret (`kl_mirror_descent_regret`)**:
   - Reuses `O20.kl_prox_exact_softmax`, `O20.klProxDist`, `D15.klDiv`, and `M20.finEnt`.
   - For ANY `K ≥ 1`, `η > 0`, positive prior `p 0` and comparator `u` on `Δ_K`, losses `ℓ : ℕ → Fin K → ℝ`,
     and updates `p (t + 1) = klProxDist (p t) (ℓ t) η`:
     - Exact per-step 3-point identity:
       **`η * ∑_i (p (t + 1) i - u i) * ℓ t i = klDiv u (p t) - klDiv u (p (t + 1)) - klDiv (p (t + 1)) (p t)`**;
     - Telescoping regret bound (ALL `T : ℕ`):
       **`∑_{t < T} ∑_i (p (t + 1) i - u i) * ℓ t i ≤ klDiv u (p 0) / η`**;
     - Uniform-prior corollary (`p 0 i = 1 / K`): **`≤ Real.log K / η`**!

2. **Exact `Brier` Ensemble Diversity Gain (`brier_ensemble_jensen_gain`)**:
   - Reuses `D18.brierLoss` and `M17.collProb`.
   - For ANY `M, K : ℕ`, convex weights `w ∈ Δ_M`, forecasts `q : Fin M → Fin K → ℝ` (`∑_i q s i = 1`),
     merged `qBar i = ∑_s w s * q s i`, and ANY true distribution `p` (`∑ p = 1`):
     **`(∑_s w s * brierLoss p (q s)) - brierLoss p qBar = ∑_s w s * ∑_i (q s i - qBar i) ^ 2 ≥ 0`**
     (exact **label-independent** ensemble diversity gain)!

3. **Damped `Proximal-Point` Strict Linear Contraction (`damped_prox_linear_rate`)**:
   - Reuses `O21.hilbert_proximal_firm_nonexp`.
   - Over ANY real inner-product space `E`, for `0 < lam ≤ 1`, `η > 0`, `μ > 0`, `μ`-strongly monotone `T`
     with `T xStar = 0`, `u + η • T u = x`, and `x' = (1 - lam) • x + lam • u`:
     **`‖x' - xStar‖ ≤ (1 - lam + lam / (1 + η * μ)) * ‖x - xStar‖`** with strict factor `< 1`!

4. **Concrete Quantitative Witnesses (`mirror_brier_damped_d21_witness`)**:
   - `K = 2` mirror-descent 1-step telescoping (`p₀ = (1/2, 1/2), ℓ₀ = (0, 1), η = log 2, u = (1/2, 1/2)`);
   - `M = 2, K = 2` Brier ensemble (`q₀ = (1, 0), q₁ = (0, 1), w = (1/2, 1/2)`):
     exact diversity gain **`1 / 2`** for **every** true distribution `p` with `∑ p = 1`!
   - `ℝ²` damped resolvent (`μ = 2, η = 1, lam = 1/2`): exact contraction factor **`2 / 3 < 1`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `KL` Mirror-Descent Lookahead Regret (`O20 × D15 × M20`) -/

section KLMirrorRegret

/-- **D21 Theorem 1 (`KL` Mirror-Descent Lookahead Regret `≤ log K / η`)**:
Reusing `O20.kl_prox_exact_softmax`, `O20.klProxDist`, `D15.klDiv`, and `M20.finEnt`:
For ANY `K ≥ 1`, `η > 0`, losses `ℓ : ℕ → Fin K → ℝ`, strictly positive `p : ℕ → Fin K → ℝ`
(`∑ (p 0) = 1`, `∀ t < T, p (t + 1) = klProxDist (p t) (ℓ t) η`), and strictly positive
comparator `u : Fin K → ℝ` (`∑ u = 1`):
1. Exact per-step 3-point identity:
   `η * ∑_i (p (t + 1) i - u i) * ℓ t i = klDiv u (p t) - klDiv u (p (t + 1)) - klDiv (p (t + 1)) (p t)`;
2. Exact telescoping regret bound:
   `∑_{t < T} ∑_i (p (t + 1) i - u i) * ℓ t i ≤ klDiv u (p 0) / η`;
3. Uniform-prior corollary (`p 0 = fun _ => 1 / K`): **`≤ Real.log K / η`**! -/
theorem kl_mirror_descent_regret {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (ℓ : ℕ → Fin K → ℝ) (p : ℕ → Fin K → ℝ) (u : Fin K → ℝ) (T : ℕ)
    (hp0_pos : ∀ i, 0 < p 0 i) (hsp0 : ∑ i : Fin K, p 0 i = 1)
    (hu_pos : ∀ i, 0 < u i) (hsu : ∑ i : Fin K, u i = 1)
    (hstep : ∀ t < T, p (t + 1) = klProxDist (p t) (ℓ t) η) :
    (∀ t < T, η * ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i =
      klDiv u (p t) - klDiv u (p (t + 1)) - klDiv (p (t + 1)) (p t)) ∧
    (∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤ klDiv u (p 0) / η) ∧
    ((p 0 = fun _ => 1 / (K : ℝ)) →
      ∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤ Real.log K / η) := by
  have hp_inv : ∀ t : ℕ, t ≤ T → (∀ i, 0 < p t i) ∧ ∑ i : Fin K, p t i = 1 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hp0_pos, hsp0⟩
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hkl := (kl_prox_exact_softmax hK (p k) (ℓ k) η hprev.1 hprev.2).1
      rw [hstep k hk]
      exact ⟨hkl.2.1, hkl.2.2⟩
  have h3pt : ∀ t < T, η * ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i =
      klDiv u (p t) - klDiv u (p (t + 1)) - klDiv (p (t + 1)) (p t) := by
    intro t ht
    have hpt := hp_inv t (Nat.le_of_lt ht)
    have hkl := (kl_prox_exact_softmax hK (p t) (ℓ t) η hpt.1 hpt.2).2 u hu_pos hsu
    have h1 := hkl.1
    rw [← hstep t ht] at h1
    have hlin : η * ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i =
        η * ∑ i : Fin K, p (t + 1) i * ℓ t i - η * ∑ i : Fin K, u i * ℓ t i := by
      have : ∀ i : Fin K, (p (t + 1) i - u i) * ℓ t i =
          p (t + 1) i * ℓ t i - u i * ℓ t i := fun i => by ring
      simp_rw [this]; rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  have hkl_nn : ∀ r q : Fin K → ℝ, (∀ i, 0 < r i) → (∀ i, 0 < q i) →
      ∑ i : Fin K, r i = 1 → ∑ i : Fin K, q i = 1 → 0 ≤ klDiv r q := by
    intro r q hr hq hsr hsq
    have h := (log_sum_ineq Finset.univ r q (fun i _ => (hr i).le) (fun i _ => hq i)
      (by rw [hsr]; norm_num) (by rw [hsq]; norm_num)).1
    rw [hsr, hsq, div_one, Real.log_one, mul_zero] at h
    exact h
  have htele : ∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤
      klDiv u (p 0) / η := by
    have hind : ∀ n : ℕ, n ≤ T →
        η * ∑ t ∈ Finset.range n, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤
          klDiv u (p 0) - klDiv u (p n) := by
      intro n
      induction n with
      | zero => intro _; simp [klDiv]
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have h3 := h3pt k hk
        have hpt := hp_inv k (Nat.le_of_lt hk)
        have hpt1 := hp_inv (k + 1) hk
        have hnn := hkl_nn (p (k + 1)) (p k) hpt1.1 hpt.1 hpt1.2 hpt.2
        rw [Finset.sum_range_succ, mul_add]
        linarith
    have hfin := hind T le_rfl
    have hTp := hp_inv T le_rfl
    have huT := hkl_nn u (p T) hu_pos hTp.1 hsu hTp.2
    exact (le_div_iff₀' hη).mpr (by linarith)
  refine ⟨h3pt, htele, ?_⟩
  intro hunif
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkl_unif : klDiv u (p 0) = Real.log K - finEnt u := by
    rw [hunif]; unfold klDiv finEnt
    have hterm : ∀ i : Fin K, u i * Real.log (u i / (1 / (K : ℝ))) =
        u i * Real.log (u i) + u i * Real.log K := by
      intro i
      rw [show u i / (1 / (K : ℝ)) = u i * (K : ℝ) by field_simp [hKpos.ne'],
        Real.log_mul (hu_pos i).ne' hKpos.ne']; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsu, one_mul]; ring
  have hent_nn : 0 ≤ finEnt u := by
    unfold finEnt; rw [neg_nonneg]
    refine Finset.sum_nonpos fun i _ => ?_
    have hle1 : u i ≤ 1 :=
      (Finset.single_le_sum (f := u) (fun j _ => (hu_pos j).le) (Finset.mem_univ i)).trans_eq hsu
    exact mul_nonpos_of_nonneg_of_nonpos (hu_pos i).le (Real.log_nonpos (hu_pos i).le hle1)
  have hle : klDiv u (p 0) ≤ Real.log K := by linarith
  exact le_trans htele (div_le_div_of_nonneg_right hle hη.le)

end KLMirrorRegret

/-! ### 2. Exact `Brier` Ensemble Diversity Gain (`D18 × A21`) -/

section BrierEnsemble

/-- **D21 Theorem 2 (Exact Label-Independent `Brier` Ensemble Diversity Gain)**:
Reusing `D18.brierLoss`, for ANY `M, K : ℕ`, convex weights `w : Fin M → ℝ` (`0 ≤ w_s, ∑ w_s = 1`),
ensemble forecasts `q : Fin M → Fin K → ℝ`, merged prediction `qBar i = ∑_s w_s * q s i`,
and ANY true distribution `p : Fin K → ℝ` (`∑ p = 1`):
`(∑_s w_s * brierLoss p (q s)) - brierLoss p qBar = ∑_s w_s * ∑_i (q s i - qBar i) ^ 2 ≥ 0`! -/
theorem brier_ensemble_jensen_gain {M K : ℕ}
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (p : Fin K → ℝ) (hsp : ∑ i : Fin K, p i = 1)
    (q : Fin M → Fin K → ℝ) :
    let qBar : Fin K → ℝ := fun i => ∑ s : Fin M, w s * q s i
    ((∑ s : Fin M, w s * brierLoss p (q s)) - brierLoss p qBar =
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2) ∧
    brierLoss p qBar ≤ ∑ s : Fin M, w s * brierLoss p (q s) := by
  intro qBar
  have hrew : ∀ r : Fin K → ℝ, brierLoss p r = 1 - 2 * ∑ i : Fin K, p i * r i + collProb r := by
    intro r; unfold brierLoss
    have ht : ∀ i : Fin K, p i * (1 - 2 * r i + collProb r) =
        p i - 2 * (p i * r i) + p i * collProb r := fun i => by ring
    simp_rw [ht]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp]
    ring
  have hlin : ∑ s : Fin M, w s * ∑ i : Fin K, p i * q s i = ∑ i : Fin K, p i * qBar i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [qBar]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hvar : ∑ s : Fin M, w s * collProb (q s) - collProb qBar =
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2 := by
    unfold collProb
    have hswap1 : ∑ s : Fin M, w s * ∑ i : Fin K, q s i ^ 2 =
        ∑ i : Fin K, ∑ s : Fin M, w s * q s i ^ 2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hswap2 : ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2 =
        ∑ i : Fin K, ∑ s : Fin M, w s * (q s i - qBar i) ^ 2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap1, hswap2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt : ∀ s : Fin M, w s * (q s i - qBar i) ^ 2 =
        w s * q s i ^ 2 - 2 * qBar i * (w s * q s i) + w s * qBar i ^ 2 := fun s => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hsw, one_mul]
    have hqb : ∑ s : Fin M, w s * q s i = qBar i := rfl
    rw [hqb]; ring
  have hLHS : ∑ s : Fin M, w s * brierLoss p (q s) =
      1 - 2 * ∑ i : Fin K, p i * qBar i + ∑ s : Fin M, w s * collProb (q s) := by
    have ht : ∀ s : Fin M, w s * brierLoss p (q s) =
        w s - 2 * (w s * ∑ i : Fin K, p i * q s i) + w s * collProb (q s) := fun s => by
      rw [hrew (q s)]; ring
    simp_rw [ht]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsw, hlin]
  have hid : (∑ s : Fin M, w s * brierLoss p (q s)) - brierLoss p qBar =
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2 := by
    rw [hLHS, hrew qBar]; linarith
  have hnn : 0 ≤ ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨hid, by linarith⟩

end BrierEnsemble

/-! ### 3. Damped `Proximal-Point` Strict Linear Rate (`O21 × O22`) -/

section DampedProx

/-- **D21 Theorem 3 (Damped `Proximal-Point` Strict Linear Contraction)**:
Reusing `O21.hilbert_proximal_firm_nonexp`, over ANY real inner-product space `E`, for
`0 < lam ≤ 1`, `η > 0`, `μ > 0`, `μ`-strongly monotone `T` with `T xStar = 0`,
`u + η • T u = x`, and damped update `x' = (1 - lam) • x + lam • u`:
`‖x' - xStar‖ ≤ (1 - lam + lam / (1 + η * μ)) * ‖x - xStar‖` AND
`0 < 1 - lam + lam / (1 + η * μ) ∧ 1 - lam + lam / (1 + η * μ) < 1`! -/
theorem damped_prox_linear_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) (xStar x u : E) {lam η μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hη : 0 < η) (hμ : 0 < μ)
    (hzero : T xStar = 0) (hu : u + η • T u = x)
    (hsm : μ * ‖u - xStar‖ ^ 2 ≤ inner ℝ (T u - T xStar) (u - xStar)) :
    let x' := (1 - lam) • x + lam • u
    let ρ := 1 - lam + lam / (1 + η * μ)
    ‖x' - xStar‖ ≤ ρ * ‖x - xStar‖ ∧ 0 < ρ ∧ ρ < 1 := by
  intro x' ρ
  have hv : xStar + η • T xStar = xStar := by rw [hzero, smul_zero, add_zero]
  have hprox := (hilbert_proximal_firm_nonexp T hη hu hv).2 hμ hsm
  have hrew : x' - xStar = (1 - lam) • (x - xStar) + lam • (u - xStar) := by
    dsimp only [x']; rw [smul_sub, smul_sub]; module
  have hnorm : ‖x' - xStar‖ ≤ ρ * ‖x - xStar‖ := by
    rw [hrew]
    calc ‖(1 - lam) • (x - xStar) + lam • (u - xStar)‖
        ≤ ‖(1 - lam) • (x - xStar)‖ + ‖lam • (u - xStar)‖ := norm_add_le _ _
      _ = (1 - lam) * ‖x - xStar‖ + lam * ‖u - xStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_pos hlam0]
      _ ≤ (1 - lam) * ‖x - xStar‖ + lam * ((1 / (1 + η * μ)) * ‖x - xStar‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hprox hlam0.le) _
      _ = ρ * ‖x - xStar‖ := by dsimp only [ρ]; ring
  have hden : 0 < 1 + η * μ := by linarith [mul_pos hη hμ]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [div_pos hlam0 hden]
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    have hlt : lam / (1 + η * μ) < lam := by
      rw [div_lt_iff₀ hden]; nlinarith [mul_pos hη hμ]
    linarith
  exact ⟨hnorm, hρ_pos, hρ_lt1⟩

end DampedProx

/-! ### 4. Concrete Quantitative Witnesses (`mirror_brier_damped_d21_witness`) -/

section Witnesses

/-- **D21 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `K = 2` mirror-descent 1-step telescoping (`p₀ = (1/2, 1/2), ℓ₀ = (0, 1), η = log 2, u = (1/2, 1/2)`);
2. `M = 2, K = 2` Brier ensemble (`q₀ = (1, 0), q₁ = (0, 1), w = (1/2, 1/2)`):
   exact label-independent diversity gain **`1 / 2`** for EVERY `p` with `∑ p = 1`;
3. `ℝ²` damped resolvent (`μ = 2, η = 1, lam = 1/2`): exact contraction factor **`2 / 3 < 1`**! -/
theorem mirror_brier_damped_d21_witness :
    (let p0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ℓ : ℕ → Fin 2 → ℝ := fun _ => ![0, 1]
     let p : ℕ → Fin 2 → ℝ := fun t => if t = 0 then p0 else klProxDist p0 (ℓ 0) (Real.log 2)
     ∑ t ∈ Finset.range 1, ∑ i : Fin 2, (p (t + 1) i - p0 i) * ℓ t i ≤ 1) ∧
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
     ∀ p : Fin 2 → ℝ, ∑ i : Fin 2, p i = 1 →
       (∑ s : Fin 2, w s * brierLoss p (q s)) -
         brierLoss p (fun i => ∑ s : Fin 2, w s * q s i) = 1 / 2) ∧
    (let ρ := 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 + (1 : ℝ) * 2)
     ρ = 2 / 3 ∧ ρ < 1) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro p0 ℓ p
    have hreg := (kl_mirror_descent_regret (K := 2) (by norm_num)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) ℓ p p0 1
      (fun i => by fin_cases i <;> norm_num [p, p0])
      (by simp [p, p0, Fin.sum_univ_two]; norm_num)
      (fun i => by fin_cases i <;> norm_num [p0])
      (by simp [p0, Fin.sum_univ_two]; norm_num)
      (fun t ht => by
        have : t = 0 := by omega
        subst this; simp [p])).2.2
      (by funext i; fin_cases i <;> simp [p, p0])
    have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    simpa [div_self hlog_ne] using hreg
  · intro w q p hsp
    have hb := (brier_ensemble_jensen_gain w
      (fun s => by fin_cases s <;> norm_num [w])
      (by simp [w, Fin.sum_univ_two]; norm_num) p hsp q).1
    rw [hb]
    simp [w, q, Fin.sum_univ_two]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
