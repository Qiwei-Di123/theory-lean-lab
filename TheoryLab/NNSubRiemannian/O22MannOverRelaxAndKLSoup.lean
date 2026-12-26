import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O19ProjSubgradNS3IterAndCond
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.A21LoRASoupRoPEQKAndBlock

/-!
# O22 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × A21` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# Hilbert `Mann–Krasnoselskii` Over-Relaxed (`λ ∈ (0, 2)`) Fejér Monotonicity & `O(1/T)` Regularity, `gradClip` Over-Relaxation & `KL`-Optimal `LoRA` Soup Merging

Formalizes three cross-pillar optimization theorems uniting `O18`, `O19`, `O20`, `O21`, and `A21`:

1. **Hilbert-Space `Mann–Krasnoselskii` Over-Relaxed Fejér Monotonicity & `O(1/T)` Regularity
   (`hilbert_mann_fejer_monotone`)**:
   - Over ANY real inner-product space `E`, for ANY firmly non-expansive `P : E → E` with fixed point
     `P xStar = xStar`, ANY relaxation `lam ∈ (0, 2)` (including over-relaxation `1 < lam < 2`!),
     and `x (t + 1) = (1 - lam) • x t + lam • P (x t)`:
     - Exact Fejér descent:
       **`‖x (t + 1) - xStar‖² ≤ ‖x t - xStar‖² - ((2 - lam) / lam) * ‖x (t + 1) - x t‖²`**;
     - Telescoping step-residual energy bound:
       **`∑_{t < T} ‖x (t + 1) - x t‖² ≤ (lam / (2 - lam)) * ‖x 0 - xStar‖²`**;
     - `O(1/T)` asymptotic regularity (`1 ≤ T`):
       **`∃ t < T, ‖x (t + 1) - x t‖² ≤ (lam / ((2 - lam) * T)) * ‖x 0 - xStar‖²`**!

2. **Over-Relaxed `O19.gradClip` Direct Corollary (`gradclip_overrelaxed_fejer`)**:
   - Reuses `O19.hilbert_grad_clip_firm_nonexp` & `O18.gradClip`.
   - For ANY `C > 0`, `lam ∈ (0, 2)`, and `‖xStar‖ ≤ C`, proves `x (t + 1) = (1 - lam) • x t + lam • gradClip C (x t)`
     obeys exact Fejér descent & `O(1/T)` step-residual decay!

3. **`KL`-Optimal `LoRA` Model-Soup Merging (`lora_soup_optimal_kl_merge`)**:
   - Composes `O20.kl_prox_exact_softmax` (`klProxDist q ℓ η`) with `A21.lora_soup_pythagorean_and_bound`.
   - Proves softmax-weighted adapter merging uniquely minimizes `η * ∑ w_s ℓ_s + klDiv w q` on
     all strictly positive `w ∈ Δ_M` AND strictly obeys the exact Pythagorean diversity identity
     & uniform Frobenius forward-norm envelope!

4. **Concrete Quantitative Witnesses (`mann_mirrormerge_o22_witness`)**:
   - `ℝ²` over-relaxed `gradClip 5` (`lam = 3/2`, `x₀ = (6, 8) → x₁ = (3/2, 2)`):
     exact **`25/4 ≤ 100 - (1/3) * (225/4) = 325/4`**;
   - `M = 2` `KL`-optimal `LoRA` soup (`q = (1/2, 1/2), ℓ = (0, 1), η = log 2 → w* = (2/3, 1/3)`):
     exact Pythagorean diversity identity & Frobenius bound;
   - Over-relaxed `lam = 3/2, T = 12`: exact regularity factor `1 / 4`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert `Mann–Krasnoselskii` Over-Relaxed Fejér Monotonicity & `O(1/T)` Regularity -/

section MannFejer

/-- **O22 Theorem 1 (Hilbert-Space `Mann–Krasnoselskii` Over-Relaxed Fejér Monotonicity & `O(1/T)` Regularity)**:
Over ANY real inner-product space `E`, for ANY relaxation `lam ∈ (0, 2)`, map `P : E → E`
satisfying firm non-expansiveness at `xStar` (`‖P u - xStar‖² + ‖u - P u‖² ≤ ‖u - xStar‖²`),
and trajectory `x (t + 1) = (1 - lam) • x t + lam • P (x t)` for `t < T`:
1. Per-step Fejér descent:
   `∀ t < T, ‖x (t + 1) - xStar‖² ≤ ‖x t - xStar‖² - ((2 - lam) / lam) * ‖x (t + 1) - x t‖²`;
2. Telescoping residual sum:
   `∑_{t < T} ‖x (t + 1) - x t‖² ≤ (lam / (2 - lam)) * ‖x 0 - xStar‖²`;
3. `O(1/T)` asymptotic regularity (`1 ≤ T`):
   `∃ t < T, ‖x (t + 1) - x t‖² ≤ (lam / ((2 - lam) * T)) * ‖x 0 - xStar‖²`! -/
theorem hilbert_mann_fejer_monotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E → E) (x : ℕ → E) (xStar : E) {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (T : ℕ)
    (hfirm : ∀ u : E, ‖P u - xStar‖ ^ 2 + ‖u - P u‖ ^ 2 ≤ ‖u - xStar‖ ^ 2)
    (hstep : ∀ t < T, x (t + 1) = (1 - lam) • x t + lam • P (x t)) :
    (∀ t < T, ‖x (t + 1) - xStar‖ ^ 2 ≤
      ‖x t - xStar‖ ^ 2 - ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2) ∧
    (∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2) ∧
    (1 ≤ T → ∃ t < T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2) := by
  have h2m : 0 < 2 - lam := by linarith
  have hcoeff_pos : 0 < (2 - lam) / lam := div_pos h2m hlam0
  have haff : ∀ a b : E,
      ‖(1 - lam) • a + lam • b‖ ^ 2 =
        (1 - lam) * ‖a‖ ^ 2 + lam * ‖b‖ ^ 2 - lam * (1 - lam) * ‖a - b‖ ^ 2 := by
    intro a b
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have hfejer : ∀ t < T, ‖x (t + 1) - xStar‖ ^ 2 ≤
      ‖x t - xStar‖ ^ 2 - ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2 := by
    intro t ht
    have hx_sub : x (t + 1) - xStar = (1 - lam) • (x t - xStar) + lam • (P (x t) - xStar) := by
      rw [hstep t ht, smul_sub, smul_sub]; module
    have hdiff_ab : (x t - xStar) - (P (x t) - xStar) = x t - P (x t) := by abel
    have hstep_d : x (t + 1) - x t = lam • (P (x t) - x t) := by
      rw [hstep t ht]; module
    have hres_sq : ‖x (t + 1) - x t‖ ^ 2 = lam ^ 2 * ‖x t - P (x t)‖ ^ 2 := by
      rw [hstep_d, norm_smul, Real.norm_eq_abs, abs_of_pos hlam0, mul_pow, norm_sub_rev]
    have h1 := haff (x t - xStar) (P (x t) - xStar)
    rw [← hx_sub, hdiff_ab] at h1
    have hf := hfirm (x t)
    have hmul : lam * ‖P (x t) - xStar‖ ^ 2 ≤ lam * (‖x t - xStar‖ ^ 2 - ‖x t - P (x t)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam0.le
    have hterm_eq : ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2 =
        lam * (2 - lam) * ‖x t - P (x t)‖ ^ 2 := by
      rw [hres_sq]; field_simp [hlam0.ne']
    linarith
  have htele : ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2 := by
    have hind : ∀ n : ℕ, n ≤ T →
        ((2 - lam) / lam) * ∑ t ∈ Finset.range n, ‖x (t + 1) - x t‖ ^ 2 ≤
          ‖x 0 - xStar‖ ^ 2 - ‖x n - xStar‖ ^ 2 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hp := ih (Nat.le_of_succ_le hk)
        have hf := hfejer k hk
        rw [Finset.sum_range_succ]; linarith
    have hfin := hind T le_rfl
    have hdrop : ((2 - lam) / lam) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
        ‖x 0 - xStar‖ ^ 2 := by linarith [sq_nonneg ‖x T - xStar‖]
    have hmul := mul_le_mul_of_nonneg_left hdrop (div_nonneg hlam0.le h2m.le)
    have hcancel : (lam / (2 - lam)) * ((2 - lam) / lam) = 1 := by
      field_simp [hlam0.ne', h2m.ne']
    linarith [show (lam / (2 - lam)) *
        (((2 - lam) / lam) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2) =
        ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 by rw [← mul_assoc, hcancel, one_mul]]
  refine ⟨hfejer, htele, ?_⟩
  intro hT
  by_contra hno
  push_neg at hno
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : ∑ _t ∈ Finset.range T, (lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2 <
      ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      fun t ht => hno t (Finset.mem_range.mp ht)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hsimp : (T : ℝ) * ((lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2) =
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2 := by
    field_simp [hT_pos.ne', h2m.ne']
  linarith

end MannFejer

/-! ### 2. Over-Relaxed `O19.gradClip` Direct Corollary (`O18 × O19`) -/

section GradClipMann

/-- **O22 Theorem 2 (Over-Relaxed `O19.gradClip` Fejér Monotonicity & `O(1/T)` Regularity)**:
Reusing `O19.hilbert_grad_clip_firm_nonexp` & `O18.gradClip`, for ANY `C > 0`, `lam ∈ (0, 2)`,
and `‖xStar‖ ≤ C`, proves `x (t + 1) = (1 - lam) • x t + lam • gradClip C (x t)` obeys
exact Fejér descent and `O(1/T)` step-residual decay! -/
theorem gradclip_overrelaxed_fejer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (x : ℕ → E) (xStar : E) (hxStar : ‖xStar‖ ≤ C) (T : ℕ)
    (hstep : ∀ t < T, x (t + 1) = (1 - lam) • x t + lam • gradClip C (x t)) :
    (∀ t < T, ‖x (t + 1) - xStar‖ ^ 2 ≤
      ‖x t - xStar‖ ^ 2 - ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2) ∧
    (∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2) ∧
    (1 ≤ T → ∃ t < T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2) := by
  have hfix : gradClip C xStar = xStar := if_pos hxStar
  refine hilbert_mann_fejer_monotone (gradClip C) x xStar hlam0 hlam2 T ?_ hstep
  intro u
  have hf := (hilbert_grad_clip_firm_nonexp (E := E) hC u xStar).1
  rw [hfix, sub_self, sub_zero] at hf
  exact hf

end GradClipMann

/-! ### 3. `KL`-Optimal `LoRA` Model-Soup Merging (`O20 × A21`) -/

section KLLoRASoup

/-- **O22 Theorem 3 (`KL`-Optimal `LoRA` Model-Soup Merging)**:
Composes `O20.kl_prox_exact_softmax` with `A21.lora_soup_pythagorean_and_bound`:
For ANY `M ≥ 1`, positive prior `q : Fin M → ℝ` (`∑ q = 1`), adapter validation losses
`ℓ : Fin M → ℝ`, inverse temp `η : ℝ`, adapters `(B_s, A_s)`, and input `x : Fin n → ℝ`:
Let `w* = klProxDist q ℓ η`. Then:
1. `w*` uniquely minimizes `η * ∑ w_s ℓ_s + klDiv w q` over all strictly positive `w ∈ Δ_M`;
2. The merged `LoRA` output `loraSoupAct w* B A x` obeys the exact Pythagorean diversity identity
   and uniform Frobenius norm envelope! -/
theorem lora_soup_optimal_kl_merge {M m r n : ℕ} (hM : 1 ≤ M)
    (q ℓ : Fin M → ℝ) (η : ℝ) (hq : ∀ s, 0 < q s) (hsq : ∑ s : Fin M, q s = 1)
    (B : Fin M → Fin m → Fin r → ℝ) (A : Fin M → Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    let wStar := klProxDist q ℓ η
    (∀ w : Fin M → ℝ, (∀ s, 0 < w s) → ∑ s : Fin M, w s = 1 →
      ((η * ∑ s : Fin M, w s * ℓ s + klDiv w q) -
        (η * ∑ s : Fin M, wStar s * ℓ s + klDiv wStar q) = klDiv w wStar) ∧
      0 ≤ klDiv w wStar ∧ (klDiv w wStar = 0 ↔ w = wStar)) ∧
    (∑ s : Fin M, wStar s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
      (∑ i : Fin m, loraSoupAct wStar B A x i ^ 2) +
        ∑ s : Fin M, wStar s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct wStar B A x i) ^ 2) ∧
    (∑ i : Fin m, loraSoupAct wStar B A x i ^ 2 ≤
      (∑ s : Fin M, wStar s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2)) := by
  intro wStar
  have hkl := kl_prox_exact_softmax hM q ℓ η hq hsq
  have hsoup := lora_soup_pythagorean_and_bound wStar
    (fun s => (hkl.1.2.1 s).le) hkl.1.2.2 B A x
  exact ⟨hkl.2, hsoup.1, hsoup.2.2⟩

end KLLoRASoup

/-! ### 4. Concrete Quantitative Witnesses (`mann_mirrormerge_o22_witness`) -/

section Witnesses

/-- **O22 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `ℝ²` over-relaxed `gradClip 5` (`lam = 3/2`, `x₀ = (6, 8) → x₁ = (3/2, 2)`, `xStar = 0`):
   exact **`‖x₁‖² = 25/4 ≤ 325/4 = ‖x₀‖² - (1/3) * ‖x₁ - x₀‖²`**;
2. `M = 2` `KL`-optimal `LoRA` soup (`q = (1/2, 1/2), ℓ = (0, 1), η = log 2 → w* = (2/3, 1/3)`);
3. Over-relaxed `lam = 3/2, T = 12`: exact regularity factor **`lam / ((2 - lam) * T) = 1 / 4`**! -/
theorem mann_mirrormerge_o22_witness :
    (let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let x₁ : EuclideanSpace ℝ (Fin 2) := (1 - (3 / 2 : ℝ)) • x₀ + (3 / 2 : ℝ) • gradClip 5 x₀
     ‖x₁‖ ^ 2 = 25 / 4 ∧ ‖x₀‖ ^ 2 = 100 ∧ ‖x₁ - x₀‖ ^ 2 = 225 / 4 ∧
     ‖x₁‖ ^ 2 ≤ ‖x₀‖ ^ 2 - ((2 - (3 / 2 : ℝ)) / (3 / 2 : ℝ)) * ‖x₁ - x₀‖ ^ 2) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ℓ : Fin 2 → ℝ := ![0, 1]
     klProxDist q ℓ (Real.log 2) 0 = 2 / 3 ∧
     klProxDist q ℓ (Real.log 2) 1 = 1 / 3) ∧
    ((3 / 2 : ℝ) / ((2 - 3 / 2) * 12) = 1 / 4) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x₀ x₁
    have hx0n : ‖x₀‖ = 10 := by
      have hsq : ‖x₀‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg x₀]
    have hclip : gradClip 5 x₀ = (1 / 2 : ℝ) • x₀ := by
      unfold gradClip; rw [if_neg (by rw [hx0n]; norm_num), hx0n]; norm_num
    have h1sq : ‖x₁‖ ^ 2 = 25 / 4 := by
      dsimp only [x₁]; rw [hclip, EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
    have h0sq : ‖x₀‖ ^ 2 = 100 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
    have hdsq : ‖x₁ - x₀‖ ^ 2 = 225 / 4 := by
      dsimp only [x₁]; rw [hclip, EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
    let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun t => if t = 0 then x₀ else x₁
    have hf := (gradclip_overrelaxed_fejer (E := EuclideanSpace ℝ (Fin 2))
      (C := 5) (lam := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
      seq 0 (by simp) 1 (fun t ht => by
        have : t = 0 := by omega
        subst this; simp [seq, x₁])).1 0 (by norm_num)
    simp only [seq, sub_zero] at hf
    exact ⟨h1sq, h0sq, hdsq, hf⟩
  · intro q ℓ
    have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hZ : klProxZ q ℓ (Real.log 2) = 3 / 4 := by
      unfold klProxZ; simp [q, ℓ, Fin.sum_univ_two, hexp]; norm_num
    exact ⟨by unfold klProxDist; rw [hZ]; simp [q, ℓ]; norm_num,
      by unfold klProxDist; rw [hZ]; simp [q, ℓ, hexp]; norm_num⟩

end Witnesses

end TheoryLab.NNSubRiemannian
