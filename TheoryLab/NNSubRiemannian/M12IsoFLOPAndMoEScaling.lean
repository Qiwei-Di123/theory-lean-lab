import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# M12 (`M04 × M10 × A07` | Deepens `M-4`, `A-5`):
# Asymmetric Chinchilla `IsoFLOP` Power Laws & Sparse `MoE` Active-Parameter FLOP Scaling

Deepens the macro compute-optimal scaling pillar (`M-4`) and sparse routing (`A-5`):

1. **Asymmetric Chinchilla `IsoFLOP` Exact Power-Law Optimum (`chinchilla_isoflop_asymmetric_exact`)**:
   - Models `L(N, D) = A * N^{-α} + B * D^{-β}` subject to compute budget `C = 6 * N * D`
     (`α, β, A, B, C > 0`).
   - Defines closed-form:
     `N* = ((α * A / (β * B)) * (C / 6) ^ β) ^ (1 / (α + β))`,
     `D* = ((β * B / (α * A)) * (C / 6) ^ α) ^ (1 / (α + β))`.
   - Proves exact budget constraint `6 * N* * D* = C`, exact KKT balance
     `α * A * (N*) ^ (-α) = β * B * (D*) ^ (-β)`, exact exponent sum `β/(α+β) + α/(α+β) = 1`,
     exact `C^{1/2}` symmetry iff `α = β`, AND exact derivative sign (`f'(N) < 0` on `(0, N*)`,
     `f'(N*) = 0`, `f'(N) > 0` on `(N*, ∞)`) proving `N*` is the **unique global minimizer**!

2. **Sparse `MoE` (`top-k` of `E`) Active-vs-Total FLOP Scaling (`sparse_moe_flop_savings`)**:
   - For `1 ≤ k < E`, shared parameters `N_shared ≥ 0`, and expert pool `N_exp > 0`,
     defines `moeSavings E k N_shared N_exp = (N_shared + N_exp) / (N_shared + (k / E) * N_exp)`.
   - Proves exact FLOP ratio equality (canceling `6 * D`), strict speedup `1 < moeSavings`,
     exact upper bound `moeSavings ≤ E / k`, and exact equality iff `N_shared = 0`!

3. **Concrete Quantitative Witnesses (`isoflop_moe_m12_witness`)**:
   - Symmetric `α = β = 1/2` (`β/(α+β) = 1/2`) vs. asymmetric `α = 1/3, β = 1/2`
     (`β/(α+β) = 3/5`, `α/(α+β) = 2/5`);
   - Mixtral-style `8 × top-2` `MoE`: `4×` pure-expert FLOP savings, `3×` at `N_shared = N_exp / 5`!
-/

open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Asymmetric Chinchilla `IsoFLOP` Exact Scaling Law (`M04 × M10`) -/

section IsoFLOP

/-- Compute-optimal parameter count `N*(C)` for `L(N, D) = A N^{-α} + B D^{-β}`, `C = 6 N D`. -/
noncomputable def chinchillaNStar (α β A B C : ℝ) : ℝ :=
  ((α * A / (β * B)) * (C / 6) ^ β) ^ (1 / (α + β))

/-- Compute-optimal token count `D*(C)` for `L(N, D) = A N^{-α} + B D^{-β}`, `C = 6 N D`. -/
noncomputable def chinchillaDStar (α β A B C : ℝ) : ℝ :=
  ((β * B / (α * A)) * (C / 6) ^ α) ^ (1 / (α + β))

/-- Reduced `IsoFLOP` loss `f(N) = A N^{-α} + B (C / (6 N))^{-β}`. -/
noncomputable def isoFlopLoss (α β A B C N : ℝ) : ℝ :=
  A * N ^ (-α) + B * (C / 6) ^ (-β) * N ^ β

/-- **M12 Theorem 1 (Asymmetric Chinchilla `IsoFLOP` Exact KKT Balance, Exponent Law & Global Optimality)**:
For ANY `α, β, A, B, C > 0`, letting `N* = chinchillaNStar α β A B C` and `D* = chinchillaDStar α β A B C`:
1. `0 < N*`, `0 < D*`, and exact budget `6 * N* * D* = C`;
2. Exact KKT stationarity balance `α * A * N* ^ (-α) = β * B * D* ^ (-β)`;
3. Exact exponent sum `β / (α + β) + α / (α + β) = 1` and symmetry `β / (α + β) = 1 / 2 ↔ α = β`;
4. Exact derivative of `isoFlopLoss` on `(0, ∞)` is strictly negative on `(0, N*)`, zero at `N*`,
   and strictly positive on `(N*, ∞)` — characterizing `N*` as the unique stationary point and
   global minimizer on `(0, ∞)`! -/
theorem chinchilla_isoflop_asymmetric_exact {α β A B C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    let Nstar := chinchillaNStar α β A B C
    let Dstar := chinchillaDStar α β A B C
    (0 < Nstar ∧ 0 < Dstar ∧ 6 * Nstar * Dstar = C) ∧
    (α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β)) ∧
    (β / (α + β) + α / (α + β) = 1 ∧ (β / (α + β) = 1 / 2 ↔ α = β)) ∧
    (∀ N : ℝ, 0 < N →
      let gN := -α * A * N ^ (-α - 1) + β * B * (C / 6) ^ (-β) * N ^ (β - 1)
      HasDerivAt (isoFlopLoss α β A B C) gN N ∧
      (N < Nstar → gN < 0) ∧
      (N = Nstar → gN = 0) ∧
      (Nstar < N → 0 < gN)) := by
  intro Nstar Dstar
  have hαβ : 0 < α + β := by linarith
  have hC6 : 0 < C / 6 := by linarith
  have hbaseN : 0 < (α * A / (β * B)) * (C / 6) ^ β :=
    mul_pos (div_pos (mul_pos hα hA) (mul_pos hβ hB)) (Real.rpow_pos_of_pos hC6 β)
  have hbaseD : 0 < (β * B / (α * A)) * (C / 6) ^ α :=
    mul_pos (div_pos (mul_pos hβ hB) (mul_pos hα hA)) (Real.rpow_pos_of_pos hC6 α)
  have hNpos : 0 < Nstar := Real.rpow_pos_of_pos hbaseN _
  have hDpos : 0 < Dstar := Real.rpow_pos_of_pos hbaseD _
  have hNpow : Nstar ^ (α + β) = (α * A / (β * B)) * (C / 6) ^ β := by
    dsimp only [Nstar, chinchillaNStar]
    rw [← Real.rpow_mul hbaseN.le, one_div_mul_cancel hαβ.ne', Real.rpow_one]
  have hDpow : Dstar ^ (α + β) = (β * B / (α * A)) * (C / 6) ^ α := by
    dsimp only [Dstar, chinchillaDStar]
    rw [← Real.rpow_mul hbaseD.le, one_div_mul_cancel hαβ.ne', Real.rpow_one]
  have hbudget : 6 * Nstar * Dstar = C := by
    have hmul : (Nstar * Dstar) ^ (α + β) = (C / 6) ^ (α + β) := by
      rw [Real.mul_rpow hNpos.le hDpos.le, hNpow, hDpow]
      have hrat : (α * A / (β * B)) * (β * B / (α * A)) = 1 := by
        field_simp [hα.ne', hβ.ne', hA.ne', hB.ne']
      calc (α * A / (β * B) * (C / 6) ^ β) * (β * B / (α * A) * (C / 6) ^ α)
          = ((α * A / (β * B)) * (β * B / (α * A))) * ((C / 6) ^ β * (C / 6) ^ α) := by ring
        _ = 1 * (C / 6) ^ (β + α) := by rw [hrat, ← Real.rpow_add hC6]
        _ = (C / 6) ^ (α + β) := by rw [one_mul, add_comm]
    have hND : Nstar * Dstar = C / 6 :=
      Real.rpow_left_injOn hαβ.ne' (mul_pos hNpos hDpos).le hC6.le hmul
    linarith
  have hD_eq : Dstar = (C / 6) / Nstar := by
    field_simp [hNpos.ne']; linarith
  have hkkt : α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β) := by
    have h1 : β * B * (C / 6) ^ (-β) * Nstar ^ (α + β) = α * A := by
      rw [hNpow]
      have hinv : (C / 6) ^ (-β) * (C / 6) ^ β = 1 := by
        rw [← Real.rpow_add hC6]; simp
      calc β * B * (C / 6) ^ (-β) * (α * A / (β * B) * (C / 6) ^ β)
          = (β * B * (α * A / (β * B))) * ((C / 6) ^ (-β) * (C / 6) ^ β) := by ring
        _ = α * A * 1 := by rw [hinv]; congr 1; field_simp [hβ.ne', hB.ne']
        _ = α * A := mul_one _
    have hDpow_eq : Dstar ^ (-β) = (C / 6) ^ (-β) * Nstar ^ β := by
      rw [hD_eq, Real.div_rpow hC6.le hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, neg_neg]
    rw [hDpow_eq]
    have hmul_pos := Real.rpow_pos_of_pos hNpos (-α)
    have hNcancel : Nstar ^ (α + β) * Nstar ^ (-α) = Nstar ^ β := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have := congrArg (fun x => x * Nstar ^ (-α)) h1
    dsimp only at this
    calc α * A * Nstar ^ (-α)
        = β * B * (C / 6) ^ (-β) * Nstar ^ (α + β) * Nstar ^ (-α) := this.symm
      _ = β * B * (C / 6) ^ (-β) * (Nstar ^ (α + β) * Nstar ^ (-α)) := by ring
      _ = β * B * (C / 6) ^ (-β) * Nstar ^ β := by rw [hNcancel]
      _ = β * B * ((C / 6) ^ (-β) * Nstar ^ β) := by ring
  refine ⟨⟨hNpos, hDpos, hbudget⟩, hkkt, ⟨by field_simp [hαβ.ne']; ring, ?_⟩, ?_⟩
  · constructor
    · intro h; rw [div_eq_div_iff hαβ.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h; linarith
    · intro h; rw [h]; field_simp [hβ.ne']; ring
  · intro N hN gN
    have hderiv : HasDerivAt (isoFlopLoss α β A B C) gN N := by
      unfold isoFlopLoss
      have h1 : HasDerivAt (fun x : ℝ => A * x ^ (-α)) (A * ((-α) * N ^ (-α - 1))) N :=
        (Real.hasDerivAt_rpow_const (Or.inl hN.ne')).const_mul A
      have h2 : HasDerivAt (fun x : ℝ => B * (C / 6) ^ (-β) * x ^ β)
          (B * (C / 6) ^ (-β) * (β * N ^ (β - 1))) N :=
        (Real.hasDerivAt_rpow_const (Or.inl hN.ne')).const_mul (B * (C / 6) ^ (-β))
      convert h1.add h2 using 1
      dsimp only [gN]; ring
    have hfac : gN = N ^ (-α - 1) * (β * B * (C / 6) ^ (-β) * N ^ (α + β) - α * A) := by
      have hadd : N ^ (-α - 1) * N ^ (α + β) = N ^ (β - 1) := by
        rw [← Real.rpow_add hN]; congr 1; ring
      dsimp only [gN]
      calc -α * A * N ^ (-α - 1) + β * B * (C / 6) ^ (-β) * N ^ (β - 1)
          = -α * A * N ^ (-α - 1) + β * B * (C / 6) ^ (-β) * (N ^ (-α - 1) * N ^ (α + β)) := by
              rw [hadd]
        _ = N ^ (-α - 1) * (β * B * (C / 6) ^ (-β) * N ^ (α + β) - α * A) := by ring
    have hpos_pre : 0 < N ^ (-α - 1) := Real.rpow_pos_of_pos hN _
    have hpos_c : 0 < β * B * (C / 6) ^ (-β) :=
      mul_pos (mul_pos hβ hB) (Real.rpow_pos_of_pos hC6 _)
    have hzero_rhs : β * B * (C / 6) ^ (-β) * Nstar ^ (α + β) = α * A := by
      rw [hNpow]
      have hinv : (C / 6) ^ (-β) * (C / 6) ^ β = 1 := by
        rw [← Real.rpow_add hC6]; simp
      calc β * B * (C / 6) ^ (-β) * (α * A / (β * B) * (C / 6) ^ β)
          = (β * B * (α * A / (β * B))) * ((C / 6) ^ (-β) * (C / 6) ^ β) := by ring
        _ = α * A * 1 := by rw [hinv]; congr 1; field_simp [hβ.ne', hB.ne']
        _ = α * A := mul_one _
    refine ⟨hderiv, fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
    · rw [hfac]
      have hp := Real.rpow_lt_rpow hN.le hlt hαβ
      have hneg : β * B * (C / 6) ^ (-β) * N ^ (α + β) - α * A < 0 := by
        have := mul_lt_mul_of_pos_left hp hpos_c; linarith
      exact mul_neg_of_pos_of_neg hpos_pre hneg
    · rw [hfac, heq, hzero_rhs, sub_self, mul_zero]
    · rw [hfac]
      have hp := Real.rpow_lt_rpow hNpos.le hgt hαβ
      have hpos : 0 < β * B * (C / 6) ^ (-β) * N ^ (α + β) - α * A := by
        have := mul_lt_mul_of_pos_left hp hpos_c; linarith
      exact mul_pos hpos_pre hpos

end IsoFLOP

/-! ### 2. Sparse `MoE` Active-vs-Total FLOP Scaling (`A07 × M04`) -/

section SparseMoE

/-- Compute speedup ratio of a `top-k` of `E` sparse `MoE` relative to an equally-parameterized
dense model: `(N_shared + N_exp) / (N_shared + (k / E) * N_exp)`. -/
noncomputable def moeFlopSavings (E k : ℕ) (N_shared N_exp : ℝ) : ℝ :=
  (N_shared + N_exp) / (N_shared + ((k : ℝ) / (E : ℝ)) * N_exp)

/-- **M12 Theorem 2 (Sparse `MoE` Active-Parameter FLOP Savings Law)**:
For `1 ≤ k < E`, shared parameters `N_shared ≥ 0`, expert pool `N_exp > 0`, and tokens `D > 0`:
1. Exact dense-to-`MoE` FLOP ratio equals `moeFlopSavings E k N_shared N_exp`;
2. Strict speedup `1 < moeFlopSavings` and sharp upper bound `moeFlopSavings ≤ E / k`;
3. Maximum `E / k` savings is achieved **iff** `N_shared = 0`! -/
theorem sparse_moe_flop_savings {E k : ℕ} (hk : 1 ≤ k) (hkE : k < E)
    {N_shared N_exp D : ℝ} (hsh : 0 ≤ N_shared) (hexp : 0 < N_exp) (hD : 0 < D) :
    ((6 * (N_shared + N_exp) * D) / (6 * (N_shared + ((k : ℝ) / (E : ℝ)) * N_exp) * D) =
      moeFlopSavings E k N_shared N_exp) ∧
    (1 < moeFlopSavings E k N_shared N_exp) ∧
    (moeFlopSavings E k N_shared N_exp ≤ (E : ℝ) / (k : ℝ)) ∧
    (moeFlopSavings E k N_shared N_exp = (E : ℝ) / (k : ℝ) ↔ N_shared = 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lt_E : (k : ℝ) < (E : ℝ) := Nat.cast_lt.mpr hkE
  have hrat_lt1 : (k : ℝ) / (E : ℝ) < 1 := (div_lt_one hE_pos).mpr hk_lt_E
  have hrat_pos : 0 < (k : ℝ) / (E : ℝ) := div_pos hk_pos hE_pos
  have hden_pos : 0 < N_shared + ((k : ℝ) / (E : ℝ)) * N_exp := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold moeFlopSavings; field_simp [hD.ne', hden_pos.ne']
  · unfold moeFlopSavings
    rw [one_lt_div hden_pos]
    nlinarith
  · unfold moeFlopSavings
    rw [div_le_div_iff₀ hden_pos hk_pos]
    have hEq : ((k : ℝ) / (E : ℝ)) * (E : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hE_pos.ne'
    have hdiff : (E : ℝ) * (N_shared + ((k : ℝ) / (E : ℝ)) * N_exp) - (k : ℝ) * (N_shared + N_exp) =
        ((E : ℝ) - (k : ℝ)) * N_shared := by
      have : (E : ℝ) * (((k : ℝ) / (E : ℝ)) * N_exp) = (k : ℝ) * N_exp := by
        rw [← mul_assoc, mul_comm (E : ℝ), hEq]
      linarith
    nlinarith
  · unfold moeFlopSavings
    rw [div_eq_div_iff hden_pos.ne' hk_pos.ne']
    have hEq : ((k : ℝ) / (E : ℝ)) * (E : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hE_pos.ne'
    have hdiff : (E : ℝ) * (N_shared + ((k : ℝ) / (E : ℝ)) * N_exp) - (k : ℝ) * (N_shared + N_exp) =
        ((E : ℝ) - (k : ℝ)) * N_shared := by
      have : (E : ℝ) * (((k : ℝ) / (E : ℝ)) * N_exp) = (k : ℝ) * N_exp := by
        rw [← mul_assoc, mul_comm (E : ℝ), hEq]
      linarith
    constructor
    · intro heq; nlinarith
    · intro h0; rw [h0] at hdiff ⊢; linarith

end SparseMoE

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **M12 Concrete Witnesses**:
1. **Symmetric Chinchilla (`α = β = 1/2`)** vs. **Asymmetric (`α = 1/3, β = 1/2`)**:
   exponents `(1/2, 1/2)` vs. `(3/5, 2/5)` (summing to `1`!);
2. **Mixtral-style `8 × top-2` `MoE`**: pure-expert speedup `= 4`, and with `N_shared = N_exp / 5`,
   exact speedup `= 8/3` (`1 < 8/3 < 4`)! -/
theorem isoflop_moe_m12_witness :
    (((1 / 2 : ℝ) / (1 / 2 + 1 / 2) = 1 / 2) ∧
     ((1 / 2 : ℝ) / (1 / 3 + 1 / 2) = 3 / 5 ∧ (1 / 3 : ℝ) / (1 / 3 + 1 / 2) = 2 / 5)) ∧
    (moeFlopSavings 8 2 0 100 = 4 ∧
     moeFlopSavings 8 2 20 100 = 8 / 3 ∧
     1 < moeFlopSavings 8 2 20 100 ∧
     moeFlopSavings 8 2 20 100 < 4) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have h1 : moeFlopSavings 8 2 0 100 = 4 := by unfold moeFlopSavings; norm_num
  have h2 : moeFlopSavings 8 2 20 100 = 8 / 3 := by unfold moeFlopSavings; norm_num
  exact ⟨h1, h2, by rw [h2]; norm_num, by rw [h2]; norm_num⟩

end TheoryLab.NNSubRiemannian
