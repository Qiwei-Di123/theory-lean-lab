import TheoryLab.NNSubRiemannian.A14SWALayerNormAndReLU
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A15 (`A02 × A03 × A06 × A07 × A11 × A14 × M12` | Deepens `A-3`, `A-4`, `A-5`):
# Mixture-of-Depths FLOP Ratio, `GELU`/`SiLU` Odd-Part Symmetry & `RMSNorm` vs. `LayerNorm`

Formalizes three foundational architecture laws (picking up the `GELU`-type symmetric-CDF gate
deferred from `A14` and directly reusing `A14`'s `lnMean`, `lnVar`, `layerNorm`):

1. **`Mixture-of-Depths` Sparse Token Routing FLOP Ratio (`mod_sparse_flop_savings`)**:
   - `modLayerFlops C d = C * d`.
   - For active capacity `0 < C ≤ T`, per-token cost `0 < d`, and `L : ℕ` layers:
     - Exact per-layer FLOP ratio: `C * d / (T * d) = C / T`;
     - Strict savings iff `C < T`: `modLayerFlops C d < modLayerFlops T d ↔ C < T`;
     - Exact `L`-layer cumulative savings: `L * (T * d) - L * (C * d) = (T - C) * L * d`!

2. **`GELU` / Symmetric-CDF Gate Exact Odd-Part Symmetry (`sym_cdf_gate_odd_symmetry`)**:
   - For ANY gate `symGate Φ x = x * Φ x` with `Φ x + Φ (-x) = 1` and `0 ≤ Φ x ≤ 1`
     (covering exact Gaussian `GELU` via `Φ(x) + Φ(-x) = 1` AND `SiLU` via `sigmoid`!):
     - Exact odd-part identity: `symGate Φ x - symGate Φ (-x) = x`;
     - Exact even-part identity: `symGate Φ x + symGate Φ (-x) = x * (2 * Φ x - 1)`;
     - Exact cone bounds: `0 ≤ x → 0 ≤ g x ≤ x` and `x ≤ 0 → x ≤ g x ≤ 0`;
     - Concrete `sigmoid` / `SiLU` proof: `sigmoid x + sigmoid (-x) = 1`, `0 ≤ sigmoid x ≤ 1`,
       hence `symGate sigmoid x - symGate sigmoid (-x) = x`!

3. **`RMSNorm` vs. `LayerNorm` Exact Separation (`rmsnorm_vs_layernorm_separation`)**:
   - Reusing `A14`'s `lnMean`, `lnVar`, `layerNorm`:
     - Exact positive-scale invariance: `0 < a → rmsNorm (a * x) = rmsNorm x`;
     - Exact Pythagorean variance split: `rmsSq x = lnVar x + (lnMean x)^2`;
     - Exact zero-mean coincidence: `lnMean x = 0 → rmsNorm x = layerNorm x`!

4. **Concrete Quantitative Witnesses (`mod_gelu_rmsnorm_a15_witness`)**:
   - `MoD` `T = 8192, C = 1024`: exact `1/8` FLOP ratio (`8×` reduction);
   - `SiLU`: exact `symGate sigmoid 2 - symGate sigmoid (-2) = 2`;
   - `RMSNorm` vs. `LayerNorm`: exact equality on `[-2, 0, 2]`, while shifting `[1, 3, 5]` by `+2`
     leaves `layerNorm` invariant yet strictly changes `rmsNorm` (at index `0`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Mixture-of-Depths` Sparse Token Routing FLOP Ratio (`A07 × M12`) -/

section MoD

/-- Per-layer FLOP proxy `C * d` when routing `C` active tokens through per-token cost `d`. -/
def modLayerFlops (C d : ℕ) : ℕ := C * d

/-- **A15 Theorem 1 (`Mixture-of-Depths` Sparse Token Routing FLOP Ratio & Cumulative Savings)**:
For all `0 < C ≤ T`, `0 < d`, and `L : ℕ`:
1. Exact FLOP ratio `(modLayerFlops C d : ℝ) / (modLayerFlops T d : ℝ) = (C : ℝ) / (T : ℝ)`;
2. Strict savings iff `C < T`: `modLayerFlops C d < modLayerFlops T d ↔ C < T`;
3. Exact `L`-layer cumulative savings: `L * modLayerFlops T d - L * modLayerFlops C d = (T - C) * L * d`! -/
theorem mod_sparse_flop_savings {C T d : ℕ} (L : ℕ) (hC : 0 < C) (hCT : C ≤ T) (hd : 0 < d) :
    ((modLayerFlops C d : ℝ) / (modLayerFlops T d : ℝ) = (C : ℝ) / (T : ℝ)) ∧
    (modLayerFlops C d < modLayerFlops T d ↔ C < T) ∧
    (L * modLayerFlops T d - L * modLayerFlops C d = (T - C) * L * d) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold modLayerFlops
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hd_ne, hT_ne]
  · unfold modLayerFlops
    exact Nat.mul_lt_mul_right hd
  · unfold modLayerFlops
    rw [← Nat.mul_sub_left_distrib, ← Nat.sub_mul]
    ring

end MoD

/-! ### 2. `GELU` / Symmetric-CDF Gate Exact Odd-Part Symmetry (`A02 × A11 × A14`) -/

section SymCDFGate

/-- Symmetric-CDF gated activation `x * Φ(x)` (encompasses exact Gaussian `GELU` and `SiLU`). -/
def symGate (Φ : ℝ → ℝ) (x : ℝ) : ℝ := x * Φ x

/-- Logistic sigmoid `1 / (1 + exp (-x))`. -/
noncomputable def logisticSig (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- **A15 Theorem 2 (`GELU`/`SiLU` Symmetric-CDF Gate Odd/Even Decomposition & Cone Bounds)**:
For ANY `Φ : ℝ → ℝ` with `∀ x, Φ x + Φ (-x) = 1` and `∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1`:
1. Exact odd-part identity: `∀ x, symGate Φ x - symGate Φ (-x) = x`;
2. Exact even-part identity: `∀ x, symGate Φ x + symGate Φ (-x) = x * (2 * Φ x - 1)`;
3. Exact cone bounds: `(0 ≤ x → 0 ≤ symGate Φ x ∧ symGate Φ x ≤ x)` and
   `(x ≤ 0 → x ≤ symGate Φ x ∧ symGate Φ x ≤ 0)`;
4. `logisticSig` satisfies both hypotheses, yielding exact `SiLU` identity
   `symGate logisticSig x - symGate logisticSig (-x) = x`! -/
theorem sym_cdf_gate_odd_symmetry {Φ : ℝ → ℝ}
    (hsym : ∀ x : ℝ, Φ x + Φ (-x) = 1)
    (hrng : ∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) :
    (∀ x : ℝ, symGate Φ x - symGate Φ (-x) = x) ∧
    (∀ x : ℝ, symGate Φ x + symGate Φ (-x) = x * (2 * Φ x - 1)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ symGate Φ x ∧ symGate Φ x ≤ x) ∧
    (∀ x : ℝ, x ≤ 0 → x ≤ symGate Φ x ∧ symGate Φ x ≤ 0) ∧
    (∀ x : ℝ, logisticSig x + logisticSig (-x) = 1 ∧
      0 ≤ logisticSig x ∧ logisticSig x ≤ 1 ∧
      symGate logisticSig x - symGate logisticSig (-x) = x) := by
  have hodd : ∀ x : ℝ, symGate Φ x - symGate Φ (-x) = x := by
    intro x; unfold symGate; linarith [mul_eq_mul_left_iff.mp (rfl : x * (Φ x + Φ (-x)) = _), hsym x,
      show x * (Φ x + Φ (-x)) = x * 1 by rw [hsym x]]
  have heven : ∀ x : ℝ, symGate Φ x + symGate Φ (-x) = x * (2 * Φ x - 1) := by
    intro x; unfold symGate
    have hm : Φ (-x) = 1 - Φ x := by linarith [hsym x]
    rw [hm]; ring
  have hsig_sym : ∀ x : ℝ, logisticSig x + logisticSig (-x) = 1 := by
    intro x; unfold logisticSig
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [neg_neg, hneg]
    have hd1 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have hd2 : 1 + Real.exp x ≠ 0 := by positivity
    field_simp [hd1, hd2, hpos.ne']; ring
  have hsig_rng : ∀ x : ℝ, 0 ≤ logisticSig x ∧ logisticSig x ≤ 1 := by
    intro x; unfold logisticSig
    have hp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    refine ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  refine ⟨hodd, heven, ?_, ?_, ?_⟩
  · intro x hx; unfold symGate
    exact ⟨mul_nonneg hx (hrng x).1, by nlinarith [(hrng x).2]⟩
  · intro x hx; unfold symGate
    exact ⟨by nlinarith [(hrng x).2], mul_nonpos_of_nonpos_of_nonneg hx (hrng x).1⟩
  · intro x
    refine ⟨hsig_sym x, (hsig_rng x).1, (hsig_rng x).2, ?_⟩
    unfold symGate
    have := congr_arg (x * ·) (hsig_sym x)
    linarith

end SymCDFGate

/-! ### 3. `RMSNorm` vs. `LayerNorm` Exact Separation (`A03 × A06 × A14`) -/

section RMSvsLayerNorm

/-- Mean square `(∑ x_i²) / d`. -/
noncomputable def rmsSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, x i ^ 2) / (d : ℝ)

/-- Exact (`ε = 0`) `RMSNorm`: `x_i / √(rmsSq x)`. -/
noncomputable def rmsNorm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  x i / Real.sqrt (rmsSq x)

/-- **A15 Theorem 3 (`RMSNorm` Scale Invariance, Pythagorean Split & Zero-Mean Coincidence)**:
For all `d ≥ 1` and `x : Fin d → ℝ`:
1. Exact positive-scale invariance: `∀ a > 0, rmsNorm (fun i => a * x i) = rmsNorm x`;
2. Exact Pythagorean mean-variance split: `rmsSq x = lnVar x + (lnMean x)²`;
3. Exact zero-mean coincidence: `lnMean x = 0 → rmsNorm x = layerNorm x`! -/
theorem rmsnorm_vs_layernorm_separation {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (∀ a : ℝ, 0 < a → rmsNorm (fun i => a * x i) = rmsNorm x) ∧
    (rmsSq x = lnVar x + lnMean x ^ 2) ∧
    (lnMean x = 0 → rmsNorm x = layerNorm x) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpyth : rmsSq x = lnVar x + lnMean x ^ 2 := by
    unfold rmsSq lnVar lnCenter
    have hexp : ∑ i : Fin d, (x i - lnMean x) ^ 2 =
        (∑ i : Fin d, x i ^ 2) - 2 * lnMean x * (∑ i : Fin d, x i) +
        (d : ℝ) * lnMean x ^ 2 := by
      have hr : ∀ i : Fin d, (x i - lnMean x) ^ 2 =
          x i ^ 2 - 2 * lnMean x * x i + lnMean x ^ 2 := fun i => by ring
      simp_rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]
    have hsum : ∑ i : Fin d, x i = (d : ℝ) * lnMean x := by
      unfold lnMean; field_simp [hdpos.ne']
    rw [hsum]; field_simp [hdpos.ne']; ring
  refine ⟨?_, hpyth, ?_⟩
  · intro a ha
    funext i
    unfold rmsNorm rmsSq
    have hsq : (∑ j : Fin d, (a * x j) ^ 2) / (d : ℝ) = a ^ 2 * ((∑ j : Fin d, x j ^ 2) / (d : ℝ)) := by
      simp_rw [mul_pow, ← Finset.mul_sum]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    field_simp [ha.ne']
  · intro hμ
    funext i
    unfold rmsNorm layerNorm lnCenter
    rw [hpyth, hμ]; simp

end RMSvsLayerNorm

/-! ### 4. Concrete Quantitative Witnesses (`mod_gelu_rmsnorm_a15_witness`) -/

section Witnesses

/-- **A15 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `MoD` (`T = 8192, C = 1024, d = 16`): exact `1/8` FLOP ratio;
2. `SiLU` odd-part symmetry: `symGate logisticSig 2 - symGate logisticSig (-2) = 2`;
3. `RMSNorm` vs. `LayerNorm`: identical on zero-mean `[-2, 0, 2]`, while shifting `[1, 3, 5]`
   by `+2` leaves `layerNorm` invariant yet strictly changes `rmsNorm` at index `0`! -/
theorem mod_gelu_rmsnorm_a15_witness :
    ((modLayerFlops 1024 16 : ℝ) / (modLayerFlops 8192 16 : ℝ) = 1 / 8) ∧
    (symGate logisticSig 2 - symGate logisticSig (-2) = 2) ∧
    (let x0 : Fin 3 → ℝ := ![-2, 0, 2]
     let x : Fin 3 → ℝ := ![1, 3, 5]
     rmsNorm x0 = layerNorm x0 ∧
     layerNorm (fun i => x i + 2) = layerNorm x ∧
     rmsNorm (fun i => x i + 2) 0 ≠ rmsNorm x 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (mod_sparse_flop_savings (C := 1024) (T := 8192) (d := 16) 1
      (by norm_num) (by norm_num) (by norm_num)).1
    rw [h]; norm_num
  · have hsig : ∀ y : ℝ, logisticSig y + logisticSig (-y) = 1 := fun y =>
      (sym_cdf_gate_odd_symmetry (Φ := logisticSig) (fun z => by
        unfold logisticSig
        have hp := Real.exp_pos z
        rw [neg_neg, Real.exp_neg]
        field_simp [(show 1 + (Real.exp z)⁻¹ ≠ 0 by positivity),
          (show 1 + Real.exp z ≠ 0 by positivity), hp.ne']; ring)
        (fun z => by
          unfold logisticSig
          have hp := Real.exp_pos (-z)
          exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩)).2.2.2.2 y |>.1
    unfold symGate
    linarith [hsig 2]
  · intro x0 x
    have hμ0 : lnMean x0 = 0 := by
      simp [lnMean, x0, Fin.sum_univ_three]
    have heq0 := (rmsnorm_vs_layernorm_separation (by norm_num : 0 < 3) x0).2.2 hμ0
    have hshift := (layernorm_affine_invariance (by norm_num : 0 < 3) x).2.2.1 2
    have hne : rmsNorm (fun i => x i + 2) 0 ≠ rmsNorm x 0 := by
      unfold rmsNorm rmsSq
      simp [x, Fin.sum_univ_three]
      intro heq
      have hsq := congr_arg (fun z : ℝ => z ^ 2) heq
      norm_num at hsq
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 83),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35)] at hsq
      norm_num at hsq
    exact ⟨heq0, hshift, hne⟩

end Witnesses

end TheoryLab.NNSubRiemannian
