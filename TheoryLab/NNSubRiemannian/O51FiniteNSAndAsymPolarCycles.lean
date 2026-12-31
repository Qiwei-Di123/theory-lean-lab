import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O04NewtonSchulzMuon
import TheoryLab.NNSubRiemannian.O47AsymmetricPolarParetoAndCycles

/-!
# O51 (`O-1` | `O04 × O07 × E08 × O44 × O45 × O47`):
# Finite-Iteration Newton–Schulz Non-Commuting Asymmetric Muon Convergence,
# Universal Period-3 / Minimal Period-4 Cycle Impossibility & `2×2` Open Period-2 Traps

Closes the two explicit open gaps listed under `FRAMEWORK.md` **`O-1`** (*"open: discrete period ≥ 3
cycles inside `O(η²)` (`O47`), & finite-NS / momentum / stochastic polar dynamics"*):

1. **Universal Lower-Slope & Upper-Cap Bounds for Real-World `NS_k` (Zero `κ_G` Floor!)**
   - `nsCubic_ratio_and_band`: `∀ s ∈ [0, 1], ∀ k, s ≤ nsCubic^[k] s ∧ nsCubic^[k] s ≤ 1`.
   - `nsFlat5_ratio_and_band`: `∀ s ∈ [0, 1], ∀ k, s ≤ nsFlat5^[k] s ∧ nsFlat5^[k] s ≤ 1`.
   - `nsJordan_maps_half_121`: `∀ s ∈ [1/2, 121/100], 17/25 ≤ nsJordan s ∧ nsJordan s ≤ 121/100`.
   - `nsJordan_ratio_and_band`: `∀ s ∈ [0, 1], ∀ k, (17/25) * s ≤ nsJordan^[k] s ∧ nsJordan^[k] s ≤ 121/100`.
   - `nsJordan_exceeds_six_fifths`: `6 / 5 < nsJordan (11 / 20)` — explicitly flags that `O04`'s
     `[17/25, 6/5]` subinterval cap does NOT upper-bound `nsJordan` on all of `[0, 1]` (the true
     peak near `0.5545` is `≈ 1.2024 < 121/100`).

2. **Frobenius-Normalized Rectangular `NS_k` Certificate (All `m, n, k`, All Ranks)**
   - Defines `frobNormNS a b c k G := if frobNorm G = 0 then 0 else nsIter a b c k ((frobNorm G)⁻¹ • G)`.
   - `frobNormNS_cert_of_band`: using `E07.real_symm_spectral` on `Gᵀ * G` (with transpose symmetry
     for `m < n`, handling rank-deficient and zero matrices uniformly with ZERO `σ_min` floor!),
     any band `α * s ≤ (nsScalar a b c)^[k] s ≤ β` on `[0, 1]` implies:
     (i) `α * frobNorm G ≤ frobInner G (frobNormNS a b c k G)` (condition-number-free!),
     (ii) `frobNormSq (frobNormNS a b c k G) ≤ β² * min m n`,
     (iii) `SpecLe (frobNormNS a b c k G) β`.
   - Discharged unconditionally for all `k : ℕ` on `nsCubic`, `nsFlat5`, and `nsJordan`.

3. **Arbitrary `m × n` Non-Commuting Asymmetric Finite-`NS_k` Dynamics & `β/λ` Envelope**
   - `finiteNS_asym_lyapunov_one_step`: exact `O47` hidden Lyapunov step identity for any `X`.
   - `finiteNS_asym_global_exp_conv`: global linear convergence on `L(R) = ½ ‖R C^{1/2}‖_F²` with
     zero commutativity `[R₀, C] = 0` and zero `σ_min` floor; rate parameter scales from `O47`'s
     `1 / (r_min κ^{|1-(a+b)|})` by exactly `(α / β)²`.
   - `finiteNS_asym_jordan_global_exp_conv`: unconditional instantiation to Keller Jordan's Muon
     quintic for ALL `k : ℕ` (including `k = 5`), proving `φ_J(1) = 701/1000 ≠ 1` creates NO loss
     floor — only a constant factor `(68 / 121)²` in the rate!
   - `finiteNS_fixed_step_absorbing_ball`: fixed-step `η > 0` hits and stays in the explicit
     `O(η²)` sublevel ball forever.
   - `finiteNS_wd_spec_envelope`: arbitrary `0 < η * λ ≤ 1` spectral-norm envelope
     `β / λ + (1 - η λ)^t (s₀ - β / λ)` and asymptotic cap `β / λ + ε` (giving `121 / (100 λ)`
     for Jordan `NS_k` and `1 / λ` for cubic/quintic `NS_k`).

4. **Asymmetric Polar Discrete Cycle Obstructions & Sharp Counterexamples (`O47`'s Open Gap)**
   - `asymPolar_no_period3_cycle`: for ALL `n : ℕ`, ALL symmetric `A : Matrix (Fin n) (Fin n) ℝ`
     (not even diagonal or PSD!), and ALL `η > 0`, NO period-3 cycle of `x_{t+1} = x_t - η u_t`
     with `A x_t = r_t u_t`, `r_t > 0`, `‖u_t‖₂ = 1` exists (symmetry gives `r₀ + r₁ + r₂ = 0`!).
   - `asymPolar_no_minimal_period4_cycle`: for ALL `n : ℕ`, ALL symmetric `A`, and ALL `η > 0`,
     every 4-step cycle collapses strictly to period-2 (`x 2 = x 0 ∧ x 3 = x 1 ∧ u 1 = -u 0`, via
     `(r₁ + r₃)(1 + a) + (r₀ + r₂)(1 + c) = 0`).
   - `asymPolar_metric_no_period3_or_min4`: direct corollary for `O47`'s `1 × n` asymmetric polar
     metric `C^γ` for any SPD `C = orthDiag Q c` and any `(a, b) ∈ ℝ²`.
   - `asymPolar_mat2_det_pos_no_period_ge_3`: for ANY `2 × 2` diagonal SPD `C = diag(c₀, c₁)`,
     ANY `(a, b) ∈ ℝ²`, ANY `η > 0`, and ANY `k ≥ 3`, every `k`-cycle staying in `{det R_t > 0}`
     collapses to exact period-2 (`∀ t, R (t + 2) = R t`).
   - `asymPolar_mat2_det_pos_open_period2_trap`: explicit open-set characterization of non-commuting
     `2 × 2` matrices trapped in exact period-2 cycles inside `{det > 0}`.
   - `nonsym_coercive_period3_counterexample`: `A = R(-π/6) = ![![√3/2, 1/2], ![-1/2, √3/2]]`
     (`Aᵀ A = 1`, strictly coercive `xᵀ A x = (√3/2) ‖x‖₂² > 0`, non-symmetric `Aᵀ ≠ A`) admits an
     exact equilateral period-3 cycle for ALL `η > 0`, proving symmetry `Aᵀ = A` is sharp!

5. **Concrete Witness (`o51_finite_ns_and_asym_cycles_witness`)** combining Jordan `NS_k`
   non-commuting `2×2` convergence & `121/(100 λ)` cap, `6/5 < nsJordan (11/20)`, the pure-rational
   non-commuting `2×2` period-2 trap (`R₀ = ![![8/25, -4/25], ![14/25, 8/25]]`, `C = diag(4, 1)`),
   and the `R(-π/6)` period-3 counterexample.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O44Muon
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.O47AsymPolarPareto

namespace TheoryLab.NNSubRiemannian.O51FiniteNS

/-! ### Local Spectral & Matrix Helpers -/

private lemma orthDiag_mul_local {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (d₁ d₂ : Fin n → ℝ) :
    orthDiag Q d₁ * orthDiag Q d₂ = orthDiag Q (fun i => d₁ i * d₂ i) := by
  unfold orthDiag
  calc Q * Matrix.diagonal d₁ * Qᵀ * (Q * Matrix.diagonal d₂ * Qᵀ)
      = Q * Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂ * Qᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Qᵀ := by
          rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma orthDiag_rpow_mul_local {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (p q : ℝ) :
    orthDiag Q (fun i => c i ^ p) * orthDiag Q (fun i => c i ^ q) =
      orthDiag Q (fun i => c i ^ (p + q)) := by
  rw [orthDiag_mul_local hQ2]
  congr 1; funext i
  exact (Real.rpow_add (hc i) p q).symm

private lemma frobInner_mul_orth_right_local {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A * Q) (B * Q) = frobInner A B := by
  unfold frobInner
  calc Matrix.trace ((A * Q)ᵀ * (B * Q))
      = Matrix.trace (Qᵀ * (Aᵀ * B * Q)) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.trace ((Aᵀ * B * Q) * Qᵀ) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Aᵀ * B * (Q * Qᵀ)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (Aᵀ * B) := by rw [hQ1, Matrix.mul_one]

private lemma frobInner_mul_right_orthDiag_local {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B * orthDiag Q d) = frobInner (A * orthDiag Q d) B := by
  unfold frobInner
  have hsym : (orthDiag Q d)ᵀ = orthDiag Q d := by
    simp [orthDiag, Matrix.transpose_mul, Matrix.mul_assoc]
  calc Matrix.trace (Aᵀ * (B * orthDiag Q d))
      = Matrix.trace ((Aᵀ * B) * orthDiag Q d) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (orthDiag Q d * (Aᵀ * B)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((orthDiag Q d)ᵀ * Aᵀ * B) := by rw [hsym, Matrix.mul_assoc]
    _ = Matrix.trace ((A * orthDiag Q d)ᵀ * B) := by rw [Matrix.transpose_mul]

private lemma frobInner_comm_local {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma frobInner_sub_right_local {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [frobInner_comm_local, frobInner_sub_left, frobInner_comm_local B A, frobInner_comm_local C A]

private lemma frobInner_smul_right_local {m n : ℕ} (s : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (s • B) = s * frobInner A B := by
  rw [frobInner_comm_local, frobInner_smul_left, frobInner_comm_local B A]

private lemma frobInner_mul_orthDiag_eq_sum_local {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    frobInner A (A * orthDiag Q d) = ∑ i : Fin m, ∑ j : Fin n, (A * Q) i j ^ 2 * d j := by
  have h := frobInner_mul_orth_right_local hQ1 A (A * orthDiag Q d)
  rw [← h]
  have hAQ : A * orthDiag Q d * Q = A * Q * Matrix.diagonal d := by
    unfold orthDiag
    have hQ2 : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm.mp hQ1)
    calc A * (Q * Matrix.diagonal d * Qᵀ) * Q
        = A * Q * Matrix.diagonal d * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = A * Q * Matrix.diagonal d := by rw [hQ2, Matrix.mul_one]
  rw [hAQ]; unfold frobInner
  have hL : (A * Q)ᵀ * (A * Q * Matrix.diagonal d) = ((A * Q)ᵀ * (A * Q)) * Matrix.diagonal d :=
    (Matrix.mul_assoc (A * Q)ᵀ (A * Q) (Matrix.diagonal d)).symm
  rw [hL]
  calc Matrix.trace (((A * Q)ᵀ * (A * Q)) * Matrix.diagonal d)
      = ∑ j : Fin n, ((A * Q)ᵀ * (A * Q)) j j * d j := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    _ = ∑ j : Fin n, (∑ i : Fin m, (A * Q) i j ^ 2) * d j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
    _ = ∑ j : Fin n, ∑ i : Fin m, (A * Q) i j ^ 2 * d j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin m, ∑ j : Fin n, (A * Q) i j ^ 2 * d j := Finset.sum_comm

private lemma frobNormSq_mul_orthDiag_eq_sum_local {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    frobNormSq (A * orthDiag Q d) = ∑ i : Fin m, ∑ j : Fin n, (A * Q) i j ^ 2 * d j ^ 2 := by
  unfold frobNormSq
  rw [frobInner_mul_right_orthDiag_local, Matrix.mul_assoc, orthDiag_mul_local hQ2,
    show (fun i => d i * d i) = (fun i => d i ^ 2) from funext fun i => (sq (d i)).symm,
    frobInner_comm_local]
  exact frobInner_mul_orthDiag_eq_sum_local hQ1 A (fun i => d i ^ 2)

private lemma frobInner_orthDiag_bounds_local {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) {lo hi : ℝ}
    (hlo : ∀ j, lo ≤ d j) (hhi : ∀ j, d j ≤ hi) :
    lo * frobNormSq A ≤ frobInner A (A * orthDiag Q d) ∧
    frobInner A (A * orthDiag Q d) ≤ hi * frobNormSq A := by
  have hAQ : frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A * Q) i j ^ 2 := by
    have := frobInner_mul_orth_right_local hQ1 A A
    rw [← frobNormSq_eq_sum (A * Q)]
    exact this.symm
  rw [frobInner_mul_orthDiag_eq_sum_local hQ1 A d, hAQ, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((A * Q) i j), hlo j]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((A * Q) i j), hhi j]

private lemma frobNormSq_mul_orthDiag_bounds_local {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    {lo hi : ℝ} (hlo : ∀ j, lo ≤ d j ^ 2) (hhi : ∀ j, d j ^ 2 ≤ hi) :
    lo * frobNormSq A ≤ frobNormSq (A * orthDiag Q d) ∧
    frobNormSq (A * orthDiag Q d) ≤ hi * frobNormSq A := by
  have h := frobInner_orthDiag_bounds_local hQ1 A (fun j => d j ^ 2) hlo hhi
  have heq : frobNormSq (A * orthDiag Q d) = frobInner A (A * orthDiag Q (fun j => d j ^ 2)) := by
    rw [frobNormSq_mul_orthDiag_eq_sum_local hQ1 hQ2 A d,
      frobInner_mul_orthDiag_eq_sum_local hQ1 A (fun j => d j ^ 2)]
  rwa [← heq] at h

private lemma frobNormSq_mul_orthDiag_ge_mul_inner_local {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ)
    {wlo : ℝ} (hwlo : 0 ≤ wlo) (hw : ∀ j, wlo ≤ w j) :
    wlo * frobInner A (A * orthDiag Q w) ≤ frobNormSq (A * orthDiag Q w) := by
  rw [frobInner_mul_orthDiag_eq_sum_local hQ1 A w,
    frobNormSq_mul_orthDiag_eq_sum_local hQ1 hQ2 A w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    have hj := hw j
    have hnn : 0 ≤ (A * Q) i j ^ 2 * w j := mul_nonneg (sq_nonneg _) (hwlo.trans hj)
    have : wlo * ((A * Q) i j ^ 2 * w j) ≤ w j * ((A * Q) i j ^ 2 * w j) :=
      mul_le_mul_of_nonneg_right hj hnn
    linarith

private lemma rpow_bounds_any_exp_local {lo hi x p : ℝ} (hlo : 0 < lo)
    (hx_lo : lo ≤ x) (hx_hi : x ≤ hi) :
    min (lo ^ p) (hi ^ p) ≤ x ^ p ∧
    x ^ p ≤ max (lo ^ p) (hi ^ p) ∧
    0 < min (lo ^ p) (hi ^ p) ∧
    max (lo ^ p) (hi ^ p) / min (lo ^ p) (hi ^ p) = (hi / lo) ^ |p| := by
  have hhi : 0 < hi := hlo.trans_le (hx_lo.trans hx_hi)
  have hx : 0 < x := hlo.trans_le hx_lo
  by_cases hp : 0 ≤ p
  · have h1 : lo ^ p ≤ x ^ p := Real.rpow_le_rpow hlo.le hx_lo hp
    have h2 : x ^ p ≤ hi ^ p := Real.rpow_le_rpow hx.le hx_hi hp
    have h12 : lo ^ p ≤ hi ^ p := h1.trans h2
    rw [min_eq_left h12, max_eq_right h12, abs_of_nonneg hp]
    exact ⟨h1, h2, Real.rpow_pos_of_pos hlo p, (Real.div_rpow hhi.le hlo.le p).symm⟩
  · push_neg at hp
    have h1 : hi ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos hx hx_hi hp.le
    have h2 : x ^ p ≤ lo ^ p := Real.rpow_le_rpow_of_nonpos hlo hx_lo hp.le
    have h12 : hi ^ p ≤ lo ^ p := h1.trans h2
    rw [min_eq_right h12, max_eq_left h12, abs_of_neg hp]
    refine ⟨h1, h2, Real.rpow_pos_of_pos hhi p, ?_⟩
    rw [Real.div_rpow hhi.le hlo.le (-p), Real.rpow_neg hhi.le, Real.rpow_neg hlo.le]
    field_simp [(Real.rpow_pos_of_pos hhi p).ne', (Real.rpow_pos_of_pos hlo p).ne']

private lemma frobNormSq_nonneg_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### 1. Universal Lower-Slope & Upper-Cap Bounds for Cubic, Quintic & Jordan `NS_k` -/

/-- **O51 Lemma 1a (`nsCubic_ratio_and_band`)**: On `[0, 1]`, every iterate of cubic Newton–Schulz
stays inside `[s, 1]`. -/
theorem nsCubic_ratio_and_band {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    s ≤ nsCubic^[k] s ∧ nsCubic^[k] s ≤ 1 := by
  have hstep : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ nsCubic x ∧ nsCubic x ≤ 1 := fun x hx0 hx1 => by
    constructor
    · rw [nsCubic_eq]; nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - x ^ 2 by nlinarith)]
    · have hf := nsCubic_one_sub x
      have hnn : 0 ≤ (1 - x) ^ 2 * (x + 2) / 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
      linarith
  induction k with
  | zero => exact ⟨le_rfl, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := hstep (nsCubic^[k] s) (h0.trans ih.1) ih.2
    exact ⟨ih.1.trans hs.1, hs.2⟩

/-- **O51 Lemma 1b (`nsFlat5_ratio_and_band`)**: On `[0, 1]`, every iterate of maximally-flat
quintic Newton–Schulz stays inside `[s, 1]`. -/
theorem nsFlat5_ratio_and_band {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    s ≤ nsFlat5^[k] s ∧ nsFlat5^[k] s ≤ 1 := by
  have hstep := nsFlat5_cubic_convergence.2.1
  induction k with
  | zero => exact ⟨le_rfl, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := hstep (nsFlat5^[k] s) (h0.trans ih.1) ih.2
    exact ⟨ih.1.trans hs.1, hs.2⟩

/-- Sharp catch: `O04`'s `[17/25, 6/5]` subinterval cap does NOT upper-bound Keller Jordan's
quintic on all of `[0, 1]` (`nsJordan (11/20) ≈ 1.2023 > 6/5`). -/
theorem nsJordan_exceeds_six_fifths : (6 : ℝ) / 5 < nsJordan (11 / 20) := by
  unfold nsJordan nsScalar; norm_num

private lemma deriv_nsJordan_eq (s : ℝ) :
    deriv nsJordan s = 6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 :=
  deriv_nsJordan s

private lemma nsJordan_deriv_bounds_55_56 {s : ℝ} (hlo : 11 / 20 ≤ s) (hhi : s ≤ 14 / 25) :
    -(1 : ℝ) / 10 ≤ deriv nsJordan s ∧ deriv nsJordan s ≤ 1 / 10 := by
  rw [deriv_nsJordan_eq]
  have hx_lo : ((11 : ℝ) / 20) ^ 2 ≤ s ^ 2 := by nlinarith
  have hx_hi : s ^ 2 ≤ ((14 : ℝ) / 25) ^ 2 := by nlinarith
  have hquad_lo :
      6889 / 2000 + 3 * (-191 / 40) * ((14 : ℝ) / 25) ^ 2 +
        5 * (4063 / 2000) * ((14 : ℝ) / 25) ^ 4 ≤
      6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 := by
    have hfac :
        (6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4) -
        (6889 / 2000 + 3 * (-191 / 40) * ((14 : ℝ) / 25) ^ 2 +
          5 * (4063 / 2000) * ((14 : ℝ) / 25) ^ 4) =
        (((14 : ℝ) / 25) ^ 2 - s ^ 2) *
          (191 * 3 / 40 - 5 * (4063 / 2000) * (s ^ 2 + ((14 : ℝ) / 25) ^ 2)) := by ring
    have hpos : 0 ≤ 191 * 3 / 40 - 5 * (4063 / 2000) * (s ^ 2 + ((14 : ℝ) / 25) ^ 2) := by
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx_hi) hpos]
  have hquad_hi :
      6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 ≤
      6889 / 2000 + 3 * (-191 / 40) * ((11 : ℝ) / 20) ^ 2 +
        5 * (4063 / 2000) * ((11 : ℝ) / 20) ^ 4 := by
    have hfac :
        (6889 / 2000 + 3 * (-191 / 40) * ((11 : ℝ) / 20) ^ 2 +
          5 * (4063 / 2000) * ((11 : ℝ) / 20) ^ 4) -
        (6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4) =
        (s ^ 2 - ((11 : ℝ) / 20) ^ 2) *
          (191 * 3 / 40 - 5 * (4063 / 2000) * (s ^ 2 + ((11 : ℝ) / 20) ^ 2)) := by ring
    have hpos : 0 ≤ 191 * 3 / 40 - 5 * (4063 / 2000) * (s ^ 2 + ((11 : ℝ) / 20) ^ 2) := by
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx_lo) hpos]
  constructor <;> norm_num at hquad_lo hquad_hi ⊢ <;> linarith

private lemma nsJordan_antitoneOn_56_105 : AntitoneOn nsJordan (Set.Icc (14 / 25) (21 / 20)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (continuous_nsScalar _ _ _).continuousOn
    (fun s _ => (hasDerivAt_nsJordan s).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  rw [deriv_nsJordan]
  have hs_lo : (14 : ℝ) / 25 ≤ s := (interior_subset hs).1
  have hs_hi : s ≤ (21 : ℝ) / 20 := (interior_subset hs).2
  have hx_lo : ((14 : ℝ) / 25) ^ 2 ≤ s ^ 2 := by nlinarith
  have hx_hi : s ^ 2 ≤ ((21 : ℝ) / 20) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hx_lo) (sub_nonneg.mpr hx_hi)]

private lemma nsJordan_deriv_bounds_105_1051 {s : ℝ} (hlo : 21 / 20 ≤ s) (hhi : s ≤ 1051 / 1000) :
    -(1 : ℝ) / 100 ≤ deriv nsJordan s ∧ deriv nsJordan s ≤ 1 / 50 := by
  rw [deriv_nsJordan_eq]
  have hx_lo : ((21 : ℝ) / 20) ^ 2 ≤ s ^ 2 := by nlinarith
  have hx_hi : s ^ 2 ≤ ((1051 : ℝ) / 1000) ^ 2 := by nlinarith
  have hquad_lo :
      6889 / 2000 + 3 * (-191 / 40) * ((21 : ℝ) / 20) ^ 2 +
        5 * (4063 / 2000) * ((21 : ℝ) / 20) ^ 4 ≤
      6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 := by
    have hfac :
        (6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4) -
        (6889 / 2000 + 3 * (-191 / 40) * ((21 : ℝ) / 20) ^ 2 +
          5 * (4063 / 2000) * ((21 : ℝ) / 20) ^ 4) =
        (s ^ 2 - ((21 : ℝ) / 20) ^ 2) *
          (5 * (4063 / 2000) * (s ^ 2 + ((21 : ℝ) / 20) ^ 2) - 191 * 3 / 40) := by ring
    have hpos : 0 ≤ 5 * (4063 / 2000) * (s ^ 2 + ((21 : ℝ) / 20) ^ 2) - 191 * 3 / 40 := by
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx_lo) hpos]
  have hquad_hi :
      6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 ≤
      6889 / 2000 + 3 * (-191 / 40) * ((1051 : ℝ) / 1000) ^ 2 +
        5 * (4063 / 2000) * ((1051 : ℝ) / 1000) ^ 4 := by
    have hfac :
        (6889 / 2000 + 3 * (-191 / 40) * ((1051 : ℝ) / 1000) ^ 2 +
          5 * (4063 / 2000) * ((1051 : ℝ) / 1000) ^ 4) -
        (6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4) =
        (((1051 : ℝ) / 1000) ^ 2 - s ^ 2) *
          (5 * (4063 / 2000) * (s ^ 2 + ((1051 : ℝ) / 1000) ^ 2) - 191 * 3 / 40) := by ring
    have hpos : 0 ≤ 5 * (4063 / 2000) * (s ^ 2 + ((1051 : ℝ) / 1000) ^ 2) - 191 * 3 / 40 := by
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx_hi) hpos]
  constructor <;> norm_num at hquad_lo hquad_hi ⊢ <;> linarith

private lemma nsJordan_monotoneOn_1051_121 :
    MonotoneOn nsJordan (Set.Icc (1051 / 1000) (121 / 100)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuous_nsScalar _ _ _).continuousOn
    (fun s _ => (hasDerivAt_nsJordan s).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  rw [deriv_nsJordan]
  have hs_lo : (1051 : ℝ) / 1000 ≤ s := (interior_subset hs).1
  have hx_lo : ((1051 : ℝ) / 1000) ^ 2 ≤ s ^ 2 := by nlinarith
  have hfac : 6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 =
      (5 * (4063 / 2000)) * (s ^ 2 - (1051 / 1000) ^ 2) ^ 2 +
      ((10 * (4063 / 2000)) * (1051 / 1000) ^ 2 + 3 * (-191 / 40)) *
        (s ^ 2 - (1051 / 1000) ^ 2) +
      (6889 / 2000 + 3 * (-191 / 40) * (1051 / 1000) ^ 2 +
        5 * (4063 / 2000) * (1051 / 1000) ^ 4) := by ring
  rw [hfac]
  have h0 : 0 ≤ (5 * (4063 / 2000 : ℝ)) * (s ^ 2 - (1051 / 1000) ^ 2) ^ 2 := by positivity
  have h1 : 0 ≤ ((10 * (4063 / 2000 : ℝ)) * (1051 / 1000) ^ 2 + 3 * (-191 / 40)) *
      (s ^ 2 - (1051 / 1000) ^ 2) := by
    have hc : 0 ≤ (10 * (4063 / 2000 : ℝ)) * (1051 / 1000) ^ 2 + 3 * (-191 / 40) := by norm_num
    nlinarith
  have h2 : (0 : ℝ) ≤ 6889 / 2000 + 3 * (-191 / 40) * (1051 / 1000) ^ 2 +
      5 * (4063 / 2000) * (1051 / 1000) ^ 4 := by norm_num
  linarith

/-- **O51 Lemma 1c (`nsJordan_maps_half_121`)**: Forward invariance of the enlarged Jordan band
`[1/2, 121/100] → [17/25, 121/100] ⊆ [1/2, 121/100]`. -/
theorem nsJordan_maps_half_121 {s : ℝ} (hlo : 1 / 2 ≤ s) (hhi : s ≤ 121 / 100) :
    17 / 25 ≤ nsJordan s ∧ nsJordan s ≤ 121 / 100 := by
  by_cases h1 : s ≤ 11 / 20
  · have hlow := nsJordan_monotoneOn_0_55 ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ hlo
    have hupp := nsJordan_monotoneOn_0_55 ⟨by linarith, h1⟩ ⟨by norm_num, le_rfl⟩ h1
    have hv_lo : (17 : ℝ) / 25 ≤ nsJordan (1 / 2) := by unfold nsJordan nsScalar; norm_num
    have hv_hi : nsJordan (11 / 20) ≤ (121 : ℝ) / 100 := by unfold nsJordan nsScalar; norm_num
    exact ⟨hv_lo.trans hlow, hupp.trans hv_hi⟩
  · push_neg at h1
    by_cases h2 : s ≤ 14 / 25
    · have hmono : MonotoneOn (fun t => nsJordan t + (1 / 10 : ℝ) * t) (Set.Icc (11 / 20) (14 / 25)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          ((continuous_nsScalar _ _ _).add (continuous_const.mul continuous_id)).continuousOn
          (fun t _ => ((hasDerivAt_nsJordan t).add ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have hd : HasDerivAt (fun x => nsJordan x + (1 / 10 : ℝ) * x) (deriv nsJordan t + 1 / 10) t := by
          rw [deriv_nsJordan]
          simpa using (hasDerivAt_nsJordan t).add ((hasDerivAt_id t).const_mul (1 / 10 : ℝ))
        rw [hd.deriv]
        linarith [(nsJordan_deriv_bounds_55_56 (interior_subset ht).1 (interior_subset ht).2).1]
      have hanti : AntitoneOn (fun t => nsJordan t - (1 / 10 : ℝ) * t) (Set.Icc (11 / 20) (14 / 25)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          ((continuous_nsScalar _ _ _).sub (continuous_const.mul continuous_id)).continuousOn
          (fun t _ => ((hasDerivAt_nsJordan t).sub ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have hd : HasDerivAt (fun x => nsJordan x - (1 / 10 : ℝ) * x) (deriv nsJordan t - 1 / 10) t := by
          rw [deriv_nsJordan]
          simpa using (hasDerivAt_nsJordan t).sub ((hasDerivAt_id t).const_mul (1 / 10 : ℝ))
        rw [hd.deriv]
        linarith [(nsJordan_deriv_bounds_55_56 (interior_subset ht).1 (interior_subset ht).2).2]
      have hm := hmono ⟨le_rfl, by norm_num⟩ ⟨h1.le, h2⟩ h1.le
      have ha := hanti ⟨le_rfl, by norm_num⟩ ⟨h1.le, h2⟩ h1.le
      have hval : (17 : ℝ) / 25 ≤ nsJordan (11 / 20) - 1 / 1000 ∧
          nsJordan (11 / 20) + 1 / 1000 ≤ 121 / 100 := by
        unfold nsJordan nsScalar; norm_num
      exact ⟨by linarith, by linarith⟩
    · push_neg at h2
      by_cases h3 : s ≤ 21 / 20
      · have hlow := nsJordan_antitoneOn_56_105 ⟨h2.le, h3⟩ ⟨by norm_num, le_rfl⟩ h3
        have hupp := nsJordan_antitoneOn_56_105 ⟨le_rfl, by norm_num⟩ ⟨h2.le, h3⟩ h2.le
        have hv_lo : (17 : ℝ) / 25 ≤ nsJordan (21 / 20) := by unfold nsJordan nsScalar; norm_num
        have hv_hi : nsJordan (14 / 25) ≤ (121 : ℝ) / 100 := by unfold nsJordan nsScalar; norm_num
        exact ⟨hv_lo.trans hlow, hupp.trans hv_hi⟩
      · push_neg at h3
        by_cases h4 : s ≤ 1051 / 1000
        · have hmono : MonotoneOn (fun t => nsJordan t + (1 / 100 : ℝ) * t) (Set.Icc (21 / 20) (1051 / 1000)) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              ((continuous_nsScalar _ _ _).add (continuous_const.mul continuous_id)).continuousOn
              (fun t _ => ((hasDerivAt_nsJordan t).add ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt)
              (fun t ht => ?_)
            have hd : HasDerivAt (fun x => nsJordan x + (1 / 100 : ℝ) * x) (deriv nsJordan t + 1 / 100) t := by
              rw [deriv_nsJordan]
              simpa using (hasDerivAt_nsJordan t).add ((hasDerivAt_id t).const_mul (1 / 100 : ℝ))
            rw [hd.deriv]
            linarith [(nsJordan_deriv_bounds_105_1051 (interior_subset ht).1 (interior_subset ht).2).1]
          have hanti : AntitoneOn (fun t => nsJordan t - (1 / 50 : ℝ) * t) (Set.Icc (21 / 20) (1051 / 1000)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
              ((continuous_nsScalar _ _ _).sub (continuous_const.mul continuous_id)).continuousOn
              (fun t _ => ((hasDerivAt_nsJordan t).sub ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt)
              (fun t ht => ?_)
            have hd : HasDerivAt (fun x => nsJordan x - (1 / 50 : ℝ) * x) (deriv nsJordan t - 1 / 50) t := by
              rw [deriv_nsJordan]
              simpa using (hasDerivAt_nsJordan t).sub ((hasDerivAt_id t).const_mul (1 / 50 : ℝ))
            rw [hd.deriv]
            linarith [(nsJordan_deriv_bounds_105_1051 (interior_subset ht).1 (interior_subset ht).2).2]
          have hm := hmono ⟨le_rfl, by norm_num⟩ ⟨h3.le, h4⟩ h3.le
          have ha := hanti ⟨le_rfl, by norm_num⟩ ⟨h3.le, h4⟩ h3.le
          have hval : (17 : ℝ) / 25 ≤ nsJordan (21 / 20) - 1 / 10000 ∧
              nsJordan (21 / 20) + 1 / 5000 ≤ 121 / 100 := by
            unfold nsJordan nsScalar; norm_num
          exact ⟨by linarith, by linarith⟩
        · push_neg at h4
          have hlow := nsJordan_monotoneOn_1051_121 ⟨le_rfl, by norm_num⟩ ⟨h4.le, hhi⟩ h4.le
          have hupp := nsJordan_monotoneOn_1051_121 ⟨h4.le, hhi⟩ ⟨by norm_num, le_rfl⟩ hhi
          have hv_lo : (17 : ℝ) / 25 ≤ nsJordan (1051 / 1000) := by unfold nsJordan nsScalar; norm_num
          have hv_hi : nsJordan (121 / 100) ≤ (121 : ℝ) / 100 := by unfold nsJordan nsScalar; norm_num
          exact ⟨hv_lo.trans hlow, hupp.trans hv_hi⟩

/-- **O51 Theorem 1d (`nsJordan_ratio_and_band`)**: For **ALL** `s ∈ [0, 1]` and **ALL** `k : ℕ`
(including `k = 1, 2, 3, 4, 5, ...` with ZERO lower cutoff `s_lo`!), Keller Jordan's real-world
Muon quintic obeys `(17/25) * s ≤ nsJordan^[k] s ≤ 121/100`. -/
theorem nsJordan_ratio_and_band {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    (17 / 25 : ℝ) * s ≤ nsJordan^[k] s ∧ nsJordan^[k] s ≤ 121 / 100 := by
  have hinv : ∀ j : ℕ,
      (s ≤ nsJordan^[j] s ∧ nsJordan^[j] s ≤ 121 / 100) ∨
      (17 / 25 ≤ nsJordan^[j] s ∧ nsJordan^[j] s ≤ 121 / 100) := by
    intro j
    induction j with
    | zero => exact Or.inl ⟨by simp, by simp; linarith⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      set x := nsJordan^[j] s
      rcases ih with ⟨hsx, hxhi⟩ | ⟨hxlo, hxhi⟩
      · by_cases hhalf : x ≤ 1 / 2
        · left
          have hge : x ≤ nsJordan x := by
            unfold nsJordan nsScalar
            have hu : x ^ 2 ≤ 1 / 4 := by nlinarith [h0.trans hsx]
            have hpoly : 0 ≤ (6889 / 2000 - 1 : ℝ) + (-191 / 40) * x ^ 2 +
                (4063 / 2000) * x ^ 4 := by nlinarith [sq_nonneg (x ^ 2)]
            nlinarith [h0.trans hsx]
          have hle : nsJordan x ≤ 121 / 100 := by
            have hm := nsJordan_monotoneOn_0_55 ⟨h0.trans hsx, by linarith⟩
              ⟨by norm_num, by norm_num⟩ hhalf
            have hv : nsJordan (1 / 2) ≤ 121 / 100 := by unfold nsJordan nsScalar; norm_num
            exact hm.trans hv
          exact ⟨hsx.trans hge, hle⟩
        · right
          exact nsJordan_maps_half_121 (by linarith) hxhi
      · right
        exact nsJordan_maps_half_121 (by linarith) hxhi
  rcases hinv k with ⟨hsx, hxhi⟩ | ⟨hxlo, hxhi⟩
  · exact ⟨by linarith, hxhi⟩
  · exact ⟨by linarith, hxhi⟩

/-! ### 2. Frobenius-Normalized Rectangular `NS_k` Certificate (All `m, n, k`, All Ranks) -/

/-- Practical Frobenius-normalized `k`-step Newton–Schulz operator (`0` when `G = 0`). -/
noncomputable def frobNormNS {m n : ℕ} (a b c : ℝ) (k : ℕ)
    (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if frobNorm G = 0 then 0 else nsIter a b c k ((frobNorm G)⁻¹ • G)

lemma nsMatPoly_transpose {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (X : Matrix m n ℝ) :
    (nsMatPoly a b c X)ᵀ = nsMatPoly a b c Xᵀ := by
  unfold nsMatPoly
  have h1 : (X * (Xᵀ * X))ᵀ = Xᵀ * (X * Xᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h2 : (X * ((Xᵀ * X) * (Xᵀ * X)))ᵀ = Xᵀ * ((X * Xᵀ) * (X * Xᵀ)) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose, h1, h2]

lemma nsIter_transpose {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (k : ℕ) (X : Matrix m n ℝ) :
    (nsIter a b c k X)ᵀ = nsIter a b c k Xᵀ := by
  unfold nsIter
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nsMatPoly_transpose, ih]

private lemma nsScalar_iter_zero (a b c : ℝ) (k : ℕ) : (nsScalar a b c)^[k] 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [nsScalar]

private lemma nsMatPoly_rank_svd_step {m n : ℕ}
    (a b c : ℝ) (Q : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ ind : Fin n → ℝ)
    (hQ : Qᵀ * Q = Matrix.diagonal ind) (hV : Vᵀ * V = 1)
    (hind : ∀ i, ind i * σ i = σ i) :
    nsMatPoly a b c (Q * Matrix.diagonal σ * Vᵀ) =
      Q * Matrix.diagonal (fun i => nsScalar a b c (σ i)) * Vᵀ := by
  set D := Matrix.diagonal σ
  set X := Q * D * Vᵀ
  have hDind : D * Matrix.diagonal ind * D = Matrix.diagonal (fun i => σ i ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have hi := hind i
    calc σ i * ind i * σ i = (ind i * σ i) * σ i := by ring
      _ = σ i ^ 2 := by rw [hi, sq]
  have hG : Xᵀ * X = V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ := by
    calc Xᵀ * X
        = V * (D * ((Qᵀ * Q) * D)) * Vᵀ := by
            simp only [X, D, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = V * (D * Matrix.diagonal ind * D) * Vᵀ := by rw [hQ]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ := by rw [hDind]
  have hXG : X * (Xᵀ * X) = Q * Matrix.diagonal (fun i => σ i ^ 3) * Vᵀ := by
    rw [hG]
    calc (Q * D * Vᵀ) * (V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ)
        = Q * (D * ((Vᵀ * V) * Matrix.diagonal (fun i => σ i ^ 2))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (D * Matrix.diagonal (fun i => σ i ^ 2)) * Vᵀ := by rw [hV, Matrix.one_mul]
      _ = Q * Matrix.diagonal (fun i => σ i ^ 3) * Vᵀ := by
            congr 2; simp only [D, Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  have hG2 : (Xᵀ * X) * (Xᵀ * X) = V * Matrix.diagonal (fun i => σ i ^ 4) * Vᵀ := by
    rw [hG]
    calc (V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ) *
            (V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ)
        = V * (Matrix.diagonal (fun i => σ i ^ 2) *
            ((Vᵀ * V) * Matrix.diagonal (fun i => σ i ^ 2))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => σ i ^ 2) * Matrix.diagonal (fun i => σ i ^ 2)) * Vᵀ := by
            rw [hV, Matrix.one_mul]
      _ = V * Matrix.diagonal (fun i => σ i ^ 4) * Vᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  have hXG2 : X * ((Xᵀ * X) * (Xᵀ * X)) = Q * Matrix.diagonal (fun i => σ i ^ 5) * Vᵀ := by
    rw [hG2]
    calc (Q * D * Vᵀ) * (V * Matrix.diagonal (fun i => σ i ^ 4) * Vᵀ)
        = Q * (D * ((Vᵀ * V) * Matrix.diagonal (fun i => σ i ^ 4))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (D * Matrix.diagonal (fun i => σ i ^ 4)) * Vᵀ := by rw [hV, Matrix.one_mul]
      _ = Q * Matrix.diagonal (fun i => σ i ^ 5) * Vᵀ := by
            congr 2; simp only [D, Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  have hdiag : a • D + b • Matrix.diagonal (fun i => σ i ^ 3) +
      c • Matrix.diagonal (fun i => σ i ^ 5) =
      Matrix.diagonal (fun i => nsScalar a b c (σ i)) := by
    ext i j
    simp only [D, nsScalar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    split_ifs <;> ring
  change a • X + b • (X * (Xᵀ * X)) + c • (X * ((Xᵀ * X) * (Xᵀ * X))) =
    Q * Matrix.diagonal (fun i => nsScalar a b c (σ i)) * Vᵀ
  rw [hXG, hXG2, ← hdiag]
  simp only [X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma nsIter_rank_svd_action {m n : ℕ}
    (a b c : ℝ) (k : ℕ) (Q : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ ind : Fin n → ℝ)
    (hQ : Qᵀ * Q = Matrix.diagonal ind) (hV : Vᵀ * V = 1)
    (hind : ∀ i, ind i * σ i = σ i) :
    nsIter a b c k (Q * Matrix.diagonal σ * Vᵀ) =
      Q * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Vᵀ := by
  unfold nsIter
  induction k with
  | zero => simp
  | succ k ih =>
    have hind_k : ∀ i, ind i * (nsScalar a b c)^[k] (σ i) = (nsScalar a b c)^[k] (σ i) := by
      intro i
      by_cases hσ : σ i = 0
      · rw [hσ, nsScalar_iter_zero, mul_zero]
      · have h1 : ind i = 1 := by
          have := hind i; exact mul_right_cancel₀ hσ (by linarith)
        rw [h1, one_mul]
    rw [Function.iterate_succ_apply', ih, nsMatPoly_rank_svd_step a b c Q V _ ind hQ hV hind_k]
    simp only [Function.iterate_succ_apply']

private lemma exists_rank_svd {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (σ ind : Fin n → ℝ),
      V * Vᵀ = 1 ∧ Vᵀ * V = 1 ∧
      Qᵀ * Q = Matrix.diagonal ind ∧
      (∀ i, 0 ≤ σ i) ∧
      (∀ i, ind i = 0 ∨ ind i = 1) ∧
      (∀ i, ind i * σ i = σ i) ∧
      G = Q * Matrix.diagonal σ * Vᵀ := by
  have hsym : (Gᵀ * G)ᵀ = Gᵀ * G := by simp [Matrix.transpose_mul]
  rcases real_symm_spectral hsym with ⟨V, lam, hV1, hV2, hspec⟩
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i => by
    let e : Fin n → ℝ := fun j => V j i
    have hGV : Gᵀ * G * V = V * Matrix.diagonal lam := by
      calc Gᵀ * G * V = V * Matrix.diagonal lam * (Vᵀ * V) := by rw [hspec]; simp [Matrix.mul_assoc]
        _ = V * Matrix.diagonal lam := by rw [hV2, Matrix.mul_one]
    have hmul : (Gᵀ * G).mulVec e = lam i • e := by
      ext j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hGV
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
    have he_norm : dotProduct e e = 1 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hV2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
    have hpos : 0 ≤ dotProduct e ((Gᵀ * G).mulVec e) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
      exact dotProduct_self_nonneg (G.mulVec e)
    rw [hmul, dotProduct_smul, he_norm, smul_eq_mul, mul_one] at hpos
    exact hpos
  let σ : Fin n → ℝ := fun i => Real.sqrt (lam i)
  let dinv : Fin n → ℝ := fun i => if lam i = 0 then 0 else (Real.sqrt (lam i))⁻¹
  let ind : Fin n → ℝ := fun i => if lam i = 0 then 0 else 1
  let Q : Matrix (Fin m) (Fin n) ℝ := G * V * Matrix.diagonal dinv
  have hGVG : Vᵀ * (Gᵀ * G) * V = Matrix.diagonal lam := by
    calc Vᵀ * (Gᵀ * G) * V = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) := by
            rw [hspec]; simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hV2, Matrix.one_mul, Matrix.mul_one]
  have hQtQ : Qᵀ * Q = Matrix.diagonal ind := by
    calc Qᵀ * Q = Matrix.diagonal dinv * (Vᵀ * (Gᵀ * G) * V) * Matrix.diagonal dinv := by
            simp only [Q, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal dinv * Matrix.diagonal lam * Matrix.diagonal dinv := by rw [hGVG]
      _ = Matrix.diagonal ind := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; funext i; dsimp only [dinv, ind]
            by_cases hi : lam i = 0
            · simp [hi]
            · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
              have hs : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr hpos
              simp only [hi, ↓reduceIte]
              have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt hpos.le
              field_simp [hs.ne']; linarith
  have hnorm_zero : ∀ i, lam i = 0 → ∀ j, (G * V) j i = 0 := fun i hi j => by
    have hdiag_i := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hGVG
    have hsum : ∑ r : Fin m, (G * V) r i ^ 2 = 0 := by
      have : ((G * V)ᵀ * (G * V)) i i = 0 := by
        simpa [Matrix.transpose_mul, Matrix.mul_assoc, hi] using hdiag_i
      rw [Matrix.mul_apply] at this
      calc ∑ r : Fin m, (G * V) r i ^ 2
          = ∑ r : Fin m, (G * V)ᵀ i r * (G * V) r i :=
              Finset.sum_congr rfl fun r _ => by rw [Matrix.transpose_apply, sq]
        _ = 0 := this
    have hj : (G * V) j i ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun r _ => sq_nonneg ((G * V) r i)) (Finset.mem_univ j)).trans_eq hsum
    nlinarith [sq_nonneg ((G * V) j i)]
  have hG_eq : G = Q * Matrix.diagonal σ * Vᵀ := by
    have hGV_eq : Q * Matrix.diagonal σ = G * V := by
      dsimp only [Q]; rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      ext j i
      simp only [Matrix.mul_diagonal]
      by_cases hi : lam i = 0
      · simp [dinv, σ, hi, hnorm_zero i hi j]
      · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
        have hs : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        simp [dinv, σ, hi, inv_mul_cancel₀ hs]
    rw [hGV_eq, Matrix.mul_assoc, hV1, Matrix.mul_one]
  refine ⟨Q, V, σ, ind, hV1, hV2, hQtQ, fun i => Real.sqrt_nonneg _, fun i => ?_, fun i => ?_, hG_eq⟩
  · dsimp only [ind]; split_ifs <;> simp
  · dsimp only [ind, σ]; split_ifs with hi
    · simp [hi]
    · simp

private lemma frobNormNS_cert_right {m n : ℕ} {a b c α β : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ β)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    α * frobNorm G ≤ frobInner G (frobNormNS a b c k G) ∧
    frobNormSq (frobNormNS a b c k G) ≤ β ^ 2 * (n : ℝ) ∧
    SpecLe (frobNormNS a b c k G) β := by
  by_cases hG0 : frobNorm G = 0
  · have hf0 : frobNormNS a b c k G = 0 := by simp [frobNormNS, hG0]
    rw [hf0, hG0]
    refine ⟨by simp [frobInner, Matrix.trace, Matrix.diag], ?_,
      ⟨hβ, fun v => by
        simp only [Matrix.zero_mulVec, dotProduct_zero]
        exact mul_nonneg (sq_nonneg β) (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))⟩⟩
    rw [frobNormSq_eq_sum]; simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg β) (Nat.cast_nonneg n)
  · have hpos : 0 < frobNorm G := lt_of_le_of_ne (frobNorm_nonneg G) (Ne.symm hG0)
    rcases exists_rank_svd G with ⟨Q, V, σ, ind, hV1, hV2, hQtQ, hσ_nn, hind01, hind_σ, hG_eq⟩
    let s : Fin n → ℝ := fun i => (frobNorm G)⁻¹ * σ i
    let φ : Fin n → ℝ := fun i => (nsScalar a b c)^[k] (s i)
    have hnormG_sq : frobNormSq G = ∑ i : Fin n, σ i ^ 2 := by
      have : frobInner G G = Matrix.trace ((Q * Matrix.diagonal σ * Vᵀ)ᵀ *
          (Q * Matrix.diagonal σ * Vᵀ)) := congrArg (fun M => frobInner M M) hG_eq
      unfold frobNormSq; rw [this]
      calc Matrix.trace ((Q * Matrix.diagonal σ * Vᵀ)ᵀ * (Q * Matrix.diagonal σ * Vᵀ))
          = Matrix.trace (V * (Matrix.diagonal σ * (Qᵀ * Q) * Matrix.diagonal σ) * Vᵀ) := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Matrix.trace (V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ) := by
              rw [hQtQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : (fun i => σ i * ind i * σ i) = (fun i => σ i ^ 2) := funext fun i => by
                calc σ i * ind i * σ i = (ind i * σ i) * σ i := by ring
                  _ = σ i ^ 2 := by rw [hind_σ i, sq]
              rw [hd]
        _ = Matrix.trace (Vᵀ * (V * Matrix.diagonal (fun i => σ i ^ 2))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Vᵀ * V) * Matrix.diagonal (fun i => σ i ^ 2)) := by
              rw [Matrix.mul_assoc]
        _ = ∑ i : Fin n, σ i ^ 2 := by
              rw [hV2, Matrix.one_mul, Matrix.trace_diagonal]
    have hs_mem : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := fun i => by
      refine ⟨mul_nonneg (inv_pos.mpr hpos).le (hσ_nn i), ?_⟩
      have hσ_le : σ i ≤ frobNorm G := by
        have h1 : σ i ^ 2 ≤ frobNormSq G := by
          rw [hnormG_sq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (σ j)) (Finset.mem_univ i)
        unfold frobNorm
        exact (Real.le_sqrt (hσ_nn i) (frobNormSq_nonneg_local G)).mpr h1
      calc (frobNorm G)⁻¹ * σ i ≤ (frobNorm G)⁻¹ * frobNorm G :=
            mul_le_mul_of_nonneg_left hσ_le (inv_pos.mpr hpos).le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hX_eq : frobNormNS a b c k G = Q * Matrix.diagonal φ * Vᵀ := by
      rw [frobNormNS, if_neg hG0]
      have hsc : (frobNorm G)⁻¹ • G = Q * Matrix.diagonal s * Vᵀ := by
        calc (frobNorm G)⁻¹ • G
            = (frobNorm G)⁻¹ • (Q * Matrix.diagonal σ * Vᵀ) :=
                congrArg ((frobNorm G)⁻¹ • ·) hG_eq
          _ = Q * ((frobNorm G)⁻¹ • Matrix.diagonal σ) * Vᵀ := by
              rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          _ = Q * Matrix.diagonal s * Vᵀ := by
              rw [← Matrix.diagonal_smul]; rfl
      rw [hsc]
      exact nsIter_rank_svd_action a b c k Q V s ind hQtQ hV2 fun i => by
        dsimp only [s]; rw [← mul_assoc, mul_comm (ind i), mul_assoc, hind_σ i]
    have hφ_b : ∀ i, α * s i ≤ φ i ∧ φ i ≤ β := fun i => hband (s i) (hs_mem i).1 (hs_mem i).2
    have hφ_nn : ∀ i, 0 ≤ φ i := fun i => (mul_nonneg hα (hs_mem i).1).trans (hφ_b i).1
    have hind_φ : ∀ i, ind i * φ i = φ i := fun i => by
      by_cases hσ : σ i = 0
      · dsimp only [φ, s]; rw [hσ, mul_zero, nsScalar_iter_zero, mul_zero]
      · have hi1 : ind i = 1 := mul_right_cancel₀ hσ (by linarith [hind_σ i])
        rw [hi1, one_mul]
    have hinner : frobInner G (frobNormNS a b c k G) = ∑ i : Fin n, σ i * φ i := by
      rw [hX_eq]; conv_lhs => rw [hG_eq]
      unfold frobInner
      calc Matrix.trace ((Q * Matrix.diagonal σ * Vᵀ)ᵀ * (Q * Matrix.diagonal φ * Vᵀ))
          = Matrix.trace (V * (Matrix.diagonal σ * (Qᵀ * Q) * Matrix.diagonal φ) * Vᵀ) := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Matrix.trace (V * Matrix.diagonal (fun i => σ i * φ i) * Vᵀ) := by
              rw [hQtQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : (fun i => σ i * ind i * φ i) = (fun i => σ i * φ i) := funext fun i => by
                calc σ i * ind i * φ i = (ind i * σ i) * φ i := by ring
                  _ = σ i * φ i := by rw [hind_σ i]
              rw [hd]
        _ = Matrix.trace (Vᵀ * (V * Matrix.diagonal (fun i => σ i * φ i))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Vᵀ * V) * Matrix.diagonal (fun i => σ i * φ i)) := by
              rw [Matrix.mul_assoc]
        _ = ∑ i : Fin n, σ i * φ i := by rw [hV2, Matrix.one_mul, Matrix.trace_diagonal]
    have hfsq : frobNormSq (frobNormNS a b c k G) = ∑ i : Fin n, φ i ^ 2 := by
      rw [hX_eq]; unfold frobNormSq frobInner
      calc Matrix.trace ((Q * Matrix.diagonal φ * Vᵀ)ᵀ * (Q * Matrix.diagonal φ * Vᵀ))
          = Matrix.trace (V * (Matrix.diagonal φ * (Qᵀ * Q) * Matrix.diagonal φ) * Vᵀ) := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Matrix.trace (V * Matrix.diagonal (fun i => φ i ^ 2) * Vᵀ) := by
              rw [hQtQ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : (fun i => φ i * ind i * φ i) = (fun i => φ i ^ 2) := funext fun i => by
                calc φ i * ind i * φ i = (ind i * φ i) * φ i := by ring
                  _ = φ i ^ 2 := by rw [hind_φ i, sq]
              rw [hd]
        _ = Matrix.trace (Vᵀ * (V * Matrix.diagonal (fun i => φ i ^ 2))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Vᵀ * V) * Matrix.diagonal (fun i => φ i ^ 2)) := by
              rw [Matrix.mul_assoc]
        _ = ∑ i : Fin n, φ i ^ 2 := by rw [hV2, Matrix.one_mul, Matrix.trace_diagonal]
    refine ⟨?_, ?_, ⟨hβ, fun v => ?_⟩⟩
    · rw [hinner]
      have hge : ∑ i : Fin n, α * (frobNorm G)⁻¹ * σ i ^ 2 ≤ ∑ i : Fin n, σ i * φ i :=
        Finset.sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_left (hφ_b i).1 (hσ_nn i)
          dsimp only [s] at this; linarith
      have hlhs : ∑ i : Fin n, α * (frobNorm G)⁻¹ * σ i ^ 2 = α * frobNorm G := by
        rw [← Finset.mul_sum, ← hnormG_sq, show frobNormSq G = frobNorm G ^ 2 from (frobNorm_sq G).symm]
        field_simp [hpos.ne']
      linarith
    · rw [hfsq]
      calc ∑ i : Fin n, φ i ^ 2 ≤ ∑ _i : Fin n, β ^ 2 :=
            Finset.sum_le_sum fun i _ => by nlinarith [hφ_nn i, (hφ_b i).2]
        _ = β ^ 2 * (n : ℝ) := by simp [mul_comm]
    · rw [hX_eq]
      set w := Vᵀ.mulVec v
      have hVT_iso : dotProduct w w = dotProduct v v := by
        rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hV1,
          Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose,
        Matrix.mulVec_mulVec, hQtQ]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      have hle : ∑ i : Fin n, ind i * (φ i * w i) * (φ i * w i) ≤ ∑ i : Fin n, β ^ 2 * w i ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have hi : ind i ≤ 1 := by rcases hind01 i with h | h <;> linarith
          have hsq : φ i ^ 2 ≤ β ^ 2 := by nlinarith [hφ_nn i, (hφ_b i).2]
          calc ind i * (φ i * w i) * (φ i * w i) = ind i * (φ i ^ 2 * w i ^ 2) := by ring
            _ ≤ 1 * (φ i ^ 2 * w i ^ 2) :=
                mul_le_mul_of_nonneg_right hi (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            _ = φ i ^ 2 * w i ^ 2 := one_mul _
            _ ≤ β ^ 2 * w i ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      calc ∑ i : Fin n, ind i * (φ i * w i) * (φ i * w i)
          ≤ ∑ i : Fin n, β ^ 2 * w i ^ 2 := hle
        _ = β ^ 2 * dotProduct w w := by simp [dotProduct, Finset.mul_sum, sq]
        _ = β ^ 2 * dotProduct v v := by rw [hVT_iso]

/-- **O51 Theorem 2 (`frobNormNS_cert_of_band`)**: For **ALL** `m, n, k : ℕ` and **ALL** matrices
`G : Matrix (Fin m) (Fin n) ℝ` (arbitrary rank, zero `σ_min` floor!), Frobenius-normalized `NS_k`
achieves condition-number-free alignment `α ‖G‖_F`, Frobenius cap `β² min(m, n)`, and spectral cap
`β`. -/
theorem frobNormNS_cert_of_band {m n : ℕ} {a b c α β : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ β)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    α * frobNorm G ≤ frobInner G (frobNormNS a b c k G) ∧
    frobNormSq (frobNormNS a b c k G) ≤ β ^ 2 * (min m n : ℝ) ∧
    SpecLe (frobNormNS a b c k G) β := by
  by_cases hnm : n ≤ m
  · have h := frobNormNS_cert_right hα hβ hband G
    refine ⟨h.1, ?_, h.2.2⟩
    have hm : (min m n : ℝ) = (n : ℝ) := by
      have : min (m : ℝ) (n : ℝ) = (n : ℝ) := min_eq_right (Nat.cast_le.mpr hnm)
      exact_mod_cast this
    rw [hm]; exact h.2.1
  · push_neg at hnm
    have htr_norm : frobNorm Gᵀ = frobNorm G := by
      unfold frobNorm
      congr 1
      change frobNormSq Gᵀ = frobNormSq G
      rw [frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.sum_comm]; rfl
    have htr_ns : (frobNormNS a b c k G)ᵀ = frobNormNS a b c k Gᵀ := by
      unfold frobNormNS
      rw [htr_norm]
      split_ifs
      · simp
      · rw [nsIter_transpose, Matrix.transpose_smul]
    have h := frobNormNS_cert_right hα hβ hband Gᵀ
    have hin : frobInner Gᵀ (frobNormNS a b c k Gᵀ) = frobInner G (frobNormNS a b c k G) := by
      rw [← htr_ns]; unfold frobInner
      calc Matrix.trace ((Gᵀ)ᵀ * (frobNormNS a b c k G)ᵀ)
          = Matrix.trace (G * (frobNormNS a b c k G)ᵀ) := by rw [Matrix.transpose_transpose]
        _ = Matrix.trace ((G * (frobNormNS a b c k G)ᵀ)ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (frobNormNS a b c k G * Gᵀ) := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = Matrix.trace (Gᵀ * frobNormNS a b c k G) := Matrix.trace_mul_comm _ _
    have hfn : frobNormSq (frobNormNS a b c k Gᵀ) = frobNormSq (frobNormNS a b c k G) := by
      rw [← htr_ns, frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.sum_comm]; rfl
    have h1 := h.1
    rw [htr_norm, hin] at h1
    have h2 := h.2.1
    rw [hfn] at h2
    have h3 := h.2.2
    rw [← htr_ns] at h3
    have hsp := specLe_transpose h3
    rw [Matrix.transpose_transpose] at hsp
    have hm : (min m n : ℝ) = (m : ℝ) := by
      have : min (m : ℝ) (n : ℝ) = (m : ℝ) := min_eq_left (Nat.cast_le.mpr hnm.le)
      exact_mod_cast this
    exact ⟨h1, by rw [hm]; exact h2, hsp⟩

/-- Unconditional Keller Jordan quintic `NS_k` certificate for **ALL** `m, n, k : ℕ` and all ranks! -/
theorem frobNormNS_jordan_cert {m n : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    (17 / 25 : ℝ) * frobNorm G ≤ frobInner G (frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k G) ∧
    frobNormSq (frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k G) ≤
      (121 / 100 : ℝ) ^ 2 * (min m n : ℝ) ∧
    SpecLe (frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k G) (121 / 100) :=
  frobNormNS_cert_of_band (by norm_num) (by norm_num)
    (fun _ h0 h1 => nsJordan_ratio_and_band h0 h1 k) G

/-- Unconditional cubic `NS_k` certificate (`α = β = 1`) for ALL `m, n, k : ℕ` and all ranks! -/
theorem frobNormNS_cubic_cert {m n : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm G ≤ frobInner G (frobNormNS (3 / 2) (-1 / 2) 0 k G) ∧
    frobNormSq (frobNormNS (3 / 2) (-1 / 2) 0 k G) ≤ (min m n : ℝ) ∧
    SpecLe (frobNormNS (3 / 2) (-1 / 2) 0 k G) 1 := by
  have h := frobNormNS_cert_of_band (a := 3 / 2) (b := -1 / 2) (c := 0) (k := k)
    (α := 1) (β := 1) (by norm_num) (by norm_num)
    (fun s h0 h1 => by
      have hc := nsCubic_ratio_and_band h0 h1 k
      have heq : nsCubic = nsScalar (3 / 2) (-1 / 2) 0 := rfl
      rw [heq] at hc
      exact ⟨by linarith, hc.2⟩) G
  simpa using h

/-- Unconditional maximally-flat quintic `NS_k` certificate (`α = β = 1`) for ALL `m, n, k : ℕ`! -/
theorem frobNormNS_flat5_cert {m n : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm G ≤ frobInner G (frobNormNS (15 / 8) (-5 / 4) (3 / 8) k G) ∧
    frobNormSq (frobNormNS (15 / 8) (-5 / 4) (3 / 8) k G) ≤ (min m n : ℝ) ∧
    SpecLe (frobNormNS (15 / 8) (-5 / 4) (3 / 8) k G) 1 := by
  have h := frobNormNS_cert_of_band (a := 15 / 8) (b := -5 / 4) (c := 3 / 8) (k := k)
    (α := 1) (β := 1) (by norm_num) (by norm_num)
    (fun s h0 h1 => by
      have hf := nsFlat5_ratio_and_band h0 h1 k
      have heq : nsFlat5 = nsScalar (15 / 8) (-5 / 4) (3 / 8) := rfl
      rw [heq] at hf
      exact ⟨by linarith, hf.2⟩) G
  simpa using h

/-! ### 3. Arbitrary `m × n` Non-Commuting Asymmetric Finite-`NS_k` Convergence & `β/λ` Cap -/

/-- **O51 Theorem 3a (`finiteNS_asym_lyapunov_one_step`)**: Exact `O47` hidden Lyapunov step
identity for ANY update matrix `X` (generalizing `O47.asymPolar_lyapunov_one_step` from exact polar
to finite-`NS_k` directions). -/
theorem finiteNS_asym_lyapunov_one_step {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R X : Matrix (Fin m) (Fin n) ℝ) {a b η : ℝ}
    (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) :
    asymLyap Q c a b (R - η • (X * orthDiag Q (fun i => c i ^ (-b)))) - asymLyap Q c a b R =
      -η * frobInner (R * orthDiag Q (fun i => c i ^ (1 - a))) X +
      (η ^ 2 / 2) * frobInner X (X * orthDiag Q (fun i => c i ^ (1 - (a + b)))) := by
  set W := orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))
  set Wb := orthDiag Q (fun i => c i ^ (-b))
  set A := R * W
  set B := X * Wb * W
  have hsub : (R - η • (X * Wb)) * W = A - η • B := by
    simp only [A, B, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hexp : frobNormSq (A - η • B) - frobNormSq A =
      -2 * η * frobInner A B + η ^ 2 * frobNormSq B := by
    unfold frobNormSq
    rw [frobInner_sub_left, frobInner_sub_right_local, frobInner_sub_right_local,
      frobInner_smul_left, frobInner_smul_right_local, frobInner_smul_left,
      frobInner_smul_right_local, frobInner_comm_local B A]
    ring
  have hlin : frobInner A B = frobInner (R * orthDiag Q (fun i => c i ^ (1 - a))) X := by
    dsimp only [A, B, W, Wb]
    rw [Matrix.mul_assoc X, orthDiag_rpow_mul_local hQ2 hc]
    have hmul := frobInner_mul_right_orthDiag_local Q (fun i => c i ^ (-b + (1 + b - a) / 2))
      (R * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) X
    have hf : (fun i => c i ^ ((1 + b - a) / 2 + (-b + (1 + b - a) / 2))) =
        (fun i => c i ^ (1 - a)) := funext fun i => by congr 1; ring
    have heq1 : R * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2)) *
        orthDiag Q (fun i => c i ^ (-b + (1 + b - a) / 2)) =
        R * orthDiag Q (fun i => c i ^ (1 - a)) := by
      rw [Matrix.mul_assoc, orthDiag_rpow_mul_local hQ2 hc, hf]
    exact hmul.trans (congrArg (fun M => frobInner M X) heq1)
  have hquad : frobNormSq B = frobInner X (X * orthDiag Q (fun i => c i ^ (1 - (a + b)))) := by
    dsimp only [B, W, Wb]
    rw [Matrix.mul_assoc X, orthDiag_rpow_mul_local hQ2 hc]
    unfold frobNormSq
    rw [frobInner_mul_right_orthDiag_local, Matrix.mul_assoc X, orthDiag_rpow_mul_local hQ2 hc]
    have hf : (fun i => c i ^ ((-b + (1 + b - a) / 2) + (-b + (1 + b - a) / 2))) =
        (fun i => c i ^ (1 - (a + b))) := funext fun i => by congr 1; ring
    rw [hf, frobInner_comm_local]
  unfold asymLyap
  rw [hsub, ← mul_sub, hexp, hlin, hquad]
  ring

/-- **O51 Theorem 3b (`finiteNS_asym_global_exp_conv`)**: Global non-aligned linear convergence on
`L(R) = ½ ‖R C^{1/2}‖_F²` for **ALL** `m, n ≥ 1`, `(a, b) ∈ ℝ²`, SPD `C`, and any update sequence
`X_t` satisfying a finite-`NS` certificate `(α, β)` (zero commutativity `[R₀, C] = 0`, zero `σ_min`
floor!). Compared to `O47`'s exact polar rate `1 - α_0 / 4`, the effective rate simply scales by
`(α / β)²`. -/
theorem finiteNS_asym_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi α β : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_le_β : α ≤ β)
    (R X : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hinner : ∀ t, α * frobNorm (R t * orthDiag Q (fun i => c i ^ (1 - a))) ≤
      frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t))
    (hfn : ∀ t, frobNormSq (X t) ≤ β ^ 2 * (min m n : ℝ))
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α_eff : ℝ := (α / β) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α_eff / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := (α * Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) /
        (2 * β ^ 2 * w_max * rMin)) * q ^ t
      R (t + 1) = R t - η • (X t * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α_eff : ℝ := (α / β) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α_eff / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α_eff / 4) ^ t * trueLoss Q c (R 0) := by
  intro κ rMin α_eff
  have hc : ∀ i, 0 < c i := fun i => hc_lo.trans_le (hlo i)
  have hc_hi : 0 < c_hi := hc_lo.trans_le ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩))
  have hκ_ge1 : 1 ≤ κ := (one_le_div hc_lo).mpr ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩))
  have hrMin_ge1 : (1 : ℝ) ≤ rMin := by
    dsimp only [rMin]; exact_mod_cast Nat.le_min.mpr ⟨hm, hn⟩
  have hrMin_pos : 0 < rMin := by linarith
  set p := 1 - (a + b)
  set w_min : ℝ := min (c_lo ^ p) (c_hi ^ p)
  set w_max : ℝ := max (c_lo ^ p) (c_hi ^ p)
  have hw_b : ∀ i, w_min ≤ c i ^ p ∧ c i ^ p ≤ w_max := fun i =>
    let h := rpow_bounds_any_exp_local hc_lo (hlo i) (hhi i) (p := p); ⟨h.1, h.2.1⟩
  have hw_meta := rpow_bounds_any_exp_local hc_lo le_rfl ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩)) (p := p)
  have hw_min_pos : 0 < w_min := hw_meta.2.2.1
  have hw_max_pos : 0 < w_max := hw_min_pos.trans_le min_le_max
  have hw_ratio : w_max / w_min = κ ^ |p| := hw_meta.2.2.2
  have hα_eq : α_eff = α ^ 2 * w_min / (β ^ 2 * w_max * rMin) := by
    dsimp only [α_eff]; rw [← hw_ratio]
    field_simp [hβ_pos.ne', hw_min_pos.ne', hw_max_pos.ne', hrMin_pos.ne']
  have hα_eff_pos : 0 < α_eff := by rw [hα_eq]; positivity
  have hα_eff_le1 : α_eff ≤ 1 := by
    rw [hα_eq, div_le_one (by positivity)]
    have h1 : α ^ 2 ≤ β ^ 2 := by nlinarith
    have h2 : w_min ≤ w_max := min_le_max
    have h3 : α ^ 2 * w_min ≤ β ^ 2 * w_max :=
      mul_le_mul h1 h2 hw_min_pos.le (sq_nonneg β)
    have h4 : β ^ 2 * w_max * 1 ≤ β ^ 2 * w_max * rMin :=
      mul_le_mul_of_nonneg_left hrMin_ge1 (mul_nonneg (sq_nonneg β) hw_max_pos.le)
    linarith
  set q : ℝ := Real.sqrt (1 - α_eff / 4)
  have hq2t : ∀ t, q ^ (2 * t) = (1 - α_eff / 4) ^ t := fun t => by
    rw [pow_mul, Real.sq_sqrt (by linarith)]
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  set V := fun t => asymLyap Q c a b (R t)
  have hV_nn : ∀ t, 0 ≤ V t := fun t => by
    dsimp only [V, asymLyap]; exact mul_nonneg (by norm_num) (frobNormSq_nonneg_local _)
  have hV_ind : ∀ t, V t ≤ (1 - α_eff / 4) ^ t * V 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      set η := (α * Real.sqrt (2 * w_min * V 0) / (2 * β ^ 2 * w_max * rMin)) * q ^ t
      have hη_nn : 0 ≤ η := by positivity
      have hstep_eq : V (t + 1) - V t =
          -η * frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t) +
          (η ^ 2 / 2) * frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p)) := by
        dsimp only [V]; rw [hstep t]
        exact finiteNS_asym_lyapunov_one_step Q c (R t) (X t) hQ2 hc
      have hG_lo : 2 * w_min * V t ≤ frobNormSq (R t * orthDiag Q (fun i => c i ^ (1 - a))) := by
        have hM_eq : R t * orthDiag Q (fun i => c i ^ (1 - a)) =
            (R t * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) *
              orthDiag Q (fun i => c i ^ (p / 2)) := by
          rw [Matrix.mul_assoc, orthDiag_rpow_mul_local hQ2 hc]
          congr 2; funext i; congr 1; dsimp only [p]; ring
        have hsq : ∀ i, w_min ≤ (c i ^ (p / 2)) ^ 2 := fun i => by
          rw [← Real.rpow_natCast (c i ^ (p / 2)) 2, ← Real.rpow_mul (hc i).le,
            show p / 2 * (2 : ℕ) = p by push_cast; ring]
          exact (hw_b i).1
        have hbd := (frobNormSq_mul_orthDiag_bounds_local hQ1 hQ2
          (R t * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) (fun i => c i ^ (p / 2))
          hsq (fun i => by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hc i).le,
              show p / 2 * (2 : ℕ) = p by push_cast; ring]
            exact (hw_b i).2)).1
        rw [hM_eq]; dsimp only [V, asymLyap]; linarith
      have hnorm_lo : α * Real.sqrt (2 * w_min * V t) ≤
          frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t) := by
        have hrt : Real.sqrt (2 * w_min * V t) ≤
            frobNorm (R t * orthDiag Q (fun i => c i ^ (1 - a))) :=
          Real.sqrt_le_sqrt hG_lo
        exact (mul_le_mul_of_nonneg_left hrt hα_pos.le).trans (hinner t)
      have hquad_hi : frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p)) ≤
          β ^ 2 * w_max * rMin := by
        have hb := (frobInner_orthDiag_bounds_local hQ1 (X t) (fun i => c i ^ p)
          (fun i => (hw_b i).1) (fun i => (hw_b i).2)).2
        have hxf : frobNormSq (X t) ≤ β ^ 2 * rMin := hfn t
        calc frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p))
            ≤ w_max * frobNormSq (X t) := hb
          _ ≤ w_max * (β ^ 2 * rMin) := mul_le_mul_of_nonneg_left hxf hw_max_pos.le
          _ = β ^ 2 * w_max * rMin := by ring
      have h2w_nn : 0 ≤ 2 * w_min := by positivity
      have h2wV0_nn : 0 ≤ 2 * w_min * V 0 := mul_nonneg h2w_nn (hV_nn 0)
      have hquad_term : (η ^ 2 / 2) * (β ^ 2 * w_max * rMin) =
          (α_eff / 4) * (1 - α_eff / 4) ^ t * V 0 := by
        dsimp only [η]
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h2wV0_nn,
          show (q ^ t) ^ 2 = (1 - α_eff / 4) ^ t by rw [← pow_mul, mul_comm, hq2t], hα_eq]
        field_simp [hβ_pos.ne', hw_max_pos.ne', hrMin_pos.ne']; ring
      have hlin_term : η * (α * Real.sqrt (2 * w_min * V t)) =
          α_eff * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by
        dsimp only [η]
        rw [Real.sqrt_mul h2w_nn (V 0), Real.sqrt_mul h2w_nn (V t), hα_eq]
        have hsq : Real.sqrt (2 * w_min) * Real.sqrt (2 * w_min) = 2 * w_min :=
          Real.mul_self_sqrt h2w_nn
        calc (α * (Real.sqrt (2 * w_min) * Real.sqrt (V 0)) / (2 * β ^ 2 * w_max * rMin)) *
              q ^ t * (α * (Real.sqrt (2 * w_min) * Real.sqrt (V t)))
            = (α ^ 2 * (Real.sqrt (2 * w_min) * Real.sqrt (2 * w_min)) /
                (2 * β ^ 2 * w_max * rMin)) * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by ring
          _ = (α ^ 2 * w_min / (β ^ 2 * w_max * rMin)) *
                q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by
                rw [hsq]; field_simp [hβ_pos.ne', hw_max_pos.ne', hrMin_pos.ne']
      have hsub : V (t + 1) ≤ V t - α_eff * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) +
          (α_eff / 4) * (1 - α_eff / 4) ^ t * V 0 := by
        have h1 : -η * frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t) ≤
            -η * (α * Real.sqrt (2 * w_min * V t)) := by
          have := mul_le_mul_of_nonneg_left hnorm_lo hη_nn; linarith
        have h2 : (η ^ 2 / 2) * frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p)) ≤
            (η ^ 2 / 2) * (β ^ 2 * w_max * rMin) :=
          mul_le_mul_of_nonneg_left hquad_hi (div_nonneg (sq_nonneg η) (by norm_num))
        linarith [hstep_eq, hquad_term, hlin_term]
      have hpow_nn : 0 ≤ (1 - α_eff / 4) ^ t := pow_nonneg (by linarith) t
      have hnext : (1 - α_eff / 4) ^ (t + 1) = (1 - α_eff / 4) ^ t * (1 - α_eff / 4) := pow_succ _ t
      by_cases hbig : (1 / 4 : ℝ) * (1 - α_eff / 4) ^ t * V 0 ≤ V t
      · have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0) :=
          mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq_nn t)) (Real.sqrt_nonneg _)
        have hrt_ge : (1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0) ≤ Real.sqrt (V t) := by
          rw [Real.le_sqrt hcoeff_nn (hV_nn t)]
          have hsq : ((1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0)) ^ 2 =
              (1 / 4 : ℝ) * (1 - α_eff / 4) ^ t * V 0 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (hV_nn 0),
              show (q ^ t) ^ 2 = (1 - α_eff / 4) ^ t by rw [← pow_mul, mul_comm, hq2t]]
            ring
          linarith
        have hlin_ge : (α_eff / 2) * (1 - α_eff / 4) ^ t * V 0 ≤
            α_eff * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by
          have hmul := mul_le_mul_of_nonneg_left hrt_ge
            (mul_nonneg (mul_nonneg hα_eff_pos.le (pow_nonneg hq_nn t)) (Real.sqrt_nonneg (V 0)))
          have hsimp : α_eff * q ^ t * Real.sqrt (V 0) * ((1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0)) =
              (α_eff / 2) * (1 - α_eff / 4) ^ t * V 0 := by
            calc α_eff * q ^ t * Real.sqrt (V 0) * ((1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0))
                = (α_eff / 2) * (q ^ t * q ^ t) * (Real.sqrt (V 0) * Real.sqrt (V 0)) := by ring
              _ = (α_eff / 2) * (1 - α_eff / 4) ^ t * V 0 := by
                    rw [Real.mul_self_sqrt (hV_nn 0), ← pow_add, show t + t = 2 * t by ring, hq2t]
          linarith
        rw [hnext]; linarith
      · push_neg at hbig
        have hnonneg : 0 ≤ α_eff * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by positivity
        have hα_term : α_eff * ((1 - α_eff / 4) ^ t * V 0) ≤ 1 * ((1 - α_eff / 4) ^ t * V 0) :=
          mul_le_mul_of_nonneg_right hα_eff_le1 (mul_nonneg hpow_nn (hV_nn 0))
        rw [hnext]; linarith
  intro t
  refine ⟨hV_ind t, ?_⟩
  set e := (a - b) / 2
  have hL_eq : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      trueLoss Q c M = (1 / 2 : ℝ) * frobNormSq ((M * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) *
        orthDiag Q (fun i => c i ^ e)) := fun M => by
    unfold trueLoss
    rw [Matrix.mul_assoc, orthDiag_rpow_mul_local hQ2 hc]
    congr 3; congr 1; funext i; congr 1; dsimp only [e]; ring
  have hm_eq := rpow_bounds_any_exp_local hc_lo le_rfl ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩)) (p := a - b)
  have hbd : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      min (c_lo ^ (a - b)) (c_hi ^ (a - b)) * asymLyap Q c a b M ≤ trueLoss Q c M ∧
      trueLoss Q c M ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) * asymLyap Q c a b M := fun M => by
    rw [hL_eq M]; unfold asymLyap
    have hsq : ∀ i, min (c_lo ^ (a - b)) (c_hi ^ (a - b)) ≤ (c i ^ e) ^ 2 ∧
        (c i ^ e) ^ 2 ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) := fun i => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hc i).le,
        show e * (2 : ℕ) = a - b by dsimp only [e]; push_cast; ring]
      have hh := rpow_bounds_any_exp_local hc_lo (hlo i) (hhi i) (p := a - b)
      exact ⟨hh.1, hh.2.1⟩
    have hf := frobNormSq_mul_orthDiag_bounds_local hQ1 hQ2
      (M * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) (fun i => c i ^ e)
      (fun i => (hsq i).1) (fun i => (hsq i).2)
    exact ⟨by linarith, by linarith⟩
  have hratio : max (c_lo ^ (a - b)) (c_hi ^ (a - b)) =
      κ ^ |a - b| * min (c_lo ^ (a - b)) (c_hi ^ (a - b)) := by
    have := hm_eq.2.2.2
    exact (div_eq_iff hm_eq.2.2.1.ne').mp this
  calc trueLoss Q c (R t)
      ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) * V t := (hbd (R t)).2
    _ ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) * ((1 - α_eff / 4) ^ t * V 0) :=
        mul_le_mul_of_nonneg_left (hV_ind t) (hm_eq.2.2.1.trans_le min_le_max).le
    _ = κ ^ |a - b| * (1 - α_eff / 4) ^ t * (min (c_lo ^ (a - b)) (c_hi ^ (a - b)) * V 0) := by
        rw [hratio]; ring
    _ ≤ κ ^ |a - b| * (1 - α_eff / 4) ^ t * trueLoss Q c (R 0) :=
        mul_le_mul_of_nonneg_left (hbd (R 0)).1
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by linarith) t))

/-- **O51 Corollary 3c (`finiteNS_asym_jordan_global_exp_conv`)**: Unconditional global linear
convergence of Keller Jordan's real-world Muon quintic (`frobNormNS`, ALL `k : ℕ` incl. `k = 5`,
ZERO `σ_min` floor, ZERO commutativity!) — proving `φ_J(1) = 701/1000 ≠ 1` creates NO loss floor. -/
theorem finiteNS_asym_jordan_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (R : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α_eff : ℝ := ((17 / 25 : ℝ) / (121 / 100)) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α_eff / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := ((17 / 25 : ℝ) * Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) /
        (2 * (121 / 100) ^ 2 * w_max * rMin)) * q ^ t
      let X := frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k
        (R t * orthDiag Q (fun i => c i ^ (1 - a)))
      R (t + 1) = R t - η • (X * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α_eff : ℝ := ((17 / 25 : ℝ) / (121 / 100)) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α_eff / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α_eff / 4) ^ t * trueLoss Q c (R 0) :=
  finiteNS_asym_global_exp_conv hm hn Q c hQ1 hQ2 hc_lo hlo hhi (by norm_num) (by norm_num)
    (by norm_num) R
    (fun t => frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k
      (R t * orthDiag Q (fun i => c i ^ (1 - a))))
    (fun t => (frobNormNS_jordan_cert k _).1)
    (fun t => (frobNormNS_jordan_cert k _).2.1)
    hstep

/-- **O51 Theorem 3d (`finiteNS_fixed_step_absorbing_ball`)**: Under fixed step `η > 0`, any
finite-`NS` `(α, β)` asymmetric Muon orbit enters the explicit `O(η²)` sublevel ball
`V_{a,b} ≤ B_abs` in finite time and remains trapped there forever. -/
theorem finiteNS_fixed_step_absorbing_ball {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi α β η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hη : 0 < η)
    (R X : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hinner : ∀ t, α * frobNorm (R t * orthDiag Q (fun i => c i ^ (1 - a))) ≤
      frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t))
    (hfn : ∀ t, frobNormSq (X t) ≤ β ^ 2 * (min m n : ℝ))
    (hstep : ∀ t, R (t + 1) = R t - η • (X t * orthDiag Q (fun i => c i ^ (-b)))) :
    let rMin : ℝ := (min m n : ℝ)
    let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
    let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
    let B_abs : ℝ := (η ^ 2 * β ^ 2 * rMin / 2) *
      (β ^ 2 * rMin * w_max ^ 2 / (α ^ 2 * w_min) + w_max)
    (∃ T : ℕ, asymLyap Q c a b (R T) ≤ B_abs) ∧
    (∀ t : ℕ, asymLyap Q c a b (R t) ≤ B_abs → asymLyap Q c a b (R (t + 1)) ≤ B_abs) := by
  intro rMin w_min w_max B_abs
  have hc : ∀ i, 0 < c i := fun i => hc_lo.trans_le (hlo i)
  have hrMin_pos : 0 < rMin := by
    dsimp only [rMin]; exact_mod_cast Nat.lt_min.mpr ⟨hm, hn⟩
  set p := 1 - (a + b)
  have hw_b : ∀ i, w_min ≤ c i ^ p ∧ c i ^ p ≤ w_max := fun i =>
    let h := rpow_bounds_any_exp_local hc_lo (hlo i) (hhi i) (p := p); ⟨h.1, h.2.1⟩
  have hw_meta := rpow_bounds_any_exp_local hc_lo le_rfl ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩)) (p := p)
  have hw_min_pos : 0 < w_min := hw_meta.2.2.1
  have hw_max_pos : 0 < w_max := hw_min_pos.trans_le min_le_max
  set V := fun t => asymLyap Q c a b (R t)
  set Δ : ℝ := η ^ 2 * β ^ 2 * w_max * rMin / 2
  have hΔ_pos : 0 < Δ := by positivity
  have hstep_drop : ∀ t, V (t + 1) ≤ V t - η * α * Real.sqrt (2 * w_min * V t) + Δ := fun t => by
    have heq : V (t + 1) - V t =
        -η * frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t) +
        (η ^ 2 / 2) * frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p)) := by
      dsimp only [V]; rw [hstep t]
      exact finiteNS_asym_lyapunov_one_step Q c (R t) (X t) hQ2 hc
    have hG_lo : 2 * w_min * V t ≤ frobNormSq (R t * orthDiag Q (fun i => c i ^ (1 - a))) := by
      have hM_eq : R t * orthDiag Q (fun i => c i ^ (1 - a)) =
          (R t * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) *
            orthDiag Q (fun i => c i ^ (p / 2)) := by
        rw [Matrix.mul_assoc, orthDiag_rpow_mul_local hQ2 hc]
        congr 2; funext i; congr 1; dsimp only [p]; ring
      have hbd := (frobNormSq_mul_orthDiag_bounds_local hQ1 hQ2
        (R t * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) (fun i => c i ^ (p / 2))
        (fun i => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hc i).le,
            show p / 2 * (2 : ℕ) = p by push_cast; ring]; exact (hw_b i).1)
        (fun i => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hc i).le,
            show p / 2 * (2 : ℕ) = p by push_cast; ring]; exact (hw_b i).2)).1
      rw [hM_eq]; dsimp only [V, asymLyap]; linarith
    have hlin : η * α * Real.sqrt (2 * w_min * V t) ≤
        η * frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG_lo) hα_pos.le).trans (hinner t)) hη.le
    have hq : (η ^ 2 / 2) * frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p)) ≤ Δ := by
      have hb := (frobInner_orthDiag_bounds_local hQ1 (X t) (fun i => c i ^ p)
        (fun i => (hw_b i).1) (fun i => (hw_b i).2)).2
      have h1 : frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p)) ≤
          β ^ 2 * w_max * rMin := by
        calc frobInner (X t) (X t * orthDiag Q (fun i => c i ^ p))
            ≤ w_max * frobNormSq (X t) := hb
          _ ≤ w_max * (β ^ 2 * rMin) := mul_le_mul_of_nonneg_left (hfn t) hw_max_pos.le
          _ = β ^ 2 * w_max * rMin := by ring
      dsimp only [Δ]
      nlinarith [sq_nonneg η]
    linarith
  set V_thr : ℝ := η ^ 2 * β ^ 4 * w_max ^ 2 * rMin ^ 2 / (2 * α ^ 2 * w_min)
  have hB_eq : B_abs = V_thr + Δ := by
    dsimp only [B_abs, V_thr, Δ]
    field_simp [hα_pos.ne', hw_min_pos.ne']
  have hdrop_above : ∀ t, V_thr < V t → V (t + 1) < V t - Δ := fun t ht => by
    have h2wV_nn : 0 ≤ 2 * w_min * V t :=
      mul_nonneg (mul_nonneg (by norm_num) hw_min_pos.le)
        (mul_nonneg (by norm_num) (frobNormSq_nonneg_local _))
    have hsq : (2 * Δ) ^ 2 < (η * α * Real.sqrt (2 * w_min * V t)) ^ 2 := by
      have hlhs : (2 * Δ) ^ 2 = η ^ 4 * β ^ 4 * w_max ^ 2 * rMin ^ 2 := by
        dsimp only [Δ]; ring
      have hpos : 0 < 2 * α ^ 2 * w_min := by positivity
      have hlt : η ^ 2 * β ^ 4 * w_max ^ 2 * rMin ^ 2 < (2 * α ^ 2 * w_min) * V t := by
        have ht' : η ^ 2 * β ^ 4 * w_max ^ 2 * rMin ^ 2 / (2 * α ^ 2 * w_min) < V t := ht
        have := (div_lt_iff₀ hpos).mp ht'
        linarith
      have hmul : η ^ 4 * β ^ 4 * w_max ^ 2 * rMin ^ 2 <
          (η * α) ^ 2 * (2 * w_min * V t) := by
        have hstep := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hη)
        have hL : η ^ 2 * (η ^ 2 * β ^ 4 * w_max ^ 2 * rMin ^ 2) =
            η ^ 4 * β ^ 4 * w_max ^ 2 * rMin ^ 2 := by ring
        have hR : η ^ 2 * ((2 * α ^ 2 * w_min) * V t) =
            (η * α) ^ 2 * (2 * w_min * V t) := by ring
        linarith
      rw [hlhs, mul_pow, Real.sq_sqrt h2wV_nn]
      exact hmul
    have hlin_gt : 2 * Δ < η * α * Real.sqrt (2 * w_min * V t) := by
      nlinarith [hΔ_pos, show 0 ≤ η * α * Real.sqrt (2 * w_min * V t) by positivity]
    linarith [hstep_drop t]
  refine ⟨?_, fun t ht => ?_⟩
  · by_contra hnever
    push_neg at hnever
    have hdec : ∀ k : ℕ, V k ≤ V 0 - (k : ℝ) * Δ := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hgt : V_thr < V k := by linarith [hnever k, hB_eq, hΔ_pos]
        have := hdrop_above k hgt
        push_cast; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (V 0 / Δ)
    have hneg : V k < 0 := by
      have h1 : V 0 < (k : ℝ) * Δ := (div_lt_iff₀ hΔ_pos).mp hk
      linarith [hdec k]
    linarith [show 0 ≤ V k from mul_nonneg (by norm_num) (frobNormSq_nonneg_local _)]
  · by_cases hgt : V_thr < V t
    · linarith [hdrop_above t hgt]
    · push_neg at hgt
      have hnn : 0 ≤ η * α * Real.sqrt (2 * w_min * V t) := by positivity
      linarith [hstep_drop t, hB_eq]

/-- **O51 Theorem 3e (`finiteNS_wd_spec_envelope`)**: Universal `β / λ` spectral-norm envelope for
decoupled weight decay + any `SpecLe X_t β` direction (generalizing `E08.specLe_muon_envelope` and
`O04` to arbitrary `β`, giving `121 / (100 λ)` for Jordan `NS_k` and `1 / λ` for cubic/quintic
`NS_k` for ALL `k : ℕ`). -/
theorem finiteNS_wd_spec_envelope {m n : ℕ}
    (W X : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam s₀ β : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (_hβ : 0 ≤ β) (hW0 : SpecLe (W 0) s₀) (hX : ∀ t, SpecLe (X t) β)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t - η • X t) (t : ℕ) :
    SpecLe (W t) (β / lam + (1 - η * lam) ^ t * (s₀ - β / lam)) := by
  induction t with
  | zero => simpa using hW0
  | succ t ih =>
    rw [hstep t]
    have h1 := specLe_smul (1 - η * lam) ih
    have h2 := specLe_smul (-η) (hX t)
    have heq : (1 - η * lam) • W t - η • X t = (1 - η * lam) • W t + (-η) • X t := by
      rw [sub_eq_add_neg, neg_smul]
    rw [heq]
    have hadd := specLe_add h1 h2
    have hbnd : |1 - η * lam| * (β / lam + (1 - η * lam) ^ t * (s₀ - β / lam)) + |-η| * β =
        β / lam + (1 - η * lam) ^ (t + 1) * (s₀ - β / lam) := by
      rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith), pow_succ]
      field_simp [hlam.ne']; ring
    rwa [hbnd] at hadd

/-! ### 4. Asymmetric Polar Discrete Cycle Obstructions & Sharp Counterexamples -/

/-- **O51 Theorem 4a (`asymPolar_no_period3_cycle`)**:
For **ALL** dimensions `n : ℕ`, **ALL** symmetric matrices `A : Matrix (Fin n) (Fin n) ℝ`
(not even diagonal or PSD!), and **ALL** step sizes `η > 0`, the normalized-gradient / `1 × n`
asymmetric polar iteration `x_{t+1} = x_t - η u_t`, `A x_t = r_t u_t` (`r_t > 0`, `‖u_t‖₂ = 1`)
admits **NO period-3 cycle**. -/
theorem asymPolar_no_period3_cycle {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_sym : Aᵀ = A)
    {η : ℝ} (hη : 0 < η)
    (x u : Fin 3 → (Fin n → ℝ)) (r : Fin 3 → ℝ)
    (hr : ∀ t, 0 < r t)
    (hu_unit : ∀ t, dotProduct (u t) (u t) = 1)
    (hAx : ∀ t, A.mulVec (x t) = r t • u t)
    (hstep : ∀ t : Fin 3, x (t + 1) = x t - η • u t) : False := by
  have hsum : u 0 + u 1 + u 2 = 0 := by
    have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2
    have e0 : x 1 = x 0 - η • u 0 := h0
    have e1 : x 2 = x 1 - η • u 1 := h1
    have e2 : x 0 = x 2 - η • u 2 := h2
    have hηu : η • (u 0 + u 1 + u 2) = 0 := by
      ext i
      have i0 := congrFun e0 i; have i1 := congrFun e1 i; have i2 := congrFun e2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at i0 i1 i2 ⊢
      linarith
    exact (smul_eq_zero.mp hηu).resolve_left hη.ne'
  have hdot01 : dotProduct (u 0) (u 1) = -(1 / 2 : ℝ) := by
    have hu2 : u 2 = -(u 0 + u 1) := eq_neg_of_add_eq_zero_right hsum
    have h := hu_unit 2
    rw [hu2, neg_dotProduct, dotProduct_neg, neg_neg,
      add_dotProduct, dotProduct_add, dotProduct_add,
      hu_unit 0, hu_unit 1, dotProduct_comm (u 1) (u 0)] at h
    linarith
  have hdot02 : dotProduct (u 0) (u 2) = -(1 / 2 : ℝ) := by
    have h := congrArg (dotProduct (u 0)) hsum
    rw [dotProduct_add, dotProduct_add, dotProduct_zero, hu_unit 0, hdot01] at h
    linarith
  have hdot12 : dotProduct (u 1) (u 2) = -(1 / 2 : ℝ) := by
    have h := congrArg (dotProduct (u 1)) hsum
    rw [dotProduct_add, dotProduct_add, dotProduct_zero, dotProduct_comm (u 1) (u 0), hdot01,
      hu_unit 1] at h
    linarith
  have hdiff0 : r 0 • u 0 - r 1 • u 1 = η • A.mulVec (u 0) := by
    have h := congrArg A.mulVec (hstep 0)
    change A.mulVec (x 1) = A.mulVec (x 0 - η • u 0) at h
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx 0, hAx 1] at h
    exact eq_of_sub_eq_zero (by
      ext i; have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)
  have hdiff1 : r 1 • u 1 - r 2 • u 2 = η • A.mulVec (u 1) := by
    have h := congrArg A.mulVec (hstep 1)
    change A.mulVec (x 2) = A.mulVec (x 1 - η • u 1) at h
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx 1, hAx 2] at h
    exact eq_of_sub_eq_zero (by
      ext i; have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)
  have hsym : dotProduct (u 1) (A.mulVec (u 0)) = dotProduct (u 0) (A.mulVec (u 1)) := by
    rw [dotProduct_mulVec_transpose, hA_sym, dotProduct_comm]
  have hL := congrArg (dotProduct (u 1)) hdiff0
  have hR := congrArg (dotProduct (u 0)) hdiff1
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (u 1) (u 0), hdot01, hu_unit 1] at hL
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    hdot01, hdot02] at hR
  simp only [smul_eq_mul] at hL hR
  have hsym' := congrArg (η * ·) hsym
  have hsum_r : r 0 + r 1 + r 2 = 0 := by linarith [hL, hR, hsym']
  linarith [hr 0, hr 1, hr 2]

/-- **O51 Theorem 4b (`asymPolar_no_minimal_period4_cycle`)**:
For **ALL** `n : ℕ`, **ALL** symmetric `A : Matrix (Fin n) (Fin n) ℝ`, and **ALL** `η > 0`,
every 4-step cycle collapses strictly to period-2 (`x 2 = x 0 ∧ x 3 = x 1 ∧ u 1 = -u 0`) — NO
minimal period-4 cycle exists! -/
theorem asymPolar_no_minimal_period4_cycle {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_sym : Aᵀ = A)
    {η : ℝ} (hη : 0 < η)
    (x u : Fin 4 → (Fin n → ℝ)) (r : Fin 4 → ℝ)
    (hr : ∀ t, 0 < r t)
    (hu_unit : ∀ t, dotProduct (u t) (u t) = 1)
    (hAx : ∀ t, A.mulVec (x t) = r t • u t)
    (hstep : ∀ t : Fin 4, x (t + 1) = x t - η • u t) :
    x 2 = x 0 ∧ x 3 = x 1 ∧ u 1 = -u 0 := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have hηu : η • (u 0 + u 1 + u 2 + u 3) = 0 := by
      ext i
      have i0 := congrFun (hstep 0) i
      have i1 := congrFun (hstep 1) i
      have i2 := congrFun (hstep 2) i
      have i3 := congrFun (hstep 3) i
      change x 1 i = (x 0 - η • u 0) i at i0
      change x 2 i = (x 1 - η • u 1) i at i1
      change x 3 i = (x 2 - η • u 2) i at i2
      change x 0 i = (x 3 - η • u 3) i at i3
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at i0 i1 i2 i3 ⊢
      linarith
    exact (smul_eq_zero.mp hηu).resolve_left hη.ne'
  set a := dotProduct (u 0) (u 1)
  set b := dotProduct (u 0) (u 2)
  set c := dotProduct (u 0) (u 3)
  have h1abc : 1 + a + b + c = 0 := by
    have h := congrArg (dotProduct (u 0)) hsum
    simp only [dotProduct_add, dotProduct_zero, hu_unit 0] at h
    exact h
  have hpair_sq : ∀ p q : Fin n → ℝ,
      dotProduct p p = 1 → dotProduct q q = 1 →
      dotProduct (p + q) (p + q) = 2 + 2 * dotProduct p q := fun p q hp hq => by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hp, hq, dotProduct_comm q p]; ring
  have h23 : dotProduct (u 2) (u 3) = a := by
    have heq : u 2 + u 3 = -(u 0 + u 1) := by
      ext i; have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
    have h1 := congrArg (fun v => dotProduct v v) heq
    dsimp only at h1
    rw [neg_dotProduct, dotProduct_neg, neg_neg,
      hpair_sq (u 2) (u 3) (hu_unit 2) (hu_unit 3),
      hpair_sq (u 0) (u 1) (hu_unit 0) (hu_unit 1)] at h1
    linarith
  have h13 : dotProduct (u 1) (u 3) = b := by
    have heq : u 1 + u 3 = -(u 0 + u 2) := by
      ext i; have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
    have h1 := congrArg (fun v => dotProduct v v) heq
    dsimp only at h1
    rw [neg_dotProduct, dotProduct_neg, neg_neg,
      hpair_sq (u 1) (u 3) (hu_unit 1) (hu_unit 3),
      hpair_sq (u 0) (u 2) (hu_unit 0) (hu_unit 2)] at h1
    linarith
  have h12 : dotProduct (u 1) (u 2) = c := by
    have heq : u 1 + u 2 = -(u 0 + u 3) := by
      ext i; have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
    have h1 := congrArg (fun v => dotProduct v v) heq
    dsimp only at h1
    rw [neg_dotProduct, dotProduct_neg, neg_neg,
      hpair_sq (u 1) (u 2) (hu_unit 1) (hu_unit 2),
      hpair_sq (u 0) (u 3) (hu_unit 0) (hu_unit 3)] at h1
    linarith
  have hdiff : ∀ t : Fin 4, r t • u t - r (t + 1) • u (t + 1) = η • A.mulVec (u t) := fun t => by
    have h := congrArg A.mulVec (hstep t)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx t, hAx (t + 1)] at h
    exact eq_of_sub_eq_zero (by
      ext i; have hi := congrFun h i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)
  have hsym : ∀ s t : Fin 4, dotProduct (u s) (A.mulVec (u t)) = dotProduct (u t) (A.mulVec (u s)) :=
    fun s t => by rw [dotProduct_mulVec_transpose, hA_sym, dotProduct_comm]
  have heq01 : r 1 * (1 + a) = r 0 * a + r 2 * b := by
    have hL := congrArg (dotProduct (u 0)) (hdiff 1)
    have hR := congrArg (dotProduct (u 1)) (hdiff 0)
    change dotProduct (u 0) (r 1 • u 1 - r 2 • u 2) = dotProduct (u 0) (η • A.mulVec (u 1)) at hL
    change dotProduct (u 1) (r 0 • u 0 - r 1 • u 1) = dotProduct (u 1) (η • A.mulVec (u 0)) at hR
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul] at hL hR
    rw [hu_unit 1, dotProduct_comm (u 1) (u 0)] at hR
    simp only [smul_eq_mul] at hL hR
    have hs := congrArg (η * ·) (hsym 0 1)
    linarith [hL, hR, hs]
  have heq23 : r 3 * (1 + a) = r 2 * a + r 0 * b := by
    have hL := congrArg (dotProduct (u 2)) (hdiff 3)
    have hR := congrArg (dotProduct (u 3)) (hdiff 2)
    change dotProduct (u 2) (r 3 • u 3 - r 0 • u 0) = dotProduct (u 2) (η • A.mulVec (u 3)) at hL
    change dotProduct (u 3) (r 2 • u 2 - r 3 • u 3) = dotProduct (u 3) (η • A.mulVec (u 2)) at hR
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul] at hL hR
    rw [h23, dotProduct_comm (u 2) (u 0)] at hL
    rw [dotProduct_comm (u 3) (u 2), h23, hu_unit 3] at hR
    simp only [smul_eq_mul] at hL hR
    have hs := congrArg (η * ·) (hsym 2 3)
    linarith [hL, hR, hs]
  have hzero : (r 1 + r 3) * (1 + a) + (r 0 + r 2) * (1 + c) = 0 := by
    have hab : a + b = -(1 + c) := by linarith [h1abc]
    calc (r 1 + r 3) * (1 + a) + (r 0 + r 2) * (1 + c)
        = (r 1 * (1 + a) + r 3 * (1 + a)) + (r 0 + r 2) * (1 + c) := by ring
      _ = ((r 0 * a + r 2 * b) + (r 2 * a + r 0 * b)) + (r 0 + r 2) * (1 + c) := by
            rw [heq01, heq23]
      _ = (r 0 + r 2) * ((a + b) + (1 + c)) := by ring
      _ = 0 := by rw [hab]; ring
  have ha_ge : -1 ≤ a := by
    have hnn := dotProduct_self_nonneg (u 0 + u 1)
    rw [hpair_sq (u 0) (u 1) (hu_unit 0) (hu_unit 1)] at hnn; linarith
  have hc_ge : -1 ≤ c := by
    have hnn := dotProduct_self_nonneg (u 0 + u 3)
    rw [hpair_sq (u 0) (u 3) (hu_unit 0) (hu_unit 3)] at hnn; linarith
  have ha_eq : a = -1 := by nlinarith [hr 0, hr 1, hr 2, hr 3]
  have hc_eq : c = -1 := by nlinarith [hr 0, hr 1, hr 2, hr 3]
  have hu1_eq : u 1 = -u 0 := by
    have h0 : dotProduct (u 0 + u 1) (u 0 + u 1) = 0 := by
      rw [hpair_sq (u 0) (u 1) (hu_unit 0) (hu_unit 1)]; linarith
    ext i
    have hi : (u 0 i + u 1 i) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (u 0 j + u 1 j)) (Finset.mem_univ i)).trans_eq
        (by simpa [dotProduct, sq] using h0)
    simp only [Pi.neg_apply]; nlinarith [sq_nonneg (u 0 i + u 1 i)]
  have hu3_eq : u 3 = -u 0 := by
    have h0 : dotProduct (u 0 + u 3) (u 0 + u 3) = 0 := by
      rw [hpair_sq (u 0) (u 3) (hu_unit 0) (hu_unit 3)]; linarith
    ext i
    have hi : (u 0 i + u 3 i) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (u 0 j + u 3 j)) (Finset.mem_univ i)).trans_eq
        (by simpa [dotProduct, sq] using h0)
    simp only [Pi.neg_apply]; nlinarith [sq_nonneg (u 0 i + u 3 i)]
  have hu2_eq : u 2 = u 0 := by
    ext i
    have hs := congrFun hsum i
    have h1i := congrFun hu1_eq i
    have h3i := congrFun hu3_eq i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hs h1i h3i
    linarith
  refine ⟨?_, ?_, hu1_eq⟩
  · have h0 := hstep 0; have h1 := hstep 1
    change x 1 = x 0 - η • u 0 at h0
    change x 2 = x 1 - η • u 1 at h1
    rw [h1, h0, hu1_eq, smul_neg, sub_neg_eq_add, sub_add_cancel]
  · have h1 := hstep 1; have h2 := hstep 2
    change x 2 = x 1 - η • u 1 at h1
    change x 3 = x 2 - η • u 2 at h2
    rw [h2, h1, hu1_eq, hu2_eq, smul_neg, sub_neg_eq_add, add_sub_cancel_right]

/-- **O51 Corollary 4c (`asymPolar_metric_no_period3_or_min4`)**: Direct instantiation to `O47`'s
`1 × n` asymmetric polar metric `C^γ` (`γ = 1 - (a + b)`) for any SPD `C = orthDiag Q c` and any
`(a, b) ∈ ℝ²`, `η > 0`. -/
theorem asymPolar_metric_no_period3_or_min4 {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a b η : ℝ) (hη : 0 < η) :
    let A := orthDiag Q (fun i => c i ^ (1 - (a + b)))
    (∀ (x u : Fin 3 → (Fin n → ℝ)) (r : Fin 3 → ℝ),
      (∀ t, 0 < r t) → (∀ t, dotProduct (u t) (u t) = 1) →
      (∀ t, A.mulVec (x t) = r t • u t) →
      (∀ t, x (t + 1) = x t - η • u t) → False) ∧
    (∀ (x u : Fin 4 → (Fin n → ℝ)) (r : Fin 4 → ℝ),
      (∀ t, 0 < r t) → (∀ t, dotProduct (u t) (u t) = 1) →
      (∀ t, A.mulVec (x t) = r t • u t) →
      (∀ t, x (t + 1) = x t - η • u t) →
      x 2 = x 0 ∧ x 3 = x 1 ∧ u 1 = -u 0) := by
  intro A
  have hsym : Aᵀ = A := by simp [A, orthDiag, Matrix.transpose_mul, Matrix.mul_assoc]
  exact ⟨asymPolar_no_period3_cycle A hsym hη, asymPolar_no_minimal_period4_cycle A hsym hη⟩

private lemma mat2_diag_uv (w₀ w₁ : ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    let G := R * Matrix.diagonal ![w₀, w₁]
    u2 G = ((w₀ + w₁) / 2) * u2 R + ((w₀ - w₁) / 2) * p2 R ∧
    v2 G = ((w₀ + w₁) / 2) * v2 R + ((w₀ - w₁) / 2) * q2 R := by
  intro G
  constructor <;> simp [G, u2, v2, p2, q2, Matrix.mul_diagonal] <;> ring

private lemma mat2_eq_of_uvpq {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u2 M = u2 N) (hv : v2 M = v2 N) (hp : p2 M = p2 N) (hq : q2 M = q2 N) :
    M = N := by
  simp only [u2, v2, p2, q2] at hu hv hp hq
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith

/-- **O51 Theorem 4d (`asymPolar_mat2_det_pos_no_period_ge_3`)**:
For ANY `2 × 2` diagonal SPD `C = diag(c₀, c₁)`, ANY `(a, b) ∈ ℝ²`, ANY `η > 0`, and ANY
cycle length `k ≥ 1`, every periodic orbit of `R_{t+1} = R_t - η polar(R_t C^{1-(a+b)})` remaining
inside `{det R_t > 0}` collapses to exact period-2 (`∀ t, R (t + 2) = R t`) — NO minimal period
`k ≥ 3` exists inside `{det > 0}`! -/
theorem asymPolar_mat2_det_pos_no_period_ge_3 {k : ℕ} [NeZero k]
    {c₀ c₁ a b η : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hη : 0 < η)
    (R : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ t, 0 < R t 0 0 * R t 1 1 - R t 0 1 * R t 1 0)
    (hstep : ∀ t : Fin k,
      let G := R t * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]
      R (t + 1) = R t - η • ((rPlus G)⁻¹ • rotPart G)) :
    ∀ t : Fin k, R (t + 2) = R t := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  set w₀ := c₀ ^ (1 - (a + b))
  set w₁ := c₁ ^ (1 - (a + b))
  have hw₀ : 0 < w₀ := Real.rpow_pos_of_pos hc₀ _
  have hw₁ : 0 < w₁ := Real.rpow_pos_of_pos hc₁ _
  set s : ℝ := η * (w₀ + w₁) / 2
  have hs_pos : 0 < s := by positivity
  let G : Fin k → Matrix (Fin 2) (Fin 2) ℝ := fun t => R t * Matrix.diagonal ![w₀, w₁]
  let r : Fin k → ℝ := fun t => rPlus (G t)
  let eu : Fin k → ℝ := fun t => u2 (G t) / r t
  let ev : Fin k → ℝ := fun t => v2 (G t) / r t
  have hr_pos : ∀ t, 0 < r t := fun t => by
    have hdetG : 0 < G t 0 0 * G t 1 1 - G t 0 1 * G t 1 0 := by
      have : G t 0 0 * G t 1 1 - G t 0 1 * G t 1 0 =
          w₀ * w₁ * (R t 0 0 * R t 1 1 - R t 0 1 * R t 1 0) := by
        simp [G, Matrix.mul_diagonal]; ring
      rw [this]; exact mul_pos (mul_pos hw₀ hw₁) (hdet t)
    have h := mat2_det_eq_rPlus_sq_sub_rMinus_sq (G t)
    have h1 : 0 ≤ rPlus (G t) := Real.sqrt_nonneg _
    have h2 : 0 ≤ rMinus (G t) := Real.sqrt_nonneg _
    dsimp only [r]; nlinarith
  have hp_const : ∀ t : Fin k, p2 (R (t + 1)) = p2 (R t) := fun t => by
    rw [hstep t]; simp [p2, rotPart]
  have hq_const : ∀ t : Fin k, q2 (R (t + 1)) = q2 (R t) := fun t => by
    rw [hstep t]; simp [q2, rotPart]
  have hz_step : ∀ t : Fin k,
      u2 (G (t + 1)) = (r t - s) * eu t ∧ v2 (G (t + 1)) = (r t - s) * ev t := fun t => by
    have huR : u2 (R (t + 1)) = u2 (R t) - η * eu t := by
      rw [hstep t]; simp [u2, rotPart, eu, r, G, div_eq_mul_inv]; ring
    have hvR : v2 (R (t + 1)) = v2 (R t) - η * ev t := by
      rw [hstep t]; simp [v2, rotPart, ev, r, G, div_eq_mul_inv]; ring
    have hG0 := mat2_diag_uv w₀ w₁ (R t)
    have hG1 := mat2_diag_uv w₀ w₁ (R (t + 1))
    have heu_r : r t * eu t = u2 (G t) := mul_div_cancel₀ _ (hr_pos t).ne'
    have hev_r : r t * ev t = v2 (G t) := mul_div_cancel₀ _ (hr_pos t).ne'
    constructor
    · rw [hG1.1, huR, hp_const t]; dsimp only [s]; linarith [hG0.1, heu_r]
    · rw [hG1.2, hvR, hq_const t]; dsimp only [s]; linarith [hG0.2, hev_r]
  have hr_abs : ∀ t : Fin k, r (t + 1) = |r t - s| := fun t => by
    have hsq_e : eu t ^ 2 + ev t ^ 2 = 1 := by
      dsimp only [eu, ev]
      have hrsq : r t ^ 2 = u2 (G t) ^ 2 + v2 (G t) ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [(hr_pos t).ne']; linarith
    have hsq : r (t + 1) ^ 2 = (r t - s) ^ 2 := by
      have hrsq : r (t + 1) ^ 2 = u2 (G (t + 1)) ^ 2 + v2 (G (t + 1)) ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [hrsq, (hz_step t).1, (hz_step t).2]
      calc ((r t - s) * eu t) ^ 2 + ((r t - s) * ev t) ^ 2
          = (r t - s) ^ 2 * (eu t ^ 2 + ev t ^ 2) := by ring
        _ = (r t - s) ^ 2 := by rw [hsq_e, mul_one]
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (hr_pos (t + 1)).le, Real.sqrt_sq_eq_abs] at habs
  have hex_lt : ∃ t₀ : Fin k, r t₀ < s := by
    by_contra hall
    push_neg at hall
    have hstep_dec : ∀ t : Fin k, r (t + 1) = r t - s := fun t => by
      rw [hr_abs t, abs_of_nonneg (sub_nonneg.mpr (hall t))]
    have hsum : ∑ t : Fin k, r (t + 1) = ∑ t : Fin k, r t :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin k)) r
    have hsum' : ∑ t : Fin k, r (t + 1) = ∑ t : Fin k, r t - (k : ℝ) * s := by
      simp_rw [hstep_dec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    nlinarith
  have hfix2 : ∀ t : Fin k, r t < s → R (t + 2) = R t := fun t ht => by
    have hrt1 : r (t + 1) = s - r t := by rw [hr_abs t, abs_of_neg (by linarith)]; ring
    have he1 : eu (t + 1) = -eu t ∧ ev (t + 1) = -ev t := by
      constructor
      · dsimp only [eu]; rw [(hz_step t).1, hrt1]; field_simp [show s - r t ≠ 0 by linarith]; ring
      · dsimp only [ev]; rw [(hz_step t).2, hrt1]; field_simp [show s - r t ≠ 0 by linarith]; ring
    have h112 : (1 : Fin k) + 1 = 2 := by
      apply Fin.ext
      rw [Fin.val_add]
      change (1 % k + 1 % k) % k = 2 % k
      rw [← Nat.add_mod]
    have hG2_eq : u2 (G (t + 2)) = u2 (G t) ∧ v2 (G (t + 2)) = v2 (G t) := by
      have hz2 := hz_step (t + 1)
      have hidx : t + 1 + 1 = t + 2 := by rw [add_assoc, h112]
      rw [hidx] at hz2
      have heu_r : r t * eu t = u2 (G t) := mul_div_cancel₀ _ (hr_pos t).ne'
      have hev_r : r t * ev t = v2 (G t) := mul_div_cancel₀ _ (hr_pos t).ne'
      constructor
      · rw [hz2.1, hrt1, he1.1]; linarith
      · rw [hz2.2, hrt1, he1.2]; linarith
    have hp2 : p2 (R (t + 2)) = p2 (R t) := by
      have hidx : t + 2 = t + 1 + 1 := by rw [← h112, ← add_assoc]
      rw [hidx, hp_const (t + 1), hp_const t]
    have hq2 : q2 (R (t + 2)) = q2 (R t) := by
      have hidx : t + 2 = t + 1 + 1 := by rw [← h112, ← add_assoc]
      rw [hidx, hq_const (t + 1), hq_const t]
    have hG0 := mat2_diag_uv w₀ w₁ (R t)
    have hG2 := mat2_diag_uv w₀ w₁ (R (t + 2))
    have hsum_pos : 0 < (w₀ + w₁) / 2 := by positivity
    have hu2_eq : u2 (R (t + 2)) = u2 (R t) := by nlinarith [hG0.1, hG2.1, hp2, hG2_eq.1]
    have hv2_eq : v2 (R (t + 2)) = v2 (R t) := by nlinarith [hG0.2, hG2.2, hq2, hG2_eq.2]
    exact mat2_eq_of_uvpq hu2_eq hv2_eq hp2 hq2
  have hdet_step2 : ∀ t : Fin k, R (t + 2) = R t → R ((t + 1) + 2) = R (t + 1) := fun t h => by
    have h1 := hstep t
    have h2 := hstep (t + 2)
    have hidx : t + 2 + 1 = (t + 1) + 2 := by ac_rfl
    rw [hidx, h] at h2
    exact h2.trans h1.symm
  rcases hex_lt with ⟨t₀, ht₀⟩
  let step1 : Fin k → Fin k := fun u => u + 1
  have hall_off : ∀ j : ℕ, R (step1^[j] t₀ + 2) = R (step1^[j] t₀) := fun j => by
    induction j with
    | zero => simpa using hfix2 t₀ ht₀
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hdet_step2 (step1^[j] t₀) ih
  have hiter_val : ∀ j : ℕ, (step1^[j] t₀).val = (t₀.val + j) % k := fun j => by
    induction j with
    | zero => simp [Nat.mod_eq_of_lt t₀.isLt]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [step1]
      rw [Fin.val_add, ih]
      change ((t₀.val + j) % k + 1 % k) % k = (t₀.val + (j + 1)) % k
      rw [← Nat.add_mod, add_assoc]
  intro t
  let j : ℕ := t.val + k - t₀.val
  have heq : step1^[j] t₀ = t := by
    apply Fin.ext
    rw [hiter_val]
    have hadd : t₀.val + j = t.val + k := by
      have := t₀.isLt; dsimp only [j]; omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  have hres := hall_off j
  rwa [heq] at hres

/-- **O51 Theorem 4e (`asymPolar_mat2_det_pos_open_period2_trap`)**: Explicit open-set condition
yielding non-trivial exact period-2 cycles `R₂ = R₀, R₁ ≠ R₀` inside `{det > 0}` for arbitrary
non-commuting `2 × 2` matrices! -/
theorem asymPolar_mat2_det_pos_open_period2_trap
    {c₀ c₁ a b η : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hη : 0 < η)
    (R₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet0 : 0 < R₀ 0 0 * R₀ 1 1 - R₀ 0 1 * R₀ 1 0)
    (hsmall : rPlus (R₀ * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]) <
      η * (c₀ ^ (1 - (a + b)) + c₁ ^ (1 - (a + b))) / 2) :
    let G₀ := R₀ * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]
    let P₀ := (rPlus G₀)⁻¹ • rotPart G₀
    let R₁ := R₀ - η • P₀
    let G₁ := R₁ * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]
    let P₁ := (rPlus G₁)⁻¹ • rotPart G₁
    P₁ = -P₀ ∧ R₁ - η • P₁ = R₀ ∧ R₁ ≠ R₀ := by
  intro G₀ P₀ R₁ G₁ P₁
  set w₀ := c₀ ^ (1 - (a + b))
  set w₁ := c₁ ^ (1 - (a + b))
  have hw₀ : 0 < w₀ := Real.rpow_pos_of_pos hc₀ _
  have hw₁ : 0 < w₁ := Real.rpow_pos_of_pos hc₁ _
  set s := η * (w₀ + w₁) / 2
  have hr₀_pos : 0 < rPlus G₀ := by
    have hd : 0 < G₀ 0 0 * G₀ 1 1 - G₀ 0 1 * G₀ 1 0 := by
      have : G₀ 0 0 * G₀ 1 1 - G₀ 0 1 * G₀ 1 0 = w₀ * w₁ * (R₀ 0 0 * R₀ 1 1 - R₀ 0 1 * R₀ 1 0) := by
        simp [G₀, Matrix.mul_diagonal]; ring
      rw [this]; exact mul_pos (mul_pos hw₀ hw₁) hdet0
    have h := mat2_det_eq_rPlus_sq_sub_rMinus_sq G₀
    have h1 : 0 ≤ rPlus G₀ := Real.sqrt_nonneg _
    have h2 : 0 ≤ rMinus G₀ := Real.sqrt_nonneg _
    nlinarith
  have hp1 : p2 R₁ = p2 R₀ := by simp [R₁, P₀, p2, rotPart]
  have hq1 : q2 R₁ = q2 R₀ := by simp [R₁, P₀, q2, rotPart]
  have hu1 : u2 G₁ = (rPlus G₀ - s) * (u2 G₀ / rPlus G₀) := by
    have h0 := mat2_diag_uv w₀ w₁ R₀
    have h1 := mat2_diag_uv w₀ w₁ R₁
    have hur : u2 R₁ = u2 R₀ - η * (u2 G₀ / rPlus G₀) := by simp [R₁, P₀, u2, rotPart, div_eq_mul_inv]; ring
    rw [h1.1, hur, hp1]
    have hcancel : rPlus G₀ * (u2 G₀ / rPlus G₀) = u2 G₀ := mul_div_cancel₀ _ hr₀_pos.ne'
    dsimp only [s]; linarith [h0.1, hcancel]
  have hv1 : v2 G₁ = (rPlus G₀ - s) * (v2 G₀ / rPlus G₀) := by
    have h0 := mat2_diag_uv w₀ w₁ R₀
    have h1 := mat2_diag_uv w₀ w₁ R₁
    have hvr : v2 R₁ = v2 R₀ - η * (v2 G₀ / rPlus G₀) := by simp [R₁, P₀, v2, rotPart, div_eq_mul_inv]; ring
    rw [h1.2, hvr, hq1]
    have hcancel : rPlus G₀ * (v2 G₀ / rPlus G₀) = v2 G₀ := mul_div_cancel₀ _ hr₀_pos.ne'
    dsimp only [s]; linarith [h0.2, hcancel]
  have hr1 : rPlus G₁ = s - rPlus G₀ := by
    have hsq0 : rPlus G₀ ^ 2 = u2 G₀ ^ 2 + v2 G₀ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq1 : u2 G₁ ^ 2 + v2 G₁ ^ 2 = (s - rPlus G₀) ^ 2 := by
      rw [hu1, hv1]; field_simp [hr₀_pos.ne']; nlinarith
    exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)).mpr (by nlinarith)
  have hP1 : P₁ = -P₀ := by
    have hrot1 : rotPart G₁ = ((rPlus G₀ - s) / rPlus G₀) • rotPart G₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotPart, hu1, hv1] <;> ring
    dsimp only [P₁, P₀]; rw [hrot1, hr1, smul_smul]
    have hcoef : (s - rPlus G₀)⁻¹ * ((rPlus G₀ - s) / rPlus G₀) = -(rPlus G₀)⁻¹ := by
      have hne : s - rPlus G₀ ≠ 0 := by linarith
      field_simp [hne, hr₀_pos.ne']; ring
    rw [hcoef, neg_smul]
  refine ⟨hP1, by rw [hP1]; simp [R₁], fun heq => ?_⟩
  have hP0_zero : P₀ = 0 := by
    have : η • P₀ = 0 := by
      ext i j; have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) heq
      simp only [R₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
      linarith
    exact (smul_eq_zero.mp this).resolve_left hη.ne'
  have hunit := (mat2_polar_of_det_pos G₀ (by
    have : G₀ 0 0 * G₀ 1 1 - G₀ 0 1 * G₀ 1 0 = w₀ * w₁ * (R₀ 0 0 * R₀ 1 1 - R₀ 0 1 * R₀ 1 0) := by
      simp [G₀, Matrix.mul_diagonal]; ring
    rw [this]; exact mul_pos (mul_pos hw₀ hw₁) hdet0)).2.1
  change P₀ᵀ * P₀ = 1 at hunit
  rw [hP0_zero, Matrix.transpose_zero, Matrix.zero_mul] at hunit
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hunit
  norm_num at h00

/-- **O51 Theorem 4f (`nonsym_coercive_period3_counterexample`)**:
Sharpness of the symmetry hypothesis `Aᵀ = A` in `asymPolar_no_period3_cycle`!
The rotation matrix `A = R(-π/6) = ![![√3/2, 1/2], ![-1/2, √3/2]]` is **orthogonal** (`Aᵀ A = 1`)
AND **strictly coercive** (`xᵀ A x = (√3/2) ‖x‖₂² > 0` for all `x ≠ 0`), failing only `Aᵀ = A` —
yet it admits an **exact equilateral period-3 cycle** for ALL `η > 0`! -/
theorem nonsym_coercive_period3_counterexample {η : ℝ} (hη : 0 < η) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![Real.sqrt 3 / 2, 1 / 2], ![-1 / 2, Real.sqrt 3 / 2]]
    let x : Fin 3 → (Fin 2 → ℝ) := ![
      ![η / Real.sqrt 3, 0],
      ![-η / (2 * Real.sqrt 3), η / 2],
      ![-η / (2 * Real.sqrt 3), -η / 2]]
    let u : Fin 3 → (Fin 2 → ℝ) := ![
      ![Real.sqrt 3 / 2, -1 / 2],
      ![0, 1],
      ![-Real.sqrt 3 / 2, -1 / 2]]
    let r : Fin 3 → ℝ := fun _ => η / Real.sqrt 3
    Aᵀ ≠ A ∧ Aᵀ * A = 1 ∧
    (∀ v : Fin 2 → ℝ, dotProduct v (A.mulVec v) = (Real.sqrt 3 / 2) * dotProduct v v) ∧
    (∀ t, 0 < r t) ∧ (∀ t, dotProduct (u t) (u t) = 1) ∧
    (∀ t, A.mulVec (x t) = r t • u t) ∧
    (∀ t : Fin 3, x (t + 1) = x t - η • u t) := by
  intro A x u r
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [A] at h01
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hsq3]
  · intro v; simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  · intro _; exact div_pos hη hs3
  · intro t; fin_cases t <;> simp [u, dotProduct, Fin.sum_univ_two] <;> nlinarith [hsq3]
  · intro t; fin_cases t <;> ext i <;> fin_cases i <;>
      simp [A, x, u, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hs3.ne'] <;> nlinarith [hsq3]
  · intro t; fin_cases t <;> ext i <;> fin_cases i <;>
      simp [x, u, Fin.isValue] <;> field_simp [hs3.ne'] <;> nlinarith [hsq3]

/-! ### 5. Concrete Quantitative Witness -/

/-- **O51 Comprehensive Witness (`o51_finite_ns_and_asym_cycles_witness`)**:
1. Sharp catch `6/5 < nsJordan (11/20)` and universal band `(17/25) s ≤ nsJordan^[5] s ≤ 121/100`
   on all of `[0, 1]`;
2. Pure-rational non-commuting anisotropic `2×2` open-set period-2 trap
   (`R₀ = ![![8/15, -2/15], ![8/15, 8/15]]`, `C = diag(4, 1)`, `(a, b) = (1/2, 0)`, so
   `C^{1-(a+b)} = diag(2, 1)`, `η = 1`: `[R₀, C] ≠ 0`, `R₀ ≠ R₀ᵀ`, `det R₀ = 16/45 > 0`,
   `P₁ = -P₀`, `R₂ = R₀`, `R₁ ≠ R₀`);
3. Universal Jordan `NS_k` (`k = 5`) non-commuting spectral cap `121 / (100 * λ)` at
   `λ = 1/2, η = 1` (`121 / 50`);
4. `R(-π/6)` strictly coercive non-symmetric period-3 cycle at `η = 1`. -/
theorem o51_finite_ns_and_asym_cycles_witness :
    ((6 : ℝ) / 5 < nsJordan (11 / 20)) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → (17 / 25 : ℝ) * s ≤ nsJordan^[5] s ∧ nsJordan^[5] s ≤ 121 / 100) ∧
    (let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
     let R₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![8 / 15, -2 / 15], ![8 / 15, 8 / 15]]
     let G₀ := R₀ * Matrix.diagonal ![(4 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0)), (1 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0))]
     let P₀ := (rPlus G₀)⁻¹ • rotPart G₀
     let R₁ := R₀ - (1 : ℝ) • P₀
     let G₁ := R₁ * Matrix.diagonal ![(4 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0)), (1 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0))]
     let P₁ := (rPlus G₁)⁻¹ • rotPart G₁
     R₀ * C ≠ C * R₀ ∧ R₀ᵀ ≠ R₀ ∧
     R₀ 0 0 * R₀ 1 1 - R₀ 0 1 * R₀ 1 0 = 16 / 45 ∧
     P₁ = -P₀ ∧ R₁ - (1 : ℝ) • P₁ = R₀ ∧ R₁ ≠ R₀) ∧
    (let R₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![8 / 15, -2 / 15], ![8 / 15, 8 / 15]]
     SpecLe ((1 - (1 : ℝ) * (1 / 2)) • R₀ -
       (1 : ℝ) • frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) 5 R₀)
       (121 / 50 + (1 / 2) * (1 - 121 / 50))) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x u : Fin 3 → (Fin 2 → ℝ)) (r : Fin 3 → ℝ),
      Aᵀ ≠ A ∧ Aᵀ * A = 1 ∧
      (∀ t, 0 < r t) ∧ (∀ t, dotProduct (u t) (u t) = 1) ∧
      (∀ t, A.mulVec (x t) = r t • u t) ∧
      (∀ t : Fin 3, x (t + 1) = x t - (1 : ℝ) • u t)) := by
  refine ⟨nsJordan_exceeds_six_fifths, fun _ h0 h1 => nsJordan_ratio_and_band h0 h1 5, ?_, ?_, ?_⟩
  · set R₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![8 / 15, -2 / 15], ![8 / 15, 8 / 15]]
    have h4h : (4 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0)) = 2 := by
      rw [show (1 - ((1 / 2 : ℝ) + 0) : ℝ) = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
      norm_num
    have h1h : (1 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0)) = 1 := by simp
    have htrap := asymPolar_mat2_det_pos_open_period2_trap
      (c₀ := 4) (c₁ := 1) (a := 1 / 2) (b := 0) (η := 1)
      (by norm_num) (by norm_num) (by norm_num) R₀
      (by norm_num [R₀])
      (by
        rw [h4h, h1h]
        have hdiag : ![(2 : ℝ), 1] = (![2, 1] : Fin 2 → ℝ) := rfl
        have hval : (R₀ * Matrix.diagonal (![2, 1] : Fin 2 → ℝ)) 0 0 = 16 / 15 ∧
            (R₀ * Matrix.diagonal (![2, 1] : Fin 2 → ℝ)) 0 1 = -2 / 15 ∧
            (R₀ * Matrix.diagonal (![2, 1] : Fin 2 → ℝ)) 1 0 = 16 / 15 ∧
            (R₀ * Matrix.diagonal (![2, 1] : Fin 2 → ℝ)) 1 1 = 8 / 15 := by
          simp [R₀, Matrix.mul_diagonal]; norm_num
        rw [hdiag]; unfold rPlus u2 v2
        rw [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2]
        have hlt : ((16 / 15 + 8 / 15) / 2 : ℝ) ^ 2 + ((16 / 15 - -2 / 15) / 2) ^ 2 < (3 / 2) ^ 2 := by
          norm_num
        calc Real.sqrt (((16 / 15 + 8 / 15) / 2) ^ 2 + ((16 / 15 - -2 / 15) / 2) ^ 2)
            < Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
          _ = 3 / 2 := by norm_num
          _ = 1 * (2 + 1) / 2 := by norm_num)
    refine ⟨?_, ?_, by norm_num [R₀], htrap.1, htrap.2.1, htrap.2.2⟩
    · intro h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
      simp [R₀, Matrix.mul_diagonal, Matrix.diagonal_mul] at h01
    · intro h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
      norm_num [R₀] at h01
  · set R₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![8 / 15, -2 / 15], ![8 / 15, 8 / 15]]
    set X₀ := frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) 5 R₀
    have hR₀_spec : SpecLe R₀ 1 := ⟨by norm_num, fun v => by
      simp only [dotProduct, Matrix.mulVec, R₀, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, one_mul]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]⟩
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t => Nat.rec R₀ (fun _ prev => (1 - (1 : ℝ) * (1 / 2)) • prev - (1 : ℝ) • X₀) t
    have hstep := finiteNS_wd_spec_envelope W (fun _ => X₀)
      (η := 1) (lam := 1 / 2) (s₀ := 1) (β := 121 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hR₀_spec (fun _ => (frobNormNS_jordan_cert 5 R₀).2.2) (fun _ => rfl) 1
    dsimp only [W, X₀] at hstep
    convert hstep using 1
    norm_num
  · have hc := nonsym_coercive_period3_counterexample (η := 1) (by norm_num)
    exact ⟨_, _, _, _, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩

end TheoryLab.NNSubRiemannian.O51FiniteNS
