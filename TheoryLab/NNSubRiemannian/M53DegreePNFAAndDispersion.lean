import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D48WishartConcentrationAndRidgeStability
import TheoryLab.NNSubRiemannian.M36ReLUKinkAndCoerciveNFA

/-!
# M53 (`M-2` | `M05 × M31 × M36 × D48`):
# Exact AGOP Dispersion Decomposition, Degree-`p` `1 : p` Neuron Balance Conservation,
# Width-`m` Quadratic-Net `M₁³ = 2 AGOP` Law, Dynamic `e^{-2λt}` Decay,
# and True `stdGaussMeasure d` Population `M₁^{p+1}` NFA Exponent Theorem

Directly advances `FRAMEWORK.md` **`M-2`** (*Representation-Space / Gram Closure & NFA Beyond
Linear*), complementing `M31` (Leaky-ReLU / `C²` defect bounds) and `M36` (ReLU kink-crossing):

1. **Exact Universal AGOP Mean-Plus-Dispersion Decomposition (All `m, d, N ≥ 1, σ`)**:
   - `nlAGOP_eq_mean_outer_add_cov`: `AGOP = ḡ ḡᵀ + nlGradCov` for ANY width `m`, input dim `d`,
     sample count `N ≥ 1`, activation `σ`, parameters `(a, W)`, and data `X`.
   - `nlGradCov_posSemidef` & `nlGradCov_eq_zero_iff`: `nlGradCov ⪰ 0`, vanishing **iff** all
     sample input gradients `∇_x f(x_α)` agree identically.
   - `nlM1_sq_sub_agop_mean_cov_decomp`: exact decomposition isolating `nlImbalance a W`, mean
     input-gradient mismatch, and gate-dispersion covariance `nlGradCov`.

2. **General Degree-`p` Homogeneous Activation `σ_p(z) = z^p / p!` (`p ≥ 1`)**:
   - `powAct_hasDerivAt` & `powAct_euler`: exact `σ_p' = σ_{p-1}` and `z σ_{p-1}(z) = p σ_p(z)`.
   - `powAct_neuron_balance_wd_hasDerivAt` & `powAct_neuron_balance_exp_decay`: for ALL `m, d, N`,
     ALL `p ≥ 1`, ALL `λ : ℝ`, ALL `X`, and ALL costates `u(t)`, the neuron-wise `1 : p` imbalance
     `degImb p a W j = ‖w_j‖₂² - p a_j²` satisfies **`d/dt degImb_j = -2 λ degImb_j`** and
     **`degImb_j(t) = e^{-2 λ t} degImb_j(0)`** (exact conservation at `λ = 0`, recovering `M36`'s
     `1 : 1` diagonal balance at `p = 1`).

3. **Exact Width-`m` Quadratic-Net (`p = 2`) `AGOP` Law & Dynamic `e^{-2λt}` Decay**:
   - `quad_agop_exact_factorization`: `AGOP = Wᵀ (S_a (W Σ_X Wᵀ) S_a) W` for ALL `m, d, N ≥ 1`.
   - `quad_pos_unit_agop_eq_m1_sq`: fixed `a ≡ 1`, whitened `Σ_X = I_d` ⇒ **`AGOP = M₁²`**
     identically (no balance, no orthogonality required!).
   - `quad_signed_unit_agop_eq_ms_sq`: signed `a_j² = 1`, `Σ_X = I_d` ⇒ **`AGOP = M_S²`**.
   - `quad_balanced_orth_agop_eq_half_m1_cube`: orthogonal rows & `1 : 2` balance on `Σ_X = I_d`
     ⇒ **`AGOP = (1 / 2) • M₁³`** identically (exact exponent **`3`**, NOT `2`!).
   - `quad_orth_dynamic_nfa_decay` & `quad_orth_coercive_nfa_decay`: exact `e^{-2λt}` matrix
     factorization & Frobenius decay `‖2 AGOP(t) - M₁(t)³‖_F ≤ e^{-2λt} ‖W(t)‖_F⁴ max_j |c_j(0)|`
     (with `‖W(t)‖_F⁴ ≤ B⁴` discharged by `M36.regMSE_coercive_weight_bounds`!).
   - Pure-integer `2×2` witnesses separating all three mechanisms:
     * `quad_signed_breaks_unsigned_m1_sq_witness` (`M_S² ≠ M₁²`),
     * `quad_balanced_orth_m1_cube_witness` (`AGOP = (1/2) M₁³ ≠ M₁²`),
     * `quad_balanced_nonorth_breaks_m1_cube_witness` (`162 ≠ 250` and `162 ≠ 50`!),
     * `relu_mixed_gate_dispersion_witness` (`nlGradCov ≠ 0` under `C = 0`).

4. **General Degree-`p` Population Gaussian Law on `M39.stdGaussMeasure d` (`M₁^{p+1}`!)**:
   - `oddDoubleFact` (`0 ↦ 1, 1 ↦ 1, 2 ↦ 3, 3 ↦ 15, ...`) and exact 1D Gaussian even-moment law
     `integral_stdGaussPdf1_mul_pow_even` for ALL `k : ℕ`.
   - `integral_stdGauss_dot_pow_even`: exact `∫ (wᵀ x)^{2k} ∂stdGaussMeasure d = ‖w‖₂^{2k} (2k-1)!!`
     for ALL `d ≥ 1, k : ℕ, w : Fin d → ℝ` via `D48.exists_orth_map_e0_to_unit` and
     `M37.orthEquiv_measurePreserving_stdGauss`.
   - `powAct_popAGOP_eq_m1_pow_succ`: for ALL `d ≥ 1, p ≥ 1`, and ANY `1 : p`-balanced 1-neuron
     `(a, w)`, the true Lebesgue-Bochner population integral satisfies
     **`popAGOP p a w = ((2p - 3)!! / (p · ((p - 1)!)²)) • M₁^{p+1}`**
     (`p = 1`: `M₁²`; `p = 2`: `(1/2) M₁³`; `p = 3`: `(1/4) M₁⁴`; `p = 4`: `(5/48) M₁⁵`!).
   - `m53_degree_p_nfa_witness`: packages all concrete witnesses including `p = 3` cubic `d = 2`!
-/

open scoped BigOperators Matrix
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M31
open TheoryLab.NNSubRiemannian.M36
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.D48WishartRidge

namespace TheoryLab.NNSubRiemannian.M53DegreePNFA

/-! ### 1. Exact Universal AGOP Mean-Plus-Dispersion Decomposition -/

/-- Empirical mean input gradient `ḡ_k = N⁻¹ ∑ α, (∇_x f(x_α))_k`. -/
noncomputable def nlMeanGrad {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (k : Fin d) : ℝ :=
  (N : ℝ)⁻¹ * ∑ α : Fin N, nlInputGrad σ a W X α k

/-- Empirical input-gradient covariance matrix
`Cov_α(∇_x f(x_α)) = N⁻¹ ∑ α, (∇_x f(x_α) - ḡ)(∇_x f(x_α) - ḡ)ᵀ`. -/
noncomputable def nlGradCov {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k₁ k₂ =>
    (N : ℝ)⁻¹ * ∑ α : Fin N,
      (nlInputGrad σ a W X α k₁ - nlMeanGrad σ a W X k₁) *
      (nlInputGrad σ a W X α k₂ - nlMeanGrad σ a W X k₂)

/-- Exact universal bias-variance / mean-plus-dispersion decomposition of `AGOP`:
`nlAGOP = ḡ ḡᵀ + nlGradCov` for ALL `m, d, N ≥ 1`, ANY `σ`, ANY `(a, W, X)`. -/
theorem nlAGOP_eq_mean_outer_add_cov {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    nlAGOP σ a W X =
      Matrix.of (fun k₁ k₂ => nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂) +
      nlGradCov σ a W X := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  ext k₁ k₂
  unfold nlAGOP nlGradCov
  simp only [Matrix.add_apply, Matrix.of_apply]
  have h1 : ∑ α : Fin N, nlInputGrad σ a W X α k₁ = (N : ℝ) * nlMeanGrad σ a W X k₁ := by
    unfold nlMeanGrad; field_simp [hNne]
  have h2 : ∑ α : Fin N, nlInputGrad σ a W X α k₂ = (N : ℝ) * nlMeanGrad σ a W X k₂ := by
    unfold nlMeanGrad; field_simp [hNne]
  have hexp : ∑ α : Fin N,
      (nlInputGrad σ a W X α k₁ - nlMeanGrad σ a W X k₁) *
      (nlInputGrad σ a W X α k₂ - nlMeanGrad σ a W X k₂) =
      ∑ α : Fin N, nlInputGrad σ a W X α k₁ * nlInputGrad σ a W X α k₂ -
      (N : ℝ) * (nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂) := by
    calc ∑ α : Fin N,
          (nlInputGrad σ a W X α k₁ - nlMeanGrad σ a W X k₁) *
          (nlInputGrad σ a W X α k₂ - nlMeanGrad σ a W X k₂)
        = ∑ α : Fin N,
            (nlInputGrad σ a W X α k₁ * nlInputGrad σ a W X α k₂ -
              nlMeanGrad σ a W X k₂ * nlInputGrad σ a W X α k₁ -
              nlMeanGrad σ a W X k₁ * nlInputGrad σ a W X α k₂ +
              nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ α : Fin N, nlInputGrad σ a W X α k₁ * nlInputGrad σ a W X α k₂ -
            nlMeanGrad σ a W X k₂ * ∑ α : Fin N, nlInputGrad σ a W X α k₁ -
            nlMeanGrad σ a W X k₁ * ∑ α : Fin N, nlInputGrad σ a W X α k₂ +
            (N : ℝ) * (nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [h1, h2]; ring
  rw [hexp]; field_simp [hNne]; ring

/-- `nlGradCov` is unconditionally positive semidefinite for ALL `m, d, N, σ, a, W, X`. -/
theorem nlGradCov_posSemidef {m d N : ℕ} (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (v : Fin d → ℝ) :
    0 ≤ ∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * nlGradCov σ a W X k₁ k₂ * v k₂ := by
  have heq : ∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * nlGradCov σ a W X k₁ k₂ * v k₂ =
      (N : ℝ)⁻¹ * ∑ α : Fin N,
        (∑ k : Fin d, v k * (nlInputGrad σ a W X α k - nlMeanGrad σ a W X k)) ^ 2 := by
    unfold nlGradCov
    simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    calc ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            ∑ α : Fin N, v k₁ * ((N : ℝ)⁻¹ *
              ((nlInputGrad σ a W X α k₁ - nlMeanGrad σ a W X k₁) *
               (nlInputGrad σ a W X α k₂ - nlMeanGrad σ a W X k₂))) * v k₂
        = ∑ k₁ : Fin d, ∑ α : Fin N, ∑ k₂ : Fin d,
            (N : ℝ)⁻¹ * ((v k₁ * (nlInputGrad σ a W X α k₁ - nlMeanGrad σ a W X k₁)) *
              (v k₂ * (nlInputGrad σ a W X α k₂ - nlMeanGrad σ a W X k₂))) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k₂ _ => by ring
      _ = ∑ α : Fin N, ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            (N : ℝ)⁻¹ * ((v k₁ * (nlInputGrad σ a W X α k₁ - nlMeanGrad σ a W X k₁)) *
              (v k₂ * (nlInputGrad σ a W X α k₂ - nlMeanGrad σ a W X k₂))) := Finset.sum_comm
      _ = ∑ α : Fin N, (N : ℝ)⁻¹ *
            (∑ k : Fin d, v k * (nlInputGrad σ a W X α k - nlMeanGrad σ a W X k)) ^ 2 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          simp_rw [← Finset.mul_sum]
          rw [sq, Finset.sum_mul]
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact vanishing characterization: `nlGradCov = 0` iff all sample input gradients coincide. -/
theorem nlGradCov_eq_zero_iff {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    nlGradCov σ a W X = 0 ↔
      ∀ (α : Fin N) (k : Fin d), nlInputGrad σ a W X α k = nlMeanGrad σ a W X k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  constructor
  · intro h0 α k
    have hent := congr_fun (congr_fun h0 k) k
    unfold nlGradCov at hent
    simp only [Matrix.of_apply, Matrix.zero_apply, ← sq] at hent
    have hsum0 : ∑ α' : Fin N, (nlInputGrad σ a W X α' k - nlMeanGrad σ a W X k) ^ 2 = 0 :=
      (mul_eq_zero.mp hent).resolve_left (inv_ne_zero hNpos.ne')
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 α
      (Finset.mem_univ α)
    linarith [sq_eq_zero_iff.mp hterm]
  · intro hall
    ext k₁ k₂; unfold nlGradCov; simp [hall]

/-- Exact separation of `M₁² - AGOP` into balance imbalance, mean gradient outer product,
and input-gradient dispersion covariance `nlGradCov`. -/
theorem nlM1_sq_sub_agop_mean_cov_decomp {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    featGram W * featGram W - nlAGOP σ a W X =
      Wᵀ * nlImbalance a W * W +
      (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂) * W -
        Matrix.of (fun k₁ k₂ => nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂)) -
      nlGradCov σ a W X := by
  have hM1 : featGram W * featGram W =
      Wᵀ * nlImbalance a W * W + Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂) * W := by
    unfold featGram nlImbalance
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  rw [hM1, nlAGOP_eq_mean_outer_add_cov hN σ a W X]
  abel

/-! ### 2. General Degree-`p` Homogeneous Activation & Exact `1 : p` Balance Conservation -/

/-- Normalized degree-`p` monomial activation `σ_p(z) = z^p / p!`. -/
noncomputable def powAct (p : ℕ) (z : ℝ) : ℝ :=
  z ^ p / (Nat.factorial p : ℝ)

/-- Exact derivative `σ_p'(z) = σ_{p-1}(z)` for ALL `p ≥ 1` and ALL `z : ℝ`. -/
theorem powAct_hasDerivAt {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    HasDerivAt (powAct p) (powAct (p - 1) z) z := by
  unfold powAct
  have hpow : HasDerivAt (fun x : ℝ => x ^ p) ((p : ℝ) * z ^ (p - 1)) z :=
    hasDerivAt_pow p z
  have h := hpow.div_const (Nat.factorial p : ℝ)
  have hfac : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
    have : p.factorial = p * (p - 1).factorial := by
      cases p with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast this
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hcoef : (p : ℝ) * z ^ (p - 1) / (Nat.factorial p : ℝ) =
      z ^ (p - 1) / (Nat.factorial (p - 1) : ℝ) := by
    rw [hfac]; field_simp [hpne]
  rwa [hcoef] at h

lemma deriv_powAct {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    deriv (powAct p) z = powAct (p - 1) z :=
  (powAct_hasDerivAt hp z).deriv

/-- Exact Euler homogeneity identity `z * σ_{p-1}(z) = p * σ_p(z)` for ALL `p ≥ 1`. -/
theorem powAct_euler {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    z * powAct (p - 1) z = (p : ℝ) * powAct p z := by
  unfold powAct
  have hfac : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
    have : p.factorial = p * (p - 1).factorial := by
      cases p with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast this
  have hp_eq : z * z ^ (p - 1) = z ^ p := by
    cases p with
    | zero => omega
    | succ k => simp [pow_succ']
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hfne : (Nat.factorial (p - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p - 1)
  rw [hfac]; field_simp [hpne, hfne]; linarith [hp_eq]

/-- Neuron-wise `1 : p` homogeneity imbalance `C_j^{(p)} = ‖w_j‖₂² - p a_j²`. -/
def degImb {m d : ℕ} (p : ℕ) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (j : Fin m) : ℝ :=
  (∑ k : Fin d, W j k ^ 2) - (p : ℝ) * (a j) ^ 2

/-- **Exact `1 : p` Balance ODE Under Regularized Gradient Flow (All `m, d, N, p ≥ 1, λ`)**:
Along `ȧ_j = ∑ α, u_α σ_p(z_{jα}) - λ a_j` and `Ẇ_{jk} = a_j ∑ α, u_α σ_{p-1}(z_{jα}) X_{kα} - λ W_{jk}`,
`d/dt (‖w_j‖₂² - p a_j²) = -2 λ (‖w_j‖₂² - p a_j²)` identically! -/
theorem powAct_neuron_balance_wd_hasDerivAt {m d N p : ℕ} (hp : 1 ≤ p)
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : Fin N → ℝ} {t : ℝ}
    (j : Fin m)
    (ha : HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u α * powAct p (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct p) (a t) (W t) X u j k - lam * W t j k) t) :
    HasDerivAt (fun s => degImb p (a s) (W s) j) (-2 * lam * degImb p (a t) (W t) j) t := by
  have hsumW : HasDerivAt (fun s => ∑ k : Fin d, W s j k ^ 2)
      (∑ k : Fin d, 2 * W t j k * (nlHorizW (powAct p) (a t) (W t) X u j k - lam * W t j k)) t := by
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hW k).pow 2
    convert h using 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hpa : HasDerivAt (fun s => (p : ℝ) * (a s j) ^ 2)
      (2 * (p : ℝ) * a t j *
        ((∑ α : Fin N, u α * powAct p (nlPreAct (W t) X j α)) - lam * a t j)) t := by
    convert (ha.pow 2).const_mul (p : ℝ) using 1; ring
  have hsub := hsumW.sub hpa
  have hcross : ∑ k : Fin d, W t j k * nlHorizW (powAct p) (a t) (W t) X u j k =
      (p : ℝ) * a t j * ∑ α : Fin N, u α * powAct p (nlPreAct (W t) X j α) := by
    calc ∑ k : Fin d, W t j k * nlHorizW (powAct p) (a t) (W t) X u j k
        = a t j * ∑ k : Fin d, ∑ α : Fin N,
            u α * powAct (p - 1) (nlPreAct (W t) X j α) * (W t j k * X k α) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by
            unfold nlHorizW; simp only [deriv_powAct hp, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by ring
      _ = a t j * ∑ α : Fin N, ∑ k : Fin d,
            u α * powAct (p - 1) (nlPreAct (W t) X j α) * (W t j k * X k α) := by
          rw [Finset.sum_comm]
      _ = a t j * ∑ α : Fin N,
            u α * (nlPreAct (W t) X j α * powAct (p - 1) (nlPreAct (W t) X j α)) := by
          congr 1; exact Finset.sum_congr rfl fun α _ => by
            rw [← Finset.mul_sum]
            change _ = u α * ((W t * X) j α * _)
            simp only [Matrix.mul_apply]; ring
      _ = (p : ℝ) * a t j * ∑ α : Fin N, u α * powAct p (nlPreAct (W t) X j α) := by
          simp_rw [powAct_euler hp]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
  have halg : (∑ k : Fin d, 2 * W t j k *
        (nlHorizW (powAct p) (a t) (W t) X u j k - lam * W t j k)) -
      2 * (p : ℝ) * a t j *
        ((∑ α : Fin N, u α * powAct p (nlPreAct (W t) X j α)) - lam * a t j) =
      -2 * lam * degImb p (a t) (W t) j := by
    have hsplit : ∑ k : Fin d, 2 * W t j k *
        (nlHorizW (powAct p) (a t) (W t) X u j k - lam * W t j k) =
        2 * ∑ k : Fin d, W t j k * nlHorizW (powAct p) (a t) (W t) X u j k -
        2 * lam * ∑ k : Fin d, W t j k ^ 2 := by
      calc ∑ k : Fin d, 2 * W t j k *
              (nlHorizW (powAct p) (a t) (W t) X u j k - lam * W t j k)
          = ∑ k : Fin d, (2 * (W t j k * nlHorizW (powAct p) (a t) (W t) X u j k) -
              2 * lam * W t j k ^ 2) := Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit, hcross]; unfold degImb; ring
  convert hsub using 1
  exact halg.symm

/-- Exact exponential decay `degImb_j(t) = e^{-2λt} degImb_j(0)` on `[0, T]` (and exact
conservation when `λ = 0`) for ALL `m, d, N, p ≥ 1, λ : ℝ`. -/
theorem powAct_neuron_balance_exp_decay {m d N p : ℕ} (hp : 1 ≤ p)
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (j : Fin m)
    (ha : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u t α * powAct p (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct p) (a t) (W t) X (u t) j k - lam * W t j k) t) :
    ∀ t ∈ Set.Icc 0 T,
      degImb p (a t) (W t) j = Real.exp (-2 * lam * t) * degImb p (a 0) (W 0) j := by
  let g : ℝ → ℝ := fun s => Real.exp (2 * lam * s) * degImb p (a s) (W s) j
  have hg_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt g 0 s := fun s hs => by
    have h1 := powAct_neuron_balance_wd_hasDerivAt hp lam X j (ha s hs) (hW s hs)
    have he : HasDerivAt (fun r : ℝ => Real.exp (2 * lam * r))
        (2 * lam * Real.exp (2 * lam * s)) s := by
      convert (Real.hasDerivAt_exp (2 * lam * s)).comp s
        ((hasDerivAt_id s).const_mul (2 * lam)) using 1; ring
    convert he.mul h1 using 1; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun s hs =>
    (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 T)) := fun s hs => by
    have hm : s ∈ Set.Icc 0 T := by rw [interior_Icc] at hs; exact ⟨hs.1.le, hs.2.le⟩
    exact (hg_deriv s hm).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont hg_diff fun s hs => by
      have hm : s ∈ Set.Icc 0 T := by rw [interior_Icc] at hs; exact ⟨hs.1.le, hs.2.le⟩
      exact le_of_eq (hg_deriv s hm).deriv
  have hmono : MonotoneOn g (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hg_cont hg_diff fun s hs => by
      have hm : s ∈ Set.Icc 0 T := by rw [interior_Icc] at hs; exact ⟨hs.1.le, hs.2.le⟩
      exact le_of_eq (hg_deriv s hm).deriv.symm
  intro t ht
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have heq : g t = g 0 := le_antisymm (hanti h0mem ht ht.1) (hmono h0mem ht ht.1)
  dsimp only [g] at heq
  rw [mul_zero, Real.exp_zero, one_mul] at heq
  calc degImb p (a t) (W t) j
      = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t) * degImb p (a t) (W t) j) := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring,
          Real.exp_zero, one_mul]
    _ = Real.exp (-2 * lam * t) * degImb p (a 0) (W 0) j := by rw [heq]

/-! ### 3. Exact Width-`m` Quadratic-Net (`p = 2`) `AGOP` Law & Dynamic `e^{-2λt}` Decay -/

/-- Exact width-`m` factorization of quadratic-net `AGOP` (`σ₂(z) = z² / 2`) for ALL
`(m, d, N ≥ 1, a, W, X)`:
`AGOP = Wᵀ (diag(a) (W Σ_X Wᵀ) diag(a)) W` where `Σ_X = N⁻¹ X Xᵀ`. -/
theorem quad_agop_exact_factorization {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    let sigX : Matrix (Fin d) (Fin d) ℝ := (N : ℝ)⁻¹ • (X * Xᵀ)
    nlAGOP (powAct 2) a W X =
      Wᵀ * (Matrix.diagonal a * (W * sigX * Wᵀ) * Matrix.diagonal a) * W := by
  intro sigX
  have hgrad : ∀ α : Fin N, ∀ k : Fin d,
      nlInputGrad (powAct 2) a W X α k = (Wᵀ * Matrix.diagonal a * W * X) k α := fun α k => by
    unfold nlInputGrad nlPreAct
    simp only [deriv_powAct (by decide : 1 ≤ 2), show (2 : ℕ) - 1 = 1 by rfl, powAct,
      Nat.factorial_one, Nat.cast_one, pow_one, div_one]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    calc ∑ j : Fin m, a j * (∑ r : Fin d, W j r * X r α) * W j k
        = ∑ r : Fin d, ∑ j : Fin m, W j k * a j * W j r * X r α := by
          trans ∑ j : Fin m, ∑ r : Fin d, W j k * a j * W j r * X r α
          · exact Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ => by ring
          · exact Finset.sum_comm
      _ = ∑ r : Fin d, (∑ j : Fin m, (∑ j' : Fin m, W j' k * (if j' = j then a j' else 0)) * W j r) *
            X r α := Finset.sum_congr rfl fun r _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ j)).elim
  ext k₁ k₂
  unfold nlAGOP
  simp only [Matrix.of_apply, hgrad]
  have hmat : Wᵀ * (Matrix.diagonal a * (W * sigX * Wᵀ) * Matrix.diagonal a) * W =
      (N : ℝ)⁻¹ • ((Wᵀ * Matrix.diagonal a * W * X) * (Wᵀ * Matrix.diagonal a * W * X)ᵀ) := by
    dsimp only [sigX]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

/-- For fixed positive unit readout `a ≡ 1` and whitened data `Σ_X = I_d`, a quadratic net
satisfies **`AGOP = M₁²` identically** for ALL `(m, d, W)` (no balance or orthogonality needed!). -/
theorem quad_pos_unit_agop_eq_m1_sq {m d N : ℕ}
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1) :
    nlAGOP (powAct 2) (fun _ => 1) W X = featGram W * featGram W := by
  rw [quad_agop_exact_factorization, hwhite]
  simp [Matrix.diagonal_one, featGram, Matrix.mul_assoc]

/-- For signed unit readout `a_j² = 1` and whitened data `Σ_X = I_d`, a quadratic net satisfies
**`AGOP = M_S²`**, where `M_S = Wᵀ diag(a) W` (replacing unsigned `M₁ = Wᵀ W`). -/
theorem quad_signed_unit_agop_eq_ms_sq {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1) :
    let MS : Matrix (Fin d) (Fin d) ℝ := Wᵀ * Matrix.diagonal a * W
    nlAGOP (powAct 2) a W X = MS * MS := by
  intro MS
  rw [quad_agop_exact_factorization, hwhite]
  dsimp only [MS]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- **Exact Quadratic-Net `M₁³ = 2 AGOP` Theorem**:
For ALL `m, d, N`, ANY whitened data `Σ_X = I_d`, ANY orthogonal-row `W`
(`∀ j₁ ≠ j₂, (W Wᵀ)_{j₁ j₂} = 0`), and ANY `1 : 2`-balanced `(a, W)` (`‖w_j‖₂² = 2 a_j²`):
**`AGOP = (1 / 2) • M₁³` identically!** (The balanced NFA exponent jumps from `2` to **`3`**.) -/
theorem quad_balanced_orth_agop_eq_half_m1_cube {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W * Wᵀ) j₁ j₂ = 0)
    (hbal : ∀ j : Fin m, degImb 2 a W j = 0) :
    nlAGOP (powAct 2) a W X = (1 / 2 : ℝ) • (featGram W * featGram W * featGram W) := by
  rw [quad_agop_exact_factorization, hwhite, Matrix.mul_one]
  have hdiagG : W * Wᵀ = Matrix.diagonal (fun j : Fin m => ∑ k : Fin d, W j k ^ 2) := by
    ext j₁ j₂
    by_cases h : j₁ = j₂
    · subst h; simp [Matrix.mul_apply, sq]
    · simp [Matrix.diagonal_apply_ne _ h, horth j₁ j₂ h]
  have hinner : Matrix.diagonal a * (W * Wᵀ) * Matrix.diagonal a =
      (1 / 2 : ℝ) • ((W * Wᵀ) * (W * Wᵀ)) := by
    rw [hdiagG, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext j₁ j₂
    by_cases h : j₁ = j₂
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have hb := hbal j₁; unfold degImb at hb; push_cast at hb; nlinarith [hb]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hinner, Matrix.mul_smul, Matrix.smul_mul]
  unfold featGram; simp only [Matrix.mul_assoc]

/-- **Exact Dynamic `e^{-2λt}` Convergence of `2 AGOP(t) - M₁(t)³` (Arbitrary Unbalanced Init)**:
Along any orthogonal-row regularized gradient flow for the quadratic net on whitened data `Σ_X = I_d`:
1. `2 • AGOP(t) - M₁(t)³ = -e^{-2λt} • W(t)ᵀ diag(c_j(0) ‖w_j(t)‖₂²) W(t)` identically;
2. `‖2 AGOP(t) - M₁(t)³‖_F ≤ e^{-2λt} ‖W(t)‖_F⁴ (max_j |c_j(0)|)`. -/
theorem quad_orth_dynamic_nfa_decay {m d N : ℕ}
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u t α * powAct 2 (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct 2) (a t) (W t) X (u t) j k - lam * W t j k) t)
    (horth : ∀ t ∈ Set.Icc 0 T, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W t * (W t)ᵀ) j₁ j₂ = 0)
    {C0 : ℝ} (hC0 : ∀ j : Fin m, |degImb 2 (a 0) (W 0) j| ≤ C0) :
    ∀ t ∈ Set.Icc 0 T,
      (2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t) =
      (-Real.exp (-2 * lam * t)) •
        ((W t)ᵀ * Matrix.diagonal (fun j : Fin m =>
          degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) * W t) ∧
      frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t)) ≤
      Real.exp (-2 * lam * t) * frobNorm (W t) ^ 4 * C0 := by
  intro t ht
  have hdec : ∀ j : Fin m, degImb 2 (a t) (W t) j =
      Real.exp (-2 * lam * t) * degImb 2 (a 0) (W 0) j := fun j =>
    powAct_neuron_balance_exp_decay (by decide : 1 ≤ 2) lam X hT j
      (fun s hs => ha s hs j) (fun s hs k => hW s hs j k) t ht
  have hdiagG : W t * (W t)ᵀ =
      Matrix.diagonal (fun j : Fin m => ∑ k : Fin d, W t j k ^ 2) := by
    ext j₁ j₂
    by_cases h : j₁ = j₂
    · subst h; simp [Matrix.mul_apply, sq]
    · simp [Matrix.diagonal_apply_ne _ h, horth t ht j₁ j₂ h]
  have hmat_eq : (2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
      featGram (W t) * featGram (W t) * featGram (W t) =
      (-Real.exp (-2 * lam * t)) •
        ((W t)ᵀ * Matrix.diagonal (fun j : Fin m =>
          degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) * W t) := by
    rw [quad_agop_exact_factorization, hwhite, Matrix.mul_one]
    have hM3 : featGram (W t) * featGram (W t) * featGram (W t) =
        (W t)ᵀ * ((W t * (W t)ᵀ) * (W t * (W t)ᵀ)) * W t := by
      unfold featGram; simp only [Matrix.mul_assoc]
    rw [hM3]
    rw [show (2 : ℝ) • ((W t)ᵀ * (Matrix.diagonal (a t) * (W t * (W t)ᵀ) * Matrix.diagonal (a t)) * W t) =
        (W t)ᵀ * ((2 : ℝ) • (Matrix.diagonal (a t) * (W t * (W t)ᵀ) * Matrix.diagonal (a t))) * W t by
          simp [Matrix.mul_smul, Matrix.smul_mul]]
    have hsub : (W t)ᵀ * ((2 : ℝ) • (Matrix.diagonal (a t) * (W t * (W t)ᵀ) * Matrix.diagonal (a t))) * W t -
        (W t)ᵀ * ((W t * (W t)ᵀ) * (W t * (W t)ᵀ)) * W t =
        (W t)ᵀ * ((2 : ℝ) • (Matrix.diagonal (a t) * (W t * (W t)ᵀ) * Matrix.diagonal (a t)) -
          (W t * (W t)ᵀ) * (W t * (W t)ᵀ)) * W t := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    have hmid : (2 : ℝ) • (Matrix.diagonal (a t) * (W t * (W t)ᵀ) * Matrix.diagonal (a t)) -
        (W t * (W t)ᵀ) * (W t * (W t)ᵀ) =
        (-Real.exp (-2 * lam * t)) • Matrix.diagonal (fun j : Fin m =>
          degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) := by
      rw [hdiagG, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext j₁ j₂
      by_cases h : j₁ = j₂
      · subst h
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
        have hd := hdec j₁
        have h2a : 2 * a t j₁ ^ 2 - ∑ k : Fin d, W t j₁ k ^ 2 =
            -Real.exp (-2 * lam * t) * degImb 2 (a 0) (W 0) j₁ := by
          unfold degImb at hd ⊢; push_cast at hd ⊢; linarith
        calc 2 * ((a t j₁ * ∑ k : Fin d, W t j₁ k ^ 2) * a t j₁) -
              (∑ k : Fin d, W t j₁ k ^ 2) * ∑ k : Fin d, W t j₁ k ^ 2
            = (2 * a t j₁ ^ 2 - ∑ k : Fin d, W t j₁ k ^ 2) * ∑ k : Fin d, W t j₁ k ^ 2 := by ring
          _ = (-Real.exp (-2 * lam * t) * degImb 2 (a 0) (W 0) j₁) * ∑ k : Fin d, W t j₁ k ^ 2 := by
              rw [h2a]
          _ = -Real.exp (-2 * lam * t) * (degImb 2 (a 0) (W 0) j₁ * ∑ k : Fin d, W t j₁ k ^ 2) := by
              ring
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨hmat_eq, ?_⟩
  rw [hmat_eq]
  have hsmul_norm : ∀ (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ), frobNorm (c • A) = |c| * frobNorm A := by
    intro c A
    have hsq : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
      rw [frobNorm_sq_eq_sum, mul_pow, sq_abs, frobNorm_sq_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          simp [Matrix.smul_apply, smul_eq_mul]; ring
    have := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _),
      Real.sqrt_sq (mul_nonneg (abs_nonneg c) (frobNorm_nonneg _))] at this
  rw [hsmul_norm, abs_neg, abs_of_pos (Real.exp_pos _)]
  by_cases hm : m = 0
  · subst hm
    have hW0 : frobNorm (W t) = 0 := by
      have : frobNorm (W t) ^ 2 = 0 := by rw [frobNorm_sq_eq_sum]; simp
      exact sq_eq_zero_iff.mp this
    have hD0 : frobNorm ((W t)ᵀ * Matrix.diagonal (fun j : Fin 0 =>
        degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) * W t) = 0 := by
      have : frobNorm ((W t)ᵀ * Matrix.diagonal (fun j : Fin 0 =>
          degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) * W t) ^ 2 = 0 := by
        rw [frobNorm_sq_eq_sum]; simp [Matrix.mul_apply]
      exact sq_eq_zero_iff.mp this
    rw [hD0, hW0]; norm_num
  · have hC0_nn : 0 ≤ C0 := (abs_nonneg _).trans (hC0 ⟨0, Nat.pos_of_ne_zero hm⟩)
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j : Fin m =>
      degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2)
    have hD_le : frobNorm D ≤ C0 * frobNorm (W t) ^ 2 := by
      have hsq : frobNorm D ^ 2 ≤ (C0 * frobNorm (W t) ^ 2) ^ 2 := by
        rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum]
        have hdiag_sum : ∑ i : Fin m, ∑ j : Fin m, D i j ^ 2 =
            ∑ j : Fin m, (degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_eq_single j]
            · simp [D]
            · intro j' _ hne; simp [D, Matrix.diagonal_apply_ne _ (Ne.symm hne)]
            · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hdiag_sum]
        have h1 : ∑ j : Fin m, (degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) ^ 2 ≤
            C0 ^ 2 * ∑ j : Fin m, (∑ k : Fin d, W t j k ^ 2) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          have habs := hC0 j
          have hsq_c : degImb 2 (a 0) (W 0) j ^ 2 ≤ C0 ^ 2 := by
            rw [← sq_abs (degImb 2 (a 0) (W 0) j)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          nlinarith [sq_nonneg (∑ k : Fin d, W t j k ^ 2)]
        have h2 : ∑ j : Fin m, (∑ k : Fin d, W t j k ^ 2) ^ 2 ≤
            (∑ j : Fin m, ∑ k : Fin d, W t j k ^ 2) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C0))
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (frobNorm_nonneg _),
        Real.sqrt_sq (mul_nonneg hC0_nn (sq_nonneg _))] at hsr
    have hmul := frobNorm_wt_mul_mul_le (W t) D
    calc Real.exp (-2 * lam * t) * frobNorm ((W t)ᵀ * D * W t)
        ≤ Real.exp (-2 * lam * t) * (frobNorm (W t) ^ 2 * frobNorm D) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * lam * t) * (frobNorm (W t) ^ 2 * (C0 * frobNorm (W t) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hD_le (sq_nonneg _)) (Real.exp_pos _).le
      _ = Real.exp (-2 * lam * t) * frobNorm (W t) ^ 4 * C0 := by ring

/-- Discharged coercive version of `quad_orth_dynamic_nfa_decay`: substitutes
`M36.regMSE_coercive_weight_bounds` (`‖W(t)‖_F² ≤ 2 L_λ(0) / λ`) to eliminate `‖W(t)‖_F`! -/
theorem quad_orth_coercive_nfa_decay {m d N : ℕ}
    {lam E₀ : ℝ} (hlam : 0 < lam) (X : Matrix (Fin d) (Fin N) ℝ)
    (y : Fin N → ℝ) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ t ∈ Set.Icc 0 T, regMSE (powAct 2) lam X y (a t) (W t) ≤ E₀)
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, (y α - nlEval (powAct 2) (a t) (W t) X α) *
          powAct 2 (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct 2) (a t) (W t) X
        (fun α => y α - nlEval (powAct 2) (a t) (W t) X α) j k - lam * W t j k) t)
    (horth : ∀ t ∈ Set.Icc 0 T, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W t * (W t)ᵀ) j₁ j₂ = 0)
    {C0 : ℝ} (hC0_nn : 0 ≤ C0) (hC0 : ∀ j : Fin m, |degImb 2 (a 0) (W 0) j| ≤ C0) :
    ∀ t ∈ Set.Icc 0 T,
      frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t)) ≤
      Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0 := by
  intro t ht
  have hd := (quad_orth_dynamic_nfa_decay lam X hwhite hT ha hW horth hC0 t ht).2
  have hb := (regMSE_coercive_weight_bounds (powAct 2) hlam X y (a t) (W t) (hE t ht)).2.1
  have hW4 : frobNorm (W t) ^ 4 ≤ (2 * E₀ / lam) ^ 2 := by
    calc frobNorm (W t) ^ 4 = (frobNorm (W t) ^ 2) ^ 2 := by ring
      _ ≤ (2 * E₀ / lam) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hb 2
  calc frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
          featGram (W t) * featGram (W t) * featGram (W t))
      ≤ Real.exp (-2 * lam * t) * frobNorm (W t) ^ 4 * C0 := hd
    _ ≤ Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hW4 (Real.exp_pos _).le) hC0_nn

/-! ### 4. General Degree-`p` Population Gaussian Law on `M39.stdGaussMeasure d` -/

/-- Odd double factorial `oddDoubleFact k = (2k - 1)!!`: `0 ↦ 1, 1 ↦ 1, 2 ↦ 3, 3 ↦ 15, ...`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDoubleFact k

private lemma integrable_pow_mul_stdGaussPdf1 (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * stdGaussPdf1 x) volume := by
  let C : ℝ := 2 * (n.factorial : ℝ) * (4 : ℝ) ^ n * (Real.sqrt (2 * Real.pi))⁻¹
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  refine hdom.mono' ((measurable_id.pow_const n).mul stdGaussPdf1_measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (stdGaussPdf1_pos x)]
  have hpow_exp : (x ^ 2 / 4) ^ n / (n.factorial : ℝ) ≤ Real.exp (x ^ 2 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) (n + 1)
    have hsingle : (x ^ 2 / 4) ^ n / (n.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (x ^ 2 / 4) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (x ^ 2 / 4) ^ i / (i.factorial : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hsingle.trans hsum
  have hbound : |x| ^ n ≤ 2 * (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4) := by
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hterm : x ^ (2 * n) ≤ (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4) := by
      have h1 : (x ^ 2) ^ n / (4 : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
        rw [← div_pow]; rw [div_le_iff₀ hfac] at hpow_exp; linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)] at h1
      rw [pow_mul]; linarith
    have habs_le : |x| ^ n ≤ 1 + x ^ (2 * n) := by
      by_cases hx : |x| ≤ 1
      · have hnn : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
        linarith [pow_le_one₀ (abs_nonneg x) hx (n := n)]
      · push_neg at hx
        have : |x| ^ n ≤ |x| ^ (2 * n) := pow_le_pow_right₀ hx.le (by omega)
        rw [pow_mul, sq_abs, ← pow_mul] at this; linarith
    have hbig : (1 : ℝ) ≤ (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4) := by
      have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have h2 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ Real.exp (x ^ 2 / 4) := Real.one_le_exp (by positivity)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    linarith
  unfold stdGaussPdf1
  have hexp_eq : Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| ^ n * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      ≤ (2 * (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = C * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) := by dsimp only [C]; ring
    _ = C * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by rw [hexp_eq]

/-- Exact 1D standard Gaussian even moment `∫ x^{2k} stdGaussPdf1(x) dx = (2k - 1)!!`
for ALL `k : ℕ`. -/
theorem integral_stdGaussPdf1_mul_pow_even (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * stdGaussPdf1 x = (oddDoubleFact k : ℝ) := by
  induction k with
  | zero => simp [oddDoubleFact, integral_stdGaussPdf1]
  | succ m ih =>
    let F : ℝ → ℝ := fun x => -(x ^ (2 * m + 1) * stdGaussPdf1 x)
    let f : ℝ → ℝ := fun x => (x ^ (2 * m + 2) - (2 * m + 1 : ℝ) * x ^ (2 * m)) * stdGaussPdf1 x
    have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := fun x => by
      have hp : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1)) ((2 * m + 1 : ℝ) * x ^ (2 * m)) x := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          hasDerivAt_pow (2 * m + 1) x
      have hg : HasDerivAt stdGaussPdf1 (-x * stdGaussPdf1 x) x := by
        unfold stdGaussPdf1
        have he : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
        convert (Real.hasDerivAt_exp (-x ^ 2 / 2) |>.comp x he).const_mul
          (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring
      convert (hp.mul hg).neg using 1
      dsimp only [f]; ring
    have hf_int : Integrable f volume := by
      have h1 := integrable_pow_mul_stdGaussPdf1 (2 * m + 2)
      have h2 := (integrable_pow_mul_stdGaussPdf1 (2 * m)).const_mul (2 * m + 1 : ℝ)
      exact (h1.sub h2).congr (ae_of_all _ fun x => by dsimp only [f, Pi.sub_apply]; ring)
    have htend_top : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (2 * m + 1) * Real.exp (-((1 / 2 : ℝ) * x))) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * m + 1)
        have hs := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
        have hsc : Tendsto (fun x : ℝ => (2 : ℝ) ^ (2 * m + 1) *
            (((1 / 2 : ℝ) * x) ^ (2 * m + 1) * Real.exp (-((1 / 2 : ℝ) * x)))) atTop (𝓝 0) := by
          simpa using hs.const_mul ((2 : ℝ) ^ (2 * m + 1))
        refine hsc.congr fun x => ?_
        rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2 * x) = x by ring]
      refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
        (by simpa using h1.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
      dsimp only [F, stdGaussPdf1]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _),
        abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
        abs_of_pos (Real.exp_pos _)]
      have he_le : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-((1 / 2 : ℝ) * x)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hle := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he_le (pow_nonneg (by linarith : 0 ≤ x) (2 * m + 1)))
        (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
      rw [show x ^ (2 * m + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ (2 * m + 1) * Real.exp (-x ^ 2 / 2)) by ring]
      exact hle.trans_eq (by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
        simp only [one_div]; ring)
    have htend_bot : Tendsto F atBot (𝓝 0) := by
      have hodd : ∀ x : ℝ, F (-x) = -F x := fun x => by
        dsimp only [F, stdGaussPdf1]
        have hpow : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ x
        rw [hpow, neg_sq]; ring
      have : Tendsto (fun x : ℝ => -F (-x)) atBot (𝓝 0) := by
        simpa using (htend_top.comp tendsto_neg_atBot_atTop).neg
      exact this.congr fun x => by linarith [hodd x]
    have hzero : ∫ x : ℝ, f x = 0 := by
      have h := integral_of_hasDerivAt_of_tendsto hderiv hf_int htend_bot htend_top
      simpa using h
    have hsplit : ∫ x : ℝ, f x =
        (∫ x : ℝ, x ^ (2 * m + 2) * stdGaussPdf1 x) -
        (2 * m + 1 : ℝ) * ∫ x : ℝ, x ^ (2 * m) * stdGaussPdf1 x := by
      have h1 := integrable_pow_mul_stdGaussPdf1 (2 * m + 2)
      have h2 := (integrable_pow_mul_stdGaussPdf1 (2 * m)).const_mul (2 * m + 1 : ℝ)
      calc ∫ x : ℝ, f x
          = ∫ x : ℝ, (x ^ (2 * m + 2) * stdGaussPdf1 x -
              (2 * m + 1 : ℝ) * (x ^ (2 * m) * stdGaussPdf1 x)) :=
            congr_arg _ (funext fun x => by dsimp only [f]; ring)
        _ = (∫ x : ℝ, x ^ (2 * m + 2) * stdGaussPdf1 x) -
              ∫ x : ℝ, (2 * m + 1 : ℝ) * (x ^ (2 * m) * stdGaussPdf1 x) := integral_sub h1 h2
        _ = _ := by rw [integral_const_mul]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    rw [hsplit, ih] at hzero
    simp only [oddDoubleFact, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith [hzero]

private lemma pi_prod_integral_m53 {k : ℕ} (f : Fin k → ℝ → ℝ) (hf : ∀ i, Integrable (f i) volume) :
    Integrable (fun z : Fin k → ℝ => ∏ i : Fin k, f i (z i)) volume ∧
    ∫ z : Fin k → ℝ, ∏ i : Fin k, f i (z i) = ∏ i : Fin k, ∫ x : ℝ, f i x := by
  induction k with
  | zero =>
    have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    exact ⟨by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1,
      by simp [integral_const, Measure.real, hv]⟩
  | succ k ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hrest := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
        (volume.prod volume) := (hf 0).mul_prod hrest.1
    have hrew : (fun z : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f i (z i)) =
        (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) := by
      funext z; simp [Fin.prod_univ_succ, Fin.tail]
    refine ⟨?_, ?_⟩
    · rw [hrew]; exact hmp.integrable_comp_of_integrable hprod_int
    · rw [hrew]
      exact (hmp.integral_comp (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
        (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))).trans
        (by
          rw [Measure.volume_eq_prod,
            MeasureTheory.integral_prod_mul (f 0) (fun y : Fin k → ℝ => ∏ i : Fin k, f i.succ (y i)),
            hrest.2, Fin.prod_univ_succ])

/-- Exact coordinate even moment `∫ (z 0)^{2k} ∂stdGaussMeasure d = (2k - 1)!!` (`1 ≤ d`). -/
private lemma integral_stdGauss_coord0_pow_even {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∫ z : Fin d → ℝ, (z ⟨0, hd⟩) ^ (2 * k) ∂stdGaussMeasure d = (oddDoubleFact k : ℝ) := by
  let i0 : Fin d := ⟨0, hd⟩
  have heq : ∫ z : Fin d → ℝ, (z i0) ^ (2 * k) ∂stdGaussMeasure d =
      ∫ z : Fin d → ℝ, (z i0) ^ (2 * k) * stdGaussDensity d z := by
    unfold stdGaussMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (stdGaussDensity_measurable d).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine congr_arg _ (funext fun z => ?_)
    rw [ENNReal.toReal_ofReal (stdGaussDensity_pos d z).le, smul_eq_mul, mul_comm]
  rw [heq]
  let f : Fin d → ℝ → ℝ := fun i x =>
    if i = i0 then x ^ (2 * k) * stdGaussPdf1 x else stdGaussPdf1 x
  have hf_int : ∀ i : Fin d, Integrable (f i) volume := fun i => by
    dsimp only [f]; split_ifs
    · exact integrable_pow_mul_stdGaussPdf1 (2 * k)
    · exact integrable_stdGaussPdf1
  have hprod : (fun z : Fin d → ℝ => (z i0) ^ (2 * k) * stdGaussDensity d z) =
      fun z => ∏ i : Fin d, f i (z i) := by
    funext z; unfold stdGaussDensity
    calc (z i0) ^ (2 * k) * ∏ i : Fin d, stdGaussPdf1 (z i)
        = (∏ i : Fin d, if i = i0 then (z i) ^ (2 * k) else 1) *
            ∏ i : Fin d, stdGaussPdf1 (z i) := by
          congr 1; simp [Finset.prod_ite_eq']
      _ = ∏ i : Fin d, f i (z i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by dsimp only [f]; split_ifs <;> ring
  rw [hprod, (pi_prod_integral_m53 f hf_int).2]
  have hval : ∀ i : Fin d, ∫ x : ℝ, f i x = if i = i0 then (oddDoubleFact k : ℝ) else 1 := fun i => by
    dsimp only [f]; split_ifs
    · exact integral_stdGaussPdf1_mul_pow_even k
    · exact integral_stdGaussPdf1
  simp_rw [hval]; simp [Finset.prod_ite_eq']

/-- **Exact `d`-Dimensional Gaussian Projection Even Moment**:
For ALL `d ≥ 1`, ALL `k : ℕ`, and ALL `w : Fin d → ℝ`:
`∫ x, (dotVec w x)^{2k} ∂stdGaussMeasure d = ‖w‖₂^{2k} · (2k - 1)!!`. -/
theorem integral_stdGauss_dot_pow_even {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (w : Fin d → ℝ) :
    ∫ x : Fin d → ℝ, (dotVec w x) ^ (2 * k) ∂stdGaussMeasure d =
      (sqNormVec w) ^ k * (oddDoubleFact k : ℝ) := by
  by_cases hw : w = 0
  · subst hw
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, oddDoubleFact, Nat.cast_one]
      have h1 : ∫ _ : Fin d → ℝ, (1 : ℝ) ∂stdGaussMeasure d = 1 := by
        rw [integral_const, Measure.real]
        have hvol : stdGaussMeasure d Set.univ = 1 := by
          unfold stdGaussMeasure
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          rw [← ofReal_integral_eq_lintegral_ofReal
            (by simpa [stdGaussDensity] using
              (pi_prod_integral_m53 (k := d) (fun _ => stdGaussPdf1)
                (fun _ => integrable_stdGaussPdf1)).1)
            (ae_of_all _ fun z => (stdGaussDensity_pos d z).le)]
          have hI : ∫ z : Fin d → ℝ, stdGaussDensity d z = 1 := by
            unfold stdGaussDensity
            rw [(pi_prod_integral_m53 (k := d) (fun _ => stdGaussPdf1)
              (fun _ => integrable_stdGaussPdf1)).2]
            simp [integral_stdGaussPdf1]
          rw [hI, ENNReal.ofReal_one]
        simp [hvol]
      exact h1
    | succ m =>
      have hd0 : ∀ x : Fin d → ℝ, dotVec (0 : Fin d → ℝ) x = 0 := fun x => by
        unfold dotVec; simp
      simp [hd0, show sqNormVec (0 : Fin d → ℝ) = 0 by unfold sqNormVec; simp]
  · set r : ℝ := Real.sqrt (sqNormVec w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sqNormVec_pos_of_ne_zero hw)
    let u : Fin d → ℝ := fun i => r⁻¹ * w i
    have hu_norm : sqNormVec u = 1 := by
      unfold sqNormVec u
      rw [show ∑ i : Fin d, (r⁻¹ * w i) ^ 2 = (r ^ 2)⁻¹ * ∑ i : Fin d, w i ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      rw [Real.sq_sqrt (sqNormVec_nonneg w)]
      exact inv_mul_cancel₀ (sqNormVec_pos_of_ne_zero hw).ne'
    obtain ⟨Q, hQtQ, hQQt, hQe0⟩ := exists_orth_map_e0_to_unit hd hu_norm
    let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun z => Q.mulVec z
        invFun := fun y => Qᵀ.mulVec y
        map_add' := fun x y => Matrix.mulVec_add Q x y
        map_smul' := fun c x => Matrix.mulVec_smul Q c x
        left_inv := fun z => by simp [Matrix.mulVec_mulVec, hQtQ]
        right_inv := fun y => by simp [Matrix.mulVec_mulVec, hQQt] }
    have hdotQ : ∀ x y : Fin d → ℝ, dotProduct (Q.mulVec x) (Q.mulVec y) = dotProduct x y := by
      intro x y
      have hvec : Matrix.vecMul (Q.mulVec x) Q = Qᵀ.mulVec (Q.mulVec x) := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
    have hsq_dot : ∀ y : Fin d → ℝ, sqNormVec y = dotProduct y y := fun y => by
      simp [sqNormVec, dotProduct, sq]
    have hT_norm : ∀ z : Fin d → ℝ, sqNormVec (T z) = sqNormVec z := fun z => by
      rw [hsq_dot, hsq_dot]; exact hdotQ z z
    have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
    have hdot_eq : ∀ z : Fin d → ℝ, dotVec u (T z) = z ⟨0, hd⟩ := fun z => by
      change dotProduct u (Q.mulVec z) = z ⟨0, hd⟩
      rw [← hQe0, hdotQ]
      simp [dotProduct, Pi.single_apply]
    have hscale : ∀ x : Fin d → ℝ, (dotVec w x) ^ (2 * k) =
        (sqNormVec w) ^ k * (dotVec u x) ^ (2 * k) := fun x => by
      have hw_eq : dotVec w x = r * dotVec u x := by
        unfold dotVec u; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by field_simp [hr_pos.ne']
      rw [hw_eq, mul_pow, pow_mul, Real.sq_sqrt (sqNormVec_nonneg w)]
    simp_rw [hscale, integral_const_mul]
    congr 1
    have hemb := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have hcomp := hmp.integral_comp hemb (fun x : Fin d → ℝ => (dotVec u x) ^ (2 * k))
    rw [← hcomp]
    simp_rw [hdot_eq]
    exact integral_stdGauss_coord0_pow_even hd k

/-- Rank-1 matrix `w wᵀ`. -/
def rank1Mat {d : ℕ} (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k₁ k₂ => w k₁ * w k₂

private lemma rank1Mat_pow {d : ℕ} (w : Fin d → ℝ) :
    ∀ n : ℕ, 1 ≤ n → (rank1Mat w) ^ n = (sqNormVec w) ^ (n - 1) • rank1Mat w := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, ih (by omega), Matrix.smul_mul]
      have hmul : rank1Mat w * rank1Mat w = sqNormVec w • rank1Mat w := by
        ext k₁ k₂; unfold rank1Mat sqNormVec
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hmul, smul_smul, show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, pow_succ]

/-- True Lebesgue-Bochner population AGOP of a 1-neuron degree-`p` network
`f(x) = a · (wᵀ x)^p / p!` under `x ~ stdGaussMeasure d`. -/
noncomputable def powActPopAGOP {d : ℕ} (p : ℕ) (a : ℝ) (w : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k₁ k₂ =>
    ∫ x : Fin d → ℝ,
      (a * powAct (p - 1) (dotVec w x) * w k₁) * (a * powAct (p - 1) (dotVec w x) * w k₂)
      ∂stdGaussMeasure d

/-- **General Degree-`p` Population Gaussian `M₁^{p+1}` NFA Exponent Theorem**:
For ALL `d ≥ 1`, ALL `p ≥ 1`, and ANY `1 : p`-balanced 1-neuron network `(a, w)`
(`sqNormVec w = p a²`), with `M₁ = w wᵀ`:
**`popAGOP_p(a, w) = ((2p - 3)!! / (p · ((p - 1)!)²)) • M₁^{p+1}`!**
(Recovers `p = 1 → M₁²`, `p = 2 → (1/2) M₁³`, `p = 3 → (1/4) M₁⁴`, `p = 4 → (5/48) M₁⁵`!) -/
theorem powAct_popAGOP_eq_m1_pow_succ {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (a : ℝ) (w : Fin d → ℝ) (hbal : sqNormVec w = (p : ℝ) * a ^ 2) :
    powActPopAGOP p a w =
      ((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((rank1Mat w) ^ (p + 1)) := by
  ext k₁ k₂
  rw [rank1Mat_pow w (p + 1) (by omega), show p + 1 - 1 = p by omega]
  unfold powActPopAGOP rank1Mat powAct
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hrew : (fun x : Fin d → ℝ =>
      (a * (dotVec w x ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) * w k₁) *
      (a * (dotVec w x ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) * w k₂)) =
      fun x => (a ^ 2 / (Nat.factorial (p - 1) : ℝ) ^ 2 * (w k₁ * w k₂)) *
        (dotVec w x) ^ (2 * (p - 1)) := by
    funext x
    rw [show (dotVec w x) ^ (2 * (p - 1)) = ((dotVec w x) ^ (p - 1)) ^ 2 by rw [← pow_mul, mul_comm]]
    ring
  rw [hrew, integral_const_mul, integral_stdGauss_dot_pow_even hd (p - 1) w]
  have hwp : (sqNormVec w) ^ p = (p : ℝ) * a ^ 2 * (sqNormVec w) ^ (p - 1) := by
    rw [← hbal]; cases p with | zero => omega | succ k => simp [pow_succ']
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hfne : (Nat.factorial (p - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p - 1)
  rw [hwp]; field_simp [hpne, hfne]

/-! ### 5. Pure-Integer `2×2` Separation Witnesses & Cubic `p = 3` Witness -/

/-- Pure-integer `2×2` whitened data matrix `X = ![![1, -1], ![1, 1]]` (`(1/2) X Xᵀ = I₂`). -/
def whitenedX2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![1, 1]]

lemma whitenedX2_cov : ((2 : ℕ) : ℝ)⁻¹ • (whitenedX2 * whitenedX2ᵀ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [whitenedX2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Master `M53` Witness Suite**:
1. **Signed vs. Unsigned (`M_S² ≠ M₁²`)**: `W = ![![1,0],[1,1]], a = ![1,-1]` gives
   `AGOP = ![![1,1],[1,2]] ≠ ![![5,3],[3,2]] = M₁²`.
2. **Orthogonal 1:2-Balanced Quadratic (`AGOP = (1/2) M₁³ ≠ M₁²`)**: `W = ![![1,1],[2,-2]], a = ![1,2]`
   gives `AGOP = ![![130,-126],[-126,130]] = (1/2) M₁³ ≠ ![![34,-30],[-30,34]] = M₁²`.
3. **Non-Orthogonal 1:2-Balanced Quadratic (Both `M₁²` and `(1/2) M₁³` Fail)**:
   `W = ![![1,1],[2,2]], a = ![1,2]` gives `AGOP 0 0 = 162`, `(1/2) M₁³ 0 0 = 250`, `M₁² 0 0 = 50`.
4. **Mixed-Gate ReLU Dispersion (`nlGradCov ≠ 0` under exact `C = 0`)**:
   `W = ![![1,0],[0,1]], a = ![1,1], X = ![![1,-1],[1,1]]` gives `nlGradCov 0 0 = 1/4 > 0`.
5. **Degree-`3` Cubic Population Gaussian Law (`AGOP = (1/4) M₁⁴ ≠ M₁²`)**:
   `d = 2, w = ![√3, 0], a = 1` (`1 : 3`-balanced) gives `popAGOP 3 1 w 0 0 = 81/4 ≠ 9 = M₁² 0 0`! -/
theorem m53_degree_p_nfa_witness :
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
     let a : Fin 2 → ℝ := ![1, -1]
     nlAGOP (powAct 2) a W whitenedX2 = ![![1, 1], ![1, 2]] ∧
     featGram W * featGram W = ![![5, 3], ![3, 2]] ∧
     nlAGOP (powAct 2) a W whitenedX2 ≠ featGram W * featGram W) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, -2]]
     let a : Fin 2 → ℝ := ![1, 2]
     nlAGOP (powAct 2) a W whitenedX2 = (1 / 2 : ℝ) • (featGram W * featGram W * featGram W) ∧
     nlAGOP (powAct 2) a W whitenedX2 0 0 = 130 ∧
     (featGram W * featGram W) 0 0 = 34) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, 2]]
     let a : Fin 2 → ℝ := ![1, 2]
     (∀ j : Fin 2, degImb 2 a W j = 0) ∧
     nlAGOP (powAct 2) a W whitenedX2 0 0 = 162 ∧
     ((1 / 2 : ℝ) • (featGram W * featGram W * featGram W)) 0 0 = 250 ∧
     (featGram W * featGram W) 0 0 = 50) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := 1
     let a : Fin 2 → ℝ := ![1, 1]
     0 < nlGradCov relu a W whitenedX2 0 0) ∧
    (let w : Fin 2 → ℝ := ![Real.sqrt 3, 0]
     powActPopAGOP 3 1 w = (1 / 4 : ℝ) • ((rank1Mat w) ^ 4) ∧
     powActPopAGOP 3 1 w 0 0 = 81 / 4 ∧
     ((rank1Mat w) ^ 2) 0 0 = 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
    let a : Fin 2 → ℝ := ![1, -1]
    have h1 := quad_signed_unit_agop_eq_ms_sq a W whitenedX2 whitenedX2_cov
    have hms : (Wᵀ * Matrix.diagonal a * W) * (Wᵀ * Matrix.diagonal a * W) =
        ![![1, 1], ![1, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, a, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]; norm_num
    have hm1 : featGram W * featGram W = ![![5, 3], ![3, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, featGram, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine ⟨h1.trans hms, hm1, ?_⟩
    intro heq; rw [h1.trans hms, hm1] at heq
    have := congr_fun (congr_fun heq 0) 0; norm_num at this
  · dsimp only
    let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, -2]]
    let a : Fin 2 → ℝ := ![1, 2]
    have hbal : ∀ j : Fin 2, degImb 2 a W j = 0 := fun j => by
      fin_cases j <;> simp [a, W, degImb, Fin.sum_univ_two] <;> norm_num
    have horth : ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → (W * Wᵀ) j₁ j₂ = 0 := fun j₁ j₂ h => by
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl h
      · simp [W, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [W, Matrix.mul_apply, Fin.sum_univ_two]
      · exact absurd rfl h
    have hcube := quad_balanced_orth_agop_eq_half_m1_cube a W whitenedX2 whitenedX2_cov horth hbal
    refine ⟨hcube, ?_, ?_⟩
    · rw [hcube]; simp [W, featGram, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [featGram, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · dsimp only
    let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, 2]]
    let a : Fin 2 → ℝ := ![1, 2]
    have hbal : ∀ j : Fin 2, degImb 2 a W j = 0 := fun j => by
      fin_cases j <;> simp [a, W, degImb, Fin.sum_univ_two] <;> norm_num
    refine ⟨hbal, ?_, ?_, ?_⟩
    · rw [quad_agop_exact_factorization, whitenedX2_cov, Matrix.mul_one]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]; norm_num
    · simp [featGram, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [featGram, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · dsimp only
    have hd1 : deriv relu (1 : ℝ) = 1 := (hasDerivAt_relu_pos one_pos).deriv
    have hdm1 : deriv relu (-1 : ℝ) = 0 := (hasDerivAt_relu_neg (by norm_num)).deriv
    have hg0 : nlInputGrad relu ![1, 1] 1 whitenedX2 0 0 = 1 := by
      unfold nlInputGrad nlPreAct
      simp [Fin.sum_univ_two, whitenedX2, hd1]
    have hg1 : nlInputGrad relu ![1, 1] 1 whitenedX2 1 0 = 0 := by
      unfold nlInputGrad nlPreAct
      simp [Fin.sum_univ_two, whitenedX2, hdm1]
    have hm : nlMeanGrad relu ![1, 1] 1 whitenedX2 0 = 1 / 2 := by
      unfold nlMeanGrad; simp [Fin.sum_univ_two, hg0, hg1]
    unfold nlGradCov; simp [Fin.sum_univ_two, hg0, hg1, hm]; norm_num
  · dsimp only
    let w : Fin 2 → ℝ := ![Real.sqrt 3, 0]
    have hsq : sqNormVec w = 3 := by
      simp [sqNormVec, w, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hbal : sqNormVec w = (3 : ℝ) * (1 : ℝ) ^ 2 := by rw [hsq]; norm_num
    have hpop := powAct_popAGOP_eq_m1_pow_succ (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) 1 w hbal
    have hc : (oddDoubleFact (3 - 1) : ℝ) / (((3 : ℕ) : ℝ) * (Nat.factorial (3 - 1) : ℝ) ^ 2) =
        1 / 4 := by
      norm_num [oddDoubleFact, Nat.factorial]
    rw [hc] at hpop
    refine ⟨hpop, ?_, ?_⟩
    · have hp4 : powActPopAGOP 3 1 w 0 0 = 81 / 4 := by
        rw [hpop, rank1Mat_pow w 4 (by omega), show (4 : ℕ) - 1 = 3 by rfl, hsq]
        simp [rank1Mat, w]; norm_num
      exact hp4
    · have hr2 : ((rank1Mat w) ^ 2) 0 0 = 9 := by
        rw [rank1Mat_pow w 2 (by omega), show (2 : ℕ) - 1 = 1 by rfl, hsq]
        simp [rank1Mat, w]; norm_num
      exact hr2

end TheoryLab.NNSubRiemannian.M53DegreePNFA
