import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M05NonlinearRepClosure
import TheoryLab.NNSubRiemannian.E08MuonGeometry

/-!
# M31 (`M-2` | `M05 × E08`):
# Dynamic Nonlinear NFA / AGOP Closure Control, Mixed Active+Dead ReLU Extinction & Nullspace Alignment

Advances `FRAMEWORK.md` **`M-2`** (*"exact linear closure & nonlinear `σ''` obstruction; open:
controlling/eliminating closure residual"*), directly reusing `M05` (`featGram`, `nlPreAct`,
`nlInputGrad`, `nlAGOP`, `nlDerivCorr`, `nlImbalance`, `nlHorizW`, `nonlinear_nfa_agop_master_identity`)
and `E08` (`frobNorm`, `frobNorm_sq`):

1. **Reusable Frobenius Submultiplicativity & Hadamard Error API**:
   - `frobNorm_mul_le`, `frobNorm_add_le`, `frobNorm_wt_mul_mul_le`, `nfa_hadamard_frob_le`.
2. **Exact Continuous-Time Exponential Decay under Weight Decay (`λ`)**:
   - `exp_decay_of_hasDerivAt`: reusable 1D exact ODE lemma `f' = -c f ⇒ f(t) = e^{-ct} f(0)`.
   - `p_homog_wd_balance_exp_decay`: for ANY `m, d, N`, ANY `p`-homogeneous differentiable `σ`
     (`z σ'(z) = p σ(z)`), and ANY time-varying costate `u(t)`,
     `‖w_j(t)‖² - p a_j(t)² = e^{-2 λ t} (‖w_j(0)‖² - p a_j(0)²)`.
   - `active_cone_full_imbalance_wd_decay`: on active cones (`σ' = 1, σ = id`), the FULL matrix
     imbalance decays as `C(t) = e^{-2 λ t} C(0)`.
   - `dead_neuron_wd_extinction`: dead neurons (`σ' = 0, σ = 0`) decay as `e^{-λ t}`.
3. **Exact Mixed Active + Dead ReLU NFA Closure Theorem (`mixed_active_dead_nfa_exact` & `mixed_active_dead_nfa_exp_decay`)**:
   - Disjoint row split `W(t) = W_A(t) + e^{-λ t} W_D0` yields zero cross terms in `M₁(t)`, proving
     the exact matrix identity
     `M₁(t)² - AGOP(t) = e^{-2 λ t} (W_A(t)ᵀ C_A(0) W_A(t) + G_A(t) G_D0 + G_D0 G_A(t) + e^{-2 λ t} G_D0²)`
     and uniform `O(e^{-2 λ t})` Frobenius decay under bounded active weights `‖W_A(t)‖_F ≤ B`!
4. **Quantitative Leaky-ReLU & `C²` Smooth NFA Defect Bounds**:
   - `leaky_relu_nfa_frob_bound`: for `σ' ∈ [γ, 1]`,
     `‖M₁² - AGOP‖_F ≤ ‖W‖_F² (‖C‖_F + (1 - γ²) ‖a‖₂²)`.
   - `smooth_nfa_agop_frob_bound`: for `σ'(0) = 1, |σ'| ≤ L₁, |σ''| ≤ L₂, |z_{jα}| ≤ Z_max`,
     `‖M₁² - AGOP‖_F ≤ ‖W‖_F² (‖C‖_F + 2 L₁ L₂ Z_max ‖a‖₂²)`.
5. **Universal Nonlinear Nullspace Extinction (`nonlinear_gram_nullspace_wd_decay`)**:
   - For ANY width `m`, ANY `d, N`, ANY differentiable `σ`, and ANY `v ⊥ span{x_α}`,
     `vᵀ M₁(t) v = e^{-2 λ t} vᵀ M₁(0) v` — isotropic WD automatically kills spurious directions!
6. **Concrete Quantitative Witness (`m31_nfa_closure_control_witness`)**.
-/

open scoped Matrix BigOperators
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.M31

/-! ### 1. Reusable Frobenius API & Exact Exponential-Decay Lemma -/

lemma frobNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobNorm_sq, frobInner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobInner_le_mul_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobInner A B ≤ frobNorm A * frobNorm B := by
  have hcs : frobInner A B ^ 2 ≤ frobInner A A * frobInner B B := by
    rw [frobInner_eq_sum A B, frobInner_eq_sum A A, frobInner_eq_sum B B]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    simpa only [sq] using h
  have hsr := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul (frobInner_self_nonneg A)] at hsr
  exact le_trans (le_abs_self _) (by rwa [Real.sqrt_sq_eq_abs] at hsr)

lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq_eq_sum, add_sq, frobNorm_sq_eq_sum A, frobNorm_sq_eq_sum B]
    have hexp : ∑ i : m, ∑ j : n, (A + B) i j ^ 2 =
        (∑ i : m, ∑ j : n, A i j ^ 2) + 2 * frobInner A B +
          (∑ i : m, ∑ j : n, B i j ^ 2) := by
      rw [frobInner_eq_sum, Fintype.sum_prod_type]
      simp only [Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    linarith [frobInner_le_mul_frobNorm A B]
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _),
    Real.sqrt_sq (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))] at hsr

lemma frobNorm_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobNorm (A * B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum A, frobNorm_sq_eq_sum B]
    have hpt : ∀ (i : m) (j : n),
        (A * B) i j ^ 2 ≤ (∑ r : k, A i r ^ 2) * (∑ r : k, B r j ^ 2) := fun i j => by
      simp only [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset k)
        (fun r => A i r) (fun r => B r j)
    calc ∑ i : m, ∑ j : n, (A * B) i j ^ 2
        ≤ ∑ i : m, ∑ j : n, (∑ r : k, A i r ^ 2) * (∑ r : k, B r j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (∑ i : m, ∑ r : k, A i r ^ 2) * (∑ j : n, ∑ r : k, B r j ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i : m, ∑ r : k, A i r ^ 2) * (∑ r : k, ∑ j : n, B r j ^ 2) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j r => B r j ^ 2)]
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _),
    Real.sqrt_sq (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))] at hsr

lemma frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [frobInner_eq_sum, frobInner_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma frobNorm_wt_mul_mul_le {m d : Type*} [Fintype m] [Fintype d]
    (W : Matrix m d ℝ) (D : Matrix m m ℝ) :
    frobNorm (Wᵀ * D * W) ≤ frobNorm W ^ 2 * frobNorm D := by
  calc frobNorm (Wᵀ * D * W)
      ≤ frobNorm (Wᵀ * D) * frobNorm W := frobNorm_mul_le _ _
    _ ≤ (frobNorm Wᵀ * frobNorm D) * frobNorm W :=
        mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
    _ = frobNorm W ^ 2 * frobNorm D := by rw [frobNorm_transpose]; ring

/-- Universal Hadamard-defect Frobenius bound: for ANY matrix `E` with `|E_{j₁ j₂}| ≤ ε` (`ε ≥ 0`),
`‖Wᵀ ((a aᵀ) ⊙ E) W‖_F ≤ ε * (∑_j a_j²) * ‖W‖_F²`! -/
theorem nfa_hadamard_frob_le {m d : ℕ} (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (E : Matrix (Fin m) (Fin m) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ j₁ j₂, |E j₁ j₂| ≤ ε) :
    frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) ≤
      ε * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2 := by
  let S : Fin d → ℝ := fun k => ∑ j : Fin m, |a j * W j k|
  have hS_sq_sum : ∑ k : Fin d, S k ^ 2 ≤ (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    calc ∑ k : Fin d, S k ^ 2
        ≤ ∑ k : Fin d, (∑ j : Fin m, a j ^ 2) * (∑ j : Fin m, W j k ^ 2) :=
          Finset.sum_le_sum fun k _ => by
            dsimp [S]
            have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
              (fun j => |a j|) (fun j => |W j k|)
            simpa only [abs_mul, sq_abs] using h
      _ = (∑ j : Fin m, a j ^ 2) * ∑ k : Fin d, ∑ j : Fin m, W j k ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (∑ j : Fin m, a j ^ 2) * ∑ j : Fin m, ∑ k : Fin d, W j k ^ 2 := by
          rw [Finset.sum_comm]
  have hentry : ∀ k₁ k₂ : Fin d,
      |(Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) k₁ k₂| ≤
        ε * S k₁ * S k₂ := by
    intro k₁ k₂
    have hexp : (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) k₁ k₂ =
        ∑ j₂ : Fin m, ∑ j₁ : Fin m, (a j₁ * W j₁ k₁) * E j₁ j₂ * (a j₂ * W j₂ k₂) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => by ring
    rw [hexp]
    calc |∑ j₂ : Fin m, ∑ j₁ : Fin m, (a j₁ * W j₁ k₁) * E j₁ j₂ * (a j₂ * W j₂ k₂)|
        ≤ ∑ j₂ : Fin m, |∑ j₁ : Fin m, (a j₁ * W j₁ k₁) * E j₁ j₂ * (a j₂ * W j₂ k₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j₂ : Fin m, ∑ j₁ : Fin m, |(a j₁ * W j₁ k₁) * E j₁ j₂ * (a j₂ * W j₂ k₂)| :=
          Finset.sum_le_sum fun j₂ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j₂ : Fin m, ∑ j₁ : Fin m, ε * |a j₁ * W j₁ k₁| * |a j₂ * W j₂ k₂| :=
          Finset.sum_le_sum fun j₂ _ => Finset.sum_le_sum fun j₁ _ => by
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul_of_nonneg_left (hE j₁ j₂) (abs_nonneg (a j₁ * W j₁ k₁))
            have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (a j₂ * W j₂ k₂))
            linarith
      _ = ε * S k₁ * S k₂ := by
          dsimp [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hsq : frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) ^ 2 ≤
      (ε * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2) ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    calc ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) k₁ k₂ ^ 2
        ≤ ∑ k₁ : Fin d, ∑ k₂ : Fin d, (ε * S k₁ * S k₂) ^ 2 :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => by
            have h := pow_le_pow_left₀ (abs_nonneg _) (hentry k₁ k₂) 2
            rwa [sq_abs] at h
      _ = ε ^ 2 * (∑ k : Fin d, S k ^ 2) ^ 2 := by
          calc ∑ k₁ : Fin d, ∑ k₂ : Fin d, (ε * S k₁ * S k₂) ^ 2
              = ∑ k₁ : Fin d, ∑ k₂ : Fin d, ε ^ 2 * (S k₁ ^ 2 * S k₂ ^ 2) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ k₁ : Fin d, ε ^ 2 * (S k₁ ^ 2 * ∑ k₂ : Fin d, S k₂ ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum]
            _ = ε ^ 2 * ∑ k₁ : Fin d, S k₁ ^ 2 * ∑ k₂ : Fin d, S k₂ ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ = ε ^ 2 * (∑ k : Fin d, S k ^ 2) ^ 2 := by rw [← Finset.sum_mul, ← sq]
      _ ≤ ε ^ 2 * ((∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS_sq_sum 2) (sq_nonneg ε)
      _ = (ε * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2) ^ 2 := by ring
  have hsr := Real.sqrt_le_sqrt hsq
  have hrhs_nn : 0 ≤ ε * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2 :=
    mul_nonneg (mul_nonneg hε (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
  rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq hrhs_nn] at hsr

/-- Reusable exact ODE decay helper: `f' = -c f` on `[0, ∞)` implies `f(t) = e^{-c t} f(0)`. -/
lemma exp_decay_of_hasDerivAt {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (-c * f t) t) :
    ∀ t : ℝ, 0 ≤ t → f t = Real.exp (-c * t) * f 0 := by
  let g : ℝ → ℝ := fun s => Real.exp (c * s) * f s
  have hgd : ∀ t : ℝ, 0 ≤ t → HasDerivAt g 0 t := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t :=
      ((hasDerivAt_id t).const_mul c).exp.congr_deriv (by dsimp only [id_eq]; ring)
    exact (he.mul (hf t ht)).congr_deriv (by ring)
  intro t ht
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hgd s (interior_subset hs)).deriv])
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hgd s (interior_subset hs)).deriv])
  have hgeq : g t = g 0 := le_antisymm (hanti Set.left_mem_Ici ht ht) (hmono Set.left_mem_Ici ht ht)
  dsimp [g] at hgeq
  rw [mul_zero, Real.exp_zero, one_mul] at hgeq
  have hinv := congrArg (fun x => Real.exp (-c * t) * x) hgeq
  simp only at hinv
  rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul] at hinv
  exact hinv

/-! ### 2. `p`-Homogeneous Balance Decay, Active-Cone Decay & Dead-Neuron Extinction -/

/-- **M31 Theorem 1 (`p`-Homogeneous Weight-Decay Balance Exponential Decay)**:
For ANY `m, d, N`, ANY `p, lam : ℝ`, ANY time-varying costate `u : ℝ → Fin N → ℝ`, and ANY
`p`-homogeneous activation (`z * σ'(z) = p * σ(z)` — ReLU `p=1`, LeakyReLU `p=1`, quadratic `p=2`),
coupled gradient flow + isotropic weight decay drives every neuron's imbalance exponentially:
`‖w_j(t)‖² - p a_j(t)² = e^{-2 λ t} (‖w_j(0)‖² - p a_j(0)²)`. -/
theorem p_homog_wd_balance_exp_decay {m d N : ℕ} (σ : ℝ → ℝ) (p lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hhom : ∀ z : ℝ, z * deriv σ z = p * σ z)
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (j : Fin m) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, W t j k ^ 2) - p * a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, W 0 j k ^ 2) - p * a 0 j ^ 2) := by
  refine exp_decay_of_hasDerivAt fun t ht => ?_
  have hw_sq : HasDerivAt (fun s => ∑ k : Fin d, W s j k ^ 2)
      (∑ k : Fin d, 2 * W t j k * (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((hW t ht j k).pow 2).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
  have ha_sq : HasDerivAt (fun s => p * a s j ^ 2)
      (2 * p * a t j * (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α))) t :=
    (((ha t ht j).pow 2).const_mul p).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  refine (hw_sq.sub ha_sq).congr_deriv ?_
  have hcross : ∑ k : Fin d, W t j k * nlHorizW σ (a t) (W t) X (u t) j k =
      p * a t j * ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α) := by
    simp only [nlHorizW]
    calc ∑ k : Fin d, W t j k * (a t j * ∑ α : Fin N, u t α * deriv σ (nlPreAct (W t) X j α) * X k α)
        = ∑ k : Fin d, ∑ α : Fin N,
            a t j * (u t α * (W t j k * X k α * deriv σ (nlPreAct (W t) X j α))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α : Fin N, ∑ k : Fin d,
            a t j * (u t α * (W t j k * X k α * deriv σ (nlPreAct (W t) X j α))) := Finset.sum_comm
      _ = ∑ α : Fin N, a t j * (u t α * (nlPreAct (W t) X j α * deriv σ (nlPreAct (W t) X j α))) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
      _ = p * a t j * ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by rw [hhom]; ring
  have hsplit : ∑ k : Fin d, 2 * W t j k * (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) =
      -(2 * lam) * (∑ k : Fin d, W t j k ^ 2) +
        2 * ∑ k : Fin d, W t j k * nlHorizW σ (a t) (W t) X (u t) j k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, hcross]; ring

/-- **M31 Theorem 2a (Full-Matrix Active-Cone Imbalance Decay)**:
On any pair of neurons `(j₁, j₂)` that remain active across all data (`σ'(z) = 1 ∧ σ(z) = z`),
the FULL imbalance matrix entry `C_{j₁ j₂}(t) = (W Wᵀ - a aᵀ)_{j₁ j₂}` decays as `e^{-2 λ t}`! -/
theorem active_cone_imbalance_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j₁ j₂ : Fin m}
    (hact₁ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₁ α) = 1 ∧
      σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α)
    (hact₂ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₂ α) = 1 ∧
      σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α) :
    ∀ t : ℝ, 0 ≤ t →
      nlImbalance (a t) (W t) j₁ j₂ =
        Real.exp (-(2 * lam) * t) * nlImbalance (a 0) (W 0) j₁ j₂ := by
  refine exp_decay_of_hasDerivAt fun t ht => ?_
  have hWW : HasDerivAt (fun s => ∑ k : Fin d, W s j₁ k * W s j₂ k)
      (∑ k : Fin d, ((-lam * W t j₁ k + nlHorizW σ (a t) (W t) X (u t) j₁ k) * W t j₂ k +
        W t j₁ k * (-lam * W t j₂ k + nlHorizW σ (a t) (W t) X (u t) j₂ k))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW t ht j₁ k).mul (hW t ht j₂ k)
  have haa : HasDerivAt (fun s => a s j₁ * a s j₂)
      ((-lam * a t j₁ + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j₁ α)) * a t j₂ +
        a t j₁ * (-lam * a t j₂ + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j₂ α))) t :=
    (ha t ht j₁).mul (ha t ht j₂)
  have hfun : ((fun s => ∑ k : Fin d, W s j₁ k * W s j₂ k) - fun s => a s j₁ * a s j₂) =
      fun s => nlImbalance (a s) (W s) j₁ j₂ := by
    ext s; simp [nlImbalance, Matrix.mul_apply, Matrix.transpose_apply]
  have hd := hWW.sub haa
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have h1 : ∑ k : Fin d, nlHorizW σ (a t) (W t) X (u t) j₁ k * W t j₂ k =
      a t j₁ * ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j₂ α) := by
    simp only [nlHorizW]
    calc ∑ k : Fin d, (a t j₁ * ∑ α : Fin N, u t α * deriv σ (nlPreAct (W t) X j₁ α) * X k α) * W t j₂ k
        = ∑ k : Fin d, ∑ α : Fin N, a t j₁ * (u t α * (W t j₂ k * X k α)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by rw [(hact₁ t ht α).1]; ring
      _ = ∑ α : Fin N, ∑ k : Fin d, a t j₁ * (u t α * (W t j₂ k * X k α)) := Finset.sum_comm
      _ = a t j₁ * ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j₂ α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by
            rw [← Finset.mul_sum, ← Finset.mul_sum, (hact₂ t ht α).2]; rfl
  have h2 : ∑ k : Fin d, W t j₁ k * nlHorizW σ (a t) (W t) X (u t) j₂ k =
      a t j₂ * ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j₁ α) := by
    simp only [nlHorizW]
    calc ∑ k : Fin d, W t j₁ k * (a t j₂ * ∑ α : Fin N, u t α * deriv σ (nlPreAct (W t) X j₂ α) * X k α)
        = ∑ k : Fin d, ∑ α : Fin N, a t j₂ * (u t α * (W t j₁ k * X k α)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by rw [(hact₂ t ht α).1]; ring
      _ = ∑ α : Fin N, ∑ k : Fin d, a t j₂ * (u t α * (W t j₁ k * X k α)) := Finset.sum_comm
      _ = a t j₂ * ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j₁ α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by
            rw [← Finset.mul_sum, ← Finset.mul_sum, (hact₁ t ht α).2]; rfl
  have hsplit : ∑ k : Fin d, ((-lam * W t j₁ k + nlHorizW σ (a t) (W t) X (u t) j₁ k) * W t j₂ k +
        W t j₁ k * (-lam * W t j₂ k + nlHorizW σ (a t) (W t) X (u t) j₂ k)) =
      -(2 * lam) * (∑ k : Fin d, W t j₁ k * W t j₂ k) +
        (∑ k : Fin d, nlHorizW σ (a t) (W t) X (u t) j₁ k * W t j₂ k) +
        (∑ k : Fin d, W t j₁ k * nlHorizW σ (a t) (W t) X (u t) j₂ k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, h1, h2]
  simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  ring

/-- **M31 Theorem 2b (Dead-Neuron Exponential Extinction)**:
Any neuron `j` remaining dead on all data (`σ = 0 ∧ σ' = 0`, e.g. negative ReLU orthant) decays
purely under weight decay: `a_j(t) = e^{-λ t} a_j(0)` and `W_{j k}(t) = e^{-λ t} W_{j k}(0)`. -/
theorem dead_neuron_wd_extinction {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j : Fin m}
    (hdead : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j α) = 0 ∧
      σ (nlPreAct (W t) X j α) = 0) :
    ∀ t : ℝ, 0 ≤ t →
      a t j = Real.exp (-lam * t) * a 0 j ∧
      ∀ k : Fin d, W t j k = Real.exp (-lam * t) * W 0 j k := by
  have ha_dec : ∀ t, 0 ≤ t → a t j = Real.exp (-lam * t) * a 0 j :=
    exp_decay_of_hasDerivAt fun t ht => (ha t ht j).congr_deriv (by
      simp [fun α => (hdead t ht α).2])
  have hW_dec : ∀ k, ∀ t, 0 ≤ t → W t j k = Real.exp (-lam * t) * W 0 j k := fun k =>
    exp_decay_of_hasDerivAt fun t ht => (hW t ht j k).congr_deriv (by
      simp [nlHorizW, fun α => (hdead t ht α).1])
  exact fun t ht => ⟨ha_dec t ht, fun k => hW_dec k t ht⟩

/-! ### 3. Exact Mixed Active + Dead ReLU NFA Closure Decay (`O(e^{-2 λ t})`) -/

/-- **M31 Theorem 3 (Exact Mixed Active + Dead ReLU NFA / AGOP Closure Identity & Decay)**:
Even when some neurons are active (`σ' = 1, σ = id`) and others are dead (`σ' = 0, σ = 0`),
disjoint row splitting `W(t) = W_A(t) + e^{-λ t} W_D0` yields zero `W_Aᵀ W_D0` cross terms and
**exact `e^{-2 λ t}` factorization** of the ENTIRE `M₁(t)² - AGOP(t)` matrix (and uniform
`O(e^{-2 λ t})` Frobenius decay whenever `‖W_A(t)‖_F ≤ B` and `lam ≥ 0`)! -/
theorem mixed_active_dead_nfa_exp_decay {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (X : Matrix (Fin d) (Fin N) ℝ) (isActive : Fin m → Bool)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (hact : ∀ j, isActive j = true → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 1 ∧ σ (nlPreAct (W t) X j α) = nlPreAct (W t) X j α)
    (hdead : ∀ j, isActive j = false → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 0 ∧ σ (nlPreAct (W t) X j α) = 0)
    (hbound : ∀ t, 0 ≤ t →
      frobNorm (Matrix.of fun j k => if isActive j then W t j k else 0) ≤ B) :
    let W_A : ℝ → Matrix (Fin m) (Fin d) ℝ :=
      fun t => Matrix.of fun j k => if isActive j then W t j k else 0
    let W_D0 : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => if isActive j then 0 else W 0 j k
    let C_A0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j₁ j₂ => if isActive j₁ && isActive j₂ then nlImbalance (a 0) (W 0) j₁ j₂ else 0
    let G_D0 : Matrix (Fin d) (Fin d) ℝ := featGram W_D0
    (∀ t, 0 ≤ t →
      featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X =
        Real.exp (-(2 * lam) * t) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * t) • (G_D0 * G_D0))) ∧
    (∀ t, 0 ≤ t →
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X) ≤
        Real.exp (-(2 * lam) * t) *
          (B ^ 2 * frobNorm C_A0 + 2 * B ^ 2 * frobNorm G_D0 + frobNorm G_D0 ^ 2)) := by
  intro W_A W_D0 C_A0 G_D0
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM1 : ∀ t, 0 ≤ t → featGram (W t) = featGram (W_A t) + Real.exp (-(2 * lam) * t) • G_D0 := by
    intro t ht; ext k₁ k₂
    simp only [featGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, W_A, W_D0, G_D0, Matrix.of_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : isActive j
    · have hd := (dead_neuron_wd_extinction σ lam X ha hW (hdead j h) t ht).2
      rw [hd k₁, hd k₂]; simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      have he : Real.exp (-lam * t) * Real.exp (-lam * t) = Real.exp (-(2 * lam) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← he]; ring
    · simp
  have hexact : ∀ t, 0 ≤ t →
      featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X =
        Real.exp (-(2 * lam) * t) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * t) • (G_D0 * G_D0)) := by
    intro t ht
    have hAGOP : nlAGOP σ (a t) (W t) X =
        featGram (W_A t) * featGram (W_A t) -
          Real.exp (-(2 * lam) * t) • ((W_A t)ᵀ * C_A0 * W_A t) := by
      rw [show nlAGOP σ (a t) (W t) X =
          featGram (W_A t) * featGram (W_A t) -
            (featGram (W_A t) * featGram (W_A t) - nlAGOP σ (a t) (W t) X) by abel]
      congr 1
      ext k₁ k₂
      have hterm_eq : ∀ α k, nlInputGrad σ (a t) (W t) X α k =
          ∑ j : Fin m, a t j * (if isActive j then W t j k else 0) := fun α k => by
        unfold nlInputGrad; refine Finset.sum_congr rfl fun j _ => ?_
        cases h : isActive j
        · simp [(hdead j h t ht α).1]
        · simp [(hact j h t ht α).1]
      have hAG : nlAGOP σ (a t) (W t) X k₁ k₂ =
          ((W_A t)ᵀ * Matrix.of (fun j₁ j₂ => a t j₁ * a t j₂) * W_A t) k₁ k₂ := by
        simp only [nlAGOP, hterm_eq, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, W_A]
        have hsum_const : ∑ _α : Fin N,
            (∑ j₁ : Fin m, a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
            (∑ j₂ : Fin m, a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0)) =
            (N : ℝ) * ((∑ j₁ : Fin m, a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
              (∑ j₂ : Fin m, a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0))) := by
          simp
        rw [hsum_const, inv_mul_cancel_left₀ hN0]
        calc (∑ j₁ : Fin m, a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
              (∑ j₂ : Fin m, a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0))
            = ∑ j₁ : Fin m, ∑ j₂ : Fin m,
                (a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
                (a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0)) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ j₂ : Fin m, ∑ j₁ : Fin m,
                (a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
                (a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0)) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by ring
      have hGG : (featGram (W_A t) * featGram (W_A t)) k₁ k₂ =
          ((W_A t)ᵀ * (W_A t * (W_A t)ᵀ) * W_A t) k₁ k₂ := by
        simp only [featGram, Matrix.mul_assoc]
      rw [Matrix.sub_apply, hGG, hAG, Matrix.smul_apply, smul_eq_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, W_A, C_A0]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
      cases h₁ : isActive j₁ <;> cases h₂ : isActive j₂
      · simp
      · simp
      · simp
      · have hdec := active_cone_imbalance_wd_decay σ lam X ha hW
          (hact j₁ h₁) (hact j₂ h₂) t ht
        simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Bool.true_and, ↓reduceIte] at hdec ⊢
        calc (∑ x : Fin d, W t j₁ k₁ * (W t j₁ x * W t j₂ x) * W t j₂ k₂) -
              W t j₁ k₁ * (a t j₁ * a t j₂) * W t j₂ k₂
            = W t j₁ k₁ * (∑ x : Fin d, W t j₁ x * W t j₂ x - a t j₁ * a t j₂) * W t j₂ k₂ := by
              rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
          _ = Real.exp (-(2 * lam) * t) *
              (W t j₁ k₁ * (∑ x : Fin d, W 0 j₁ x * W 0 j₂ x - a 0 j₁ * a 0 j₂) * W t j₂ k₂) := by
              rw [hdec]; ring
    rw [hM1 t ht, hAGOP]
    ext k₁ k₂
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    ring
  refine ⟨hexact, fun t ht => ?_⟩
  rw [hexact t ht, frobNorm_smul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hWA := hbound t ht
  have hGA : frobNorm (featGram (W_A t)) ≤ B ^ 2 := by
    calc frobNorm ((W_A t)ᵀ * W_A t)
        ≤ frobNorm (W_A t)ᵀ * frobNorm (W_A t) := frobNorm_mul_le _ _
      _ = frobNorm (W_A t) ^ 2 := by rw [frobNorm_transpose, sq]
      _ ≤ B ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hWA 2
  have h1 : frobNorm ((W_A t)ᵀ * C_A0 * W_A t) ≤ B ^ 2 * frobNorm C_A0 :=
    le_trans (frobNorm_wt_mul_mul_le (W_A t) C_A0)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frobNorm_nonneg _) hWA 2) (frobNorm_nonneg _))
  have h2 : frobNorm (featGram (W_A t) * G_D0) ≤ B ^ 2 * frobNorm G_D0 :=
    le_trans (frobNorm_mul_le _ _) (mul_le_mul_of_nonneg_right hGA (frobNorm_nonneg _))
  have h3 : frobNorm (G_D0 * featGram (W_A t)) ≤ B ^ 2 * frobNorm G_D0 := by
    calc frobNorm (G_D0 * featGram (W_A t))
        ≤ frobNorm G_D0 * frobNorm (featGram (W_A t)) := frobNorm_mul_le _ _
      _ ≤ frobNorm G_D0 * B ^ 2 := mul_le_mul_of_nonneg_left hGA (frobNorm_nonneg _)
      _ = B ^ 2 * frobNorm G_D0 := by ring
  have h4 : frobNorm (Real.exp (-(2 * lam) * t) • (G_D0 * G_D0)) ≤ frobNorm G_D0 ^ 2 := by
    rw [frobNorm_smul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-(2 * lam) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hGG : frobNorm (G_D0 * G_D0) ≤ frobNorm G_D0 ^ 2 := by
      rw [sq]; exact frobNorm_mul_le G_D0 G_D0
    calc Real.exp (-(2 * lam) * t) * frobNorm (G_D0 * G_D0)
        ≤ 1 * frobNorm G_D0 ^ 2 := mul_le_mul he1 hGG (frobNorm_nonneg _) (by norm_num)
      _ = frobNorm G_D0 ^ 2 := one_mul _
  have ht1 := frobNorm_add_le
    ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t))
    (Real.exp (-(2 * lam) * t) • (G_D0 * G_D0))
  have ht2 := frobNorm_add_le
    ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0)
    (G_D0 * featGram (W_A t))
  have ht3 := frobNorm_add_le ((W_A t)ᵀ * C_A0 * W_A t) (featGram (W_A t) * G_D0)
  linarith

/-! ### 4. Quantitative Leaky-ReLU & `C²` Smooth NFA Defect Bounds -/

/-- **M31 Theorem 4 (Leaky-ReLU `O(1 - γ)` NFA Defect Control)**:
For ANY activation with `σ'(z_{j α}) ∈ [γ, 1]` (`0 ≤ γ ≤ 1`, covering Leaky-ReLU(`γ`) everywhere),
`‖M₁² - AGOP‖_F ≤ ‖W‖_F² * (‖C‖_F + (1 - γ²) * ‖a‖₂²)`, vanishing smoothly as `γ → 1⁻`! -/
theorem leaky_relu_nfa_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlo : ∀ j α, γ ≤ deriv σ (nlPreAct W X j α))
    (hhi : ∀ j α, deriv σ (nlPreAct W X j α) ≤ 1) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 * (frobNorm (nlImbalance a W) + (1 - γ ^ 2) * ∑ j : Fin m, a j ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [nonlinear_nfa_agop_master_identity σ a W X, Matrix.mul_add, Matrix.add_mul]
  have h1 := frobNorm_wt_mul_mul_le W (nlImbalance a W)
  have hE : ∀ j₁ j₂, |1 - nlDerivCorr σ W X j₁ j₂| ≤ 1 - γ ^ 2 := fun j₁ j₂ => by
    unfold nlDerivCorr; simp only [Matrix.of_apply]
    have hprod_lo : γ ^ 2 ≤ nlDerivCorr σ W X j₁ j₂ := by
      unfold nlDerivCorr; simp only [Matrix.of_apply]
      calc γ ^ 2 = (N : ℝ)⁻¹ * ∑ _α : Fin N, γ ^ 2 := by simp [hNpos.ne']
        _ ≤ (N : ℝ)⁻¹ * ∑ α : Fin N,
              deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => by
              rw [sq]; exact mul_le_mul (hlo j₁ α) (hlo j₂ α) hγ0 (le_trans hγ0 (hlo j₁ α)))
              (inv_nonneg.mpr hNpos.le)
    have hprod_hi : nlDerivCorr σ W X j₁ j₂ ≤ 1 := by
      unfold nlDerivCorr; simp only [Matrix.of_apply]
      calc (N : ℝ)⁻¹ * ∑ α : Fin N,
              deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α)
          ≤ (N : ℝ)⁻¹ * ∑ _α : Fin N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => by
              nlinarith [hlo j₁ α, hhi j₁ α, hlo j₂ α, hhi j₂ α])
              (inv_nonneg.mpr hNpos.le)
        _ = 1 := by simp [hNpos.ne']
    unfold nlDerivCorr at hprod_lo hprod_hi; simp only [Matrix.of_apply] at hprod_lo hprod_hi
    rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W) ≤
      (1 - γ ^ 2) * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2 :=
    nfa_hadamard_frob_le a W (Matrix.of fun j₁ j₂ => 1 - nlDerivCorr σ W X j₁ j₂) (by nlinarith) hE
  have htri := frobNorm_add_le (Wᵀ * nlImbalance a W * W)
    (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W)
  calc frobNorm (Wᵀ * nlImbalance a W * W +
          Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W)
      ≤ frobNorm (Wᵀ * nlImbalance a W * W) +
          frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W) := htri
    _ ≤ frobNorm W ^ 2 * frobNorm (nlImbalance a W) +
          (1 - γ ^ 2) * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2 := add_le_add h1 h2
    _ = frobNorm W ^ 2 * (frobNorm (nlImbalance a W) + (1 - γ ^ 2) * ∑ j : Fin m, a j ^ 2) := by
          ring

/-- **M31 Theorem 5 (Smooth `C²` Activation NFA Defect Control)**:
For ANY `C²` activation with `σ'(0) = 1, |σ'| ≤ L₁, |σ''| ≤ L₂` (e.g., `tanh`, `atan`) and
`|z_{j α}| ≤ Z_max`:
`‖M₁² - AGOP‖_F ≤ ‖W‖_F² * (‖C‖_F + 2 L₁ L₂ Z_max * ‖a‖₂²)`! -/
theorem smooth_nfa_agop_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {L₁ L₂ Z_max : ℝ} (hZ : 0 ≤ Z_max)
    (hσ' : Differentiable ℝ (deriv σ))
    (h0 : deriv σ 0 = 1)
    (hb1 : ∀ ξ : ℝ, |deriv σ ξ| ≤ L₁)
    (hb2 : ∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂)
    (hz : ∀ j α, |nlPreAct W X j α| ≤ Z_max) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 *
        (frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * Z_max * ∑ j : Fin m, a j ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL₂ : 0 ≤ L₂ := le_trans (abs_nonneg _) (hb2 0)
  have h1L₁ : 1 ≤ L₁ := by have := hb1 0; rw [h0, abs_one] at this; exact this
  have hlip : ∀ z : ℝ, |deriv σ z - 1| ≤ L₂ * |z| := fun z => by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun ξ _ => hσ' ξ)
      (fun ξ _ => by simpa [Real.norm_eq_abs] using hb2 ξ)
      convex_univ (Set.mem_univ 0) (Set.mem_univ z)
    simpa [h0, Real.norm_eq_abs] using hmvt
  rw [nonlinear_nfa_agop_master_identity σ a W X, Matrix.mul_add, Matrix.add_mul]
  have h1 := frobNorm_wt_mul_mul_le W (nlImbalance a W)
  have hE : ∀ j₁ j₂, |1 - nlDerivCorr σ W X j₁ j₂| ≤ 2 * L₁ * L₂ * Z_max := fun j₁ j₂ => by
    unfold nlDerivCorr; simp only [Matrix.of_apply]
    have hsplit : 1 - (N : ℝ)⁻¹ * ∑ α : Fin N,
          deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α) =
        (N : ℝ)⁻¹ * ∑ α : Fin N, (1 - deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hNpos.ne']
    rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * |∑ α : Fin N, (1 - deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α))|
        ≤ (N : ℝ)⁻¹ * ∑ α : Fin N, |1 - deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _α : Fin N, (2 * L₁ * L₂ * Z_max) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => by
            set z₁ := nlPreAct W X j₁ α
            set z₂ := nlPreAct W X j₂ α
            have heq : 1 - deriv σ z₁ * deriv σ z₂ =
                (1 - deriv σ z₁) * deriv σ z₂ + (1 - deriv σ z₂) := by ring
            rw [heq]
            have ha1 : |1 - deriv σ z₁| ≤ L₂ * Z_max := by
              rw [abs_sub_comm]; exact le_trans (hlip z₁) (mul_le_mul_of_nonneg_left (hz j₁ α) hL₂)
            have ha2 : |1 - deriv σ z₂| ≤ L₂ * Z_max := by
              rw [abs_sub_comm]; exact le_trans (hlip z₂) (mul_le_mul_of_nonneg_left (hz j₂ α) hL₂)
            calc |(1 - deriv σ z₁) * deriv σ z₂ + (1 - deriv σ z₂)|
                ≤ |1 - deriv σ z₁| * |deriv σ z₂| + |1 - deriv σ z₂| := by
                  simpa only [abs_mul] using abs_add_le ((1 - deriv σ z₁) * deriv σ z₂) (1 - deriv σ z₂)
              _ ≤ (L₂ * Z_max) * L₁ + L₂ * Z_max := by
                  nlinarith [ha1, ha2, hb1 z₂, abs_nonneg (1 - deriv σ z₁), abs_nonneg (deriv σ z₂)]
              _ ≤ (L₂ * Z_max) * L₁ + L₁ * (L₂ * Z_max) := by
                  nlinarith [mul_nonneg hL₂ hZ]
              _ = 2 * L₁ * L₂ * Z_max := by ring) (inv_nonneg.mpr hNpos.le)
      _ = 2 * L₁ * L₂ * Z_max := by simp [hNpos.ne']
  have h2 : frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W) ≤
      2 * L₁ * L₂ * Z_max * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2 :=
    nfa_hadamard_frob_le a W (Matrix.of fun j₁ j₂ => 1 - nlDerivCorr σ W X j₁ j₂)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hL₂) hZ) hE
  have htri := frobNorm_add_le (Wᵀ * nlImbalance a W * W)
    (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W)
  calc frobNorm (Wᵀ * nlImbalance a W * W +
          Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W)
      ≤ frobNorm (Wᵀ * nlImbalance a W * W) +
          frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) * W) := htri
    _ ≤ frobNorm W ^ 2 * frobNorm (nlImbalance a W) +
          2 * L₁ * L₂ * Z_max * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2 := add_le_add h1 h2
    _ = frobNorm W ^ 2 * (frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * Z_max * ∑ j : Fin m, a j ^ 2) := by
          ring

/-! ### 5. Universal Nonlinear Nullspace Extinction under Weight Decay -/

/-- **M31 Theorem 6 (Universal Nonlinear Gram Nullspace Extinction)**:
For ANY width `m`, ANY `d, N`, ANY activation `σ` (zero smoothness/linearity restriction!),
ANY time-varying costate `u(t)`, and ANY direction `v ∈ ℝ^d` orthogonal to all training inputs
(`∀ α, ∑_k X_{k α} v_k = 0`), isotropic weight decay drives the spurious variance in direction `v`
exponentially to zero: `vᵀ M₁(t) v = e^{-2 λ t} (vᵀ M₁(0) v)`! -/
theorem nonlinear_gram_nullspace_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (v : Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hnull : ∀ α : Fin N, ∑ k : Fin d, X k α * v k = 0)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
        Real.exp (-(2 * lam) * t) *
          (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W 0) k₁ k₂ * v k₂) := by
  have hquad_eq : ∀ M : Matrix (Fin m) (Fin d) ℝ,
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram M k₁ k₂ * v k₂) =
        ∑ j : Fin m, (∑ k : Fin d, M j k * v k) ^ 2 := fun M => by
    simp only [featGram, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * (∑ j : Fin m, M j k₁ * M j k₂) * v k₂
        = ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ j : Fin m, (M j k₁ * v k₁) * (M j k₂ * v k₂) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k₁ : Fin d, ∑ j : Fin m, ∑ k₂ : Fin d, (M j k₁ * v k₁) * (M j k₂ * v k₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k₁ : Fin d, ∑ k₂ : Fin d, (M j k₁ * v k₁) * (M j k₂ * v k₂) :=
          Finset.sum_comm
      _ = ∑ j : Fin m, (∑ k : Fin d, M j k * v k) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => (Finset.mul_sum _ _ _).symm
  intro t ht
  rw [hquad_eq (W t), hquad_eq (W 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hproj : ∀ s, 0 ≤ s → ∑ k : Fin d, W s j k * v k =
      Real.exp (-lam * s) * ∑ k : Fin d, W 0 j k * v k :=
    exp_decay_of_hasDerivAt fun s hs => by
      have hd : HasDerivAt (fun τ => ∑ k : Fin d, W τ j k * v k)
          (∑ k : Fin d, (-lam * W s j k + nlHorizW σ (a s) (W s) X (u s) j k) * v k) s :=
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW s hs j k).mul_const (v k)
      refine hd.congr_deriv ?_
      have hdrop : ∑ k : Fin d, nlHorizW σ (a s) (W s) X (u s) j k * v k = 0 := by
        simp only [nlHorizW]
        calc ∑ k : Fin d, (a s j * ∑ α : Fin N, u s α * deriv σ (nlPreAct (W s) X j α) * X k α) * v k
            = ∑ k : Fin d, ∑ α : Fin N,
                a s j * (u s α * deriv σ (nlPreAct (W s) X j α)) * (X k α * v k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => by ring
          _ = ∑ α : Fin N, ∑ k : Fin d,
                a s j * (u s α * deriv σ (nlPreAct (W s) X j α)) * (X k α * v k) :=
              Finset.sum_comm
          _ = ∑ α : Fin N, a s j * (u s α * deriv σ (nlPreAct (W s) X j α)) *
                (∑ k : Fin d, X k α * v k) :=
              Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
          _ = 0 := by simp [hnull]
      have hsplit : ∑ k : Fin d, (-lam * W s j k + nlHorizW σ (a s) (W s) X (u s) j k) * v k =
          -lam * (∑ k : Fin d, W s j k * v k) +
            ∑ k : Fin d, nlHorizW σ (a s) (W s) X (u s) j k * v k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hdrop, add_zero]
  rw [hproj t ht, mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-lam * t) = -(2 * lam) * t by push_cast; ring]

/-! ### 6. Concrete Quantitative Witness (`m31_nfa_closure_control_witness`) -/

/-- **M31 Concrete Witness**:
1. Exact `p = 2` (`σ(z) = z²`) WD balance decay (`lam = 1`, `w₀ = (2, 0)`, `a₀ = 1`):
   `‖w(t)‖² - 2 a(t)² = 2 e^{-2 t}`;
2. Exact mixed active+dead ReLU (`m = 2, d = 2, N = 1`, `W₀ = ![![2, 0], ![1, 0]]`, `a₀ = ![1, 3]`,
   `X = ![![1], ![0]]`, `u = 0`, `lam = 1`): exact `e^{-2 t}` matrix identity giving
   `(M₁(t)² - AGOP(t)) 0 0 = e^{-2 t} * (12 + 4 + 4 + e^{-2 t})`, wait: check!
   `W_A(t) = ![![2 e^{-t}, 0], ![0, 0]]`, `a_A(t) = ![e^{-t}, 0]`, `C_A0 0 0 = 4 - 1 = 3`,
   `G_A(t) 0 0 = 4 e^{-2t}`, `G_D0 0 0 = 1`:
   `M₁(t) 0 0 = 5 e^{-2t}`, `M₁(t)² 0 0 = 25 e^{-4t}`, `AGOP(t) 0 0 = 4 e^{-4t}`,
   difference = `21 e^{-4t}` = `e^{-2t} * (3 * 4 e^{-2t} + 4 e^{-2t} + 4 e^{-2t} + e^{-2t})`!!
3. Leaky-ReLU (`γ = 4/5`) bound: `1 - γ² = 9/25 < 1` (sharp improvement over naive `1`);
4. Nullspace extinction (`v = (0, 1) ⊥ X = ![![1], ![0]]`, `W₀ = ![![2, 3]]`):
   `vᵀ M₁(t) v = 9 e^{-2 t}`! -/
theorem m31_nfa_closure_control_witness :
    -- (1) Exact p = 2 quadratic balance decay
    (∀ (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
      a 0 0 = 1 → W 0 0 0 = 2 → W 0 0 1 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt (fun s => a s 0)
        (-1 * a t 0 + ∑ α : Fin 1, u t α * (nlPreAct (W t) ![![1], ![0]] 0 α) ^ 2) t) →
      (∀ t, 0 ≤ t → ∀ k, HasDerivAt (fun s => W s 0 k)
        (-1 * W t 0 k + nlHorizW (fun z => z ^ 2) (a t) (W t) ![![1], ![0]] (u t) 0 k) t) →
      ∀ t, 0 ≤ t → (W t 0 0 ^ 2 + W t 0 1 ^ 2) - 2 * a t 0 ^ 2 = 2 * Real.exp (-2 * t)) ∧
    -- (2) Mixed active + dead ReLU exact e^{-2t} matrix identity
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![-1, 0]]
     let a₀ : Fin 2 → ℝ := ![1, 3]
     let isA : Fin 2 → Bool := ![true, false]
     let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Real.exp (-t) • W₀
     let a : ℝ → Fin 2 → ℝ := fun t => Real.exp (-t) • a₀
     ∀ t, 0 ≤ t →
       (featGram (W t) * featGram (W t) - nlAGOP (fun z => max z 0) (a t) (W t) X) 0 0 =
         21 * Real.exp (-4 * t) ∧
       (∀ j, isA j = true → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 1) ∧
       (∀ j, isA j = false → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 0)) ∧
    -- (3) Leaky-ReLU (γ = 4/5) sharp coefficient 9/25
    (1 - (4 / 5 : ℝ) ^ 2 = 9 / 25) ∧
    -- (4) Universal nonlinear nullspace extinction v = (0, 1) ⊥ X
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let v : Fin 2 → ℝ := ![0, 1]
     ∀ (σ : ℝ → ℝ) (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
       W 0 0 1 = 3 →
       (∀ t, 0 ≤ t → ∀ j k, HasDerivAt (fun s => W s j k)
         (-1 * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) →
       ∀ t, 0 ≤ t →
         (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
           9 * Real.exp (-2 * t)) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · intro a W u ha0 hW0 hW1 ha hW t ht
    have hhom : ∀ z : ℝ, z * deriv (fun x : ℝ => x ^ 2) z = 2 * z ^ 2 := fun z => by
      have hd : deriv (fun x : ℝ => x ^ 2) z = 2 * z :=
        ((hasDerivAt_pow 2 z).congr_deriv (by norm_num)).deriv
      rw [hd]; ring
    have h := p_homog_wd_balance_exp_decay (fun z => z ^ 2) 2 1 ![![1], ![0]] hhom
      (fun s hs j => by rw [Fin.eq_zero j]; exact ha s hs)
      (fun s hs j k => by rw [Fin.eq_zero j]; exact hW s hs k) 0 t ht
    simp only [Fin.sum_univ_two, ha0, hW0, hW1] at h
    norm_num at h ⊢; linarith
  · intro X W₀ a₀ isA W a t _ht
    have hd_pos : ∀ z : ℝ, 0 < z → deriv (fun x : ℝ => max x 0) z = 1 := fun z hz => by
      have hev : (fun x : ℝ => max x 0) =ᶠ[nhds z] id :=
        Filter.eventually_of_mem (Ioi_mem_nhds hz) fun x hx => max_eq_left (le_of_lt hx)
      rw [hev.deriv_eq]; exact congrFun deriv_id' z
    have hd_neg : ∀ z : ℝ, z < 0 → deriv (fun x : ℝ => max x 0) z = 0 := fun z hz => by
      have hev : (fun x : ℝ => max x 0) =ᶠ[nhds z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hz) fun x hx => max_eq_right (le_of_lt hx)
      rw [hev.deriv_eq]; exact deriv_const z (0 : ℝ)
    have hpre0 : nlPreAct (W t) X 0 0 = 2 * Real.exp (-t) := by
      simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W, W₀, X]; ring
    have hpre1 : nlPreAct (W t) X 1 0 = -Real.exp (-t) := by
      simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W, W₀, X]
    have hact_deriv : ∀ j, isA j = true → ∀ α,
        deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 1 := fun j hj α => by
      fin_cases j <;> fin_cases α <;> dsimp only [Fin.isValue]
      · exact (show deriv (fun z => max z 0) (nlPreAct (W t) X 0 0) = 1 by rw [hpre0]; exact hd_pos _ (by positivity))
      · simp [isA] at hj
    have hdead_deriv : ∀ j, isA j = false → ∀ α,
        deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 0 := fun j hj α => by
      fin_cases j <;> fin_cases α <;> dsimp only [Fin.isValue]
      · simp [isA] at hj
      · exact (show deriv (fun z => max z 0) (nlPreAct (W t) X 1 0) = 0 by rw [hpre1]; exact hd_neg _ (by linarith [Real.exp_pos (-t)]))
    refine ⟨?_, hact_deriv, hdead_deriv⟩
    have hM1 : featGram (W t) 0 0 = 5 * Real.exp (-2 * t) := by
      simp [featGram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, W, W₀]
      have he : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← he]; ring
    have hM1_01 : featGram (W t) 0 1 = 0 := by
      simp [featGram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, W, W₀]
    have hAG : nlAGOP (fun z => max z 0) (a t) (W t) X 0 0 = 4 * Real.exp (-4 * t) := by
      simp only [nlAGOP, nlInputGrad, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        Nat.cast_one, inv_one, one_mul]
      rw [hpre0, hpre1, hd_pos _ (by positivity), hd_neg _ (by linarith [Real.exp_pos (-t)])]
      simp only [W, W₀, a, a₀, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero]
      have he : Real.exp (-t) ^ 4 = Real.exp (-4 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith
    have hsq : (featGram (W t) * featGram (W t)) 0 0 = 25 * Real.exp (-4 * t) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hM1, hM1_01, zero_mul, add_zero]
      have he : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith
    rw [Matrix.sub_apply, hsq, hAG]; ring
  · intro X v σ a W u hW1 hW t ht
    have hnull : ∀ α : Fin 1, ∑ k : Fin 2, X k α * v k = 0 := fun α => by
      fin_cases α; simp [X, v, Fin.sum_univ_two]
    have h := nonlinear_gram_nullspace_wd_decay σ 1 X v hnull hW t ht
    have h0 : (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, v k₁ * featGram (W 0) k₁ k₂ * v k₂) = 9 := by
      simp [v, featGram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hW1]
      norm_num
    rw [h0] at h
    norm_num at h ⊢; linarith

end TheoryLab.NNSubRiemannian.M31
