import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import TheoryLab.NNSubRiemannian.C01MatrixFactorization

/-!
# E05: Arbitrary-Depth `L`-Layer Linear Networks — Balance Conservation, Weight Decay, Differential LR & Balanced Gram-Power Closure

Extends C01 (`W₂ W₁`) and E04 (weight decay & differential LR) to **arbitrary depth `L : ℕ`** and
**arbitrary rectangular layer widths `dims : Fin (L + 1) → ℕ`**:

1. **General Realization, Adjoint & Exact Derivative**:
   - `DeepWeights dims R`: tuple of matrices `W k : Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) R`.
   - `prefixProd W i = W_{i-1} ⋯ W_0`, `suffixProd W i = W_{L-1} ⋯ W_i`, `deepRealize W = W_{L-1} ⋯ W_0`.
   - `deepRealize_adjoint`: `deepHorizStep W U k = (S_{k+1})ᵀ U (P_k)ᵀ` is the exact Frobenius adjoint
     of `deepDRealize W δW = ∑ k, S_{k+1} δW_k P_k` over any `CommRing R`.
   - `hasDerivAt_deepRealize_entry`: exact entrywise real calculus derivative of `deepRealize (W τ)`.
   - `orthogonal_gauge_pair_invariance`: inserting `Q ∈ O(d₁)` between adjacent layers preserves
     `W_{j+1} W_j`, conjugates `C_j ↦ Q C_j Qᵀ`, and preserves exact balance (`C_j' = 0 ↔ C_j = 0`).
2. **Exact Conservation of All `L - 1` Adjacent Imbalances (and Real-Training Extensions)**:
   - For depth `L = m + 1` and every internal boundary `j : Fin m`, define
     `deepImbalance W j = W_{j} W_{j}ᵀ - W_{j+1}ᵀ W_{j+1}` (symmetric: `deepImbalance_transpose`).
   - `deepImbalance_tangent_deriv_eq_zero`: exact algebraic cancellation `Ċ_j = 0` over any `CommRing R`
     with no rank or squareness assumptions.
   - `hasDerivAt_deepImbalance_entry_eq_zero` & `deepImbalance_const_of_horizFlow_open`: exact
     conservation along arbitrary time-varying costates `U(t)` on any open preconnected `s ⊆ ℝ`.
   - `deepImbalance_exp_decay_weightDecay_open`: isotropic weight decay `λ` yields `Ċ_j = -2λ C_j`
     and `C_j(t) = exp(-2λ(t - t₀)) • C_j(t₀)`.
   - `deepRescaledImbalance_const_diffLR_open`: layer-wise differential learning rates `η : Fin (m+1) → ℝ`
     conserve `η_{j+1} W_j W_jᵀ - η_j W_{j+1}ᵀ W_{j+1}`, while unweighted `C_j` drifts by
     `(η_j - η_{j+1})(M_j + M_jᵀ)` (`hasDerivAt_deepImbalance_diffLR`).
3. **Balanced Gram-Power Law & Closed End-to-End ODE (Arora-Cohen-Hazan 2018)**:
   - Under exact balance `∀ j, deepImbalance W j = 0`, prove for every layer `k : Fin (m + 1)`:
     - `prefixProd_gram_left_balanced`: `P_{k+1} P_{k+1}ᵀ = (W_k W_kᵀ)^{k+1}`
     - `prefixProd_gram_right_balanced`: `P_{k+1}ᵀ P_{k+1} = G_R^{k+1}` where `G_R = W_0ᵀ W_0`
     - `suffixProd_gram_left_balanced`: `S_k S_kᵀ = G_L^{m+1-k}` where `G_L = W_m W_mᵀ`
     - `suffixProd_gram_right_balanced`: `S_kᵀ S_k = (W_kᵀ W_k)^{m+1-k}`
   - `deepRealize_gram_powers_balanced`: `P Pᵀ = G_L^{m+1}` and `Pᵀ P = G_R^{m+1}`.
   - `deepE2E_tangent_balanced` & `hasDerivAt_deepRealize_balanced_entry`:
     `Ṗ = ∑_{k=0}^{m} G_L^{m - k} U G_R^{k}` (closed in function space given `G_L = (PPᵀ)^{1/L}`, `G_R = (PᵀP)^{1/L}`).
   - `deepNTK2_balanced_eq`: `K^{(2)}(U, V) = ∑_{k=0}^{m} ⟨U, G_L^{m - k} V G_R^{k}⟩_F`.
4. **Depth-Conditioned Scalar NTK, Non-Vacuous 3-Layer Witnesses & Counterexamples**:
   - `deep_scalar_balanced_ntk`: for `L = m + 1` scalar layers with `w_k = r > 0`, `p = r^L`,
     `K^{(2)}(1, 1) = L * r^{2m} = L * p^{2 - 2/L}`.
   - `deep3_balanced_witness`: dense non-diagonal `2×2` 3-layer network (`Q = (1/5)[[3,-4],[4,3]]`)
     with exact balance `C_0 = C_1 = 0`, `P = diag(8, 1)`, `Ṗ(U)` entry `(0,1) = 21`, `K^{(2)}(U, U) = 69 > 0`.
   - `deep3_unbalanced_breaks_gram_law`: scaling `W_1` by `2` breaks `C_0 = 0` and breaks `P Pᵀ = G_L^3`.
   - `deep3_diffLR_breaks_imbalance`: `η = ![1, 2, 1]` on `W_k = I₂, U = I₂` gives `Ċ_0(0) = -2 I₂ ≠ 0`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-- Tuple of weight matrices for an `L`-layer linear network with widths `dims : Fin (L + 1) → ℕ`. -/
abbrev DeepWeights {L : ℕ} (dims : Fin (L + 1) → ℕ) (R : Type*) :=
  (k : Fin L) → Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) R

/-- Prefix product `P_i = W_{i-1} ⋯ W_0` (`P_0 = I`, `P_{k+1} = W_k P_k`). -/
def prefixProd {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (i : Fin (L + 1)) :
    Matrix (Fin (dims i)) (Fin (dims 0)) R :=
  Fin.induction
    (motive := fun j => Matrix (Fin (dims j)) (Fin (dims 0)) R)
    1
    (fun k prev => W k * prev)
    i

@[simp]
lemma prefixProd_zero {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) :
    prefixProd W 0 = 1 := by
  simp [prefixProd]

@[simp]
lemma prefixProd_succ {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (k : Fin L) :
    prefixProd W k.succ = W k * prefixProd W k.castSucc := by
  simp [prefixProd]

/-- Suffix product `S_i = W_{L-1} ⋯ W_i` (`S_L = I`, `S_k = S_{k+1} W_k`). -/
def suffixProd {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (i : Fin (L + 1)) :
    Matrix (Fin (dims (Fin.last L))) (Fin (dims i)) R :=
  Fin.reverseInduction
    (motive := fun j => Matrix (Fin (dims (Fin.last L))) (Fin (dims j)) R)
    1
    (fun k next => next * W k)
    i

@[simp]
lemma suffixProd_last {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) :
    suffixProd W (Fin.last L) = 1 := by
  simp [suffixProd]

@[simp]
lemma suffixProd_castSucc {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (k : Fin L) :
    suffixProd W k.castSucc = suffixProd W k.succ * W k := by
  simp [suffixProd]

/-- End-to-end realization map `Φ(W) = W_{L-1} ⋯ W_0`. -/
def deepRealize {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) : Matrix (Fin (dims (Fin.last L))) (Fin (dims 0)) R :=
  suffixProd W 0

/-- At every cut `i`, `S_i P_i = Φ(W)`. -/
lemma suffixProd_mul_prefixProd {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (i : Fin (L + 1)) :
    suffixProd W i * prefixProd W i = deepRealize W := by
  induction i using Fin.induction with
  | zero => simp [deepRealize]
  | succ k ih =>
      rw [prefixProd_succ, ← Matrix.mul_assoc, ← suffixProd_castSucc, ih]

/-- `P_L = Φ(W)`. -/
lemma prefixProd_last {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) :
    prefixProd W (Fin.last L) = deepRealize W := by
  have h := suffixProd_mul_prefixProd W (Fin.last L)
  simpa only [suffixProd_last, Matrix.one_mul] using h

/-- Differential of `Φ`: `DΦ(W)[δW] = ∑_k S_{k+1} δW_k P_k`. -/
def deepDRealize {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W δW : DeepWeights dims R) : Matrix (Fin (dims (Fin.last L))) (Fin (dims 0)) R :=
  ∑ k : Fin L, suffixProd W k.succ * δW k * prefixProd W k.castSucc

/-- Layer-`k` horizontal (gradient-flow) vector field component: `S_{k+1}ᵀ U P_kᵀ`. -/
def deepHorizStep {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (U : Matrix (Fin (dims (Fin.last L))) (Fin (dims 0)) R)
    (k : Fin L) : Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) R :=
  (suffixProd W k.succ)ᵀ * U * (prefixProd W k.castSucc)ᵀ

/-- Second-order kernel / NTK of the `L`-layer linear network:
`K_W^{(2)}(U, V) = ∑_k ⟨X_U(W)_k, X_V(W)_k⟩_F`. -/
def deepNTK2 {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R)
    (U V : Matrix (Fin (dims (Fin.last L))) (Fin (dims 0)) R) : R :=
  ∑ k : Fin L, frobInner (deepHorizStep W U k) (deepHorizStep W V k)

/-- `deepHorizStep W U` is the exact Frobenius adjoint of `deepDRealize W` over any `CommRing R`
and arbitrary rectangular layer widths `dims`. -/
theorem deepRealize_adjoint
    {L : ℕ} {dims : Fin (L + 1) → ℕ} {R : Type*} [CommRing R]
    (W δW : DeepWeights dims R)
    (U : Matrix (Fin (dims (Fin.last L))) (Fin (dims 0)) R) :
    frobInner U (deepDRealize W δW) =
      ∑ k : Fin L, frobInner (deepHorizStep W U k) (δW k) := by
  unfold frobInner deepDRealize deepHorizStep
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc Matrix.trace (Uᵀ * (suffixProd W k.succ * δW k * prefixProd W k.castSucc))
      = Matrix.trace ((Uᵀ * suffixProd W k.succ * δW k) * prefixProd W k.castSucc) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (prefixProd W k.castSucc * (Uᵀ * suffixProd W k.succ * δW k)) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((suffixProd W k.succ)ᵀ * U * (prefixProd W k.castSucc)ᵀ)ᵀ * δW k) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Helper for the exact Leibniz rule on `suffixProd (W τ) i`. -/
private lemma hasDerivAt_suffixProd_entry
    {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (W : ℝ → DeepWeights dims ℝ) (W' : DeepWeights dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (W' k a b) t)
    (i : Fin (L + 1)) :
    ∃ dS : Matrix (Fin (dims (Fin.last L))) (Fin (dims i)) ℝ,
      (∀ a b, HasDerivAt (fun τ => suffixProd (W τ) i a b) (dS a b) t) ∧
      dS * prefixProd (W t) i =
        ∑ k : Fin L, if i.val ≤ k.val then
          suffixProd (W t) k.succ * W' k * prefixProd (W t) k.castSucc
        else 0 := by
  induction i using Fin.reverseInduction with
  | last =>
      refine ⟨0, ?_, ?_⟩
      · intro a b
        simpa only [suffixProd_last, Matrix.zero_apply] using
          hasDerivAt_const t ((1 : Matrix (Fin (dims (Fin.last L))) (Fin (dims (Fin.last L))) ℝ) a b)
      · simp only [Matrix.zero_mul]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : ¬ (Fin.last L).val ≤ k.val := Nat.not_le_of_lt k.isLt
        simp [hlt]
  | cast j ih =>
      rcases ih with ⟨dS, hdS, hsum⟩
      refine ⟨dS * W t j + suffixProd (W t) j.succ * W' j, ?_, ?_⟩
      · intro a b
        have hterm : ∀ c ∈ (Finset.univ : Finset (Fin (dims j.succ))),
            HasDerivAt (fun τ => suffixProd (W τ) j.succ a c * W τ j c b)
              (dS a c * W t j c b + suffixProd (W t) j.succ a c * W' j c b) t :=
          fun c _ => (hdS a c).mul (hW j c b)
        have hsum_d := HasDerivAt.fun_sum hterm
        refine (hsum_d.congr_of_eventuallyEq ?_).congr_deriv ?_
        · refine Filter.Eventually.of_forall fun τ => ?_
          simp only [suffixProd_castSucc, Matrix.mul_apply]
        · simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      · rw [Matrix.add_mul, Matrix.mul_assoc, ← prefixProd_succ, hsum]
        have hsplit :
            (∑ k : Fin L, if j.succ.val ≤ k.val then
                suffixProd (W t) k.succ * W' k * prefixProd (W t) k.castSucc else 0) +
              suffixProd (W t) j.succ * W' j * prefixProd (W t) j.castSucc =
            ∑ k : Fin L, if j.castSucc.val ≤ k.val then
                suffixProd (W t) k.succ * W' k * prefixProd (W t) k.castSucc else 0 := by
          have hj : suffixProd (W t) j.succ * W' j * prefixProd (W t) j.castSucc =
              ∑ k : Fin L, if k = j then
                suffixProd (W t) k.succ * W' k * prefixProd (W t) k.castSucc else 0 := by
            simp
          rw [hj, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj
            simp [Fin.val_succ, Fin.val_castSucc]
          · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            by_cases hle : j.val ≤ k.val
            · have hlt : j.val + 1 ≤ k.val := by omega
              simp [hkj, Fin.val_succ, Fin.val_castSucc, hle, hlt]
            · have hlt : ¬ j.val + 1 ≤ k.val := by omega
              simp [hkj, Fin.val_succ, Fin.val_castSucc, hle, hlt]
        exact hsplit

/-- Entrywise verification that `deepDRealize` is the exact time derivative of `deepRealize`. -/
theorem hasDerivAt_deepRealize_entry
    {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (W : ℝ → DeepWeights dims ℝ) (W' : DeepWeights dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (W' k a b) t)
    (a : Fin (dims (Fin.last L))) (b : Fin (dims 0)) :
    HasDerivAt (fun τ => deepRealize (W τ) a b) (deepDRealize (W t) W' a b) t := by
  rcases hasDerivAt_suffixProd_entry W W' t hW 0 with ⟨dS, hdS, hsum⟩
  have hdSeq : dS = deepDRealize (W t) W' := by
    simpa only [prefixProd_zero, Matrix.mul_one, Fin.val_zero, Nat.zero_le, ↓reduceIte,
      deepDRealize] using hsum
  simpa only [deepRealize, hdSeq] using hdS a b

/-! ### 2. Adjacent Imbalance Conservation, Weight Decay & Differential Learning Rates -/

/-- Adjacent imbalance matrix at internal boundary `j : Fin m` (for depth `L = m + 1`):
`C_j(W) = W_j W_jᵀ - W_{j+1}ᵀ W_{j+1}`. -/
def deepImbalance {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (j : Fin m) :
    Matrix (Fin (dims j.castSucc.succ)) (Fin (dims j.castSucc.succ)) R :=
  W j.castSucc * (W j.castSucc)ᵀ - (W j.succ)ᵀ * W j.succ

/-- Rescaled adjacent imbalance for layer-wise differential learning rates `η`:
`C_{η,j}(W) = η_{j+1} W_j W_jᵀ - η_j W_{j+1}ᵀ W_{j+1}`. -/
def deepRescaledImbalance {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (η : Fin (m + 1) → R) (W : DeepWeights dims R) (j : Fin m) :
    Matrix (Fin (dims j.castSucc.succ)) (Fin (dims j.castSucc.succ)) R :=
  η j.succ • (W j.castSucc * (W j.castSucc)ᵀ) - η j.castSucc • ((W j.succ)ᵀ * W j.succ)

/-- Every adjacent imbalance matrix `C_j` is symmetric. -/
theorem deepImbalance_transpose
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (j : Fin m) :
    (deepImbalance W j)ᵀ = deepImbalance W j := by
  simp only [deepImbalance, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Key boundary matching identity:
`deepHorizStep W U j * W_jᵀ = W_{j+1}ᵀ * deepHorizStep W U (j+1) = S_{j+1}ᵀ U P_{j+1}ᵀ`. -/
lemma deepHorizStep_mul_transpose_eq
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R)
    (U : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) R)
    (j : Fin m) :
    deepHorizStep W U j.castSucc * (W j.castSucc)ᵀ =
      (W j.succ)ᵀ * deepHorizStep W U j.succ := by
  unfold deepHorizStep
  have hL :
      (suffixProd W j.castSucc.succ)ᵀ * U * (prefixProd W j.castSucc.castSucc)ᵀ * (W j.castSucc)ᵀ =
        (suffixProd W j.castSucc.succ)ᵀ * U * (prefixProd W j.castSucc.succ)ᵀ := by
    rw [prefixProd_succ, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hR :
      (W j.succ)ᵀ * ((suffixProd W j.succ.succ)ᵀ * U * (prefixProd W j.succ.castSucc)ᵀ) =
        (suffixProd W j.succ.castSucc)ᵀ * U * (prefixProd W j.succ.castSucc)ᵀ := by
    rw [suffixProd_castSucc, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hL, hR]

/-- Exact algebraic cancellation for `dC_j/dt = 0` along `deepHorizStep` over any `CommRing R`
and arbitrary rectangular widths (no rank or squareness assumptions). -/
theorem deepImbalance_tangent_deriv_eq_zero
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R)
    (U : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) R)
    (j : Fin m) :
    (deepHorizStep W U j.castSucc * (W j.castSucc)ᵀ +
        W j.castSucc * (deepHorizStep W U j.castSucc)ᵀ) -
      ((deepHorizStep W U j.succ)ᵀ * W j.succ +
        (W j.succ)ᵀ * deepHorizStep W U j.succ) = 0 := by
  have hm := deepHorizStep_mul_transpose_eq W U j
  have hmt : W j.castSucc * (deepHorizStep W U j.castSucc)ᵀ =
      (deepHorizStep W U j.succ)ᵀ * W j.succ := by
    have := congrArg Matrix.transpose hm
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this
  rw [hm, hmt, add_comm ((deepHorizStep W U j.succ)ᵀ * W j.succ), sub_self]

/-- General entrywise derivative of `deepImbalance` for arbitrary tangent velocities `W'`. -/
private lemma hasDerivAt_deepImbalance_of_deriv
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    (W : ℝ → DeepWeights dims ℝ) (W' : DeepWeights dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (W' k a b) t)
    (j : Fin m) (a b : Fin (dims j.castSucc.succ)) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b)
      (((W' j.castSucc * (W t j.castSucc)ᵀ + W t j.castSucc * (W' j.castSucc)ᵀ) -
        ((W' j.succ)ᵀ * W t j.succ + (W t j.succ)ᵀ * W' j.succ)) a b) t := by
  have h1 : HasDerivAt (fun τ => (W τ j.castSucc * (W τ j.castSucc)ᵀ) a b)
      ((W' j.castSucc * (W t j.castSucc)ᵀ + W t j.castSucc * (W' j.castSucc)ᵀ) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.castSucc.castSucc))))
      fun c _ => (hW j.castSucc a c).mul (hW j.castSucc b c)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  have h2 : HasDerivAt (fun τ => ((W τ j.succ)ᵀ * W τ j.succ) a b)
      (((W' j.succ)ᵀ * W t j.succ + (W t j.succ)ᵀ * W' j.succ) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.succ.succ))))
      fun c _ => (hW j.succ c a).mul (hW j.succ c b)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  exact h1.sub h2

/-- Pointwise conservation `d/dt C_j(t) = 0` along any depth-`L` horizontal gradient flow. -/
theorem hasDerivAt_deepImbalance_entry_eq_zero
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    (W : ℝ → DeepWeights dims ℝ)
    (U : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims j.castSucc.succ)) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b) 0 t := by
  refine (hasDerivAt_deepImbalance_of_deriv W (deepHorizStep (W t) U) t hW j a b).congr_deriv ?_
  have h0 := congrArg (fun M => M a b) (deepImbalance_tangent_deriv_eq_zero (W t) U j)
  simpa only [Matrix.zero_apply] using h0

/-- Conservation of every adjacent imbalance `C_j` on any open preconnected interval `s ⊆ ℝ`
for arbitrary time-varying costates `U(t)`. -/
theorem deepImbalance_const_of_horizFlow_open
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights dims ℝ)
    (U : ℝ → Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) (U t) k a b) t)
    (j : Fin m) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    deepImbalance (W t₁) j = deepImbalance (W t₂) j := by
  ext a b
  have hd : ∀ t ∈ s, HasDerivAt (fun τ => deepImbalance (W τ) j a b) 0 t :=
    fun t ht => hasDerivAt_deepImbalance_entry_eq_zero W (U t) t (hW t ht) j a b
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂

/-- Exact isotropic weight-decay ODE `Ċ_j = -2λ C_j` for every internal boundary `j : Fin m`. -/
theorem hasDerivAt_deepImbalance_weightDecay
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    (W : ℝ → DeepWeights dims ℝ)
    (U : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ) (lam t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b)
      (deepHorizStep (W t) U k a b - lam * W t k a b) t)
    (j : Fin m) (a b : Fin (dims j.castSucc.succ)) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b) (-2 * lam * deepImbalance (W t) j a b) t := by
  let W' : DeepWeights dims ℝ := fun k => deepHorizStep (W t) U k - lam • W t k
  have hW' : ∀ k x y, HasDerivAt (fun τ => W τ k x y) (W' k x y) t := by
    intro k x y
    simpa only [W', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hW k x y
  refine (hasDerivAt_deepImbalance_of_deriv W W' t hW' j a b).congr_deriv ?_
  have hc := congrArg (fun M => M a b) (deepImbalance_tangent_deriv_eq_zero (W t) U j)
  simp only [W', deepImbalance, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hc ⊢
  linear_combination hc

/-- Exponential balancing under isotropic weight decay for arbitrary depth `L = m + 1`:
`C_j(t) = exp(-2λ(t - t₀)) • C_j(t₀)`. -/
theorem deepImbalance_exp_decay_weightDecay_open
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights dims ℝ)
    (U : ℝ → Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ) (lam : ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b)
      (deepHorizStep (W t) (U t) k a b - lam * W t k a b) t)
    (j : Fin m) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    deepImbalance (W t) j = Real.exp (-2 * lam * (t - t₀)) • deepImbalance (W t₀) j := by
  ext a b
  let f : ℝ → ℝ := fun τ => Real.exp (2 * lam * (τ - t₀)) * deepImbalance (W τ) j a b
  have hdf : ∀ τ ∈ s, HasDerivAt f 0 τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun u => Real.exp (2 * lam * (u - t₀)))
        (Real.exp (2 * lam * (τ - t₀)) * (2 * lam)) τ := by
      have hlin : HasDerivAt (fun u => 2 * lam * (u - t₀)) (2 * lam) τ := by
        simpa using ((hasDerivAt_id τ).sub_const t₀).const_mul (2 * lam)
      exact (Real.hasDerivAt_exp _).comp τ hlin
    have hC := hasDerivAt_deepImbalance_weightDecay W (U τ) lam τ (hW τ hτ) j a b
    refine (hexp.mul hC).congr_deriv ?_
    ring
  have hconst : f t = f t₀ :=
    hs.is_const_of_deriv_eq_zero hs'
      (fun τ hτ => (hdf τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hdf τ hτ).deriv) ht ht₀
  have hmul : Real.exp (-2 * lam * (t - t₀)) * f t =
      Real.exp (-2 * lam * (t - t₀)) * f t₀ := congrArg _ hconst
  have hlhs : Real.exp (-2 * lam * (t - t₀)) * f t = deepImbalance (W t) j a b := by
    dsimp only [f]
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -2 * lam * (t - t₀) + 2 * lam * (t - t₀) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-2 * lam * (t - t₀)) * f t₀ =
      Real.exp (-2 * lam * (t - t₀)) * deepImbalance (W t₀) j a b := by
    dsimp only [f]
    simp
  rw [hlhs, hrhs] at hmul
  simpa only [Matrix.smul_apply, smul_eq_mul] using hmul

/-- Under layer-wise differential learning rates `η : Fin (m + 1) → ℝ`, the rescaled imbalance
`η_{j+1} W_j W_jᵀ - η_j W_{j+1}ᵀ W_{j+1}` has zero derivative. -/
theorem hasDerivAt_deepRescaledImbalance_eq_zero
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights dims ℝ)
    (U : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (η k * deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims j.castSucc.succ)) :
    HasDerivAt (fun τ => deepRescaledImbalance η (W τ) j a b) 0 t := by
  let W' : DeepWeights dims ℝ := fun k => η k • deepHorizStep (W t) U k
  have hW' : ∀ k x y, HasDerivAt (fun τ => W τ k x y) (W' k x y) t := by
    intro k x y
    simpa only [W', Matrix.smul_apply, smul_eq_mul] using hW k x y
  have h1 : HasDerivAt (fun τ => (W τ j.castSucc * (W τ j.castSucc)ᵀ) a b)
      ((W' j.castSucc * (W t j.castSucc)ᵀ + W t j.castSucc * (W' j.castSucc)ᵀ) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.castSucc.castSucc))))
      fun c _ => (hW' j.castSucc a c).mul (hW' j.castSucc b c)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  have h2 : HasDerivAt (fun τ => ((W τ j.succ)ᵀ * W τ j.succ) a b)
      (((W' j.succ)ᵀ * W t j.succ + (W t j.succ)ᵀ * W' j.succ) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.succ.succ))))
      fun c _ => (hW' j.succ c a).mul (hW' j.succ c b)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  refine ((h1.const_mul (η j.succ)).sub (h2.const_mul (η j.castSucc))).congr_deriv ?_
  have hc := congrArg (fun M => M a b) (deepImbalance_tangent_deriv_eq_zero (W t) U j)
  simp only [W', Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hc ⊢
  linear_combination (η j.succ * η j.castSucc) * hc

/-- Conservation of every rescaled imbalance `η_{j+1} W_j W_jᵀ - η_j W_{j+1}ᵀ W_{j+1}` under
layer-wise differential learning rates on any open preconnected `s ⊆ ℝ`. -/
theorem deepRescaledImbalance_const_diffLR_open
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights dims ℝ)
    (U : ℝ → Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b)
      (η k * deepHorizStep (W t) (U t) k a b) t)
    (j : Fin m) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    deepRescaledImbalance η (W t₁) j = deepRescaledImbalance η (W t₂) j := by
  ext a b
  have hd : ∀ t ∈ s, HasDerivAt (fun τ => deepRescaledImbalance η (W τ) j a b) 0 t :=
    fun t ht => hasDerivAt_deepRescaledImbalance_eq_zero η W (U t) t (hW t ht) j a b
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂

/-- Exact drift of the unweighted imbalance `C_j` under layer-wise differential learning rates:
`Ċ_j = (η_j - η_{j+1})(M_j + M_jᵀ)` where `M_j = deepHorizStep W U j * W_jᵀ`. -/
theorem hasDerivAt_deepImbalance_diffLR
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights dims ℝ)
    (U : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (η k * deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims j.castSucc.succ)) :
    let M := deepHorizStep (W t) U j.castSucc * (W t j.castSucc)ᵀ
    HasDerivAt (fun τ => deepImbalance (W τ) j a b)
      ((η j.castSucc - η j.succ) * (M + Mᵀ) a b) t := by
  intro M
  let W' : DeepWeights dims ℝ := fun k => η k • deepHorizStep (W t) U k
  have hW' : ∀ k x y, HasDerivAt (fun τ => W τ k x y) (W' k x y) t := by
    intro k x y
    simpa only [W', Matrix.smul_apply, smul_eq_mul] using hW k x y
  refine (hasDerivAt_deepImbalance_of_deriv W W' t hW' j a b).congr_deriv ?_
  have hm := deepHorizStep_mul_transpose_eq (W t) U j
  have hmt : W t j.castSucc * (deepHorizStep (W t) U j.castSucc)ᵀ =
      (deepHorizStep (W t) U j.succ)ᵀ * W t j.succ := by
    have := congrArg Matrix.transpose hm
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this
  have hMt : Mᵀ = W t j.castSucc * (deepHorizStep (W t) U j.castSucc)ᵀ := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hma := congrArg (fun X => X a b) hm
  have hmta := congrArg (fun X => X a b) hmt
  have hMta := congrArg (fun X => X a b) hMt
  simp only [W', M, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hma hmta hMta ⊢
  rw [← hma, ← hmta, hMta]
  ring

/-- Single-boundary orthogonal gauge (`W_j ↦ Q W_j`, `W_{j+1} ↦ W_{j+1} Qᵀ` for `Q ∈ O(d₁)`)
preserves the factor product `W_{j+1} W_j`, conjugates the imbalance `C_j ↦ Q C_j Qᵀ`,
and preserves exact balance (`C_j' = 0 ↔ C_j = 0`). -/
theorem orthogonal_gauge_pair_invariance
    {d₀ d₁ d₂ : ℕ} {R : Type*} [CommRing R]
    (W₀ : Matrix (Fin d₁) (Fin d₀) R) (W₁ : Matrix (Fin d₂) (Fin d₁) R)
    (Q : Matrix (Fin d₁) (Fin d₁) R) (hQtQ : Qᵀ * Q = 1) :
    (W₁ * Qᵀ) * (Q * W₀) = W₁ * W₀ ∧
      (Q * W₀) * (Q * W₀)ᵀ - (W₁ * Qᵀ)ᵀ * (W₁ * Qᵀ) =
        Q * (W₀ * W₀ᵀ - W₁ᵀ * W₁) * Qᵀ ∧
      ((Q * W₀) * (Q * W₀)ᵀ - (W₁ * Qᵀ)ᵀ * (W₁ * Qᵀ) = 0 ↔
        W₀ * W₀ᵀ - W₁ᵀ * W₁ = 0) := by
  have hconj : (Q * W₀) * (Q * W₀)ᵀ - (W₁ * Qᵀ)ᵀ * (W₁ * Qᵀ) =
      Q * (W₀ * W₀ᵀ - W₁ᵀ * W₁) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  refine ⟨?_, hconj, ?_⟩
  · calc (W₁ * Qᵀ) * (Q * W₀)
        = W₁ * (Qᵀ * Q) * W₀ := by simp only [Matrix.mul_assoc]
      _ = W₁ * W₀ := by rw [hQtQ, Matrix.mul_one]
  · rw [hconj]
    constructor
    · intro h
      have h1 := congrArg (fun M => Qᵀ * M * Q) h
      simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
      calc W₀ * W₀ᵀ - W₁ᵀ * W₁
          = (Qᵀ * Q) * (W₀ * W₀ᵀ - W₁ᵀ * W₁) * (Qᵀ * Q) := by
              rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Q * (W₀ * W₀ᵀ - W₁ᵀ * W₁) * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
        _ = 0 := h1
    · intro h
      rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-! ### 3. Balanced Gram-Power Law & Closed End-to-End ODE (Arora-Cohen-Hazan 2018) -/

private lemma mul_pow_mul {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (A : Matrix α β R) (B : Matrix β α R) :
    ∀ n : ℕ, A * (B * A) ^ n * B = (A * B) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      calc A * ((B * A) ^ n * (B * A)) * B
          = (A * (B * A) ^ n * B) * (A * B) := by simp only [Matrix.mul_assoc]
        _ = (A * B) ^ (n + 1) * (A * B) := by rw [mul_pow_mul A B n]

/-- Combined prefix Gram-power & intertwiner induction under exact adjacent balance `∀ j, C_j = 0`. -/
private lemma prefixProd_gram_all_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : Fin (m + 1)) :
    prefixProd W k.succ * (prefixProd W k.succ)ᵀ = (W k * (W k)ᵀ) ^ (k.val + 1) ∧
    (prefixProd W k.succ)ᵀ * prefixProd W k.succ = ((W 0)ᵀ * W 0) ^ (k.val + 1) ∧
    (prefixProd W k.succ)ᵀ * (W k * (W k)ᵀ) = ((W 0)ᵀ * W 0) * (prefixProd W k.succ)ᵀ := by
  induction k using Fin.induction with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [pow_one]
      · simp [pow_one]
      · simp [Matrix.mul_assoc]
  | succ j ih =>
      rcases ih with ⟨ihL, ihR, ihI⟩
      have hj : W j.castSucc * (W j.castSucc)ᵀ = (W j.succ)ᵀ * W j.succ :=
        sub_eq_zero.mp (hbal j)
      have hp : prefixProd W j.succ.succ = W j.succ * prefixProd W j.castSucc.succ := by
        rw [prefixProd_succ]
      refine ⟨?_, ?_, ?_⟩
      · rw [hp, Matrix.transpose_mul]
        calc W j.succ * prefixProd W j.castSucc.succ *
              ((prefixProd W j.castSucc.succ)ᵀ * (W j.succ)ᵀ)
            = W j.succ * (prefixProd W j.castSucc.succ * (prefixProd W j.castSucc.succ)ᵀ) *
                (W j.succ)ᵀ := by simp only [Matrix.mul_assoc]
          _ = W j.succ * (W j.castSucc * (W j.castSucc)ᵀ) ^ (j.castSucc.val + 1) * (W j.succ)ᵀ := by
                rw [ihL]
          _ = W j.succ * ((W j.succ)ᵀ * W j.succ) ^ (j.castSucc.val + 1) * (W j.succ)ᵀ := by
                rw [hj]
          _ = (W j.succ * (W j.succ)ᵀ) ^ (j.succ.val + 1) := by
                simpa only [Fin.val_castSucc, Fin.val_succ] using
                  mul_pow_mul (W j.succ) (W j.succ)ᵀ (j.val + 1)
      · rw [hp, Matrix.transpose_mul]
        calc (prefixProd W j.castSucc.succ)ᵀ * (W j.succ)ᵀ *
              (W j.succ * prefixProd W j.castSucc.succ)
            = (prefixProd W j.castSucc.succ)ᵀ * ((W j.succ)ᵀ * W j.succ) *
                prefixProd W j.castSucc.succ := by simp only [Matrix.mul_assoc]
          _ = (prefixProd W j.castSucc.succ)ᵀ * (W j.castSucc * (W j.castSucc)ᵀ) *
                prefixProd W j.castSucc.succ := by rw [← hj]
          _ = ((W 0)ᵀ * W 0) * ((prefixProd W j.castSucc.succ)ᵀ *
                prefixProd W j.castSucc.succ) := by
                rw [ihI, Matrix.mul_assoc]
          _ = ((W 0)ᵀ * W 0) * ((W 0)ᵀ * W 0) ^ (j.castSucc.val + 1) := by rw [ihR]
          _ = ((W 0)ᵀ * W 0) ^ (j.succ.val + 1) := by
                rw [← pow_succ']
                rfl
      · rw [hp, Matrix.transpose_mul]
        calc (prefixProd W j.castSucc.succ)ᵀ * (W j.succ)ᵀ * (W j.succ * (W j.succ)ᵀ)
            = (prefixProd W j.castSucc.succ)ᵀ * ((W j.succ)ᵀ * W j.succ) * (W j.succ)ᵀ := by
                simp only [Matrix.mul_assoc]
          _ = (prefixProd W j.castSucc.succ)ᵀ * (W j.castSucc * (W j.castSucc)ᵀ) * (W j.succ)ᵀ := by
                rw [← hj]
          _ = ((W 0)ᵀ * W 0) * ((prefixProd W j.castSucc.succ)ᵀ * (W j.succ)ᵀ) := by
                rw [ihI, Matrix.mul_assoc]

/-- Prefix Gram-power law (left): `P_{k+1} P_{k+1}ᵀ = (W_k W_kᵀ)^{k+1}`. -/
theorem prefixProd_gram_left_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : Fin (m + 1)) :
    prefixProd W k.succ * (prefixProd W k.succ)ᵀ = (W k * (W k)ᵀ) ^ (k.val + 1) :=
  (prefixProd_gram_all_balanced W hbal k).1

/-- Prefix Gram-power law (right): `P_{k+1}ᵀ P_{k+1} = (W_0ᵀ W_0)^{k+1}`. -/
theorem prefixProd_gram_right_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : Fin (m + 1)) :
    (prefixProd W k.succ)ᵀ * prefixProd W k.succ = ((W 0)ᵀ * W 0) ^ (k.val + 1) :=
  (prefixProd_gram_all_balanced W hbal k).2.1

/-- Combined suffix Gram-power & intertwiner induction under exact adjacent balance `∀ j, C_j = 0`. -/
private lemma suffixProd_gram_all_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : Fin (m + 1)) :
    suffixProd W k.castSucc * (suffixProd W k.castSucc)ᵀ =
      (W (Fin.last m) * (W (Fin.last m))ᵀ) ^ (m + 1 - k.val) ∧
    (suffixProd W k.castSucc)ᵀ * suffixProd W k.castSucc =
      ((W k)ᵀ * W k) ^ (m + 1 - k.val) ∧
    suffixProd W k.castSucc * ((W k)ᵀ * W k) =
      (W (Fin.last m) * (W (Fin.last m))ᵀ) * suffixProd W k.castSucc := by
  induction k using Fin.reverseInduction with
  | last =>
      refine ⟨?_, ?_, ?_⟩
      · simp [Fin.val_last]
      · simp [Fin.val_last]
      · simp [Matrix.mul_assoc]
  | cast j ih =>
      rcases ih with ⟨ihL, ihR, ihI⟩
      have hj : W j.castSucc * (W j.castSucc)ᵀ = (W j.succ)ᵀ * W j.succ :=
        sub_eq_zero.mp (hbal j)
      have hs : suffixProd W j.castSucc.castSucc = suffixProd W j.succ.castSucc * W j.castSucc := by
        rw [suffixProd_castSucc]
      have hexp : m + 1 - j.castSucc.val = (m + 1 - j.succ.val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hs, Matrix.transpose_mul]
        calc suffixProd W j.succ.castSucc * W j.castSucc *
              ((W j.castSucc)ᵀ * (suffixProd W j.succ.castSucc)ᵀ)
            = suffixProd W j.succ.castSucc * (W j.castSucc * (W j.castSucc)ᵀ) *
                (suffixProd W j.succ.castSucc)ᵀ := by simp only [Matrix.mul_assoc]
          _ = suffixProd W j.succ.castSucc * ((W j.succ)ᵀ * W j.succ) *
                (suffixProd W j.succ.castSucc)ᵀ := by rw [hj]
          _ = (W (Fin.last m) * (W (Fin.last m))ᵀ) *
                (suffixProd W j.succ.castSucc * (suffixProd W j.succ.castSucc)ᵀ) := by
                rw [ihI, Matrix.mul_assoc]
          _ = (W (Fin.last m) * (W (Fin.last m))ᵀ) *
                (W (Fin.last m) * (W (Fin.last m))ᵀ) ^ (m + 1 - j.succ.val) := by rw [ihL]
          _ = (W (Fin.last m) * (W (Fin.last m))ᵀ) ^ (m + 1 - j.castSucc.val) := by
                rw [hexp, pow_succ']
      · rw [hs, Matrix.transpose_mul]
        calc (W j.castSucc)ᵀ * (suffixProd W j.succ.castSucc)ᵀ *
              (suffixProd W j.succ.castSucc * W j.castSucc)
            = (W j.castSucc)ᵀ * ((suffixProd W j.succ.castSucc)ᵀ * suffixProd W j.succ.castSucc) *
                W j.castSucc := by simp only [Matrix.mul_assoc]
          _ = (W j.castSucc)ᵀ * ((W j.succ)ᵀ * W j.succ) ^ (m + 1 - j.succ.val) *
                W j.castSucc := by rw [ihR]
          _ = (W j.castSucc)ᵀ * (W j.castSucc * (W j.castSucc)ᵀ) ^ (m + 1 - j.succ.val) *
                W j.castSucc := by rw [← hj]
          _ = ((W j.castSucc)ᵀ * W j.castSucc) ^ (m + 1 - j.castSucc.val) := by
                rw [hexp]
                exact mul_pow_mul (W j.castSucc)ᵀ (W j.castSucc) (m + 1 - j.succ.val)
      · rw [hs]
        calc suffixProd W j.succ.castSucc * W j.castSucc * ((W j.castSucc)ᵀ * W j.castSucc)
            = suffixProd W j.succ.castSucc * (W j.castSucc * (W j.castSucc)ᵀ) * W j.castSucc := by
                simp only [Matrix.mul_assoc]
          _ = suffixProd W j.succ.castSucc * ((W j.succ)ᵀ * W j.succ) * W j.castSucc := by rw [hj]
          _ = (W (Fin.last m) * (W (Fin.last m))ᵀ) *
                (suffixProd W j.succ.castSucc * W j.castSucc) := by
                rw [ihI, Matrix.mul_assoc]

/-- Suffix Gram-power law (left): `S_k S_kᵀ = (W_{L-1} W_{L-1}ᵀ)^{L - k}`. -/
theorem suffixProd_gram_left_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : Fin (m + 1)) :
    suffixProd W k.castSucc * (suffixProd W k.castSucc)ᵀ =
      (W (Fin.last m) * (W (Fin.last m))ᵀ) ^ (m + 1 - k.val) :=
  (suffixProd_gram_all_balanced W hbal k).1

/-- Suffix Gram-power law (right): `S_kᵀ S_k = (W_kᵀ W_k)^{L - k}`. -/
theorem suffixProd_gram_right_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : Fin (m + 1)) :
    (suffixProd W k.castSucc)ᵀ * suffixProd W k.castSucc =
      ((W k)ᵀ * W k) ^ (m + 1 - k.val) :=
  (suffixProd_gram_all_balanced W hbal k).2.1

/-- End-to-end Gram-power identities for a balanced depth-`L` (`L = m + 1`) linear network:
`P Pᵀ = G_L^L` and `Pᵀ P = G_R^L`. -/
theorem deepRealize_gram_powers_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0) :
    let G_L := W (Fin.last m) * (W (Fin.last m))ᵀ
    let G_R := (W 0)ᵀ * W 0
    deepRealize W * (deepRealize W)ᵀ = G_L ^ (m + 1) ∧
    (deepRealize W)ᵀ * deepRealize W = G_R ^ (m + 1) := by
  constructor
  · have h := prefixProd_gram_left_balanced W hbal (Fin.last m)
    simpa only [Fin.succ_last, prefixProd_last, Fin.val_last] using h
  · have h := prefixProd_gram_right_balanced W hbal (Fin.last m)
    simpa only [Fin.succ_last, prefixProd_last, Fin.val_last] using h

/-- **Exact Balanced Deep Linear E2E Tangent Law (Arora-Cohen-Hazan 2018)**:
`DΦ(W)[DΦ(W)* U] = ∑_{k=0}^{m} G_L^{m - k} U G_R^{k}`. -/
theorem deepE2E_tangent_balanced
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (U : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) R) :
    let G_L := W (Fin.last m) * (W (Fin.last m))ᵀ
    let G_R := (W 0)ᵀ * W 0
    deepDRealize W (deepHorizStep W U) =
      ∑ k : Fin (m + 1), G_L ^ (m - k.val) * U * G_R ^ k.val := by
  intro G_L G_R
  unfold deepDRealize deepHorizStep
  refine Finset.sum_congr rfl fun k _ => ?_
  have hS : suffixProd W k.succ * (suffixProd W k.succ)ᵀ = G_L ^ (m - k.val) := by
    cases k using Fin.lastCases with
    | last => simp [G_L]
    | cast j =>
        have h := suffixProd_gram_left_balanced W hbal j.succ
        have hexp : m + 1 - j.succ.val = m - j.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        simpa only [hexp, G_L] using h
  have hP : (prefixProd W k.castSucc)ᵀ * prefixProd W k.castSucc = G_R ^ k.val := by
    cases k using Fin.cases with
    | zero => simp [G_R]
    | succ j =>
        have h := prefixProd_gram_right_balanced W hbal j.castSucc
        simpa only [Fin.val_castSucc, G_R] using h
  calc suffixProd W k.succ * ((suffixProd W k.succ)ᵀ * U * (prefixProd W k.castSucc)ᵀ) *
        prefixProd W k.castSucc
      = (suffixProd W k.succ * (suffixProd W k.succ)ᵀ) * U *
          ((prefixProd W k.castSucc)ᵀ * prefixProd W k.castSucc) := by simp only [Matrix.mul_assoc]
    _ = G_L ^ (m - k.val) * U * G_R ^ k.val := by rw [hS, hP]

/-- Exact real-calculus end-to-end ODE along any balanced horizontal flow on an open preconnected
time interval `s ⊆ ℝ`: initial balance `∀ j, C_j(t₀) = 0` persists for all `t ∈ s`, so
`Ṗ(t) = ∑_{k=0}^{m} G_L(t)^{m - k} U(t) G_R(t)^{k}` with `G_L(t)^{m+1} = P(t) P(t)ᵀ` and
`G_R(t)^{m+1} = P(t)ᵀ P(t)`. -/
theorem hasDerivAt_deepRealize_balanced_entry
    {m : ℕ} {dims : Fin (m + 2) → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights dims ℝ)
    (U : ℝ → Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) (U t) k a b) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hbal₀ : ∀ j : Fin m, deepImbalance (W t₀) j = 0)
    (a : Fin (dims (Fin.last (m + 1)))) (b : Fin (dims 0)) :
    let G_L := W t (Fin.last m) * (W t (Fin.last m))ᵀ
    let G_R := (W t 0)ᵀ * W t 0
    HasDerivAt (fun τ => deepRealize (W τ) a b)
      ((∑ k : Fin (m + 1), G_L ^ (m - k.val) * U t * G_R ^ k.val) a b) t ∧
    deepRealize (W t) * (deepRealize (W t))ᵀ = G_L ^ (m + 1) ∧
    (deepRealize (W t))ᵀ * deepRealize (W t) = G_R ^ (m + 1) := by
  have hbalt : ∀ j : Fin m, deepImbalance (W t) j = 0 := fun j => by
    rw [deepImbalance_const_of_horizFlow_open hs hs' W U hW j ht ht₀, hbal₀ j]
  have hd := hasDerivAt_deepRealize_entry W (deepHorizStep (W t) (U t)) t (hW t ht) a b
  rw [deepE2E_tangent_balanced (W t) hbalt (U t)] at hd
  exact ⟨hd, deepRealize_gram_powers_balanced (W t) hbalt⟩

/-- Balanced depth-`L` NTK quadratic form:
`K_W^{(2)}(U, V) = ∑_{k=0}^{m} ⟨U, G_L^{m - k} V G_R^{k}⟩_F`. -/
theorem deepNTK2_balanced_eq
    {m : ℕ} {dims : Fin (m + 2) → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (U V : Matrix (Fin (dims (Fin.last (m + 1)))) (Fin (dims 0)) R) :
    let G_L := W (Fin.last m) * (W (Fin.last m))ᵀ
    let G_R := (W 0)ᵀ * W 0
    deepNTK2 W U V =
      ∑ k : Fin (m + 1), frobInner U (G_L ^ (m - k.val) * V * G_R ^ k.val) := by
  intro G_L G_R
  rw [← deepRealize_adjoint W (deepHorizStep W V) U, deepE2E_tangent_balanced W hbal V]
  unfold frobInner
  rw [Matrix.mul_sum, Matrix.trace_sum]

/-! ### 4. Scalar Depth-Conditioned NTK, 3-Layer Non-Diagonal Witnesses & Counterexamples -/

/-- For a balanced `L`-layer (`L = m + 1`) scalar network `W_k = [[r]]` with `r > 0`,
`Φ(W) = [[r^L]]` and `K_W^{(2)}(1, 1) = L * r^{2m} = L * p^{2 - 2/L}` where `p = r^L`. -/
theorem deep_scalar_balanced_ntk (m : ℕ) (r : ℝ) (hr : 0 < r) :
    let dims : Fin (m + 2) → ℕ := fun _ => 1
    let W : DeepWeights dims ℝ := fun _ => ![![r]]
    let U : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
    let p : ℝ := r ^ (m + 1)
    deepRealize W = ![![p]] ∧
    deepNTK2 W U U = (m + 1 : ℝ) * r ^ (2 * m) ∧
    deepNTK2 W U U = (m + 1 : ℝ) * p ^ (2 - 2 / (m + 1 : ℝ)) := by
  intro dims W U p
  have hbal : ∀ j : Fin m, deepImbalance W j = 0 := by
    intro j
    ext a b
    fin_cases a; fin_cases b
    simp [deepImbalance, W, Matrix.mul_apply]
  have hP : ∀ i : Fin (m + 2), prefixProd W i = ![![r ^ i.val]] := by
    intro i
    induction i using Fin.induction with
    | zero =>
        ext a b; fin_cases a; fin_cases b
        simp [prefixProd_zero]
    | succ k ih =>
        ext a b; fin_cases a; fin_cases b
        rw [prefixProd_succ, ih]
        simp [W, Matrix.mul_apply, pow_succ']
  have hreal : deepRealize W = ![![p]] := by
    rw [← prefixProd_last, hP (Fin.last (m + 1))]
    simp [p, Fin.val_last]
  have hG : W (Fin.last m) * (W (Fin.last m))ᵀ = ![![r ^ 2]] ∧
      (W 0)ᵀ * W 0 = ![![r ^ 2]] := by
    constructor <;> (ext a b; fin_cases a; fin_cases b; simp [W, Matrix.mul_apply, sq])
  have hpow : ∀ n : ℕ, (![![r ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ) ^ n = ![![r ^ (2 * n)]] := by
    intro n
    induction n with
    | zero =>
        ext a b; fin_cases a; fin_cases b; simp
    | succ n ih =>
        rw [pow_succ, ih]
        ext a b; fin_cases a; fin_cases b
        simp [Matrix.mul_apply, ← pow_add, mul_add]
  have hntk : deepNTK2 W U U = (m + 1 : ℝ) * r ^ (2 * m) := by
    rw [deepNTK2_balanced_eq W hbal U U, hG.1, hG.2]
    have hterm : ∀ k : Fin (m + 1),
        frobInner U ((![![r ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ) ^ (m - k.val) * U *
          (![![r ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ) ^ k.val) = r ^ (2 * m) := by
      intro k
      rw [hpow (m - k.val), hpow k.val]
      simp [frobInner, U, Matrix.trace, Matrix.mul_apply, ← pow_add]
      congr 1
      omega
    simp [hterm]
  have hne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hrpow : p ^ (2 - 2 / (m + 1 : ℝ)) = r ^ (2 * m) := by
    have h1 : p = r ^ (m + 1 : ℝ) := by
      simp [p, Real.rpow_natCast]
    rw [h1, ← Real.rpow_mul hr.le]
    have hexp : (m + 1 : ℝ) * (2 - 2 / (m + 1 : ℝ)) = (2 * m : ℕ) := by
      field_simp [hne]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  exact ⟨hreal, hntk, by rw [hntk, hrpow]⟩

/-- **Non-vacuous 3-Layer Dense Non-Diagonal Balanced Witness**:
Using the orthogonal `3-4-5` rotation `Q = (1/5)[[3,-4],[4,3]]` and `D = diag(2, 1)`, set
`W_0 = D`, `W_1 = Q D`, `W_2 = D Qᵀ`. All layers are full-rank, `W_1` and `W_2` are dense
non-diagonal, yet `C_0 = C_1 = 0`, `P = diag(8, 1)`, `P Pᵀ = G_L³`, `Ṗ(U)_{0,1} = 21`,
and `K^{(2)}(U, U) = 69 > 0` for `U = [[1, 1], [0, 0]]`. -/
theorem deep3_balanced_witness :
    let dims : Fin 4 → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![(3 : ℝ) / 5, -4 / 5], ![4 / 5, 3 / 5]]
    let W : DeepWeights dims ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => D
      | ⟨1, _⟩ => Q * D
      | ⟨2, _⟩ => D * Qᵀ
    let U : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    let G_L := W (Fin.last 2) * (W (Fin.last 2))ᵀ
    (∀ j : Fin 2, deepImbalance W j = 0) ∧
    deepRealize W = ![![8, 0], ![0, 1]] ∧
    deepRealize W * (deepRealize W)ᵀ = G_L ^ 3 ∧
    deepDRealize W (deepHorizStep W U) 0 1 = 21 ∧
    deepNTK2 W U U = 69 := by
  intro dims D Q W U G_L
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hbal : ∀ j : Fin 2, deepImbalance W j = 0 := by
    intro j
    fin_cases j
    · change D * Dᵀ - (Q * D)ᵀ * (Q * D) = 0
      have h1 : (Q * D)ᵀ * (Q * D) = Dᵀ * D := by
        calc (Q * D)ᵀ * (Q * D) = Dᵀ * (Qᵀ * Q) * D := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Dᵀ * D := by rw [hQtQ, Matrix.mul_one]
      rw [h1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · change (Q * D) * (Q * D)ᵀ - (D * Qᵀ)ᵀ * (D * Qᵀ) = 0
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hDtD : Dᵀ * D = D * Dᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← Matrix.mul_assoc Dᵀ D Qᵀ, hDtD, Matrix.mul_assoc D Dᵀ Qᵀ, sub_self]
  have hreal : deepRealize W = ![![8, 0], ![0, 1]] := by
    have hprod : deepRealize W = W 2 * W 1 * W 0 := by
      calc deepRealize W = suffixProd W (0 : Fin 3).castSucc := rfl
        _ = suffixProd W (1 : Fin 3).castSucc * W 0 := suffixProd_castSucc W 0
        _ = suffixProd W (2 : Fin 3).castSucc * W 1 * W 0 := by rw [suffixProd_castSucc W 1]
        _ = suffixProd W (Fin.last 3) * W 2 * W 1 * W 0 := by rw [suffixProd_castSucc W 2]
        _ = W 2 * W 1 * W 0 := by rw [suffixProd_last, Matrix.one_mul]
    rw [hprod]
    change (D * Qᵀ) * (Q * D) * D = ![![8, 0], ![0, 1]]
    calc (D * Qᵀ) * (Q * D) * D
        = D * (Qᵀ * Q) * D * D := by simp only [Matrix.mul_assoc]
      _ = D * D * D := by rw [hQtQ, Matrix.mul_one]
      _ = ![![8, 0], ![0, 1]] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hgram : deepRealize W * (deepRealize W)ᵀ = G_L ^ 3 :=
    (deepRealize_gram_powers_balanced W hbal).1
  have hGL : G_L = ![![4, 0], ![0, 1]] := by
    change (D * Qᵀ) * (D * Qᵀ)ᵀ = ![![4, 0], ![0, 1]]
    calc (D * Qᵀ) * (D * Qᵀ)ᵀ
        = D * (Qᵀ * Q) * Dᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D * Dᵀ := by rw [hQtQ, Matrix.mul_one]
      _ = ![![4, 0], ![0, 1]] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hGR : (W 0)ᵀ * W 0 = ![![4, 0], ![0, 1]] := by
    change Dᵀ * D = ![![4, 0], ![0, 1]]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have htan : deepDRealize W (deepHorizStep W U) = ![![48, 21], ![0, 0]] := by
    rw [deepE2E_tangent_balanced W hbal U, hGL, hGR]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, U, Matrix.mul_apply, Fin.sum_univ_two, pow_zero, pow_one, pow_two] <;>
      norm_num
  have h01 : deepDRealize W (deepHorizStep W U) 0 1 = 21 := by
    rw [htan]; norm_num
  have hntk : deepNTK2 W U U = 69 := by
    rw [← deepRealize_adjoint W (deepHorizStep W U) U, htan]
    simp [frobInner, U, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hbal, hreal, hgram, h01, hntk⟩

/-- Counterexample showing exact balance is necessary for the Gram-power law:
scaling `W_1` by `2` breaks `C_0 = 0` and breaks `P Pᵀ = G_L³`. -/
theorem deep3_unbalanced_breaks_gram_law :
    let dims : Fin 4 → ℕ := fun _ => 2
    let W : DeepWeights dims ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => ![![2, 0], ![0, 1]]
      | ⟨1, _⟩ => ![![4, 0], ![0, 2]]
      | ⟨2, _⟩ => ![![2, 0], ![0, 1]]
    let G_L := W (Fin.last 2) * (W (Fin.last 2))ᵀ
    deepImbalance W 0 ≠ 0 ∧ deepRealize W * (deepRealize W)ᵀ ≠ G_L ^ 3 := by
  intro dims W G_L
  constructor
  · intro h
    have h00 := congrArg (fun M => M 0 0) h
    simp [deepImbalance, W, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  · intro h
    have hprod : deepRealize W = W 2 * W 1 * W 0 := by
      calc deepRealize W = suffixProd W (0 : Fin 3).castSucc := rfl
        _ = suffixProd W (1 : Fin 3).castSucc * W 0 := suffixProd_castSucc W 0
        _ = suffixProd W (2 : Fin 3).castSucc * W 1 * W 0 := by rw [suffixProd_castSucc W 1]
        _ = suffixProd W (Fin.last 3) * W 2 * W 1 * W 0 := by rw [suffixProd_castSucc W 2]
        _ = W 2 * W 1 * W 0 := by rw [suffixProd_last, Matrix.one_mul]
    rw [hprod] at h
    have h00 := congrArg (fun M => M 0 0) h
    simp [G_L, W, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] at h00
    norm_num at h00

/-- Counterexample showing differential learning rates break unweighted balance in a 3-layer network:
`η = ![1, 2, 1]` at `W_k = I₂`, `U = I₂` gives `Ċ_0(0) = -2 I₂ ≠ 0`. -/
theorem deep3_diffLR_breaks_imbalance :
    let dims : Fin 4 → ℕ := fun _ => 2
    let η : Fin 3 → ℝ := ![1, 2, 1]
    let W : ℝ → DeepWeights dims ℝ := fun t k =>
      (1 + η k * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    HasDerivAt (fun τ => deepImbalance (W τ) 0 0 0) (-2) 0 := by
  intro dims η W U
  have hW0 : ∀ k : Fin 3, W 0 k = 1 := fun k => by simp [W]
  have hS : ∀ i : Fin 4, suffixProd (W 0) i = 1 := by
    intro i
    induction i using Fin.reverseInduction with
    | last => exact suffixProd_last (W 0)
    | cast j ih => rw [suffixProd_castSucc, ih, hW0 j, Matrix.mul_one]
  have hP : ∀ i : Fin 4, prefixProd (W 0) i = 1 := by
    intro i
    induction i using Fin.induction with
    | zero => exact prefixProd_zero (W 0)
    | succ j ih => rw [prefixProd_succ, ih, hW0 j, Matrix.mul_one]
  have hstep : ∀ k : Fin 3, deepHorizStep (W 0) U k = 1 := by
    intro k
    simp [deepHorizStep, hS, hP, U]
  have hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (η k * deepHorizStep (W 0) U k a b) 0 := by
    intro k a b
    rw [hstep k]
    have hlin : HasDerivAt (fun τ => (1 + η k * τ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b)
        (η k * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (η k)).const_add 1).mul_const
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b)
    simpa only [W, Matrix.smul_apply, smul_eq_mul] using hlin
  have hd := hasDerivAt_deepImbalance_diffLR η W U 0 hW 0 0 0
  refine hd.congr_deriv ?_
  simp [η, hstep, hW0, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

end TheoryLab.NNSubRiemannian
