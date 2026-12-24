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
**arbitrary rectangular layer widths `dims : ℕ → ℕ`**:

1. **General Realization, Adjoint & Exact Derivative**:
   - `DeepWeights L dims R`: tuple of matrices `W k : Matrix (Fin (dims (k.val + 1))) (Fin (dims k.val)) R`.
   - `prefixProd W i hi = W_{i-1} ⋯ W_0`, `suffixProd W i hi = W_{L-1} ⋯ W_i`, `deepRealize W = W_{L-1} ⋯ W_0`.
   - `deepRealize_adjoint`: `deepHorizStep W U k = (S_{k+1})ᵀ U (P_k)ᵀ` is the exact Frobenius adjoint
     of `deepDRealize W δW = ∑ k, S_{k+1} δW_k P_k` over any `CommRing R`.
   - `hasDerivAt_deepRealize_entry`: exact entrywise real calculus derivative of `deepRealize (W τ)`.
   - `orthogonal_gauge_pair_invariance`: inserting `Q ∈ O(d₁)` between adjacent layers preserves
     `W_{j+1} W_j`, conjugates `C_j ↦ Q C_j Qᵀ`, and preserves exact balance (`C_j' = 0 ↔ C_j = 0`).
2. **Exact Conservation of All `L - 1` Adjacent Imbalances (and Real-Training Extensions)**:
   - For depth `L = m + 1` and every internal boundary `j : Fin m`, define
     `deepImbalance W j = W_j W_jᵀ - W_{j+1}ᵀ W_{j+1}` (symmetric: `deepImbalance_transpose`).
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
   - Under exact balance `∀ j, deepImbalance W j = 0`, prove for every layer `k < m + 1`:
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
     with exact balance `C_0 = C_1 = 0`, `P = diag(8, 1)`, `P Pᵀ = G_L³`, `Ṗ(U)_{0,1} = 21`, `K^{(2)}(U, U) = 69 > 0`.
   - `deep3_unbalanced_breaks_gram_law`: scaling `W_1` by `2` breaks `C_0 = 0` and breaks `P Pᵀ = G_L³`.
   - `deep3_diffLR_breaks_imbalance`: `η = ![1, 2, 1]` on `W_k = I₂`, `U = I₂` gives `Ċ_0(0) = -2 I₂ ≠ 0`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-- Tuple of weight matrices for an `L`-layer linear network with widths `dims : ℕ → ℕ`. -/
abbrev DeepWeights (L : ℕ) (dims : ℕ → ℕ) (R : Type*) :=
  (k : Fin L) → Matrix (Fin (dims (k.val + 1))) (Fin (dims k.val)) R

/-- Prefix product `P_i = W_{i-1} ⋯ W_0` (`P_0 = I`, `P_{i+1} = W_i P_i`). -/
def prefixProd {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) : (i : ℕ) → i ≤ L → Matrix (Fin (dims i)) (Fin (dims 0)) R
  | 0, _ => 1
  | i + 1, hi => W ⟨i, hi⟩ * prefixProd W i (Nat.le_of_succ_le hi)

@[simp]
lemma prefixProd_zero {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) :
    prefixProd W 0 (Nat.zero_le L) = 1 := rfl

lemma prefixProd_succ {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) (i : ℕ) (hi : i < L) :
    prefixProd W (i + 1) hi = W ⟨i, hi⟩ * prefixProd W i (Nat.le_of_lt hi) := rfl

/-- Suffix product `S_i = W_{L-1} ⋯ W_i` (`S_L = I`, `S_i = S_{i+1} W_i`). -/
def suffixProd {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) (i : ℕ) (_hi : i ≤ L) :
    Matrix (Fin (dims L)) (Fin (dims i)) R :=
  if h : i < L then
    suffixProd W (i + 1) h * W ⟨i, h⟩
  else
    Matrix.of fun a b => if a.val = b.val then 1 else 0
termination_by L - i

@[simp]
lemma suffixProd_self {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) :
    suffixProd W L (le_refl L) = 1 := by
  rw [suffixProd]
  simp only [Nat.lt_irrefl, ↓reduceDIte]
  ext a b
  simp only [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]

lemma suffixProd_step {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) (i : ℕ) (hi : i < L) :
    suffixProd W i (Nat.le_of_lt hi) = suffixProd W (i + 1) hi * W ⟨i, hi⟩ := by
  rw [suffixProd, dif_pos hi]

/-- End-to-end realization map `Φ(W) = W_{L-1} ⋯ W_0`. -/
def deepRealize {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) : Matrix (Fin (dims L)) (Fin (dims 0)) R :=
  suffixProd W 0 (Nat.zero_le L)

/-- At every cut `i ≤ L`, `S_i P_i = Φ(W)`. -/
lemma suffixProd_mul_prefixProd {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) : ∀ (i : ℕ) (hi : i ≤ L),
    suffixProd W i hi * prefixProd W i hi = deepRealize W
  | 0, _ => by simp [deepRealize]
  | i + 1, hi => by
      rw [prefixProd_succ W i hi, ← Matrix.mul_assoc, ← suffixProd_step W i hi]
      exact suffixProd_mul_prefixProd W i (Nat.le_of_lt hi)

/-- `P_L = Φ(W)`. -/
lemma prefixProd_last {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) :
    prefixProd W L (le_refl L) = deepRealize W := by
  have h := suffixProd_mul_prefixProd W L (le_refl L)
  simpa only [suffixProd_self, Matrix.one_mul] using h

/-- Differential of `Φ`: `DΦ(W)[δW] = ∑_k S_{k+1} δW_k P_k`. -/
def deepDRealize {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W δW : DeepWeights L dims R) : Matrix (Fin (dims L)) (Fin (dims 0)) R :=
  ∑ k : Fin L, suffixProd W (k.val + 1) k.isLt * δW k * prefixProd W k.val (Nat.le_of_lt k.isLt)

/-- Layer-`k` horizontal (gradient-flow) vector field component: `S_{k+1}ᵀ U P_kᵀ`. -/
def deepHorizStep {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R) (U : Matrix (Fin (dims L)) (Fin (dims 0)) R)
    (k : Fin L) : Matrix (Fin (dims (k.val + 1))) (Fin (dims k.val)) R :=
  (suffixProd W (k.val + 1) k.isLt)ᵀ * U * (prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ

/-- Second-order kernel / NTK of the `L`-layer linear network:
`K_W^{(2)}(U, V) = ∑_k ⟨X_U(W)_k, X_V(W)_k⟩_F`. -/
def deepNTK2 {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (U V : Matrix (Fin (dims L)) (Fin (dims 0)) R) : R :=
  ∑ k : Fin L, frobInner (deepHorizStep W U k) (deepHorizStep W V k)

/-- `deepHorizStep W U` is the exact Frobenius adjoint of `deepDRealize W` over any `CommRing R`
and arbitrary rectangular layer widths `dims`. -/
theorem deepRealize_adjoint
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W δW : DeepWeights L dims R)
    (U : Matrix (Fin (dims L)) (Fin (dims 0)) R) :
    frobInner U (deepDRealize W δW) =
      ∑ k : Fin L, frobInner (deepHorizStep W U k) (δW k) := by
  unfold frobInner deepDRealize deepHorizStep
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc Matrix.trace (Uᵀ * (suffixProd W (k.val + 1) k.isLt * δW k *
          prefixProd W k.val (Nat.le_of_lt k.isLt)))
      = Matrix.trace ((Uᵀ * suffixProd W (k.val + 1) k.isLt * δW k) *
          prefixProd W k.val (Nat.le_of_lt k.isLt)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (prefixProd W k.val (Nat.le_of_lt k.isLt) *
          (Uᵀ * suffixProd W (k.val + 1) k.isLt * δW k)) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((suffixProd W (k.val + 1) k.isLt)ᵀ * U *
          (prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ)ᵀ * δW k) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Helper for the exact Leibniz rule on `suffixProd (W τ) i` via distance `d = L - i`. -/
private lemma hasDerivAt_suffixProd_entry_aux
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (W' : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (W' k a b) t) :
    ∀ (d i : ℕ) (h : i + d = L),
      ∃ dS : Matrix (Fin (dims L)) (Fin (dims i)) ℝ,
        (∀ a b, HasDerivAt (fun τ => suffixProd (W τ) i (by omega) a b) (dS a b) t) ∧
        dS * prefixProd (W t) i (by omega) =
          ∑ k : Fin L, if i ≤ k.val then
            suffixProd (W t) (k.val + 1) k.isLt * W' k *
              prefixProd (W t) k.val (Nat.le_of_lt k.isLt)
          else 0
  | 0, i, h => by
      have hi : i = L := by omega
      subst hi
      refine ⟨0, ?_, ?_⟩
      · intro a b
        have hconst : ∀ τ, suffixProd (W τ) i (le_refl i) a b =
            (1 : Matrix (Fin (dims i)) (Fin (dims i)) ℝ) a b := fun τ =>
          congrArg (fun M : Matrix _ _ ℝ => M a b) (suffixProd_self (W τ))
        simpa only [Matrix.zero_apply] using
          (hasDerivAt_const t ((1 : Matrix (Fin (dims i)) (Fin (dims i)) ℝ) a b)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall hconst)
      · simp only [Matrix.zero_mul]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : ¬ i ≤ k.val := Nat.not_le_of_lt k.isLt
        simp [hlt]
  | d + 1, i, h => by
      have hlt : i < L := by omega
      rcases hasDerivAt_suffixProd_entry_aux W W' t hW d (i + 1) (by omega) with
        ⟨dS, hdS, hsum⟩
      let j : Fin L := ⟨i, hlt⟩
      refine ⟨dS * W t j + suffixProd (W t) (i + 1) hlt * W' j, ?_, ?_⟩
      · intro a b
        have hterm : ∀ c ∈ (Finset.univ : Finset (Fin (dims (i + 1)))),
            HasDerivAt (fun τ => suffixProd (W τ) (i + 1) hlt a c * W τ j c b)
              (dS a c * W t j c b + suffixProd (W t) (i + 1) hlt a c * W' j c b) t :=
          fun c _ => (hdS a c).mul (hW j c b)
        have hsum_d := HasDerivAt.fun_sum hterm
        refine (hsum_d.congr_of_eventuallyEq ?_).congr_deriv ?_
        · refine Filter.Eventually.of_forall fun τ => ?_
          have hs := congrArg (fun M : Matrix _ _ ℝ => M a b) (suffixProd_step (W τ) i hlt)
          dsimp only at hs ⊢
          rw [hs, Matrix.mul_apply]
        · simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      · rw [Matrix.add_mul, Matrix.mul_assoc, ← prefixProd_succ (W t) i hlt, hsum]
        have hj : suffixProd (W t) (i + 1) hlt * W' j * prefixProd (W t) i (Nat.le_of_lt hlt) =
            ∑ k : Fin L, if k = j then
              suffixProd (W t) (k.val + 1) k.isLt * W' k *
                prefixProd (W t) k.val (Nat.le_of_lt k.isLt)
            else 0 := by
          simp [j]
        rw [hj, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj
          have hn : ¬ i + 1 ≤ i := by omega
          simp [j, hn]
        · have hne : k.val ≠ i := fun he => hkj (Fin.ext he)
          by_cases hle : i ≤ k.val
          · have hlt2 : i + 1 ≤ k.val := by omega
            simp [hkj, hle, hlt2]
          · have hlt2 : ¬ i + 1 ≤ k.val := by omega
            simp [hkj, hle, hlt2]

/-- Entrywise verification that `deepDRealize` is the exact time derivative of `deepRealize`. -/
theorem hasDerivAt_deepRealize_entry
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (W' : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (W' k a b) t)
    (a : Fin (dims L)) (b : Fin (dims 0)) :
    HasDerivAt (fun τ => deepRealize (W τ) a b) (deepDRealize (W t) W' a b) t := by
  rcases hasDerivAt_suffixProd_entry_aux W W' t hW L 0 (by omega) with ⟨dS, hdS, hsum⟩
  have hdSeq : dS = deepDRealize (W t) W' := by
    simpa only [prefixProd_zero, Matrix.mul_one, Nat.zero_le, ↓reduceIte, deepDRealize] using hsum
  simpa only [deepRealize, hdSeq] using hdS a b

/-! ### 2. Adjacent Imbalance Conservation, Weight Decay & Differential Learning Rates -/

/-- Adjacent imbalance matrix at internal boundary `j : Fin m` (for depth `L = m + 1`):
`C_j(W) = W_j W_jᵀ - W_{j+1}ᵀ W_{j+1}`. -/
def deepImbalance {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (j : Fin m) :
    Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) R :=
  W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ -
    (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Rescaled adjacent imbalance for layer-wise differential learning rates `η`:
`C_{η,j}(W) = η_{j+1} W_j W_jᵀ - η_j W_{j+1}ᵀ W_{j+1}`. -/
def deepRescaledImbalance {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (η : Fin (m + 1) → R) (W : DeepWeights (m + 1) dims R) (j : Fin m) :
    Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) R :=
  η ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ •
      (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) -
    η ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ •
      ((W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Every adjacent imbalance matrix `C_j` is symmetric. -/
theorem deepImbalance_transpose
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (j : Fin m) :
    (deepImbalance W j)ᵀ = deepImbalance W j := by
  simp only [deepImbalance, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Key boundary matching identity:
`deepHorizStep W U j * W_jᵀ = W_{j+1}ᵀ * deepHorizStep W U (j+1) = S_{j+1}ᵀ U P_{j+1}ᵀ`. -/
lemma deepHorizStep_mul_transpose_eq
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R)
    (j : Fin m) :
    deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
        (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ =
      (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
  unfold deepHorizStep
  have hj0 : j.val < m + 1 := Nat.lt_succ_of_lt j.isLt
  have hj1 : j.val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
  have hL :
      (suffixProd W (j.val + 1) hj0)ᵀ * U * (prefixProd W j.val (Nat.le_of_lt hj0))ᵀ *
          (W ⟨j.val, hj0⟩)ᵀ =
        (suffixProd W (j.val + 1) hj0)ᵀ * U * (prefixProd W (j.val + 1) hj0)ᵀ := by
    rw [prefixProd_succ W j.val hj0, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hR :
      (W ⟨j.val + 1, hj1⟩)ᵀ *
          ((suffixProd W (j.val + 1 + 1) hj1)ᵀ * U *
            (prefixProd W (j.val + 1) (Nat.le_of_lt hj1))ᵀ) =
        (suffixProd W (j.val + 1) (Nat.le_of_lt hj1))ᵀ * U *
          (prefixProd W (j.val + 1) (Nat.le_of_lt hj1))ᵀ := by
    rw [suffixProd_step W (j.val + 1) hj1, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  exact hL.trans hR.symm

/-- Exact algebraic cancellation for `dC_j/dt = 0` along `deepHorizStep` over any `CommRing R`
and arbitrary rectangular widths (no rank or squareness assumptions). -/
theorem deepImbalance_tangent_deriv_eq_zero
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R)
    (j : Fin m) :
    (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
          (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
        W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
          (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) -
      ((deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
          W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
        (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
          deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0 := by
  have hm := deepHorizStep_mul_transpose_eq W U j
  have hmt : W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
        (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ =
      (deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
    have := congrArg Matrix.transpose hm
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this
  rw [hm, hmt, add_comm ((deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
    W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩), sub_self]

/-- General entrywise derivative of `deepImbalance` for arbitrary tangent velocities `W'`. -/
private lemma hasDerivAt_deepImbalance_of_deriv
    {m : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights (m + 1) dims ℝ) (W' : DeepWeights (m + 1) dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (W' k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b)
      (((W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
          W t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) -
        ((W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * W t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
          (W t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
            W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) a b) t := by
  have h1 : HasDerivAt
      (fun τ => (W τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
        (W τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) a b)
      ((W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
        W t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.val))))
      fun c _ => (hW ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ a c).mul
        (hW ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ b c)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  have h2 : HasDerivAt
      (fun τ => ((W τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        W τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) a b)
      (((W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * W t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
        (W t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
          W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims (j.val + 1 + 1)))))
      fun c _ => (hW ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ c a).mul
        (hW ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ c b)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  exact h1.sub h2

/-- Pointwise conservation `d/dt C_j(t) = 0` along any depth-`L` horizontal gradient flow. -/
theorem hasDerivAt_deepImbalance_entry_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b) 0 t := by
  refine (hasDerivAt_deepImbalance_of_deriv W (deepHorizStep (W t) U) t hW j a b).congr_deriv ?_
  have h0 := congrArg (fun M : Matrix _ _ ℝ => M a b)
    (deepImbalance_tangent_deriv_eq_zero (W t) U j)
  simpa only [Matrix.zero_apply] using h0

/-- Conservation of every adjacent imbalance `C_j` on any open preconnected interval `s ⊆ ℝ`
for arbitrary time-varying costates `U(t)`. -/
theorem deepImbalance_const_of_horizFlow_open
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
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
    {m : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (lam t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b)
      (deepHorizStep (W t) U k a b - lam * W t k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b) (-2 * lam * deepImbalance (W t) j a b) t := by
  let W' : DeepWeights (m + 1) dims ℝ := fun k => deepHorizStep (W t) U k - lam • W t k
  have hW' : ∀ k x y, HasDerivAt (fun τ => W τ k x y) (W' k x y) t := by
    intro k x y
    simpa only [W', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hW k x y
  refine (hasDerivAt_deepImbalance_of_deriv W W' t hW' j a b).congr_deriv ?_
  have hc := congrArg (fun M : Matrix _ _ ℝ => M a b)
    (deepImbalance_tangent_deriv_eq_zero (W t) U j)
  simp only [W', deepImbalance, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hc ⊢
  linear_combination hc

/-- Exponential balancing under isotropic weight decay for arbitrary depth `L = m + 1`:
`C_j(t) = exp(-2λ(t - t₀)) • C_j(t₀)`. -/
theorem deepImbalance_exp_decay_weightDecay_open
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (lam : ℝ)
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
    {m : ℕ} {dims : ℕ → ℕ}
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (η k * deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    HasDerivAt (fun τ => deepRescaledImbalance η (W τ) j a b) 0 t := by
  let W' : DeepWeights (m + 1) dims ℝ := fun k => η k • deepHorizStep (W t) U k
  have hW' : ∀ k x y, HasDerivAt (fun τ => W τ k x y) (W' k x y) t := by
    intro k x y
    simpa only [W', Matrix.smul_apply, smul_eq_mul] using hW k x y
  have h1 : HasDerivAt
      (fun τ => (W τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
        (W τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) a b)
      ((W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
        W t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.val))))
      fun c _ => (hW' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ a c).mul
        (hW' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ b c)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  have h2 : HasDerivAt
      (fun τ => ((W τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        W τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) a b)
      (((W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * W t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
        (W t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
          W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) a b) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims (j.val + 1 + 1)))))
      fun c _ => (hW' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ c a).mul
        (hW' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ c b)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  have hsub := (h1.const_mul (η ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).sub
    (h2.const_mul (η ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
  · simp only [deepRescaledImbalance, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  · have hc := congrArg (fun M : Matrix _ _ ℝ => M a b)
      (deepImbalance_tangent_deriv_eq_zero (W t) U j)
    simp only [W', Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hc ⊢
    linear_combination
      (η ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * η ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) * hc

/-- Conservation of every rescaled imbalance `η_{j+1} W_j W_jᵀ - η_j W_{j+1}ᵀ W_{j+1}` under
layer-wise differential learning rates on any open preconnected `s ⊆ ℝ`. -/
theorem deepRescaledImbalance_const_diffLR_open
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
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
    {m : ℕ} {dims : ℕ → ℕ}
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (η k * deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    let j0 : Fin (m + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let j1 : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let M := deepHorizStep (W t) U j0 * (W t j0)ᵀ
    HasDerivAt (fun τ => deepImbalance (W τ) j a b)
      ((η j0 - η j1) * (M + Mᵀ) a b) t := by
  intro j0 j1 M
  let W' : DeepWeights (m + 1) dims ℝ := fun k => η k • deepHorizStep (W t) U k
  have hW' : ∀ k x y, HasDerivAt (fun τ => W τ k x y) (W' k x y) t := by
    intro k x y
    simpa only [W', Matrix.smul_apply, smul_eq_mul] using hW k x y
  refine (hasDerivAt_deepImbalance_of_deriv W W' t hW' j a b).congr_deriv ?_
  have hm : deepHorizStep (W t) U j0 * (W t j0)ᵀ = (W t j1)ᵀ * deepHorizStep (W t) U j1 :=
    deepHorizStep_mul_transpose_eq (W t) U j
  have hmt : W t j0 * (deepHorizStep (W t) U j0)ᵀ = (deepHorizStep (W t) U j1)ᵀ * W t j1 := by
    have := congrArg Matrix.transpose hm
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this
  have hMt : Mᵀ = W t j0 * (deepHorizStep (W t) U j0)ᵀ := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hma := congrArg (fun X : Matrix _ _ ℝ => X a b) hm
  have hmta := congrArg (fun X : Matrix _ _ ℝ => X a b) hmt
  have hMta := congrArg (fun X : Matrix _ _ ℝ => X a b) hMt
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
      have h1 := congrArg (fun M : Matrix _ _ R => Qᵀ * M * Q) h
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
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0) :
    ∀ (k : ℕ) (hk : k < m + 1),
      prefixProd W (k + 1) hk * (prefixProd W (k + 1) hk)ᵀ = (W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) ^ (k + 1) ∧
      (prefixProd W (k + 1) hk)ᵀ * prefixProd W (k + 1) hk =
        ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ (k + 1) ∧
      (prefixProd W (k + 1) hk)ᵀ * (W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) =
        ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) * (prefixProd W (k + 1) hk)ᵀ
  | 0, hk => by
      have hp0 : prefixProd W 1 hk = W ⟨0, hk⟩ := by
        rw [prefixProd_succ W 0 hk, prefixProd_zero, Matrix.mul_one]
      rw [hp0]
      exact ⟨by simp [pow_one], by simp [pow_one], by simp [Matrix.mul_assoc]⟩
  | k + 1, hk => by
      have hkm : k < m := Nat.lt_of_succ_lt_succ hk
      have hk0 : k < m + 1 := Nat.lt_succ_of_lt hkm
      rcases prefixProd_gram_all_balanced W hbal k hk0 with ⟨ihL, ihR, ihI⟩
      have hj : W ⟨k, hk0⟩ * (W ⟨k, hk0⟩)ᵀ = (W ⟨k + 1, hk⟩)ᵀ * W ⟨k + 1, hk⟩ :=
        sub_eq_zero.mp (hbal ⟨k, hkm⟩)
      have hp : prefixProd W (k + 1 + 1) hk = W ⟨k + 1, hk⟩ * prefixProd W (k + 1) hk0 :=
        prefixProd_succ W (k + 1) hk
      refine ⟨?_, ?_, ?_⟩
      · rw [hp, Matrix.transpose_mul]
        calc W ⟨k + 1, hk⟩ * prefixProd W (k + 1) hk0 *
              ((prefixProd W (k + 1) hk0)ᵀ * (W ⟨k + 1, hk⟩)ᵀ)
            = W ⟨k + 1, hk⟩ * (prefixProd W (k + 1) hk0 * (prefixProd W (k + 1) hk0)ᵀ) *
                (W ⟨k + 1, hk⟩)ᵀ := by simp only [Matrix.mul_assoc]
          _ = W ⟨k + 1, hk⟩ * (W ⟨k, hk0⟩ * (W ⟨k, hk0⟩)ᵀ) ^ (k + 1) * (W ⟨k + 1, hk⟩)ᵀ := by
                rw [ihL]
          _ = W ⟨k + 1, hk⟩ * ((W ⟨k + 1, hk⟩)ᵀ * W ⟨k + 1, hk⟩) ^ (k + 1) * (W ⟨k + 1, hk⟩)ᵀ := by
                rw [hj]
          _ = (W ⟨k + 1, hk⟩ * (W ⟨k + 1, hk⟩)ᵀ) ^ (k + 1 + 1) :=
                mul_pow_mul (W ⟨k + 1, hk⟩) (W ⟨k + 1, hk⟩)ᵀ (k + 1)
      · rw [hp, Matrix.transpose_mul]
        calc (prefixProd W (k + 1) hk0)ᵀ * (W ⟨k + 1, hk⟩)ᵀ *
              (W ⟨k + 1, hk⟩ * prefixProd W (k + 1) hk0)
            = (prefixProd W (k + 1) hk0)ᵀ * ((W ⟨k + 1, hk⟩)ᵀ * W ⟨k + 1, hk⟩) *
                prefixProd W (k + 1) hk0 := by simp only [Matrix.mul_assoc]
          _ = (prefixProd W (k + 1) hk0)ᵀ * (W ⟨k, hk0⟩ * (W ⟨k, hk0⟩)ᵀ) *
                prefixProd W (k + 1) hk0 := by rw [← hj]
          _ = ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) *
                ((prefixProd W (k + 1) hk0)ᵀ * prefixProd W (k + 1) hk0) := by
                rw [ihI, Matrix.mul_assoc]
          _ = ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) *
                ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ (k + 1) := by rw [ihR]
          _ = ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ (k + 1 + 1) := by
                rw [← pow_succ']
      · rw [hp, Matrix.transpose_mul]
        calc (prefixProd W (k + 1) hk0)ᵀ * (W ⟨k + 1, hk⟩)ᵀ *
              (W ⟨k + 1, hk⟩ * (W ⟨k + 1, hk⟩)ᵀ)
            = (prefixProd W (k + 1) hk0)ᵀ * ((W ⟨k + 1, hk⟩)ᵀ * W ⟨k + 1, hk⟩) *
                (W ⟨k + 1, hk⟩)ᵀ := by simp only [Matrix.mul_assoc]
          _ = (prefixProd W (k + 1) hk0)ᵀ * (W ⟨k, hk0⟩ * (W ⟨k, hk0⟩)ᵀ) *
                (W ⟨k + 1, hk⟩)ᵀ := by rw [← hj]
          _ = ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) *
                ((prefixProd W (k + 1) hk0)ᵀ * (W ⟨k + 1, hk⟩)ᵀ) := by
                rw [ihI, Matrix.mul_assoc]

/-- Prefix Gram-power law (left): `P_{k+1} P_{k+1}ᵀ = (W_k W_kᵀ)^{k+1}`. -/
theorem prefixProd_gram_left_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    prefixProd W (k + 1) hk * (prefixProd W (k + 1) hk)ᵀ = (W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) ^ (k + 1) :=
  (prefixProd_gram_all_balanced W hbal k hk).1

/-- Prefix Gram-power law (right): `P_{k+1}ᵀ P_{k+1} = (W_0ᵀ W_0)^{k+1}`. -/
theorem prefixProd_gram_right_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    (prefixProd W (k + 1) hk)ᵀ * prefixProd W (k + 1) hk =
      ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ (k + 1) :=
  (prefixProd_gram_all_balanced W hbal k hk).2.1

/-- Combined suffix Gram-power & intertwiner induction under exact adjacent balance `∀ j, C_j = 0`,
inducting on distance `d = m - k` from the output layer. -/
private lemma suffixProd_gram_all_balanced_aux
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0) :
    ∀ (d k : ℕ) (hk : k < m + 1), k + d = m →
      suffixProd W k (Nat.le_of_lt hk) * (suffixProd W k (Nat.le_of_lt hk))ᵀ =
        (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) ^ (d + 1) ∧
      (suffixProd W k (Nat.le_of_lt hk))ᵀ * suffixProd W k (Nat.le_of_lt hk) =
        ((W ⟨k, hk⟩)ᵀ * W ⟨k, hk⟩) ^ (d + 1) ∧
      suffixProd W k (Nat.le_of_lt hk) * ((W ⟨k, hk⟩)ᵀ * W ⟨k, hk⟩) =
        (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) *
          suffixProd W k (Nat.le_of_lt hk)
  | 0, k, hk, h => by
      have hkm : k = m := by omega
      subst hkm
      have hsL : suffixProd W k (Nat.le_of_lt hk) = W ⟨k, hk⟩ := by
        rw [suffixProd_step W k hk, suffixProd_self W, Matrix.one_mul]
      rw [hsL]
      exact ⟨by simp [pow_one], by simp [pow_one], by simp [Matrix.mul_assoc]⟩
  | d + 1, k, hk, h => by
      have hkm : k < m := by omega
      have hk1 : k + 1 < m + 1 := Nat.succ_lt_succ hkm
      rcases suffixProd_gram_all_balanced_aux W hbal d (k + 1) hk1 (by omega) with ⟨ihL, ihR, ihI⟩
      have hs_eq : suffixProd W k (Nat.le_of_lt hk) = suffixProd W (k + 1) hk * W ⟨k, hk⟩ :=
        suffixProd_step W k hk
      have hj : W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ = (W ⟨k + 1, hk1⟩)ᵀ * W ⟨k + 1, hk1⟩ :=
        sub_eq_zero.mp (hbal ⟨k, hkm⟩)
      refine ⟨?_, ?_, ?_⟩
      · rw [hs_eq, Matrix.transpose_mul]
        calc suffixProd W (k + 1) hk * W ⟨k, hk⟩ * ((W ⟨k, hk⟩)ᵀ * (suffixProd W (k + 1) hk)ᵀ)
            = suffixProd W (k + 1) hk * (W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) *
                (suffixProd W (k + 1) hk)ᵀ := by simp only [Matrix.mul_assoc]
          _ = suffixProd W (k + 1) hk * ((W ⟨k + 1, hk1⟩)ᵀ * W ⟨k + 1, hk1⟩) *
                (suffixProd W (k + 1) hk)ᵀ := by rw [hj]
          _ = (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) *
                (suffixProd W (k + 1) hk * (suffixProd W (k + 1) hk)ᵀ) := by
                rw [ihI, Matrix.mul_assoc]
          _ = (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) *
                (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) ^ (d + 1) := by rw [ihL]
          _ = (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) ^ (d + 1 + 1) := by
                rw [← pow_succ']
      · rw [hs_eq, Matrix.transpose_mul]
        calc (W ⟨k, hk⟩)ᵀ * (suffixProd W (k + 1) hk)ᵀ * (suffixProd W (k + 1) hk * W ⟨k, hk⟩)
            = (W ⟨k, hk⟩)ᵀ * ((suffixProd W (k + 1) hk)ᵀ * suffixProd W (k + 1) hk) * W ⟨k, hk⟩ := by
                simp only [Matrix.mul_assoc]
          _ = (W ⟨k, hk⟩)ᵀ * ((W ⟨k + 1, hk1⟩)ᵀ * W ⟨k + 1, hk1⟩) ^ (d + 1) * W ⟨k, hk⟩ := by
                rw [ihR]
          _ = (W ⟨k, hk⟩)ᵀ * (W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) ^ (d + 1) * W ⟨k, hk⟩ := by rw [← hj]
          _ = ((W ⟨k, hk⟩)ᵀ * W ⟨k, hk⟩) ^ (d + 1 + 1) :=
                mul_pow_mul (W ⟨k, hk⟩)ᵀ (W ⟨k, hk⟩) (d + 1)
      · rw [hs_eq]
        calc suffixProd W (k + 1) hk * W ⟨k, hk⟩ * ((W ⟨k, hk⟩)ᵀ * W ⟨k, hk⟩)
            = suffixProd W (k + 1) hk * (W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) * W ⟨k, hk⟩ := by
                simp only [Matrix.mul_assoc]
          _ = suffixProd W (k + 1) hk * ((W ⟨k + 1, hk1⟩)ᵀ * W ⟨k + 1, hk1⟩) * W ⟨k, hk⟩ := by
                rw [hj]
          _ = (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) *
                (suffixProd W (k + 1) hk * W ⟨k, hk⟩) := by
                rw [ihI, Matrix.mul_assoc]

/-- Suffix Gram-power law (left): `S_k S_kᵀ = (W_{L-1} W_{L-1}ᵀ)^{L - k}`. -/
theorem suffixProd_gram_left_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    suffixProd W k (Nat.le_of_lt hk) * (suffixProd W k (Nat.le_of_lt hk))ᵀ =
      (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) ^ (m + 1 - k) := by
  have h := (suffixProd_gram_all_balanced_aux W hbal (m - k) k hk (by omega)).1
  have hexp : m - k + 1 = m + 1 - k := by omega
  simpa only [hexp] using h

/-- Suffix Gram-power law (right): `S_kᵀ S_k = (W_kᵀ W_k)^{L - k}`. -/
theorem suffixProd_gram_right_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    (suffixProd W k (Nat.le_of_lt hk))ᵀ * suffixProd W k (Nat.le_of_lt hk) =
      ((W ⟨k, hk⟩)ᵀ * W ⟨k, hk⟩) ^ (m + 1 - k) := by
  have h := (suffixProd_gram_all_balanced_aux W hbal (m - k) k hk (by omega)).2.1
  have hexp : m - k + 1 = m + 1 - k := by omega
  simpa only [hexp] using h

/-- End-to-end Gram-power identities for a balanced depth-`L` (`L = m + 1`) linear network:
`P Pᵀ = G_L^L` and `Pᵀ P = G_R^L`. -/
theorem deepRealize_gram_powers_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0) :
    let G_L := W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
    deepRealize W * (deepRealize W)ᵀ = G_L ^ (m + 1) ∧
    (deepRealize W)ᵀ * deepRealize W = G_R ^ (m + 1) := by
  constructor
  · have h := prefixProd_gram_left_balanced W hbal m (Nat.lt_succ_self m)
    simpa only [prefixProd_last] using h
  · have h := prefixProd_gram_right_balanced W hbal m (Nat.lt_succ_self m)
    simpa only [prefixProd_last] using h

/-- **Exact Balanced Deep Linear E2E Tangent Law (Arora-Cohen-Hazan 2018)**:
`DΦ(W)[DΦ(W)* U] = ∑_{k=0}^{m} G_L^{m - k} U G_R^{k}`. -/
theorem deepE2E_tangent_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) :
    let G_L := W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
    deepDRealize W (deepHorizStep W U) =
      ∑ k : Fin (m + 1), G_L ^ (m - k.val) * U * G_R ^ k.val := by
  intro G_L G_R
  unfold deepDRealize deepHorizStep
  have hS_aux : ∀ (r : ℕ) (hr : r < m + 1),
      suffixProd W (r + 1) hr * (suffixProd W (r + 1) hr)ᵀ = G_L ^ (m - r) := by
    intro r hr
    by_cases hlt : r + 1 < m + 1
    · have h := suffixProd_gram_left_balanced W hbal (r + 1) hlt
      have hexp : m + 1 - (r + 1) = m - r := by omega
      simpa only [hexp, G_L] using h
    · have heq : r = m := by omega
      subst heq
      simp [suffixProd_self]
  have hP_aux : ∀ (r : ℕ) (hr : r ≤ m + 1),
      (prefixProd W r hr)ᵀ * prefixProd W r hr = G_R ^ r := by
    intro r
    cases r with
    | zero => intro _; simp [prefixProd_zero, G_R]
    | succ r =>
        intro hr
        exact prefixProd_gram_right_balanced W hbal r hr
  refine Finset.sum_congr rfl fun k _ => ?_
  have hS := hS_aux k.val k.isLt
  have hP := hP_aux k.val (Nat.le_of_lt k.isLt)
  calc suffixProd W (k.val + 1) k.isLt *
          ((suffixProd W (k.val + 1) k.isLt)ᵀ * U *
            (prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ) *
        prefixProd W k.val (Nat.le_of_lt k.isLt)
      = (suffixProd W (k.val + 1) k.isLt * (suffixProd W (k.val + 1) k.isLt)ᵀ) * U *
          ((prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ *
            prefixProd W k.val (Nat.le_of_lt k.isLt)) := by simp only [Matrix.mul_assoc]
    _ = G_L ^ (m - k.val) * U * G_R ^ k.val := by rw [hS, hP]

/-- Exact real-calculus end-to-end ODE along any balanced horizontal flow on an open preconnected
time interval `s ⊆ ℝ`: initial balance `∀ j, C_j(t₀) = 0` persists for all `t ∈ s`, so
`Ṗ(t) = ∑_{k=0}^{m} G_L(t)^{m - k} U(t) G_R(t)^{k}` with `G_L(t)^{m+1} = P(t) P(t)ᵀ` and
`G_R(t)^{m+1} = P(t)ᵀ P(t)`. -/
theorem hasDerivAt_deepRealize_balanced_entry
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) (U t) k a b) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hbal₀ : ∀ j : Fin m, deepImbalance (W t₀) j = 0)
    (a : Fin (dims (m + 1))) (b : Fin (dims 0)) :
    let G_L := W t ⟨m, Nat.lt_succ_self m⟩ * (W t ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W t ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W t ⟨0, Nat.zero_lt_succ m⟩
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
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (U V : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) :
    let G_L := W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
    deepNTK2 W U V =
      ∑ k : Fin (m + 1), frobInner U (G_L ^ (m - k.val) * V * G_R ^ k.val) := by
  intro G_L G_R
  unfold deepNTK2
  rw [← deepRealize_adjoint W (deepHorizStep W V) U, deepE2E_tangent_balanced W hbal V]
  unfold frobInner
  rw [Matrix.mul_sum, Matrix.trace_sum]

/-! ### 4. Scalar Depth-Conditioned NTK, 3-Layer Non-Diagonal Witnesses & Counterexamples -/

/-- For a balanced `L`-layer (`L = m + 1`) scalar network `W_k = [[r]]` with `r > 0`,
`Φ(W) = [[r^L]]` and `K_W^{(2)}(1, 1) = L * r^{2m} = L * p^{2 - 2/L}` where `p = r^L`. -/
theorem deep_scalar_balanced_ntk (m : ℕ) (r : ℝ) (hr : 0 < r) :
    let dims : ℕ → ℕ := fun _ => 1
    let W : DeepWeights (m + 1) dims ℝ := fun _ => ![![r]]
    let U : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
    let p : ℝ := r ^ (m + 1)
    deepRealize W = ![![p]] ∧
    deepNTK2 W U U = (m + 1 : ℝ) * r ^ (2 * m) ∧
    deepNTK2 W U U = (m + 1 : ℝ) * p ^ (2 - 2 / (m + 1 : ℝ)) := by
  intro dims W U p
  have hbal : ∀ j : Fin m, deepImbalance W j = 0 := by
    intro j
    ext a b; fin_cases a; fin_cases b
    simp [deepImbalance, W, Matrix.mul_apply]
  have hP : ∀ (i : ℕ) (hi : i ≤ m + 1), prefixProd W i hi = ![![r ^ i]] := by
    intro i
    induction i with
    | zero =>
        intro _
        ext a b; fin_cases a; fin_cases b
        simp [prefixProd_zero]
    | succ k ih =>
        intro hk
        ext a b; fin_cases a; fin_cases b
        rw [prefixProd_succ W k hk, ih (Nat.le_of_lt hk)]
        simp [W, Matrix.mul_apply, pow_succ']
  have hreal : deepRealize W = ![![p]] := by
    rw [← prefixProd_last, hP (m + 1) (le_refl (m + 1))]
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := ![![r ^ 2]]
  have hG : W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ = M1 ∧
      (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩ = M1 := by
    constructor <;> (ext a b; fin_cases a; fin_cases b; simp [W, M1, Matrix.mul_apply, sq])
  have hpow : ∀ n : ℕ, M1 ^ n = ![![r ^ (2 * n)]] := by
    intro n
    induction n with
    | zero =>
        ext a b; fin_cases a; fin_cases b; simp
    | succ n ih =>
        rw [pow_succ, ih]
        ext a b; fin_cases a; fin_cases b
        simp [M1, Matrix.mul_apply, ← pow_add, mul_add]
  have hntk : deepNTK2 W U U = (m + 1 : ℝ) * r ^ (2 * m) := by
    rw [deepNTK2_balanced_eq W hbal U U, hG.1, hG.2]
    have hterm : ∀ k : Fin (m + 1),
        frobInner U (M1 ^ (m - k.val) * U * M1 ^ k.val) = r ^ (2 * m) := by
      intro k
      rw [hpow (m - k.val), hpow k.val]
      simp [frobInner, U, Matrix.trace, Matrix.mul_apply, ← pow_add]
      congr 1
      omega
    simp [hterm]
  have hne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hrpow : p ^ (2 - 2 / (m + 1 : ℝ)) = r ^ (2 * m) := by
    have h1 : p = r ^ (m + 1 : ℝ) := by
      dsimp only [p]
      rw [← Real.rpow_natCast r (m + 1), Nat.cast_add, Nat.cast_one]
    rw [h1, ← Real.rpow_mul hr.le]
    have hexp : (m + 1 : ℝ) * (2 - 2 / (m + 1 : ℝ)) = (2 * m : ℕ) := by
      field_simp [hne]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  exact ⟨hreal, hntk, by rw [hntk, hrpow]⟩

/-- Helper expanding `deepRealize` for any 3-layer network to `W₂ W₁ W₀`. -/
private lemma deepRealize_three {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 3 dims R) :
    deepRealize W = W ⟨2, by omega⟩ * W ⟨1, by omega⟩ * W ⟨0, by omega⟩ := by
  unfold deepRealize
  rw [suffixProd_step W 0 (by omega), suffixProd_step W 1 (by omega),
    suffixProd_step W 2 (by omega), suffixProd_self W, Matrix.one_mul]

/-- **Non-vacuous 3-Layer Dense Non-Diagonal Balanced Witness**:
Using the orthogonal `3-4-5` rotation `Q = (1/5)[[3,-4],[4,3]]` and `D = diag(2, 1)`, set
`W_0 = D`, `W_1 = Q D`, `W_2 = D Qᵀ`. All layers are full-rank, `W_1` and `W_2` are dense
non-diagonal, yet `C_0 = C_1 = 0`, `P = diag(8, 1)`, `P Pᵀ = G_L³`, `Ṗ(U)_{0,1} = 21`,
and `K^{(2)}(U, U) = 69 > 0` for `U = [[1, 1], [0, 0]]`. -/
theorem deep3_balanced_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![(3 : ℝ) / 5, -4 / 5], ![4 / 5, 3 / 5]]
    let W : DeepWeights 3 dims ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => D
      | ⟨1, _⟩ => Q * D
      | ⟨2, _⟩ => D * Qᵀ
    let U : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    let G_L := W ⟨2, by omega⟩ * (W ⟨2, by omega⟩)ᵀ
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
    rcases j with ⟨_ | _ | j, hj⟩
    · dsimp only [deepImbalance, W]
      have h1 : (Q * D)ᵀ * (Q * D) = Dᵀ * D := by
        calc (Q * D)ᵀ * (Q * D) = Dᵀ * (Qᵀ * Q) * D := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Dᵀ * D := by rw [hQtQ, Matrix.mul_one]
      rw [h1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · dsimp only [deepImbalance, W]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      have hDtD : Dᵀ * D = D * Dᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← Matrix.mul_assoc Dᵀ D Qᵀ, hDtD, Matrix.mul_assoc D Dᵀ Qᵀ, sub_self]
    · omega
  have hreal : deepRealize W = ![![8, 0], ![0, 1]] := by
    rw [deepRealize_three W]
    dsimp only [W]
    calc (D * Qᵀ) * (Q * D) * D
        = D * (Qᵀ * Q) * D * D := by simp only [Matrix.mul_assoc]
      _ = D * D * D := by rw [hQtQ, Matrix.mul_one]
      _ = ![![8, 0], ![0, 1]] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hgram : deepRealize W * (deepRealize W)ᵀ = G_L ^ 3 :=
    (deepRealize_gram_powers_balanced W hbal).1
  have hGL : G_L = ![![4, 0], ![0, 1]] := by
    dsimp only [G_L, W]
    calc (D * Qᵀ) * (D * Qᵀ)ᵀ
        = D * (Qᵀ * Q) * Dᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = D * Dᵀ := by rw [hQtQ, Matrix.mul_one]
      _ = ![![4, 0], ![0, 1]] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hGR : (W ⟨0, by omega⟩)ᵀ * W ⟨0, by omega⟩ = ![![4, 0], ![0, 1]] := by
    dsimp only [W, dims]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have htan : deepDRealize W (deepHorizStep W U) = ![![48, 21], ![0, 0]] := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 0], ![0, 1]]
    have hmul2 : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
        (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := fun A B i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hadd2 : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
        (A + B) i j = A i j + B i j := fun A B i j =>
      Matrix.add_apply A B i j
    have hM2 : M ^ 2 = ![![16, 0], ![0, 1]] := by
      rw [sq]; ext i j; rw [hmul2]
      fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
    have ht0 : M ^ 2 * U * M ^ 0 = ![![16, 16], ![0, 0]] := by
      rw [hM2, pow_zero, Matrix.mul_one]; ext i j; rw [hmul2]
      fin_cases i <;> fin_cases j <;> simp [U] <;> norm_num
    have ht1 : M ^ 1 * U * M ^ 1 = ![![16, 4], ![0, 0]] := by
      rw [pow_one]; ext i j; rw [hmul2, hmul2, hmul2]
      fin_cases i <;> fin_cases j <;> simp [M, U] <;> norm_num
    have ht2 : M ^ 0 * U * M ^ 2 = ![![16, 1], ![0, 0]] := by
      rw [hM2, pow_zero, Matrix.one_mul]; ext i j; rw [hmul2]
      fin_cases i <;> fin_cases j <;> simp [U] <;> norm_num
    rw [deepE2E_tangent_balanced W hbal U]
    dsimp only [G_L] at hGL
    rw [hGL, hGR, Fin.sum_univ_three]
    change M ^ 2 * U * M ^ 0 + M ^ 1 * U * M ^ 1 + M ^ 0 * U * M ^ 2 = ![![48, 21], ![0, 0]]
    rw [ht0, ht1, ht2]
    ext i j; rw [hadd2, hadd2]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have h01 : deepDRealize W (deepHorizStep W U) 0 1 = 21 := by
    rw [htan]; norm_num
  have hntk : deepNTK2 W U U = 69 := by
    unfold deepNTK2
    rw [← deepRealize_adjoint W (deepHorizStep W U) U, htan]
    simp only [frobInner, U, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    dsimp only [dims]
    simp [Fin.sum_univ_two]
    norm_num
  exact ⟨hbal, hreal, hgram, h01, hntk⟩

/-- Counterexample showing exact balance is necessary for the Gram-power law:
scaling `W_1` by `2` breaks `C_0 = 0` and breaks `P Pᵀ = G_L³`. -/
theorem deep3_unbalanced_breaks_gram_law :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights 3 dims ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => ![![2, 0], ![0, 1]]
      | ⟨1, _⟩ => ![![4, 0], ![0, 2]]
      | ⟨2, _⟩ => ![![2, 0], ![0, 1]]
    let G_L := W ⟨2, by omega⟩ * (W ⟨2, by omega⟩)ᵀ
    deepImbalance W 0 ≠ 0 ∧ deepRealize W * (deepRealize W)ᵀ ≠ G_L ^ 3 := by
  intro dims W G_L
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp only [deepImbalance, W, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply] at h00
    dsimp only [dims] at h00
    simp [Fin.sum_univ_two] at h00
    norm_num at h00
  · intro h
    rw [deepRealize_three W] at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp only [G_L, W, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_apply,
      Matrix.transpose_apply] at h00
    dsimp only [dims] at h00
    simp [Fin.sum_univ_two] at h00
    norm_num at h00

/-- Counterexample showing differential learning rates break unweighted balance in a 3-layer network:
`η = ![1, 2, 1]` at `W_k = I₂`, `U = I₂` gives `Ċ_0(0) = -2 I₂ ≠ 0`. -/
theorem deep3_diffLR_breaks_imbalance :
    let dims : ℕ → ℕ := fun _ => 2
    let η : Fin 3 → ℝ := ![1, 2, 1]
    let W : ℝ → DeepWeights 3 dims ℝ := fun t k =>
      (1 + η k * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    HasDerivAt (fun τ => deepImbalance (W τ) 0 0 0) (-2) 0 := by
  intro dims η W
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hW0 : ∀ k : Fin 3, W 0 k = 1 := fun k => by simp [W]
  have hS : ∀ (i : ℕ) (hi : i ≤ 3), suffixProd (W 0) i hi = 1 := by
    have aux : ∀ (d i : ℕ) (h : i + d = 3), suffixProd (W 0) i (by omega) = 1 := by
      intro d
      induction d with
      | zero =>
          intro i h
          have hi : i = 3 := by omega
          subst hi
          exact suffixProd_self (W 0)
      | succ d ih =>
          intro i h
          have hlt : i < 3 := by omega
          rw [suffixProd_step (W 0) i hlt, hW0 ⟨i, hlt⟩, Matrix.mul_one]
          exact ih (i + 1) (by omega)
    intro i hi
    exact aux (3 - i) i (by omega)
  have hP : ∀ (i : ℕ) (hi : i ≤ 3), prefixProd (W 0) i hi = 1 := by
    intro i
    induction i with
    | zero => intro _; exact prefixProd_zero (W 0)
    | succ r ih =>
        intro hr
        rw [prefixProd_succ (W 0) r hr, hW0 ⟨r, hr⟩, ih (Nat.le_of_lt hr), Matrix.mul_one]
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
  simp [η, hstep, hW0]
  norm_num

end TheoryLab.NNSubRiemannian
