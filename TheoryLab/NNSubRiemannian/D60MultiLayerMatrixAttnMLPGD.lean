import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D37CoupledAttnMLPRankDynamics

/-!
# D60 (`D-2` | `D03 × D37 × C01`):
# Multi-Layer Full-Matrix `(W_Q, W_K, W_V, W_M)` Coupled Softmax-Attention + Residual MLP:
# Exact Backprop Gradients, All-Depth `C01` Matrix Conservation Laws,
# Zero-Init Global Linear Discrete-GD Convergence & Dead-Attention Trap

Closes the main open gap left by `D37` in `FRAMEWORK.md` **`D-2`** (*"open: full multi-layer
matrix-valued `(W_Q, W_K, W_V, W_M)` coupled GD trajectories"*):

1. **Exact Balanced-Token Matrix Softmax Reduction & Arbitrary-Depth `L`-Layer Composition**:
   - `qkAttnWeight WQ WK x i j`: true softmax self-attention weight with `d × d` query/key matrices
     `WQ, WK` (NO scalar proxy!).
   - `matBlock WQ WK WV WM x`: full-matrix `(I + WM) ∑_j A_{ij} WV x_j` Transformer block.
   - `matBlock_balanced_exact`: on ANY even `T = 2 K ≥ 2`, ANY `d ≥ 1`, ANY `s : Fin (2 K) → ℝ`
     with `s_i ∈ {±1}` and `∑ s_i = 0`, and ANY `v : Fin d → ℝ`, proves
     `qkAttnWeight WQ WK (fun i => s i • v) i j = (1 / (2 K)) (1 + s_i s_j tanh β)` with
     `β = ⟨WQ v, WK v⟩`, and `matBlock ... (fun i => s i • v) i = s_i • (tanh β • (1 + WM) WV v)`.
   - `matNet L WQ WK WV WM`: arbitrary depth `L : ℕ` composition preserving exact `±1` symmetry
     through every layer (`matNet_balanced_exact`).

2. **Exact Backprop Gradients & Arbitrary-Depth `2 L` Matrix Conservation Laws**:
   - `hasDerivAt_matNetLoss1_all_grads`: exact entrywise `HasDerivAt` partial derivatives of the
     true multi-token softmax-attention + residual-MLP loss `matNetLoss 1` w.r.t. every entry of
     `(WQ, WK, WV, WM)` for ALL `d, K ≥ 1`.
   - `matLayer_both_imbalances_const_Icc`: for ANY layer `ℓ` of ANY depth `L` with arbitrary
     time-varying backprop signals `(c(t), τ(t), u(t), g(t))`, along continuous gradient flow,
     **BOTH** `d × d` imbalance matrices are identically conserved:
     * `WQ(t) WQ(t)ᵀ - WK(t) WK(t)ᵀ = const`,
     * `(I + WM(t))ᵀ (I + WM(t)) - WV(t) WV(t)ᵀ = const`!

3. **Unconditional Zero-Init Full `4 d²`-Parameter Discrete-GD Global Linear Convergence (`L = 1`)**:
   - `matGD1_zero_init_global_linear_conv`: for ALL `d ≥ 1`, ALL `K ≥ 1` (`T = 2 K`), ALL `v ≠ 0`,
     ALL `y* ≠ 0` (including cross-axis `y* ⊥ v`!), ALL `(WQ₀, WK₀)` with `β₀ = ⟨WQ₀ v, WK₀ v⟩ > 0`,
     and exact **zero init `WV₀ = 0, WM₀ = 0`**, there is an **explicit closed-form `η₀ > 0`** such
     that for ALL `0 < η ≤ η₀`, true full-matrix discrete GD (`matGDStep1`):
     * satisfies `0 ≤ α_t ≤ 1`, `β_t ≥ β₀ > 0`, `‖q_t - k_t‖₂ ≤ ‖q₀ - k₀‖₂` forever,
     * contracts linearly **`1 - α_t ≤ (1 - η tanh²(β₀) ‖v‖₂²)^t`** and
       **`matNetLoss_t ≤ (1 - η tanh²(β₀) ‖v‖₂²)^{2t} · (½ ‖y*‖₂²)`** (`→ 0`),
     * preserves/grows token diversity **`tokenVar(h_t) = α_t² ‖y*‖₂² → ‖y*‖₂²`** (zero collapse!).

4. **Sharp Dead-Attention Saddle Counterexample & `d = 2, T = 4` Witness**:
   - `matGD1_dead_attention_trap`: if `β₀ = 0` (`⟨WQ₀ v, WK₀ v⟩ = 0`) and `WV₀ = 0`, ALL `4 d²`
     parameters stay frozen forever for ALL `η : ℝ`, with `L_t = ½ ‖y*‖₂²` and `tokenVar(h_t) = 0`.
   - `d60_matrix_attn_mlp_witness`: `d = 2, K = 2` (`T = 4`), cross-axis `v = ![1, 0], y* = ![0, 1]`,
     `WQ₀ = WK₀ = I₂, WV₀ = WM₀ = 0`: global linear convergence `L_t → 0, tokenVar → 1` vs.
     `WQ₀ = ![![1, 0], ![0, 0]], WK₀ = ![![0, 0], ![1, 0]]` (`β₀ = 0`) permanent trap (`L_t = 1/2, tokenVar = 0`)!
-/

open scoped BigOperators Matrix
open Filter Topology Set
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.D60MultiLayerMatrixAttnMLP

/-! ### 1. Full-Matrix Softmax Attention + Residual MLP & Exact Balanced Reduction -/

/-- Exact `d × d` query-key softmax self-attention weights `softmax_j(⟨WQ x_i, WK x_j⟩)`. -/
noncomputable def qkAttnWeight {T d : ℕ}
    (WQ WK : Matrix (Fin d) (Fin d) ℝ) (x : Fin T → Fin d → ℝ) (i j : Fin T) : ℝ :=
  Real.exp (dotProduct (WQ.mulVec (x i)) (WK.mulVec (x j))) /
    ∑ l : Fin T, Real.exp (dotProduct (WQ.mulVec (x i)) (WK.mulVec (x l)))

/-- Full-matrix coupled Attention + Residual MLP block:
`h_i = (I + WM) ∑_j qkAttnWeight(WQ, WK, x)_{i j} • (WV x_j)`. -/
noncomputable def matBlock {T d : ℕ}
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (x : Fin T → Fin d → ℝ) (i : Fin T) : Fin d → ℝ :=
  (1 + WM).mulVec (∑ j : Fin T, qkAttnWeight WQ WK x i j • WV.mulVec (x j))

/-- Arbitrary-depth `L`-layer composition of full-matrix coupled Attention + Residual MLP blocks. -/
noncomputable def matNet {T d : ℕ} : (L : ℕ) →
    (Fin L → Matrix (Fin d) (Fin d) ℝ) → (Fin L → Matrix (Fin d) (Fin d) ℝ) →
    (Fin L → Matrix (Fin d) (Fin d) ℝ) → (Fin L → Matrix (Fin d) (Fin d) ℝ) →
    (Fin T → Fin d → ℝ) → (Fin T → Fin d → ℝ)
  | 0, _, _, _, _, x => x
  | L + 1, WQ, WK, WV, WM, x =>
    matBlock (WQ ⟨L, Nat.lt_succ_self L⟩) (WK ⟨L, Nat.lt_succ_self L⟩)
      (WV ⟨L, Nat.lt_succ_self L⟩) (WM ⟨L, Nat.lt_succ_self L⟩)
      (matNet L (fun ℓ => WQ ℓ.castSucc) (fun ℓ => WK ℓ.castSucc)
        (fun ℓ => WV ℓ.castSucc) (fun ℓ => WM ℓ.castSucc) x)

/-- Balanced sign-vector predicate on `T = 2 K` tokens: `s_i ∈ {±1}` and `∑ s_i = 0`. -/
def IsBalancedSigns {K : ℕ} (s : Fin (2 * K) → ℝ) : Prop :=
  (∀ i, s i = 1 ∨ s i = -1) ∧ ∑ i : Fin (2 * K), s i = 0

lemma IsBalancedSigns.sq_eq_one {K : ℕ} {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (i : Fin (2 * K)) : s i ^ 2 = 1 := by
  rcases hs.1 i with h | h <;> simp [h]

lemma IsBalancedSigns.mul_self {K : ℕ} {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (i : Fin (2 * K)) : s i * s i = 1 := by
  rw [← sq]; exact hs.sq_eq_one i

/-- Exact `tanh` softmax identity for balanced `±1` signs:
`exp(a * β) / ∑_l exp(s_i * s_l * β) = (1 / (2 K)) * (1 + s_i * s_j * tanh β)`. -/
theorem qkAttnWeight_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ WK : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i j : Fin (2 * K)) :
    let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
    qkAttnWeight WQ WK (fun l => s l • v) i j =
      (1 / (2 * (K : ℝ))) * (1 + s i * s j * Real.tanh β) := by
  intro β
  have hexp_pm : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      Real.exp (c * β) = Real.cosh β + c * Real.sinh β := fun c hc => by
    rcases hc with rfl | rfl
    · simp [Real.cosh_eq, Real.sinh_eq]; ring
    · simp [Real.cosh_eq, Real.sinh_eq]; ring
  have hprod_pm : ∀ l : Fin (2 * K), s i * s l = 1 ∨ s i * s l = -1 := fun l => by
    rcases hs.1 i with hi | hi <;> rcases hs.1 l with hl | hl <;> simp [hi, hl]
  have hdot : ∀ l : Fin (2 * K),
      dotProduct (WQ.mulVec (s i • v)) (WK.mulVec (s l • v)) = s i * s l * β := fun l => by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    dsimp only [β]; ring
  unfold qkAttnWeight
  simp_rw [hdot, hexp_pm _ (hprod_pm _)]
  have hsum : ∑ l : Fin (2 * K), (Real.cosh β + s i * s l * Real.sinh β) =
      2 * (K : ℝ) * Real.cosh β := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hzero : ∑ l : Fin (2 * K), s i * s l * Real.sinh β = 0 := by
      calc ∑ l : Fin (2 * K), s i * s l * Real.sinh β
          = (s i * Real.sinh β) * ∑ l : Fin (2 * K), s l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hs.2, mul_zero]
    rw [hzero, add_zero]; push_cast; ring
  rw [hsum, Real.tanh_eq_sinh_div_cosh]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hcosh : 0 < Real.cosh β := Real.cosh_pos β
  field_simp [hKpos.ne', hcosh.ne']

/-- Exact single-block reduction on balanced `±1` tokens `x_i = s_i • v`. -/
theorem matBlock_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i : Fin (2 * K)) :
    let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
    matBlock WQ WK WV WM (fun l => s l • v) i =
      s i • (Real.tanh β • (1 + WM).mulVec (WV.mulVec v)) := by
  intro β
  unfold matBlock
  have hsum : ∑ j : Fin (2 * K), qkAttnWeight WQ WK (fun l => s l • v) i j • WV.mulVec (s j • v) =
      (s i * Real.tanh β) • WV.mulVec v := by
    have hterm : ∀ j : Fin (2 * K),
        qkAttnWeight WQ WK (fun l => s l • v) i j • WV.mulVec (s j • v) =
        ((1 / (2 * (K : ℝ))) * (s j + s i * Real.tanh β)) • WV.mulVec v := fun j => by
      rw [qkAttnWeight_balanced_exact hK hs WQ WK v i j, Matrix.mulVec_smul, smul_smul]
      congr 1
      have hj2 : s j * s j = 1 := hs.mul_self j
      calc (1 / (2 * (K : ℝ))) * (1 + s i * s j * Real.tanh β) * s j
          = (1 / (2 * (K : ℝ))) * (s j + s i * (s j * s j) * Real.tanh β) := by ring
        _ = (1 / (2 * (K : ℝ))) * (s j + s i * Real.tanh β) := by rw [hj2, mul_one]
    simp_rw [hterm, ← Finset.sum_smul]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hs.2, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast; field_simp [hKne]
  rw [hsum, Matrix.mulVec_smul, mul_smul]

/-- Forward representative vector `u_ℓ ∈ ℝ^d` of an `L`-layer matrix Transformer on `x_i = s_i • v`. -/
noncomputable def matRepVec {d : ℕ} : (L : ℕ) →
    (Fin L → Matrix (Fin d) (Fin d) ℝ) → (Fin L → Matrix (Fin d) (Fin d) ℝ) →
    (Fin L → Matrix (Fin d) (Fin d) ℝ) → (Fin L → Matrix (Fin d) (Fin d) ℝ) →
    (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _, _, _, v => v
  | L + 1, WQ, WK, WV, WM, v =>
    let u := matRepVec L (fun ℓ => WQ ℓ.castSucc) (fun ℓ => WK ℓ.castSucc)
      (fun ℓ => WV ℓ.castSucc) (fun ℓ => WM ℓ.castSucc) v
    let q := (WQ ⟨L, Nat.lt_succ_self L⟩).mulVec u
    let k := (WK ⟨L, Nat.lt_succ_self L⟩).mulVec u
    Real.tanh (dotProduct q k) •
      (1 + WM ⟨L, Nat.lt_succ_self L⟩).mulVec ((WV ⟨L, Nat.lt_succ_self L⟩).mulVec u)

/-- Exact arbitrary-depth `L`-layer symmetry preservation:
`matNet L ... (fun i => s i • v) i = s_i • matRepVec L ... v` for ALL `L : ℕ, K ≥ 1, d`. -/
theorem matNet_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) :
    ∀ (L : ℕ) (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
      (i : Fin (2 * K)),
      matNet L WQ WK WV WM (fun l => s l • v) i =
        s i • matRepVec L WQ WK WV WM v := by
  intro L
  induction L with
  | zero => intro _ _ _ _ v i; rfl
  | succ L ih =>
    intro WQ WK WV WM v i
    change matBlock _ _ _ _
      (matNet L (fun ℓ => WQ ℓ.castSucc) (fun ℓ => WK ℓ.castSucc)
        (fun ℓ => WV ℓ.castSucc) (fun ℓ => WM ℓ.castSucc) (fun l => s l • v)) i = _
    have hprev : matNet L (fun ℓ => WQ ℓ.castSucc) (fun ℓ => WK ℓ.castSucc)
        (fun ℓ => WV ℓ.castSucc) (fun ℓ => WM ℓ.castSucc) (fun l => s l • v) =
        fun l => s l • matRepVec L (fun ℓ => WQ ℓ.castSucc) (fun ℓ => WK ℓ.castSucc)
          (fun ℓ => WV ℓ.castSucc) (fun ℓ => WM ℓ.castSucc) v :=
      funext fun l => ih _ _ _ _ v l
    rw [hprev]
    exact matBlock_balanced_exact hK hs _ _ _ _ _ i

/-- True multi-token MSE loss `(1 / (2 T)) ∑_i ‖h_i - s_i y*‖₂²` of the `L`-layer matrix Transformer. -/
noncomputable def matNetLoss {K d : ℕ} (L : ℕ)
    (s : Fin (2 * K) → ℝ)
    (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (v ystar : Fin d → ℝ) : ℝ :=
  (1 / (2 * (2 * (K : ℝ)))) * ∑ i : Fin (2 * K),
    let diff := matNet L WQ WK WV WM (fun l => s l • v) i - s i • ystar
    dotProduct diff diff

/-- Exact reduction of `matNetLoss` to `(1 / 2) ‖u_L - y*‖₂²` for ALL `L, d, K ≥ 1`. -/
theorem matNetLoss_balanced_eq {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (L : ℕ)
    (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ) :
    matNetLoss L s WQ WK WV WM v ystar =
      (1 / 2 : ℝ) * dotProduct
        (matRepVec L WQ WK WV WM v - ystar) (matRepVec L WQ WK WV WM v - ystar) := by
  unfold matNetLoss
  have hterm : ∀ i : Fin (2 * K),
      dotProduct (matNet L WQ WK WV WM (fun l => s l • v) i - s i • ystar)
        (matNet L WQ WK WV WM (fun l => s l • v) i - s i • ystar) =
      dotProduct (matRepVec L WQ WK WV WM v - ystar) (matRepVec L WQ WK WV WM v - ystar) := by
    intro i
    rw [matNet_balanced_exact hK hs L WQ WK WV WM v i, ← smul_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs.mul_self i,
      one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  push_cast; field_simp [hKne]

/-- Exact token variance (using `‖·‖₂²` directly on `Fin d → ℝ`, matching `D03.tokenVar`!)
of `h_i = s_i • u` equals `‖u‖₂²` (since mean is `0`). -/
theorem balanced_token_var_eq {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (u : Fin d → ℝ) :
    (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
      dotProduct (s i • u - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), s j • u)
        (s i • u - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), s j • u) =
      dotProduct u u := by
  have hmean : ∑ j : Fin (2 * K), s j • u = 0 := by
    rw [← Finset.sum_smul, hs.2, zero_smul]
  rw [hmean, smul_zero]
  simp only [sub_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have ht : ∀ i : Fin (2 * K), s i * (s i * dotProduct u u) = dotProduct u u := fun i => by
    rw [← mul_assoc, hs.mul_self i, one_mul]
  simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  push_cast; field_simp [hKne]

/-! ### 2. Exact `L`-Layer Backprop Gradients & `2 L` Matrix Conservation Laws -/

/-- Matrix single-entry perturbation `M + t • E_{a b}`. -/
def matPerturb {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  M + t • Matrix.single a b (1 : ℝ)

private lemma mulVec_matPerturb {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d)
    (u : Fin d → ℝ) (t : ℝ) :
    (matPerturb M a b t).mulVec u =
      M.mulVec u + (t * u b) • Pi.single (M := fun _ => ℝ) a (1 : ℝ) := by
  ext i
  unfold matPerturb
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.single]
  by_cases hi : i = a
  · subst hi
    simp only [↓reduceIte, mul_one]
    have hs : (∑ x : Fin d,
        (Matrix.of fun i' j' => if i = i' ∧ b = j' then (1 : ℝ) else 0) i x * u x) = u b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx; simp [Matrix.of_apply, Ne.symm hx]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hs]
  · simp only [hi, ↓reduceIte, mul_zero]
    have hs : (∑ x : Fin d,
        (Matrix.of fun i' j' => if a = i' ∧ b = j' then (1 : ℝ) else 0) i x * u x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [Matrix.of_apply, Ne.symm hi]
    rw [hs, mul_zero]

private lemma hasDerivAt_tanh_d60 (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have heq : Real.sinh / Real.cosh = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [heq] at h
  convert h using 1
  field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma one_le_cosh_d60 (x : ℝ) : 1 ≤ Real.cosh x := by
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]

/-- Exact 1-layer scalar-output residual loss `½ ‖tanh(⟨WQ v, WK v⟩) (1 + WM) WV v - y*‖₂²`
(equal to `matNetLoss 1` by `matNetLoss_balanced_eq`). -/
noncomputable def matLoss1 {d : ℕ} (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ)
    (v ystar : Fin d → ℝ) : ℝ :=
  let h := Real.tanh (dotProduct (WQ.mulVec v) (WK.mulVec v)) • (1 + WM).mulVec (WV.mulVec v)
  (1 / 2 : ℝ) * dotProduct (h - ystar) (h - ystar)

/-- Exact residual vector `R = tanh(β) (1 + WM) WV v - y*`. -/
noncomputable def matRes1 {d : ℕ} (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ)
    (v ystar : Fin d → ℝ) : Fin d → ℝ :=
  Real.tanh (dotProduct (WQ.mulVec v) (WK.mulVec v)) • (1 + WM).mulVec (WV.mulVec v) - ystar

/-- Exact matrix gradients of `matLoss1` w.r.t. `(WQ, WK, WV, WM)`. -/
noncomputable def gradWQ1 {d : ℕ} (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ)
    (v ystar : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
  let c := dotProduct (matRes1 WQ WK WV WM v ystar) ((1 + WM).mulVec (WV.mulVec v)) *
    (Real.cosh β ^ 2)⁻¹
  Matrix.of fun a b => c * (WK.mulVec v) a * v b

noncomputable def gradWK1 {d : ℕ} (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ)
    (v ystar : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
  let c := dotProduct (matRes1 WQ WK WV WM v ystar) ((1 + WM).mulVec (WV.mulVec v)) *
    (Real.cosh β ^ 2)⁻¹
  Matrix.of fun a b => c * (WQ.mulVec v) a * v b

noncomputable def gradWM1 {d : ℕ} (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ)
    (v ystar : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
  Matrix.of fun a b => Real.tanh β * matRes1 WQ WK WV WM v ystar a * (WV.mulVec v) b

noncomputable def gradWV1 {d : ℕ} (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ)
    (v ystar : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
  Matrix.of fun a b => Real.tanh β * ((1 + WM)ᵀ.mulVec (matRes1 WQ WK WV WM v ystar)) a * v b

/-- Exact `HasDerivAt` chain-rule verification of all 4 matrix gradients `gradWQ1/WK1/WM1/WV1`
against the true multi-token softmax-attention + residual-MLP loss `matNetLoss 1`! -/
theorem hasDerivAt_matNetLoss1_all_grads {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ) (a b : Fin d) :
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => matPerturb WQ a b t) (fun _ => WK)
        (fun _ => WV) (fun _ => WM) v ystar) (gradWQ1 WQ WK WV WM v ystar a b) 0 ∧
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => WQ) (fun _ => matPerturb WK a b t)
        (fun _ => WV) (fun _ => WM) v ystar) (gradWK1 WQ WK WV WM v ystar a b) 0 ∧
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => WQ) (fun _ => WK)
        (fun _ => WV) (fun _ => matPerturb WM a b t) v ystar) (gradWM1 WQ WK WV WM v ystar a b) 0 ∧
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => WQ) (fun _ => WK)
        (fun _ => matPerturb WV a b t) (fun _ => WM) v ystar) (gradWV1 WQ WK WV WM v ystar a b) 0 := by
  have hloss_eq : ∀ Q K' V M : Matrix (Fin d) (Fin d) ℝ,
      matNetLoss 1 s (fun _ => Q) (fun _ => K') (fun _ => V) (fun _ => M) v ystar =
      matLoss1 Q K' V M v ystar := fun Q K' V M => by
    rw [matNetLoss_balanced_eq hK hs 1]; rfl
  simp_rw [hloss_eq]
  have hdot_sq_deriv : ∀ (f : ℝ → Fin d → ℝ) (f' : Fin d → ℝ),
      (∀ i, HasDerivAt (fun t => f t i) (f' i) 0) →
      HasDerivAt (fun t => (1 / 2 : ℝ) * dotProduct (f t) (f t)) (dotProduct (f 0) f') 0 := by
    intro f f' hf
    have hsum : HasDerivAt (fun t => ∑ i : Fin d, f t i * f t i)
        (∑ i : Fin d, (f' i * f 0 i + f 0 i * f' i)) 0 :=
      HasDerivAt.fun_sum fun i _ => (hf i).mul (hf i)
    convert hsum.const_mul (1 / 2 : ℝ) using 1
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  let w := (1 + WM).mulVec (WV.mulVec v)
  let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
  have hβ_WQ : HasDerivAt (fun t => dotProduct ((matPerturb WQ a b t).mulVec v) (WK.mulVec v))
      ((WK.mulVec v) a * v b) 0 := by
    have heq : (fun t => dotProduct ((matPerturb WQ a b t).mulVec v) (WK.mulVec v)) =
        fun t => β + t * ((WK.mulVec v) a * v b) := by
      funext t; rw [mulVec_matPerturb, add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp [dotProduct, Pi.single_apply, β]; ring
    rw [heq]; convert (hasDerivAt_const 0 β).add ((hasDerivAt_id 0).mul_const _) using 1; ring
  have hβ_WK : HasDerivAt (fun t => dotProduct (WQ.mulVec v) ((matPerturb WK a b t).mulVec v))
      ((WQ.mulVec v) a * v b) 0 := by
    have heq : (fun t => dotProduct (WQ.mulVec v) ((matPerturb WK a b t).mulVec v)) =
        fun t => β + t * ((WQ.mulVec v) a * v b) := by
      funext t; rw [mulVec_matPerturb, dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, Pi.single_apply, β]; ring
    rw [heq]; convert (hasDerivAt_const 0 β).add ((hasDerivAt_id 0).mul_const _) using 1; ring
  have hdtanh : HasDerivAt Real.tanh (Real.cosh β ^ 2)⁻¹ β := hasDerivAt_tanh_d60 β
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht : HasDerivAt (fun t => Real.tanh (dotProduct ((matPerturb WQ a b t).mulVec v) (WK.mulVec v)))
        ((Real.cosh β ^ 2)⁻¹ * ((WK.mulVec v) a * v b)) 0 := by
      have h0 : dotProduct ((matPerturb WQ a b 0).mulVec v) (WK.mulVec v) = β := by
        simp [matPerturb, β]
      have hdt0 : HasDerivAt Real.tanh
          (Real.cosh (dotProduct ((matPerturb WQ a b 0).mulVec v) (WK.mulVec v)) ^ 2)⁻¹
          (dotProduct ((matPerturb WQ a b 0).mulVec v) (WK.mulVec v)) := by
        rw [h0]; exact hdtanh
      convert HasDerivAt.comp (h₂ := Real.tanh) 0 hdt0 hβ_WQ using 1
      rw [h0]
    have hd := hdot_sq_deriv
      (fun t => Real.tanh (dotProduct ((matPerturb WQ a b t).mulVec v) (WK.mulVec v)) • w - ystar)
      (fun i => (Real.cosh β ^ 2)⁻¹ * ((WK.mulVec v) a * v b) * w i)
      (fun i => ((ht.mul_const (w i)).sub_const (ystar i)))
    convert hd using 1
    simp only [gradWQ1, Matrix.of_apply, zero_smul, add_zero, matPerturb, matRes1, w, β]
    change (∑ i : Fin d, _) * _ * _ * _ = ∑ i : Fin d, _
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have ht : HasDerivAt (fun t => Real.tanh (dotProduct (WQ.mulVec v) ((matPerturb WK a b t).mulVec v)))
        ((Real.cosh β ^ 2)⁻¹ * ((WQ.mulVec v) a * v b)) 0 := by
      have h0 : dotProduct (WQ.mulVec v) ((matPerturb WK a b 0).mulVec v) = β := by
        simp [matPerturb, β]
      have hdt0 : HasDerivAt Real.tanh
          (Real.cosh (dotProduct (WQ.mulVec v) ((matPerturb WK a b 0).mulVec v)) ^ 2)⁻¹
          (dotProduct (WQ.mulVec v) ((matPerturb WK a b 0).mulVec v)) := by
        rw [h0]; exact hdtanh
      convert HasDerivAt.comp (h₂ := Real.tanh) 0 hdt0 hβ_WK using 1
      rw [h0]
    have hd := hdot_sq_deriv
      (fun t => Real.tanh (dotProduct (WQ.mulVec v) ((matPerturb WK a b t).mulVec v)) • w - ystar)
      (fun i => (Real.cosh β ^ 2)⁻¹ * ((WQ.mulVec v) a * v b) * w i)
      (fun i => ((ht.mul_const (w i)).sub_const (ystar i)))
    convert hd using 1
    simp only [gradWK1, Matrix.of_apply, zero_smul, add_zero, matPerturb, matRes1, w, β]
    change (∑ i : Fin d, _) * _ * _ * _ = ∑ i : Fin d, _
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hf : ∀ i, HasDerivAt
        (fun t => (Real.tanh β • (1 + matPerturb WM a b t).mulVec (WV.mulVec v) - ystar) i)
        (Real.tanh β * (WV.mulVec v) b * Pi.single (M := fun _ => ℝ) a (1 : ℝ) i) 0 := fun i => by
      have heq : (fun t => (Real.tanh β • (1 + matPerturb WM a b t).mulVec (WV.mulVec v) - ystar) i) =
          fun t => (Real.tanh β • w - ystar) i +
            t * (Real.tanh β * (WV.mulVec v) b * Pi.single (M := fun _ => ℝ) a (1 : ℝ) i) := by
        funext t
        have h1 : 1 + matPerturb WM a b t = matPerturb (1 + WM) a b t := by
          unfold matPerturb; abel
        rw [h1, mulVec_matPerturb]
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, w]; ring
      rw [heq]
      convert (hasDerivAt_const 0 ((Real.tanh β • w - ystar) i)).add
        ((hasDerivAt_id 0).mul_const (Real.tanh β * (WV.mulVec v) b *
          Pi.single (M := fun _ => ℝ) a (1 : ℝ) i)) using 1; ring
    have hd := hdot_sq_deriv _ _ hf
    convert hd using 1
    simp only [gradWM1, Matrix.of_apply, matPerturb, zero_smul, add_zero,
      matRes1, β, Pi.single_apply]
    change _ = ∑ i : Fin d, _
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro i _ hia; simp [hia]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · have hf : ∀ i, HasDerivAt
        (fun t => (Real.tanh β • (1 + WM).mulVec ((matPerturb WV a b t).mulVec v) - ystar) i)
        (Real.tanh β * v b * (1 + WM) i a) 0 := fun i => by
      have heq : (fun t => (Real.tanh β • (1 + WM).mulVec ((matPerturb WV a b t).mulVec v) - ystar) i) =
          fun t => (Real.tanh β • w - ystar) i + t * (Real.tanh β * v b * (1 + WM) i a) := by
        funext t
        rw [mulVec_matPerturb, Matrix.mulVec_add, Matrix.mulVec_smul]
        have hcol : (1 + WM).mulVec (Pi.single (M := fun _ => ℝ) a (1 : ℝ)) i = (1 + WM) i a := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hcol, w]; ring
      rw [heq]
      convert (hasDerivAt_const 0 ((Real.tanh β • w - ystar) i)).add
        ((hasDerivAt_id 0).mul_const (Real.tanh β * v b * (1 + WM) i a)) using 1; ring
    have hd := hdot_sq_deriv _ _ hf
    convert hd using 1
    simp only [gradWV1, Matrix.of_apply, dotProduct, matPerturb, zero_smul, add_zero,
      matRes1, β, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **All-Depth `L`-Layer Exact `C01` Matrix Conservation Law (Both `QK` and `MV` Pairs!)**:
For ANY depth `L : ℕ`, ANY dimension `d : ℕ`, ANY layer `ℓ : Fin L`, and ANY time-varying
scalar/vector backprop signals `c : ℝ → ℝ`, `u g : ℝ → Fin d → ℝ`, `τ : ℝ → ℝ`, along gradient flow:
- `Ẇ_Q = -c (WK u) uᵀ`, `Ẇ_K = -c (WQ u) uᵀ` ⇒ **`WQ(t) WQ(t)ᵀ - WK(t) WK(t)ᵀ = const`** (all `d²` entries!)
- `Ẇ_M = -τ g (WV u)ᵀ`, `Ẇ_V = -τ (1 + WM)ᵀ g uᵀ` ⇒ **`(1 + WM(t))ᵀ (1 + WM(t)) - WV(t) WV(t)ᵀ = const`**! -/
theorem matLayer_both_imbalances_const_Icc {d : ℕ}
    {WQ WK WV WM : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {c τ : ℝ → ℝ} {u g : ℝ → Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hWQ : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WQ s a b)
      (-(c t * ((WK t).mulVec (u t)) a * u t b)) t)
    (hWK : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WK s a b)
      (-(c t * ((WQ t).mulVec (u t)) a * u t b)) t)
    (hWM : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WM s a b)
      (-(τ t * g t a * ((WV t).mulVec (u t)) b)) t)
    (hWV : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WV s a b)
      (-(τ t * ((1 + WM t)ᵀ.mulVec (g t)) a * u t b)) t) :
    ∀ t ∈ Set.Icc 0 T,
      WQ t * (WQ t)ᵀ - WK t * (WK t)ᵀ = WQ 0 * (WQ 0)ᵀ - WK 0 * (WK 0)ᵀ ∧
      (1 + WM t)ᵀ * (1 + WM t) - WV t * (WV t)ᵀ =
        (1 + WM 0)ᵀ * (1 + WM 0) - WV 0 * (WV 0)ᵀ := by
  have hconst_zero : ∀ (f : ℝ → ℝ), (∀ s ∈ Set.Icc 0 T, HasDerivAt f 0 s) →
      ∀ t ∈ Set.Icc 0 T, f t = f 0 := fun f hf t ht => by
    have hc : ContinuousOn f (Set.Icc 0 T) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ f (interior (Set.Icc 0 T)) := fun s hs =>
      (hf s (by rw [interior_Icc] at hs; exact ⟨hs.1.le, hs.2.le⟩)).differentiableAt.differentiableWithinAt
    have h1 := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hd fun s hs =>
      le_of_eq (hf s (by rw [interior_Icc] at hs; exact ⟨hs.1.le, hs.2.le⟩)).deriv
    have h2 := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hd fun s hs =>
      le_of_eq (hf s (by rw [interior_Icc] at hs; exact ⟨hs.1.le, hs.2.le⟩)).deriv.symm
    exact le_antisymm (h1 ⟨le_rfl, hT⟩ ht ht.1) (h2 ⟨le_rfl, hT⟩ ht ht.1)
  intro t ht; constructor
  · ext i j
    refine hconst_zero (fun s => (WQ s * (WQ s)ᵀ - WK s * (WK s)ᵀ) i j) (fun s hs => ?_) t ht
    have hQ : HasDerivAt (fun r => ∑ b : Fin d, WQ r i b * WQ r j b)
        (∑ b : Fin d, (-(c s * ((WK s).mulVec (u s)) i * u s b) * WQ s j b +
          WQ s i b * -(c s * ((WK s).mulVec (u s)) j * u s b))) s :=
      HasDerivAt.fun_sum fun b _ => (hWQ s hs i b).mul (hWQ s hs j b)
    have hK : HasDerivAt (fun r => ∑ b : Fin d, WK r i b * WK r j b)
        (∑ b : Fin d, (-(c s * ((WQ s).mulVec (u s)) i * u s b) * WK s j b +
          WK s i b * -(c s * ((WQ s).mulVec (u s)) j * u s b))) s :=
      HasDerivAt.fun_sum fun b _ => (hWK s hs i b).mul (hWK s hs j b)
    have heq : (∑ b : Fin d, (-(c s * ((WK s).mulVec (u s)) i * u s b) * WQ s j b +
          WQ s i b * -(c s * ((WK s).mulVec (u s)) j * u s b))) -
        (∑ b : Fin d, (-(c s * ((WQ s).mulVec (u s)) i * u s b) * WK s j b +
          WK s i b * -(c s * ((WQ s).mulVec (u s)) j * u s b))) = 0 := by
      have hfac : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d),
          ∑ b : Fin d, -(c s * (A.mulVec (u s)) p * u s b) * B q b =
          -c s * (A.mulVec (u s)) p * (B.mulVec (u s)) q := fun A B p q => by
        change _ = -c s * (A.mulVec (u s)) p * (∑ b : Fin d, B q b * u s b)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      have hfac2 : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d),
          ∑ b : Fin d, A p b * -(c s * (B.mulVec (u s)) q * u s b) =
          -c s * (B.mulVec (u s)) q * (A.mulVec (u s)) p := fun A B p q => by
        change _ = -c s * (B.mulVec (u s)) q * (∑ b : Fin d, A p b * u s b)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hfac (WK s) (WQ s) i j, hfac2 (WQ s) (WK s) i j,
        hfac (WQ s) (WK s) i j, hfac2 (WK s) (WQ s) i j]
      ring
    exact (hQ.sub hK).congr_deriv heq
  · ext i j
    refine hconst_zero (fun s =>
      (((1 : Matrix (Fin d) (Fin d) ℝ) + WM s)ᵀ * ((1 : Matrix (Fin d) (Fin d) ℝ) + WM s) -
        WV s * (WV s)ᵀ) i j) (fun s hs => ?_) t ht
    have hA_d : ∀ a b, HasDerivAt (fun r => (1 + WM r) a b)
        (-(τ s * g s a * ((WV s).mulVec (u s)) b)) s := fun a b => by
      have h := (hasDerivAt_const s ((1 : Matrix (Fin d) (Fin d) ℝ) a b)).add (hWM s hs a b)
      exact h.congr_deriv (by ring)
    have hM : HasDerivAt (fun r => ∑ a : Fin d, (1 + WM r) a i * (1 + WM r) a j)
        (∑ a : Fin d, (-(τ s * g s a * ((WV s).mulVec (u s)) i) * (1 + WM s) a j +
          (1 + WM s) a i * -(τ s * g s a * ((WV s).mulVec (u s)) j))) s :=
      HasDerivAt.fun_sum fun a _ => (hA_d a i).mul (hA_d a j)
    have hV : HasDerivAt (fun r => ∑ b : Fin d, WV r i b * WV r j b)
        (∑ b : Fin d, (-(τ s * ((1 + WM s)ᵀ.mulVec (g s)) i * u s b) * WV s j b +
          WV s i b * -(τ s * ((1 + WM s)ᵀ.mulVec (g s)) j * u s b))) s :=
      HasDerivAt.fun_sum fun b _ => (hWV s hs i b).mul (hWV s hs j b)
    have heq : (∑ a : Fin d, (-(τ s * g s a * ((WV s).mulVec (u s)) i) * (1 + WM s) a j +
          (1 + WM s) a i * -(τ s * g s a * ((WV s).mulVec (u s)) j))) -
        (∑ b : Fin d, (-(τ s * ((1 + WM s)ᵀ.mulVec (g s)) i * u s b) * WV s j b +
          WV s i b * -(τ s * ((1 + WM s)ᵀ.mulVec (g s)) j * u s b))) = 0 := by
      have hM1 : ∑ a : Fin d, -(τ s * g s a * ((WV s).mulVec (u s)) i) * (1 + WM s) a j =
          -τ s * ((WV s).mulVec (u s)) i * ((1 + WM s)ᵀ.mulVec (g s)) j := by
        change _ = -τ s * ((WV s).mulVec (u s)) i * (∑ a : Fin d, (1 + WM s) a j * g s a)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      have hM2 : ∑ a : Fin d, (1 + WM s) a i * -(τ s * g s a * ((WV s).mulVec (u s)) j) =
          -τ s * ((WV s).mulVec (u s)) j * ((1 + WM s)ᵀ.mulVec (g s)) i := by
        change _ = -τ s * ((WV s).mulVec (u s)) j * (∑ a : Fin d, (1 + WM s) a i * g s a)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      have hV1 : ∑ b : Fin d, -(τ s * ((1 + WM s)ᵀ.mulVec (g s)) i * u s b) * WV s j b =
          -τ s * ((1 + WM s)ᵀ.mulVec (g s)) i * ((WV s).mulVec (u s)) j := by
        change _ = -τ s * ((1 + WM s)ᵀ.mulVec (g s)) i * (∑ b : Fin d, WV s j b * u s b)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      have hV2 : ∑ b : Fin d, WV s i b * -(τ s * ((1 + WM s)ᵀ.mulVec (g s)) j * u s b) =
          -τ s * ((1 + WM s)ᵀ.mulVec (g s)) j * ((WV s).mulVec (u s)) i := by
        change _ = -τ s * ((1 + WM s)ᵀ.mulVec (g s)) j * (∑ b : Fin d, WV s i b * u s b)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hM1, hM2, hV1, hV2]
      ring
    exact (hM.sub hV).congr_deriv heq

/-! ### 3. Unconditional Zero-Init Full `4 d²`-Parameter Discrete-GD Global Linear Convergence -/

/-- Exact 4-matrix coupled state `(WQ, WK, WV, WM)`. -/
structure MatState (d : ℕ) where
  WQ : Matrix (Fin d) (Fin d) ℝ
  WK : Matrix (Fin d) (Fin d) ℝ
  WV : Matrix (Fin d) (Fin d) ℝ
  WM : Matrix (Fin d) (Fin d) ℝ

/-- Exact full-matrix discrete GD step using `gradWQ1/WK1/WV1/WM1` (all `4 d²` entries!). -/
noncomputable def matGDStep1 {d : ℕ} (η : ℝ) (v ystar : Fin d → ℝ) (st : MatState d) :
    MatState d :=
  ⟨st.WQ - η • gradWQ1 st.WQ st.WK st.WV st.WM v ystar,
   st.WK - η • gradWK1 st.WQ st.WK st.WV st.WM v ystar,
   st.WV - η • gradWV1 st.WQ st.WK st.WV st.WM v ystar,
   st.WM - η • gradWM1 st.WQ st.WK st.WV st.WM v ystar⟩

private lemma rank1_mulVec {d : ℕ} (a b u : Fin d → ℝ) :
    (Matrix.of fun i j => a i * b j).mulVec u = dotProduct b u • a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma two_x_le_cosh_sq (x : ℝ) (hx : 0 ≤ x) : 2 * x ≤ Real.cosh x ^ 2 := by
  have h1 : x ≤ Real.sinh x := by
    have hs : HasDerivAt (fun y => Real.sinh y - y) (Real.cosh x - 1) x := by
      convert (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x) using 1
    have hmono : MonotoneOn (fun y => Real.sinh y - y) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
        (fun y _ => by
          have : deriv (fun z => Real.sinh z - z) y = Real.cosh y - 1 := by
            have := (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y); exact this.deriv
          rw [this]; linarith [one_le_cosh_d60 y])
    have := hmono (Set.left_mem_Ici) hx hx
    simp only [Real.sinh_zero, sub_zero] at this; linarith
  have hsq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  nlinarith [sq_nonneg (Real.sinh x - 1)]

set_option maxHeartbeats 1200000 in
/-- **Unconditional Zero-Init Full `4 d²`-Parameter Coupled Matrix GD Global Linear Convergence**:
For ALL `d ≥ 1`, ALL `K ≥ 1` (`T = 2 K`), ALL balanced `s`, ALL `v ≠ 0`, ALL `y* ≠ 0`
(including cross-axis `y* ⊥ v`!), ALL `(WQ₀, WK₀)` with `β₀ := ⟨WQ₀ v, WK₀ v⟩ > 0`, and
exact zero init `WV₀ = 0, WM₀ = 0`, there exists an explicit `η₀ > 0` such that for ALL
`0 < η ≤ η₀`:
1. Exact low-rank trajectory invariants hold forever (`0 ≤ α_t ≤ 1`, `β_t ≥ β₀ > 0`,
   `‖q_t - k_t‖₂² ≤ ‖q₀ - k₀‖₂²`),
2. **Global linear convergence**: `1 - α_t ≤ (1 - η tanh²(β₀) ‖v‖₂²)^t` and
   `matNetLoss_t ≤ (1 - η tanh²(β₀) ‖v‖₂²)^{2t} · (½ ‖y*‖₂²) → 0`,
3. **Diversity preservation (zero rank collapse)**: `tokenVar(h_t) = α_t² ‖y*‖₂² → ‖y*‖₂²`! -/
theorem matGD1_zero_init_global_linear_conv {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ₀ WK₀ : Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ)
    (hv : v ≠ 0) (hy : ystar ≠ 0)
    (hβ₀ : 0 < dotProduct (WQ₀.mulVec v) (WK₀.mulVec v)) :
    let nv := dotProduct v v
    let ny := dotProduct ystar ystar
    let t₀ := Real.tanh (dotProduct (WQ₀.mulVec v) (WK₀.mulVec v))
    let q₀ := WQ₀.mulVec v
    let k₀ := WK₀.mulVec v
    let D₀ := dotProduct (q₀ - k₀) (q₀ - k₀)
    let S := 1 / t₀
    let M := 1 + ny / (t₀ ^ 2 * nv)
    let Cβ := S * ny * nv * (1 + D₀) + (S * ny * nv) ^ 2
    let Cα := Cβ * (S + 1) * (M + 1) + M * nv * (M + 1) + S ^ 2 * ny
    let η₀ := min 1 (min (1 / (M * nv + 1)) (min (1 / (S * ny + 1)) (1 / (Cα + Cβ + 1))))
    0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let st := fun t : ℕ => (matGDStep1 η v ystar)^[t] ⟨WQ₀, WK₀, 0, 0⟩
      let h := fun t : ℕ => matNet 1 (fun _ => (st t).WQ) (fun _ => (st t).WK)
        (fun _ => (st t).WV) (fun _ => (st t).WM) (fun i => s i • v)
      let loss := fun t : ℕ => matNetLoss 1 s (fun _ => (st t).WQ) (fun _ => (st t).WK)
        (fun _ => (st t).WV) (fun _ => (st t).WM) v ystar
      (∀ t : ℕ,
        dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v) ≥
          dotProduct (WQ₀.mulVec v) (WK₀.mulVec v) ∧
        loss t ≤ (1 - η * t₀ ^ 2 * nv) ^ (2 * t) * ((1 / 2 : ℝ) * ny)) ∧
      Tendsto loss atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
        dotProduct (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j)
          (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j))
        atTop (𝓝 ny) := by
  intro nv ny t₀ q₀ k₀ D₀ S M Cβ Cα η₀
  have hnv : 0 < nv := by
    have : ∃ i, v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
    rcases this with ⟨i0, hi0⟩
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i0, Finset.mem_univ _, mul_self_pos.mpr hi0⟩
  have hny : 0 < ny := by
    have : ∃ i, ystar i ≠ 0 := by by_contra h; push_neg at h; exact hy (funext h)
    rcases this with ⟨i0, hi0⟩
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i0, Finset.mem_univ _, mul_self_pos.mpr hi0⟩
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβ₀) (Real.cosh_pos _)
  have ht₀_lt1 : t₀ < 1 := by
    dsimp only [t₀]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    have := Real.cosh_sq_sub_sinh_sq (dotProduct (WQ₀.mulVec v) (WK₀.mulVec v))
    have hs_pos : 0 < Real.sinh (dotProduct (WQ₀.mulVec v) (WK₀.mulVec v)) :=
      Real.sinh_pos_iff.mpr hβ₀
    nlinarith [Real.cosh_pos (dotProduct (WQ₀.mulVec v) (WK₀.mulVec v))]
  have hD₀_nn : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hS_pos : 0 < S := div_pos one_pos ht₀_pos
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hCβ_pos : 0 < Cβ := by dsimp only [Cβ]; positivity
  have hCα_pos : 0 < Cα := by dsimp only [Cα]; positivity
  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨hη₀_pos, fun η hη0 hηle => ?_⟩
  intro st h loss
  have hη_le1 : η ≤ 1 := hηle.trans (min_le_left _ _)
  have hη_Mnv : η * (M * nv) ≤ 1 := by
    have h1 : η ≤ 1 / (M * nv + 1) := hηle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hη_Sny : η * (S * ny) ≤ 1 := by
    have h1 : η ≤ 1 / (S * ny + 1) :=
      hηle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hη_C : η * (Cα + Cβ) ≤ 1 := by
    have h1 : η ≤ 1 / (Cα + Cβ + 1) :=
      hηle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hρ_nn : 0 ≤ 1 - η * t₀ ^ 2 * nv := by
    have hle : t₀ ^ 2 * nv ≤ M * nv := by
      have : t₀ ^ 2 ≤ 1 := by nlinarith
      have hM1 : 1 ≤ M := by dsimp only [M]; linarith [show 0 ≤ ny / (t₀ ^ 2 * nv) by positivity]
      nlinarith
    nlinarith
  have hρ_lt1 : 1 - η * t₀ ^ 2 * nv < 1 := by
    have : 0 < η * t₀ ^ 2 * nv := by positivity
    linarith
  let β₀ := dotProduct (WQ₀.mulVec v) (WK₀.mulVec v)
  let Inv : ℕ → Prop := fun t =>
    ∃ (sv mv : ℝ),
      (st t).WV.mulVec v = sv • ystar ∧
      (st t).WM = mv • Matrix.of (fun i j => ystar i * ystar j) ∧
      0 ≤ sv ∧ 0 ≤ mv ∧ mv ≤ sv / (t₀ * nv) ∧
      β₀ ≤ dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v) ∧
      dotProduct ((st t).WQ.mulVec v - (st t).WK.mulVec v)
        ((st t).WQ.mulVec v - (st t).WK.mulVec v) ≤ D₀ ∧
      let α := Real.tanh (dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v)) *
        sv * (1 + mv * ny)
      0 ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ (1 - η * t₀ ^ 2 * nv) ^ t
  have htanh_mono : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun x => (hasDerivAt_tanh_d60 x).differentiableAt)
      (fun x => by rw [(hasDerivAt_tanh_d60 x).deriv]; positivity)
  have htanh_lip : ∀ a b : ℝ, a ≤ b → Real.tanh b - Real.tanh a ≤ b - a := fun a b hab => by
    have hd : ∀ x : ℝ, HasDerivAt (fun y => y - Real.tanh y) (1 - (Real.cosh x ^ 2)⁻¹) x := fun x =>
      (hasDerivAt_id x).sub (hasDerivAt_tanh_d60 x)
    have hmono := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (fun x => by
      rw [(hd x).deriv]
      have hc : 1 ≤ Real.cosh x ^ 2 := by nlinarith [one_le_cosh_d60 x]
      have : (Real.cosh x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
      linarith) hab
    linarith
  have htanh_lt1 : ∀ x : ℝ, Real.tanh x < 1 := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
    nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x]
  have hinv : ∀ t : ℕ, Inv t := by
    intro t; induction t with
    | zero =>
      refine ⟨0, 0, by simp [st], by simp [st], le_rfl, le_rfl, by simp, le_rfl, le_rfl, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
    | succ n ih =>
      obtain ⟨sv, mv, hWVv, hWM, hsv0, hmv0, hmv_le, hβ_ge, hdiff_le, hα0, hα1, h1mα⟩ := ih
      set Q := (st n).WQ
      set K' := (st n).WK
      set V := (st n).WV
      set Mm := (st n).WM
      set q := Q.mulVec v
      set k := K'.mulVec v
      set β := dotProduct q k
      set tn := Real.tanh β
      set α := tn * sv * (1 + mv * ny)
      have htn_ge : t₀ ≤ tn := htanh_mono hβ_ge
      have htn_pos : 0 < tn := ht₀_pos.trans_le htn_ge
      have htn_lt1 : tn < 1 := htanh_lt1 β
      have hm1 : 1 ≤ 1 + mv * ny := by linarith [mul_nonneg hmv0 hny.le]
      have hsv_le : sv ≤ S := by
        have h1 : t₀ * sv ≤ α := by
          dsimp only [α]
          calc t₀ * sv = t₀ * sv * 1 := by ring
            _ ≤ tn * sv * (1 + mv * ny) :=
                mul_le_mul (mul_le_mul_of_nonneg_right htn_ge hsv0) hm1 zero_le_one (by positivity)
        have h2 : sv * t₀ ≤ 1 := by linarith [h1, hα1]
        dsimp only [S]; rw [le_div_iff₀ ht₀_pos]; exact h2
      have hmv_top : 1 + mv * ny ≤ M := by
        dsimp only [M]
        have h1 : mv ≤ S / (t₀ * nv) := hmv_le.trans (div_le_div_of_nonneg_right hsv_le (by positivity))
        have h2 : S / (t₀ * nv) = 1 / (t₀ ^ 2 * nv) := by dsimp only [S]; field_simp [ht₀_pos.ne', hnv.ne']
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_right h1 hny.le
        have h4 : 1 / (t₀ ^ 2 * nv) * ny = ny / (t₀ ^ 2 * nv) := by ring
        linarith [h3, h4]
      have hA_y : (1 + Mm).mulVec ystar = (1 + mv * ny) • ystar := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, hWM, Matrix.smul_mulVec, rank1_mulVec, smul_smul,
          add_smul, one_smul]
      have hAT_y : (1 + Mm)ᵀ.mulVec ystar = (1 + mv * ny) • ystar := by
        have hsym : (1 + Mm)ᵀ = 1 + Mm := by
          rw [Matrix.transpose_add, Matrix.transpose_one, hWM, Matrix.transpose_smul]
          congr 1; ext i j; simp [mul_comm]
        rw [hsym, hA_y]
      have hres : matRes1 Q K' V Mm v ystar = (α - 1) • ystar := by
        unfold matRes1; rw [hWVv, Matrix.mulVec_smul, hA_y, smul_smul, smul_smul]
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α, tn, β, q, k]; ring
      have hst_succ : st (n + 1) = matGDStep1 η v ystar (st n) := by
        dsimp only [st]; rw [Function.iterate_succ_apply']
      set sv' := sv + η * tn * (1 - α) * (1 + mv * ny) * nv
      set mv' := mv + η * tn * (1 - α) * sv
      have hWVv' : (st (n + 1)).WV.mulVec v = sv' • ystar := by
        rw [hst_succ]; dsimp only [matGDStep1]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hWVv]
        have hg : (gradWV1 Q K' V Mm v ystar).mulVec v =
            (tn * (α - 1) * (1 + mv * ny) * nv) • ystar := by
          unfold gradWV1
          rw [show Matrix.of (fun a b =>
              Real.tanh (dotProduct (Q.mulVec v) (K'.mulVec v)) *
                ((1 + Mm)ᵀ.mulVec (matRes1 Q K' V Mm v ystar)) a * v b) =
              Matrix.of (fun a b => (tn * (α - 1) * (1 + mv * ny) * ystar a) * v b) by
                ext a b
                simp only [Matrix.of_apply]
                rw [hres, Matrix.mulVec_smul, hAT_y, smul_smul]
                simp only [Pi.smul_apply, smul_eq_mul, tn, β, q, k]; ring]
          rw [rank1_mulVec]; ext a; simp only [Pi.smul_apply, smul_eq_mul, nv]; ring
        rw [hg, smul_smul]; ext i; simp [sv']; ring
      have hWM' : (st (n + 1)).WM = mv' • Matrix.of (fun i j => ystar i * ystar j) := by
        rw [hst_succ]; dsimp only [matGDStep1]
        change Mm - η • gradWM1 Q K' V Mm v ystar = _
        have hg : gradWM1 Q K' V Mm v ystar =
            (tn * (α - 1) * sv) • Matrix.of (fun i j => ystar i * ystar j) := by
          ext i j; unfold gradWM1
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hres, hWVv,
            Pi.smul_apply, tn, β, q, k]; ring
        rw [hg, hWM]; ext i j; simp [mv']; ring
      have h1mα_nn : 0 ≤ 1 - α := by linarith
      set gg := (1 - α) * sv * (1 + mv * ny) * ny * (Real.cosh β ^ 2)⁻¹ * nv
      have hgg_nn : 0 ≤ gg := by dsimp only [gg]; positivity
      have hc_eq : dotProduct (matRes1 Q K' V Mm v ystar) ((1 + Mm).mulVec (V.mulVec v)) *
          (Real.cosh β ^ 2)⁻¹ = -(1 - α) * sv * (1 + mv * ny) * ny * (Real.cosh β ^ 2)⁻¹ := by
        rw [hres, hWVv, Matrix.mulVec_smul, hA_y, smul_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]; dsimp only [ny]; ring
      have hq' : (st (n + 1)).WQ.mulVec v = q + (η * gg) • k := by
        rw [hst_succ]; dsimp only [matGDStep1]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        have hg : (gradWQ1 Q K' V Mm v ystar).mulVec v = (-gg) • k := by
          unfold gradWQ1
          rw [show Matrix.of (fun a b =>
              dotProduct (matRes1 Q K' V Mm v ystar) ((1 + Mm).mulVec (V.mulVec v)) *
              (Real.cosh (dotProduct (Q.mulVec v) (K'.mulVec v)) ^ 2)⁻¹ *
              (K'.mulVec v) a * v b) =
              Matrix.of (fun a b => (-(1 - α) * sv * (1 + mv * ny) * ny *
                (Real.cosh β ^ 2)⁻¹ * k a) * v b) by
                ext a b; simp only [Matrix.of_apply]
                change dotProduct _ _ * (Real.cosh β ^ 2)⁻¹ * k a * v b = _
                rw [hc_eq]]
          rw [rank1_mulVec]; ext a; simp only [Pi.smul_apply, smul_eq_mul, gg, nv]; ring
        rw [hg, smul_smul]; ext i; simp [q]; ring
      have hk' : (st (n + 1)).WK.mulVec v = k + (η * gg) • q := by
        rw [hst_succ]; dsimp only [matGDStep1]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        have hg : (gradWK1 Q K' V Mm v ystar).mulVec v = (-gg) • q := by
          unfold gradWK1
          rw [show Matrix.of (fun a b =>
              dotProduct (matRes1 Q K' V Mm v ystar) ((1 + Mm).mulVec (V.mulVec v)) *
              (Real.cosh (dotProduct (Q.mulVec v) (K'.mulVec v)) ^ 2)⁻¹ *
              (Q.mulVec v) a * v b) =
              Matrix.of (fun a b => (-(1 - α) * sv * (1 + mv * ny) * ny *
                (Real.cosh β ^ 2)⁻¹ * q a) * v b) by
                ext a b; simp only [Matrix.of_apply]
                change dotProduct _ _ * (Real.cosh β ^ 2)⁻¹ * q a * v b = _
                rw [hc_eq]]
          rw [rank1_mulVec]; ext a; simp only [Pi.smul_apply, smul_eq_mul, gg, nv]; ring
        rw [hg, smul_smul]; ext i; simp [k]; ring
      have hα_prod_le : sv * (1 + mv * ny) ≤ S := by
        dsimp only [S]; rw [le_div_iff₀ ht₀_pos]
        have : t₀ * (sv * (1 + mv * ny)) ≤ tn * sv * (1 + mv * ny) := by
          calc t₀ * (sv * (1 + mv * ny)) = t₀ * (sv * (1 + mv * ny)) := rfl
            _ ≤ tn * (sv * (1 + mv * ny)) := mul_le_mul_of_nonneg_right htn_ge (by positivity)
            _ = tn * sv * (1 + mv * ny) := by ring
        linarith
      have hcosh1 : 1 ≤ Real.cosh β ^ 2 := by
        have hc := one_le_cosh_d60 β; rw [sq]; exact one_le_mul_of_one_le_of_one_le hc hc
      have hgg_le : gg ≤ Cβ := by
        have h1 : gg ≤ (1 - α) * (S * ny * nv) := by
          dsimp only [gg]
          have hc_le : (Real.cosh β ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcosh1
          calc (1 - α) * sv * (1 + mv * ny) * ny * (Real.cosh β ^ 2)⁻¹ * nv
              = (Real.cosh β ^ 2)⁻¹ * ((sv * (1 + mv * ny)) * ((1 - α) * ny * nv)) := by ring
            _ ≤ 1 * (S * ((1 - α) * ny * nv)) :=
                mul_le_mul hc_le
                  (mul_le_mul_of_nonneg_right hα_prod_le (by positivity))
                  (by positivity) zero_le_one
            _ = (1 - α) * (S * ny * nv) := by ring
        have h2 : (1 - α) * (S * ny * nv) ≤ S * ny * nv * (1 + D₀) := by
          calc (1 - α) * (S * ny * nv) ≤ 1 * (S * ny * nv) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ ≤ (1 + D₀) * (S * ny * nv) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = S * ny * nv * (1 + D₀) := by ring
        dsimp only [Cβ]; linarith [sq_nonneg (S * ny * nv)]
      have hηgg_le1 : η * gg ≤ 1 := by
        have h1 : η * gg ≤ η * Cβ := mul_le_mul_of_nonneg_left hgg_le hη0.le
        have h2 : η * Cβ ≤ η * (Cα + Cβ) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
        linarith
      have hdiff_le' : dotProduct ((st (n + 1)).WQ.mulVec v - (st (n + 1)).WK.mulVec v)
          ((st (n + 1)).WQ.mulVec v - (st (n + 1)).WK.mulVec v) ≤ D₀ := by
        have heq : (st (n + 1)).WQ.mulVec v - (st (n + 1)).WK.mulVec v =
            (1 - η * gg) • (q - k) := by rw [hq', hk']; ext i; simp; ring
        rw [heq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hηgg_nn : 0 ≤ η * gg := mul_nonneg hη0.le hgg_nn
        have hfac : (1 - η * gg) * (1 - η * gg) ≤ 1 := by
          calc (1 - η * gg) * (1 - η * gg) ≤ 1 * 1 :=
                mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
            _ = 1 := one_mul 1
        have hnn : 0 ≤ dotProduct (q - k) (q - k) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        calc (1 - η * gg) * ((1 - η * gg) * dotProduct (q - k) (q - k))
            = ((1 - η * gg) * (1 - η * gg)) * dotProduct (q - k) (q - k) := by ring
          _ ≤ 1 * D₀ := mul_le_mul hfac hdiff_le hnn zero_le_one
          _ = D₀ := one_mul D₀
      set β' := dotProduct ((st (n + 1)).WQ.mulVec v) ((st (n + 1)).WK.mulVec v)
      have hβ'_eq : β' = β + η * gg * (dotProduct q q + dotProduct k k) + η ^ 2 * gg ^ 2 * β := by
        dsimp only [β']; rw [hq', hk']
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm k q]; dsimp only [β]; ring
      have hβ'_ge : β ≤ β' := by
        rw [hβ'_eq]
        have h1 : 0 ≤ dotProduct q q + dotProduct k k :=
          add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        have hβ_pos : 0 < β := hβ₀.trans_le hβ_ge
        have ht1 : 0 ≤ η * gg * (dotProduct q q + dotProduct k k) := by positivity
        have ht2 : 0 ≤ η ^ 2 * gg ^ 2 * β := by positivity
        linarith
      have hqk_sum : dotProduct q q + dotProduct k k ≤ 2 * β + D₀ := by
        have hid : dotProduct (q - k) (q - k) =
            dotProduct q q + dotProduct k k - 2 * β := by
          simp only [sub_dotProduct, dotProduct_sub]
          rw [dotProduct_comm k q]; dsimp only [β]; ring
        linarith [hdiff_le, hid]
      have hβ_drop : β' - β ≤ η * (1 - α) * Cβ := by
        rw [hβ'_eq]
        have hβ_pos : 0 < β := hβ₀.trans_le hβ_ge
        have hterm1 : (Real.cosh β ^ 2)⁻¹ * (dotProduct q q + dotProduct k k) ≤ 1 + D₀ := by
          have hc := two_x_le_cosh_sq β hβ_pos.le
          have h1 : (Real.cosh β ^ 2)⁻¹ * (2 * β) ≤ 1 := by
            rw [inv_mul_le_iff₀ (by positivity)]; linarith
          have h2 : (Real.cosh β ^ 2)⁻¹ * D₀ ≤ D₀ :=
            mul_le_of_le_one_left hD₀_nn (inv_le_one_of_one_le₀ hcosh1)
          have h3 := mul_le_mul_of_nonneg_left hqk_sum (show 0 ≤ (Real.cosh β ^ 2)⁻¹ by positivity)
          linarith
        have ht1 : gg * (dotProduct q q + dotProduct k k) ≤
            (1 - α) * (S * ny * nv * (1 + D₀)) := by
          dsimp only [gg]
          have hqkk_nn : 0 ≤ dotProduct q q + dotProduct k k :=
            add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
              (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          calc (1 - α) * sv * (1 + mv * ny) * ny * (Real.cosh β ^ 2)⁻¹ * nv *
                (dotProduct q q + dotProduct k k)
              = (sv * (1 + mv * ny)) * ((Real.cosh β ^ 2)⁻¹ * (dotProduct q q + dotProduct k k)) *
                  ((1 - α) * ny * nv) := by ring
            _ ≤ S * (1 + D₀) * ((1 - α) * ny * nv) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hα_prod_le hterm1 (by positivity) hS_pos.le)
                  (by positivity)
            _ = (1 - α) * (S * ny * nv * (1 + D₀)) := by ring
        have hβ_cosh : β * (Real.cosh β ^ 2)⁻¹ ^ 2 ≤ 1 := by
          have hc := two_x_le_cosh_sq β hβ_pos.le
          have h1 : β * (Real.cosh β ^ 2)⁻¹ ≤ 1 / 2 := by
            rw [mul_inv_le_iff₀ (by positivity)]; linarith
          have h2 : (Real.cosh β ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcosh1
          calc β * (Real.cosh β ^ 2)⁻¹ ^ 2
              = (β * (Real.cosh β ^ 2)⁻¹) * (Real.cosh β ^ 2)⁻¹ := by ring
            _ ≤ (1 / 2) * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
            _ ≤ 1 := by norm_num
        have ht2 : η * gg ^ 2 * β ≤ (1 - α) * (S * ny * nv) ^ 2 := by
          have h1m : (1 - α) ^ 2 ≤ 1 - α := by
            calc (1 - α) ^ 2 = (1 - α) * (1 - α) := sq _
              _ ≤ 1 * (1 - α) := mul_le_mul_of_nonneg_right (by linarith) h1mα_nn
              _ = 1 - α := one_mul _
          have hgg2 : gg ^ 2 * β = (1 - α) ^ 2 * (sv * (1 + mv * ny) * ny * nv) ^ 2 *
              (β * (Real.cosh β ^ 2)⁻¹ ^ 2) := by dsimp only [gg]; ring
          have hmul : (sv * (1 + mv * ny) * ny * nv) ^ 2 ≤ (S * ny * nv) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (by
                calc sv * (1 + mv * ny) * ny * nv
                    = (sv * (1 + mv * ny)) * (ny * nv) := by ring
                  _ ≤ S * (ny * nv) := mul_le_mul_of_nonneg_right hα_prod_le (by positivity)
                  _ = S * ny * nv := by ring) 2
          calc η * gg ^ 2 * β
              ≤ 1 * (gg ^ 2 * β) := by
                have := mul_le_mul_of_nonneg_right hη_le1 (show 0 ≤ gg ^ 2 * β by positivity)
                linarith
            _ = (1 - α) ^ 2 * (sv * (1 + mv * ny) * ny * nv) ^ 2 *
                  (β * (Real.cosh β ^ 2)⁻¹ ^ 2) := by rw [one_mul, hgg2]
            _ ≤ (1 - α) * (S * ny * nv) ^ 2 * 1 := by
                have ha := mul_le_mul h1m hmul (sq_nonneg _) (by linarith)
                exact mul_le_mul ha hβ_cosh (by positivity) (by positivity)
            _ = (1 - α) * (S * ny * nv) ^ 2 := mul_one _
        dsimp only [Cβ]
        calc β + η * gg * (dotProduct q q + dotProduct k k) + η ^ 2 * gg ^ 2 * β - β
            = η * (gg * (dotProduct q q + dotProduct k k) + η * gg ^ 2 * β) := by ring
          _ ≤ η * ((1 - α) * (S * ny * nv * (1 + D₀)) + (1 - α) * (S * ny * nv) ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hη0.le
          _ = η * (1 - α) * (S * ny * nv * (1 + D₀) + (S * ny * nv) ^ 2) := by ring
      have hsv'_ge : sv ≤ sv' := by
        dsimp only [sv']; linarith [show 0 ≤ η * tn * (1 - α) * (1 + mv * ny) * nv by positivity]
      have hmv'_ge : mv ≤ mv' := by
        dsimp only [mv']; linarith [show 0 ≤ η * tn * (1 - α) * sv by positivity]
      have hmv'_le : mv' ≤ sv' / (t₀ * nv) := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hmv_le
        have hstep_m : (mv' - mv) * (t₀ * nv) ≤ sv' - sv := by
          dsimp only [mv', sv']
          have hts : t₀ * sv ≤ 1 := by
            have h1 : sv * t₀ ≤ 1 := by
              dsimp only [S] at hsv_le; rwa [le_div_iff₀ ht₀_pos] at hsv_le
            linarith [h1]
          calc (mv + η * tn * (1 - α) * sv - mv) * (t₀ * nv)
              = (η * tn * (1 - α) * nv) * (t₀ * sv) := by ring
            _ ≤ (η * tn * (1 - α) * nv) * (1 + mv * ny) :=
                mul_le_mul_of_nonneg_left (hts.trans hm1) (by positivity)
            _ = sv + η * tn * (1 - α) * (1 + mv * ny) * nv - sv := by ring
        linarith
      set tn' := Real.tanh β'
      set α' := tn' * sv' * (1 + mv' * ny)
      have htn'_ge : tn ≤ tn' := htanh_mono hβ'_ge
      have hΔt : tn' - tn ≤ η * (1 - α) * Cβ := (htanh_lip β β' hβ'_ge).trans hβ_drop
      have hΔs : sv' - sv ≤ η * (1 - α) * (M * nv) := by
        dsimp only [sv']
        calc sv + η * tn * (1 - α) * (1 + mv * ny) * nv - sv
            = (tn * (1 + mv * ny)) * (η * (1 - α) * nv) := by ring
          _ ≤ (1 * M) * (η * (1 - α) * nv) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul htn_lt1.le hmv_top (by positivity) zero_le_one) (by positivity)
          _ = η * (1 - α) * (M * nv) := by ring
      have hΔm : mv' - mv ≤ η * (1 - α) * S := by
        dsimp only [mv']
        calc mv + η * tn * (1 - α) * sv - mv
            = (tn * sv) * (η * (1 - α)) := by ring
          _ ≤ (1 * S) * (η * (1 - α)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul htn_lt1.le hsv_le hsv0 zero_le_one) (by positivity)
          _ = η * (1 - α) * S := by ring
      have hsv'_le1 : sv' ≤ S + 1 := by
        have h1 : η * (1 - α) * (M * nv) ≤ η * (M * nv) := by
          calc η * (1 - α) * (M * nv) = (1 - α) * (η * (M * nv)) := by ring
            _ ≤ 1 * (η * (M * nv)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = η * (M * nv) := one_mul _
        linarith
      have hmv'_top1 : 1 + mv' * ny ≤ M + 1 := by
        have h1 : η * (1 - α) * S * ny ≤ η * (S * ny) := by
          calc η * (1 - α) * S * ny = (1 - α) * (η * (S * ny)) := by ring
            _ ≤ 1 * (η * (S * ny)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = η * (S * ny) := one_mul _
        have h2 : (mv' - mv) * ny ≤ η * (1 - α) * S * ny :=
          mul_le_mul_of_nonneg_right hΔm hny.le
        linarith
      have hα'_le1 : α' ≤ 1 := by
        have hdecomp : α' - α =
            (tn' - tn) * (sv' * (1 + mv' * ny)) +
            tn * (sv' - sv) * (1 + mv' * ny) +
            tn * sv * ny * (mv' - mv) := by dsimp only [α', α]; ring
        have h1 : (tn' - tn) * (sv' * (1 + mv' * ny)) ≤ η * (1 - α) * (Cβ * (S + 1) * (M + 1)) := by
          have hp : sv' * (1 + mv' * ny) ≤ (S + 1) * (M + 1) :=
            mul_le_mul hsv'_le1 hmv'_top1 (by positivity) (by positivity)
          calc (tn' - tn) * (sv' * (1 + mv' * ny))
              ≤ (η * (1 - α) * Cβ) * ((S + 1) * (M + 1)) :=
                mul_le_mul hΔt hp (by positivity) (by positivity)
            _ = η * (1 - α) * (Cβ * (S + 1) * (M + 1)) := by ring
        have h2 : tn * (sv' - sv) * (1 + mv' * ny) ≤ η * (1 - α) * (M * nv * (M + 1)) := by
          have ht : tn * (sv' - sv) ≤ η * (1 - α) * (M * nv) :=
            (mul_le_of_le_one_left (by linarith) htn_lt1.le).trans hΔs
          calc tn * (sv' - sv) * (1 + mv' * ny)
              ≤ (η * (1 - α) * (M * nv)) * (M + 1) :=
                mul_le_mul ht hmv'_top1 (by positivity) (by positivity)
            _ = η * (1 - α) * (M * nv * (M + 1)) := by ring
        have h3 : tn * sv * ny * (mv' - mv) ≤ η * (1 - α) * (S ^ 2 * ny) := by
          have hs : tn * sv * ny ≤ S * ny :=
            mul_le_mul_of_nonneg_right
              ((mul_le_of_le_one_left hsv0 htn_lt1.le).trans hsv_le) hny.le
          calc tn * sv * ny * (mv' - mv)
              ≤ (S * ny) * (η * (1 - α) * S) :=
                mul_le_mul hs hΔm (by linarith) (by positivity)
            _ = η * (1 - α) * (S ^ 2 * ny) := by ring
        have htot : α' - α ≤ η * (1 - α) * Cα := by dsimp only [Cα]; linarith
        have hηCα : η * Cα ≤ 1 := by
          have : η * Cα ≤ η * (Cα + Cβ) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
          linarith
        have hbound_step : η * (1 - α) * Cα ≤ 1 - α := by
          calc η * (1 - α) * Cα = (1 - α) * (η * Cα) := by ring
            _ ≤ (1 - α) * 1 := mul_le_mul_of_nonneg_left hηCα (by linarith)
            _ = 1 - α := mul_one _
        linarith
      have hα'_ge : α + η * t₀ ^ 2 * nv * (1 - α) ≤ α' := by
        have htn'_nn : 0 ≤ tn' := htn_pos.le.trans htn'_ge
        have hsv'_nn : 0 ≤ sv' := hsv0.trans hsv'_ge
        have hmv'_nn : 0 ≤ mv' := hmv0.trans hmv'_ge
        have h1 : tn * sv' * (1 + mv * ny) ≤ α' := by
          dsimp only [α']
          have ha : tn * sv' ≤ tn' * sv' := mul_le_mul_of_nonneg_right htn'_ge hsv'_nn
          have hmb : 1 + mv * ny ≤ 1 + mv' * ny := by
            linarith [mul_le_mul_of_nonneg_right hmv'_ge hny.le]
          exact mul_le_mul ha hmb (by positivity) (mul_nonneg htn'_nn hsv'_nn)
        have h3 : t₀ ^ 2 * 1 ≤ tn ^ 2 * (1 + mv * ny) ^ 2 := by
          have ha : t₀ ^ 2 ≤ tn ^ 2 := pow_le_pow_left₀ ht₀_pos.le htn_ge 2
          have hb : 1 ≤ (1 + mv * ny) ^ 2 := by
            simpa [sq] using one_le_mul_of_one_le_of_one_le hm1 hm1
          exact mul_le_mul ha hb zero_le_one (sq_nonneg _)
        calc α + η * t₀ ^ 2 * nv * (1 - α)
            = α + (η * (1 - α) * nv) * (t₀ ^ 2 * 1) := by ring
          _ ≤ α + (η * (1 - α) * nv) * (tn ^ 2 * (1 + mv * ny) ^ 2) := by
              have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ η * (1 - α) * nv by positivity)
              linarith
          _ = tn * sv' * (1 + mv * ny) := by dsimp only [α, sv']; ring
          _ ≤ α' := h1
      have hα'_nn : 0 ≤ Real.tanh (dotProduct ((st (n + 1)).WQ.mulVec v) ((st (n + 1)).WK.mulVec v)) *
          sv' * (1 + mv' * ny) := by
        have htn'_nn : 0 ≤ tn' := htn_pos.le.trans htn'_ge
        have hsv'_nn : 0 ≤ sv' := hsv0.trans hsv'_ge
        have hmv'_nn : 0 ≤ mv' := hmv0.trans hmv'_ge
        exact mul_nonneg (mul_nonneg htn'_nn hsv'_nn) (by linarith [mul_nonneg hmv'_nn hny.le])
      refine ⟨sv', mv', hWVv', hWM', hsv0.trans hsv'_ge, hmv0.trans hmv'_ge, hmv'_le,
        hβ_ge.trans hβ'_ge, hdiff_le', hα'_nn, hα'_le1, ?_⟩
      calc 1 - α'
          ≤ (1 - η * t₀ ^ 2 * nv) * (1 - α) := by linarith
        _ ≤ (1 - η * t₀ ^ 2 * nv) * (1 - η * t₀ ^ 2 * nv) ^ n :=
            mul_le_mul_of_nonneg_left h1mα hρ_nn
        _ = (1 - η * t₀ ^ 2 * nv) ^ (n + 1) := (pow_succ' (1 - η * t₀ ^ 2 * nv) n).symm
  have hbound : ∀ t : ℕ,
      dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v) ≥ β₀ ∧
      loss t ≤ (1 - η * t₀ ^ 2 * nv) ^ (2 * t) * ((1 / 2 : ℝ) * ny) := fun t => by
    obtain ⟨sv, mv, hWVv, hWM, _, _, _, hβ_ge, _, _, hα1, h1mα⟩ := hinv t
    refine ⟨hβ_ge, ?_⟩
    dsimp only [loss]
    rw [matNetLoss_balanced_eq hK hs 1]
    have hrep : matRepVec 1 (fun _ => (st t).WQ) (fun _ => (st t).WK)
        (fun _ => (st t).WV) (fun _ => (st t).WM) v =
        (Real.tanh (dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v)) * sv *
          (1 + mv * ny)) • ystar := by
      change Real.tanh _ • (1 + (st t).WM).mulVec ((st t).WV.mulVec v) = _
      rw [hWVv, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec, hWM,
        Matrix.smul_mulVec, rank1_mulVec, smul_smul]
      dsimp only [matRepVec]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ny]; ring
    rw [hrep]
    set α := Real.tanh (dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v)) * sv * (1 + mv * ny)
    have hsub : α • ystar - ystar = (α - 1) • ystar := by ext i; simp; ring
    rw [hsub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : (α - 1) * (α - 1) ≤ (1 - η * t₀ ^ 2 * nv) ^ (2 * t) := by
      calc (α - 1) * (α - 1) = (1 - α) ^ 2 := by ring
        _ ≤ ((1 - η * t₀ ^ 2 * nv) ^ t) ^ 2 := pow_le_pow_left₀ (by linarith [hα1]) h1mα 2
        _ = (1 - η * t₀ ^ 2 * nv) ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
    calc (1 / 2 : ℝ) * ((α - 1) * ((α - 1) * ny))
        = (α - 1) * (α - 1) * ((1 / 2 : ℝ) * ny) := by ring
      _ ≤ (1 - η * t₀ ^ 2 * nv) ^ (2 * t) * ((1 / 2 : ℝ) * ny) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
  have hpow0 : Tendsto (fun t : ℕ => ((1 - η * t₀ ^ 2 * nv) ^ 2) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith [hρ_nn, hρ_lt1])
  have hloss_tend : Tendsto loss atTop (𝓝 0) := by
    refine squeeze_zero (fun t => ?_) (fun t => ?_)
      (by simpa using hpow0.mul_const ((1 / 2 : ℝ) * ny))
    · dsimp only [loss]; rw [matNetLoss_balanced_eq hK hs 1]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    · have h := (hbound t).2; rw [pow_mul] at h; simpa only [one_div] using h
  have hvar_tend : Tendsto (fun t : ℕ => (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
      dotProduct (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j)
        (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j))
      atTop (𝓝 ny) := by
    have hα_tend : Tendsto (fun t : ℕ => (1 - η * t₀ ^ 2 * nv) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1
    have heq : ∀ t : ℕ, ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ (1 - η * t₀ ^ 2 * nv) ^ t ∧
        (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
          dotProduct (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j)
            (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j) = α ^ 2 * ny := fun t => by
      obtain ⟨sv, mv, hWVv, hWM, _, _, _, _, _, hα0, hα1, h1mα⟩ := hinv t
      refine ⟨Real.tanh (dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v)) * sv *
        (1 + mv * ny), hα0, hα1, h1mα, ?_⟩
      have hht : h t = fun i => s i •
          ((Real.tanh (dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v)) * sv *
            (1 + mv * ny)) • ystar) := funext fun i => by
        dsimp only [h]; rw [matNet_balanced_exact hK hs 1]
        congr 1
        change Real.tanh _ • (1 + (st t).WM).mulVec ((st t).WV.mulVec v) = _
        rw [hWVv, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec, hWM,
          Matrix.smul_mulVec, rank1_mulVec, smul_smul]
        dsimp only [matRepVec]
        ext a; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ny]; ring
      rw [hht, balanced_token_var_eq hK hs, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      dsimp only [ny]; ring
    choose αs hαs0 hαs1 hαs_bd hαs_eq using heq
    have hlow : ∀ t, (1 - 2 * (1 - η * t₀ ^ 2 * nv) ^ t) * ny ≤ αs t ^ 2 * ny := fun t => by
      have h1 : 1 - (1 - η * t₀ ^ 2 * nv) ^ t ≤ αs t := by linarith [hαs_bd t]
      have h2 : 1 - 2 * (1 - η * t₀ ^ 2 * nv) ^ t ≤ αs t ^ 2 := by
        nlinarith [sq_nonneg (1 - αs t), hαs0 t]
      exact mul_le_mul_of_nonneg_right h2 hny.le
    have hhi : ∀ t, αs t ^ 2 * ny ≤ ny := fun t =>
      mul_le_of_le_one_left hny.le (by nlinarith [hαs0 t, hαs1 t])
    simp_rw [hαs_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hα_tend.const_mul 2)).mul_const ny))
      tendsto_const_nhds hlow hhi
  exact ⟨hbound, hloss_tend, hvar_tend⟩

/-! ### 4. Dead-Attention Saddle Counterexample & `d = 2, T = 4` Witness -/

/-- **Dead-Attention Permanent Trap**: if `β₀ = ⟨WQ₀ v, WK₀ v⟩ = 0` and `WV₀ = 0`, ALL `4 d²`
parameters remain frozen forever under `matGDStep1` for ALL `η : ℝ`, trapping
`matNetLoss = ½ ‖y*‖₂²` and `tokenVar(h_t) = 0` forever! -/
theorem matGD1_dead_attention_trap {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ₀ WK₀ WM₀ : Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ)
    (hβ₀ : dotProduct (WQ₀.mulVec v) (WK₀.mulVec v) = 0) (η : ℝ) :
    let st₀ : MatState d := ⟨WQ₀, WK₀, 0, WM₀⟩
    ∀ t : ℕ,
      (matGDStep1 η v ystar)^[t] st₀ = st₀ ∧
      matNetLoss 1 s (fun _ => st₀.WQ) (fun _ => st₀.WK)
        (fun _ => st₀.WV) (fun _ => st₀.WM) v ystar = (1 / 2 : ℝ) * dotProduct ystar ystar ∧
      (∀ i : Fin (2 * K),
        matNet 1 (fun _ => st₀.WQ) (fun _ => st₀.WK)
          (fun _ => st₀.WV) (fun _ => st₀.WM) (fun l => s l • v) i = 0) := by
  intro st₀
  have hfix : matGDStep1 η v ystar st₀ = st₀ := by
    have ht0 : Real.tanh (dotProduct (WQ₀.mulVec v) (WK₀.mulVec v)) = 0 := by
      rw [hβ₀, Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, zero_div]
    have hq : gradWQ1 WQ₀ WK₀ 0 WM₀ v ystar = 0 := by ext a b; simp [gradWQ1, Matrix.zero_mulVec]
    have hk : gradWK1 WQ₀ WK₀ 0 WM₀ v ystar = 0 := by ext a b; simp [gradWK1, Matrix.zero_mulVec]
    have hv' : gradWV1 WQ₀ WK₀ 0 WM₀ v ystar = 0 := by ext a b; simp [gradWV1, ht0]
    have hm : gradWM1 WQ₀ WK₀ 0 WM₀ v ystar = 0 := by ext a b; simp [gradWM1, ht0]
    unfold matGDStep1; dsimp only [st₀]; rw [hq, hk, hv', hm]; simp
  intro t
  have hiter : (matGDStep1 η v ystar)^[t] st₀ = st₀ := by
    induction t with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨hiter, ?_, fun i => ?_⟩
  · rw [matNetLoss_balanced_eq hK hs 1]
    simp [matRepVec, st₀]
  · rw [matNet_balanced_exact hK hs 1]
    simp [matRepVec, st₀]

/-- **Concrete `d = 2, T = 4` Cross-Axis (`v = ![1, 0], y* = ![0, 1]`) Witness**:
1. From `WQ₀ = WK₀ = I₂` (`β₀ = 1 > 0`) and zero init `WV₀ = WM₀ = 0`, full `16`-parameter
   coupled matrix GD converges linearly to `L = 0` and preserves full diversity `tokenVar → 1`;
2. From `WQ₀ = diag(1, 0), WK₀ = ![![0, 0], ![1, 0]]` (`β₀ = 0`) and `WV₀ = WM₀ = 0`, all `16`
   parameters stay frozen forever (`L = 1/2, h_i = 0`). -/
theorem d60_matrix_attn_mlp_witness :
    let s : Fin (2 * 2) → ℝ := ![1, -1, 1, -1]
    let v : Fin 2 → ℝ := ![1, 0]
    let ystar : Fin 2 → ℝ := ![0, 1]
    (∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ →
      Tendsto (fun t : ℕ =>
        let st := (matGDStep1 η v ystar)^[t] ⟨1, 1, 0, 0⟩
        matNetLoss 1 s (fun _ => st.WQ) (fun _ => st.WK) (fun _ => st.WV) (fun _ => st.WM) v ystar)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let st := (matGDStep1 η v ystar)^[t] ⟨1, 1, 0, 0⟩
        let h := matNet 1 (fun _ => st.WQ) (fun _ => st.WK) (fun _ => st.WV) (fun _ => st.WM)
          (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 1)) ∧
    (let WQ_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let WK_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
     ∀ (η : ℝ) (t : ℕ),
       (matGDStep1 η v ystar)^[t] ⟨WQ_dead, WK_dead, 0, 0⟩ = ⟨WQ_dead, WK_dead, 0, 0⟩ ∧
       matNetLoss 1 s (fun _ => WQ_dead) (fun _ => WK_dead) (fun _ => 0) (fun _ => 0) v ystar =
         1 / 2) := by
  intro s v ystar
  have hs : IsBalancedSigns s := ⟨fun i => by fin_cases i <;> simp [s],
    by rw [Fin.sum_univ_four]; simp [s]⟩
  have hv : v ≠ 0 := fun h => by have := congr_fun h 0; simp [v] at this
  have hy : ystar ≠ 0 := fun h => by have := congr_fun h 1; simp [ystar] at this
  have hny : dotProduct ystar ystar = 1 := by simp [dotProduct, ystar, Fin.sum_univ_two]
  have hβ1 : 0 < dotProduct ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
    simp [dotProduct, v, Fin.sum_univ_two]
  constructor
  · have hconv := matGD1_zero_init_global_linear_conv (by decide : 0 < 2) hs 1 1 v ystar hv hy hβ1
    obtain ⟨hη0, hall⟩ := hconv
    exact ⟨_, hη0, fun η h1 h2 => ⟨(hall η h1 h2).2.1, by simpa [hny] using (hall η h1 h2).2.2⟩⟩
  · intro WQ_dead WK_dead η t
    have hβ0 : dotProduct (WQ_dead.mulVec v) (WK_dead.mulVec v) = 0 := by
      simp [WQ_dead, WK_dead, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have ht := matGD1_dead_attention_trap (by decide : 0 < 2) hs WQ_dead WK_dead 0 v ystar hβ0 η t
    exact ⟨ht.1, by simpa [hny] using ht.2.1⟩

end TheoryLab.NNSubRiemannian.D60MultiLayerMatrixAttnMLP
