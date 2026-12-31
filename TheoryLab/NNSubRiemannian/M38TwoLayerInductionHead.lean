import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# M38 (`M-5` | `M29 × M34 × A44`):
# Two-Layer Causal Induction Heads: Sharp 1-Layer Impossibility, Exact `S_d` Full-Matrix
# Symmetry Reduction, 3-Stage Circuit Emergence & Unconditional Global GD Convergence

Advances `FRAMEWORK.md` **`M-5`** (*"open: multi-layer jointly trained `(W_Q, W_K, W_V, W_O)`
induction heads"*), establishing a complete, self-contained finite-dimensional theory of the
canonical 2-layer causal induction head on arbitrary fresh distinct-token prompts
`x : Fin (m + 1) ↪ Fin d` (`T = m + 1 ≥ 3`, `d ≥ T`) with query `x_u` and target `x_{u+1}`:

1. **Sharp 1-Layer Position-Free Impossibility (`oneLayerAttn_perm_inv`,
   `oneLayer_permEquiv_mse_lower`, `oneLayer_permEquiv_ce_lower`, `oneLayer_permEquiv_top1_upper`)**:
   - Every 1-layer position-free causal softmax attention head (arbitrary `Q, K, W_V, W_O`) is
     invariant under permuting the `m` non-query context positions.
   - Any such predictor suffers **MSE `≥ (m - 1) / m`**, **cross-entropy `≥ log m`**, and
     **Top-1 accuracy `≤ 1 / m`** on every fresh distinct-token prompt distribution.
2. **Exact `S_d` Full-Matrix Symmetry Reduction (`projCenter`,
   `matrix_eq_smul_projCenter_of_perm_inv_rowSum_zero`, `fullIndPopCE_eq_reduced`,
   `fullGradB_eq_smul_projCenter`, `fullGradW_eq_smul_projCenter`, `fullIndGD_stays_on_sym_manifold`)**:
   - On the full unconstrained 2-layer causal induction head with lag-1 positional logit `α`
     and full `d × d` matrices `(B, W)` (`B = Q₂ᵀ K₂`, `W = W_O W_V`), exact `HasDerivAt`
     matrix gradients `(fullGradB, fullGradW)` at `(α, β • P_⊥, w • P_⊥)` (`P_⊥ = I - (1/d) 𝟏𝟏ᵀ`)
     satisfy `fullGradB = (gradBeta / (d - 1)) • P_⊥` and `fullGradW = (gradW / (d - 1)) • P_⊥`.
   - Hence full unconstrained `(α, B, W)` matrix GD from `(0, 0, 0)` stays **identically** on the
     symmetric manifold `(α_t, β_t • P_⊥, w_t • P_⊥)` for all `t : ℕ` (any positive step sizes).
3. **Unified Master Inequality, Gradient Signs & 3-Stage Circuit Emergence
   (`indDelta_pos`, `indPopCE_grad_signs`, `indGD_three_stage_emergence`)**:
   - The single gap `Δ_u = p_u - ∑_k p_k q_k ≥ p_u (d - m) q_off > 0` simultaneously proves
     `gradW < 0`, `gradBeta ≤ 0` (`< 0` for `w > 0`), and `gradAlpha ≤ 0` (`< 0` for `β, w > 0`)
     on ALL of `[0, ∞)³` with zero small-step or small-init restriction.
   - Starting from exact zero `(0, 0, 0)`, discrete GD activates the 3 circuit roles sequentially:
     **Step 1**: copying gain `w₁ > 0` (`α₁ = β₁ = 0`);
     **Step 2**: causal matching `β₂ > 0` (`α₂ = 0`, exact **`100%`** Top-1 accuracy!);
     **Step 3**: previous-token lag head **`α₃ > 0`** (all 3 components strictly active!).
4. **Unconditional Global Convergence & 100% Top-1 Accuracy (`twoLayer_induction_global_convergence`)**:
   - For ALL `m ≥ 2`, ALL `d ≥ m + 1`, and ANY positive step sequence `η : ℕ → ℝ` with
     `∀ t, 0 < η t` and `∑ η_t → +∞` (including **every fixed `η > 0`!**), full-matrix GD from
     `(0, 0, 0)` satisfies `w_t → +∞`, `fullIndPopCE → 0 < log m`, and **exact `100%` Top-1
     induction accuracy for all `t ≥ 2`**.
5. **Concrete `T = 3, d = 3` and `T = 4, d = 4` Separation Witness (`m38_induction_head_witness`)**.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian.M38InductionHead

/-! ## Section 1: Sharp 1-Layer Position-Free Impossibility -/

/-- One-hot basis vector `e_a : Fin d → ℝ`. -/
def oneHot {d : ℕ} (a : Fin d) : Fin d → ℝ :=
  fun i => if i = a then 1 else 0

/-- Dot product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ := ∑ i : Fin d, (u i) ^ 2

/-- Standard matrix-vector product `(M v)_i = ∑_j M_{ij} v_j`. -/
def matVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ j : Fin d, M i j * v j

/-- Frobenius inner product on `d × d` real matrices. -/
def matFrobInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Concrete 1-layer position-free softmax attention head over context tokens `y : Fin m ↪ Fin d`
with query `q : Fin d`. -/
noncomputable def oneLayerAttn {m d : ℕ} (Q K Wv Wo : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d) (y : Fin m ↪ Fin d) : Fin d → ℝ :=
  let logits : Fin m → ℝ := fun k => vecDot (matVec Q (oneHot q)) (matVec K (oneHot (y k)))
  let Z : ℝ := ∑ j : Fin m, Real.exp (logits j)
  fun i => ∑ k : Fin m, (Real.exp (logits k) / Z) * matVec (Wo * Wv) (oneHot (y k)) i

/-- Every 1-layer position-free causal softmax attention head is strictly invariant under ANY
permutation `σ : Equiv.Perm (Fin m)` of the non-query context positions. -/
theorem oneLayerAttn_perm_inv {m d : ℕ} (Q K Wv Wo : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d) (y : Fin m ↪ Fin d) (σ : Equiv.Perm (Fin m)) :
    oneLayerAttn Q K Wv Wo q (σ.toEmbedding.trans y) = oneLayerAttn Q K Wv Wo q y := by
  funext i
  unfold oneLayerAttn
  dsimp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  have hZ : ∑ j : Fin m, Real.exp (vecDot (matVec Q (oneHot q)) (matVec K (oneHot (y (σ j))))) =
      ∑ j : Fin m, Real.exp (vecDot (matVec Q (oneHot q)) (matVec K (oneHot (y j)))) :=
    Equiv.sum_comp σ fun j => Real.exp (vecDot (matVec Q (oneHot q)) (matVec K (oneHot (y j))))
  rw [hZ]
  exact Equiv.sum_comp σ fun k =>
    (Real.exp (vecDot (matVec Q (oneHot q)) (matVec K (oneHot (y k)))) /
      ∑ j : Fin m, Real.exp (vecDot (matVec Q (oneHot q)) (matVec K (oneHot (y j))))) *
    matVec (Wo * Wv) (oneHot (y k)) i

/-- Exact MSE lower bound `≥ (m - 1) / m` for ANY vector predictor `f : Fin d → ℝ` against a
uniformly chosen target token among `m` distinct context tokens `y : Fin m ↪ Fin d`. -/
theorem oneLayer_permEquiv_mse_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (f : Fin d → ℝ) :
    ((m : ℝ) - 1) / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ t : Fin m, vecNormSq (fun i => f i - oneHot (y t) i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let μ : Fin d → ℝ := fun i => (1 / (m : ℝ)) * ∑ t : Fin m, oneHot (y t) i
  have hpyth : ∑ t : Fin m, vecNormSq (fun i => f i - oneHot (y t) i) =
      (m : ℝ) * vecNormSq (fun i => f i - μ i) +
      ∑ t : Fin m, vecNormSq (fun i => μ i - oneHot (y t) i) := by
    have hsum_zero : ∀ i : Fin d, ∑ t : Fin m, (μ i - oneHot (y t) i) = 0 := fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [μ]; field_simp [hm_pos.ne']; ring
    have hexp : ∀ t : Fin m, vecNormSq (fun i => f i - oneHot (y t) i) =
        vecNormSq (fun i => f i - μ i) + vecNormSq (fun i => μ i - oneHot (y t) i) +
        2 * ∑ i : Fin d, (f i - μ i) * (μ i - oneHot (y t) i) := fun t => by
      unfold vecNormSq
      have h1 : ∑ i : Fin d, (f i - oneHot (y t) i) ^ 2 =
          ∑ i : Fin d, ((f i - μ i) ^ 2 + (μ i - oneHot (y t) i) ^ 2 +
            2 * ((f i - μ i) * (μ i - oneHot (y t) i))) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hcross : ∑ t : Fin m, ∑ i : Fin d, (f i - μ i) * (μ i - oneHot (y t) i) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hsum_zero i, mul_zero]
    rw [hcross, mul_zero, add_zero]
  have hvar : ∑ t : Fin m, vecNormSq (fun i => μ i - oneHot (y t) i) = (m : ℝ) - 1 := by
    have hdot_one : ∀ t : Fin m, ∑ i : Fin d, oneHot (y t) i ^ 2 = 1 := fun t => by simp [oneHot]
    have hdot_μ : ∀ t : Fin m, ∑ i : Fin d, μ i * oneHot (y t) i = 1 / (m : ℝ) := fun t => by
      have h1 : ∑ i : Fin d, μ i * oneHot (y t) i = μ (y t) := by simp [oneHot]
      rw [h1]; dsimp only [μ]
      have h2 : ∑ s : Fin m, oneHot (y s) (y t) = 1 := by
        rw [Finset.sum_eq_single t]
        · simp [oneHot]
        · intro s _ hs; simp [oneHot, y.injective.ne hs.symm]
        · intro h; exact absurd (Finset.mem_univ t) h
      rw [h2, mul_one]
    have hμ_sq : vecNormSq μ = 1 / (m : ℝ) := by
      unfold vecNormSq
      have h1 : ∑ i : Fin d, μ i ^ 2 =
          ∑ i : Fin d, μ i * ((1 / (m : ℝ)) * ∑ t : Fin m, oneHot (y t) i) :=
        Finset.sum_congr rfl fun i _ => by dsimp only [μ]; ring
      rw [h1]
      calc ∑ i : Fin d, μ i * ((1 / (m : ℝ)) * ∑ t : Fin m, oneHot (y t) i)
          = (1 / (m : ℝ)) * ∑ t : Fin m, ∑ i : Fin d, μ i * oneHot (y t) i := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
        _ = (1 / (m : ℝ)) * ∑ _t : Fin m, (1 / (m : ℝ)) := by simp_rw [hdot_μ]
        _ = 1 / (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_pos.ne']
    have hstep : ∀ t : Fin m, vecNormSq (fun i => μ i - oneHot (y t) i) =
        vecNormSq μ - 2 * (1 / (m : ℝ)) + 1 := fun t => by
      unfold vecNormSq
      have h1 : ∑ i : Fin d, (μ i - oneHot (y t) i) ^ 2 =
          ∑ i : Fin d, (μ i ^ 2 - 2 * (μ i * oneHot (y t) i) + oneHot (y t) i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hdot_μ t, hdot_one t]
    simp_rw [hstep, hμ_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']; ring
  have hnn : 0 ≤ vecNormSq (fun i => f i - μ i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hpyth, hvar, div_le_iff₀ hm_pos]
  have : (1 / (m : ℝ)) * ((m : ℝ) * vecNormSq (fun i => f i - μ i) + ((m : ℝ) - 1)) * (m : ℝ) =
      (m : ℝ) * vecNormSq (fun i => f i - μ i) + ((m : ℝ) - 1) := by field_simp [hm_pos.ne']
  rw [this]; nlinarith

/-- Exact cross-entropy lower bound `≥ log m` for ANY probability predictor `p` against a
uniformly chosen target among `m` distinct context tokens `y : Fin m ↪ Fin d`. -/
theorem oneLayer_permEquiv_ce_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (p : Fin d → ℝ)
    (hp_pos : ∀ c : Fin d, 0 < p c) (hp_sum : ∑ c : Fin d, p c = 1) :
    Real.log (m : ℝ) ≤ (1 / (m : ℝ)) * ∑ t : Fin m, (-Real.log (p (y t))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_le : ∑ t : Fin m, p (y t) ≤ 1 := by
    have h1 : ∑ t : Fin m, p (y t) = ∑ c ∈ Finset.univ.image y, p c :=
      (Finset.sum_image (fun a _ b _ h => y.injective h)).symm
    rw [h1, ← hp_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun c => (hp_pos c).le
  have hjensen : (1 / (m : ℝ)) * ∑ t : Fin m, Real.log (p (y t)) ≤
      Real.log ((1 / (m : ℝ)) * ∑ t : Fin m, p (y t)) := by
    set avg := (1 / (m : ℝ)) * ∑ t : Fin m, p (y t)
    have havg_pos : 0 < avg :=
      mul_pos (by positivity) (Finset.sum_pos (fun t _ => hp_pos (y t)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    have hpt : ∀ t : Fin m, Real.log (p (y t)) - Real.log avg ≤ p (y t) / avg - 1 := fun t => by
      rw [← Real.log_div (hp_pos (y t)).ne' havg_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hp_pos (y t)) havg_pos)
    have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul] at hs
    have hdiv : (∑ t : Fin m, p (y t)) / avg = (m : ℝ) := by
      dsimp only [avg]; field_simp [hm_pos.ne', (Finset.sum_pos (fun t _ => hp_pos (y t)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne']
    rw [hdiv] at hs
    have : (1 / (m : ℝ)) * ((∑ t : Fin m, Real.log (p (y t))) - (m : ℝ) * Real.log avg) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hrew : (1 / (m : ℝ)) * ((∑ t : Fin m, Real.log (p (y t))) - (m : ℝ) * Real.log avg) =
        (1 / (m : ℝ)) * ∑ t : Fin m, Real.log (p (y t)) - Real.log avg := by
      field_simp [hm_pos.ne']
    linarith
  have hlog_le : Real.log ((1 / (m : ℝ)) * ∑ t : Fin m, p (y t)) ≤ -Real.log (m : ℝ) := by
    have hpos_avg : 0 < (1 / (m : ℝ)) * ∑ t : Fin m, p (y t) :=
      mul_pos (by positivity) (Finset.sum_pos (fun t _ => hp_pos (y t)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    calc Real.log ((1 / (m : ℝ)) * ∑ t : Fin m, p (y t))
        ≤ Real.log (1 / (m : ℝ)) := Real.log_le_log hpos_avg (by simpa using mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)))
      _ = -Real.log (m : ℝ) := by rw [one_div, Real.log_inv]
  have hneg : (1 / (m : ℝ)) * ∑ t : Fin m, (-Real.log (p (y t))) =
      -((1 / (m : ℝ)) * ∑ t : Fin m, Real.log (p (y t))) := by
    simp [Finset.sum_neg_distrib]
  rw [hneg]; linarith

/-- Exact Top-1 accuracy upper bound `≤ 1 / m` for ANY single-token predictor `pred : Fin d`
against a uniformly chosen target among `m` distinct context tokens `y : Fin m ↪ Fin d`. -/
theorem oneLayer_permEquiv_top1_upper {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (pred : Fin d) :
    (1 / (m : ℝ)) * (∑ t : Fin m, if pred = y t then (1 : ℝ) else 0) ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard : ∑ t : Fin m, (if pred = y t then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hex : ∃ t₀ : Fin m, pred = y t₀
    · rcases hex with ⟨t₀, ht₀⟩
      rw [Finset.sum_eq_single t₀]
      · simp [ht₀]
      · intro t _ ht; simp [show pred ≠ y t from fun h => ht (y.injective (h.symm.trans ht₀))]
      · intro h; exact absurd (Finset.mem_univ t₀) h
    · push_neg at hex
      simp [hex]
  simpa using mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))

/-! ## Section 2: Two-Layer Causal Induction Head & Exact `S_d` Symmetry Reduction -/

/-- Centered orthogonal projection `P_⊥ = I_d - (1 / d) 𝟏𝟏ᵀ`. -/
noncomputable def projCenter (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)

lemma projCenter_rowSum {d : ℕ} (hd : 0 < d) (i : Fin d) :
    ∑ j : Fin d, projCenter d i j = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  simp only [projCenter, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hd_pos.ne']; ring

lemma projCenter_frobNorm_sq {d : ℕ} (hd : 0 < d) :
    matFrobInner (projCenter d) (projCenter d) = (d : ℝ) - 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold matFrobInner projCenter
  simp only [Matrix.of_apply]
  have hrow : ∀ i : Fin d,
      ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) *
        ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) = 1 - 1 / (d : ℝ) := fun i => by
    have hexp : ∀ j : Fin d,
        ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) *
        ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) =
        (if i = j then (1 : ℝ) else 0) - (2 / (d : ℝ)) * (if i = j then (1 : ℝ) else 0) +
        (1 / (d : ℝ)) ^ 2 := fun j => by
      split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne']

/-- **Universal `S_d`-Equivariant Zero-Row-Sum Matrix Lemma**:
Any `d × d` matrix (`d ≥ 2`) that is invariant under simultaneous coordinate permutations
`π ∈ S_d` and has zero row sums (or zero column sums) is **identically** a scalar multiple
of `projCenter d`! -/
theorem matrix_eq_smul_projCenter_of_perm_inv_rowSum_zero {d : ℕ} (hd : 2 ≤ d)
    (G : Matrix (Fin d) (Fin d) ℝ)
    (hperm : ∀ (π : Equiv.Perm (Fin d)) (i j : Fin d), G (π i) (π j) = G i j)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, G i j = 0) :
    G = (matFrobInner G (projCenter d) / ((d : ℝ) - 1)) • projCenter d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  set gd := G i0 i0
  set go := G i0 i1
  have hdiag : ∀ i : Fin d, G i i = gd := fun i => by
    have := hperm (Equiv.swap i0 i) i0 i0
    simpa [Equiv.swap_apply_left] using this
  have hoff : ∀ i j : Fin d, i ≠ j → G i j = go := fun i j hij => by
    let π1 := Equiv.swap i0 i
    let j1 := π1.symm j
    have hi0_j1 : i0 ≠ j1 := fun h => hij (by
      have := congrArg π1 h
      simpa [π1, j1] using this)
    let π2 := Equiv.swap i1 j1
    have hfix : π2 i0 = i0 := Equiv.swap_apply_of_ne_of_ne h01 hi0_j1
    let π := π2.trans π1
    have hp := hperm π i0 i1
    simp only [π, Equiv.trans_apply, hfix, Equiv.swap_apply_left, π2, π1,
      j1, Equiv.apply_symm_apply] at hp
    exact hp
  have hsum : gd + ((d : ℝ) - 1) * go = 0 := by
    have hr := hrow i0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at hr
    have hrest : ∑ j ∈ Finset.univ.erase i0, G i0 j = ((d : ℝ) - 1) * go := by
      have hcongr : ∑ j ∈ Finset.univ.erase i0, G i0 j = ∑ _j ∈ Finset.univ.erase i0, go :=
        Finset.sum_congr rfl fun j hj => hoff i0 j (Finset.ne_of_mem_erase hj).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hrest] at hr; exact hr
  have hfrob : matFrobInner G (projCenter d) = (d : ℝ) * gd := by
    unfold matFrobInner projCenter
    have hri : ∀ i : Fin d, ∑ j : Fin d, G i j * ((if i = j then (1 : ℝ) else 0) - 1 / (d : ℝ)) = gd := fun i => by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hrow i,
        zero_mul, sub_zero, hdiag i]
    simp only [Matrix.of_apply, hri, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfrob]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, projCenter, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, hdiag i]; field_simp [hd_pos.ne', hd1_pos.ne']
  · rw [if_neg hij, hoff i j hij]; field_simp [hd_pos.ne', hd1_pos.ne']; linarith

lemma matrix_perm_inv_symm {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (hperm : ∀ (π : Equiv.Perm (Fin d)) (i j : Fin d), G (π i) (π j) = G i j) (i j : Fin d) :
    G i j = G j i := by
  have := hperm (Equiv.swap i j) i j
  simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using this.symm

/-- Strictly causal Layer-1 relative-position attention weight `p^{(1)}_{k+1, j}(α)`
for `j ∈ {0, …, k}`, with lag-1 logit `α` and all longer lags `0`. -/
noncomputable def attn1Prob {m : ℕ} (α : ℝ) (k : Fin m) (j : Fin (m + 1)) : ℝ :=
  if j.val = k.val then Real.exp α / (Real.exp α + (k.val : ℝ))
  else if j.val < k.val then 1 / (Real.exp α + (k.val : ℝ))
  else 0

lemma attn1Prob_sum_one {m : ℕ} (α : ℝ) (k : Fin m) :
    ∑ j : Fin (m + 1), attn1Prob α k j = 1 := by
  have hden_pos : 0 < Real.exp α + (k.val : ℝ) := by positivity
  let jk : Fin (m + 1) := k.castSucc
  have hcard : (Finset.univ.filter (fun j : Fin (m + 1) => j.val < k.val)).card = k.val := by
    have heq : Finset.univ.filter (fun j : Fin (m + 1) => j.val < k.val) =
        (Finset.range k.val).attach.image fun x => ⟨x.val, by have := Finset.mem_range.mp x.2; omega⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro h; exact ⟨j.val, h, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk)]
  have hhead : attn1Prob α k jk = Real.exp α / (Real.exp α + (k.val : ℝ)) := by
    simp [attn1Prob, jk]
  have hrest : ∑ j ∈ Finset.univ.erase jk, attn1Prob α k j =
      (k.val : ℝ) / (Real.exp α + (k.val : ℝ)) := by
    have hcongr : ∑ j ∈ Finset.univ.erase jk, attn1Prob α k j =
        ∑ j : Fin (m + 1), if j.val < k.val then 1 / (Real.exp α + (k.val : ℝ)) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin (m + 1) => if j.val < k.val then 1 / (Real.exp α + (k.val : ℝ)) else 0)
        (Finset.mem_univ jk)]
      simp only [jk, Fin.val_castSucc, lt_self_iff_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj => by
        have hne : j.val ≠ k.val := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
        simp [attn1Prob, hne]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  rw [hhead, hrest]; field_simp [hden_pos.ne']

/-- Overlap `s_k = ⟨e_{x_u}, h_{k+1}^{attn}(α)⟩` of query token `x_u` with Layer-1 output at key `k+1`. -/
noncomputable def sVal {m : ℕ} (α : ℝ) (u k : Fin m) : ℝ :=
  if k.val < u.val then 0
  else if k.val = u.val then Real.exp α / (Real.exp α + (k.val : ℝ))
  else 1 / (Real.exp α + (k.val : ℝ))

lemma attn1Prob_eq_sVal {m : ℕ} (α : ℝ) (u k : Fin m) :
    attn1Prob α k u.castSucc = sVal α u k := by
  unfold attn1Prob sVal
  simp only [Fin.val_castSucc]
  by_cases h1 : k.val < u.val
  · have hne : u.val ≠ k.val := by omega
    have hnl : ¬ u.val < k.val := by omega
    simp [h1, hne, hnl]
  · by_cases h2 : k.val = u.val
    · simp [h2]
    · have hlt : u.val < k.val := by omega
      simp [h1, h2, hlt, hlt.ne]

lemma sVal_nonneg {m : ℕ} (α : ℝ) (u k : Fin m) : 0 ≤ sVal α u k := by
  unfold sVal; split_ifs <;> positivity

lemma sVal_diag_gt_off {m : ℕ} {α : ℝ} (hα : 0 ≤ α) {u k : Fin m} (hk : k ≠ u) :
    sVal α u k < sVal α u u := by
  have he : 1 ≤ Real.exp α := Real.one_le_exp hα
  unfold sVal
  simp only [lt_self_iff_false, ↓reduceIte]
  split_ifs with h1 h2
  · exact div_pos (Real.exp_pos α) (by positivity)
  · exact absurd (Fin.ext h2) hk
  · have hlt : (u.val : ℝ) < (k.val : ℝ) := by exact_mod_cast (by omega : u.val < k.val)
    have hden1 : 0 < Real.exp α + (u.val : ℝ) := by positivity
    have hden2 : Real.exp α + (u.val : ℝ) < Real.exp α + (k.val : ℝ) := by linarith
    calc 1 / (Real.exp α + (k.val : ℝ))
        ≤ Real.exp α / (Real.exp α + (k.val : ℝ)) := div_le_div_of_nonneg_right he (by positivity)
      _ < Real.exp α / (Real.exp α + (u.val : ℝ)) :=
          div_lt_div_of_pos_left (Real.exp_pos α) hden1 hden2

lemma sVal_gap_lower {m : ℕ} {α : ℝ} (hα : 0 ≤ α) {u k : Fin m} (hk : k ≠ u) :
    1 / ((m : ℝ) * (m : ℝ)) ≤ sVal α u u - sVal α u k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := u.isLt; omega)
  have he : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hu_le : (u.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast u.isLt
  have hsu : 1 / ((u.val : ℝ) + 1) ≤ sVal α u u := by
    unfold sVal; simp only [lt_self_iff_false, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  by_cases hlt : k.val < u.val
  · have hsk : sVal α u k = 0 := by simp [sVal, hlt]
    rw [hsk, sub_zero]
    have h1 : 1 / ((m : ℝ) * (m : ℝ)) ≤ 1 / (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := u.isLt; omega : 1 ≤ m)
      exact div_le_div_of_nonneg_left zero_le_one hm_pos (by nlinarith)
    exact h1.trans ((div_le_div_of_nonneg_left zero_le_one (by positivity) hu_le).trans hsu)
  · have hgt : u.val < k.val := by
      have hne : k.val ≠ u.val := fun h => hk (Fin.ext h)
      omega
    have hk_le : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
    have hsk : sVal α u k ≤ 1 / ((k.val : ℝ) + 1) := by
      unfold sVal; simp only [hlt, hgt.ne', ↓reduceIte]
      exact (one_div_le_one_div (by positivity : (0 : ℝ) < Real.exp α + (k.val : ℝ))
        (by positivity : (0 : ℝ) < (k.val : ℝ) + 1)).mpr (by linarith [he])
    have hdiff : 1 / ((u.val : ℝ) + 1) - 1 / ((k.val : ℝ) + 1) =
        ((k.val : ℝ) - (u.val : ℝ)) / (((u.val : ℝ) + 1) * ((k.val : ℝ) + 1)) := by field_simp [show (u.val : ℝ) + 1 ≠ 0 by positivity, show (k.val : ℝ) + 1 ≠ 0 by positivity]; ring
    have h1_le : (1 : ℝ) ≤ (k.val : ℝ) - (u.val : ℝ) := by
      have : (u.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (by omega : u.val + 1 ≤ k.val)
      linarith
    have hden_le : ((u.val : ℝ) + 1) * ((k.val : ℝ) + 1) ≤ (m : ℝ) * (m : ℝ) :=
      mul_le_mul hu_le hk_le (by positivity) hm_pos.le
    calc 1 / ((m : ℝ) * (m : ℝ))
        ≤ 1 / (((u.val : ℝ) + 1) * ((k.val : ℝ) + 1)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le
      _ ≤ ((k.val : ℝ) - (u.val : ℝ)) / (((u.val : ℝ) + 1) * ((k.val : ℝ) + 1)) :=
          div_le_div_of_nonneg_right h1_le (by positivity)
      _ = 1 / ((u.val : ℝ) + 1) - 1 / ((k.val : ℝ) + 1) := hdiff.symm
      _ ≤ sVal α u u - sVal α u k := by linarith

/-- Derivative of `sVal α u k` with respect to `α`. -/
noncomputable def sValDeriv {m : ℕ} (α : ℝ) (u k : Fin m) : ℝ :=
  if k.val < u.val then 0
  else if k.val = u.val then Real.exp α * (k.val : ℝ) / (Real.exp α + (k.val : ℝ)) ^ 2
  else -Real.exp α / (Real.exp α + (k.val : ℝ)) ^ 2

lemma hasDerivAt_sVal {m : ℕ} (α : ℝ) (u k : Fin m) :
    HasDerivAt (fun a => sVal a u k) (sValDeriv α u k) α := by
  unfold sVal sValDeriv
  have hden : Real.exp α + (k.val : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < Real.exp α + (k.val : ℝ)).ne'
  split_ifs
  · exact hasDerivAt_const α 0
  · have h := (Real.hasDerivAt_exp α).div ((Real.hasDerivAt_exp α).add_const (k.val : ℝ)) hden
    convert h using 1; ring
  · have h := (hasDerivAt_const α (1 : ℝ)).div ((Real.hasDerivAt_exp α).add_const (k.val : ℝ)) hden
    convert h using 1; ring

/-- Reduced Layer-2 induction-head attention weight `p^{(2)}_k(α, β)` for query `u`. -/
noncomputable def attn2Prob {m : ℕ} (α β : ℝ) (u k : Fin m) : ℝ :=
  Real.exp (β * sVal α u k) / ∑ j : Fin m, Real.exp (β * sVal α u j)

lemma attn2Prob_pos {m : ℕ} (hm : 0 < m) (α β : ℝ) (u k : Fin m) :
    0 < attn2Prob α β u k :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)

lemma attn2Prob_sum_one {m : ℕ} (hm : 0 < m) (α β : ℝ) (u : Fin m) :
    ∑ k : Fin m, attn2Prob α β u k = 1 := by
  unfold attn2Prob
  have hpos : 0 < ∑ j : Fin m, Real.exp (β * sVal α u j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [← Finset.sum_div, div_self hpos.ne']

lemma attn2Prob_le_one {m : ℕ} (hm : 0 < m) (α β : ℝ) (u k : Fin m) :
    attn2Prob α β u k ≤ 1 := by
  rw [← attn2Prob_sum_one hm α β u]
  exact Finset.single_le_sum (fun j _ => (attn2Prob_pos hm α β u j).le) (Finset.mem_univ k)

lemma attn2Prob_diag_ge {m : ℕ} (hm : 0 < m) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u k : Fin m) : attn2Prob α β u k ≤ attn2Prob α β u u := by
  unfold attn2Prob
  have hpos : 0 < ∑ j : Fin m, Real.exp (β * sVal α u j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hpos.le
  by_cases hk : k = u
  · subst hk; exact le_rfl
  · exact mul_le_mul_of_nonneg_left (sVal_diag_gt_off hα hk).le hβ

lemma attn2Prob_diag_gt {m : ℕ} (hm : 0 < m) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {u k : Fin m} (hk : k ≠ u) : attn2Prob α β u k < attn2Prob α β u u := by
  unfold attn2Prob
  have hpos : 0 < ∑ j : Fin m, Real.exp (β * sVal α u j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hpos
  exact mul_lt_mul_of_pos_left (sVal_diag_gt_off hα hk) hβ

lemma attn2Prob_diag_ge_inv_m {m : ℕ} (hm : 0 < m) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u : Fin m) : 1 / (m : ℝ) ≤ attn2Prob α β u u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 1 = ∑ k : Fin m, attn2Prob α β u k := (attn2Prob_sum_one hm α β u).symm
  have h2 : ∑ k : Fin m, attn2Prob α β u k ≤ (m : ℝ) * attn2Prob α β u u := by
    calc ∑ k : Fin m, attn2Prob α β u k
        ≤ ∑ _k : Fin m, attn2Prob α β u u := Finset.sum_le_sum fun k _ => attn2Prob_diag_ge hm hα hβ u k
      _ = (m : ℝ) * attn2Prob α β u u := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (div_le_iff₀ hm_pos).mpr (by linarith)

/-- Reduced Layer-2 output softmax probabilities `q_k` on key tokens `x_{k+1}` and `q_off` on
each of the `d - m` non-key tokens. -/
noncomputable def outZ (m d : ℕ) (α β w : ℝ) (u : Fin m) : ℝ :=
  ((d : ℝ) - (m : ℝ)) + ∑ k : Fin m, Real.exp (w * attn2Prob α β u k)

noncomputable def outQ (m d : ℕ) (α β w : ℝ) (u k : Fin m) : ℝ :=
  Real.exp (w * attn2Prob α β u k) / outZ m d α β w u

noncomputable def outQOff (m d : ℕ) (α β w : ℝ) (u : Fin m) : ℝ :=
  1 / outZ m d α β w u

lemma outZ_pos {m d : ℕ} (_hm : 0 < m) (hmd : m < d) (α β w : ℝ) (u : Fin m) :
    0 < outZ m d α β w u := by
  have : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
  have hsum : 0 < ∑ k : Fin m, Real.exp (w * attn2Prob α β u k) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, _hm⟩, Finset.mem_univ _⟩
  unfold outZ; linarith

lemma outQ_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) (u k : Fin m) :
    0 < outQ m d α β w u k :=
  div_pos (Real.exp_pos _) (outZ_pos hm hmd α β w u)

lemma outQOff_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) (u : Fin m) :
    0 < outQOff m d α β w u :=
  div_pos one_pos (outZ_pos hm hmd α β w u)

lemma outQ_sum_eq {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) (u : Fin m) :
    ∑ k : Fin m, outQ m d α β w u k = 1 - ((d : ℝ) - (m : ℝ)) * outQOff m d α β w u := by
  have hZ := (outZ_pos hm hmd α β w u).ne'
  unfold outQ outQOff
  rw [← Finset.sum_div]
  unfold outZ at hZ ⊢
  field_simp [hZ]; ring

/-- Reduced per-position cross-entropy loss `ℓ_u(α, β, w)` and population average `indPopCE`. -/
noncomputable def indLossAt (m d : ℕ) (α β w : ℝ) (u : Fin m) : ℝ :=
  Real.log (outZ m d α β w u) - w * attn2Prob α β u u

noncomputable def indPopCE (m d : ℕ) (α β w : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ u : Fin m, indLossAt m d α β w u

lemma indLossAt_nonneg {m d : ℕ} (_hm : 0 < m) (hmd : m < d) (α β w : ℝ) (u : Fin m) :
    0 ≤ indLossAt m d α β w u := by
  unfold indLossAt
  have hle : Real.exp (w * attn2Prob α β u u) ≤ outZ m d α β w u := by
    unfold outZ
    have h1 : Real.exp (w * attn2Prob α β u u) ≤ ∑ k : Fin m, Real.exp (w * attn2Prob α β u k) :=
      Finset.single_le_sum (f := fun k => Real.exp (w * attn2Prob α β u k)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ u)
    have h2 : (0 : ℝ) ≤ (d : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
    linarith
  have := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at this; linarith

lemma indPopCE_nonneg {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    0 ≤ indPopCE m d α β w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => indLossAt_nonneg hm hmd α β w u)

/-- Full unconstrained matrix Layer-1 attention output `h_{k+1}^{attn}(α, x) ∈ ℝ^d`. -/
noncomputable def layer1Out {m d : ℕ} (α : ℝ) (x : Fin (m + 1) ↪ Fin d) (k : Fin m) : Fin d → ℝ :=
  fun i => ∑ j : Fin (m + 1), attn1Prob α k j * oneHot (x j) i

lemma layer1Out_dot_query {m d : ℕ} (α : ℝ) (x : Fin (m + 1) ↪ Fin d) (u k : Fin m) :
    vecDot (oneHot (x u.castSucc)) (layer1Out α x k) = sVal α u k := by
  unfold vecDot layer1Out
  have h1 : ∑ i : Fin d, oneHot (x u.castSucc) i *
        ∑ j : Fin (m + 1), attn1Prob α k j * oneHot (x j) i =
      ∑ j : Fin (m + 1), attn1Prob α k j * oneHot (x j) (x u.castSucc) := by
    simp [oneHot]
  rw [h1, Finset.sum_eq_single u.castSucc]
  · simp [oneHot, attn1Prob_eq_sVal]
  · intro j _ hj; simp [oneHot, x.injective.ne hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma layer1Out_sum {m d : ℕ} (α : ℝ) (x : Fin (m + 1) ↪ Fin d) (k : Fin m) :
    ∑ i : Fin d, layer1Out α x k i = 1 := by
  unfold layer1Out
  rw [Finset.sum_comm]
  have h1 : ∀ j : Fin (m + 1), ∑ i : Fin d, attn1Prob α k j * oneHot (x j) i = attn1Prob α k j := fun j => by
    rw [← Finset.mul_sum]; simp [oneHot]
  simp_rw [h1]; exact attn1Prob_sum_one α k

lemma layer1Out_perm {m d : ℕ} (α : ℝ) (x : Fin (m + 1) ↪ Fin d)
    (π : Equiv.Perm (Fin d)) (k : Fin m) (c : Fin d) :
    layer1Out α (x.trans π.toEmbedding) k (π c) = layer1Out α x k c := by
  unfold layer1Out oneHot
  exact Finset.sum_congr rfl fun j _ => by simp

/-- Full unconstrained matrix Layer-2 logits, probabilities, output logits, and cross-entropy loss. -/
noncomputable def fullAttn2Prob {m d : ℕ} (α : ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (m + 1) ↪ Fin d) (u k : Fin m) : ℝ :=
  let logit := fun j : Fin m => vecDot (oneHot (x u.castSucc)) (matVec B (layer1Out α x j))
  Real.exp (logit k) / ∑ j : Fin m, Real.exp (logit j)

noncomputable def fullOutLogits {m d : ℕ} (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (m + 1) ↪ Fin d) (u : Fin m) : Fin d → ℝ :=
  fun i => ∑ k : Fin m, fullAttn2Prob α B x u k * matVec W (oneHot (x k.succ)) i

noncomputable def fullOutQ {m d : ℕ} (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (i : Fin d) : ℝ :=
  let z := fullOutLogits α B W x u
  Real.exp (z i) / ∑ c : Fin d, Real.exp (z c)

noncomputable def fullIndLoss {m d : ℕ} (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (m + 1) ↪ Fin d) (u : Fin m) : ℝ :=
  let z := fullOutLogits α B W x u
  Real.log (∑ i : Fin d, Real.exp (z i)) - z (x u.succ)

noncomputable def fullIndPopCE (m d : ℕ) (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let N : ℝ := ((Fintype.card (Fin (m + 1) ↪ Fin d) : ℕ) : ℝ)
  (1 / (N * (m : ℝ))) * ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, fullIndLoss α B W x u

/-- Exact value of Layer-2 probabilities on `B = β • projCenter d`. -/
lemma fullAttn2Prob_sym {m d : ℕ} (α β : ℝ) (x : Fin (m + 1) ↪ Fin d) (u k : Fin m) :
    fullAttn2Prob α (β • projCenter d) x u k = attn2Prob α β u k := by
  unfold fullAttn2Prob attn2Prob
  have hlog : ∀ j : Fin m,
      vecDot (oneHot (x u.castSucc)) (matVec (β • projCenter d) (layer1Out α x j)) =
      β * sVal α u j - β / (d : ℝ) := fun j => by
    have h1 : matVec (β • projCenter d) (layer1Out α x j) =
        fun i => β * layer1Out α x j i - β / (d : ℝ) := by
      funext i; unfold matVec projCenter
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      calc ∑ r : Fin d, β * ((if i = r then (1 : ℝ) else 0) - 1 / (d : ℝ)) * layer1Out α x j r
          = ∑ r : Fin d, (β * ((if i = r then (1 : ℝ) else 0) * layer1Out α x j r) -
              (β / (d : ℝ)) * layer1Out α x j r) :=
            Finset.sum_congr rfl fun r _ => by ring
        _ = β * layer1Out α x j i - (β / (d : ℝ)) * ∑ r : Fin d, layer1Out α x j r := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp
        _ = β * layer1Out α x j i - β / (d : ℝ) := by rw [layer1Out_sum, mul_one]
    rw [h1]; unfold vecDot
    have hsp : ∑ i : Fin d, oneHot (x u.castSucc) i * (β * layer1Out α x j i - β / (d : ℝ)) =
        β * ∑ i : Fin d, oneHot (x u.castSucc) i * layer1Out α x j i -
        (β / (d : ℝ)) * ∑ i : Fin d, oneHot (x u.castSucc) i := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hq := layer1Out_dot_query α x u j
    unfold vecDot at hq
    rw [hsp, hq]; simp [oneHot]
  simp_rw [hlog, sub_eq_add_neg, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-- Exact value of full-matrix logits on `(β • projCenter d, w • projCenter d)`. -/
lemma fullOutLogits_sym {m d : ℕ} (hm : 0 < m) (α β w : ℝ)
    (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (i : Fin d) :
    fullOutLogits α (β • projCenter d) (w • projCenter d) x u i =
      (∑ k : Fin m, attn2Prob α β u k * (w * oneHot (x k.succ) i)) - w / (d : ℝ) := by
  unfold fullOutLogits
  simp_rw [fullAttn2Prob_sym]
  have hmv : ∀ k : Fin m, matVec (w • projCenter d) (oneHot (x k.succ)) i =
      w * oneHot (x k.succ) i - w / (d : ℝ) := fun k => by
    unfold matVec projCenter
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, oneHot]
    rw [Finset.sum_eq_single (x k.succ)]
    · simp only [↓reduceIte, mul_one]; split_ifs <;> ring
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, attn2Prob_sum_one hm, one_mul]

/-- Exact loss equivalence between the full `(d × d, d × d)` matrix network and the reduced
3-parameter induction-head loss `indPopCE`. -/
theorem fullIndPopCE_eq_reduced {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    fullIndPopCE m d α (β • projCenter d) (w • projCenter d) = indPopCE m d α β w := by
  have hcard_pos : 0 < Fintype.card (Fin (m + 1) ↪ Fin d) :=
    Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb (by omega : m + 1 ≤ d)⟩
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin (m + 1) ↪ Fin d) : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpt : ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m),
      fullIndLoss α (β • projCenter d) (w • projCenter d) x u = indLossAt m d α β w u := by
    intro x u
    unfold fullIndLoss indLossAt
    simp_rw [fullOutLogits_sym hm α β w x u]
    set c : Fin d → ℝ := fun i => ∑ k : Fin m, attn2Prob α β u k * (w * oneHot (x k.succ) i)
    have hshift : Real.log (∑ i : Fin d, Real.exp (c i - w / (d : ℝ))) - (c (x u.succ) - w / (d : ℝ)) =
        Real.log (∑ i : Fin d, Real.exp (c i)) - c (x u.succ) := by
      have hs : ∑ i : Fin d, Real.exp (c i - w / (d : ℝ)) =
          (∑ i : Fin d, Real.exp (c i)) * Real.exp (-(w / (d : ℝ))) := by
        simp_rw [sub_eq_add_neg, Real.exp_add, ← Finset.sum_mul]
      have hpos : 0 < ∑ i : Fin d, Real.exp (c i) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨x u.succ, Finset.mem_univ _⟩
      rw [hs, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [hshift]
    have hc_on : ∀ k : Fin m, c (x k.succ) = w * attn2Prob α β u k := fun k => by
      dsimp only [c]
      rw [Finset.sum_eq_single k]
      · simp [oneHot]; ring
      · intro j _ hj; simp [oneHot, x.injective.ne (fun h => hj (Fin.succ_injective _ h.symm))]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hc_off : ∀ i : Fin d, i ∉ Finset.univ.image (fun k : Fin m => x k.succ) → c i = 0 := fun i hi => by
      dsimp only [c]
      exact Finset.sum_eq_zero fun k _ => by
        have hne : i ≠ x k.succ := fun h => hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
        simp [oneHot, hne]
    rw [hc_on u]; congr 2
    let S := Finset.univ.image (fun k : Fin m => x k.succ)
    have hcard_S : S.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective _ (x.injective h))]; simp
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hcomp : ∑ i ∈ Finset.univ \ S, Real.exp (c i) = (d : ℝ) - (m : ℝ) := by
      have h1 : ∑ i ∈ Finset.univ \ S, Real.exp (c i) = ∑ _i ∈ Finset.univ \ S, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by rw [hc_off i (Finset.mem_sdiff.mp hi).2, Real.exp_zero]
      have hcs : (Finset.univ \ S).card = d - m := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simp only [Finset.card_univ, Fintype.card_fin, hcard_S] at this; omega
      rw [h1, Finset.sum_const, hcs, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : m ≤ d)]
    have hS : ∑ i ∈ S, Real.exp (c i) = ∑ k : Fin m, Real.exp (w * attn2Prob α β u k) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.succ_injective _ (x.injective h))]
      exact Finset.sum_congr rfl fun k _ => by rw [hc_on k]
    rw [hcomp, hS]; rfl
  unfold fullIndPopCE indPopCE
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN_pos.ne', hm_pos.ne']

/-- Exact closed-form partial derivatives of the reduced loss `indPopCE`. -/
noncomputable def indDelta (m d : ℕ) (α β w : ℝ) (u : Fin m) : ℝ :=
  attn2Prob α β u u - ∑ k : Fin m, attn2Prob α β u k * outQ m d α β w u k

noncomputable def gradW (m d : ℕ) (α β w : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ u : Fin m, (-indDelta m d α β w u)

noncomputable def gradBeta (m d : ℕ) (α β w : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ u : Fin m,
    w * ∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) *
      (sVal α u k - ∑ j : Fin m, attn2Prob α β u j * sVal α u j)

noncomputable def gradAlpha (m d : ℕ) (α β w : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ u : Fin m,
    β * w * ∑ k : Fin m,
      attn2Prob α β u k * (outQ m d α β w u k - (if k = u then 1 else 0) + indDelta m d α β w u) *
      sValDeriv α u k

/-- Exact `HasDerivAt` for `attn2Prob` in `β` and `α`. -/
lemma hasDerivAt_attn2Prob_gen {m : ℕ} (hm : 0 < m) (lf : ℝ → Fin m → ℝ) (dl : Fin m → ℝ) (t : ℝ)
    (hl : ∀ j : Fin m, HasDerivAt (fun τ => lf τ j) (dl j) t) (k : Fin m) :
    let p := fun j : Fin m => Real.exp (lf t j) / ∑ r : Fin m, Real.exp (lf t r)
    HasDerivAt (fun τ => Real.exp (lf τ k) / ∑ r : Fin m, Real.exp (lf τ r))
      (p k * (dl k - ∑ j : Fin m, p j * dl j)) t := by
  intro p
  have hpos : 0 < ∑ r : Fin m, Real.exp (lf t r) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hnum := (hl k).exp
  have hden := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (hl r).exp
  convert hnum.div hden hpos.ne' using 1
  dsimp only [p]
  have hsum : ∑ j : Fin m, (Real.exp (lf t j) / ∑ r : Fin m, Real.exp (lf t r)) * dl j =
      (∑ j : Fin m, Real.exp (lf t j) * dl j) / ∑ r : Fin m, Real.exp (lf t r) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; field_simp [hpos.ne']

lemma hasDerivAt_indLossAt_of_dp {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) (u : Fin m) (pf : ℝ → Fin m → ℝ) (dp : Fin m → ℝ) (t : ℝ)
    (hpf : pf t = attn2Prob α β u)
    (hdp : ∀ k : Fin m, HasDerivAt (fun τ => pf τ k) (dp k) t) :
    HasDerivAt (fun τ => Real.log (((d : ℝ) - (m : ℝ)) + ∑ k : Fin m, Real.exp (w * pf τ k)) - w * pf τ u)
      (w * ∑ k : Fin m, (outQ m d α β w u k - if k = u then 1 else 0) * dp k) t := by
  have hZ : ((d : ℝ) - (m : ℝ)) + ∑ k : Fin m, Real.exp (w * pf t k) = outZ m d α β w u := by
    rw [hpf]; rfl
  have hZ_ne : ((d : ℝ) - (m : ℝ)) + ∑ k : Fin m, Real.exp (w * pf t k) ≠ 0 :=
    hZ ▸ (outZ_pos hm hmd α β w u).ne'
  have hZd := (hasDerivAt_const t ((d : ℝ) - (m : ℝ))).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ((hdp k).const_mul w).exp)
  have hsub := (hZd.log (by simpa only [Finset.sum_apply, Pi.add_apply] using hZ_ne)).sub ((hdp u).const_mul w)
  convert hsub using 1
  dsimp only [Finset.sum_apply, Pi.add_apply]
  rw [hZ, hpf]
  simp only [Finset.sum_sub_distrib, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add]
  rw [show (∑ k : Fin m, Real.exp (w * attn2Prob α β u k) * (w * dp k)) / outZ m d α β w u = ∑ k : Fin m, Real.exp (w * attn2Prob α β u k) * (w * dp k) / outZ m d α β w u from Finset.sum_div _ _ _]
  have hsum : ∑ k : Fin m, Real.exp (w * attn2Prob α β u k) * (w * dp k) / outZ m d α β w u =
      ∑ k : Fin m, w * (outQ m d α β w u k * dp k) :=
    Finset.sum_congr rfl fun k _ => by unfold outQ; ring
  rw [hsum, mul_sub, Finset.mul_sum]

lemma hasDerivAt_indPopCE_w {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    HasDerivAt (fun w' => indPopCE m d α β w') (gradW m d α β w) w := by
  have hpt : ∀ u : Fin m,
      HasDerivAt (fun w' => indLossAt m d α β w' u) (-indDelta m d α β w u) w := fun u => by
    have hZ := (outZ_pos hm hmd α β w u).ne'
    have hZd : HasDerivAt (fun w' => outZ m d α β w' u)
        (∑ k : Fin m, Real.exp (w * attn2Prob α β u k) * attn2Prob α β u k) w := by
      unfold outZ
      convert (hasDerivAt_const w ((d : ℝ) - (m : ℝ))).add
        (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          ((hasDerivAt_id w).mul_const (attn2Prob α β u k)).exp) using 1
      simp
    exact ((hZd.log hZ).sub ((hasDerivAt_id w).mul_const (attn2Prob α β u u))).congr_deriv (by
      unfold indDelta outQ
      rw [Finset.sum_div]
      have hsum : ∑ k : Fin m, Real.exp (w * attn2Prob α β u k) * attn2Prob α β u k / outZ m d α β w u =
          ∑ k : Fin m, attn2Prob α β u k * (Real.exp (w * attn2Prob α β u k) / outZ m d α β w u) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]; ring)
  unfold indPopCE gradW
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun u _ => hpt u).const_mul (1 / (m : ℝ))

lemma hasDerivAt_indPopCE_beta {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    HasDerivAt (fun β' => indPopCE m d α β' w) (gradBeta m d α β w) β := by
  unfold indPopCE gradBeta
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun u _ => ?_).const_mul _
  have hdp := fun k : Fin m => hasDerivAt_attn2Prob_gen hm
    (fun b j => b * sVal α u j) (fun j => sVal α u j) β
    (fun j => by simpa using (hasDerivAt_id β).mul_const (sVal α u j)) k
  have h := hasDerivAt_indLossAt_of_dp hm hmd α β w u (fun b => attn2Prob α b u) _ β rfl hdp
  exact h.congr_deriv (by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold attn2Prob; ring)

lemma hasDerivAt_indPopCE_alpha {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    HasDerivAt (fun α' => indPopCE m d α' β w) (gradAlpha m d α β w) α := by
  unfold indPopCE gradAlpha
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun u _ => ?_).const_mul _
  have hdp := fun k : Fin m => hasDerivAt_attn2Prob_gen hm
    (fun a j => β * sVal a u j) (fun j => β * sValDeriv α u j) α
    (fun j => (hasDerivAt_sVal α u j).const_mul β) k
  have h := hasDerivAt_indLossAt_of_dp hm hmd α β w u (fun a => attn2Prob a β u) _ α rfl hdp
  convert h using 1
  set dBar := ∑ j : Fin m, attn2Prob α β u j * sValDeriv α u j
  have hbar : ∑ j : Fin m, attn2Prob α β u j * (β * sValDeriv α u j) = β * dBar := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hdiff : ∑ k : Fin m, (outQ m d α β w u k - if k = u then 1 else 0) *
        (attn2Prob α β u k * (β * sValDeriv α u k - β * dBar)) =
      β * (∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) * sValDeriv α u k +
        dBar * indDelta m d α β w u) := by
    have hq_sum : ∑ k : Fin m, (outQ m d α β w u k - if k = u then 1 else 0) * attn2Prob α β u k =
        -indDelta m d α β w u := by
      unfold indDelta
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have : ∑ k : Fin m, outQ m d α β w u k * attn2Prob α β u k =
          ∑ k : Fin m, attn2Prob α β u k * outQ m d α β w u k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      linarith
    have h1 : ∑ k : Fin m, (outQ m d α β w u k - if k = u then 1 else 0) *
          (attn2Prob α β u k * (β * sValDeriv α u k - β * dBar)) =
        β * (∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) * sValDeriv α u k) -
        (β * dBar) * (∑ k : Fin m, (outQ m d α β w u k - if k = u then 1 else 0) * attn2Prob α β u k) := by
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hq_sum]; ring
  have hdiff' : ∑ k : Fin m, (outQ m d α β w u k - if k = u then 1 else 0) *
        (attn2Prob α β u k * (β * sValDeriv α u k - ∑ j : Fin m, attn2Prob α β u j * (β * sValDeriv α u j))) =
      β * (∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) * sValDeriv α u k +
        dBar * indDelta m d α β w u) := by
    have : ∑ j : Fin m, attn2Prob α β u j * (β * sValDeriv α u j) = β * dBar := hbar
    simpa only [this] using hdiff
  have hdiff'' : ∑ k : Fin m, (outQ m d α β w u k - if k = u then 1 else 0) *
        ((Real.exp (β * sVal α u k) / ∑ r : Fin m, Real.exp (β * sVal α u r)) *
          (β * sValDeriv α u k - ∑ j : Fin m, (Real.exp (β * sVal α u j) / ∑ r : Fin m, Real.exp (β * sVal α u r)) * (β * sValDeriv α u j))) =
      β * (∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) * sValDeriv α u k +
        dBar * indDelta m d α β w u) := hdiff'
  rw [hdiff'']
  have hrew : ∑ k : Fin m, attn2Prob α β u k *
        (outQ m d α β w u k - (if k = u then 1 else 0) + indDelta m d α β w u) * sValDeriv α u k =
      ∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) * sValDeriv α u k +
      indDelta m d α β w u * dBar := by
    dsimp only [dBar]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]; ring

/-- Exact full-matrix gradients `fullGradB`, `fullGradW` of `fullIndPopCE`. -/
noncomputable def fullLossGradW {m d : ℕ} (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (m + 1) ↪ Fin d) (u : Fin m) : Matrix (Fin d) (Fin d) ℝ :=
  let p := fullAttn2Prob α B x u
  let q := fullOutQ α B W x u
  Matrix.of fun r c => (q r - if r = x u.succ then 1 else 0) * ∑ k : Fin m, p k * oneHot (x k.succ) c

noncomputable def fullLossGradB {m d : ℕ} (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (m + 1) ↪ Fin d) (u : Fin m) : Matrix (Fin d) (Fin d) ℝ :=
  let p := fullAttn2Prob α B x u
  let q := fullOutQ α B W x u
  let ck : Fin m → ℝ := fun k => ∑ i : Fin d, (q i - if i = x u.succ then 1 else 0) * W i (x k.succ)
  let cBar : ℝ := ∑ j : Fin m, p j * ck j
  Matrix.of fun r c =>
    if r = x u.castSucc then ∑ k : Fin m, p k * (ck k - cBar) * layer1Out α x k c else 0

noncomputable def fullGradW (m d : ℕ) (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let N : ℝ := ((Fintype.card (Fin (m + 1) ↪ Fin d) : ℕ) : ℝ)
  (1 / (N * (m : ℝ))) • ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, fullLossGradW α B W x u

noncomputable def fullGradB (m d : ℕ) (α : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let N : ℝ := ((Fintype.card (Fin (m + 1) ↪ Fin d) : ℕ) : ℝ)
  (1 / (N * (m : ℝ))) • ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, fullLossGradB α B W x u

private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d =
    ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma hasDerivAt_fullIndPopCE_W_line {m d : ℕ} (hm : 0 < m)
    (α : ℝ) (B W ΔW : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun τ => fullIndPopCE m d α B (W + τ • ΔW))
      (matFrobInner (fullGradW m d α B (W + t • ΔW)) ΔW) t := by
  have hloss : ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m),
      HasDerivAt (fun τ => fullIndLoss α B (W + τ • ΔW) x u)
        (matFrobInner (fullLossGradW α B (W + t • ΔW) x u) ΔW) t := by
    intro x u
    let p := fullAttn2Prob α B x u
    let dz : Fin d → ℝ := fun i => ∑ k : Fin m, p k * ΔW i (x k.succ)
    have hzd : ∀ i : Fin d, HasDerivAt (fun τ => fullOutLogits α B (W + τ • ΔW) x u i) (dz i) t := fun i => by
      unfold fullOutLogits matVec
      have hterm : ∀ k : Fin m, HasDerivAt
          (fun τ => p k * ∑ j : Fin d, (W + τ • ΔW) i j * oneHot (x k.succ) j)
          (p k * ΔW i (x k.succ)) t := fun k => by
        have hs : (fun τ => p k * ∑ j : Fin d, (W + τ • ΔW) i j * oneHot (x k.succ) j) =
            fun τ => p k * (W i (x k.succ) + τ * ΔW i (x k.succ)) := by
          funext τ; congr 1; simp [oneHot]
        rw [hs]
        simpa using ((hasDerivAt_id t).mul_const (ΔW i (x k.succ))).const_add (W i (x k.succ)) |>.const_mul (p k)
      exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k
    have hZ_pos : 0 < ∑ i : Fin d, Real.exp (fullOutLogits α B (W + t • ΔW) x u i) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨x u.succ, Finset.mem_univ _⟩
    have hlog := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hzd i).exp).log hZ_pos.ne'
    convert hlog.sub (hzd (x u.succ)) using 1
    dsimp only; rw [Finset.sum_div]
    unfold matFrobInner fullLossGradW
    simp only [Matrix.of_apply]
    have hlhs : ∑ i : Fin d, Real.exp (fullOutLogits α B (W + t • ΔW) x u i) * dz i /
          ∑ c : Fin d, Real.exp (fullOutLogits α B (W + t • ΔW) x u c) - dz (x u.succ) =
        ∑ r : Fin d, (fullOutQ α B (W + t • ΔW) x u r - if r = x u.succ then 1 else 0) * dz r := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1; exact Finset.sum_congr rfl fun r _ => by unfold fullOutQ; ring
    rw [hlhs]
    exact Finset.sum_congr rfl fun r _ => by
      dsimp only [dz]
      have hswap : ∑ c : Fin d, (fullOutQ α B (W + t • ΔW) x u r - if r = x u.succ then 1 else 0) *
            (∑ k : Fin m, p k * oneHot (x k.succ) c) * ΔW r c =
          (fullOutQ α B (W + t • ΔW) x u r - if r = x u.succ then 1 else 0) *
            ∑ k : Fin m, p k * ∑ c : Fin d, oneHot (x k.succ) c * ΔW r c := by
        rw [Finset.mul_sum]
        calc ∑ c : Fin d, (fullOutQ α B (W + t • ΔW) x u r - if r = x u.succ then 1 else 0) *
                (∑ k : Fin m, p k * oneHot (x k.succ) c) * ΔW r c
            = ∑ c : Fin d, ∑ k : Fin m,
                (fullOutQ α B (W + t • ΔW) x u r - if r = x u.succ then 1 else 0) *
                (p k * (oneHot (x k.succ) c * ΔW r c)) :=
              Finset.sum_congr rfl fun c _ => by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k : Fin m, ∑ c : Fin d,
                (fullOutQ α B (W + t • ΔW) x u r - if r = x u.succ then 1 else 0) *
                (p k * (oneHot (x k.succ) c * ΔW r c)) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hswap]; simp [oneHot]
  unfold fullIndPopCE
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun u _ => hloss x u).const_mul
    (1 / (((Fintype.card (Fin (m + 1) ↪ Fin d) : ℕ) : ℝ) * (m : ℝ)))
  refine hs.congr_deriv ?_
  unfold matFrobInner fullGradW
  set c0 : ℝ := 1 / (((Fintype.card (Fin (m + 1) ↪ Fin d) : ℕ) : ℝ) * (m : ℝ))
  have hswap := sum4_swap (fun (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (r c : Fin d) =>
    c0 * (fullLossGradW α B (W + t • ΔW) x u r c * ΔW r c))
  calc c0 * ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, ∑ r : Fin d, ∑ c : Fin d,
          fullLossGradW α B (W + t • ΔW) x u r c * ΔW r c
      = ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, ∑ r : Fin d, ∑ c : Fin d,
          c0 * (fullLossGradW α B (W + t • ΔW) x u r c * ΔW r c) := by
        simp only [Finset.mul_sum]
    _ = ∑ r : Fin d, ∑ c : Fin d, ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m,
          c0 * (fullLossGradW α B (W + t • ΔW) x u r c * ΔW r c) := hswap
    _ = ∑ r : Fin d, ∑ c : Fin d,
          (c0 • ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, fullLossGradW α B (W + t • ΔW) x u) r c * ΔW r c := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring

lemma hasDerivAt_fullIndPopCE_B_line {m d : ℕ} (hm : 0 < m)
    (α : ℝ) (B ΔB W : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun τ => fullIndPopCE m d α (B + τ • ΔB) W)
      (matFrobInner (fullGradB m d α (B + t • ΔB) W) ΔB) t := by
  have hloss : ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m),
      HasDerivAt (fun τ => fullIndLoss α (B + τ • ΔB) W x u)
        (matFrobInner (fullLossGradB α (B + t • ΔB) W x u) ΔB) t := by
    intro x u
    let Bt := B + t • ΔB
    let p := fullAttn2Prob α Bt x u
    let dl : Fin m → ℝ := fun j => vecDot (oneHot (x u.castSucc)) (matVec ΔB (layer1Out α x j))
    have hl : ∀ j : Fin m,
        HasDerivAt (fun τ => vecDot (oneHot (x u.castSucc)) (matVec (B + τ • ΔB) (layer1Out α x j)))
          (dl j) t := fun j => by
      have heq : (fun τ => vecDot (oneHot (x u.castSucc)) (matVec (B + τ • ΔB) (layer1Out α x j))) =
          fun τ => vecDot (oneHot (x u.castSucc)) (matVec B (layer1Out α x j)) + τ * dl j := by
        funext τ; unfold vecDot matVec dl
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; unfold vecDot matVec; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
      rw [heq]; simpa only [id_eq, one_mul, zero_add] using ((hasDerivAt_id t).mul_const (dl j)).const_add (vecDot (oneHot (x u.castSucc)) (matVec B (layer1Out α x j)))
    have hdp : ∀ k : Fin m, HasDerivAt (fun τ => fullAttn2Prob α (B + τ • ΔB) x u k)
        (p k * (dl k - ∑ j : Fin m, p j * dl j)) t := fun k =>
      hasDerivAt_attn2Prob_gen hm _ dl t hl k
    let dz : Fin d → ℝ := fun i =>
      ∑ k : Fin m, (p k * (dl k - ∑ j : Fin m, p j * dl j)) * matVec W (oneHot (x k.succ)) i
    have hzd : ∀ i : Fin d, HasDerivAt (fun τ => fullOutLogits α (B + τ • ΔB) W x u i) (dz i) t := fun i =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hdp k).mul_const _
    have hZ_pos : 0 < ∑ i : Fin d, Real.exp (fullOutLogits α Bt W x u i) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨x u.succ, Finset.mem_univ _⟩
    have hlog := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hzd i).exp).log hZ_pos.ne'
    convert hlog.sub (hzd (x u.succ)) using 1
    dsimp only; rw [Finset.sum_div]
    let q := fullOutQ α Bt W x u
    let ck : Fin m → ℝ := fun k => ∑ i : Fin d, (q i - if i = x u.succ then 1 else 0) * W i (x k.succ)
    let cBar : ℝ := ∑ j : Fin m, p j * ck j
    have h1 : ∑ i : Fin d, Real.exp (fullOutLogits α Bt W x u i) * dz i /
          ∑ c : Fin d, Real.exp (fullOutLogits α Bt W x u c) - dz (x u.succ) =
        ∑ k : Fin m, (p k * (dl k - ∑ j : Fin m, p j * dl j)) * ck k := by
      have ha : ∑ i : Fin d, Real.exp (fullOutLogits α Bt W x u i) * dz i /
            ∑ c : Fin d, Real.exp (fullOutLogits α Bt W x u c) - dz (x u.succ) =
          ∑ i : Fin d, (q i - if i = x u.succ then 1 else 0) * dz i := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1; exact Finset.sum_congr rfl fun i _ => by dsimp only [q, fullOutQ]; ring
      rw [ha]
      calc ∑ i : Fin d, (q i - if i = x u.succ then 1 else 0) * dz i
          = ∑ i : Fin d, ∑ k : Fin m,
              (q i - if i = x u.succ then 1 else 0) *
              ((p k * (dl k - ∑ j : Fin m, p j * dl j)) * matVec W (oneHot (x k.succ)) i) :=
            Finset.sum_congr rfl fun i _ => by dsimp only [dz]; rw [Finset.mul_sum]
        _ = ∑ k : Fin m, (p k * (dl k - ∑ j : Fin m, p j * dl j)) *
              ∑ i : Fin d, (q i - if i = x u.succ then 1 else 0) * matVec W (oneHot (x k.succ)) i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := Finset.sum_congr rfl fun k _ => by
              congr 1; exact Finset.sum_congr rfl fun i _ => by simp [matVec, oneHot]
    have h2 : ∑ k : Fin m, (p k * (dl k - ∑ j : Fin m, p j * dl j)) * ck k =
        ∑ k : Fin m, p k * (ck k - cBar) * dl k := by
      have hp_sum : ∑ k : Fin m, p k = 1 := by
        dsimp only [p, fullAttn2Prob]
        have hpos : 0 < ∑ j : Fin m, Real.exp (vecDot (oneHot (x u.castSucc)) (matVec Bt (layer1Out α x j))) :=
          Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        rw [← Finset.sum_div, div_self hpos.ne']
      calc ∑ k : Fin m, (p k * (dl k - ∑ j : Fin m, p j * dl j)) * ck k
          = (∑ k : Fin m, p k * ck k * dl k) -
            (∑ j : Fin m, p j * dl j) * (∑ k : Fin m, p k * ck k) := by
            have he : ∀ k : Fin m, (p k * (dl k - ∑ j : Fin m, p j * dl j)) * ck k =
                p k * ck k * dl k - (∑ j : Fin m, p j * dl j) * (p k * ck k) := fun k => by ring
            simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (∑ k : Fin m, p k * ck k * dl k) - cBar * (∑ k : Fin m, p k * dl k) := by
            dsimp only [cBar]; ring
        _ = ∑ k : Fin m, p k * (ck k - cBar) * dl k := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2]
    unfold matFrobInner fullLossGradB
    simp only [Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdl : ∀ k : Fin m, dl k = ∑ c : Fin d, layer1Out α x k c * ΔB (x u.castSucc) c := fun k => by
      dsimp only [dl]; unfold vecDot matVec
      simp [oneHot, mul_comm]
    simp_rw [hdl, Finset.mul_sum]
    have hcBar_rew : (∑ y : Fin d, ∑ j : Fin m,
          fullAttn2Prob α (B + t • ΔB) x u j *
            ((fullOutQ α (B + t • ΔB) W x u y - if y = x u.succ then 1 else 0) * W y (x j.succ))) = cBar := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [p, ck, q, Bt]; rw [Finset.mul_sum]
    simp_rw [hcBar_rew]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [p, ck]; ring
  unfold fullIndPopCE
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun u _ => hloss x u).const_mul
    (1 / (((Fintype.card (Fin (m + 1) ↪ Fin d) : ℕ) : ℝ) * (m : ℝ)))
  refine hs.congr_deriv ?_
  unfold matFrobInner fullGradB
  set c0 : ℝ := 1 / (((Fintype.card (Fin (m + 1) ↪ Fin d) : ℕ) : ℝ) * (m : ℝ))
  have hswap := sum4_swap (fun (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (r c : Fin d) =>
    c0 * (fullLossGradB α (B + t • ΔB) W x u r c * ΔB r c))
  calc c0 * ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, ∑ r : Fin d, ∑ c : Fin d,
          fullLossGradB α (B + t • ΔB) W x u r c * ΔB r c
      = ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, ∑ r : Fin d, ∑ c : Fin d,
          c0 * (fullLossGradB α (B + t • ΔB) W x u r c * ΔB r c) := by
        simp only [Finset.mul_sum]
    _ = ∑ r : Fin d, ∑ c : Fin d, ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m,
          c0 * (fullLossGradB α (B + t • ΔB) W x u r c * ΔB r c) := hswap
    _ = ∑ r : Fin d, ∑ c : Fin d,
          (c0 • ∑ x : Fin (m + 1) ↪ Fin d, ∑ u : Fin m, fullLossGradB α (B + t • ΔB) W x u) r c * ΔB r c := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring

private lemma fullOutQ_sym_perm {m d : ℕ} (hm : 0 < m) (α β w : ℝ)
    (x : Fin (m + 1) ↪ Fin d) (π : Equiv.Perm (Fin d)) (u : Fin m) (i : Fin d) :
    fullOutQ α (β • projCenter d) (w • projCenter d) (x.trans π.toEmbedding) u (π i) =
    fullOutQ α (β • projCenter d) (w • projCenter d) x u i := by
  unfold fullOutQ
  have hlog : ∀ c : Fin d,
      fullOutLogits α (β • projCenter d) (w • projCenter d) (x.trans π.toEmbedding) u (π c) =
      fullOutLogits α (β • projCenter d) (w • projCenter d) x u c := fun c => by
    simp only [fullOutLogits_sym hm α β w, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      oneHot, Equiv.apply_eq_iff_eq]
  dsimp only
  rw [hlog i]
  congr 1
  rw [← Equiv.sum_comp π (fun c => Real.exp (fullOutLogits α (β • projCenter d) (w • projCenter d) (x.trans π.toEmbedding) u c))]
  exact Finset.sum_congr rfl fun c _ => by rw [hlog c]

/-- **Exact `S_d` Symmetry Reduction for `∇_W`**: at every point `(α, β • P_⊥, w • P_⊥)` on the
symmetric manifold, the full unconstrained `d × d` gradient equals `(gradW / (d - 1)) • P_⊥`! -/
theorem fullGradW_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradW m d α (β • projCenter d) (w • projCenter d) =
      (gradW m d α β w / ((d : ℝ) - 1)) • projCenter d := by
  have hd2 : 2 ≤ d := by omega
  have hperm : ∀ (π : Equiv.Perm (Fin d)) (r c : Fin d),
      fullGradW m d α (β • projCenter d) (w • projCenter d) (π r) (π c) =
      fullGradW m d α (β • projCenter d) (w • projCenter d) r c := by
    intro π r c
    unfold fullGradW
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    congr 1
    let e : (Fin (m + 1) ↪ Fin d) ≃ (Fin (m + 1) ↪ Fin d) := Equiv.embeddingCongr (Equiv.refl _) π
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by
      have he : e x = x.trans π.toEmbedding := by ext j; rfl
      rw [he]
      unfold fullLossGradW
      simp only [Matrix.of_apply, fullAttn2Prob_sym, fullOutQ_sym_perm hm α β w x π u r,
        Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq,
        oneHot]
  have hcol : ∀ c : Fin d, ∑ r : Fin d,
      fullGradW m d α (β • projCenter d) (w • projCenter d) r c = 0 := by
    intro c
    unfold fullGradW
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, ← Finset.mul_sum]
    have hpt : ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m),
        ∑ r : Fin d, fullLossGradW α (β • projCenter d) (w • projCenter d) x u r c = 0 := by
      intro x u; unfold fullLossGradW; simp only [Matrix.of_apply, ← Finset.sum_mul]
      have hq : ∑ r : Fin d, (fullOutQ α (β • projCenter d) (w • projCenter d) x u r -
            if r = x u.succ then 1 else 0) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        unfold fullOutQ
        have hpos : 0 < ∑ c' : Fin d, Real.exp (fullOutLogits α (β • projCenter d) (w • projCenter d) x u c') :=
          Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨x u.succ, Finset.mem_univ _⟩
        rw [← Finset.sum_div, div_self hpos.ne', sub_self]
      rw [hq, zero_mul]
    rw [Finset.sum_comm]
    have h0 : ∑ x : Fin (m + 1) ↪ Fin d, ∑ r : Fin d, ∑ u : Fin m,
          fullLossGradW α (β • projCenter d) (w • projCenter d) x u r c = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun u _ => hpt x u
    rw [h0, mul_zero]
  have hrow : ∀ r : Fin d, ∑ c : Fin d,
      fullGradW m d α (β • projCenter d) (w • projCenter d) r c = 0 := fun r => by
    have := hcol r
    simpa only [matrix_perm_inv_symm _ hperm r] using this
  have hred := matrix_eq_smul_projCenter_of_perm_inv_rowSum_zero hd2 _ hperm hrow
  have hd_line : HasDerivAt (fun τ => fullIndPopCE m d α (β • projCenter d) ((w + τ) • projCenter d))
      (matFrobInner (fullGradW m d α (β • projCenter d) (w • projCenter d)) (projCenter d)) 0 := by
    have h := hasDerivAt_fullIndPopCE_W_line hm α (β • projCenter d) (w • projCenter d) (projCenter d) 0
    have heq : (fun τ => fullIndPopCE m d α (β • projCenter d) (w • projCenter d + τ • projCenter d)) =
        fun τ => fullIndPopCE m d α (β • projCenter d) ((w + τ) • projCenter d) := by
      funext τ; congr 1; ext i j; simp [add_mul]
    simpa [heq] using h
  have hd_red : HasDerivAt (fun τ => fullIndPopCE m d α (β • projCenter d) ((w + τ) • projCenter d))
      (gradW m d α β w) 0 := by
    simp_rw [fullIndPopCE_eq_reduced hm hmd]
    simpa using (hasDerivAt_indPopCE_w hm hmd α β (w + 0)).comp 0 ((hasDerivAt_id 0).const_add w)
  have hfrob : matFrobInner (fullGradW m d α (β • projCenter d) (w • projCenter d)) (projCenter d) =
      gradW m d α β w := hd_line.unique hd_red
  rwa [hfrob] at hred

/-- **Exact `S_d` Symmetry Reduction for `∇_B`**: at every point `(α, β • P_⊥, w • P_⊥)` on the
symmetric manifold, the full unconstrained `d × d` gradient equals `(gradBeta / (d - 1)) • P_⊥`! -/
theorem fullGradB_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradB m d α (β • projCenter d) (w • projCenter d) =
      (gradBeta m d α β w / ((d : ℝ) - 1)) • projCenter d := by
  have hd2 : 2 ≤ d := by omega
  have hperm : ∀ (π : Equiv.Perm (Fin d)) (r c : Fin d),
      fullGradB m d α (β • projCenter d) (w • projCenter d) (π r) (π c) =
      fullGradB m d α (β • projCenter d) (w • projCenter d) r c := by
    intro π r c
    unfold fullGradB
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    congr 1
    let e : (Fin (m + 1) ↪ Fin d) ≃ (Fin (m + 1) ↪ Fin d) := Equiv.embeddingCongr (Equiv.refl _) π
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by
      have he : e x = x.trans π.toEmbedding := by ext j; rfl
      rw [he]
      unfold fullLossGradB
      have hck : ∀ k : Fin m,
          ∑ i : Fin d,
            (fullOutQ α (β • projCenter d) (w • projCenter d) (x.trans π.toEmbedding) u i -
              if i = (x.trans π.toEmbedding) u.succ then 1 else 0) *
            (w • projCenter d) i ((x.trans π.toEmbedding) k.succ) =
          ∑ i : Fin d,
            (fullOutQ α (β • projCenter d) (w • projCenter d) x u i -
              if i = x u.succ then 1 else 0) *
            (w • projCenter d) i (x k.succ) := fun k => by
        rw [← Equiv.sum_comp π]
        exact Finset.sum_congr rfl fun i _ => by
          rw [fullOutQ_sym_perm hm α β w x π u i]
          simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq,
            Matrix.smul_apply, smul_eq_mul, projCenter, Matrix.of_apply]
      simp only [Matrix.of_apply, fullAttn2Prob_sym, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq, layer1Out_perm]
      split_ifs
      · exact Finset.sum_congr rfl fun k _ => by
          have hk := hck k
          simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at hk
          have hbar : (∑ j : Fin m, attn2Prob α β u j *
                ∑ i : Fin d,
                  (fullOutQ α (β • projCenter d) (w • projCenter d) (x.trans π.toEmbedding) u i -
                    if i = π (x u.succ) then 1 else 0) * (w • projCenter d) i (π (x j.succ))) =
              ∑ j : Fin m, attn2Prob α β u j *
                ∑ i : Fin d,
                  (fullOutQ α (β • projCenter d) (w • projCenter d) x u i -
                    if i = x u.succ then 1 else 0) * (w • projCenter d) i (x j.succ) :=
            Finset.sum_congr rfl fun j _ => by
              have hj := hck j
              simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at hj
              rw [hj]
          rw [hk, hbar]
      · rfl
  have hrow : ∀ r : Fin d, ∑ c : Fin d,
      fullGradB m d α (β • projCenter d) (w • projCenter d) r c = 0 := by
    intro r
    unfold fullGradB
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, ← Finset.mul_sum]
    have hpt : ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m),
        ∑ c : Fin d, fullLossGradB α (β • projCenter d) (w • projCenter d) x u r c = 0 := by
      intro x u; unfold fullLossGradB; simp only [Matrix.of_apply]
      split_ifs
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, layer1Out_sum, mul_one]
        set p := fullAttn2Prob α (β • projCenter d) x u
        set ck : Fin m → ℝ := fun k =>
          ∑ i : Fin d, (fullOutQ α (β • projCenter d) (w • projCenter d) x u i -
            if i = x u.succ then 1 else 0) * (w • projCenter d) i (x k.succ)
        have hp_sum : ∑ k : Fin m, p k = 1 := by
          simp_rw [show ∀ k : Fin m, p k = attn2Prob α β u k from fun k => fullAttn2Prob_sym α β x u k]
          exact attn2Prob_sum_one hm α β u
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, sub_self]
      · simp
    rw [Finset.sum_comm]
    have h0 : ∑ x : Fin (m + 1) ↪ Fin d, ∑ c : Fin d, ∑ u : Fin m,
          fullLossGradB α (β • projCenter d) (w • projCenter d) x u r c = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun u _ => hpt x u
    rw [h0, mul_zero]
  have hred := matrix_eq_smul_projCenter_of_perm_inv_rowSum_zero hd2 _ hperm hrow
  have hd_line : HasDerivAt (fun τ => fullIndPopCE m d α ((β + τ) • projCenter d) (w • projCenter d))
      (matFrobInner (fullGradB m d α (β • projCenter d) (w • projCenter d)) (projCenter d)) 0 := by
    have h := hasDerivAt_fullIndPopCE_B_line hm α (β • projCenter d) (projCenter d) (w • projCenter d) 0
    have heq : (fun τ => fullIndPopCE m d α (β • projCenter d + τ • projCenter d) (w • projCenter d)) =
        fun τ => fullIndPopCE m d α ((β + τ) • projCenter d) (w • projCenter d) := by
      funext τ; congr 1; ext i j; simp [add_mul]
    simpa [heq] using h
  have hd_red : HasDerivAt (fun τ => fullIndPopCE m d α ((β + τ) • projCenter d) (w • projCenter d))
      (gradBeta m d α β w) 0 := by
    simp_rw [fullIndPopCE_eq_reduced hm hmd]
    simpa using (hasDerivAt_indPopCE_beta hm hmd α (β + 0) w).comp 0 ((hasDerivAt_id 0).const_add β)
  have hfrob : matFrobInner (fullGradB m d α (β • projCenter d) (w • projCenter d)) (projCenter d) =
      gradBeta m d α β w := hd_line.unique hd_red
  rwa [hfrob] at hred

/-- Exact `HasDerivAt` for `fullIndPopCE` in `α` on the symmetric manifold. -/
theorem hasDerivAt_fullIndPopCE_alpha_sym {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    HasDerivAt (fun α' => fullIndPopCE m d α' (β • projCenter d) (w • projCenter d))
      (gradAlpha m d α β w) α := by
  simp_rw [fullIndPopCE_eq_reduced hm hmd]
  exact hasDerivAt_indPopCE_alpha hm hmd α β w

/-- Discrete gradient descent on the reduced 3-parameter circuit `(α, β, w)`. -/
noncomputable def indGD (m d : ℕ) (η : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | t + 1 =>
    let s := indGD m d η t
    (s.1 - η t * gradAlpha m d s.1 s.2.1 s.2.2,
     s.2.1 - η t * gradBeta m d s.1 s.2.1 s.2.2,
     s.2.2 - η t * gradW m d s.1 s.2.1 s.2.2)

/-- Full unconstrained `(α, B, W)` matrix gradient descent from exact zero `(0, 0, 0)`.
Notice step size `(d - 1) * η t` on `(B, W)` compensates the exact Frobenius norm `‖P_⊥‖_F² = d - 1`
(any positive scaling preserves the invariant manifold identically). -/
noncomputable def fullIndGD (m d : ℕ) (η : ℕ → ℝ) :
    ℕ → ℝ × Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  | 0 => (0, 0, 0)
  | t + 1 =>
    let s := fullIndGD m d η t
    (s.1 - η t * gradAlpha m d s.1 (matFrobInner s.2.1 (projCenter d) / ((d : ℝ) - 1))
        (matFrobInner s.2.2 (projCenter d) / ((d : ℝ) - 1)),
     s.2.1 - (((d : ℝ) - 1) * η t) • fullGradB m d s.1 s.2.1 s.2.2,
     s.2.2 - (((d : ℝ) - 1) * η t) • fullGradW m d s.1 s.2.1 s.2.2)

/-- **Exact Manifold Invariance of Full Unconstrained Matrix GD**: for ALL `t : ℕ`, full matrix GD
from `(0, 0, 0)` equals `(α_t, β_t • projCenter d, w_t • projCenter d)` identically! -/
theorem fullIndGD_stays_on_sym_manifold {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (η : ℕ → ℝ) (t : ℕ) :
    let s := indGD m d η t
    fullIndGD m d η t = (s.1, s.2.1 • projCenter d, s.2.2 • projCenter d) := by
  have hd_pos : 0 < d := by omega
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    linarith
  have hfrob_smul : ∀ c : ℝ,
      matFrobInner (c • projCenter d) (projCenter d) / ((d : ℝ) - 1) = c := fun c => by
    unfold matFrobInner
    simp_rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    change c * matFrobInner (projCenter d) (projCenter d) / ((d : ℝ) - 1) = c
    rw [projCenter_frobNorm_sq hd_pos]; field_simp [hd1_ne]
  induction t with
  | zero => simp [fullIndGD, indGD]
  | succ t ih =>
    simp only [fullIndGD, indGD, ih, hfrob_smul,
      fullGradB_eq_smul_projCenter hm hmd, fullGradW_eq_smul_projCenter hm hmd]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hd1_ne]
    · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hd1_ne]

/-! ## Section 3: Unified Master Inequality, Gradient Signs & 3-Stage Circuit Emergence -/

/-- **Unified Master Gap Inequality**:
`Δ_u = p_u - ∑_k p_k q_k ≥ p_u (d - m) q_off > 0` for ALL `α ≥ 0, β ≥ 0, w : ℝ`! -/
theorem indDelta_lower_and_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : ℝ) (u : Fin m) :
    attn2Prob α β u u * ((d : ℝ) - (m : ℝ)) * outQOff m d α β w u ≤ indDelta m d α β w u ∧
    0 < indDelta m d α β w u := by
  have hsum_le : ∑ k : Fin m, attn2Prob α β u k * outQ m d α β w u k ≤
      attn2Prob α β u u * ∑ k : Fin m, outQ m d α β w u k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (attn2Prob_diag_ge hm hα hβ u k) (outQ_pos hm hmd α β w u k).le
  rw [outQ_sum_eq hm hmd] at hsum_le
  have hlo : attn2Prob α β u u * ((d : ℝ) - (m : ℝ)) * outQOff m d α β w u ≤
      indDelta m d α β w u := by unfold indDelta; linarith
  have hdm : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
  have hpos : 0 < attn2Prob α β u u * ((d : ℝ) - (m : ℝ)) * outQOff m d α β w u :=
    mul_pos (mul_pos (attn2Prob_pos hm α β u u) hdm) (outQOff_pos hm hmd α β w u)
  exact ⟨hlo, lt_of_lt_of_le hpos hlo⟩

/-- Exact strict negative gradient signs on ALL of `[0, ∞)³`! -/
theorem indPopCE_grad_signs {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {α β w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    gradW m d α β w < 0 ∧
    gradBeta m d α β w ≤ 0 ∧ (0 < w → gradBeta m d α β w < 0) ∧
    gradAlpha m d α β w ≤ 0 ∧ (0 < β → 0 < w → gradAlpha m d α β w < 0) := by
  have hm_pos : 0 < m := by omega
  have hdm_pos : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
  have hΔ : ∀ u : Fin m, 0 < indDelta m d α β w u := fun u =>
    (indDelta_lower_and_pos hm_pos hmd hα hβ w u).2
  have hgW : gradW m d α β w < 0 := by
    unfold gradW
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have h := Finset.sum_lt_sum (s := Finset.univ) (f := fun u : Fin m => -indDelta m d α β w u) (g := fun _ => (0 : ℝ)) (fun u _ => (neg_neg_of_pos (hΔ u)).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, neg_neg_of_pos (hΔ ⟨0, hm_pos⟩)⟩; simpa using h
  have hβ_pt : ∀ u : Fin m,
      ∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) *
        (sVal α u k - ∑ j : Fin m, attn2Prob α β u j * sVal α u j) ≤
      -(sVal α u u - ∑ j : Fin m, attn2Prob α β u j * sVal α u j) * indDelta m d α β w u ∧
      0 < sVal α u u - ∑ j : Fin m, attn2Prob α β u j * sVal α u j := by
    intro u
    set sBar := ∑ j : Fin m, attn2Prob α β u j * sVal α u j
    have hs_gap : 0 < sVal α u u - sBar := by
      have h1 : sVal α u u - sBar = ∑ k : Fin m, attn2Prob α β u k * (sVal α u u - sVal α u k) := by
        dsimp only [sBar]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, attn2Prob_sum_one hm_pos, one_mul]
      rw [h1]
      let k1 : Fin m := if u.val = 0 then ⟨1, by omega⟩ else ⟨0, hm_pos⟩
      have hk1 : k1 ≠ u := by
        intro h; have := congrArg Fin.val h; dsimp only [k1] at this; split_ifs at this with hu0 <;> simp_all
      refine Finset.sum_pos' (fun k _ => ?_) ⟨k1, Finset.mem_univ _, ?_⟩
      · by_cases hk : k = u
        · subst hk; simp
        · exact mul_nonneg (attn2Prob_pos hm_pos α β u k).le (sub_nonneg.mpr (sVal_diag_gt_off hα hk).le)
      · exact mul_pos (attn2Prob_pos hm_pos α β u k1) (sub_pos.mpr (sVal_diag_gt_off hα hk1))
    have hsplit : ∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) *
          (sVal α u k - sBar) =
        ∑ k : Fin m, attn2Prob α β u k * outQ m d α β w u k * (sVal α u k - sBar) -
        attn2Prob α β u u * (sVal α u u - sBar) := by
      simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hbd : ∑ k : Fin m, attn2Prob α β u k * outQ m d α β w u k * (sVal α u k - sBar) ≤
        (sVal α u u - sBar) * ∑ k : Fin m, attn2Prob α β u k * outQ m d α β w u k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        have hle : sVal α u k - sBar ≤ sVal α u u - sBar := by
          by_cases hk : k = u
          · subst hk; exact le_rfl
          · linarith [sVal_diag_gt_off hα hk]
        calc attn2Prob α β u k * outQ m d α β w u k * (sVal α u k - sBar)
            ≤ attn2Prob α β u k * outQ m d α β w u k * (sVal α u u - sBar) :=
              mul_le_mul_of_nonneg_left hle
                (mul_nonneg (attn2Prob_pos hm_pos α β u k).le (outQ_pos hm_pos hmd α β w u k).le)
          _ = (sVal α u u - sBar) * (attn2Prob α β u k * outQ m d α β w u k) := by ring
    exact ⟨by unfold indDelta; linarith, hs_gap⟩
  have hgB_neg : 0 < w → gradBeta m d α β w < 0 := fun hw_pos => by
    unfold gradBeta
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have hu_neg : ∀ u : Fin m, w * ∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - if k = u then 1 else 0) * (sVal α u k - ∑ j : Fin m, attn2Prob α β u j * sVal α u j) < 0 := fun u =>
      mul_neg_of_pos_of_neg hw_pos (lt_of_le_of_lt (hβ_pt u).1 (mul_neg_of_neg_of_pos (neg_neg_of_pos (hβ_pt u).2) (hΔ u)))
    have h := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : Fin m => (0 : ℝ)) (fun u _ => (hu_neg u).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hu_neg ⟨0, hm_pos⟩⟩; simpa using h
  have hgB_nonpos : gradBeta m d α β w ≤ 0 := by
    by_cases hw0 : 0 < w
    · exact (hgB_neg hw0).le
    · have : w = 0 := le_antisymm (le_of_not_gt hw0) hw
      simp [gradBeta, this]
  have hα_pt : ∀ u : Fin m,
      ∑ k : Fin m, attn2Prob α β u k *
        (outQ m d α β w u k - (if k = u then 1 else 0) + indDelta m d α β w u) *
        sValDeriv α u k < 0 := by
    intro u
    have hdiag_coef : outQ m d α β w u u - 1 + indDelta m d α β w u < 0 := by
      have h1 : 1 - outQ m d α β w u u - indDelta m d α β w u =
          (1 - attn2Prob α β u u) * (1 - outQ m d α β w u u) +
          ∑ k ∈ Finset.univ.erase u, attn2Prob α β u k * outQ m d α β w u k := by
        unfold indDelta
        rw [← Finset.add_sum_erase Finset.univ
          (fun k => attn2Prob α β u k * outQ m d α β w u k) (Finset.mem_univ u)]
        ring
      have hq_lt : outQ m d α β w u u < 1 := by
        have hsum : outQ m d α β w u u ≤ ∑ k : Fin m, outQ m d α β w u k :=
          Finset.single_le_sum (fun k _ => (outQ_pos hm_pos hmd α β w u k).le) (Finset.mem_univ u)
        rw [outQ_sum_eq hm_pos hmd] at hsum
        linarith [mul_pos hdm_pos (outQOff_pos hm_pos hmd α β w u)]
      have hp_lt : attn2Prob α β u u < 1 := by
        let k1 : Fin m := if u.val = 0 then ⟨1, by omega⟩ else ⟨0, hm_pos⟩
        have hk1 : k1 ≠ u := by
          intro h; have := congrArg Fin.val h; dsimp only [k1] at this; split_ifs at this with hu0 <;> simp_all
        have hs := attn2Prob_sum_one hm_pos α β u
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hs
        have hpos : 0 < ∑ k ∈ Finset.univ.erase u, attn2Prob α β u k :=
          Finset.sum_pos (fun k _ => attn2Prob_pos hm_pos α β u k) ⟨k1, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩⟩
        linarith
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase u, attn2Prob α β u k * outQ m d α β w u k :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (attn2Prob_pos hm_pos α β u k).le (outQ_pos hm_pos hmd α β w u k).le
      linarith [mul_pos (sub_pos.mpr hp_lt) (sub_pos.mpr hq_lt)]
    have hterm_nonpos : ∀ k : Fin m, attn2Prob α β u k *
        (outQ m d α β w u k - (if k = u then 1 else 0) + indDelta m d α β w u) *
        sValDeriv α u k ≤ 0 := fun k => by
      unfold sValDeriv
      by_cases h1 : k.val < u.val
      · simp [h1]
      · by_cases h2 : k.val = u.val
        · have hku : k = u := Fin.ext h2
          subst hku; simp only [lt_self_iff_false, ↓reduceIte]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (attn2Prob_pos hm_pos α β k k).le hdiag_coef.le)
            (by positivity)
        · have hne : k ≠ u := fun h => h2 (congrArg Fin.val h)
          simp only [h1, h2, hne, ↓reduceIte, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (attn2Prob_pos hm_pos α β u k).le
              (add_nonneg (outQ_pos hm_pos hmd α β w u k).le (hΔ u).le))
            (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_pos α]) (sq_nonneg _))
    by_cases hu0 : u.val = 0
    · let k1 : Fin m := ⟨1, by omega⟩
      have hk1_gt : u.val < k1.val := by simp [k1, hu0]
      have hk1_ne : k1 ≠ u := fun h => by have := congrArg Fin.val h; omega
      have hneg1 : attn2Prob α β u k1 *
          (outQ m d α β w u k1 - (if k1 = u then 1 else 0) + indDelta m d α β w u) *
          sValDeriv α u k1 < 0 := by
        unfold sValDeriv
        have hnlt : ¬ k1.val < u.val := by omega
        have hneq : k1.val ≠ u.val := by omega
        simp only [hnlt, hneq, hk1_ne, ↓reduceIte, sub_zero]
        exact mul_neg_of_pos_of_neg
          (mul_pos (attn2Prob_pos hm_pos α β u k1)
            (add_pos (outQ_pos hm_pos hmd α β w u k1) (hΔ u)))
          (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos α)) (sq_pos_of_pos (by positivity : (0 : ℝ) < Real.exp α + (k1.val : ℝ))))
      have h := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : Fin m => (0 : ℝ)) (fun k _ => hterm_nonpos k) ⟨k1, Finset.mem_univ _, hneg1⟩; simpa using h
    · have hneg_u : attn2Prob α β u u *
          (outQ m d α β w u u - (if u = u then 1 else 0) + indDelta m d α β w u) *
          sValDeriv α u u < 0 := by
        unfold sValDeriv
        simp only [lt_self_iff_false, ↓reduceIte]
        have hu_pos : (0 : ℝ) < (u.val : ℝ) := Nat.cast_pos.mpr (by omega)
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (attn2Prob_pos hm_pos α β u u) hdiag_coef)
          (div_pos (mul_pos (Real.exp_pos α) hu_pos) (by positivity))
      have h := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : Fin m => (0 : ℝ)) (fun k _ => hterm_nonpos k) ⟨u, Finset.mem_univ _, hneg_u⟩; simpa using h
  have hgA_neg : 0 < β → 0 < w → gradAlpha m d α β w < 0 := fun hβp hwp => by
    unfold gradAlpha
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have hu_neg : ∀ u : Fin m, β * w * ∑ k : Fin m, attn2Prob α β u k * (outQ m d α β w u k - (if k = u then 1 else 0) + indDelta m d α β w u) * sValDeriv α u k < 0 := fun u =>
      mul_neg_of_pos_of_neg (mul_pos hβp hwp) (hα_pt u)
    have h := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : Fin m => (0 : ℝ)) (fun u _ => (hu_neg u).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hu_neg ⟨0, hm_pos⟩⟩; simpa using h
  have hgA_nonpos : gradAlpha m d α β w ≤ 0 := by
    by_cases hbw : 0 < β ∧ 0 < w
    · exact (hgA_neg hbw.1 hbw.2).le
    · have : β * w = 0 := by
        by_cases h1 : 0 < β
        · have hw0 : w = 0 := le_antisymm (le_of_not_gt fun h2 => hbw ⟨h1, h2⟩) hw
          simp [hw0]
        · have hβ0 : β = 0 := le_antisymm (le_of_not_gt h1) hβ
          simp [hβ0]
      simp [gradAlpha, this]
  exact ⟨hgW, hgB_nonpos, hgB_neg, hgA_nonpos, hgA_neg⟩

/-- Exact **3-stage emergent induction-head circuit formation** from exact zero `(0, 0, 0)`!
- **Step 1**: copying gain turns on (`w₁ = η₀ (1/m - 1/d) > 0`), while `α₁ = β₁ = 0`;
- **Step 2**: causal content-matching head turns on (`β₂ > 0`), while `α₂ = 0` (`w₂ > w₁`);
- **Step 3**: previous-token lag head turns on (**`α₃ > 0`**, `β₃ > β₂`, `w₃ > w₂`)! -/
theorem indGD_three_stage_emergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) :
    let s1 := indGD m d η 1
    let s2 := indGD m d η 2
    let s3 := indGD m d η 3
    s1.1 = 0 ∧ s1.2.1 = 0 ∧ s1.2.2 = η 0 * (1 / (m : ℝ) - 1 / (d : ℝ)) ∧ 0 < s1.2.2 ∧
    s2.1 = 0 ∧ 0 < s2.2.1 ∧ s1.2.2 < s2.2.2 ∧
    0 < s3.1 ∧ s2.2.1 < s3.2.1 ∧ s2.2.2 < s3.2.2 := by
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgW0 : gradW m d 0 0 0 = 1 / (d : ℝ) - 1 / (m : ℝ) := by
    unfold gradW indDelta
    have hp : ∀ u k : Fin m, attn2Prob 0 0 u k = 1 / (m : ℝ) := fun u k => by
      simp [attn2Prob, Finset.sum_const, nsmul_eq_mul]
    have hZ : ∀ u : Fin m, outZ m d 0 0 0 u = (d : ℝ) := fun u => by
      unfold outZ; simp [Finset.sum_const, nsmul_eq_mul]
    have hq : ∀ u k : Fin m, outQ m d 0 0 0 u k = 1 / (d : ℝ) := fun u k => by
      unfold outQ; rw [hZ u]; simp
    simp_rw [hp, hq, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm_r.ne', hd_r.ne']; ring
  have hs1_a : (indGD m d η 1).1 = 0 := by simp [indGD, gradAlpha]
  have hs1_b : (indGD m d η 1).2.1 = 0 := by simp [indGD, gradBeta]
  have hs1_w : (indGD m d η 1).2.2 = η 0 * (1 / (m : ℝ) - 1 / (d : ℝ)) := by
    simp [indGD, hgW0]; ring
  have hs1_w_pos : 0 < (indGD m d η 1).2.2 := by
    rw [hs1_w]
    exact mul_pos (hη 0) (sub_pos.mpr (one_div_lt_one_div_of_lt hm_r (Nat.cast_lt.mpr hmd)))
  have hsg1 := indPopCE_grad_signs hm hmd (le_refl 0) (le_refl 0) hs1_w_pos.le
  have hs2_a : (indGD m d η 2).1 = 0 := by
    change (indGD m d η 1).1 - η 1 * gradAlpha m d (indGD m d η 1).1 (indGD m d η 1).2.1 (indGD m d η 1).2.2 = 0
    simp [hs1_a, hs1_b, gradAlpha]
  have hs2_b_pos : 0 < (indGD m d η 2).2.1 := by
    change 0 < (indGD m d η 1).2.1 - η 1 * gradBeta m d (indGD m d η 1).1 (indGD m d η 1).2.1 (indGD m d η 1).2.2
    rw [hs1_a, hs1_b, zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hη 1) (hsg1.2.2.1 hs1_w_pos))
  have hs2_w_gt : (indGD m d η 1).2.2 < (indGD m d η 2).2.2 := by
    change (indGD m d η 1).2.2 < (indGD m d η 1).2.2 - η 1 * gradW m d (indGD m d η 1).1 (indGD m d η 1).2.1 (indGD m d η 1).2.2
    rw [hs1_a, hs1_b]
    linarith [mul_neg_of_pos_of_neg (hη 1) hsg1.1]
  have hs2_w_pos : 0 < (indGD m d η 2).2.2 := lt_trans hs1_w_pos hs2_w_gt
  have hsg2 := indPopCE_grad_signs hm hmd (le_of_eq hs2_a.symm) hs2_b_pos.le hs2_w_pos.le
  have hs3_a_pos : 0 < (indGD m d η 3).1 := by
    change 0 < (indGD m d η 2).1 - η 2 * gradAlpha m d (indGD m d η 2).1 (indGD m d η 2).2.1 (indGD m d η 2).2.2
    have hα_n := hsg2.2.2.2.2 hs2_b_pos hs2_w_pos
    rw [hs2_a, zero_sub]
    rw [hs2_a] at hα_n
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hη 2) hα_n)
  have hs3_b_gt : (indGD m d η 2).2.1 < (indGD m d η 3).2.1 := by
    change (indGD m d η 2).2.1 < (indGD m d η 2).2.1 - η 2 * gradBeta m d (indGD m d η 2).1 (indGD m d η 2).2.1 (indGD m d η 2).2.2
    linarith [mul_neg_of_pos_of_neg (hη 2) (hsg2.2.2.1 hs2_w_pos)]
  have hs3_w_gt : (indGD m d η 2).2.2 < (indGD m d η 3).2.2 := by
    change (indGD m d η 2).2.2 < (indGD m d η 2).2.2 - η 2 * gradW m d (indGD m d η 2).1 (indGD m d η 2).2.1 (indGD m d η 2).2.2
    linarith [mul_neg_of_pos_of_neg (hη 2) hsg2.1]
  exact ⟨hs1_a, hs1_b, hs1_w, hs1_w_pos, hs2_a, hs2_b_pos, hs2_w_gt, hs3_a_pos, hs3_b_gt, hs3_w_gt⟩

/-! ## Section 4: Unconditional Global Convergence & Exact 100% Top-1 Accuracy -/

/-- Exact exponential upper bound on `indLossAt` for any `α, β, w`. -/
lemma indLossAt_le_exp {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) (u : Fin m) :
    indLossAt m d α β w u ≤
      ((d : ℝ) - (m : ℝ)) * Real.exp (-w * attn2Prob α β u u) +
      ∑ k ∈ Finset.univ.erase u, Real.exp (-w * (attn2Prob α β u u - attn2Prob α β u k)) := by
  unfold indLossAt
  have hZ_pos := outZ_pos hm hmd α β w u
  have he_pos : 0 < Real.exp (-w * attn2Prob α β u u) := Real.exp_pos _
  have hrew : Real.log (outZ m d α β w u) - w * attn2Prob α β u u =
      Real.log (outZ m d α β w u * Real.exp (-w * attn2Prob α β u u)) := by
    rw [Real.log_mul hZ_pos.ne' he_pos.ne', Real.log_exp]; ring
  rw [hrew]
  refine (Real.log_le_sub_one_of_pos (mul_pos hZ_pos he_pos)).trans_eq ?_
  unfold outZ
  rw [add_mul, Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hhead : Real.exp (w * attn2Prob α β u u) * Real.exp (-w * attn2Prob α β u u) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [hhead]
  have hrest : ∑ k ∈ Finset.univ.erase u, Real.exp (w * attn2Prob α β u k) * Real.exp (-w * attn2Prob α β u u) =
      ∑ k ∈ Finset.univ.erase u, Real.exp (-w * (attn2Prob α β u u - attn2Prob α β u k)) :=
    Finset.sum_congr rfl fun k _ => by rw [← Real.exp_add]; congr 1; ring
  rw [hrest]; ring

/-- **Unconditional Global Convergence of Full-Matrix 2-Layer Causal Induction Head GD**:
For ALL `m ≥ 2` (`T = m + 1 ≥ 3`), ALL `d ≥ m + 1`, and ANY positive step sequence `η : ℕ → ℝ`
with `∀ t, 0 < η t` and `∑_{s < t} η s → +∞` (in particular **every fixed `η > 0`!**),
full unconstrained `(α_t, B_t, W_t)` GD from exact zero `(0, 0, 0)` satisfies:
1. **Exact manifold invariance**: `(α_t, B_t, W_t) = (α_t, β_t • P_⊥, w_t • P_⊥)` for all `t`;
2. **Global monotonicity & divergence**: `0 ≤ α_t, β_t, w_t`, monotone nondecreasing, `w_t → +∞`;
3. **Exact `100%` Top-1 induction accuracy** for ALL `t ≥ 2` and EVERY prompt `(x, u)`
   (strictly beating the `1 / m` 1-layer position-free ceiling!);
4. **Global zero cross-entropy loss**: `fullIndPopCE m d α_t B_t W_t → 0`
   (strictly beating the `log m` 1-layer position-free lower bound!). -/
theorem twoLayer_induction_global_convergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hsum_div : Filter.Tendsto (fun t => ∑ s ∈ Finset.range t, η s) Filter.atTop Filter.atTop) :
    let traj := fullIndGD m d η
    let red := indGD m d η
    (∀ t : ℕ, traj t = ((red t).1, (red t).2.1 • projCenter d, (red t).2.2 • projCenter d)) ∧
    Filter.Tendsto (fun t => (red t).2.2) Filter.atTop Filter.atTop ∧
    (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (i : Fin d), i ≠ x u.succ →
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
    Filter.Tendsto (fun t => fullIndPopCE m d (traj t).1 (traj t).2.1 (traj t).2.2)
      Filter.atTop (nhds 0) := by
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdm_pos : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
  have hman : ∀ t : ℕ, fullIndGD m d η t =
      ((indGD m d η t).1, (indGD m d η t).2.1 • projCenter d, (indGD m d η t).2.2 • projCenter d) :=
    fun t => fullIndGD_stays_on_sym_manifold hm_pos hmd η t
  have hnn : ∀ t : ℕ, 0 ≤ (indGD m d η t).1 ∧ 0 ≤ (indGD m d η t).2.1 ∧ 0 ≤ (indGD m d η t).2.2 := by
    intro t; induction t with
    | zero => simp [indGD]
    | succ t ih =>
      have hsg := indPopCE_grad_signs hm hmd ih.1 ih.2.1 ih.2.2
      simp only [indGD]
      exact ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos (hη t).le hsg.2.2.2.1],
             by linarith [mul_nonpos_of_nonneg_of_nonpos (hη t).le hsg.2.1],
             by linarith [mul_nonpos_of_nonneg_of_nonpos (hη t).le hsg.1.le]⟩
  have hmono_step : ∀ t : ℕ,
      (indGD m d η t).1 ≤ (indGD m d η (t + 1)).1 ∧
      (indGD m d η t).2.1 ≤ (indGD m d η (t + 1)).2.1 ∧
      (indGD m d η t).2.2 ≤ (indGD m d η (t + 1)).2.2 := fun t => by
    have hsg := indPopCE_grad_signs hm hmd (hnn t).1 (hnn t).2.1 (hnn t).2.2
    simp only [indGD]
    exact ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos (hη t).le hsg.2.2.2.1],
           by linarith [mul_nonpos_of_nonneg_of_nonpos (hη t).le hsg.2.1],
           by linarith [mul_nonpos_of_nonneg_of_nonpos (hη t).le hsg.1.le]⟩
  have hmono_β : Monotone (fun t => (indGD m d η t).2.1) :=
    monotone_nat_of_le_succ fun t => (hmono_step t).2.1
  have hmono_w : Monotone (fun t => (indGD m d η t).2.2) :=
    monotone_nat_of_le_succ fun t => (hmono_step t).2.2
  rcases indGD_three_stage_emergence hm hmd hη with ⟨_, _, _, hw1p, _, hβ2p, hw2gt, _, _, _⟩
  have hβ_ge : ∀ t : ℕ, 2 ≤ t → (indGD m d η 2).2.1 ≤ (indGD m d η t).2.1 := fun t ht => hmono_β ht
  have hw_pos_ge2 : ∀ t : ℕ, 2 ≤ t → 0 < (indGD m d η t).2.2 := fun t ht =>
    lt_of_lt_of_le (lt_trans hw1p hw2gt) (hmono_w ht)
  -- Step 1: prove `w_t → +∞`
  have hw_div : Filter.Tendsto (fun t => (indGD m d η t).2.2) Filter.atTop Filter.atTop := by
    by_contra hnot
    have hbdd : ∃ W : ℝ, 0 ≤ W ∧ ∀ t : ℕ, (indGD m d η t).2.2 ≤ W := by
      have : ∃ W : ℝ, ∀ t : ℕ, (indGD m d η t).2.2 ≤ W := by
        rw [Filter.tendsto_atTop_atTop] at hnot
        push_neg at hnot
        rcases hnot with ⟨W, hW⟩
        refine ⟨W, fun t => ?_⟩
        by_contra hgt; push_neg at hgt
        rcases hW t with ⟨t', ht'1, ht'2⟩
        linarith [hmono_w ht'1]
      rcases this with ⟨W, hW⟩
      exact ⟨max W 0, le_max_right _ _, fun t => (hW t).trans (le_max_left _ _)⟩
    rcases hbdd with ⟨W, hW_nn, hW_le⟩
    set cW : ℝ := ((d : ℝ) - (m : ℝ)) * Real.exp (-W) / ((m : ℝ) * (d : ℝ))
    have hcW_pos : 0 < cW := by dsimp only [cW]; positivity
    have hgrad_le : ∀ t : ℕ, cW ≤ -gradW m d (indGD m d η t).1 (indGD m d η t).2.1 (indGD m d η t).2.2 := by
      intro t
      have ht_nn := hnn t
      have hZ_le : ∀ u : Fin m, outZ m d (indGD m d η t).1 (indGD m d η t).2.1 (indGD m d η t).2.2 u ≤
          (d : ℝ) * Real.exp W := fun u => by
        unfold outZ
        have hsum_le : ∑ k : Fin m, Real.exp ((indGD m d η t).2.2 *
              attn2Prob (indGD m d η t).1 (indGD m d η t).2.1 u k) ≤ (m : ℝ) * Real.exp W := by
          calc _ ≤ ∑ _k : Fin m, Real.exp W := Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr
                (by nlinarith [hW_le t, attn2Prob_le_one hm_pos (indGD m d η t).1 (indGD m d η t).2.1 u k, ht_nn.2.2])
            _ = (m : ℝ) * Real.exp W := by simp [Finset.sum_const, nsmul_eq_mul]
        have hdm_le : (d : ℝ) - (m : ℝ) ≤ ((d : ℝ) - (m : ℝ)) * Real.exp W := by
          nlinarith [Real.one_le_exp hW_nn, hdm_pos]
        linarith
      have hpt : ∀ u : Fin m, cW ≤ indDelta m d (indGD m d η t).1 (indGD m d η t).2.1 (indGD m d η t).2.2 u := by
        intro u
        have h1 := (indDelta_lower_and_pos hm_pos hmd ht_nn.1 ht_nn.2.1 (indGD m d η t).2.2 u).1
        have hp_lo := attn2Prob_diag_ge_inv_m hm_pos ht_nn.1 ht_nn.2.1 u
        have hq_lo : Real.exp (-W) / (d : ℝ) ≤
            outQOff m d (indGD m d η t).1 (indGD m d η t).2.1 (indGD m d η t).2.2 u := by
          unfold outQOff
          calc Real.exp (-W) / (d : ℝ)
              = 1 / ((d : ℝ) * Real.exp W) := by rw [Real.exp_neg]; field_simp [hd_r.ne']
            _ ≤ 1 / outZ m d (indGD m d η t).1 (indGD m d η t).2.1 (indGD m d η t).2.2 u :=
                div_le_div_of_nonneg_left zero_le_one (outZ_pos hm_pos hmd _ _ _ u) (hZ_le u)
        calc cW = (1 / (m : ℝ)) * ((d : ℝ) - (m : ℝ)) * (Real.exp (-W) / (d : ℝ)) := by
              dsimp only [cW]; ring
          _ ≤ attn2Prob (indGD m d η t).1 (indGD m d η t).2.1 u u * ((d : ℝ) - (m : ℝ)) *
                outQOff m d (indGD m d η t).1 (indGD m d η t).2.1 (indGD m d η t).2.2 u :=
              mul_le_mul (mul_le_mul_of_nonneg_right hp_lo hdm_pos.le) hq_lo (by positivity)
                (mul_nonneg (attn2Prob_pos hm_pos _ _ u u).le hdm_pos.le)
          _ ≤ _ := h1
      unfold gradW
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      simp_rw [neg_neg]
      calc cW = (1 / (m : ℝ)) * ((m : ℝ) * cW) := by field_simp [hm_r.ne']
        _ = (1 / (m : ℝ)) * ∑ _u : Fin m, cW := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / (m : ℝ)) * ∑ u : Fin m, indDelta m d (indGD m d η t).1 (indGD m d η t).2.1 (indGD m d η t).2.2 u :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hpt u) (by positivity)
    have hlow : ∀ t : ℕ, cW * ∑ s ∈ Finset.range t, η s ≤ (indGD m d η t).2.2 := fun t => by
      induction t with
      | zero => simp [indGD]
      | succ t ih =>
        rw [Finset.sum_range_succ, mul_add]
        simp only [indGD]
        have := mul_le_mul_of_nonneg_left (hgrad_le t) (hη t).le
        linarith
    have hev := (hsum_div.eventually_gt_atTop (W / cW))
    rcases hev.exists with ⟨t, ht⟩
    have := (div_lt_iff₀ hcW_pos).mp ht
    linarith [hlow t, hW_le t]
  -- Step 2: exact 100% Top-1 induction accuracy for all `t ≥ 2`
  have htop1 : ∀ t : ℕ, 2 ≤ t → ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (i : Fin d), i ≠ x u.succ →
      fullOutLogits (fullIndGD m d η t).1 (fullIndGD m d η t).2.1 (fullIndGD m d η t).2.2 x u i <
      fullOutLogits (fullIndGD m d η t).1 (fullIndGD m d η t).2.1 (fullIndGD m d η t).2.2 x u (x u.succ) := by
    intro t ht x u i hi
    rw [hman t]
    simp_rw [fullOutLogits_sym hm_pos]
    set α := (indGD m d η t).1
    set β := (indGD m d η t).2.1
    set w := (indGD m d η t).2.2
    have hα0 : 0 ≤ α := (hnn t).1
    have hβp : 0 < β := lt_of_lt_of_le hβ2p (hβ_ge t ht)
    have hwp : 0 < w := hw_pos_ge2 t ht
    have htarget : ∑ k : Fin m, attn2Prob α β u k * (w * oneHot (x k.succ) (x u.succ)) =
        w * attn2Prob α β u u := by
      rw [Finset.sum_eq_single u]
      · simp [oneHot]; ring
      · intro k _ hk; simp [oneHot, x.injective.ne (fun h => hk (Fin.succ_injective _ h.symm))]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [htarget]
    by_cases hex : ∃ k : Fin m, i = x k.succ
    · rcases hex with ⟨k, rfl⟩
      have hk_ne : k ≠ u := fun h => hi (by rw [h])
      have hval : ∑ j : Fin m, attn2Prob α β u j * (w * oneHot (x j.succ) (x k.succ)) =
          w * attn2Prob α β u k := by
        rw [Finset.sum_eq_single k]
        · simp [oneHot]; ring
        · intro j _ hj; simp [oneHot, x.injective.ne (fun h => hj (Fin.succ_injective _ h.symm))]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hval]; linarith [mul_lt_mul_of_pos_left (attn2Prob_diag_gt hm_pos hα0 hβp hk_ne) hwp]
    · push_neg at hex
      have hval : ∑ j : Fin m, attn2Prob α β u j * (w * oneHot (x j.succ) i) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [oneHot, hex j]
      rw [hval]; linarith [mul_pos hwp (attn2Prob_pos hm_pos α β u u)]
  -- Step 3: global zero cross-entropy convergence `fullIndPopCE → 0`
  have hloss_zero : Filter.Tendsto
      (fun t => fullIndPopCE m d (fullIndGD m d η t).1 (fullIndGD m d η t).2.1 (fullIndGD m d η t).2.2)
      Filter.atTop (nhds 0) := by
    set β₂ := (indGD m d η 2).2.1
    have hβ₂_pos : 0 < β₂ := hβ2p
    set δ₀ : ℝ := (1 / (m : ℝ)) * (1 - Real.exp (-(β₂ / ((m : ℝ) * (m : ℝ)))))
    have hδ₀_pos : 0 < δ₀ := by
      have hexp : Real.exp (-(β₂ / ((m : ℝ) * (m : ℝ)))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hβ₂_pos (mul_pos hm_r hm_r)))
      exact mul_pos (div_pos one_pos hm_r) (sub_pos.mpr hexp)
    let upper : ℕ → ℝ := fun t =>
      ((d : ℝ) - (m : ℝ)) * Real.exp (-(indGD m d η t).2.2 / (m : ℝ)) +
      ((m : ℝ) - 1) * Real.exp (-δ₀ * (indGD m d η t).2.2)
    have hup_zero : Filter.Tendsto upper Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t => ((d : ℝ) - (m : ℝ)) * Real.exp (-(indGD m d η t).2.2 / (m : ℝ)))
          Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun t => -(indGD m d η t).2.2 / (m : ℝ)) Filter.atTop Filter.atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp hw_div).atBot_div_const hm_r
        simpa using (Real.tendsto_exp_atBot.comp ht).const_mul ((d : ℝ) - (m : ℝ))
      have h2 : Filter.Tendsto (fun t => ((m : ℝ) - 1) * Real.exp (-δ₀ * (indGD m d η t).2.2))
          Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun t => -δ₀ * (indGD m d η t).2.2) Filter.atTop Filter.atBot :=
          by simpa only [neg_mul] using Filter.tendsto_neg_atTop_atBot.comp (hw_div.const_mul_atTop hδ₀_pos)
        simpa using (Real.tendsto_exp_atBot.comp ht).const_mul ((m : ℝ) - 1)
      simpa [upper] using h1.add h2
    refine squeeze_zero' (Filter.Eventually.of_forall fun t => ?_) ?_ hup_zero
    · rw [hman t, fullIndPopCE_eq_reduced hm_pos hmd]; exact indPopCE_nonneg hm_pos hmd _ _ _
    · filter_upwards [Filter.eventually_ge_atTop 2] with t ht
      rw [hman t, fullIndPopCE_eq_reduced hm_pos hmd]
      set α := (indGD m d η t).1
      set β := (indGD m d η t).2.1
      set w := (indGD m d η t).2.2
      have hα0 : 0 ≤ α := (hnn t).1
      have hβ_lo : β₂ ≤ β := hβ_ge t ht
      have hw0 : 0 ≤ w := (hw_pos_ge2 t ht).le
      have hpt : ∀ u : Fin m, indLossAt m d α β w u ≤ upper t := fun u => by
        have h1 := indLossAt_le_exp hm_pos hmd α β w u
        have hp_lo := attn2Prob_diag_ge_inv_m hm_pos hα0 (le_trans hβ₂_pos.le hβ_lo) u
        have ht1 : ((d : ℝ) - (m : ℝ)) * Real.exp (-w * attn2Prob α β u u) ≤
            ((d : ℝ) - (m : ℝ)) * Real.exp (-w / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hp_lo hw0; rw [mul_one_div] at this; rw [neg_mul, neg_div]; exact neg_le_neg this)) hdm_pos.le
        have hgap : ∀ k ∈ Finset.univ.erase u, δ₀ ≤ attn2Prob α β u u - attn2Prob α β u k := by
          intro k hk
          have hne : k ≠ u := Finset.ne_of_mem_erase hk
          have hsg := sVal_gap_lower hα0 hne
          have hrat : attn2Prob α β u k = attn2Prob α β u u * Real.exp (-β * (sVal α u u - sVal α u k)) := by
            unfold attn2Prob
            rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
          have hexp_le : Real.exp (-β * (sVal α u u - sVal α u k)) ≤
              Real.exp (-(β₂ / ((m : ℝ) * (m : ℝ)))) :=
            Real.exp_le_exp.mpr (by have h1 : β₂ * (1 / ((m : ℝ) * (m : ℝ))) ≤ β * (sVal α u u - sVal α u k) := mul_le_mul hβ_lo hsg (by positivity) (le_trans hβ₂_pos.le hβ_lo); rw [mul_one_div] at h1; linarith)
          calc δ₀ = (1 / (m : ℝ)) * (1 - Real.exp (-(β₂ / ((m : ℝ) * (m : ℝ))))) := rfl
            _ ≤ attn2Prob α β u u * (1 - Real.exp (-β * (sVal α u u - sVal α u k))) :=
                mul_le_mul hp_lo (by linarith)
                  (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hβ₂_pos.le (mul_nonneg hm_r.le hm_r.le)))))
                  (attn2Prob_pos hm_pos α β u u).le
            _ = attn2Prob α β u u - attn2Prob α β u k := by rw [hrat]; ring
        have ht2 : ∑ k ∈ Finset.univ.erase u, Real.exp (-w * (attn2Prob α β u u - attn2Prob α β u k)) ≤
            ((m : ℝ) - 1) * Real.exp (-δ₀ * w) := by
          calc _ ≤ ∑ _k ∈ Finset.univ.erase u, Real.exp (-δ₀ * w) :=
                Finset.sum_le_sum fun k hk => Real.exp_le_exp.mpr (by nlinarith [hgap k hk, hw0])
            _ = ((m : ℝ) - 1) * Real.exp (-δ₀ * w) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        exact h1.trans (add_le_add ht1 ht2)
      unfold indPopCE
      calc (1 / (m : ℝ)) * ∑ u : Fin m, indLossAt m d α β w u
          ≤ (1 / (m : ℝ)) * ∑ _u : Fin m, upper t :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hpt u) (by positivity)
        _ = upper t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_r.ne']
  exact ⟨hman, hw_div, htop1, hloss_zero⟩

/-! ## Section 5: Concrete `T = 3, d = 3` and `T = 4, d = 4` Separation Witness -/

/-- Concrete separation witness comparing any 1-layer position-free attention head against the
full-matrix 2-layer causal induction head trained from exact zero `(0, 0, 0)` with fixed `η = 1`:
- **`T = 3, d = 3` (`m = 2`)**: 1-layer MSE `≥ 1/2`, CE `≥ log 2`, Top-1 `≤ 1/2`;
  2-layer full-matrix GD gives `w₁ = 1/6`, `α₃, β₃, w₃ > 0`, **100%** Top-1 for all `t ≥ 2`,
  and `fullIndPopCE → 0 < log 2`!
- **`T = 4, d = 4` (`m = 3`)**: 1-layer MSE `≥ 2/3`, CE `≥ log 3`, Top-1 `≤ 1/3`;
  2-layer full-matrix GD achieves **100%** Top-1 for all `t ≥ 2` and `fullIndPopCE → 0 < log 3`! -/
theorem m38_induction_head_witness :
    -- (1) T = 3, d = 3: 1-layer barrier vs 2-layer full-matrix GD from (0, 0, 0) at η = 1
    (∀ (y : Fin 2 ↪ Fin 3) (f : Fin 3 → ℝ) (p : Fin 3 → ℝ) (pred : Fin 3),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (1 / 2 : ℝ) ≤ (1 / 2) * ∑ t : Fin 2, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 2 ≤ (1 / 2) * ∑ t : Fin 2, (-Real.log (p (y t))) ∧
      (1 / 2 : ℝ) * (∑ t : Fin 2, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 2) ∧
    (let traj := fullIndGD 2 3 (fun _ => 1)
     let red := indGD 2 3 (fun _ => 1)
     (red 1).2.2 = 1 / 6 ∧
     0 < (red 3).1 ∧ 0 < (red 3).2.1 ∧ 0 < (red 3).2.2 ∧
     (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin 3 ↪ Fin 3) (u : Fin 2) (i : Fin 3), i ≠ x u.succ →
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
     Filter.Tendsto (fun t => fullIndPopCE 2 3 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0)) ∧
    -- (2) T = 4, d = 4: sharper 1-layer barrier (2/3, log 3, 1/3) vs 2-layer global conv
    (∀ (y : Fin 3 ↪ Fin 4) (f : Fin 4 → ℝ) (p : Fin 4 → ℝ) (pred : Fin 4),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (2 / 3 : ℝ) ≤ (1 / 3) * ∑ t : Fin 3, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 3 ≤ (1 / 3) * ∑ t : Fin 3, (-Real.log (p (y t))) ∧
      (1 / 3 : ℝ) * (∑ t : Fin 3, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 3) ∧
    (let traj := fullIndGD 3 4 (fun _ => 1)
     Filter.Tendsto (fun t => fullIndPopCE 3 4 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0)) := by
  have hsum1 : Filter.Tendsto (fun t => ∑ _s ∈ Finset.range t, (1 : ℝ)) Filter.atTop Filter.atTop := by
    simpa [Finset.sum_const, nsmul_eq_mul] using tendsto_natCast_atTop_atTop (R := ℝ)
  rcases indGD_three_stage_emergence (m := 2) (d := 3) (by norm_num) (by norm_num) (fun _ => one_pos) with
    ⟨_, _, hw1eq, hw1p, _, hβ2p, hw2gt, hα3p, hβ3gt, hw3gt⟩
  have hg23 := twoLayer_induction_global_convergence (m := 2) (d := 3) (by norm_num) (by norm_num)
    (fun _ => one_pos) hsum1
  have hg34 := twoLayer_induction_global_convergence (m := 3) (d := 4) (by norm_num) (by norm_num)
    (fun _ => one_pos) hsum1
  refine ⟨?_, ?_, ?_, hg34.2.2.2⟩
  · intro y f p pred hp hps
    refine ⟨?_, ?_, oneLayer_permEquiv_top1_upper (by norm_num) y pred⟩
    · have := oneLayer_permEquiv_mse_lower (by norm_num : 0 < 2) y f
      norm_num at this ⊢; exact this
    · simpa using oneLayer_permEquiv_ce_lower (by norm_num : 0 < 2) y p hp hps
  · refine ⟨by norm_num at hw1eq ⊢; exact hw1eq,
      hα3p, lt_trans hβ2p hβ3gt, lt_trans (lt_trans hw1p hw2gt) hw3gt,
      hg23.2.2.1, hg23.2.2.2⟩
  · intro y f p pred hp hps
    refine ⟨?_, ?_, oneLayer_permEquiv_top1_upper (by norm_num) y pred⟩
    · have := oneLayer_permEquiv_mse_lower (by norm_num : 0 < 3) y f
      norm_num at this ⊢; exact this
    · simpa using oneLayer_permEquiv_ce_lower (by norm_num : 0 < 3) y p hp hps

end TheoryLab.NNSubRiemannian.M38InductionHead
