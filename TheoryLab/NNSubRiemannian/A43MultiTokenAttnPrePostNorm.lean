import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A41TrainedTanhPrePostNormGD

/-!
# A43 (`A-3` | `A39 × A41`):
# Multi-Token Self-Attention Transformer Pre-Norm vs. Post-Norm `RMSNorm_ε` Conditioning & PL Theory

Advances `FRAMEWORK.md` **`A-3`** (*"open: multi-token self-attention Transformer Pre/Post-Norm
trajectories"*), directly reusing `A39` (`rmsNormEps_norm_sq_eq`, `rmsNormEpsDerivCLM`,
`rmsNormEpsDerivCLM_opNorm_le`), `A41` (`Euc`, `matCLM`, `matCLM_opNorm_le_frobNorm`, `outerVec`,
`frobNorm_outerVec`, `inner_matCLM_eq_frobInner`, `tanhVec`, `tanhVecDeriv`, `hasDerivAt_tanh'`,
`sech_sq_eq_one_sub_tanh_sq`, `tanh_bounds_four_fifths_six_fifths`, `norm_rmsNormEps_sub_le_two`),
and `M31` (`frobNorm_sq_eq_sum`, `frobNorm_nonneg`):

1. **Sharp `T`-Independent Softmax `ℓ₁` Lipschitz Lemma (`smProb_simplex`, `smProb_l1_sub_le_sharp`, `smProb_l1_sub_le`)**:
   - **Optimal uniform constant `1`** (`smProb_l1_sub_le_sharp`): `∑_j |softmax(s')_j - softmax(s)_j| ≤ max_j |s'_j - s_j|` for ALL `T ≥ 1` (attained infinitesimally at `p = (1/2, 1/2), v = (1, -1)`); `smProb_l1_sub_le` retains the `2 M` interface for downstream compatibility.
2. **Tokenwise `tokMax` / `tokL1` / `tokNormSq` Norms & `T`-Independent Self-Attention Bounds**:
   - `attnOut_tokMax_le`, `attnAvg_tokMax_lip`, `attnOut_tokMax_lip`, `attnOut_param_lipschitz`:
     100% independent of context length `T`!
3. **Post-Norm `RMSNorm_ε` Multi-Token Self-Attention Exponential Contraction**:
   - `postNorm_attn_jacobian_exp_vanishing`: exact `T`-independent Jacobian bound
     `tokMax (J_{ℓ→L}^{post} v) ≤ ((1 + α L_F) / √(b_s² + ε))^{L - ℓ} tokMax v`.
   - `postNorm_attn_tanh_saturated_contraction`: on `‖W ℓ - 20 • I₂‖_F ≤ 1/2` (`d = 2, ε = 1/4,
     α = 1`, uniform multi-token attention), every layer preserves `[4/5, 6/5]²` and contracts
     strictly with **`q ≤ 19/20 < 1`** for **ALL `T ≥ 1` and ALL `L ≥ 1`**!
4. **Pre-Norm `RMSNorm_ε` (`α = 1/L`) Multi-Token Self-Attention Conditioning & PL Inequality**:
   - `symSoftmax_gram_lower`: for `T ≤ d` orthogonal tokens `X_{0,i} = √d e_i` and `B = β I_d`,
     attention matrix `P₀` obeys `‖P₀ v‖₂² ≥ ((e^s - 1)/(e^s + T - 1))² ‖v‖₂²` (`σ_min(P₀) > 0`).
   - `preNorm_attn_ball_conditioning`: for ALL `T, d, L ≥ 1`, `ε > 0`, `‖W ℓ‖_F ≤ R_W`, `‖B ℓ‖_F ≤ M_B`:
     `L`- & `T`-independent token-norm bounds `[(1 - R_W) √d, tokMax X₀ + R_W √d]` and two-sided
     multi-layer Lipschitz conditioning `[1 - γ₂, e^{γ₂}]` (via `A41.norm_rmsNormEps_sub_le_two`).
   - `preNorm_attn_orth_proxy_grad_lower`: for `T ≤ d` orthogonal tokens `orthTokens hTd`, `B_ℓ = β I_d`,
     and `‖W_ℓ‖_F ≤ R_W` small enough that perturbation `δ_attn < s₀ (a - b) / √T`, proves a lower bound
     on the **residual-feature gradient proxy** `G_ℓ = (1/L) ∑_i outerVec (r_i) (attnAvg_ℓ i)`:
     `∑_ℓ ‖G_ℓ‖_F² ≥ (2 μ₀ / L) L(W)`. *(Honest scope — Post-R2 Audit: `G_ℓ` omits the downstream
     residual Jacobian `J_{ℓ+1:L}*`, as proved in `proxy_grad_ne_true_grad_1d_counterexample`; true
     backpropagated PL + finite-step training is tracked in `CONJECTURES.md` as `A-ATTN-TRUE-PL`.)*
5. **Concrete `T = 2, d = 2, ε = 1/4, β = 1` Separation Witness (`a43_multitoken_attn_pre_post_witness`)**.
-/

open scoped BigOperators Matrix
open Real
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A39PrePostNorm
open TheoryLab.NNSubRiemannian.A41TrainedPrePost

namespace TheoryLab.NNSubRiemannian.A43AttnPrePost

/-! ### 1. Sharp `T`-Independent Softmax `ℓ₁` Lipschitz Lemma -/

/-- Softmax probability distribution on `Fin T`. -/
noncomputable def smProb {T : ℕ} (s : Fin T → ℝ) (j : Fin T) : ℝ :=
  Real.exp (s j) / ∑ r : Fin T, Real.exp (s r)

lemma smProb_pos {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) (j : Fin T) : 0 < smProb s j :=
  div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩)

lemma smProb_sum_one {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) :
    ∑ j : Fin T, smProb s j = 1 := by
  unfold smProb; rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩).ne'

/-- Exact directional derivative of `smProb (s + t v) j`. -/
lemma hasDerivAt_smProb_line {T : ℕ} (hT : 0 < T) (s v : Fin T → ℝ) (j : Fin T) (t : ℝ) :
    let st : Fin T → ℝ := fun r => s r + t * v r
    HasDerivAt (fun τ => smProb (fun r => s r + τ * v r) j)
      (smProb st j * (v j - ∑ r : Fin T, smProb st r * v r)) t := by
  intro st
  have hZpos : 0 < ∑ r : Fin T, Real.exp (st r) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hlin : ∀ r : Fin T, HasDerivAt (fun τ => s r + τ * v r) (v r) t := fun r =>
    (((hasDerivAt_id t).mul_const (v r)).const_add (s r)).congr_deriv (by ring)
  have hexp : ∀ r : Fin T, HasDerivAt (fun τ => Real.exp (s r + τ * v r))
      (Real.exp (st r) * v r) t := fun r => (hlin r).exp
  have hZ : HasDerivAt (fun τ => ∑ r : Fin T, Real.exp (s r + τ * v r))
      (∑ r : Fin T, Real.exp (st r) * v r) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun r _ => hexp r
  refine ((hexp j).div hZ hZpos.ne').congr_deriv ?_
  unfold smProb
  set Z : ℝ := ∑ r : Fin T, Real.exp (st r)
  have hZne : Z ≠ 0 := hZpos.ne'
  have hsum : ∑ r : Fin T, Real.exp (st r) / Z * v r =
      (∑ r : Fin T, Real.exp (st r) * v r) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsum]
  dsimp only [st]
  field_simp [hZne]

/-- **A43 Lemma 1a (TRUE Sharp Constant-1 `T`-Independent Softmax `ℓ₁` Lipschitz Bound)**:
For ALL `T ≥ 1` and ALL `s, s' : Fin T → ℝ`, `∑_j |softmax(s')_j - softmax(s)_j| ≤ M`
whenever `∀ j, |s'_j - s_j| ≤ M` (via Cauchy–Schwarz `𝔼_p|v - 𝔼_p v| ≤ √Var_p(v) ≤ ‖v‖_∞`,
attained infinitesimally at `p = (1/2, 1/2)` and `v = (1, -1)`!). -/
theorem smProb_l1_sub_le_sharp {T : ℕ} (hT : 0 < T) (s s' : Fin T → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ j : Fin T, |s' j - s j| ≤ M) :
    ∑ j : Fin T, |smProb s' j - smProb s j| ≤ M := by
  let v : Fin T → ℝ := fun j => s' j - s j
  let c : Fin T → ℝ := fun j => if smProb s j ≤ smProb s' j then 1 else -1
  let g : ℝ → ℝ := fun t => ∑ j : Fin T, c j * smProb (fun r => s r + t * v r) j
  let g' : ℝ → ℝ := fun t =>
    let st : Fin T → ℝ := fun r => s r + t * v r
    ∑ j : Fin T, c j * (smProb st j * (v j - ∑ r : Fin T, smProb st r * v r))
  have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_smProb_line hT s v j t).const_mul (c j)
  have hg'_le : ∀ t : ℝ, |g' t| ≤ M := fun t => by
    let st : Fin T → ℝ := fun r => s r + t * v r
    let μ := ∑ r : Fin T, smProb st r * v r
    have htri : |g' t| ≤ ∑ j : Fin T, smProb st j * |v j - μ| := by
      calc |g' t|
          ≤ ∑ j : Fin T, |c j * (smProb st j * (v j - μ))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin T, smProb st j * |v j - μ| :=
            Finset.sum_congr rfl fun j _ => by
              have hc : |c j| = 1 := by dsimp only [c]; split_ifs <;> norm_num
              rw [abs_mul, hc, one_mul, abs_mul, abs_of_pos (smProb_pos hT st j)]
    have hcs : (∑ j : Fin T, smProb st j * |v j - μ|) ^ 2 ≤
        (∑ j : Fin T, smProb st j) * ∑ j : Fin T, smProb st j * (v j - μ) ^ 2 := by
      let u1 : Fin T → ℝ := fun j => Real.sqrt (smProb st j)
      let u2 : Fin T → ℝ := fun j => Real.sqrt (smProb st j) * |v j - μ|
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u1 u2
      have hL : ∑ j : Fin T, u1 j * u2 j = ∑ j : Fin T, smProb st j * |v j - μ| :=
        Finset.sum_congr rfl fun j _ => by
          dsimp only [u1, u2]
          rw [← mul_assoc, Real.mul_self_sqrt (smProb_pos hT st j).le]
      have hR1 : ∑ j : Fin T, u1 j ^ 2 = ∑ j : Fin T, smProb st j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (smProb_pos hT st j).le
      have hR2 : ∑ j : Fin T, u2 j ^ 2 = ∑ j : Fin T, smProb st j * (v j - μ) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          dsimp only [u2]; rw [mul_pow, Real.sq_sqrt (smProb_pos hT st j).le, sq_abs]
      rwa [hL, hR1, hR2] at h
    have hvar : ∑ j : Fin T, smProb st j * (v j - μ) ^ 2 ≤ M ^ 2 := by
      have hexp : ∑ j : Fin T, smProb st j * (v j - μ) ^ 2 =
          (∑ j : Fin T, smProb st j * v j ^ 2) - μ ^ 2 := by
        have h1 : ∑ j : Fin T, smProb st j * (v j - μ) ^ 2 =
            ∑ j : Fin T, (smProb st j * v j ^ 2 - 2 * μ * (smProb st j * v j) + μ ^ 2 * smProb st j) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          smProb_sum_one hT st]
        change (∑ j : Fin T, smProb st j * v j ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
        ring
      have hv2 : ∑ j : Fin T, smProb st j * v j ^ 2 ≤ M ^ 2 := by
        calc ∑ j : Fin T, smProb st j * v j ^ 2
            ≤ ∑ j : Fin T, smProb st j * M ^ 2 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff j) 2)
                (smProb_pos hT st j).le
          _ = M ^ 2 := by rw [← Finset.sum_mul, smProb_sum_one hT st, one_mul]
      linarith [sq_nonneg μ]
    rw [smProb_sum_one hT st, one_mul] at hcs
    have hsq_le : (∑ j : Fin T, smProb st j * |v j - μ|) ^ 2 ≤ M ^ 2 := hcs.trans hvar
    have hnn : 0 ≤ ∑ j : Fin T, smProb st j * |v j - μ| :=
      Finset.sum_nonneg fun j _ => mul_nonneg (smProb_pos hT st j).le (abs_nonneg _)
    have hle : ∑ j : Fin T, smProb st j * |v j - μ| ≤ M := by nlinarith
    exact htri.trans hle
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.Icc (0 : ℝ) 1) (C := M)
    (fun t _ => (hg_d t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using hg'_le t)
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg10 : g 1 - g 0 = ∑ j : Fin T, |smProb s' j - smProb s j| := by
    dsimp only [g, v]
    have h1 : (fun r => s r + (1 : ℝ) * (s' r - s r)) = s' := by ext r; ring
    have h0 : (fun r => s r + (0 : ℝ) * (s' r - s r)) = s := by ext r; ring
    rw [h1, h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
  rw [hg10, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    Real.norm_eq_abs] at hmvt
  simpa using hmvt

/-- **A43 Lemma 1b (`T`-Independent Softmax `ℓ₁` Lipschitz Bound, `2 M` interface)**:
Immediate corollary of `smProb_l1_sub_le_sharp` (kept for downstream constant compatibility). -/
theorem smProb_l1_sub_le {T : ℕ} (hT : 0 < T) (s s' : Fin T → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ j : Fin T, |s' j - s j| ≤ M) :
    ∑ j : Fin T, |smProb s' j - smProb s j| ≤ 2 * M :=
  (smProb_l1_sub_le_sharp hT s s' hM hdiff).trans (by linarith)

/-! ### 2. Token Sequence Norms & `T`-Independent Self-Attention Bounds -/

/-- Tokenwise max-Euclidean norm `max_i ‖X_i‖₂` (`T > 0`). -/
noncomputable def tokMax {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun i => ‖X i‖)

lemma norm_le_tokMax {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) (i : Fin T) :
    ‖X i‖ ≤ tokMax hT X :=
  Finset.le_sup' (fun j => ‖X j‖) (Finset.mem_univ i)

lemma tokMax_nonneg {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) : 0 ≤ tokMax hT X :=
  le_trans (norm_nonneg (X ⟨0, hT⟩)) (norm_le_tokMax hT X ⟨0, hT⟩)

lemma tokMax_le_iff {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) {c : ℝ} :
    tokMax hT X ≤ c ↔ ∀ i : Fin T, ‖X i‖ ≤ c := by
  unfold tokMax; simp [Finset.sup'_le_iff]

/-- Sequence squared Frobenius norm `∑_i ‖X_i‖₂²`. -/
noncomputable def tokNormSq {T d : ℕ} (X : Fin T → Euc d) : ℝ :=
  ∑ i : Fin T, ‖X i‖ ^ 2

/-- Tokenwise `ℓ₁` Euclidean norm `∑_i ‖X_i‖₂`. -/
noncomputable def tokL1 {T d : ℕ} (X : Fin T → Euc d) : ℝ :=
  ∑ i : Fin T, ‖X i‖

lemma tokL1_le_sqrt_T_mul {T d : ℕ} (X : Fin T → Euc d) :
    tokL1 X ≤ Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq X) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
    (fun _ => (1 : ℝ)) (fun i => ‖X i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsr := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg T)] at hsr
  exact hsr

/-- Multi-token bilinear softmax self-attention logits `⟨Z_i, B Z_j⟩`. -/
noncomputable def attnLogits {T d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (i j : Fin T) : ℝ :=
  inner ℝ (Z i) (matCLM B (Z j))

/-- Multi-token softmax attention probability `p_i(j) = softmax_j(⟨Z_i, B Z_j⟩)`. -/
noncomputable def attnProb {T d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (i j : Fin T) : ℝ :=
  smProb (attnLogits B Z i) j

/-- Multi-token attended representation `Z̄_i = ∑_j p_i(j) Z_j`. -/
noncomputable def attnAvg {T d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (i : Fin T) : Euc d :=
  ∑ j : Fin T, attnProb B Z i j • Z j

/-- Multi-token self-attention output `Attn(B, W; Z)_i = W (∑_j p_i(j) Z_j)`. -/
noncomputable def attnOut {T d : ℕ} (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (i : Fin T) : Euc d :=
  matCLM W (attnAvg B Z i)

lemma norm_attnAvg_le {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (i : Fin T) :
    ‖attnAvg B Z i‖ ≤ tokMax hT Z := by
  calc ‖∑ j : Fin T, attnProb B Z i j • Z j‖
      ≤ ∑ j : Fin T, ‖attnProb B Z i j • Z j‖ := norm_sum_le _ _
    _ = ∑ j : Fin T, attnProb B Z i j * ‖Z j‖ :=
        Finset.sum_congr rfl fun j _ => by
          dsimp only [attnProb]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (smProb_pos hT _ _)]
    _ ≤ ∑ j : Fin T, attnProb B Z i j * tokMax hT Z :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (norm_le_tokMax hT Z j) (smProb_pos hT _ _).le
    _ = tokMax hT Z := by
        dsimp only [attnProb]
        rw [← Finset.sum_mul, smProb_sum_one hT _, one_mul]

/-- **A43 Lemma 2a (`T`-Independent Self-Attention Norm Bound)**. -/
theorem attnOut_tokMax_le {T d : ℕ} (hT : 0 < T) (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) :
    tokMax hT (attnOut B W Z) ≤ frobNorm W * tokMax hT Z := by
  rw [tokMax_le_iff]; intro i
  calc ‖matCLM W (attnAvg B Z i)‖
      ≤ ‖matCLM W‖ * ‖attnAvg B Z i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ frobNorm W * tokMax hT Z :=
        mul_le_mul (matCLM_opNorm_le_frobNorm W) (norm_attnAvg_le hT B Z i)
          (norm_nonneg _) (M31.frobNorm_nonneg W)

/-- **A43 Lemma 2b (`T`-Independent Attended-Representation Lipschitz Bound)**. -/
theorem attnAvg_tokMax_lip {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z Z' : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z)
    (hZ : tokMax hT Z ≤ R_Z) (hZ' : tokMax hT Z' ≤ R_Z) :
    ∀ i : Fin T,
      ‖attnAvg B Z' i - attnAvg B Z i‖ ≤
        (1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j) := by
  intro i
  set δ := tokMax hT (fun j => Z' j - Z j)
  have hδ_nn : 0 ≤ δ := tokMax_nonneg hT _
  have hlog : ∀ j : Fin T,
      |attnLogits B Z' i j - attnLogits B Z i j| ≤ 2 * R_Z * frobNorm B * δ := fun j => by
    unfold attnLogits
    have hsp : inner ℝ (Z' i) (matCLM B (Z' j)) - inner ℝ (Z i) (matCLM B (Z j)) =
        inner ℝ (Z' i - Z i) (matCLM B (Z' j)) + inner ℝ (Z i) (matCLM B (Z' j - Z j)) := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [hsp]
    have h1 : |inner ℝ (Z' i - Z i) (matCLM B (Z' j))| ≤ R_Z * frobNorm B * δ := by
      calc |inner ℝ (Z' i - Z i) (matCLM B (Z' j))|
          ≤ ‖Z' i - Z i‖ * ‖matCLM B (Z' j)‖ := abs_real_inner_le_norm _ _
        _ ≤ δ * (frobNorm B * R_Z) :=
            mul_le_mul (norm_le_tokMax hT (fun r => Z' r - Z r) i)
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (matCLM_opNorm_le_frobNorm B)
                  ((norm_le_tokMax hT Z' j).trans hZ') (norm_nonneg _) (M31.frobNorm_nonneg B)))
              (norm_nonneg _) hδ_nn
        _ = R_Z * frobNorm B * δ := by ring
    have h2 : |inner ℝ (Z i) (matCLM B (Z' j - Z j))| ≤ R_Z * frobNorm B * δ := by
      calc |inner ℝ (Z i) (matCLM B (Z' j - Z j))|
          ≤ ‖Z i‖ * ‖matCLM B (Z' j - Z j)‖ := abs_real_inner_le_norm _ _
        _ ≤ R_Z * (frobNorm B * δ) :=
            mul_le_mul ((norm_le_tokMax hT Z i).trans hZ)
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (matCLM_opNorm_le_frobNorm B)
                  (norm_le_tokMax hT (fun r => Z' r - Z r) j) (norm_nonneg _) (M31.frobNorm_nonneg B)))
              (norm_nonneg _) hRZ
        _ = R_Z * frobNorm B * δ := by ring
    linarith [abs_add_le (inner ℝ (Z' i - Z i) (matCLM B (Z' j)))
      (inner ℝ (Z i) (matCLM B (Z' j - Z j)))]
  have hprob : ∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j| ≤
      4 * R_Z * frobNorm B * δ := by
    dsimp only [attnProb]
    have h := smProb_l1_sub_le hT (attnLogits B Z i) (attnLogits B Z' i)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRZ) (M31.frobNorm_nonneg B)) hδ_nn) hlog
    exact h.trans_eq (by ring)
  have hsplit : attnAvg B Z' i - attnAvg B Z i =
      (∑ j : Fin T, attnProb B Z' i j • (Z' j - Z j)) +
      (∑ j : Fin T, (attnProb B Z' i j - attnProb B Z i j) • Z j) := by
    unfold attnAvg
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hA : ‖∑ j : Fin T, attnProb B Z' i j • (Z' j - Z j)‖ ≤ δ := by
    calc ‖∑ j : Fin T, attnProb B Z' i j • (Z' j - Z j)‖
        ≤ ∑ j : Fin T, attnProb B Z' i j * ‖Z' j - Z j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            dsimp only [attnProb]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (smProb_pos hT _ _)])
      _ ≤ ∑ j : Fin T, attnProb B Z' i j * δ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (norm_le_tokMax hT (fun r => Z' r - Z r) j)
              (smProb_pos hT _ _).le
      _ = δ := by
          dsimp only [attnProb]
          rw [← Finset.sum_mul, smProb_sum_one hT _, one_mul]
  have hB : ‖∑ j : Fin T, (attnProb B Z' i j - attnProb B Z i j) • Z j‖ ≤
      4 * R_Z ^ 2 * frobNorm B * δ := by
    calc ‖∑ j : Fin T, (attnProb B Z' i j - attnProb B Z i j) • Z j‖
        ≤ ∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j| * ‖Z j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j| * R_Z :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ((norm_le_tokMax hT Z j).trans hZ) (abs_nonneg _)
      _ = (∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j|) * R_Z := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * R_Z * frobNorm B * δ) * R_Z := mul_le_mul_of_nonneg_right hprob hRZ
      _ = 4 * R_Z ^ 2 * frobNorm B * δ := by ring
  linarith [norm_add_le (∑ j : Fin T, attnProb B Z' i j • (Z' j - Z j))
    (∑ j : Fin T, (attnProb B Z' i j - attnProb B Z i j) • Z j)]

/-- **A43 Lemma 2c (`T`-Independent Self-Attention State Lipschitz Bound)**. -/
theorem attnOut_tokMax_lip {T d : ℕ} (hT : 0 < T) (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z Z' : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z)
    (hZ : tokMax hT Z ≤ R_Z) (hZ' : tokMax hT Z' ≤ R_Z) :
    tokMax hT (fun i => attnOut B W Z' i - attnOut B W Z i) ≤
      frobNorm W * (1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j) := by
  rw [tokMax_le_iff]; intro i
  unfold attnOut; rw [← map_sub]
  calc ‖matCLM W (attnAvg B Z' i - attnAvg B Z i)‖
      ≤ frobNorm W * ‖attnAvg B Z' i - attnAvg B Z i‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (matCLM_opNorm_le_frobNorm W) (norm_nonneg _))
    _ ≤ frobNorm W * ((1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j)) :=
        mul_le_mul_of_nonneg_left (attnAvg_tokMax_lip hT B Z Z' hRZ hZ hZ' i) (M31.frobNorm_nonneg W)
    _ = frobNorm W * (1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j) := by ring

/-- **A43 Lemma 2d (`T`-Independent Parameter Lipschitzness in `W` and `B`)**. -/
theorem attnOut_param_lipschitz {T d : ℕ} (hT : 0 < T) (B B' W W' : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z) (hZ : tokMax hT Z ≤ R_Z) :
    tokMax hT (fun i => attnOut B W' Z i - attnOut B W Z i) ≤ frobNorm (W' - W) * R_Z ∧
    tokMax hT (fun i => attnOut B' W Z i - attnOut B W Z i) ≤
      2 * R_Z ^ 3 * frobNorm W * frobNorm (B' - B) := by
  refine ⟨?_, ?_⟩
  · rw [tokMax_le_iff]; intro i
    unfold attnOut; rw [← ContinuousLinearMap.sub_apply, ← matCLM_sub]
    calc ‖matCLM (W' - W) (attnAvg B Z i)‖
        ≤ frobNorm (W' - W) * ‖attnAvg B Z i‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (matCLM_opNorm_le_frobNorm _) (norm_nonneg _))
      _ ≤ frobNorm (W' - W) * R_Z :=
          mul_le_mul_of_nonneg_left ((norm_attnAvg_le hT B Z i).trans hZ) (M31.frobNorm_nonneg _)
  · rw [tokMax_le_iff]; intro i
    unfold attnOut; rw [← map_sub]
    have hlog : ∀ j : Fin T,
        |attnLogits B' Z i j - attnLogits B Z i j| ≤ R_Z ^ 2 * frobNorm (B' - B) := fun j => by
      unfold attnLogits; rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply, ← matCLM_sub]
      calc |inner ℝ (Z i) (matCLM (B' - B) (Z j))|
          ≤ ‖Z i‖ * (frobNorm (B' - B) * ‖Z j‖) :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (matCLM_opNorm_le_frobNorm _) (norm_nonneg _)))
              (norm_nonneg _))
        _ ≤ R_Z * (frobNorm (B' - B) * R_Z) :=
            mul_le_mul ((norm_le_tokMax hT Z i).trans hZ)
              (mul_le_mul_of_nonneg_left ((norm_le_tokMax hT Z j).trans hZ) (M31.frobNorm_nonneg _))
              (mul_nonneg (M31.frobNorm_nonneg _) (norm_nonneg _)) hRZ
        _ = R_Z ^ 2 * frobNorm (B' - B) := by ring
    have hprob := smProb_l1_sub_le hT (attnLogits B Z i) (attnLogits B' Z i)
      (mul_nonneg (sq_nonneg R_Z) (M31.frobNorm_nonneg _)) hlog
    have havg : ‖attnAvg B' Z i - attnAvg B Z i‖ ≤ 2 * R_Z ^ 3 * frobNorm (B' - B) := by
      unfold attnAvg; rw [← Finset.sum_sub_distrib]
      calc ‖∑ j : Fin T, (attnProb B' Z i j • Z j - attnProb B Z i j • Z j)‖
          ≤ ∑ j : Fin T, |attnProb B' Z i j - attnProb B Z i j| * ‖Z j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [← sub_smul, norm_smul, Real.norm_eq_abs])
        _ ≤ (∑ j : Fin T, |attnProb B' Z i j - attnProb B Z i j|) * R_Z := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ((norm_le_tokMax hT Z j).trans hZ) (abs_nonneg _)
        _ ≤ (2 * (R_Z ^ 2 * frobNorm (B' - B))) * R_Z := mul_le_mul_of_nonneg_right hprob hRZ
        _ = 2 * R_Z ^ 3 * frobNorm (B' - B) := by ring
    calc ‖matCLM W (attnAvg B' Z i - attnAvg B Z i)‖
        ≤ frobNorm W * ‖attnAvg B' Z i - attnAvg B Z i‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (matCLM_opNorm_le_frobNorm W) (norm_nonneg _))
      _ ≤ frobNorm W * (2 * R_Z ^ 3 * frobNorm (B' - B)) :=
          mul_le_mul_of_nonneg_left havg (M31.frobNorm_nonneg W)
      _ = 2 * R_Z ^ 3 * frobNorm W * frobNorm (B' - B) := by ring

/-! ### 3. Tokenwise `RMSNorm_ε` & Post-Norm Multi-Token Self-Attention Contraction -/

/-- Tokenwise `RMSNorm_ε` applied to a `T`-token sequence. -/
noncomputable def rnSeq {T d : ℕ} (ε : ℝ) (X : Fin T → Euc d) (i : Fin T) : Euc d :=
  rmsNormEps ε (X i)

lemma tokMax_rnSeq_le {T d : ℕ} (hT : 0 < T) {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (X : Fin T → Euc d) :
    tokMax hT (rnSeq ε X) ≤ Real.sqrt (d : ℝ) := by
  rw [tokMax_le_iff]; intro i
  have h := (rmsNormEps_norm_sq_eq hd hε (X i)).2
  have hsr := Real.sqrt_le_sqrt h.le
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsr

/-- **A43 Theorem 1 (Post-Norm `RMSNorm_ε` Multi-Token `T`-Independent Exponential Contraction)**:
For ANY sequence length `T ≥ 1`, ANY `d ≥ 1`, ANY depth `L ≥ 1`, and ANY differentiable
multi-token block maps with `tokMax` Jacobian bound `L_F` and pre-norm signal lower bound
`‖z_{k+1, i}‖² ≥ b_s² d`, the tokenwise sensitivity decays with rate
`q = (1 + α L_F) / √(b_s² + ε)` — **100% independent of `T` and `L`**! -/
theorem postNorm_attn_jacobian_exp_vanishing {T d L : ℕ} {ε α b_s L_F : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hb : 0 < b_s) (hLF : 0 ≤ L_F)
    (Z_pre : ℕ → Fin T → Euc d)
    (DF : ℕ → (Fin T → Euc d) → (Fin T → Euc d))
    (hnorm_lo : ∀ k < L, ∀ i : Fin T, b_s ^ 2 * (d : ℝ) ≤ ‖Z_pre (k + 1) i‖ ^ 2)
    (hDF_le : ∀ k < L, ∀ v : Fin T → Euc d, tokMax hT (DF k v) ≤ L_F * tokMax hT v) :
    let q : ℝ := (1 + α * L_F) / Real.sqrt (b_s ^ 2 + ε)
    ∀ (ℓ m : ℕ) (v : Fin T → Euc d), ℓ + m ≤ L →
      let recJ : ℕ → (Fin T → Euc d) :=
        Nat.rec v fun j vj =>
          fun i => rmsNormEpsDerivCLM ε (Z_pre (ℓ + j + 1) i) (vj i + α • DF (ℓ + j) vj i)
      tokMax hT (recJ m) ≤ q ^ m * tokMax hT v := by
  intro q ℓ m v hlm recJ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < Real.sqrt (b_s ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
  have hq_nn : 0 ≤ q := div_nonneg (by positivity) hden_pos.le
  induction m with
  | zero => simp [recJ]
  | succ j ih =>
    have hj_lt : ℓ + j < L := by omega
    have hstep : tokMax hT (recJ (j + 1)) ≤ q * tokMax hT (recJ j) := by
      rw [tokMax_le_iff]; intro i
      change ‖rmsNormEpsDerivCLM ε (Z_pre (ℓ + j + 1) i) (recJ j i + α • DF (ℓ + j) (recJ j) i)‖ ≤ _
      have hop : ‖rmsNormEpsDerivCLM ε (Z_pre (ℓ + j + 1) i)‖ ≤ (Real.sqrt (b_s ^ 2 + ε))⁻¹ := by
        have h1 := rmsNormEpsDerivCLM_opNorm_le hd hε (Z_pre (ℓ + j + 1) i)
        have hden_lo : (b_s ^ 2 + ε) * (d : ℝ) ≤ ‖Z_pre (ℓ + j + 1) i‖ ^ 2 + (d : ℝ) * ε := by
          linarith [hnorm_lo (ℓ + j) hj_lt i]
        have hsr_lo : Real.sqrt (b_s ^ 2 + ε) * Real.sqrt (d : ℝ) ≤
            Real.sqrt (‖Z_pre (ℓ + j + 1) i‖ ^ 2 + (d : ℝ) * ε) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hden_lo
        have h2 : Real.sqrt (d : ℝ) / Real.sqrt (‖Z_pre (ℓ + j + 1) i‖ ^ 2 + (d : ℝ) * ε) ≤
            (Real.sqrt (b_s ^ 2 + ε))⁻¹ := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          calc Real.sqrt (d : ℝ)
              = (Real.sqrt (b_s ^ 2 + ε))⁻¹ * (Real.sqrt (b_s ^ 2 + ε) * Real.sqrt (d : ℝ)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
            _ ≤ (Real.sqrt (b_s ^ 2 + ε))⁻¹ * Real.sqrt (‖Z_pre (ℓ + j + 1) i‖ ^ 2 + (d : ℝ) * ε) :=
                mul_le_mul_of_nonneg_left hsr_lo (by positivity)
        exact h1.trans h2
      have harg : ‖recJ j i + α • DF (ℓ + j) (recJ j) i‖ ≤ (1 + α * L_F) * tokMax hT (recJ j) := by
        calc ‖recJ j i + α • DF (ℓ + j) (recJ j) i‖
            ≤ ‖recJ j i‖ + α * ‖DF (ℓ + j) (recJ j) i‖ := by
              have h := norm_add_le (recJ j i) (α • DF (ℓ + j) (recJ j) i)
              rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα] at h
          _ ≤ tokMax hT (recJ j) + α * (L_F * tokMax hT (recJ j)) :=
              add_le_add (norm_le_tokMax hT _ i)
                (mul_le_mul_of_nonneg_left
                  ((norm_le_tokMax hT _ i).trans (hDF_le (ℓ + j) hj_lt (recJ j))) hα)
          _ = (1 + α * L_F) * tokMax hT (recJ j) := by ring
      calc ‖rmsNormEpsDerivCLM ε (Z_pre (ℓ + j + 1) i) (recJ j i + α • DF (ℓ + j) (recJ j) i)‖
          ≤ ‖rmsNormEpsDerivCLM ε (Z_pre (ℓ + j + 1) i)‖ * ‖recJ j i + α • DF (ℓ + j) (recJ j) i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Real.sqrt (b_s ^ 2 + ε))⁻¹ * ((1 + α * L_F) * tokMax hT (recJ j)) :=
            mul_le_mul hop harg (norm_nonneg _) (by positivity)
        _ = q * tokMax hT (recJ j) := by dsimp only [q]; ring
    calc tokMax hT (recJ (j + 1))
        ≤ q * tokMax hT (recJ j) := hstep
      _ ≤ q * (q ^ j * tokMax hT v) := mul_le_mul_of_nonneg_left (ih (by omega)) hq_nn
      _ = q ^ (j + 1) * tokMax hT v := by ring

private lemma matCLM_twenty_ball_opNorm_le (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : frobNorm (W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    ‖matCLM W‖ ≤ 205 / 10 := by
  let Δ := W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsp : matCLM W = (20 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) + matCLM Δ := by
    rw [show W = (20 : ℝ) • 1 + Δ by dsimp only [Δ]; abel, matCLM_add, matCLM_smul, matCLM_one]
  rw [hsp]
  have h1 : ‖(20 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 20 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    have hid : ‖ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  linarith [norm_add_le ((20 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) (matCLM Δ),
    (matCLM_opNorm_le_frobNorm Δ).trans hW]

/-- **A43 Theorem 2 (Post-Norm `tanh`-Value Multi-Token Attention Invariance & `q ≤ 19/20 < 1`)**:
On the large ball `‖W - 20 • I₂‖_F ≤ 1/2` (`d = 2, ε = 1/4, α = 1`, uniform attention across ANY
number of tokens `T ≥ 1`):
1. Every post-norm token stays strictly inside `[4/5, 6/5]²` (convexity of `[4/5, 6/5]²` + `tanh` saturation!);
2. Every pre-norm signal obeys `(133/10)² * 2 ≤ ‖post i‖² + 2 * (1/4)`;
3. Tokenwise attention Jacobian obeys `L_F ≤ 1158/100`, giving strict exponential contraction
   **`q = (1 + 1158/100) / √((133/10)² + 1/4) ≤ 19/20 < 1` for ALL `T ≥ 1` and ALL `L ≥ 1`**! -/
theorem postNorm_attn_tanh_saturated_contraction {T : ℕ} (hT : 0 < T)
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : frobNorm (W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2)
    (X : Fin T → Euc 2)
    (hX : ∀ i : Fin T, ∀ k : Fin 2, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) :
    let avg : Euc 2 := (T : ℝ)⁻¹ • ∑ j : Fin T, X j
    let post : Fin T → Euc 2 := fun i => X i + matCLM W (tanhVec avg)
    (∀ i : Fin T, ∀ k : Fin 2,
      (4 / 5 : ℝ) ≤ rmsNormEps (1 / 4) (post i) k ∧
      rmsNormEps (1 / 4) (post i) k ≤ 6 / 5) ∧
    (∀ i : Fin T, (133 / 10 : ℝ) ^ 2 * 2 ≤ ‖post i‖ ^ 2) ∧
    (∀ v : Fin T → Euc 2,
      tokMax hT (fun _ => matCLM W (tanhVecDeriv avg ((T : ℝ)⁻¹ • ∑ j : Fin T, v j))) ≤
        (1158 / 100 : ℝ) * tokMax hT v) ∧
    (1 + (1158 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 19 / 20 := by
  intro avg post
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have havg_bd : ∀ k : Fin 2, (4 / 5 : ℝ) ≤ avg k ∧ avg k ≤ 6 / 5 := fun k => by
    have heval : avg k = (T : ℝ)⁻¹ * ∑ j : Fin T, X j k := by
      simp [avg, PiLp.smul_apply, smul_eq_mul]
    rw [heval]
    constructor
    · rw [show (4 / 5 : ℝ) = (T : ℝ)⁻¹ * ∑ _j : Fin T, (4 / 5 : ℝ) by simp [hT_pos.ne']]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hX j k).1) (by positivity)
    · rw [show (6 / 5 : ℝ) = (T : ℝ)⁻¹ * ∑ _j : Fin T, (6 / 5 : ℝ) by simp [hT_pos.ne']]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hX j k).2) (by positivity)
  have htb := tanh_bounds_four_fifths_six_fifths
  have htanh_mono : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
      rw [(hasDerivAt_tanh' t).deriv]; positivity
  have htv_bd : ∀ k : Fin 2, (33 : ℝ) / 50 ≤ Real.tanh (avg k) ∧ Real.tanh (avg k) ≤ (17 : ℝ) / 20 :=
    fun k => ⟨htb.1.le.trans (htanh_mono (havg_bd k).1), (htanh_mono (havg_bd k).2).trans htb.2.le⟩
  have htv_norm : ‖tanhVec avg‖ ≤ Real.sqrt 2 * (17 / 20) := by
    have hsq : ‖tanhVec avg‖ ^ 2 ≤ (Real.sqrt 2 * (17 / 20)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
      simp only [tanhVec, WithLp.ofLp_toLp, Real.norm_eq_abs]
      have h0 := htv_bd 0; have h1 := htv_bd 1
      rw [abs_of_nonneg (by linarith [h0.1]), abs_of_nonneg (by linarith [h1.1])]
      nlinarith [h0.2, h1.2]
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
  let Δ := W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsq2_hi : Real.sqrt 2 ≤ 142 / 100 := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (142 / 100 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hΔ_bd : ∀ k : Fin 2, |matCLM Δ (tanhVec avg) k| ≤ 61 / 100 := fun k => by
    have h1 : ‖matCLM Δ (tanhVec avg) k‖ ≤ ‖matCLM Δ (tanhVec avg)‖ := by
      have hs : ‖matCLM Δ (tanhVec avg) k‖ ^ 2 ≤ ‖matCLM Δ (tanhVec avg)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖matCLM Δ (tanhVec avg) j‖) (Finset.mem_univ k)
      have hsr := Real.sqrt_le_sqrt hs
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsr
    have h2 := (ContinuousLinearMap.le_opNorm (matCLM Δ) (tanhVec avg)).trans
      (mul_le_mul (matCLM_opNorm_le_frobNorm Δ) htv_norm (norm_nonneg _) (M31.frobNorm_nonneg Δ))
    have h3 : frobNorm Δ * (Real.sqrt 2 * (17 / 20)) ≤ (1 / 2) * (Real.sqrt 2 * (17 / 20)) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    rw [Real.norm_eq_abs] at h1
    linarith [h1.trans (h2.trans h3), hsq2_hi]
  have hpost_bd : ∀ i : Fin T, ∀ k : Fin 2,
      (1339 : ℝ) / 100 ≤ post i k ∧ post i k ≤ (1881 : ℝ) / 100 := fun i k => by
    have hW_eq : W = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Δ := by dsimp only [Δ]; abel
    have hbl : matCLM W (tanhVec avg) k = 20 * Real.tanh (avg k) + matCLM Δ (tanhVec avg) k := by
      rw [hW_eq, matCLM_add, matCLM_smul, matCLM_one]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    have hpk : post i k = X i k + (20 * Real.tanh (avg k) + matCLM Δ (tanhVec avg) k) := by
      dsimp only [post]; rw [PiLp.add_apply, hbl]
    rw [hpk]
    have hd := abs_le.mp (hΔ_bd k)
    exact ⟨by linarith [(hX i k).1, (htv_bd k).1, hd.1],
      by linarith [(hX i k).2, (htv_bd k).2, hd.2]⟩
  have hpost_sq : ∀ i : Fin T, (133 / 10 : ℝ) ^ 2 * 2 ≤ ‖post i‖ ^ 2 := fun i => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 := (hpost_bd i 0).1; have h1 := (hpost_bd i 1).1
    nlinarith
  have hrms_inv : ∀ i : Fin T, ∀ k : Fin 2,
      (4 / 5 : ℝ) ≤ rmsNormEps (1 / 4) (post i) k ∧ rmsNormEps (1 / 4) (post i) k ≤ 6 / 5 := by
    intro i k
    have hs_pos : 0 < ‖post i‖ ^ 2 + 2 * (1 / 4 : ℝ) := by positivity
    have hval : rmsNormEps (1 / 4) (post i) k =
        Real.sqrt 2 / Real.sqrt (‖post i‖ ^ 2 + 2 * (1 / 4 : ℝ)) * post i k := by
      unfold rmsNormEps; rw [real_inner_self_eq_norm_sq]; simp [PiLp.smul_apply, smul_eq_mul]
    rw [hval]
    have hpk := hpost_bd i k
    have hpk_other := hpost_bd i
    have hother_sq : ‖post i‖ ^ 2 ≤ post i k ^ 2 + (1881 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; nlinarith [(hpk_other 1).1, (hpk_other 1).2]
      · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; nlinarith [(hpk_other 0).1, (hpk_other 0).2]
    have hother_lo : post i k ^ 2 + (1339 / 100 : ℝ) ^ 2 ≤ ‖post i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; nlinarith [(hpk_other 1).1]
      · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; nlinarith [(hpk_other 0).1]
    have hbound_aux : ∀ (P2 pk : ℝ),
        (1339 / 100 : ℝ) ≤ pk → pk ≤ 1881 / 100 →
        pk ^ 2 + (1339 / 100 : ℝ) ^ 2 ≤ P2 →
        P2 ≤ pk ^ 2 + (1881 / 100 : ℝ) ^ 2 →
        (4 / 5 : ℝ) ^ 2 * (P2 + 2 * (1 / 4 : ℝ)) ≤ 2 * pk ^ 2 ∧
        2 * pk ^ 2 ≤ (6 / 5 : ℝ) ^ 2 * (P2 + 2 * (1 / 4 : ℝ)) := fun P2 pk hlo hhi hPlo hPhi =>
      ⟨by nlinarith, by nlinarith⟩
    have ⟨hsq_lo, hsq_hi⟩ := hbound_aux (‖post i‖ ^ 2) (post i k) hpk.1 hpk.2 hother_lo hother_sq
    have hpk_nn : 0 ≤ Real.sqrt 2 * post i k :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith [hpk.1])
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)]
      have hsq : ((4 / 5 : ℝ) * Real.sqrt (‖post i‖ ^ 2 + 2 * (1 / 4 : ℝ))) ^ 2 ≤
          (Real.sqrt 2 * post i k) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt (by norm_num)]; exact hsq_lo
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)), Real.sqrt_sq hpk_nn] at hsr
      exact hsr
    · rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hs_pos)]
      have hsq : (Real.sqrt 2 * post i k) ^ 2 ≤
          ((6 / 5 : ℝ) * Real.sqrt (‖post i‖ ^ 2 + 2 * (1 / 4 : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt (by norm_num)]; exact hsq_hi
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hpk_nn, Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))] at hsr
      exact hsr
  have hW_op : ‖matCLM W‖ ≤ 205 / 10 := matCLM_twenty_ball_opNorm_le W hW
  have hDF_le : ∀ v : Fin T → Euc 2,
      tokMax hT (fun _ => matCLM W (tanhVecDeriv avg ((T : ℝ)⁻¹ • ∑ j : Fin T, v j))) ≤
        (1158 / 100 : ℝ) * tokMax hT v := by
    intro v
    have hsech : ∀ k : Fin 2, (Real.cosh (avg k) ^ 2)⁻¹ ≤ 5644 / 10000 := fun k => by
      rw [sech_sq_eq_one_sub_tanh_sq]
      nlinarith [(htv_bd k).1]
    have havg_v : ‖(T : ℝ)⁻¹ • ∑ j : Fin T, v j‖ ≤ tokMax hT v := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos)]
      calc (T : ℝ)⁻¹ * ‖∑ j : Fin T, v j‖
          ≤ (T : ℝ)⁻¹ * ∑ j : Fin T, ‖v j‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (T : ℝ)⁻¹ * ∑ _j : Fin T, tokMax hT v :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => norm_le_tokMax hT v j) (by positivity)
        _ = tokMax hT v := by simp [hT_pos.ne']
    rw [tokMax_le_iff]; intro _i
    set u := (T : ℝ)⁻¹ • ∑ j : Fin T, v j
    have htd : ‖tanhVecDeriv avg u‖ ≤ (5644 / 10000 : ℝ) * ‖u‖ := by
      have hsq : ‖tanhVecDeriv avg u‖ ^ 2 ≤ ((5644 / 10000 : ℝ) * ‖u‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [tanhVecDeriv_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (hsech k) 2) (sq_nonneg _)
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
    calc ‖matCLM W (tanhVecDeriv avg u)‖
        ≤ ‖matCLM W‖ * ‖tanhVecDeriv avg u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (205 / 10) * ((5644 / 10000) * tokMax hT v) :=
          mul_le_mul hW_op (htd.trans (mul_le_mul_of_nonneg_left havg_v (by norm_num)))
            (norm_nonneg _) (by norm_num)
      _ ≤ (1158 / 100) * tokMax hT v := by nlinarith [tokMax_nonneg hT v]
  have hq : (1 + (1158 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 19 / 20 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : ((1 + (1158 / 100 : ℝ)) / (19 / 20 : ℝ)) ^ 2 ≤ (133 / 10 : ℝ) ^ 2 + 1 / 4 := by
      norm_num
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num)] at hsr
    linarith
  exact ⟨hrms_inv, hpost_sq, hDF_le, hq⟩

/-! ### 4. Pre-Norm `RMSNorm_ε` Multi-Token Self-Attention Conditioning & PL Inequality -/

/-- Exact singular-value lower bound for symmetric doubly-stochastic softmax attention on
`T` orthogonal equal-norm tokens (`s = β d / (1 + ε) > 0`):
`σ_min(P₀) = (e^s - 1) / (e^s + T - 1) > 0`! -/
theorem symSoftmax_gram_lower {T : ℕ} (hT : 0 < T) {s : ℝ} (hs : 0 < s) (v : Fin T → ℝ) :
    let a : ℝ := Real.exp s / (Real.exp s + ((T : ℝ) - 1))
    let b : ℝ := 1 / (Real.exp s + ((T : ℝ) - 1))
    let Pv : Fin T → ℝ := fun i => a * v i + b * ∑ j : Fin T, (if j = i then 0 else v j)
    0 < a - b ∧
    (a - b) ^ 2 * (∑ i : Fin T, v i ^ 2) ≤ ∑ i : Fin T, Pv i ^ 2 := by
  intro a b Pv
  have hT1_nn : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hden_pos : 0 < Real.exp s + ((T : ℝ) - 1) := by linarith [Real.exp_pos s]
  have hab_pos : 0 < a - b := by
    dsimp only [a, b]; rw [← sub_div]
    exact div_pos (by linarith [Real.one_lt_exp_iff.mpr hs]) hden_pos
  have hb_pos : 0 < b := div_pos one_pos hden_pos
  refine ⟨hab_pos, ?_⟩
  have hPv_eq : ∀ i : Fin T, Pv i = (a - b) * v i + b * ∑ j : Fin T, v j := fun i => by
    dsimp only [Pv]
    have hsplit : ∑ j : Fin T, (if j = i then 0 else v j) = (∑ j : Fin T, v j) - v i := by
      have : (∑ j : Fin T, (if j = i then 0 else v j)) + v i = ∑ j : Fin T, v j := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j => v j) (Finset.mem_univ i)
        have h2 : ∑ j : Fin T, (if j = i then 0 else v j) =
            ∑ j ∈ Finset.univ.erase i, v j := by
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [h2, add_comm]; exact h1
      linarith
    rw [hsplit]; ring
  set S := ∑ j : Fin T, v j
  have hexp : ∑ i : Fin T, Pv i ^ 2 =
      (a - b) ^ 2 * (∑ i : Fin T, v i ^ 2) +
        (2 * (a - b) * b + (T : ℝ) * b ^ 2) * S ^ 2 := by
    calc ∑ i : Fin T, Pv i ^ 2
        = ∑ i : Fin T, ((a - b) ^ 2 * v i ^ 2 + 2 * (a - b) * b * S * v i + b ^ 2 * S ^ 2) :=
          Finset.sum_congr rfl fun i _ => by rw [hPv_eq i]; ring
      _ = (a - b) ^ 2 * (∑ i : Fin T, v i ^ 2) +
            2 * (a - b) * b * S * S + (T : ℝ) * (b ^ 2 * S ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by ring
  rw [hexp]
  have hnonneg : 0 ≤ (2 * (a - b) * b + (T : ℝ) * b ^ 2) * S ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg S)
  linarith

/-- Orthogonal equal-norm token initializer `X_{0,i} = √d • e_i` (`T ≤ d`). -/
noncomputable def orthTokens {T d : ℕ} (hTd : T ≤ d) (i : Fin T) : Euc d :=
  Real.sqrt (d : ℝ) • stdBasis ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩

lemma orthTokens_norm {T d : ℕ} (hTd : T ≤ d) (hd : 0 < d) (i : Fin T) :
    ‖orthTokens hTd i‖ = Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold orthTokens
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hd_pos)]
  have hsb : ‖stdBasis (d := d) ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩‖ = 1 := by
    have hsq : ‖stdBasis (d := d) ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_stdBasis]
      simp [stdBasis]
    nlinarith [norm_nonneg (stdBasis (d := d) ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩)]
  rw [hsb, mul_one]

/-- Pre-Norm `RMSNorm_ε` multi-token self-attention residual stack (`α = 1/L`). -/
noncomputable def preNormAttnState {T d L : ℕ} (ε α : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ : Fin T → Euc d) : ℕ → (Fin T → Euc d)
  | 0 => X₀
  | k + 1 =>
    let Xk := preNormAttnState ε α B W X₀ k
    if hk : k < L then
      fun i => Xk i + α • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i
    else Xk

/-- MSE loss `(1/2) ∑_i ‖X_{L,i} - Y^*_i‖₂²` for Pre-Norm multi-token self-attention. -/
noncomputable def preNormAttnLoss {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) : ℝ :=
  (1 / 2 : ℝ) * tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)

/-- Reusable layer-drift bound for `preNormAttnState` with `α = 1/L` and `‖W ℓ‖_F ≤ R_W`. -/
lemma preNormAttnState_drift_le {T d L : ℕ} {ε R_W : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hRW_nn : 0 ≤ R_W)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (X₀ : Fin T → Euc d) (ℓ : ℕ) (hℓ : ℓ ≤ L) :
    tokMax hT (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ i - X₀ i) ≤
      ((ℓ : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  induction ℓ with
  | zero =>
    rw [tokMax_le_iff]; intro i; simp [preNormAttnState]
  | succ k ih =>
    have hk : k < L := by omega
    rw [tokMax_le_iff]; intro i
    set Xk := preNormAttnState ε (1 / (L : ℝ)) B W X₀ k
    have hXsucc : preNormAttnState ε (1 / (L : ℝ)) B W X₀ (k + 1) i =
        Xk i + (1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i := by
      rw [preNormAttnState.eq_2, dif_pos hk]
    rw [hXsucc, show Xk i + (1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i - X₀ i =
      (Xk i - X₀ i) + (1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i by abel]
    have hprev : ‖Xk i - X₀ i‖ ≤ ((k : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ) :=
      (norm_le_tokMax hT (fun j => Xk j - X₀ j) i).trans (ih hk.le)
    have hstep_bd : ‖attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i‖ ≤ R_W * Real.sqrt (d : ℝ) :=
      ((norm_le_tokMax hT _ i).trans (attnOut_tokMax_le hT (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk))).trans
        (mul_le_mul (hW ⟨k, hk⟩) (tokMax_rnSeq_le hT hd hε Xk) (tokMax_nonneg hT _) hRW_nn)
    have htri := norm_add_le (Xk i - X₀ i)
      ((1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL_pos)] at htri
    calc ‖(Xk i - X₀ i) + (1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i‖
        ≤ ‖Xk i - X₀ i‖ + (1 / (L : ℝ)) * ‖attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Xk) i‖ := htri
      _ ≤ ((k : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ) + (1 / (L : ℝ)) * (R_W * Real.sqrt (d : ℝ)) :=
          add_le_add hprev (mul_le_mul_of_nonneg_left hstep_bd (by positivity))
      _ = (((k + 1 : ℕ) : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ) := by push_cast; ring

/-- **A43 Theorem 3 (Pre-Norm `RMSNorm_ε` Multi-Token `T`- & `L`-Independent Ball Conditioning)**:
For ALL `T, d, L ≥ 1`, ALL `ε > 0`, ANY `X₀` with `‖X_{0,i}‖ ≥ √d`, and ANY `‖W ℓ‖_F ≤ R_W`,
`‖B ℓ‖_F ≤ M_B` with `γ₂ := 2 R_W (1 + 4 d M_B) / √((1 - R_W)² + ε) < 1`:
1. Every token at every layer satisfies `(1 - R_W) √d ≤ ‖X_{ℓ,i}‖ ≤ tokMax X₀ + R_W √d`;
2. Across any two trajectories `(X, X')` staying above `(1 - R_W) √d`, the `m`-layer map obeys
   **`T`- and `L`-independent `[1 - γ₂, e^{γ₂}]`** two-sided `tokMax` conditioning! -/
theorem preNorm_attn_ball_conditioning {T d L : ℕ} {ε R_W M_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B)
    (hγ_lt : 2 * R_W * (1 + 4 * (d : ℝ) * M_B) / Real.sqrt ((1 - R_W) ^ 2 + ε) < 1)
    (X₀ : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) :
    let γ₂ : ℝ := 2 * R_W * (1 + 4 * (d : ℝ) * M_B) / Real.sqrt ((1 - R_W) ^ 2 + ε)
    let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
    (∀ ℓ ≤ L, ∀ i : Fin T,
      (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖X ℓ i‖ ∧ ‖X ℓ i‖ ≤ tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) ∧
    (∀ (ℓ m : ℕ) (X' : Fin T → Euc d), ℓ + m ≤ L →
      let step := fun (Y : Fin T → Euc d) (k : ℕ) =>
        if hk : k < L then fun i => Y i + (1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Y) i
        else Y
      let flow : ℕ → (Fin T → Euc d) → (Fin T → Euc d) := fun r Y =>
        Nat.rec Y (fun j Yj => step Yj (ℓ + j)) r
      (∀ j < m, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖flow j X' i‖) →
      (1 - γ₂) * tokMax hT (fun i => X' i - X ℓ i) ≤
        tokMax hT (fun i => flow m X' i - flow m (X ℓ) i) ∧
      tokMax hT (fun i => flow m X' i - flow m (X ℓ) i) ≤
        Real.exp γ₂ * tokMax hT (fun i => X' i - X ℓ i)) := by
  intro γ₂ X
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0_pos : 0 < (1 - R_W) ^ 2 := by nlinarith
  have hγ_nn : 0 ≤ γ₂ := by dsimp only [γ₂]; positivity
  have hdrift : ∀ ℓ ≤ L, tokMax hT (fun i => X ℓ i - X₀ i) ≤ ((ℓ : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ) :=
    fun ℓ hℓ => preNormAttnState_drift_le hT hd hL hε hRW_pos.le B W hW X₀ ℓ hℓ
  have hnorm_bounds : ∀ ℓ ≤ L, ∀ i : Fin T,
      (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖X ℓ i‖ ∧ ‖X ℓ i‖ ≤ tokMax hT X₀ + R_W * Real.sqrt (d : ℝ) := by
    intro ℓ hℓ i
    have hℓ_le : (ℓ : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast hℓ)
    have hd_i : ‖X ℓ i - X₀ i‖ ≤ R_W * Real.sqrt (d : ℝ) :=
      ((norm_le_tokMax hT _ i).trans (hdrift ℓ hℓ)).trans (by
        calc ((ℓ : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ)
            ≤ 1 * R_W * Real.sqrt (d : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓ_le hRW_pos.le) (Real.sqrt_nonneg _)
          _ = R_W * Real.sqrt (d : ℝ) := by ring)
    constructor
    · have htri := norm_sub_norm_le (X₀ i) (X₀ i - X ℓ i)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      linarith [hX₀_lo i]
    · have htri := norm_add_le (X₀ i) (X ℓ i - X₀ i)
      rw [add_sub_cancel] at htri
      linarith [norm_le_tokMax hT X₀ i]
  refine ⟨hnorm_bounds, ?_⟩
  intro ℓ m X' hlm step flow hX'_lo
  have hflow_X : ∀ j, ℓ + j ≤ L → flow j (X ℓ) = X (ℓ + j) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ r ih =>
      have hr : ℓ + r < L := by omega
      have hrhs : X (ℓ + (r + 1)) = fun i => X (ℓ + r) i +
          (1 / (L : ℝ)) • attnOut (B ⟨ℓ + r, hr⟩) (W ⟨ℓ + r, hr⟩) (rnSeq ε (X (ℓ + r))) i := by
        dsimp only [X]
        rw [show ℓ + (r + 1) = (ℓ + r) + 1 by omega, preNormAttnState.eq_2, dif_pos hr]
      change step (flow r (X ℓ)) (ℓ + r) = X (ℓ + (r + 1))
      rw [ih hr.le, hrhs]
      dsimp only [step]
      rw [dif_pos hr]
  have hstep_lip : ∀ j (hj : j < m),
      let δj := tokMax hT (fun i => flow j X' i - flow j (X ℓ) i)
      tokMax hT (fun i =>
        (1 / (L : ℝ)) • (attnOut (B ⟨ℓ + j, by omega⟩) (W ⟨ℓ + j, by omega⟩) (rnSeq ε (flow j X')) i -
          attnOut (B ⟨ℓ + j, by omega⟩) (W ⟨ℓ + j, by omega⟩) (rnSeq ε (flow j (X ℓ))) i)) ≤
        (γ₂ / (L : ℝ)) * δj := by
    intro j hj δj
    have hkj : ℓ + j < L := by omega
    have h1RW_nn : 0 ≤ (1 - R_W) * Real.sqrt (d : ℝ) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hlo_X : ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖flow j (X ℓ) i‖ := fun i => by
      rw [hflow_X j hkj.le]; exact (hnorm_bounds (ℓ + j) hkj.le i).1
    have hZ_diff : tokMax hT (fun i => rnSeq ε (flow j X') i - rnSeq ε (flow j (X ℓ)) i) ≤
        (2 / Real.sqrt ((1 - R_W) ^ 2 + ε)) * δj := by
      rw [tokMax_le_iff]; intro i
      have h1 : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖flow j (X ℓ) i‖ ^ 2 := by
        have := pow_le_pow_left₀ h1RW_nn (hlo_X i) 2
        rwa [mul_pow, Real.sq_sqrt hd_pos.le] at this
      have h2 : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖flow j X' i‖ ^ 2 := by
        have := pow_le_pow_left₀ h1RW_nn (hX'_lo j hj i) 2
        rwa [mul_pow, Real.sq_sqrt hd_pos.le] at this
      have hlip : ‖rnSeq ε (flow j X') i - rnSeq ε (flow j (X ℓ)) i‖ ≤
          (2 / Real.sqrt ((1 - R_W) ^ 2 + ε)) * ‖flow j X' i - flow j (X ℓ) i‖ :=
        norm_rmsNormEps_sub_le_two hd hε hc0_pos h1 h2
      have htok : ‖flow j X' i - flow j (X ℓ) i‖ ≤ δj :=
        norm_le_tokMax hT (fun r => flow j X' r - flow j (X ℓ) r) i
      exact hlip.trans (mul_le_mul_of_nonneg_left htok (by positivity))
    set Z₁ := rnSeq ε (flow j (X ℓ))
    set Z₂ := rnSeq ε (flow j X')
    have hatt := attnOut_tokMax_lip hT (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩)
      Z₁ Z₂ (Real.sqrt_nonneg _)
      (tokMax_rnSeq_le hT hd hε (flow j (X ℓ))) (tokMax_rnSeq_le hT hd hε (flow j X'))
    rw [Real.sq_sqrt hd_pos.le] at hatt
    rw [tokMax_le_iff]; intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL_pos)]
    have h1 : ‖attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) Z₂ i -
          attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) Z₁ i‖ ≤
        frobNorm (W ⟨ℓ + j, hkj⟩) * (1 + 4 * (d : ℝ) * frobNorm (B ⟨ℓ + j, hkj⟩)) *
          tokMax hT (fun r => Z₂ r - Z₁ r) :=
      (norm_le_tokMax hT (fun r => attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) Z₂ r -
        attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) Z₁ r) i).trans hatt
    have h2 : frobNorm (W ⟨ℓ + j, hkj⟩) * (1 + 4 * (d : ℝ) * frobNorm (B ⟨ℓ + j, hkj⟩)) ≤
        R_W * (1 + 4 * (d : ℝ) * M_B) :=
      mul_le_mul (hW ⟨ℓ + j, hkj⟩)
        (by nlinarith [hB ⟨ℓ + j, hkj⟩, hd_pos])
        (by nlinarith [M31.frobNorm_nonneg (B ⟨ℓ + j, hkj⟩), hd_pos]) hRW_pos.le
    calc (1 / (L : ℝ)) * ‖attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) Z₂ i -
              attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) Z₁ i‖
        ≤ (1 / (L : ℝ)) * ((R_W * (1 + 4 * (d : ℝ) * M_B)) *
            ((2 / Real.sqrt ((1 - R_W) ^ 2 + ε)) * δj)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul h2 hZ_diff (tokMax_nonneg hT _) (by positivity)))
            (by positivity)
      _ = (γ₂ / (L : ℝ)) * δj := by dsimp only [γ₂]; ring
  have hstep_two : ∀ j, j < m →
      (1 - γ₂ / (L : ℝ)) * tokMax hT (fun i => flow j X' i - flow j (X ℓ) i) ≤
        tokMax hT (fun i => flow (j + 1) X' i - flow (j + 1) (X ℓ) i) ∧
      tokMax hT (fun i => flow (j + 1) X' i - flow (j + 1) (X ℓ) i) ≤
        (1 + γ₂ / (L : ℝ)) * tokMax hT (fun i => flow j X' i - flow j (X ℓ) i) := by
    intro j hj
    have hkj : ℓ + j < L := by omega
    have hsl := hstep_lip j hj
    have hdiff_eq : ∀ i : Fin T, flow (j + 1) X' i - flow (j + 1) (X ℓ) i =
        (flow j X' i - flow j (X ℓ) i) +
          (1 / (L : ℝ)) • (attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) (rnSeq ε (flow j X')) i -
            attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) (rnSeq ε (flow j (X ℓ))) i) := by
      intro i; change step (flow j X') (ℓ + j) i - step (flow j (X ℓ)) (ℓ + j) i = _
      dsimp only [step]; rw [dif_pos hkj, dif_pos hkj, smul_sub]; abel
    constructor
    · -- Lower bound: pick token achieving `tokMax` of `flow j X' - flow j (X ℓ)`
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hT⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin T)).Nonempty) (fun i => ‖flow j X' i - flow j (X ℓ) i‖)
      have htri := norm_sub_norm_le (flow j X' i₀ - flow j (X ℓ) i₀)
        (-((1 / (L : ℝ)) • (attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) (rnSeq ε (flow j X')) i₀ -
          attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) (rnSeq ε (flow j (X ℓ))) i₀)))
      rw [sub_neg_eq_add, norm_neg, ← hdiff_eq i₀] at htri
      have hup := (norm_le_tokMax hT _ i₀).trans hsl
      have hlo_tok := norm_le_tokMax hT (fun i => flow (j + 1) X' i - flow (j + 1) (X ℓ) i) i₀
      have heq_m : ‖flow j X' i₀ - flow j (X ℓ) i₀‖ = tokMax hT (fun i => flow j X' i - flow j (X ℓ) i) :=
        hi₀.symm
      linarith
    · rw [tokMax_le_iff]; intro i; rw [hdiff_eq i]
      have h1 := norm_add_le (flow j X' i - flow j (X ℓ) i)
        ((1 / (L : ℝ)) • (attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) (rnSeq ε (flow j X')) i -
          attnOut (B ⟨ℓ + j, hkj⟩) (W ⟨ℓ + j, hkj⟩) (rnSeq ε (flow j (X ℓ))) i))
      have h2 := norm_le_tokMax hT (fun r => flow j X' r - flow j (X ℓ) r) i
      have h3 := (norm_le_tokMax hT _ i).trans hsl
      linarith
  have h1γL_nn : 0 ≤ 1 - γ₂ / (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hdiv : γ₂ / (L : ℝ) ≤ γ₂ := div_le_self hγ_nn this
    linarith
  have hind : ∀ r ≤ m,
      (1 - γ₂ / (L : ℝ)) ^ r * tokMax hT (fun i => X' i - X ℓ i) ≤
        tokMax hT (fun i => flow r X' i - flow r (X ℓ) i) ∧
      tokMax hT (fun i => flow r X' i - flow r (X ℓ) i) ≤
        (1 + γ₂ / (L : ℝ)) ^ r * tokMax hT (fun i => X' i - X ℓ i) := by
    intro r hr
    induction r with
    | zero => simp [flow]
    | succ j ih =>
      have ⟨hlo, hhi⟩ := hstep_two j (by omega)
      have ⟨ih_lo, ih_hi⟩ := ih (by omega)
      exact ⟨(by calc (1 - γ₂ / (L : ℝ)) ^ (j + 1) * tokMax hT (fun i => X' i - X ℓ i)
            = (1 - γ₂ / (L : ℝ)) * ((1 - γ₂ / (L : ℝ)) ^ j * tokMax hT (fun i => X' i - X ℓ i)) := by ring
          _ ≤ (1 - γ₂ / (L : ℝ)) * tokMax hT (fun i => flow j X' i - flow j (X ℓ) i) :=
              mul_le_mul_of_nonneg_left ih_lo h1γL_nn
          _ ≤ _ := hlo),
        (by calc tokMax hT (fun i => flow (j + 1) X' i - flow (j + 1) (X ℓ) i)
            ≤ (1 + γ₂ / (L : ℝ)) * tokMax hT (fun i => flow j X' i - flow j (X ℓ) i) := hhi
          _ ≤ (1 + γ₂ / (L : ℝ)) * ((1 + γ₂ / (L : ℝ)) ^ j * tokMax hT (fun i => X' i - X ℓ i)) :=
              mul_le_mul_of_nonneg_left ih_hi (by positivity)
          _ = _ := by ring)⟩
  have ⟨hlo_m, hhi_m⟩ := hind m le_rfl
  have hbern : 1 - (m : ℝ) * (γ₂ / (L : ℝ)) ≤ (1 - γ₂ / (L : ℝ)) ^ m := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(γ₂ / (L : ℝ)) by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have : γ₂ / (L : ℝ) ≤ γ₂ := div_le_self hγ_nn this
      linarith) m
    simpa only [← sub_eq_add_neg, mul_neg] using h
  have hm_div : (m : ℝ) * (γ₂ / (L : ℝ)) ≤ γ₂ := by
    have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : m ≤ L)
    calc (m : ℝ) * (γ₂ / (L : ℝ)) = ((m : ℝ) / (L : ℝ)) * γ₂ := by ring
      _ ≤ 1 * γ₂ := mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hmL) hγ_nn
      _ = γ₂ := one_mul _
  have hexp_up : (1 + γ₂ / (L : ℝ)) ^ m ≤ Real.exp γ₂ := by
    calc (1 + γ₂ / (L : ℝ)) ^ m
        ≤ (Real.exp (γ₂ / (L : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (γ₂ / (L : ℝ))]) m
      _ = Real.exp ((m : ℝ) * (γ₂ / (L : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ ≤ Real.exp γ₂ := Real.exp_le_exp.mpr hm_div
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) (tokMax_nonneg hT _)).trans hlo_m,
    hhi_m.trans (mul_le_mul_of_nonneg_right hexp_up (tokMax_nonneg hT _))⟩

/-- **A43 Theorem 4 (`preNorm_attn_orth_proxy_grad_lower`, Renamed Post-R2 Audit)**:
**Residual-Feature Gradient-Proxy Lower Bound for Multi-Token Pre-Norm Self-Attention**:
For `T ≤ d` orthogonal tokens `X₀ = orthTokens hTd`, `B_ℓ = β I_d` (`β > 0`), and ANY weights
`‖W_ℓ‖_F ≤ R_W` small enough that the attended-representation drift `δ_Z ≤ s₀ (a - b) / (2 √T)`:
the **residual-feature gradient proxy** `G_ℓ = (1/L) ∑_i outerVec (r_i) (attnAvg_ℓ i)` satisfies
`∑_ℓ ‖G_ℓ‖_F² ≥ (2 μ₀ / L) * L(W)` with `μ₀ = (s₀ (a - b) / 2)² / 2 > 0`!
*(Honest scope — Post-R2 Audit: `G_ℓ` omits the downstream residual Jacobian `J_{ℓ+1:L}*` present
in the true backpropagated gradient `∇_{W_ℓ} L = (1/L) (J_{ℓ+1:L}* r) Z_ℓᵀ` — see
`proxy_grad_ne_true_grad_1d_counterexample` below. True backpropagated PL is queued as `A-ATTN-TRUE-PL`.)* -/
theorem preNorm_attn_orth_proxy_grad_lower {T d L : ℕ} {ε β R_W : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1)
    (YStar : Fin T → Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * Lφ * R_W * Real.sqrt (d : ℝ)
      Real.sqrt (T : ℝ) * δZ ≤ s₀ * gap / 2) :
    let X₀ := orthTokens hTd
    let B : Fin L → Matrix (Fin d) (Fin d) ℝ := fun _ => β • (1 : Matrix (Fin d) (Fin d) ℝ)
    let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
    let r : Fin T → Euc d := fun i => X L i - YStar i
    let G : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ =>
      (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i)
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    0 < μ₀ ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤ ∑ ℓ : Fin L, frobNorm (G ℓ) ^ 2 := by
  intro X₀ B X r G s₀ s gap μ₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hc0_pos : 0 < (1 - R_W) ^ 2 := by nlinarith
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hT1_nn : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hgap_pos : 0 < gap := div_pos (by linarith [Real.one_lt_exp_iff.mpr hs_pos])
    (by linarith [Real.exp_pos s])
  have hμ₀_pos : 0 < μ₀ := by dsimp only [μ₀]; positivity
  refine ⟨hμ₀_pos, ?_⟩
  -- 1. Compute exact `Z₀ = rnSeq ε X₀`, `attnProb B₀ Z₀`, and `σ_min` lower bound for `G₀`
  let Z₀ : Fin T → Euc d := rnSeq ε X₀
  have hZ₀_eq : ∀ i : Fin T, Z₀ i = s₀ • stdBasis ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩ := fun i => by
    dsimp only [Z₀, rnSeq, rmsNormEps, X₀]
    rw [real_inner_self_eq_norm_sq, orthTokens_norm hTd hd i, Real.sq_sqrt hd_pos.le]
    dsimp only [orthTokens]
    rw [smul_smul]
    congr 1
    dsimp only [s₀]
    have hden : (d : ℝ) + (d : ℝ) * ε = (d : ℝ) * (1 + ε) := by ring
    rw [hden, Real.sqrt_mul hd_pos.le, Real.sqrt_div hd_pos.le]
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ε)).ne']
  have hB_frob : frobNorm (β • (1 : Matrix (Fin d) (Fin d) ℝ)) = β * Real.sqrt (d : ℝ) := by
    rw [frobNorm_smul, abs_of_pos hβ]
    congr 1; unfold frobNorm; rw [frobInner_eq_sum, Fintype.sum_prod_type]
    have : ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        (1 : Matrix (Fin d) (Fin d) ℝ) i j = (d : ℝ) := by
      simp [Matrix.one_apply]
    rw [this]
  let a := Real.exp s / (Real.exp s + ((T : ℝ) - 1))
  let b := 1 / (Real.exp s + ((T : ℝ) - 1))
  have hP₀_eq : ∀ i j : Fin T,
      attnProb (β • 1) Z₀ i j = if j = i then a else b := fun i j => by
    have hlog : ∀ r : Fin T, attnLogits (β • 1) Z₀ i r = if r = i then s else 0 := fun r => by
      unfold attnLogits
      rw [hZ₀_eq i, hZ₀_eq r, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [inner_stdBasis]
      simp only [stdBasis, EuclideanSpace.single_apply]
      by_cases hri : r = i
      · subst hri; simp only [↓reduceIte, mul_one]
        dsimp only [s, s₀]
        calc Real.sqrt ((d : ℝ) / (1 + ε)) * (β * Real.sqrt ((d : ℝ) / (1 + ε)))
            = β * (Real.sqrt ((d : ℝ) / (1 + ε)) * Real.sqrt ((d : ℝ) / (1 + ε))) := by ring
          _ = β * ((d : ℝ) / (1 + ε)) := by rw [Real.mul_self_sqrt (by positivity)]
      · have hne : (⟨r.val, lt_of_lt_of_le r.isLt hTd⟩ : Fin d) ≠
            ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩ :=
          fun h => hri (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
        rw [if_neg hri, if_neg hne.symm]; ring
    unfold attnProb smProb
    have hsum_exp : ∑ r : Fin T, Real.exp (attnLogits (β • 1) Z₀ i r) =
        Real.exp s + ((T : ℝ) - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hlog i, if_pos rfl]
      have hrest : ∑ r ∈ Finset.univ.erase i, Real.exp (attnLogits (β • 1) Z₀ i r) =
          ((Finset.univ.erase i).card : ℝ) := by
        calc ∑ r ∈ Finset.univ.erase i, Real.exp (attnLogits (β • 1) Z₀ i r)
            = ∑ _r ∈ Finset.univ.erase i, (1 : ℝ) :=
              Finset.sum_congr rfl fun r hr => by
                rw [hlog r, if_neg (Finset.ne_of_mem_erase hr), Real.exp_zero]
          _ = ((Finset.univ.erase i).card : ℝ) := by simp
      rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt hT), Nat.cast_one]
    rw [hsum_exp, hlog j]
    split_ifs <;> simp [a, b, Real.exp_zero]
  let M₀ : Matrix (Fin d) (Fin d) ℝ := ∑ i : Fin T, outerVec (r i) (attnAvg (β • 1) Z₀ i)
  have hM₀_frob : (s₀ * gap) ^ 2 * tokNormSq r ≤ frobNorm M₀ ^ 2 := by
    have hM₀_entry : ∀ (p q : Fin d),
        M₀ p q = if hq : q.val < T then
          s₀ * (a * r ⟨q.val, hq⟩ p + b * ∑ i : Fin T, if i = ⟨q.val, hq⟩ then 0 else r i p)
        else 0 := by
      intro p q
      simp only [M₀, Matrix.sum_apply, outerVec, Matrix.of_apply, attnAvg]
      have havg_q : ∀ i : Fin T, attnAvg (β • 1) Z₀ i q =
          if hq : q.val < T then s₀ * attnProb (β • 1) Z₀ i ⟨q.val, hq⟩ else 0 := fun i => by
        unfold attnAvg
        rw [← inner_stdBasis q, inner_sum]
        have hterm : ∀ j : Fin T,
            inner ℝ (stdBasis q) (attnProb (β • 1) Z₀ i j • Z₀ j) =
              attnProb (β • 1) Z₀ i j *
                (s₀ * if q = ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩ then 1 else 0) := fun j => by
          rw [inner_smul_right, hZ₀_eq j, inner_smul_right, inner_stdBasis]
          simp only [stdBasis, EuclideanSpace.single_apply]
        rw [Finset.sum_congr rfl fun j _ => hterm j]
        split_ifs with hq
        · rw [Finset.sum_eq_single ⟨q.val, hq⟩]
          · simp [mul_comm]
          · intro j _ hj
            have hne : q ≠ ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩ :=
              fun he => hj (Fin.ext (congrArg (Fin.val : Fin d → ℕ) he).symm)
            rw [if_neg hne, mul_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hne : q ≠ ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩ :=
            fun he => hq (by rw [he]; exact j.isLt)
          rw [if_neg hne, mul_zero, mul_zero]
      calc ∑ i : Fin T, r i p * (∑ j : Fin T, attnProb (β • 1) Z₀ i j • Z₀ j) q
          = ∑ i : Fin T, r i p * attnAvg (β • 1) Z₀ i q := rfl
        _ = ∑ i : Fin T, r i p * (if hq : q.val < T then s₀ * attnProb (β • 1) Z₀ i ⟨q.val, hq⟩ else 0) :=
            Finset.sum_congr rfl fun i _ => by rw [havg_q i]
        _ = _ := by
            split_ifs with hq
            · let j₀ : Fin T := ⟨q.val, hq⟩
              have hrew : ∑ i : Fin T, r i p * (s₀ * attnProb (β • 1) Z₀ i j₀) =
                  s₀ * ∑ i : Fin T, r i p * (if j₀ = i then a else b) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hP₀_eq i j₀]; ring
              rw [hrew]; congr 1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
              simp only [↓reduceIte]
              have hrest : ∑ i ∈ Finset.univ.erase j₀, r i p * (if j₀ = i then a else b) =
                  b * ∑ i : Fin T, if i = j₀ then 0 else r i p := by
                rw [Finset.mul_sum, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j₀)]
                simp only [↓reduceIte, mul_zero, add_zero]
                refine Finset.sum_congr rfl fun i hi => by
                  have hne := Finset.ne_of_mem_erase hi
                  simp [hne, Ne.symm hne]; ring
              rw [hrest]; ring
            · simp
    rw [M31.frobNorm_sq_eq_sum]
    have hgap_eq : a - b = gap := by dsimp only [a, b, gap]; rw [← sub_div]
    calc (s₀ * gap) ^ 2 * tokNormSq r
        = ∑ p : Fin d, s₀ ^ 2 * ((a - b) ^ 2 * ∑ j : Fin T, r j p ^ 2) := by
          rw [hgap_eq]; unfold tokNormSq
          simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p : Fin d, s₀ ^ 2 * ∑ j : Fin T,
            (a * r j p + b * ∑ i : Fin T, if i = j then 0 else r i p) ^ 2 :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (symSoftmax_gram_lower hT hs_pos (fun i => r i p)).2 (sq_nonneg s₀)
      _ ≤ ∑ p : Fin d, ∑ q : Fin d, M₀ p q ^ 2 :=
          Finset.sum_le_sum fun p _ => by
            let f : Fin T → Fin d := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩
            have hfinj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
            calc s₀ ^ 2 * ∑ j : Fin T,
                    (a * r j p + b * ∑ i : Fin T, if i = j then 0 else r i p) ^ 2
                = ∑ j : Fin T, M₀ p (f j) ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hM₀_entry p (f j), dif_pos j.isLt, mul_pow]
              _ = ∑ q ∈ Finset.univ.image f, M₀ p q ^ 2 :=
                  (Finset.sum_image (f := fun q => M₀ p q ^ 2) fun _ _ _ _ h => hfinj h).symm
              _ ≤ ∑ q : Fin d, M₀ p q ^ 2 :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  -- 2. Bound perturbation `‖L • G ℓ - M₀‖_F ≤ √T * δZ * √(tokNormSq r)`
  have hlayer_lo : ∀ ℓ : Fin L, (s₀ * gap / 2) * Real.sqrt (tokNormSq r) ≤ (L : ℝ) * frobNorm (G ℓ) := by
    intro ℓ
    let Lφ : ℝ := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
    let δZ : ℝ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * Lφ * R_W * Real.sqrt (d : ℝ)
    have hdrift : ∀ i : Fin T, ‖X ℓ.val i - X₀ i‖ ≤ R_W * Real.sqrt (d : ℝ) := fun i => by
      have hd0 := preNormAttnState_drift_le hT hd hL hε hRW_pos.le B W hW X₀ ℓ.val ℓ.isLt.le
      have hℓL : (ℓ.val : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast ℓ.isLt.le)
      have hstep : ((ℓ.val : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ) ≤ R_W * Real.sqrt (d : ℝ) := by
        calc ((ℓ.val : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ)
            ≤ 1 * R_W * Real.sqrt (d : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓL hRW_pos.le) (Real.sqrt_nonneg _)
          _ = R_W * Real.sqrt (d : ℝ) := by ring
      exact ((norm_le_tokMax hT _ i).trans hd0).trans hstep
    have havg_diff : ∀ i : Fin T,
        ‖attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg (β • 1) Z₀ i‖ ≤ δZ := by
      have hZ_diff : tokMax hT (fun j => rnSeq ε (X ℓ.val) j - Z₀ j) ≤ Lφ * R_W * Real.sqrt (d : ℝ) := by
        rw [tokMax_le_iff]; intro j
        have h0_sq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X₀ j‖ ^ 2 := by
          rw [orthTokens_norm hTd hd j, Real.sq_sqrt hd_pos.le]
          have h1 : (1 - R_W) ^ 2 ≤ 1 := by nlinarith [hRW_pos, hRW_lt]
          nlinarith [h1, hd_pos]
        have hl_lo : (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖X ℓ.val j‖ := by
          have htri := norm_sub_norm_le (X₀ j) (X₀ j - X ℓ.val j)
          rw [sub_sub_cancel, norm_sub_rev] at htri
          linarith [orthTokens_norm hTd hd j, hdrift j]
        have hl_sq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X ℓ.val j‖ ^ 2 := by
          have h1RW_nn : 0 ≤ (1 - R_W) * Real.sqrt (d : ℝ) :=
            mul_nonneg (by linarith) (Real.sqrt_nonneg _)
          have := pow_le_pow_left₀ h1RW_nn hl_lo 2
          rwa [mul_pow, Real.sq_sqrt hd_pos.le] at this
        have hlip : ‖rnSeq ε (X ℓ.val) j - Z₀ j‖ ≤ Lφ * ‖X ℓ.val j - X₀ j‖ :=
          norm_rmsNormEps_sub_le_two hd hε hc0_pos h0_sq hl_sq
        have hLφ_nn : 0 ≤ Lφ := by dsimp only [Lφ]; positivity
        exact hlip.trans ((mul_le_mul_of_nonneg_left (hdrift j) hLφ_nn).trans_eq (by ring))
      intro i
      have h := attnAvg_tokMax_lip hT (β • 1) Z₀ (rnSeq ε (X ℓ.val)) (Real.sqrt_nonneg _)
        (tokMax_rnSeq_le hT hd hε _) (tokMax_rnSeq_le hT hd hε _) i
      rw [Real.sq_sqrt hd_pos.le, hB_frob] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hZ_diff (by positivity)).trans_eq (by dsimp only [δZ]; ring))
    have hLG : (L : ℝ) • G ℓ = ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i) := by
      dsimp only [G]; rw [smul_smul]; simp [hL_pos.ne']
    have hpert_norm : frobNorm ((L : ℝ) • G ℓ - M₀) ≤ Real.sqrt (T : ℝ) * δZ * Real.sqrt (tokNormSq r) := by
      have hsum_eq : (L : ℝ) • G ℓ - M₀ =
          ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg (β • 1) Z₀ i) := by
        rw [hLG]; dsimp only [M₀]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext p q; simp [outerVec, mul_sub]
      rw [hsum_eq]
      have hfrob_sum : ∀ (s : Finset (Fin T)) (f : Fin T → Matrix (Fin d) (Fin d) ℝ),
          frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [frobNorm, frobInner_eq_sum]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (M31.frobNorm_add_le _ _).trans (add_le_add le_rfl ih)
      calc frobNorm (∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg (β • 1) Z₀ i))
          ≤ ∑ i : Fin T, frobNorm (outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg (β • 1) Z₀ i)) :=
            hfrob_sum _ _
        _ = ∑ i : Fin T, ‖r i‖ * ‖attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg (β • 1) Z₀ i‖ :=
            Finset.sum_congr rfl fun i _ => frobNorm_outerVec _ _
        _ ≤ ∑ i : Fin T, ‖r i‖ * δZ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (havg_diff i) (norm_nonneg _)
        _ = tokL1 r * δZ := (Finset.sum_mul _ _ _).symm
        _ ≤ (Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq r)) * δZ :=
            mul_le_mul_of_nonneg_right (tokL1_le_sqrt_T_mul r) (by positivity)
        _ = Real.sqrt (T : ℝ) * δZ * Real.sqrt (tokNormSq r) := by ring
    have hM₀_lo : s₀ * gap * Real.sqrt (tokNormSq r) ≤ frobNorm M₀ := by
      have hsr := Real.sqrt_le_sqrt hM₀_frob
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_sq (M31.frobNorm_nonneg _)] at hsr
    have htri : frobNorm M₀ - frobNorm ((L : ℝ) • G ℓ - M₀) ≤ frobNorm ((L : ℝ) • G ℓ) := by
      have hadd := M31.frobNorm_add_le ((L : ℝ) • G ℓ) (M₀ - (L : ℝ) • G ℓ)
      have hneg : frobNorm (M₀ - (L : ℝ) • G ℓ) = frobNorm ((L : ℝ) • G ℓ - M₀) := by
        rw [show M₀ - (L : ℝ) • G ℓ = (-1 : ℝ) • ((L : ℝ) • G ℓ - M₀) by ext p q; simp, frobNorm_smul]
        simp
      rw [add_sub_cancel, hneg] at hadd; linarith
    have hnorm_LG : frobNorm ((L : ℝ) • G ℓ) = (L : ℝ) * frobNorm (G ℓ) := by
      rw [frobNorm_smul, abs_of_pos hL_pos]
    have hmul_p := mul_le_mul_of_nonneg_right hpert (Real.sqrt_nonneg (tokNormSq r))
    linarith
  have hsq_sum : ∑ ℓ : Fin L, frobNorm (G ℓ) ^ 2 ≥ (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) := by
    have hts_nn : 0 ≤ tokNormSq r := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpt : ∀ ℓ : Fin L, (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) ^ 2 ≤ frobNorm (G ℓ) ^ 2 := by
      intro ℓ
      have hsq := pow_le_pow_left₀ (by positivity) (hlayer_lo ℓ) 2
      rw [mul_pow, Real.sq_sqrt hts_nn, mul_pow] at hsq
      rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; linarith
    calc (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ)
        = ∑ _ℓ : Fin L, (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hL_pos.ne']
      _ ≤ ∑ ℓ : Fin L, frobNorm (G ℓ) ^ 2 := Finset.sum_le_sum fun ℓ _ => hpt ℓ
  change (2 * μ₀ / (L : ℝ)) * ((1 / 2 : ℝ) * tokNormSq r) ≤ _
  have heq : (2 * μ₀ / (L : ℝ)) * ((1 / 2 : ℝ) * tokNormSq r) =
      (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) := by
    dsimp only [μ₀]; ring
  linarith

/-! ### 5. Concrete `T = 2, d = 2, ε = 1/4, β = 1` Separation Witness -/

/-- **A43 Concrete Witness**:
Contrasts multi-token (`T = 2, d = 2, ε = 1/4, β = 1`) Post-Norm vs. Pre-Norm `RMSNorm_ε`
self-attention across **ALL depths `L ≥ 1`**:
1. Post-Norm (`W = 20 • I₂`, `α = 1`): stays inside `[4/5, 6/5]²` with strict `q ≤ 19/20 < 1`
   contraction across all `T ≥ 1, L ≥ 1`;
2. Pre-Norm (`α = 1/L`, orthogonal tokens `X₀ = √2 • (e₀, e₁)`, `R_W = 1/1000`): satisfies uniform
   `[1 - γ₂, e^{γ₂}]` conditioning AND strictly positive `L`-independent PL constant `μ₀ > 0`
   for **ALL `L ≥ 1`**! -/
theorem a43_multitoken_attn_pre_post_witness :
    -- (1) Post-Norm strict q ≤ 19/20 < 1 for ALL T ≥ 1
    (∀ (T : ℕ) (hT : 0 < T),
      (1 + (1158 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 19 / 20 ∧
      ∀ (X : Fin T → Euc 2),
        (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
        ∀ i k, (4 / 5 : ℝ) ≤ rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1)
          (tanhVec ((T : ℝ)⁻¹ • ∑ j : Fin T, X j))) k ∧
          rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1)
          (tanhVec ((T : ℝ)⁻¹ • ∑ j : Fin T, X j))) k ≤ 6 / 5) ∧
    -- (2) Pre-Norm uniform conditioning + strictly positive L-independent PL for ALL L ≥ 1
    (∀ (L : ℕ) (hL : 0 < L) (YStar : Fin 2 → Euc 2) (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ℓ : Fin L, frobNorm (W ℓ) ≤ 1 / 1000) →
      let X₀ := orthTokens (le_refl 2)
      let B : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let s₀ := Real.sqrt ((2 : ℝ) / (1 + 1 / 4))
      let s := (1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4))
      let gap := (Real.exp s - 1) / (Real.exp s + ((2 : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      0 < μ₀ ∧
      (2 * μ₀ / (L : ℝ)) * preNormAttnLoss (1 / 4) B W X₀ YStar ≤
        ∑ ℓ : Fin L, frobNorm ((1 / (L : ℝ)) • ∑ i : Fin 2,
          outerVec (preNormAttnState (1 / 4) (1 / (L : ℝ)) B W X₀ L i - YStar i)
            (attnAvg (B ℓ) (rnSeq (1 / 4) (preNormAttnState (1 / 4) (1 / (L : ℝ)) B W X₀ ℓ.val)) i)) ^ 2) := by
  refine ⟨fun T hT => ?_, fun L hL YStar W hW => ?_⟩
  · have hW0 : frobNorm ((20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (20 : ℝ) • 1) ≤ 1 / 2 := by
      rw [sub_self]; simp [frobNorm, frobInner_eq_sum]
    refine ⟨(postNorm_attn_tanh_saturated_contraction hT _ hW0 (fun _ => WithLp.toLp 2 ![1, 1])
      (fun _ k => by fin_cases k <;> norm_num)).2.2.2,
      fun X hX => (postNorm_attn_tanh_saturated_contraction hT _ hW0 X hX).1⟩
  · refine preNorm_attn_orth_proxy_grad_lower (T := 2) (d := 2) (L := L)
      (ε := 1 / 4) (β := 1) (R_W := 1 / 1000)
      (by norm_num) (by norm_num) hL (le_refl 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) YStar W hW ?_
    have hsq2_hi : Real.sqrt 2 ≤ 3 / 2 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hden_lo : 1 ≤ Real.sqrt ((1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hLφ_hi : 2 / Real.sqrt ((1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4) ≤ 2 :=
      div_le_self (by norm_num) hden_lo
    have hlhs : Real.sqrt (2 : ℝ) *
        ((1 + 4 * (2 : ℝ) * (1 * Real.sqrt (2 : ℝ))) *
          (2 / Real.sqrt ((1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4)) * (1 / 1000) * Real.sqrt (2 : ℝ)) ≤
        (13 : ℝ) * 2 * (1 / 1000) * 2 := by
      have h1 : 1 + 4 * (2 : ℝ) * (1 * Real.sqrt 2) ≤ 13 := by linarith
      have h2 : Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
      have h3 : Real.sqrt (2 : ℝ) * ((1 + 4 * 2 * (1 * Real.sqrt 2)) *
          (2 / Real.sqrt ((1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4)) * (1 / 1000) * Real.sqrt 2) =
          (1 + 4 * 2 * (1 * Real.sqrt 2)) *
            (2 / Real.sqrt ((1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4)) * (1 / 1000) * 2 := by
        calc _ = (1 + 4 * 2 * (1 * Real.sqrt 2)) *
              (2 / Real.sqrt ((1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4)) * (1 / 1000) *
              (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = _ := by rw [h2]
      rw [h3]
      have hnn1 : 0 ≤ 1 + 4 * (2 : ℝ) * (1 * Real.sqrt 2) := by positivity
      have hnn2 : 0 ≤ 2 / Real.sqrt ((1 - (1 / 1000 : ℝ)) ^ 2 + 1 / 4) := by positivity
      nlinarith
    have hs₀_lo : 1 ≤ Real.sqrt ((2 : ℝ) / (1 + 1 / 4)) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (2 : ℝ) / (1 + 1 / 4) by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have he_lo : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp_lo : (27 : ℝ) / 10 ≤ Real.exp ((1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4))) :=
      he_lo.le.trans (Real.exp_le_exp.mpr (by norm_num))
    have hgap_lo : (1 / 3 : ℝ) ≤ (Real.exp ((1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4))) - 1) /
        (Real.exp ((1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4))) + ((2 : ℝ) - 1)) := by
      rw [le_div_iff₀ (by linarith [Real.exp_pos ((1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4)))])]; linarith
    nlinarith

/-- **A43 Theorem 6 (`proxy_grad_ne_true_grad_1d_counterexample`)**:
**Exact 1D Counterexample Separating `G_ℓ` (Proxy) from the True Backpropagated Gradient `∇_{W_ℓ} L`**:
At `T = d = 1, L = 2, ε > 0, X₀ = 1, W₀ = 0, W₁ = w ≠ 0`, with `φ(x) = x / √(x² + ε)`,
`X₁(u) = 1 + (u / 2) φ(1)`, `X₂(u) = X₁(u) + (w / 2) φ(X₁(u))`, and `L(u) = ½ (X₂(u) - y)²`:
the true backpropagated gradient at `u = 0` equals `(1 + (w / 2) * (ε / (1 + ε)^(3/2))) * G₀`,
which is **strictly unequal to the proxy `G₀ = (1/2) (X₂(0) - y) φ(1)`** for EVERY nonzero `w ≠ 0`
and EVERY nonzero residual `X₂(0) ≠ y` (even for arbitrarily small `|w|`!)! -/
theorem proxy_grad_ne_true_grad_1d_counterexample {ε w y : ℝ} (hε : 0 < ε) :
    let φ : ℝ → ℝ := fun x => x / Real.sqrt (x ^ 2 + ε)
    let X₁ : ℝ → ℝ := fun u => 1 + (u / 2) * φ 1
    let X₂ : ℝ → ℝ := fun u => X₁ u + (w / 2) * φ (X₁ u)
    let L : ℝ → ℝ := fun u => (1 / 2) * (X₂ u - y) ^ 2
    let G₀ : ℝ := (1 / 2) * (X₂ 0 - y) * φ 1
    let φ'1 : ℝ := ε / ((1 + ε) * Real.sqrt (1 + ε))
    HasDerivAt L ((1 + (w / 2) * φ'1) * G₀) 0 ∧
    0 < φ'1 ∧
    (w ≠ 0 → X₂ 0 ≠ y → (1 + (w / 2) * φ'1) * G₀ ≠ G₀) := by
  intro φ X₁ X₂ L G₀ φ'1
  have h1ε : 0 < 1 + ε := by linarith
  have hrt : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1ε
  have hφ'1_pos : 0 < φ'1 := div_pos hε (mul_pos h1ε hrt)
  have hφ1_pos : 0 < φ 1 := by dsimp only [φ]; positivity
  have hφ_deriv : HasDerivAt φ φ'1 1 := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + ε) (2 * (1 : ℝ)) 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).add_const ε)
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + ε))
        ((2 * (1 : ℝ)) / (2 * Real.sqrt (1 ^ 2 + ε))) 1 :=
      hsq.sqrt (by positivity)
    have hdiv := (hasDerivAt_id (1 : ℝ)).div hsqrt (by positivity)
    refine hdiv.congr_deriv ?_
    dsimp only [φ'1]
    have hrt2 : Real.sqrt (1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt h1ε.le
    simp only [id_eq, one_pow]
    field_simp [h1ε.ne', hrt.ne']
    nlinarith [hrt2]
  have hX1_0 : X₁ 0 = 1 := by simp [X₁]
  have hX1_deriv : HasDerivAt X₁ ((1 / 2) * φ 1) 0 := by
    dsimp only [X₁]
    have h := (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const (φ 1)).const_add 1
    exact h.congr_deriv (by ring)
  have hcomp : HasDerivAt (fun u => φ (X₁ u)) (φ'1 * ((1 / 2) * φ 1)) 0 := by
    have hφ_at : HasDerivAt φ φ'1 (X₁ 0) := by rwa [hX1_0]
    exact hφ_at.comp (0 : ℝ) hX1_deriv
  have hX2_deriv : HasDerivAt X₂ ((1 / 2) * φ 1 + (w / 2) * (φ'1 * ((1 / 2) * φ 1))) 0 :=
    hX1_deriv.add (hcomp.const_mul (w / 2))
  have hL_deriv : HasDerivAt L ((1 + (w / 2) * φ'1) * G₀) 0 := by
    have hsub := hX2_deriv.sub_const y
    have hpow := (hsub.pow 2).const_mul (1 / 2)
    refine hpow.congr_deriv ?_
    dsimp only [G₀]; ring
  refine ⟨hL_deriv, hφ'1_pos, fun hw hres heq => ?_⟩
  have hG0_ne : G₀ ≠ 0 := by
    dsimp only [G₀]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hres)) hφ1_pos.ne'
  have hfac : (w / 2) * φ'1 * G₀ = 0 := by linarith
  have hne : (w / 2) * φ'1 * G₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hw (by norm_num)) hφ'1_pos.ne') hG0_ne
  exact hne hfac

end TheoryLab.NNSubRiemannian.A43AttnPrePost
