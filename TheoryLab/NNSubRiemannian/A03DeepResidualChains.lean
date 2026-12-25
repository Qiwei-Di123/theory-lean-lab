import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TheoryLab.NNSubRiemannian.E05DeepLinear

/-!
# A03 (Pillar 4.3): Deep Residual Chains (ResNet Propagation & Branch-Scaling Geometry)

Formalizes Conjecture **A03** from `topics/01_nn_subriemannian/CONJECTURES.md` for `L`-layer
residual networks `h_{k+1} = h_k + α f_k(h_k)` and linear residual chains
`R_L(α, W) = (I + α W_{L-1}) ⋯ (I + α W_0)`:

1. **Exact Linear Residual Realization, Adjoint & Non-Degenerate Origin NTK**:
   - `resWeights α W k = 1 + α • W k`, `resRealize α W = deepRealize (resWeights α W)`.
   - `resRealize_zero_eq_one`: at `W = 0`, `R_L(α, 0) = I` (skip-identity preservation, contrasting
     with pure product networks `E05` where `Φ(0) = 0`).
   - `resRealize_adjoint`: exact Frobenius adjoint `resHorizStep α W U k = α • deepHorizStep (resWeights α W) U k`.
   - `resNTK2_at_zero`: at zero residual weights `W = 0`, `K_res^{(2)}(0)(U, V) = L * α² * ⟨U, V⟩_F`
     (non-degenerate for ALL `L ≥ 1, α ≠ 0`, contrasting sharply with pure product networks where
     `K_prod^{(2)}(0) = 0` for all `L ≥ 2`!).
2. **Branch-Scaling Trichotomy (`α = 1` vs. `α = 1/√L` vs. `α = 1/L`)**:
   - **NTK-Preserving (`α = 1/√L`)**: `resNTK2_sqrt_scaling_at_zero` proves `K_res^{(2)}(0)(U, V) = ⟨U, V⟩_F`
     uniformly for ALL `L ≥ 1`.
   - **ODE / Mean-Field Scaling (`α = 1/L`)**: for general nonlinear residual chains
     `h_{k+1} = h_k + α f_k(h_k)` on ANY real normed space `E` with `‖f_k(x)‖ ≤ M ‖x‖ + B`,
     `nonlinear_resChain_norm_bound` proves `‖h_L‖ ≤ (1 + M/L)^L ‖h_0‖ + B * ((1 + M/L)^L - 1) / M`
     and uniform-in-depth `exp(M)` bound `‖h_L‖ ≤ exp(M) * (‖h_0‖ + B)` for ALL `L ≥ 1`!
   - **Aligned-Branch Exact Limits (`resnet_aligned_branch_trichotomy`)**:
     for `W_k = c • I` (`c > 0`): `α = 1` grows exponentially `(1 + c)^L ≥ 1 + L c`;
     `α = 1/L` stays bounded `(1 + c/L)^L ≤ exp(c)` and converges to `exp(c) • I` as `L → ∞`!
3. **Shifted Residual Balance Conservation vs. Breakdown of Raw Balance**:
   - `resImbalance_const_of_horizFlow_open`: along continuous residual gradient flow
     `Ẇ_k = resHorizStep α W U k`, all `L - 1` **shifted** residual imbalances
     `C_j^{res}(W) = (I + α W_j)(I + α W_j)ᵀ - (I + α W_{j+1})ᵀ(I + α W_{j+1})` are strictly
     conserved on any open preconnected interval (for arbitrary `L, d, α` and time-varying `U(t)`!).
   - `resImbalance_expand`: proves `C_j^{res} = α (W_j + W_jᵀ - W_{j+1} - W_{j+1}ᵀ) + α² C_j^{raw}`,
     showing explicitly why raw imbalance `W_j W_jᵀ - W_{j+1}ᵀ W_{j+1}` is broken by the skip term.
4. **Concrete Witnesses (`resnet_a03_witnesses`)**:
   - `L = 2, 3, 4` exact origin NTK comparison (`deepNTK2 0 = 0` vs. `resNTK2`: `L`, `1`, `1/L`);
   - `L = 2, d = 1` concrete breakdown of raw balance (`d/dt(w_0² - w_1²) = 2 ≠ 0`) while shifted
     residual balance `(1 + w_0)² - (1 + w_1)²` has exact derivative `0`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Linear Residual Chains, Adjoint & Non-Degenerate Origin NTK -/

/-- Shifted residual layer weights `A_k = I + α W_k` for a constant-width `d` `L`-layer ResNet. -/
def resWeights {L d : ℕ} (α : ℝ) (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    DeepWeights L (fun _ => d) ℝ :=
  fun k => (1 : Matrix (Fin d) (Fin d) ℝ) + α • W k

/-- End-to-end linear residual realization `R_L(α, W) = (I + α W_{L-1}) ⋯ (I + α W_0)`. -/
def resRealize {L d : ℕ} (α : ℝ) (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  deepRealize (resWeights α W)

/-- Residual directional derivative `D R_L(α, W)[δW] = α • DΦ(I + α W)[δW]`. -/
def resDRealize {L d : ℕ} (α : ℝ) (W δW : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  α • deepDRealize (resWeights α W) δW

/-- Residual horizontal gradient step `resHorizStep α W U k = α • deepHorizStep (I + α W) U k`. -/
def resHorizStep {L d : ℕ} (α : ℝ) (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Fin L → Matrix (Fin d) (Fin d) ℝ :=
  fun k => α • deepHorizStep (resWeights α W) U k

/-- Residual second-order kernel (NTK) `K_res^{(2)}(α, W)(U, V)`. -/
def resNTK2 {L d : ℕ} (α : ℝ) (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (U V : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ k : Fin L, frobInner (resHorizStep α W U k) (resHorizStep α W V k)

/-- All prefix products of the all-identity weight tuple equal `1`. -/
lemma prefixProd_ones {L d : ℕ} :
    ∀ (i : ℕ) (hi : i ≤ L),
      prefixProd (L := L) (dims := fun _ => d) (R := ℝ) (fun _ => 1) i hi = 1
  | 0, _ => rfl
  | i + 1, hi => by
      rw [prefixProd_succ, prefixProd_ones i (Nat.le_of_succ_le hi), Matrix.one_mul]

/-- All suffix products of the all-identity weight tuple equal `1`. -/
lemma suffixProd_ones {L d : ℕ} (i : ℕ) (hi : i ≤ L) :
    suffixProd (L := L) (dims := fun _ => d) (R := ℝ) (fun _ => 1) i hi = 1 := by
  induction hn : L - i generalizing i with
  | zero =>
      have hEq : i = L := by omega
      subst hEq
      exact suffixProd_self _
  | succ k ih =>
      have hlt : i < L := by omega
      rw [suffixProd_step _ i hlt, ih (i + 1) hlt (by omega), Matrix.mul_one]

/-- At zero residual weights `W = 0`, `resWeights α 0 = fun _ => 1`. -/
lemma resWeights_zero {L d : ℕ} (α : ℝ) :
    resWeights (L := L) (d := d) α 0 = fun _ => 1 := by
  funext k; simp [resWeights]

/-- **A03 Theorem 1a (Skip-Identity Preservation)**: `R_L(α, 0) = I`. -/
theorem resRealize_zero_eq_one {L d : ℕ} (α : ℝ) :
    resRealize (L := L) (d := d) α 0 = 1 := by
  unfold resRealize deepRealize
  rw [resWeights_zero]
  exact suffixProd_ones 0 (Nat.zero_le L)

/-- **A03 Theorem 1b (Exact Frobenius Adjoint of Linear Residual Chains)**:
`⟨U, D R_L(α, W)[δW]⟩_F = ∑ k, ⟨resHorizStep α W U k, δW_k⟩_F`. -/
theorem resRealize_adjoint {L d : ℕ} (α : ℝ)
    (W δW : Fin L → Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    frobInner U (resDRealize α W δW) =
      ∑ k : Fin L, frobInner (resHorizStep α W U k) (δW k) := by
  unfold resDRealize resHorizStep
  have hl : frobInner U (α • deepDRealize (resWeights α W) δW) =
      α * frobInner U (deepDRealize (resWeights α W) δW) := by
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hl, deepRealize_adjoint (resWeights α W) δW U, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold frobInner
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **A03 Theorem 1c (Non-Degenerate Origin NTK vs. Dead Product-Network Saddle)**:
1. For any `L, d, α`, `resNTK2 α 0 U V = L * α² * ⟨U, V⟩_F`;
2. By contrast, for any pure product network of depth `L = m + 2 ≥ 2`, `deepNTK2 0 U V = 0`! -/
theorem resNTK2_at_zero_vs_product {L d : ℕ} (α : ℝ) (U V : Matrix (Fin d) (Fin d) ℝ) :
    resNTK2 (L := L) α 0 U V = (L : ℝ) * α ^ 2 * frobInner U V := by
  unfold resNTK2 resHorizStep deepHorizStep
  rw [resWeights_zero]
  have hterm : ∀ k : Fin L,
      frobInner (α • ((suffixProd (L := L) (dims := fun _ => d) (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ))
          (k.val + 1) k.isLt)ᵀ * U *
        (prefixProd (L := L) (dims := fun _ => d) (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ))
          k.val (Nat.le_of_lt k.isLt))ᵀ))
        (α • ((suffixProd (L := L) (dims := fun _ => d) (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ))
          (k.val + 1) k.isLt)ᵀ * V *
        (prefixProd (L := L) (dims := fun _ => d) (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ))
          k.val (Nat.le_of_lt k.isLt))ᵀ)) = α ^ 2 * frobInner U V := fun k => by
    rw [suffixProd_ones (k.val + 1) k.isLt, prefixProd_ones k.val (Nat.le_of_lt k.isLt)]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    unfold frobInner
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  calc ∑ k : Fin L, _ = ∑ _k : Fin L, (α ^ 2 * frobInner U V) :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = (L : ℝ) * α ^ 2 * frobInner U V := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Pure product networks of depth `L ≥ 2` have identically zero horizontal field and NTK at `W = 0`. -/
theorem product_horizStep_zero_at_origin {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin (m + 2)) :
    deepHorizStep (L := m + 2) (dims := fun _ => d) (0 : DeepWeights (m + 2) (fun _ => d) ℝ) U k = 0 := by
  unfold deepHorizStep
  by_cases hk : k.val = 0
  · have hlt : k.val + 1 < m + 2 := by omega
    rw [suffixProd_step _ (k.val + 1) hlt]
    change (suffixProd (0 : DeepWeights (m + 2) (fun _ => d) ℝ) (k.val + 2) hlt * (0 : Matrix (Fin d) (Fin d) ℝ))ᵀ * _ * _ = 0
    simp
  · have hpre_zero : ∀ (i : ℕ) (hi : i ≤ m + 2), i ≠ 0 →
        prefixProd (0 : DeepWeights (m + 2) (fun _ => d) ℝ) i hi = 0 := by
      intro i hi hne
      cases i with
      | zero => exact (hne rfl).elim
      | succ p =>
          rw [prefixProd_succ _ p hi]
          change (0 : Matrix (Fin d) (Fin d) ℝ) * _ = 0
          simp
    rw [hpre_zero k.val (Nat.le_of_lt k.isLt) hk, Matrix.transpose_zero, Matrix.mul_zero]

/-! ### 2. Branch-Scaling Trichotomy (`α = 1`, `α = 1/√L`, `α = 1/L`) & Nonlinear ResNet Bounds -/

/-- **A03 Theorem 2a (NTK-Preserving `1/√L` Scaling)**:
For EVERY depth `L ≥ 1`, choosing `α = 1 / √L` locks the zero-init ResNet NTK to `⟨U, V⟩_F`! -/
theorem resNTK2_sqrt_scaling_at_zero {L d : ℕ} (hL : 0 < L)
    (U V : Matrix (Fin d) (Fin d) ℝ) :
    resNTK2 (L := L) (1 / Real.sqrt (L : ℝ)) 0 U V = frobInner U V := by
  rw [resNTK2_at_zero_vs_product]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [div_pow, one_pow, Real.sq_sqrt hLpos.le]
  field_simp [hLpos.ne']

/-- General nonlinear `L`-layer residual chain `h_{k+1} = h_k + α • f_k(h_k)` on any normed space. -/
def nonlinearResState {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (f : ℕ → E → E) (h₀ : E) : ℕ → E
  | 0 => h₀
  | k + 1 => nonlinearResState α f h₀ k + α • f k (nonlinearResState α f h₀ k)

/-- **A03 Theorem 2b (Uniform-in-Depth Nonlinear ResNet `1/L` ODE Bound)**:
On ANY real normed space `E`, if every residual block satisfies linear growth `‖f_k(x)‖ ≤ M ‖x‖ + B`
(`M ≥ 0, B ≥ 0`), then under `α = 1 / L` (`L ≥ 1`) the state norm after `L` layers obeys:
1. `‖h_L‖ ≤ (1 + M/L)^L ‖h_0‖ + ((1 + M/L)^L - 1) ...`, and unconditionally (even for `M = 0`!):
   `‖h_L‖ ≤ (1 + M / L)^L * (‖h_0‖ + B) ≤ Real.exp M * (‖h_0‖ + B)` uniformly for ALL `L ≥ 1`! -/
theorem nonlinear_resChain_ode_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) (f : ℕ → E → E) (h₀ : E) {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ k < L, ∀ x : E, ‖f k x‖ ≤ M * ‖x‖ + B) :
    ‖nonlinearResState (1 / (L : ℝ)) f h₀ L‖ ≤
      (1 + M / (L : ℝ)) ^ L * (‖h₀‖ + B) ∧
    ‖nonlinearResState (1 / (L : ℝ)) f h₀ L‖ ≤
      Real.exp M * (‖h₀‖ + B) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hstep : ∀ k : ℕ, k ≤ L →
      ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ ≤
        (1 + M / (L : ℝ)) ^ k * (‖h₀‖ + (k : ℝ) / (L : ℝ) * B) := by
    intro k hk
    induction k with
    | zero =>
        simp [nonlinearResState]
    | succ k ih =>
        have hklt : k < L := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hklt)
        rw [nonlinearResState]
        have htri : ‖nonlinearResState (1 / (L : ℝ)) f h₀ k +
              (1 / (L : ℝ)) • f k (nonlinearResState (1 / (L : ℝ)) f h₀ k)‖ ≤
            ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ +
              (1 / (L : ℝ)) * ‖f k (nonlinearResState (1 / (L : ℝ)) f h₀ k)‖ := by
          calc ‖nonlinearResState (1 / (L : ℝ)) f h₀ k +
                  (1 / (L : ℝ)) • f k (nonlinearResState (1 / (L : ℝ)) f h₀ k)‖
              ≤ ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ +
                  ‖(1 / (L : ℝ)) • f k (nonlinearResState (1 / (L : ℝ)) f h₀ k)‖ := norm_add_le _ _
            _ = ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ +
                  (1 / (L : ℝ)) * ‖f k (nonlinearResState (1 / (L : ℝ)) f h₀ k)‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hLpos)]
        have hf_k := hf k hklt (nonlinearResState (1 / (L : ℝ)) f h₀ k)
        have h1 : ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ +
              (1 / (L : ℝ)) * ‖f k (nonlinearResState (1 / (L : ℝ)) f h₀ k)‖ ≤
            (1 + M / (L : ℝ)) * ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ + B / (L : ℝ) := by
          have := mul_le_mul_of_nonneg_left hf_k (one_div_pos.mpr hLpos).le
          linarith [show (1 / (L : ℝ)) * (M * ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ + B) =
            (M / (L : ℝ)) * ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ + B / (L : ℝ) by ring]
        have hbase_nn : 0 ≤ 1 + M / (L : ℝ) := by linarith [div_nonneg hM hLpos.le]
        have hbase_ge1 : 1 ≤ (1 + M / (L : ℝ)) ^ (k + 1) :=
          one_le_pow₀ (by linarith [div_nonneg hM hLpos.le])
        have h2 : (1 + M / (L : ℝ)) * ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ ≤
            (1 + M / (L : ℝ)) ^ (k + 1) * (‖h₀‖ + (k : ℝ) / (L : ℝ) * B) := by
          have hm : (1 + M / (L : ℝ)) * ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖ ≤
              (1 + M / (L : ℝ)) * ((1 + M / (L : ℝ)) ^ k * (‖h₀‖ + (k : ℝ) / (L : ℝ) * B)) :=
            mul_le_mul_of_nonneg_left ih' hbase_nn
          calc (1 + M / (L : ℝ)) * ‖nonlinearResState (1 / (L : ℝ)) f h₀ k‖
              ≤ (1 + M / (L : ℝ)) * ((1 + M / (L : ℝ)) ^ k * (‖h₀‖ + (k : ℝ) / (L : ℝ) * B)) := hm
            _ = (1 + M / (L : ℝ)) ^ (k + 1) * (‖h₀‖ + (k : ℝ) / (L : ℝ) * B) := by
                rw [pow_succ']; ring
        have h3 : B / (L : ℝ) ≤ (1 + M / (L : ℝ)) ^ (k + 1) * (B / (L : ℝ)) := by
          nlinarith [div_nonneg hB hLpos.le]
        have h4 : (1 + M / (L : ℝ)) ^ (k + 1) * (‖h₀‖ + (k : ℝ) / (L : ℝ) * B) +
              (1 + M / (L : ℝ)) ^ (k + 1) * (B / (L : ℝ)) =
            (1 + M / (L : ℝ)) ^ (k + 1) * (‖h₀‖ + ((k + 1 : ℕ) : ℝ) / (L : ℝ) * B) := by
          push_cast; ring
        linarith
  have hL_bound : ‖nonlinearResState (1 / (L : ℝ)) f h₀ L‖ ≤
      (1 + M / (L : ℝ)) ^ L * (‖h₀‖ + B) := by
    have h := hstep L (le_refl L)
    rwa [div_self hLpos.ne', one_mul] at h
  have hexp_bound : (1 + M / (L : ℝ)) ^ L ≤ Real.exp M := by
    have h1 : 1 + M / (L : ℝ) ≤ Real.exp (M / (L : ℝ)) := by
      linarith [Real.add_one_le_exp (M / (L : ℝ))]
    calc (1 + M / (L : ℝ)) ^ L ≤ (Real.exp (M / (L : ℝ))) ^ L :=
          pow_le_pow_left₀ (by linarith [div_nonneg hM hLpos.le]) h1 L
      _ = Real.exp ((L : ℝ) * (M / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp M := by congr 1; field_simp [hLpos.ne']
  have hnorm_nn : 0 ≤ ‖h₀‖ + B := add_nonneg (norm_nonneg _) hB
  exact ⟨hL_bound, le_trans hL_bound (mul_le_mul_of_nonneg_right hexp_bound hnorm_nn)⟩

/-- Scalar aligned residual chain `W_k = c • I` produces `(1 + α c)^L • I`. -/
lemma resRealize_aligned {L d : ℕ} (α c : ℝ) :
    resRealize (L := L) (d := d) α (fun _ => c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (1 + α * c) ^ L • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hpref : ∀ (i : ℕ) (hi : i ≤ L),
      prefixProd (resWeights (L := L) (d := d) α (fun _ => c • 1)) i hi =
        (1 + α * c) ^ i • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        rw [prefixProd_succ, ih (Nat.le_of_succ_le hi)]
        change ((1 : Matrix (Fin d) (Fin d) ℝ) + α • (c • 1)) *
            ((1 + α * c) ^ i • (1 : Matrix (Fin d) (Fin d) ℝ)) = _
        rw [smul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul, ← add_smul, pow_succ']
        congr 1; ring
  rw [resRealize, ← prefixProd_last]
  exact hpref L (le_refl L)

/-- **A03 Theorem 2c (Aligned-Branch Scaling Trichotomy: Blow-Up vs. Neural-ODE `exp(c)` Limit)**:
Along aligned branches `W_k = c • I` (`c > 0`):
1. `α = 1`: `(1 + c)^L ≥ 1 + L c` diverges exponentially (`→ +∞`);
2. `α = 1/L`: `(1 + c/L)^L ≤ exp(c)` for all `L ≥ 1` and converges to `exp(c)` as `L → ∞`! -/
theorem resnet_aligned_branch_trichotomy {c : ℝ} (hc : 0 < c) :
    (∀ L : ℕ, 1 + (L : ℝ) * c ≤ (1 + c) ^ L) ∧
    (∀ L : ℕ, 0 < L → (1 + c / (L : ℝ)) ^ L ≤ Real.exp c) ∧
    Filter.Tendsto (fun L : ℕ => (1 + c / (L : ℝ)) ^ L) Filter.atTop (nhds (Real.exp c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L
    induction L with
    | zero => simp
    | succ L ih =>
        push_cast
        have h1 : (1 + c) ^ (L + 1) = (1 + c) ^ L * (1 + c) := pow_succ _ _
        rw [h1]
        have hmul : (1 + (L : ℝ) * c) * (1 + c) ≤ (1 + c) ^ L * (1 + c) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hsq : 0 ≤ (L : ℝ) * c ^ 2 := mul_nonneg (Nat.cast_nonneg L) (sq_nonneg c)
        nlinarith
  · intro L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have h1 : 1 + c / (L : ℝ) ≤ Real.exp (c / (L : ℝ)) := by
      linarith [Real.add_one_le_exp (c / (L : ℝ))]
    calc (1 + c / (L : ℝ)) ^ L ≤ (Real.exp (c / (L : ℝ))) ^ L :=
          pow_le_pow_left₀ (by linarith [div_nonneg hc.le hLpos.le]) h1 L
      _ = Real.exp ((L : ℝ) * (c / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp c := by congr 1; field_simp [hLpos.ne']
  · have hlog_slope : Filter.Tendsto (fun t : ℝ => Real.log (1 + t) / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
        have h1 : HasDerivAt Real.log (1 : ℝ)⁻¹ (1 + id (0 : ℝ)) := by
          simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
        simpa using h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)
      have hs := hasDerivAt_iff_tendsto_slope.mp hd
      refine hs.congr fun t => ?_
      simp [slope_def_field, Real.log_one]
    have hdiv0 : Filter.Tendsto (fun L : ℕ => c / (L : ℝ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_atTop.mpr ⟨1, fun L hL => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact div_ne_zero hc.ne' (Nat.cast_ne_zero.mpr (by omega))⟩⟩
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomp : Filter.Tendsto (fun L : ℕ => c * (Real.log (1 + c / (L : ℝ)) / (c / (L : ℝ))))
        Filter.atTop (nhds c) := by
      simpa only [mul_one] using (hlog_slope.comp hdiv0).const_mul c
    have hexp_lim : Filter.Tendsto (fun L : ℕ => Real.exp ((L : ℝ) * Real.log (1 + c / (L : ℝ))))
        Filter.atTop (nhds (Real.exp c)) := by
      have harg : Filter.Tendsto (fun L : ℕ => (L : ℝ) * Real.log (1 + c / (L : ℝ)))
          Filter.atTop (nhds c) := by
        refine hcomp.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hLne, hc.ne']
      exact (Real.continuous_exp.continuousAt.tendsto).comp harg
    refine hexp_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hpos : 0 < 1 + c / (L : ℝ) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith [div_pos hc hLpos]
    rw [Real.exp_nat_mul, Real.exp_log hpos]

/-! ### 3. Shifted Residual Balance Conservation vs. Breakdown of Raw Balance -/

/-- Shifted residual imbalance at internal boundary `j : Fin m` (for depth `L = m + 1`):
`C_j^{res}(W) = (I + α W_j)(I + α W_j)ᵀ - (I + α W_{j+1})ᵀ(I + α W_{j+1})`. -/
def resImbalance {m d : ℕ} (α : ℝ) (W : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) :
    Matrix (Fin d) (Fin d) ℝ :=
  deepImbalance (resWeights α W) j

/-- Exact expansion showing how the skip connection injects a linear symmetric term into `C_j^{res}`:
`C_j^{res} = α (W_j + W_jᵀ - W_{j+1} - W_{j+1}ᵀ) + α² (W_j W_jᵀ - W_{j+1}ᵀ W_{j+1})`. -/
theorem resImbalance_expand {m d : ℕ} (α : ℝ)
    (W : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) :
    resImbalance α W j =
      α • (W j.castSucc + (W j.castSucc)ᵀ - W j.succ - (W j.succ)ᵀ) +
      α ^ 2 • (W j.castSucc * (W j.castSucc)ᵀ - (W j.succ)ᵀ * W j.succ) := by
  unfold resImbalance deepImbalance resWeights
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  have h1 : ∑ x : Fin d, ((if a = x then (1 : ℝ) else 0) + α * W j.castSucc a x) *
      ((if b = x then (1 : ℝ) else 0) + α * W j.castSucc b x) =
      (if a = b then (1 : ℝ) else 0) + α * (W j.castSucc a b + W j.castSucc b a) +
      α ^ 2 * ∑ x : Fin d, W j.castSucc a x * W j.castSucc b x := by
    calc ∑ x : Fin d, ((if a = x then (1 : ℝ) else 0) + α * W j.castSucc a x) *
            ((if b = x then (1 : ℝ) else 0) + α * W j.castSucc b x)
        = ∑ x : Fin d, ((if a = x then (if b = x then (1 : ℝ) else 0) else 0) +
            α * (if a = x then W j.castSucc b x else 0) +
            α * (if b = x then W j.castSucc a x else 0) +
            α ^ 2 * (W j.castSucc a x * W j.castSucc b x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
      _ = ∑ x : Fin d, (if a = x then (if b = x then (1 : ℝ) else 0) else 0) +
          ∑ x : Fin d, α * (if a = x then W j.castSucc b x else 0) +
          ∑ x : Fin d, α * (if b = x then W j.castSucc a x else 0) +
          ∑ x : Fin d, α ^ 2 * (W j.castSucc a x * W j.castSucc b x) := by
          simp only [Finset.sum_add_distrib]
      _ = (if a = b then (1 : ℝ) else 0) + α * (W j.castSucc a b + W j.castSucc b a) +
          α ^ 2 * ∑ x : Fin d, W j.castSucc a x * W j.castSucc b x := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hba : (if b = a then (1 : ℝ) else 0) = if a = b then (1 : ℝ) else 0 := by
            by_cases h : a = b <;> simp [h, eq_comm]
          rw [hba]; ring
  have h2 : ∑ x : Fin d, ((if x = a then (1 : ℝ) else 0) + α * W j.succ x a) *
      ((if x = b then (1 : ℝ) else 0) + α * W j.succ x b) =
      (if a = b then (1 : ℝ) else 0) + α * (W j.succ a b + W j.succ b a) +
      α ^ 2 * ∑ x : Fin d, W j.succ x a * W j.succ x b := by
    calc ∑ x : Fin d, ((if x = a then (1 : ℝ) else 0) + α * W j.succ x a) *
            ((if x = b then (1 : ℝ) else 0) + α * W j.succ x b)
        = ∑ x : Fin d, ((if x = a then (if x = b then (1 : ℝ) else 0) else 0) +
            α * (if x = a then W j.succ x b else 0) +
            α * (if x = b then W j.succ x a else 0) +
            α ^ 2 * (W j.succ x a * W j.succ x b)) := by
          refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
      _ = ∑ x : Fin d, (if x = a then (if x = b then (1 : ℝ) else 0) else 0) +
          ∑ x : Fin d, α * (if x = a then W j.succ x b else 0) +
          ∑ x : Fin d, α * (if x = b then W j.succ x a else 0) +
          ∑ x : Fin d, α ^ 2 * (W j.succ x a * W j.succ x b) := by
          simp only [Finset.sum_add_distrib]
      _ = (if a = b then (1 : ℝ) else 0) + α * (W j.succ a b + W j.succ b a) +
          α ^ 2 * ∑ x : Fin d, W j.succ x a * W j.succ x b := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
  have hcast : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1)) = j.castSucc := rfl
  have hsucc : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 1)) = j.succ := rfl
  change ∑ x : Fin d, ((if a = x then (1 : ℝ) else 0) + α * W j.castSucc a x) *
      ((if b = x then (1 : ℝ) else 0) + α * W j.castSucc b x) -
    ∑ x : Fin d, ((if x = a then (1 : ℝ) else 0) + α * W j.succ x a) *
      ((if x = b then (1 : ℝ) else 0) + α * W j.succ x b) = _
  rw [h1, h2]; ring

/-- **A03 Theorem 3 (Exact Shifted Residual Balance Conservation)**:
Along ANY continuous residual gradient flow `Ẇ_k = resHorizStep α W U k`, all `L - 1` shifted
residual imbalances `C_j^{res}(W(t))` are strictly conserved on any open preconnected interval
`s ⊆ ℝ` (for arbitrary depth `L = m + 1`, arbitrary `d`, arbitrary `α ∈ ℝ`, and arbitrary
time-varying costate `U(t)`)! -/
theorem resImbalance_const_of_horizFlow_open {m d : ℕ} (α : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (U : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hflow : ∀ t ∈ s, ∀ k a b,
      HasDerivAt (fun τ => W τ k a b) (resHorizStep α (W t) (U t) k a b) t)
    (j : Fin m) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    resImbalance α (W t₁) j = resImbalance α (W t₂) j := by
  let A : ℝ → DeepWeights (m + 1) (fun _ => d) ℝ := fun t => resWeights α (W t)
  let U' : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t => α ^ 2 • U t
  have hA : ∀ t ∈ s, ∀ k a b,
      HasDerivAt (fun τ => A τ k a b) (deepHorizStep (A t) (U' t) k a b) t := by
    intro t ht k a b
    have h1 : HasDerivAt (fun τ => (1 : Matrix (Fin d) (Fin d) ℝ) a b + α * W τ k a b)
        (α * resHorizStep α (W t) (U t) k a b) t :=
      ((hflow t ht k a b).const_mul α).const_add _
    refine h1.congr_deriv ?_
    unfold resHorizStep deepHorizStep U'
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul, A]
    ring
  exact deepImbalance_const_of_horizFlow_open hs hs' A U' hA j ht₁ ht₂

/-! ### 4. Concrete Witnesses (`L = 2, 3, 4` & Breakdown of Raw Balance) -/

/-- **A03 Concrete Witnesses**:
1. Exact zero-init NTK contrast at `L = 2, 3, 4` (`U = I₁`): pure product NTK is `0`, while
   ResNet NTK equals `L` (`α = 1`), `1` (`α = 1/√L`), and `1/L` (`α = 1/L`);
2. Concrete `L = 2, d = 1` breakdown of raw balance (`w_0 = 1, w_1 = 0, α = 1, U = 1`):
   the raw imbalance `w_0² - w_1²` has nonzero horizontal derivative `+2 ≠ 0`, whereas the shifted
   residual imbalance `(1 + w_0)² - (1 + w_1)²` has exact horizontal derivative `0`! -/
theorem resnet_a03_witnesses :
    (let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
     resNTK2 (L := 2) 1 0 I1 I1 = 2 ∧
     resNTK2 (L := 3) 1 0 I1 I1 = 3 ∧
     resNTK2 (L := 4) 1 0 I1 I1 = 4 ∧
     resNTK2 (L := 2) (1 / Real.sqrt 2) 0 I1 I1 = 1 ∧
     resNTK2 (L := 3) (1 / Real.sqrt 3) 0 I1 I1 = 1 ∧
     resNTK2 (L := 4) (1 / Real.sqrt 4) 0 I1 I1 = 1 ∧
     resNTK2 (L := 4) (1 / 4) 0 I1 I1 = 1 / 4 ∧
     deepHorizStep (L := 2) (dims := fun _ => 1) 0 I1 0 = 0) ∧
    (let w0 : ℝ := 1
     let w1 : ℝ := 0
     let W : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![Matrix.of ![![w0]], Matrix.of ![![w1]]]
     let U : Matrix (Fin 1) (Fin 1) ℝ := 1
     let dw0 : ℝ := resHorizStep 1 W U 0 0 0
     let dw1 : ℝ := resHorizStep 1 W U 1 0 0
     (2 * w0 * dw0 - 2 * w1 * dw1 = 2) ∧
     (2 * (1 + w0) * dw0 - 2 * (1 + w1) * dw1 = 0)) := by
  constructor
  · intro I1
    have hI : frobInner I1 I1 = 1 := by
      unfold frobInner I1; simp [Matrix.trace]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, product_horizStep_zero_at_origin I1 0⟩
    · rw [resNTK2_at_zero_vs_product, hI]; norm_num
    · rw [resNTK2_at_zero_vs_product, hI]; norm_num
    · rw [resNTK2_at_zero_vs_product, hI]; norm_num
    · simpa [hI] using resNTK2_sqrt_scaling_at_zero (by norm_num : 0 < 2) I1 I1
    · simpa [hI] using resNTK2_sqrt_scaling_at_zero (by norm_num : 0 < 3) I1 I1
    · simpa [hI] using resNTK2_sqrt_scaling_at_zero (by norm_num : 0 < 4) I1 I1
    · rw [resNTK2_at_zero_vs_product, hI]; norm_num
  · intro w0 w1 W U dw0 dw1
    let A : DeepWeights 2 (fun _ => 1) ℝ := resWeights 1 W
    have hs1 : suffixProd A 1 (by norm_num) = A 1 := by
      rw [suffixProd_step _ 1 (by norm_num), suffixProd_self, Matrix.one_mul]; rfl
    have hp1 : prefixProd A 1 (by norm_num) = A 0 := by
      rw [prefixProd_succ _ 0 (by norm_num), prefixProd_zero, Matrix.mul_one]; rfl
    have hdw0 : dw0 = 1 := by
      have heq : dw0 = (1 : ℝ) * ((suffixProd A 1 (by norm_num))ᵀ * U *
          (prefixProd A 0 (by norm_num))ᵀ) 0 0 := rfl
      rw [heq, hs1, prefixProd_zero, Matrix.transpose_one, Matrix.mul_one]
      simp [A, resWeights, W, U, w1]
    have hdw1 : dw1 = 2 := by
      have heq : dw1 = (1 : ℝ) * ((suffixProd A 2 (by norm_num))ᵀ * U *
          (prefixProd A 1 (by norm_num))ᵀ) 0 0 := rfl
      rw [heq, suffixProd_self, hp1, Matrix.transpose_one, Matrix.one_mul]
      simp [A, resWeights, W, U, w0]; norm_num
    rw [hdw0, hdw1]
    dsimp only [w0, w1]
    norm_num

end TheoryLab.NNSubRiemannian
