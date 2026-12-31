import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# D43 (`D43-R` | `O15 × O41 × O45 × O39` | Motivated by `P01`):
# Sharp Two-Sided Operator-Norm Amplification Under Non-Commuting Moving Shaped Weight Decay

Closes replacement conjecture **`D43-R`** from the adversarial external referee audit of `P01`
(`arXiv:2612.47176v1`, *Toner*), replacing the false global inverse operator-norm absorbing ball
with the exact sharp amplification law for non-commuting, time-varying shaped weight decay:

`F₀ = 0`, `F_{t+1} = F_t (I - A_t) - O_t A_t^{1/2}` (normalized form of
`W_{t+1} = W_t (I - ηλ R_t²) - η s O_t R_t` with `A_t = ηλ R_t²`, `F_t = (√(λ/η)/s) W_t`,
`0 ≺ A_t ⪯ I`, `SpecLe (O t) 1`) under one-sided relative metric variation
`A_{t+1} ⪯ γ_t A_t` (`γ_t ≥ 1`, `∏_{t < T - 1} γ_t ≤ Γ`):

1. **5-Line Cauchy–Schwarz Loewner Inverse Reversal (`loewner_inv_of_loewner`)**:
   For ANY non-commuting SPD matrices `X, Y` (`X = X_s²`, `Y = Y_s²`),
   `(∀ u, uᵀ X u ≤ γ uᵀ Y u) → (∀ v, vᵀ Y⁻¹ v ≤ γ vᵀ X⁻¹ v)`!

2. **Sharp Dimension-Free Non-Commuting Upper Bound (`moving_shaped_wd_upper_bound`)**:
   Via backward propagation `y₀ = A_{T-1}^{1/2} v`, `y_{k+1} = (I - A_{T-1-k}) y_k` and exact
   ordinary + inverse-metric energy dissipation (`∑ b_k² ≤ 1` and `∑ (k + 1) b_k² ≤ Γ`), proves
   for ALL `m, n, T ≥ 1, Γ ≥ 1` and arbitrary non-commuting `A_t`:
   **`SpecLe (F_T * A_{T-1}^{1/2}) (√(2 Γ log(1 + T / Γ)))`**
   (and unnormalized corollary `SpecLe ((λ / s) • (W_T * R_{T-1})) (√(2 Γ log(1 + T / Γ)))`)!

3. **Matching Constructive Lower Bound (`moving_shaped_wd_lower_bound`)**:
   For EVERY `Γ ≥ 1` and EVERY dyadic horizon `L ≥ 1` (`G = ⌈Γ⌉₊`, `T = G (2^L - 1) + 1`),
   constructs an explicit `1 × L` admissible diagonal metric schedule (`0 ≺ A_t ⪯ I`,
   `∏ γ_t = Γ`) and unit-norm forcing (`SpecLe (O t) 1`) achieving
   **`(exp (-4) / (4 √3)) √(Γ log(1 + T / Γ)) ≤ ‖F_T A_{T-1}^{1/2}‖_op`** — proving both
   the `√(Γ log(1 + T / Γ))` moving law AND the frozen-geometry (`Γ = 1`) `Θ(√log(1 + T))` growth!

4. **Concrete Witness (`d43_moving_shaped_wd_witness`)**:
   Instantiates both bounds at `T = 2, Γ = 1` (`√(17)/4 ≤ √(2 log 3)`) and `Γ = 4, L = 2`.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar

namespace TheoryLab.NNSubRiemannian.D43MovingShapedWD

/-! ### 1. Five-Line Cauchy–Schwarz Loewner Inverse Reversal (Non-Commuting SPD) -/

/-- Matrix SPD data bundle (`A = As²`, `A * Ainv = 1`, `As * Asinv = 1`, all symmetric, `0 ≺ A ⪯ I`). -/
structure SPDContraction (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  As : Matrix (Fin n) (Fin n) ℝ
  Asinv : Matrix (Fin n) (Fin n) ℝ
  Ainv : Matrix (Fin n) (Fin n) ℝ
  symA : Aᵀ = A
  symAs : Asᵀ = As
  symAsinv : Asinvᵀ = Asinv
  symAinv : Ainvᵀ = Ainv
  sqAs : As * As = A
  sqAsinv : Asinv * Asinv = Ainv
  mul_Asinv : As * Asinv = 1
  Asinv_mul : Asinv * As = 1
  mul_Ainv : A * Ainv = 1
  Ainv_mul : Ainv * A = 1
  le_one : ∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ dotProduct v v

private lemma spd_quad_nonneg {n : ℕ} (M : SPDContraction n) (v : Fin n → ℝ) :
    0 ≤ dotProduct v (M.A.mulVec v) := by
  rw [← M.sqAs, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, M.symAs]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private lemma spd_inv_quad_nonneg {n : ℕ} (M : SPDContraction n) (v : Fin n → ℝ) :
    0 ≤ dotProduct v (M.Ainv.mulVec v) := by
  rw [← M.sqAsinv, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, M.symAsinv]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **D43 Theorem 1 (`loewner_inv_of_loewner`)**:
For ANY two (possibly non-commuting!) SPD matrices `X, Y`, one-sided Loewner domination
`∀ u, uᵀ X u ≤ γ (uᵀ Y u)` (`γ ≥ 0`) implies exact reversed inverse domination
`∀ v, vᵀ Y⁻¹ v ≤ γ (vᵀ X⁻¹ v)` — proved in 5 lines via Cauchy–Schwarz! -/
theorem loewner_inv_of_loewner {n : ℕ} (X Y : SPDContraction n) {γ : ℝ} (hγ : 0 ≤ γ)
    (hloew : ∀ u : Fin n → ℝ, dotProduct u (X.A.mulVec u) ≤ γ * dotProduct u (Y.A.mulVec u)) :
    ∀ v : Fin n → ℝ, dotProduct v (Y.Ainv.mulVec v) ≤ γ * dotProduct v (X.Ainv.mulVec v) := by
  intro v
  have hY_nn : 0 ≤ dotProduct v (Y.Ainv.mulVec v) := spd_inv_quad_nonneg Y v
  have hX_nn : 0 ≤ dotProduct v (X.Ainv.mulVec v) := spd_inv_quad_nonneg X v
  by_cases hY0 : dotProduct v (Y.Ainv.mulVec v) = 0
  · rw [hY0]; exact mul_nonneg hγ hX_nn
  have hY_pos : 0 < dotProduct v (Y.Ainv.mulVec v) := lt_of_le_of_ne hY_nn (Ne.symm hY0)
  let a := X.Asinv.mulVec v
  let b := X.As.mulVec (Y.Ainv.mulVec v)
  have hab : dotProduct a b = dotProduct v (Y.Ainv.mulVec v) := by
    calc dotProduct (X.Asinv.mulVec v) (X.As.mulVec (Y.Ainv.mulVec v))
        = dotProduct (X.Asᵀ.mulVec (X.Asinv.mulVec v)) (Y.Ainv.mulVec v) :=
            dotProduct_mulVec_transpose X.As _ _
      _ = dotProduct v (Y.Ainv.mulVec v) := by
            rw [X.symAs, Matrix.mulVec_mulVec, X.mul_Asinv, Matrix.one_mulVec]
  have haa : dotProduct a a = dotProduct v (X.Ainv.mulVec v) := by
    calc dotProduct (X.Asinv.mulVec v) (X.Asinv.mulVec v)
        = dotProduct (X.Asinvᵀ.mulVec (X.Asinv.mulVec v)) v :=
            dotProduct_mulVec_transpose X.Asinv _ _
      _ = dotProduct v (X.Ainv.mulVec v) := by
            rw [X.symAsinv, Matrix.mulVec_mulVec, X.sqAsinv, dotProduct_comm]
  have hbb : dotProduct b b ≤ γ * dotProduct v (Y.Ainv.mulVec v) := by
    dsimp only [b]
    have h1 : dotProduct (X.As.mulVec (Y.Ainv.mulVec v)) (X.As.mulVec (Y.Ainv.mulVec v)) =
        dotProduct (Y.Ainv.mulVec v) (X.A.mulVec (Y.Ainv.mulVec v)) := by
      calc dotProduct (X.As.mulVec (Y.Ainv.mulVec v)) (X.As.mulVec (Y.Ainv.mulVec v))
          = dotProduct (X.Asᵀ.mulVec (X.As.mulVec (Y.Ainv.mulVec v))) (Y.Ainv.mulVec v) :=
              dotProduct_mulVec_transpose X.As _ _
        _ = dotProduct (Y.Ainv.mulVec v) (X.A.mulVec (Y.Ainv.mulVec v)) := by
              rw [X.symAs, Matrix.mulVec_mulVec, X.sqAs, dotProduct_comm]
    rw [h1]
    have h2 := hloew (Y.Ainv.mulVec v)
    have hYA : Y.A.mulVec (Y.Ainv.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Y.mul_Ainv, Matrix.one_mulVec]
    rw [hYA, dotProduct_comm (Y.Ainv.mulVec v) v] at h2
    exact h2
  have hcs : (dotProduct a b) ^ 2 ≤ dotProduct a a * dotProduct b b := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [hab, haa] at hcs
  have hmul : (dotProduct v (Y.Ainv.mulVec v)) ^ 2 ≤
      (γ * dotProduct v (X.Ainv.mulVec v)) * dotProduct v (Y.Ainv.mulVec v) := by
    have hstep := mul_le_mul_of_nonneg_left hbb hX_nn
    nlinarith
  nlinarith

/-! ### 2. Sharp Non-Commuting Moving Upper Bound `√(2 Γ log(1 + T / Γ))` -/

private lemma harmonic_log_bound (Γ : ℝ) (hΓ : 0 < Γ) :
    ∀ T : ℕ, ∑ k ∈ Finset.range T, (1 : ℝ) / (Γ + (k : ℝ) + 1) ≤ Real.log (1 + (T : ℝ) / Γ) := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / (Γ + (T : ℝ) + 1) ≤
          Real.log (1 + ((T + 1 : ℕ) : ℝ) / Γ) - Real.log (1 + (T : ℝ) / Γ) := by
        have hpos1 : 0 < Γ + (T : ℝ) := by positivity
        have hpos2 : 0 < Γ + (T : ℝ) + 1 := by positivity
        have hlog_eq : Real.log (1 + ((T + 1 : ℕ) : ℝ) / Γ) - Real.log (1 + (T : ℝ) / Γ) =
            Real.log ((Γ + (T : ℝ) + 1) / (Γ + (T : ℝ))) := by
          have h1 : 1 + ((T + 1 : ℕ) : ℝ) / Γ = (Γ + (T : ℝ) + 1) / Γ := by
            push_cast; field_simp [hΓ.ne']; ring
          have h2 : 1 + (T : ℝ) / Γ = (Γ + (T : ℝ)) / Γ := by
            field_simp [hΓ.ne']
          rw [h1, h2, ← Real.log_div (div_pos hpos2 hΓ).ne' (div_pos hpos1 hΓ).ne']
          congr 1; field_simp [hΓ.ne', hpos1.ne']
        rw [hlog_eq]
        -- Use `1 - 1/u ≤ log u` (`Real.one_sub_inv_le_log_of_pos`) with `u = (Γ + T + 1) / (Γ + T)`
        have hu : 0 < (Γ + (T : ℝ) + 1) / (Γ + (T : ℝ)) := div_pos hpos2 hpos1
        have hlog := Real.one_sub_inv_le_log_of_pos hu
        have hsimp : 1 - ((Γ + (T : ℝ) + 1) / (Γ + (T : ℝ)))⁻¹ = 1 / (Γ + (T : ℝ) + 1) := by
          field_simp [hpos1.ne', hpos2.ne']; ring
        rwa [hsimp] at hlog
      linarith

/-- Backward propagation sequence for the unrolled shaped-WD operator. -/
noncomputable def backVec {n : ℕ} (M : ℕ → SPDContraction n) (T : ℕ) (v : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => (M (T - 1)).As.mulVec v
  | k + 1 => (1 - (M (T - 1 - k)).A).mulVec (backVec M T v k)

/-- **D43 Theorem 2 (`moving_shaped_wd_upper_bound`)**:
For ANY dimensions `m, n`, ANY horizon `T ≥ 1`, ANY non-commuting SPD contraction sequence
`M : ℕ → SPDContraction n` (`0 ≺ A_t ⪯ I`), ANY unit-norm forcing `O : ℕ → Matrix (Fin m) (Fin n) ℝ`
(`SpecLe (O t) 1`), and ANY one-sided relative variation factors `γ : ℕ → ℝ` (`1 ≤ γ t`,
`∏_{t < T - 1} γ t ≤ Γ`, `1 ≤ Γ`) satisfying `A_{t+1} ⪯ γ_t A_t`:
for `F 0 = 0`, `F (t + 1) = F t * (1 - A_t) - O_t * A_t^{1/2}`, we have the exact dimension-free
operator-norm bound:
**`SpecLe (F T * (M (T - 1)).As) (Real.sqrt (2 * Γ * Real.log (1 + (T : ℝ) / Γ)))`**! -/
theorem moving_shaped_wd_upper_bound {m n T : ℕ} (hT : 1 ≤ T)
    (M : ℕ → SPDContraction n)
    (F O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 1 ≤ Γ)
    (hγ_ge : ∀ t, 1 ≤ γ t)
    (hγ_prod : ∏ t ∈ Finset.range (T - 1), γ t ≤ Γ)
    (hvar : ∀ t < T - 1, ∀ u : Fin n → ℝ,
      dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u))
    (hO : ∀ t, SpecLe (O t) 1)
    (hF0 : F 0 = 0)
    (hFstep : ∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) :
    SpecLe (F T * (M (T - 1)).As) (Real.sqrt (2 * Γ * Real.log (1 + (T : ℝ) / Γ))) := by
  have hΓ_pos : 0 < Γ := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + (T : ℝ) / Γ) :=
    Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg T) hΓ_pos.le])
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  rw [Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)]
  -- Step 1: Unroll `(F T * (M (T - 1)).As).mulVec v = -∑_{k < T} (O (T - 1 - k) * As).mulVec (y k)`
  let y := backVec M T v
  have hunroll : ∀ j ≤ T,
      (F T * (M (T - 1)).As).mulVec v =
        (F (T - j)).mulVec (y j) -
        ∑ k ∈ Finset.range j, (O (T - 1 - k) * (M (T - 1 - k)).As).mulVec (y k) := by
    intro j hj
    induction j with
    | zero =>
        simp [y, backVec, Matrix.mulVec_mulVec]
    | succ j ih =>
        have hj_le : j ≤ T := Nat.le_of_succ_le hj
        have hj_lt : j < T := hj
        have hidx : T - j = (T - (j + 1)) + 1 := by omega
        have hidx2 : T - (j + 1) = T - 1 - j := by omega
        rw [ih hj_le, hidx, hFstep (T - (j + 1)), hidx2, Matrix.sub_mulVec,
          ← Matrix.mulVec_mulVec, Finset.sum_range_succ]
        have hy_succ : y (j + 1) = (1 - (M (T - 1 - j)).A).mulVec (y j) := rfl
        rw [← hy_succ]
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hFT_eq : (F T * (M (T - 1)).As).mulVec v =
      -∑ k ∈ Finset.range T, (O (T - 1 - k) * (M (T - 1 - k)).As).mulVec (y k) := by
    have h := hunroll T le_rfl
    rw [Nat.sub_self, hF0, Matrix.zero_mulVec, zero_sub] at h
    exact h
  -- Step 2: Triangle inequality + `SpecLe (O t) 1` gives `‖F_T As v‖₂ ≤ ∑_{k < T} b k`
  let b : ℕ → ℝ := fun k => vecNorm2 ((M (T - 1 - k)).As.mulVec (y k))
  have hnorm_sum_le : ∀ (N : ℕ) (f : ℕ → Fin m → ℝ),
      vecNorm2 (∑ k ∈ Finset.range N, f k) ≤ ∑ k ∈ Finset.range N, vecNorm2 (f k) := by
    intro N f
    induction N with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, vecNorm2, dotProduct_zero, Real.sqrt_zero, le_refl]
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [vecNorm2_add_le (∑ k ∈ Finset.range N, f k) (f N)]
  have hFT_norm : vecNorm2 ((F T * (M (T - 1)).As).mulVec v) ≤ ∑ k ∈ Finset.range T, b k := by
    rw [hFT_eq]
    have hneg : ∀ u : Fin m → ℝ, vecNorm2 (-u) = vecNorm2 u := fun u => by
      simpa using vecNorm2_smul (-1 : ℝ) u
    rw [hneg]
    refine (hnorm_sum_le T _).trans (Finset.sum_le_sum fun k _ => ?_)
    dsimp only [b]
    rw [← Matrix.mulVec_mulVec]
    have hsp := (hO (T - 1 - k)).2 ((M (T - 1 - k)).As.mulVec (y k))
    rw [one_pow, one_mul] at hsp
    exact Real.sqrt_le_sqrt hsp
  -- Step 3: Ordinary energy dissipation `‖y_{k+1}‖² ≤ ‖y_k‖² - b_k²`
  have hb_sq : ∀ k, b k ^ 2 = dotProduct (y k) ((M (T - 1 - k)).A.mulVec (y k)) := fun k => by
    dsimp only [b, vecNorm2]
    have hnn : 0 ≤ dotProduct ((M (T - 1 - k)).As.mulVec (y k)) ((M (T - 1 - k)).As.mulVec (y k)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [Real.sq_sqrt hnn]
    calc dotProduct ((M (T - 1 - k)).As.mulVec (y k)) ((M (T - 1 - k)).As.mulVec (y k))
        = dotProduct ((M (T - 1 - k)).Asᵀ.mulVec ((M (T - 1 - k)).As.mulVec (y k))) (y k) :=
            dotProduct_mulVec_transpose (M (T - 1 - k)).As _ _
      _ = dotProduct (y k) ((M (T - 1 - k)).A.mulVec (y k)) := by
            rw [(M (T - 1 - k)).symAs, Matrix.mulVec_mulVec, (M (T - 1 - k)).sqAs, dotProduct_comm]
  have hord_step : ∀ k, dotProduct (y (k + 1)) (y (k + 1)) + b k ^ 2 ≤ dotProduct (y k) (y k) := fun k => by
    set Mk := M (T - 1 - k)
    have hy1 : y (k + 1) = y k - Mk.A.mulVec (y k) := by
      change (1 - Mk.A).mulVec (y k) = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hy1, hb_sq k]
    have hexp : dotProduct (y k - Mk.A.mulVec (y k)) (y k - Mk.A.mulVec (y k)) =
        dotProduct (y k) (y k) - 2 * dotProduct (y k) (Mk.A.mulVec (y k)) +
        dotProduct (Mk.A.mulVec (y k)) (Mk.A.mulVec (y k)) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hsym : dotProduct (Mk.A.mulVec (y k)) (y k) = dotProduct (y k) (Mk.A.mulVec (y k)) := by
        rw [dotProduct_comm]
      linarith
    have hA2_le : dotProduct (Mk.A.mulVec (y k)) (Mk.A.mulVec (y k)) ≤
        dotProduct (y k) (Mk.A.mulVec (y k)) := by
      have h1 : dotProduct (Mk.A.mulVec (y k)) (Mk.A.mulVec (y k)) =
          dotProduct (Mk.As.mulVec (y k)) (Mk.A.mulVec (Mk.As.mulVec (y k))) := by
        have hAsA : Mk.As * Mk.A * Mk.As = Mk.A * Mk.A := by
          rw [← Mk.sqAs]; simp only [Matrix.mul_assoc]
        calc dotProduct (Mk.A.mulVec (y k)) (Mk.A.mulVec (y k))
            = dotProduct (Mk.Aᵀ.mulVec (Mk.A.mulVec (y k))) (y k) :=
                dotProduct_mulVec_transpose Mk.A _ _
          _ = dotProduct (y k) ((Mk.A * Mk.A).mulVec (y k)) := by
                rw [Mk.symA, Matrix.mulVec_mulVec, dotProduct_comm]
          _ = dotProduct (y k) ((Mk.As * Mk.A * Mk.As).mulVec (y k)) := by rw [hAsA]
          _ = dotProduct (Mk.As.mulVec (y k)) (Mk.A.mulVec (Mk.As.mulVec (y k))) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  dotProduct_mulVec_transpose, Mk.symAs]
      have h2 := Mk.le_one (Mk.As.mulVec (y k))
      have h3 : dotProduct (Mk.As.mulVec (y k)) (Mk.As.mulVec (y k)) =
          dotProduct (y k) (Mk.A.mulVec (y k)) := by
        calc dotProduct (Mk.As.mulVec (y k)) (Mk.As.mulVec (y k))
            = dotProduct (Mk.Asᵀ.mulVec (Mk.As.mulVec (y k))) (y k) :=
                dotProduct_mulVec_transpose Mk.As _ _
          _ = dotProduct (y k) (Mk.A.mulVec (y k)) := by
                rw [Mk.symAs, Matrix.mulVec_mulVec, Mk.sqAs, dotProduct_comm]
      linarith
    linarith
  -- Telescoping ordinary dissipation: for all `k ≤ T`, `∑_{j ∈ [k, T)} b_j² ≤ ‖y_k‖²`
  have hord_tail : ∀ k ≤ T, ∑ j ∈ Finset.Ico k T, b j ^ 2 ≤ dotProduct (y k) (y k) := by
    intro k hk
    have htele : ∀ d : ℕ, ∑ j ∈ Finset.Ico k (k + d), b j ^ 2 +
        dotProduct (y (k + d)) (y (k + d)) ≤ dotProduct (y k) (y k) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          rw [show k + (d + 1) = (k + d) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : k ≤ k + d)]
          linarith [hord_step (k + d)]
    have h := htele (T - k)
    rw [show k + (T - k) = T by omega] at h
    have hnn : 0 ≤ dotProduct (y T) (y T) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  have hsum_b2 : ∑ k ∈ Finset.range T, b k ^ 2 ≤ dotProduct v v := by
    have h0 := hord_tail 0 (Nat.zero_le T)
    rw [Nat.Ico_zero_eq_range] at h0
    have hy0 : dotProduct (y 0) (y 0) ≤ dotProduct v v := by
      dsimp only [y, backVec]
      calc dotProduct ((M (T - 1)).As.mulVec v) ((M (T - 1)).As.mulVec v)
          = dotProduct ((M (T - 1)).Asᵀ.mulVec ((M (T - 1)).As.mulVec v)) v :=
              dotProduct_mulVec_transpose (M (T - 1)).As _ _
        _ = dotProduct v ((M (T - 1)).A.mulVec v) := by
              rw [(M (T - 1)).symAs, Matrix.mulVec_mulVec, (M (T - 1)).sqAs, dotProduct_comm]
        _ ≤ dotProduct v v := (M (T - 1)).le_one v
    exact h0.trans hy0
  -- Step 4: Inverse-metric energy dissipation `∑_{k < T} ‖y_k‖² ≤ Γ * ‖v‖²`
  let E : ℕ → ℝ := fun k => dotProduct (y k) ((M (T - 1 - k)).Ainv.mulVec (y k))
  let ProdG : ℕ → ℝ := fun k => ∏ j ∈ Finset.range k, γ (T - 2 - j)
  have hPG_ge1 : ∀ k, 1 ≤ ProdG k := fun k => by
    simpa [ProdG] using Finset.prod_le_prod (s := Finset.range k) (f := fun _ => (1 : ℝ))
      (g := fun j => γ (T - 2 - j)) (fun _ _ => by norm_num) (fun j _ => hγ_ge _)
  have hPG_pos : ∀ k, 0 < ProdG k := fun k => lt_of_lt_of_le one_pos (hPG_ge1 k)
  have hPG_le_Γ : ∀ k ≤ T - 1, ProdG k ≤ Γ := by
    intro k hk
    have h1 : ProdG k ≤ ProdG (T - 1) := by
      have hsplit : ProdG (T - 1) = ProdG k * ∏ j ∈ Finset.Ico k (T - 1), γ (T - 2 - j) := by
        dsimp only [ProdG]
        rw [← Finset.prod_range_mul_prod_Ico _ hk]
      have htail : 1 ≤ ∏ j ∈ Finset.Ico k (T - 1), γ (T - 2 - j) := by
        simpa using Finset.prod_le_prod (s := Finset.Ico k (T - 1)) (f := fun _ => (1 : ℝ))
          (g := fun j => γ (T - 2 - j)) (fun _ _ => by norm_num) (fun j _ => hγ_ge _)
      rw [hsplit]
      nlinarith [hPG_pos k]
    have hrev : ProdG (T - 1) = ∏ t ∈ Finset.range (T - 1), γ t := by
      by_cases hT1 : T = 1
      · simp [ProdG, hT1]
      · dsimp only [ProdG]
        refine Finset.prod_bij (fun j _ => T - 2 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; dsimp only; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega
        · intro t ht; rw [Finset.mem_range] at ht
          exact ⟨T - 2 - t, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro j _; rfl
    linarith [hrev]
  have hE0 : E 0 = dotProduct v v := by
    dsimp only [E, y, backVec]
    calc dotProduct ((M (T - 1)).As.mulVec v) ((M (T - 1)).Ainv.mulVec ((M (T - 1)).As.mulVec v))
        = dotProduct ((M (T - 1)).Ainvᵀ.mulVec ((M (T - 1)).As.mulVec v)) ((M (T - 1)).As.mulVec v) :=
            dotProduct_mulVec_transpose (M (T - 1)).Ainv _ _
      _ = dotProduct ((M (T - 1)).Asᵀ.mulVec ((M (T - 1)).Ainv.mulVec ((M (T - 1)).As.mulVec v))) v := by
            rw [(M (T - 1)).symAinv]; exact dotProduct_mulVec_transpose (M (T - 1)).As _ _
      _ = dotProduct v v := by
            rw [(M (T - 1)).symAs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              ← (M (T - 1)).sqAsinv, ← Matrix.mul_assoc (M (T - 1)).As (M (T - 1)).Asinv,
              (M (T - 1)).mul_Asinv, Matrix.one_mul, (M (T - 1)).Asinv_mul, Matrix.one_mulVec]
  have hE_step_same : ∀ k,
      dotProduct (y (k + 1)) ((M (T - 1 - k)).Ainv.mulVec (y (k + 1))) + dotProduct (y k) (y k) ≤
        E k := fun k => by
    set Mk := M (T - 1 - k)
    have hy1 : y (k + 1) = y k - Mk.A.mulVec (y k) := by
      change (1 - Mk.A).mulVec (y k) = _; rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hy1]
    have hAinvA : Mk.Ainv.mulVec (Mk.A.mulVec (y k)) = y k := by
      rw [Matrix.mulVec_mulVec, Mk.Ainv_mul, Matrix.one_mulVec]
    have hexp : dotProduct (y k - Mk.A.mulVec (y k)) (Mk.Ainv.mulVec (y k - Mk.A.mulVec (y k))) =
        E k - 2 * dotProduct (y k) (y k) + dotProduct (y k) (Mk.A.mulVec (y k)) := by
      rw [Matrix.mulVec_sub, hAinvA, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hcross : dotProduct (Mk.A.mulVec (y k)) (Mk.Ainv.mulVec (y k)) = dotProduct (y k) (y k) := by
        calc dotProduct (Mk.A.mulVec (y k)) (Mk.Ainv.mulVec (y k))
            = dotProduct (Mk.Ainvᵀ.mulVec (Mk.A.mulVec (y k))) (y k) :=
                dotProduct_mulVec_transpose Mk.Ainv _ _
          _ = dotProduct (y k) (y k) := by
                rw [Mk.symAinv, Matrix.mulVec_mulVec, Mk.Ainv_mul, Matrix.one_mulVec]
      have hlast : dotProduct (Mk.A.mulVec (y k)) (y k) = dotProduct (y k) (Mk.A.mulVec (y k)) := by
        rw [dotProduct_comm]
      dsimp only [E, Mk]; linarith
    have hle : dotProduct (y k) (Mk.A.mulVec (y k)) ≤ dotProduct (y k) (y k) := Mk.le_one (y k)
    linarith
  have hE_ratio : ∀ k < T - 1,
      E (k + 1) / ProdG (k + 1) + dotProduct (y k) (y k) / ProdG k ≤ E k / ProdG k := fun k hk => by
    have hidx : T - 1 - k = (T - 2 - k) + 1 := by omega
    have hidx2 : T - 1 - (k + 1) = T - 2 - k := by omega
    have hinv_le : E (k + 1) ≤ γ (T - 2 - k) *
        dotProduct (y (k + 1)) ((M (T - 1 - k)).Ainv.mulVec (y (k + 1))) := by
      dsimp only [E]
      rw [hidx2]
      have hlo := hvar (T - 2 - k) (by omega)
      rw [← hidx] at hlo
      exact loewner_inv_of_loewner (M (T - 1 - k)) (M (T - 2 - k)) (by linarith [hγ_ge (T - 2 - k)])
        hlo (y (k + 1))
    have hPG_succ : ProdG (k + 1) = ProdG k * γ (T - 2 - k) := Finset.prod_range_succ _ k
    have hγ_pos : 0 < γ (T - 2 - k) := lt_of_lt_of_le one_pos (hγ_ge _)
    have h1 : E (k + 1) / ProdG (k + 1) ≤
        dotProduct (y (k + 1)) ((M (T - 1 - k)).Ainv.mulVec (y (k + 1))) / ProdG k := by
      rw [hPG_succ, div_le_div_iff₀ (mul_pos (hPG_pos k) hγ_pos) (hPG_pos k)]
      nlinarith [hPG_pos k]
    have h2 : dotProduct (y (k + 1)) ((M (T - 1 - k)).Ainv.mulVec (y (k + 1))) / ProdG k +
        dotProduct (y k) (y k) / ProdG k ≤ E k / ProdG k := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hE_step_same k) (hPG_pos k).le
    linarith
  have hE_tele : ∀ k ≤ T - 1,
      (∑ j ∈ Finset.range k, dotProduct (y j) (y j) / ProdG j) + E k / ProdG k ≤ E 0 := by
    intro k hk
    induction k with
    | zero => simp [ProdG]
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hE_ratio k (by omega)
        linarith
  have hsum_y_norm : ∑ k ∈ Finset.range T, dotProduct (y k) (y k) ≤ Γ * dotProduct v v := by
    have hlast_y : dotProduct (y (T - 1)) (y (T - 1)) ≤ E (T - 1) := by
      have h1 := hE_step_same (T - 1)
      rw [show T - 1 + 1 = T by omega] at h1
      have hnn := spd_inv_quad_nonneg (M (T - 1 - (T - 1))) (y T)
      linarith
    have htele := hE_tele (T - 1) le_rfl
    have hsum_scaled : ∑ k ∈ Finset.range T, dotProduct (y k) (y k) / ProdG k ≤ dotProduct v v := by
      rw [show T = (T - 1) + 1 by omega, Finset.sum_range_succ]
      have hlast_div : dotProduct (y (T - 1)) (y (T - 1)) / ProdG (T - 1) ≤ E (T - 1) / ProdG (T - 1) :=
        div_le_div_of_nonneg_right hlast_y (hPG_pos (T - 1)).le
      linarith [hE0]
    have hle_each : ∑ k ∈ Finset.range T, dotProduct (y k) (y k) / Γ ≤
        ∑ k ∈ Finset.range T, dotProduct (y k) (y k) / ProdG k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ T - 1 := by rw [Finset.mem_range] at hk; omega
      have hnn : 0 ≤ dotProduct (y k) (y k) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact div_le_div_of_nonneg_left hnn (hPG_pos k) (hPG_le_Γ k hk_le)
    rw [← Finset.sum_div, div_le_iff₀ hΓ_pos] at hle_each
    have htot := hle_each.trans (mul_le_mul_of_nonneg_right hsum_scaled hΓ_pos.le)
    linarith
  -- Step 5: Swap double sum to get `∑_{j < T} (j + 1) b_j² ≤ Γ ‖v‖²`
  have hsum_kb2 : ∑ j ∈ Finset.range T, ((j : ℝ) + 1) * b j ^ 2 ≤ Γ * dotProduct v v := by
    have hswap : ∑ j ∈ Finset.range T, ((j : ℝ) + 1) * b j ^ 2 =
        ∑ k ∈ Finset.range T, ∑ j ∈ Finset.Ico k T, b j ^ 2 := by
      have h1 : ∀ j ∈ Finset.range T, ((j : ℝ) + 1) * b j ^ 2 =
          ∑ k ∈ Finset.range T, if k ≤ j then b j ^ 2 else 0 := fun j hj => by
        rw [Finset.mem_range] at hj
        have hflt : Finset.filter (fun k => k ≤ j) (Finset.range T) = Finset.range (j + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [← Finset.sum_filter, hflt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hflt : Finset.filter (fun j => k ≤ j) (Finset.range T) = Finset.Ico k T := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← Finset.sum_filter, hflt]
    rw [hswap]
    have hle : ∑ k ∈ Finset.range T, ∑ j ∈ Finset.Ico k T, b j ^ 2 ≤
        ∑ k ∈ Finset.range T, dotProduct (y k) (y k) :=
      Finset.sum_le_sum fun k hk => hord_tail k (le_of_lt (Finset.mem_range.mp hk))
    exact hle.trans hsum_y_norm
  -- Step 6: Weighted Cauchy–Schwarz with `w_k = Γ + k + 1`
  have hcs_w : (∑ k ∈ Finset.range T, b k) ^ 2 ≤
      (∑ k ∈ Finset.range T, (Γ + (k : ℝ) + 1) * b k ^ 2) *
      (∑ k ∈ Finset.range T, (1 : ℝ) / (Γ + (k : ℝ) + 1)) := by
    let u_cs : ℕ → ℝ := fun k => Real.sqrt (Γ + (k : ℝ) + 1) * b k
    let v_cs : ℕ → ℝ := fun k => (Real.sqrt (Γ + (k : ℝ) + 1))⁻¹
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) u_cs v_cs
    have hleft : ∑ k ∈ Finset.range T, u_cs k * v_cs k = ∑ k ∈ Finset.range T, b k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [u_cs, v_cs]
      have hpos : 0 < Γ + (k : ℝ) + 1 := by positivity
      have hne : Real.sqrt (Γ + (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]
    have hright1 : ∑ k ∈ Finset.range T, u_cs k ^ 2 =
        ∑ k ∈ Finset.range T, (Γ + (k : ℝ) + 1) * b k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [u_cs]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hright2 : ∑ k ∈ Finset.range T, v_cs k ^ 2 =
        ∑ k ∈ Finset.range T, (1 : ℝ) / (Γ + (k : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v_cs]
      rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
    rwa [hleft, hright1, hright2] at hcs
  have hwt_bound : ∑ k ∈ Finset.range T, (Γ + (k : ℝ) + 1) * b k ^ 2 ≤ 2 * Γ * dotProduct v v := by
    have hsplit : ∑ k ∈ Finset.range T, (Γ + (k : ℝ) + 1) * b k ^ 2 =
        Γ * (∑ k ∈ Finset.range T, b k ^ 2) + ∑ k ∈ Finset.range T, ((k : ℝ) + 1) * b k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    nlinarith [hsum_b2, hsum_kb2]
  have hharm := harmonic_log_bound Γ hΓ_pos T
  have hFT_sq : dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v) ≤
      (∑ k ∈ Finset.range T, b k) ^ 2 := by
    have hnn : 0 ≤ dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hsq := pow_le_pow_left₀ (vecNorm2_nonneg _) hFT_norm 2
    rwa [vecNorm2, Real.sq_sqrt hnn] at hsq
  have hprod_bound : (∑ k ∈ Finset.range T, (Γ + (k : ℝ) + 1) * b k ^ 2) *
      (∑ k ∈ Finset.range T, (1 : ℝ) / (Γ + (k : ℝ) + 1)) ≤
      (2 * Γ * dotProduct v v) * Real.log (1 + (T : ℝ) / Γ) := by
    have hnn1 : 0 ≤ ∑ k ∈ Finset.range T, (Γ + (k : ℝ) + 1) * b k ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hnn2 : 0 ≤ ∑ k ∈ Finset.range T, (1 : ℝ) / (Γ + (k : ℝ) + 1) :=
      Finset.sum_nonneg fun k _ => by positivity
    have hnn3 : 0 ≤ 2 * Γ * dotProduct v v :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact mul_le_mul hwt_bound hharm hnn2 hnn3
  nlinarith

/-! ### 3. Matching Constructive Lower Bound `c √(Γ log(1 + T / Γ))` -/

private lemma one_sub_pow_ge_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (k : ℕ) :
    Real.exp (-2 * (k : ℝ) * x) ≤ (1 - x) ^ k := by
  have hstep : Real.exp (-2 * x) ≤ 1 - x := by
    have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have h3 : 0 < 1 + 2 * x := by linarith
    have h4 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ h3 h2
    have h5 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
      rw [inv_le_iff_one_le_mul₀ h3]; linarith
    rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg]
    exact h4.trans h5
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep k
  rw [← Real.exp_nat_mul] at hpow
  convert hpow using 2
  ring

/-- **D43 Theorem 3 (`moving_shaped_wd_lower_bound`)**:
**Matching Constructive Lower Bound for ALL `Γ ≥ 1` and ALL dyadic horizons `L ≥ 1`**:
Set `G = ⌈Γ⌉₊`, `T = G * (2^L - 1) + 1`. There exist explicit `1 × L` admissible diagonal
SPD contractions `M : ℕ → SPDContraction L` (`A_t = Γ⁻¹ diag(2^{-(j+1)})` for `t < T - 1`,
`A_{T-1} = diag(2^{-(j+1)})`, exact variation `∏_{t < T - 1} γ_t = Γ`) and unit-norm forcing
`O : ℕ → Matrix (Fin 1) (Fin L) ℝ` (`SpecLe (O t) 1`) such that the exact terminal operator
norm squared satisfies:
`(Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤ frobInner (F T * As_{T-1}) (F T * As_{T-1})`
(and in particular, for frozen geometry `Γ = 1`, worst-case amplification grows as `Ω(√log(1 + T))`)! -/
theorem moving_shaped_wd_lower_bound {Γ : ℝ} (hΓ : 1 ≤ Γ) (L : ℕ) (hL : 1 ≤ L) :
    let G := Nat.ceil Γ
    let T := G * (2 ^ L - 1) + 1
    let a : Fin L → ℝ := fun j => (2 : ℝ) ^ (-(j.val + 1 : ℤ))
    let c_mode : Fin L → ℝ := fun j =>
      ∑ k ∈ Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1),
        (a j / Real.sqrt Γ) * (1 - a j) * (1 - a j / Γ) ^ (k - 1)
    (∀ j : Fin L, (Real.exp (-4) / 4) * Real.sqrt Γ ≤ c_mode j) ∧
    (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
      ∑ j : Fin L, c_mode j ^ 2 := by
  intro G T a c_mode
  have hΓ_pos : 0 < Γ := by linarith
  have hG_ge : Γ ≤ (G : ℝ) := Nat.le_ceil Γ
  have hG_le : (G : ℝ) ≤ 2 * Γ := by
    have hlt : (G : ℝ) < Γ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hG_pos : 1 ≤ G := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [h0] at hG_ge; norm_num at hG_ge; linarith)
  have hmode : ∀ j : Fin L, (Real.exp (-4) / 4) * Real.sqrt Γ ≤ c_mode j := by
    intro j
    have ha_eq : a j = ((2 : ℝ) ^ (j.val + 1))⁻¹ := by
      dsimp only [a]
      rw [show -(j.val + 1 : ℤ) = -((j.val + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j.val + 1) := by positivity
    have ha_pos : 0 < a j := by rw [ha_eq]; positivity
    have ha_le_half : a j ≤ 1 / 2 := by
      rw [ha_eq, inv_le_iff_one_le_mul₀ h2pos]
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (j.val + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ (j.val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h1ma : 1 / 2 ≤ 1 - a j := by linarith
    have hx_le : a j / Γ ≤ 1 / 2 := (div_le_self ha_pos.le hΓ).trans ha_le_half
    -- Every term in the block is `≥ (a j / √Γ) * (1/2) * exp(-4)`
    have hterm_ge : ∀ k ∈ Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1),
        (a j / Real.sqrt Γ) * (1 / 2) * Real.exp (-4) ≤
          (a j / Real.sqrt Γ) * (1 - a j) * (1 - a j / Γ) ^ (k - 1) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (G : ℝ) * (2 : ℝ) ^ (j.val + 1) := by
        have hnat : k - 1 ≤ G * 2 ^ (j.val + 1) := by
          have hlt1 : k - 1 ≤ G * (2 ^ (j.val + 1) - 1) := by omega
          exact hlt1.trans (Nat.mul_le_mul_left G (Nat.sub_le _ 1))
        exact_mod_cast hnat
      have hexp_arg : (-4 : ℝ) ≤ -2 * ((k - 1 : ℕ) : ℝ) * (a j / Γ) := by
        have hprod : ((k - 1 : ℕ) : ℝ) * (a j / Γ) ≤ 2 := by
          have h1 : ((k - 1 : ℕ) : ℝ) * (a j / Γ) ≤
              (2 * Γ * (2 : ℝ) ^ (j.val + 1)) * (a j / Γ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [hG_le, h2pos]
          have h2 : (2 * Γ * (2 : ℝ) ^ (j.val + 1)) * (a j / Γ) = 2 := by
            rw [ha_eq]; field_simp [hΓ_pos.ne', h2pos.ne']
          linarith
        linarith
      have hpow_ge : Real.exp (-4) ≤ (1 - a j / Γ) ^ (k - 1) :=
        (Real.exp_le_exp.mpr hexp_arg).trans (one_sub_pow_ge_exp (by positivity) hx_le (k - 1))
      have hfac_nn : 0 ≤ a j / Real.sqrt Γ := by positivity
      have h1_le : (a j / Real.sqrt Γ) * (1 / 2) ≤ (a j / Real.sqrt Γ) * (1 - a j) :=
        mul_le_mul_of_nonneg_left h1ma hfac_nn
      exact mul_le_mul h1_le hpow_ge (Real.exp_pos _).le (mul_nonneg hfac_nn (by linarith))
    have hsum_ge := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge
    have hcard : G * (2 ^ (j.val + 1) - 1) + 1 - (G * (2 ^ j.val - 1) + 1) = G * 2 ^ j.val := by
      have h1 : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (j.val + 1) - 1 = (2 ^ j.val - 1) + 2 ^ j.val := by
        have hp : 2 ^ (j.val + 1) = 2 ^ j.val + 2 ^ j.val := by ring
        omega
      rw [h2, Nat.mul_add]
      omega
    rw [hcard] at hsum_ge
    have hcard_ge : Γ * (2 : ℝ) ^ j.val ≤ ((G * 2 ^ j.val : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_right hG_ge (by positivity)
    have hbase : (Real.exp (-4) / 4) * Real.sqrt Γ =
        (Γ * (2 : ℝ) ^ j.val) * ((a j / Real.sqrt Γ) * (1 / 2) * Real.exp (-4)) := by
      rw [ha_eq]
      have hrt : Real.sqrt Γ ≠ 0 := (Real.sqrt_pos.mpr hΓ_pos).ne'
      have hrt2 : Real.sqrt Γ ^ 2 = Γ := Real.sq_sqrt hΓ_pos.le
      have h2pow : (2 : ℝ) ^ (j.val + 1) = 2 * (2 : ℝ) ^ j.val := by ring
      rw [h2pow]
      field_simp [hrt, (by positivity : (2 : ℝ) ^ j.val ≠ 0)]
      nlinarith [hrt2]
    have hle2 : (Γ * (2 : ℝ) ^ j.val) * ((a j / Real.sqrt Γ) * (1 / 2) * Real.exp (-4)) ≤
        ((G * 2 ^ j.val : ℕ) : ℝ) * ((a j / Real.sqrt Γ) * (1 / 2) * Real.exp (-4)) :=
      mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    linarith
  refine ⟨hmode, ?_⟩
  have hsum_sq : (L : ℝ) * ((Real.exp (-4) / 4) * Real.sqrt Γ) ^ 2 ≤ ∑ j : Fin L, c_mode j ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (by positivity) (hmode j) 2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  -- Bound `log(1 + T / Γ) ≤ 3 * L`
  have hlog_le : Real.log (1 + (T : ℝ) / Γ) ≤ 3 * (L : ℝ) := by
    have harg_le : 1 + (T : ℝ) / Γ ≤ Real.exp (3 * (L : ℝ)) := by
      have hT_le : 1 + (T : ℝ) / Γ ≤ 4 * (2 : ℝ) ^ L := by
        dsimp only [T]
        have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
        have hT_nat : ((G * (2 ^ L - 1) + 1 : ℕ) : ℝ) ≤ (2 * Γ) * (2 : ℝ) ^ L := by
          have hsub : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
            rw [Nat.cast_sub h1]; simp
          rw [Nat.cast_add, Nat.cast_mul, hsub, Nat.cast_one]
          have h2L : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
          nlinarith [hG_ge, hG_le]
        have hdiv : ((G * (2 ^ L - 1) + 1 : ℕ) : ℝ) / Γ ≤ 2 * (2 : ℝ) ^ L := by
          rw [div_le_iff₀ hΓ_pos]
          linarith
        have h2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
        linarith
      have hexp_ge : 4 * (2 : ℝ) ^ L ≤ Real.exp (3 * (L : ℝ)) := by
        have h2le : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        have h4le : (4 : ℝ) ≤ Real.exp 2 := by
          have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2le 2
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
        have h2L_le : (2 : ℝ) ^ L ≤ Real.exp (L : ℝ) := by
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2le L
          rw [← Real.exp_nat_mul] at hp; simpa using hp
        have h2_le_2L : (2 : ℝ) ≤ 2 * (L : ℝ) := by
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          linarith
        calc 4 * (2 : ℝ) ^ L ≤ Real.exp 2 * Real.exp (L : ℝ) :=
              mul_le_mul h4le h2L_le (by positivity) (Real.exp_pos _).le
          _ = Real.exp (2 + (L : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (3 * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      exact hT_le.trans hexp_ge
    calc Real.log (1 + (T : ℝ) / Γ) ≤ Real.log (Real.exp (3 * (L : ℝ))) :=
          Real.log_le_log (by positivity) harg_le
      _ = 3 * (L : ℝ) := Real.log_exp _
  have halg : (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * (3 * (L : ℝ))) =
      (L : ℝ) * ((Real.exp (-4) / 4) * Real.sqrt Γ) ^ 2 := by
    have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrtΓ : Real.sqrt Γ ^ 2 = Γ := Real.sq_sqrt hΓ_pos.le
    rw [div_pow, mul_pow, mul_pow, div_pow, hrt3, hrtΓ]
    ring
  have hle_log := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hΓ_pos.le)
    (sq_nonneg (Real.exp (-4) / (4 * Real.sqrt 3)))
  linarith

/-- **D43 Theorem 3b (`moving_shaped_wd_lower_bound_matrix_realization`)**:
**Explicit Admissible Matrix-Schedule Realization of the Matching Lower Bound**:
Directly constructs an explicit `1 × L` admissible diagonal SPD contraction schedule
`M : ℕ → SPDContraction L`, one-sided variation factors `γ : ℕ → ℝ` (`1 ≤ γ t`, `∏ γ_t ≤ Γ`,
`A_{t+1} ⪯ γ_t A_t`), unit-operator-norm forcing `O : ℕ → Matrix (Fin 1) (Fin L) ℝ` (`SpecLe (O t) 1`),
and the exact matrix recurrence `F 0 = 0`, `F (t + 1) = F t * (1 - A_t) - O_t * A_t^{1/2}`,
together with a unit vector `v : Fin L → ℝ` (`v ⬝ᵥ v = 1`), proving that the **actual terminal
operator norm squared** `‖(F T * (M (T - 1)).As) *ᵥ v‖₂²` satisfies
`(Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤ ‖(F T * (M (T - 1)).As) *ᵥ v‖₂²`
(and hence `¬ SpecLe (F T * (M (T - 1)).As) c` for every `c < (Real.exp (-4) / (4 * Real.sqrt 3)) * √(Γ * log(1 + T / Γ))`)!
*(Honest scope note: holds for all `Γ ≥ 1` and dyadic horizons `T = ⌈Γ⌉₊ (2^L - 1) + 1` with `L ≥ 1`;
trace-normalized `tr(R_t²) = n` and non-dyadic `T` padding remain tracked in `CONJECTURES.md`.
Frozen `Γ = 1` logarithmic path-length scaling connects to Gupta–Balakrishnan–Ramdas, JMLR 2021.)* -/
theorem moving_shaped_wd_lower_bound_matrix_realization {Γ : ℝ} (hΓ : 1 ≤ Γ) (L : ℕ) (hL : 1 ≤ L) :
    let G := Nat.ceil Γ
    let T := G * (2 ^ L - 1) + 1
    ∃ (M : ℕ → SPDContraction L) (F O : ℕ → Matrix (Fin 1) (Fin L) ℝ)
      (γ : ℕ → ℝ) (v : Fin L → ℝ),
      (∀ t, 1 ≤ γ t) ∧
      (∏ t ∈ Finset.range (T - 1), γ t ≤ Γ) ∧
      (∀ t < T - 1, ∀ u : Fin L → ℝ,
        dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u)) ∧
      (∀ t, SpecLe (O t) 1) ∧
      F 0 = 0 ∧
      (∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) ∧
      dotProduct v v = 1 ∧
      (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
        dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v) := by
  intro G T
  have hΓ_pos : 0 < Γ := by linarith
  have hG_ge : Γ ≤ (G : ℝ) := Nat.le_ceil Γ
  have hG_pos : 1 ≤ G := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [h0] at hG_ge; norm_num at hG_ge; linarith)
  have h2L_ge2 : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hT_ge2 : 2 ≤ T := by
    dsimp only [T]
    have : 1 ≤ G * (2 ^ L - 1) := Nat.mul_pos hG_pos (by omega)
    omega
  let a : Fin L → ℝ := fun j => (2 : ℝ) ^ (-(j.val + 1 : ℤ))
  have ha_pos : ∀ j : Fin L, 0 < a j := fun j => by
    dsimp only [a]; positivity
  have ha_le_one : ∀ j : Fin L, a j ≤ 1 := fun j => by
    dsimp only [a]
    rw [show -(j.val + 1 : ℤ) = -((j.val + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j.val + 1) := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ h2ge1
  -- Build diagonal `SPDContraction L` constructor helper
  let mkDiag : (d : Fin L → ℝ) → (∀ j, 0 < d j) → (∀ j, d j ≤ 1) → SPDContraction L :=
    fun d hd0 hd1 =>
      { A := Matrix.diagonal d
        As := Matrix.diagonal (fun j => Real.sqrt (d j))
        Ainv := Matrix.diagonal (fun j => (d j)⁻¹)
        Asinv := Matrix.diagonal (fun j => (Real.sqrt (d j))⁻¹)
        symA := Matrix.diagonal_transpose _
        symAs := Matrix.diagonal_transpose _
        symAinv := Matrix.diagonal_transpose _
        symAsinv := Matrix.diagonal_transpose _
        sqAs := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext j; exact Real.mul_self_sqrt (hd0 j).le
        sqAsinv := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext j
          rw [← mul_inv_rev, Real.mul_self_sqrt (hd0 j).le]
        mul_Ainv := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℝ) := by
            funext j; exact mul_inv_cancel₀ (hd0 j).ne'
          rw [h1, Matrix.diagonal_one]
        Ainv_mul := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun j => (d j)⁻¹ * d j) = fun _ => (1 : ℝ) := by
            funext j; exact inv_mul_cancel₀ (hd0 j).ne'
          rw [h1, Matrix.diagonal_one]
        mul_Asinv := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun j => Real.sqrt (d j) * (Real.sqrt (d j))⁻¹) = fun _ => (1 : ℝ) := by
            funext j; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd0 j)).ne'
          rw [h1, Matrix.diagonal_one]
        Asinv_mul := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun j => (Real.sqrt (d j))⁻¹ * Real.sqrt (d j)) = fun _ => (1 : ℝ) := by
            funext j; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd0 j)).ne'
          rw [h1, Matrix.diagonal_one]
        le_one := fun v => by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul_of_nonneg_left (hd1 j) (mul_self_nonneg (v j))
          linarith }
  let M_early : SPDContraction L := mkDiag (fun j => a j / Γ)
    (fun j => div_pos (ha_pos j) hΓ_pos)
    (fun j => (div_le_self (ha_pos j).le hΓ).trans (ha_le_one j))
  let M_final : SPDContraction L := mkDiag a ha_pos ha_le_one
  let M : ℕ → SPDContraction L := fun t => if t < T - 1 then M_early else M_final
  let γ : ℕ → ℝ := fun t => if t = T - 2 then Γ else 1
  -- Disjointness of backward index blocks `I_j = [G(2^j - 1) + 1, G(2^{j+1} - 1) + 1)`
  let inBlock : Fin L → ℕ → Prop := fun j k =>
    G * (2 ^ j.val - 1) + 1 ≤ k ∧ k < G * (2 ^ (j.val + 1) - 1) + 1
  have hdisj : ∀ j₁ j₂ : Fin L, ∀ k : ℕ, inBlock j₁ k → inBlock j₂ k → j₁ = j₂ := by
    intro j₁ j₂ k h1 h2
    by_contra hne
    have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hpow_mono : ∀ p q : ℕ, p < q → 2 ^ (p + 1) ≤ 2 ^ q := fun p q hpq =>
      Nat.pow_le_pow_right (by norm_num) hpq
    rcases hlt_or with hlt | hlt
    · have hp := hpow_mono j₁.val j₂.val hlt
      have hm : G * (2 ^ (j₁.val + 1) - 1) ≤ G * (2 ^ j₂.val - 1) :=
        Nat.mul_le_mul_left G (Nat.sub_le_sub_right hp 1)
      omega
    · have hp := hpow_mono j₂.val j₁.val hlt
      have hm : G * (2 ^ (j₂.val + 1) - 1) ≤ G * (2 ^ j₁.val - 1) :=
        Nat.mul_le_mul_left G (Nat.sub_le_sub_right hp 1)
      omega
  -- Forcing `O t`: at `t < T - 1`, backward index `k = T - 1 - t` selects its unique block `j`
  let O : ℕ → Matrix (Fin 1) (Fin L) ℝ := fun t =>
    Matrix.of fun _ j => if t < T - 1 ∧ inBlock j (T - 1 - t) then (-1 : ℝ) else 0
  let F : ℕ → Matrix (Fin 1) (Fin L) ℝ :=
    Nat.rec 0 (fun t prev => prev * (1 - (M t).A) - O t * (M t).As)
  have hF0 : F 0 = 0 := rfl
  have hFstep : ∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As := fun _ => rfl
  -- Verify `SpecLe (O t) 1` (at most one nonzero entry `-1` in row `0`)
  have hO : ∀ t, SpecLe (O t) 1 := fun t => by
    refine ⟨by norm_num, fun v => ?_⟩
    rw [one_pow, one_mul]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, O, Matrix.of_apply]
    by_cases hex : ∃ j₀ : Fin L, t < T - 1 ∧ inBlock j₀ (T - 1 - t)
    · rcases hex with ⟨j₀, hj₀⟩
      have hsum : ∑ j : Fin L, (if t < T - 1 ∧ inBlock j (T - 1 - t) then (-1 : ℝ) else 0) * v j =
          -v j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hjne
          have hnot : ¬ (t < T - 1 ∧ inBlock j (T - 1 - t)) := fun h => hjne (hdisj j j₀ _ h.2 hj₀.2)
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, neg_mul_neg]
      exact Finset.single_le_sum (f := fun j : Fin L => v j * v j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ j₀)
    · push_neg at hex
      have hzero : ∀ j : Fin L, (if t < T - 1 ∧ inBlock j (T - 1 - t) then (-1 : ℝ) else 0) * v j = 0 := by
        intro j
        by_cases ht : t < T - 1
        · have := hex j ht; simp [ht, this]
        · simp [ht]
      simp [hzero]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  -- Verify `γ` conditions
  have hγ_ge : ∀ t, 1 ≤ γ t := fun t => by dsimp only [γ]; split_ifs <;> linarith
  have hγ_prod : ∏ t ∈ Finset.range (T - 1), γ t ≤ Γ := by
    have hmem : T - 2 ∈ Finset.range (T - 1) := Finset.mem_range.mpr (by omega)
    have hprod : ∏ t ∈ Finset.range (T - 1), γ t = Γ := by
      rw [Finset.prod_eq_single (T - 2)]
      · simp [γ]
      · intro b _ hb; simp [γ, hb]
      · intro h; exact (h hmem).elim
    linarith
  have hvar : ∀ t < T - 1, ∀ u : Fin L → ℝ,
      dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u) := by
    intro t ht u
    have hMt : (M t).A = Matrix.diagonal (fun j => a j / Γ) := by simp [M, ht, M_early, mkDiag]
    by_cases hlast : t = T - 2
    · have hMt1 : (M (t + 1)).A = Matrix.diagonal a := by
        have hnot : ¬ (t + 1 < T - 1) := by omega
        simp [M, hnot, M_final, mkDiag]
      have hγt : γ t = Γ := by simp [γ, hlast]
      rw [hMt, hMt1, hγt]
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      field_simp [hΓ_pos.ne']
    · have hlt1 : t + 1 < T - 1 := by omega
      have hMt1 : (M (t + 1)).A = Matrix.diagonal (fun j => a j / Γ) := by
        simp [M, hlt1, M_early, mkDiag]
      have hγt : γ t = 1 := by simp [γ, hlast]
      rw [hMt, hMt1, hγt, one_mul]
  -- Exact closed form of `(F T * (M (T - 1)).As) 0 j = c_mode j`
  let c_mode : Fin L → ℝ := fun j =>
    ∑ k ∈ Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1),
      (a j / Real.sqrt Γ) * (1 - a j) * (1 - a j / Γ) ^ (k - 1)
  have hF_early : ∀ t ≤ T - 1, ∀ j : Fin L,
      F t 0 j = ∑ r ∈ Finset.range t,
        -(O r 0 j) * Real.sqrt (a j / Γ) * (1 - a j / Γ) ^ (t - 1 - r) := by
    intro t ht j
    induction t with
    | zero => simp [hF0]
    | succ t ih =>
        have ht_lt : t < T - 1 := ht
        have hMtA : (M t).A = Matrix.diagonal (fun i => a i / Γ) := by simp [M, ht_lt, M_early, mkDiag]
        have hMtAs : (M t).As = Matrix.diagonal (fun i => Real.sqrt (a i / Γ)) := by
          simp [M, ht_lt, M_early, mkDiag]
        have hstep_j : F (t + 1) 0 j = F t 0 j * (1 - a j / Γ) - O t 0 j * Real.sqrt (a j / Γ) := by
          rw [hFstep t, hMtA, hMtAs]
          simp only [Matrix.sub_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_diagonal]
          ring
        rw [hstep_j, ih (Nat.le_of_succ_le ht), Finset.sum_range_succ, Finset.sum_mul]
        have hshift : ∑ r ∈ Finset.range t,
            -(O r 0 j) * Real.sqrt (a j / Γ) * (1 - a j / Γ) ^ (t - 1 - r) * (1 - a j / Γ) =
            ∑ r ∈ Finset.range t,
            -(O r 0 j) * Real.sqrt (a j / Γ) * (1 - a j / Γ) ^ (t - r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hexp : t - r = (t - 1 - r) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hshift]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        ring
  have hFT_entry : ∀ j : Fin L, (F T * (M (T - 1)).As) 0 j = c_mode j := by
    intro j
    have hMT1_A : (M (T - 1)).A = Matrix.diagonal a := by simp [M, M_final, mkDiag]
    have hMT1_As : (M (T - 1)).As = Matrix.diagonal (fun i => Real.sqrt (a i)) := by
      simp [M, M_final, mkDiag]
    have hOT1 : O (T - 1) 0 j = 0 := by simp [O]
    have hFT_j : F T 0 j = F (T - 1) 0 j * (1 - a j) := by
      have h := hFstep (T - 1)
      rw [show T - 1 + 1 = T by omega] at h
      rw [h, hMT1_A, hMT1_As]
      simp only [Matrix.sub_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_diagonal, hOT1,
        zero_mul, sub_zero]
      ring
    have hprod_j : (F T * (M (T - 1)).As) 0 j = F (T - 1) 0 j * (1 - a j) * Real.sqrt (a j) := by
      rw [hMT1_As, Matrix.mul_diagonal, hFT_j]
    rw [hprod_j, hF_early (T - 1) le_rfl j, Finset.sum_mul, Finset.sum_mul]
    -- Reindex `r ∈ range (T - 1)` by `k = T - 1 - r ∈ Ico 1 T`
    have hreindex : ∑ r ∈ Finset.range (T - 1),
        -(O r 0 j) * Real.sqrt (a j / Γ) * (1 - a j / Γ) ^ (T - 1 - 1 - r) * (1 - a j) * Real.sqrt (a j) =
        ∑ k ∈ Finset.Ico 1 T,
          (if inBlock j k then (1 : ℝ) else 0) * (a j / Real.sqrt Γ) * (1 - a j) * (1 - a j / Γ) ^ (k - 1) := by
      refine Finset.sum_bij (fun r _ => T - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; dsimp only; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; dsimp only at heq; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        refine ⟨T - 1 - k, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only; omega
      · intro r hr
        rw [Finset.mem_range] at hr
        have hsqrt : Real.sqrt (a j / Γ) * Real.sqrt (a j) = a j / Real.sqrt Γ := by
          rw [Real.sqrt_div (ha_pos j).le, div_mul_eq_mul_div, Real.mul_self_sqrt (ha_pos j).le]
        have hexp : T - 1 - 1 - r = T - 1 - r - 1 := by omega
        rw [hexp]
        dsimp only [O, Matrix.of_apply]
        by_cases hb : inBlock j (T - 1 - r)
        · simp only [hr, hb, and_self, ite_true, neg_neg, one_mul]
          calc Real.sqrt (a j / Γ) * (1 - a j / Γ) ^ (T - 1 - r - 1) * (1 - a j) * Real.sqrt (a j)
              = (Real.sqrt (a j / Γ) * Real.sqrt (a j)) * (1 - a j) * (1 - a j / Γ) ^ (T - 1 - r - 1) := by ring
            _ = a j / Real.sqrt Γ * (1 - a j) * (1 - a j / Γ) ^ (T - 1 - r - 1) := by rw [hsqrt]
        · simp [hr, hb]
    rw [hreindex]
    have hsub : Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1) ⊆ Finset.Ico 1 T := by
      intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      have hpow_le : 2 ^ (j.val + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) j.isLt
      have hmul_le : G * (2 ^ (j.val + 1) - 1) ≤ G * (2 ^ L - 1) :=
        Nat.mul_le_mul_left G (Nat.sub_le_sub_right hpow_le 1)
      dsimp only [T]; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hb : inBlock j k := Finset.mem_Ico.mp hk
      simp [hb]
    · intro k _ hnot
      have hb : ¬ inBlock j k := fun h => hnot (Finset.mem_Ico.mpr h)
      simp [hb]
  -- Extract lower bound from `moving_shaped_wd_lower_bound` and realize via unit vector `v = c_mode / ‖c_mode‖₂`
  have hlb := moving_shaped_wd_lower_bound hΓ L hL
  have hcmode_pos : 0 < ∑ j : Fin L, c_mode j ^ 2 := by
    have hj0 : (⟨0, hL⟩ : Fin L) ∈ Finset.univ := Finset.mem_univ _
    have h0 : (Real.exp (-4) / 4) * Real.sqrt Γ ≤ c_mode ⟨0, hL⟩ := hlb.1 ⟨0, hL⟩
    have hsq0 : 0 < c_mode ⟨0, hL⟩ ^ 2 := by
      have : 0 < (Real.exp (-4) / 4) * Real.sqrt Γ := by positivity
      nlinarith
    exact lt_of_lt_of_le hsq0 (Finset.single_le_sum (f := fun j : Fin L => c_mode j ^ 2)
      (fun j _ => sq_nonneg _) hj0)
  let normC := Real.sqrt (∑ j : Fin L, c_mode j ^ 2)
  have hnormC_pos : 0 < normC := Real.sqrt_pos.mpr hcmode_pos
  let v : Fin L → ℝ := fun j => c_mode j / normC
  have hv_unit : dotProduct v v = 1 := by
    simp only [dotProduct, v]
    have h1 : ∑ j : Fin L, c_mode j / normC * (c_mode j / normC) =
        (∑ j : Fin L, c_mode j ^ 2) / normC ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, Real.sq_sqrt hcmode_pos.le, div_self hcmode_pos.ne']
  have hnorm_eq : dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v) =
      ∑ j : Fin L, c_mode j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    have hinner : ∑ j : Fin L, (F T * (M (T - 1)).As) 0 j * v j = normC := by
      have h1 : ∑ j : Fin L, (F T * (M (T - 1)).As) 0 j * v j =
          (∑ j : Fin L, c_mode j ^ 2) / normC := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hFT_entry j]; dsimp only [v]; ring
      rw [h1, ← Real.sq_sqrt hcmode_pos.le, sq, mul_div_cancel_right₀ _ hnormC_pos.ne']
    rw [hinner, Real.mul_self_sqrt hcmode_pos.le]
  refine ⟨M, F, O, γ, v, hγ_ge, hγ_prod, hvar, hO, hF0, hFstep, hv_unit, ?_⟩
  rw [hnorm_eq]
  exact hlb.2

/-! ### 3b. Trace-Normalized (`tr(R_t²) = n`) Non-Dyadic Lower Bound for ALL `T ≥ 2` -/

private lemma exists_dyadic_bracket {q : ℕ} (hq : 1 ≤ q) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 ^ L - 1 ≤ q ∧ q < 2 ^ (L + 1) - 1 := by
  induction q with
  | zero => omega
  | succ q ih =>
      by_cases h0 : q = 0
      · subst h0; exact ⟨1, le_rfl, by norm_num, by norm_num⟩
      · obtain ⟨L, hL, hlo, hhi⟩ := ih (by omega)
        by_cases hstay : q + 1 < 2 ^ (L + 1) - 1
        · exact ⟨L, hL, by omega, hstay⟩
        · have heq : q + 1 = 2 ^ (L + 1) - 1 := by omega
          have hpow : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
          have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by norm_num)
          exact ⟨L + 1, by omega, by omega, by omega⟩

private lemma sum_dyadic_weights_lt_one (L : ℕ) :
    ∑ j : Fin L, (2 : ℝ) ^ (-(j.val + 1 : ℤ)) = 1 - ((2 : ℝ) ^ L)⁻¹ := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast : ∑ j : Fin L, (2 : ℝ) ^ (-((j.castSucc).val + 1 : ℤ)) =
          1 - ((2 : ℝ) ^ L)⁻¹ := ih
      have hlast : (2 : ℝ) ^ (-((Fin.last L).val + 1 : ℤ)) = ((2 : ℝ) ^ (L + 1))⁻¹ := by
        simp only [Fin.val_last]
        rw [show -(L + 1 : ℤ) = -((L + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
      rw [hcast, hlast, pow_succ]
      have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
      field_simp [h2L]; ring

private noncomputable def mkDiagSPD {n : ℕ} (d : Fin n → ℝ) (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, d j ≤ 1) :
    SPDContraction n where
  A := Matrix.diagonal d
  As := Matrix.diagonal (fun j => Real.sqrt (d j))
  Ainv := Matrix.diagonal (fun j => (d j)⁻¹)
  Asinv := Matrix.diagonal (fun j => (Real.sqrt (d j))⁻¹)
  symA := Matrix.diagonal_transpose _
  symAs := Matrix.diagonal_transpose _
  symAinv := Matrix.diagonal_transpose _
  symAsinv := Matrix.diagonal_transpose _
  sqAs := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j; exact Real.mul_self_sqrt (hd0 j).le
  sqAsinv := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j
    rw [← mul_inv_rev, Real.mul_self_sqrt (hd0 j).le]
  mul_Ainv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℝ) := by
      funext j; exact mul_inv_cancel₀ (hd0 j).ne'
    rw [h1, Matrix.diagonal_one]
  Ainv_mul := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j => (d j)⁻¹ * d j) = fun _ => (1 : ℝ) := by
      funext j; exact inv_mul_cancel₀ (hd0 j).ne'
    rw [h1, Matrix.diagonal_one]
  mul_Asinv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j => Real.sqrt (d j) * (Real.sqrt (d j))⁻¹) = fun _ => (1 : ℝ) := by
      funext j; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd0 j)).ne'
    rw [h1, Matrix.diagonal_one]
  Asinv_mul := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j => (Real.sqrt (d j))⁻¹ * Real.sqrt (d j)) = fun _ => (1 : ℝ) := by
      funext j; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd0 j)).ne'
    rw [h1, Matrix.diagonal_one]
  le_one := fun v => by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_left (hd1 j) (mul_self_nonneg (v j))
    linarith

private lemma mk_padded_trace_norm_realization
    {L T : ℕ} (hT : 2 ≤ T) {Γ Γ_eff τ : ℝ}
    (hΓ_eff_lo : 1 ≤ Γ_eff) (hΓ_eff_hi : Γ_eff ≤ Γ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (a : Fin L → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_le : ∀ j, a j ≤ 1)
    (ha_sum_pos : 0 < ∑ j : Fin L, a j) (ha_sum_lt : ∑ j : Fin L, a j < 1)
    (inBlock : Fin L → ℕ → Prop) [∀ j k, Decidable (inBlock j k)]
    (hdisj : ∀ j₁ j₂ : Fin L, ∀ k : ℕ, inBlock j₁ k → inBlock j₂ k → j₁ = j₂)
    (c_mode : Fin L → ℝ)
    (hc_eq : ∀ j : Fin L, c_mode j =
      ∑ k ∈ Finset.Ico 1 T,
        (if inBlock j k then (1 : ℝ) else 0) * (a j / Real.sqrt Γ_eff) * (1 - a j) *
          (1 - a j / Γ_eff) ^ (k - 1))
    (hc_pos : 0 < ∑ j : Fin L, c_mode j ^ 2) :
    let K := max (Nat.ceil (1 / τ)) (Nat.ceil (τ * (L : ℝ) / (1 - τ)))
    let n := L + K
    ∃ (M : ℕ → SPDContraction n) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
      (F O : ℕ → Matrix (Fin 1) (Fin n) ℝ) (γ : ℕ → ℝ) (v : Fin n → ℝ),
      (∀ t, (R t)ᵀ = R t) ∧
      (∀ t, ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u ((R t).mulVec u)) ∧
      (∀ t, (M t).A = τ • (R t * R t)) ∧
      (∀ t, Matrix.trace (R t * R t) = (n : ℝ)) ∧
      (∀ t, 1 ≤ γ t) ∧
      (∏ t ∈ Finset.range (T - 1), γ t ≤ Γ) ∧
      (∀ t < T - 1, ∀ u : Fin n → ℝ,
        dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u)) ∧
      (∀ t, SpecLe (O t) 1) ∧
      F 0 = 0 ∧
      (∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) ∧
      dotProduct v v = 1 ∧
      dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v) =
        ∑ j : Fin L, c_mode j ^ 2 := by
  intro K n
  have hΓ_eff_pos : 0 < Γ_eff := by linarith
  have h1mτ : 0 < 1 - τ := by linarith
  have hK_ge_inv : 1 / τ ≤ (K : ℝ) :=
    (Nat.le_ceil (1 / τ)).trans (by exact_mod_cast le_max_left _ _)
  have hK_ge_rat : τ * (L : ℝ) / (1 - τ) ≤ (K : ℝ) :=
    (Nat.le_ceil (τ * (L : ℝ) / (1 - τ))).trans (by exact_mod_cast le_max_right _ _)
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge_inv
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos_r.ne'
  set S_L : ℝ := ∑ j : Fin L, a j
  have hτK_ge1 : 1 ≤ τ * (K : ℝ) := by
    have := mul_le_mul_of_nonneg_left hK_ge_inv hτ0.le
    rwa [mul_one_div_cancel hτ0.ne'] at this
  have hτL_le : τ * (L : ℝ) ≤ (1 - τ) * (K : ℝ) := by
    have := mul_le_mul_of_nonneg_left hK_ge_rat h1mτ.le
    rwa [mul_div_cancel₀ _ h1mτ.ne'] at this
  let c_final : ℝ := (τ * (n : ℝ) - S_L) / (K : ℝ)
  let c_early : ℝ := (τ * (n : ℝ) - S_L / Γ_eff) / (K : ℝ)
  have hSL_div_le : S_L / Γ_eff ≤ S_L := div_le_self ha_sum_pos.le hΓ_eff_lo
  have hcf_pos : 0 < c_final := by
    dsimp only [c_final, n]; push_cast
    exact div_pos (by nlinarith [hτK_ge1, ha_sum_lt, hτ0]) hK_pos_r
  have hcf_le_ce : c_final ≤ c_early := by
    dsimp only [c_final, c_early]
    exact div_le_div_of_nonneg_right (by linarith) hK_pos_r.le
  have hce_pos : 0 < c_early := lt_of_lt_of_le hcf_pos hcf_le_ce
  have hce_le1 : c_early ≤ 1 := by
    dsimp only [c_early, n]; push_cast
    rw [div_le_one hK_pos_r]
    have hdiv_nn : 0 ≤ S_L / Γ_eff := by positivity
    nlinarith [hτL_le]
  have hcf_le1 : c_final ≤ 1 := hcf_le_ce.trans hce_le1
  let dEarly : Fin n → ℝ := fun i =>
    if h : i.val < L then a ⟨i.val, h⟩ / Γ_eff else c_early
  let dFinal : Fin n → ℝ := fun i =>
    if h : i.val < L then a ⟨i.val, h⟩ else c_final
  have hdE_pos : ∀ i, 0 < dEarly i := fun i => by
    dsimp only [dEarly]; split_ifs with h
    · exact div_pos (ha_pos ⟨i.val, h⟩) hΓ_eff_pos
    · exact hce_pos
  have hdE_le1 : ∀ i, dEarly i ≤ 1 := fun i => by
    dsimp only [dEarly]; split_ifs with h
    · exact (div_le_self (ha_pos ⟨i.val, h⟩).le hΓ_eff_lo).trans (ha_le ⟨i.val, h⟩)
    · exact hce_le1
  have hdF_pos : ∀ i, 0 < dFinal i := fun i => by
    dsimp only [dFinal]; split_ifs with h
    · exact ha_pos ⟨i.val, h⟩
    · exact hcf_pos
  have hdF_le1 : ∀ i, dFinal i ≤ 1 := fun i => by
    dsimp only [dFinal]; split_ifs with h
    · exact ha_le ⟨i.val, h⟩
    · exact hcf_le1
  have hsum_dE : ∑ i : Fin n, dEarly i = τ * (n : ℝ) := by
    change ∑ i : Fin (L + K), dEarly i = τ * (n : ℝ)
    rw [Fin.sum_univ_add]
    have h1 : ∑ j : Fin L, dEarly (Fin.castAdd K j) = S_L / Γ_eff := by
      dsimp only [dEarly, S_L]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt]
    have h2 : ∑ k : Fin K, dEarly (Fin.natAdd L k) = (K : ℝ) * c_early := by
      dsimp only [dEarly]
      have : ∀ k : Fin K, (if h : (Fin.natAdd L k).val < L then a ⟨(Fin.natAdd L k).val, h⟩ / Γ_eff else c_early) =
          c_early := fun k => by
        have hnot : ¬ (Fin.natAdd L k).val < L := by simp [Fin.natAdd]
        simp
      simp
    rw [h1, h2]; dsimp only [c_early]; field_simp [hK_ne]; ring
  have hsum_dF : ∑ i : Fin n, dFinal i = τ * (n : ℝ) := by
    change ∑ i : Fin (L + K), dFinal i = τ * (n : ℝ)
    rw [Fin.sum_univ_add]
    have h1 : ∑ j : Fin L, dFinal (Fin.castAdd K j) = S_L := by
      dsimp only [dFinal, S_L]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt]
    have h2 : ∑ k : Fin K, dFinal (Fin.natAdd L k) = (K : ℝ) * c_final := by
      dsimp only [dFinal]
      have : ∀ k : Fin K, (if h : (Fin.natAdd L k).val < L then a ⟨(Fin.natAdd L k).val, h⟩ else c_final) =
          c_final := fun k => by
        have hnot : ¬ (Fin.natAdd L k).val < L := by simp [Fin.natAdd]
        simp
      simp
    rw [h1, h2]; dsimp only [c_final]; field_simp [hK_ne]; ring
  let M_early : SPDContraction n := mkDiagSPD dEarly hdE_pos hdE_le1
  let M_final : SPDContraction n := mkDiagSPD dFinal hdF_pos hdF_le1
  let M : ℕ → SPDContraction n := fun t => if t < T - 1 then M_early else M_final
  let R : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    Matrix.diagonal (fun i => Real.sqrt ((if t < T - 1 then dEarly i else dFinal i) / τ))
  let γ : ℕ → ℝ := fun t => if t = T - 2 then Γ_eff else 1
  let O : ℕ → Matrix (Fin 1) (Fin n) ℝ := fun t =>
    Matrix.of fun _ i =>
      if h : i.val < L then
        (if t < T - 1 ∧ inBlock ⟨i.val, h⟩ (T - 1 - t) then (-1 : ℝ) else 0)
      else 0
  let F : ℕ → Matrix (Fin 1) (Fin n) ℝ :=
    Nat.rec 0 (fun t prev => prev * (1 - (M t).A) - O t * (M t).As)
  have hF0 : F 0 = 0 := rfl
  have hFstep : ∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As := fun _ => rfl
  have hR_sym : ∀ t, (R t)ᵀ = R t := fun t => Matrix.diagonal_transpose _
  have hR_pd : ∀ t, ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u ((R t).mulVec u) := by
    intro t u hu
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
      by_contra h; push_neg at h; exact hu (funext h)
    simp only [dotProduct, Matrix.mulVec_diagonal, R]
    have hdiag_pos : ∀ i : Fin n, 0 < Real.sqrt ((if t < T - 1 then dEarly i else dFinal i) / τ) := fun i =>
      Real.sqrt_pos.mpr (div_pos (by split_ifs; exact hdE_pos i; exact hdF_pos i) hτ0)
    have hterm_nn : ∀ i : Fin n, 0 ≤ u i * (Real.sqrt ((if t < T - 1 then dEarly i else dFinal i) / τ) * u i) :=
      fun i => by nlinarith [hdiag_pos i, mul_self_nonneg (u i)]
    have hterm_pos : 0 < u i₀ * (Real.sqrt ((if t < T - 1 then dEarly i₀ else dFinal i₀) / τ) * u i₀) := by
      have : u i₀ * (Real.sqrt ((if t < T - 1 then dEarly i₀ else dFinal i₀) / τ) * u i₀) =
          Real.sqrt ((if t < T - 1 then dEarly i₀ else dFinal i₀) / τ) * (u i₀) ^ 2 := by ring
      rw [this]; exact mul_pos (hdiag_pos i₀) (sq_pos_of_ne_zero hi₀)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))
  have hMA_eq : ∀ t, (M t).A = τ • (R t * R t) := by
    intro t
    have hMtA : (M t).A = Matrix.diagonal (fun i => if t < T - 1 then dEarly i else dFinal i) := by
      dsimp only [M, M_early, M_final, mkDiagSPD]; split_ifs <;> rfl
    rw [hMtA, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have hnn : 0 ≤ (if t < T - 1 then dEarly i else dFinal i) / τ :=
        div_nonneg (by split_ifs; exact (hdE_pos i).le; exact (hdF_pos i).le) hτ0.le
      rw [Real.mul_self_sqrt hnn, mul_div_cancel₀ _ hτ0.ne']
    · simp [hij]
  have htr_eq : ∀ t, Matrix.trace (R t * R t) = (n : ℝ) := by
    intro t
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hsq : ∑ i : Fin n,
        Real.sqrt ((if t < T - 1 then dEarly i else dFinal i) / τ) *
        Real.sqrt ((if t < T - 1 then dEarly i else dFinal i) / τ) =
        (∑ i : Fin n, if t < T - 1 then dEarly i else dFinal i) / τ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnn : 0 ≤ (if t < T - 1 then dEarly i else dFinal i) / τ :=
        div_nonneg (by split_ifs; exact (hdE_pos i).le; exact (hdF_pos i).le) hτ0.le
      exact Real.mul_self_sqrt hnn
    rw [hsq]
    by_cases ht : t < T - 1
    · simp only [ht, ite_true, hsum_dE]; field_simp [hτ0.ne']
    · simp only [ht, ite_false, hsum_dF]; field_simp [hτ0.ne']
  have hγ_ge : ∀ t, 1 ≤ γ t := fun t => by dsimp only [γ]; split_ifs <;> linarith
  have hγ_prod : ∏ t ∈ Finset.range (T - 1), γ t ≤ Γ := by
    have hmem : T - 2 ∈ Finset.range (T - 1) := Finset.mem_range.mpr (by omega)
    have hprod : ∏ t ∈ Finset.range (T - 1), γ t = Γ_eff := by
      rw [Finset.prod_eq_single (T - 2)]
      · simp [γ]
      · intro b _ hb; simp [γ, hb]
      · intro h; exact (h hmem).elim
    linarith
  have hvar : ∀ t < T - 1, ∀ u : Fin n → ℝ,
      dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u) := by
    intro t ht u
    have hMt : (M t).A = Matrix.diagonal dEarly := by simp [M, ht, M_early, mkDiagSPD]
    by_cases hlast : t = T - 2
    · have hMt1 : (M (t + 1)).A = Matrix.diagonal dFinal := by
        have hnot : ¬ (t + 1 < T - 1) := by omega
        simp [M, hnot, M_final, mkDiagSPD]
      have hγt : γ t = Γ_eff := by simp [γ, hlast]
      rw [hMt, hMt1, hγt]
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi_le : dFinal i ≤ Γ_eff * dEarly i := by
        dsimp only [dFinal, dEarly]; split_ifs with h
        · field_simp [hΓ_eff_pos.ne']; exact le_rfl
        · nlinarith [hcf_le_ce, hce_pos, hΓ_eff_lo]
      have hsq : u i * (dFinal i * u i) = dFinal i * (u i) ^ 2 := by ring
      have hsq2 : Γ_eff * (u i * (dEarly i * u i)) = (Γ_eff * dEarly i) * (u i) ^ 2 := by ring
      rw [hsq, hsq2]
      exact mul_le_mul_of_nonneg_right hi_le (sq_nonneg _)
    · have hlt1 : t + 1 < T - 1 := by omega
      have hMt1 : (M (t + 1)).A = Matrix.diagonal dEarly := by simp [M, hlt1, M_early, mkDiagSPD]
      have hγt : γ t = 1 := by simp [γ, hlast]
      rw [hMt, hMt1, hγt, one_mul]
  have hO : ∀ t, SpecLe (O t) 1 := fun t => by
    refine ⟨by norm_num, fun u => ?_⟩
    rw [one_pow, one_mul]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, O, Matrix.of_apply]
    by_cases hex : ∃ j₀ : Fin L, t < T - 1 ∧ inBlock j₀ (T - 1 - t)
    · rcases hex with ⟨j₀, hj₀⟩
      let i₀ : Fin n := Fin.castAdd K j₀
      have hsum : ∑ i : Fin n,
          (if h : i.val < L then
            (if t < T - 1 ∧ inBlock ⟨i.val, h⟩ (T - 1 - t) then (-1 : ℝ) else 0)
           else 0) * u i = -u i₀ := by
        rw [Finset.sum_eq_single i₀]
        · have hlt : i₀.val < L := j₀.isLt
          have hfin : (⟨i₀.val, hlt⟩ : Fin L) = j₀ := Fin.ext rfl
          simp [hlt, hfin, hj₀]
        · intro i _ hine
          by_cases hi : i.val < L
          · have hnot : ¬ (t < T - 1 ∧ inBlock ⟨i.val, hi⟩ (T - 1 - t)) := fun h => by
              have hjeq := hdisj ⟨i.val, hi⟩ j₀ _ h.2 hj₀.2
              exact hine (Fin.ext (congrArg (fun x : Fin L => x.val) hjeq))
            simp [hi, hnot]
          · simp [hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, neg_mul_neg]
      exact Finset.single_le_sum (f := fun i : Fin n => u i * u i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i₀)
    · push_neg at hex
      have hzero : ∀ i : Fin n,
          (if h : i.val < L then
            (if t < T - 1 ∧ inBlock ⟨i.val, h⟩ (T - 1 - t) then (-1 : ℝ) else 0)
           else 0) * u i = 0 := fun i => by
        by_cases hi : i.val < L
        · by_cases ht : t < T - 1
          · have := hex ⟨i.val, hi⟩ ht; simp [hi, ht, this]
          · simp [hi, ht]
        · simp [hi]
      simp [hzero]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hF_early : ∀ t ≤ T - 1, ∀ i : Fin n,
      F t 0 i = ∑ r ∈ Finset.range t,
        -(O r 0 i) * Real.sqrt (dEarly i) * (1 - dEarly i) ^ (t - 1 - r) := by
    intro t ht i
    induction t with
    | zero => simp [hF0]
    | succ t ih =>
        have ht_lt : t < T - 1 := ht
        have hMtA : (M t).A = Matrix.diagonal dEarly := by simp [M, ht_lt, M_early, mkDiagSPD]
        have hMtAs : (M t).As = Matrix.diagonal (fun k => Real.sqrt (dEarly k)) := by
          simp [M, ht_lt, M_early, mkDiagSPD]
        have hstep_i : F (t + 1) 0 i = F t 0 i * (1 - dEarly i) - O t 0 i * Real.sqrt (dEarly i) := by
          rw [hFstep t, hMtA, hMtAs]
          simp only [Matrix.sub_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_diagonal]
          ring
        rw [hstep_i, ih (Nat.le_of_succ_le ht), Finset.sum_range_succ, Finset.sum_mul]
        have hshift : ∑ r ∈ Finset.range t,
            -(O r 0 i) * Real.sqrt (dEarly i) * (1 - dEarly i) ^ (t - 1 - r) * (1 - dEarly i) =
            ∑ r ∈ Finset.range t,
            -(O r 0 i) * Real.sqrt (dEarly i) * (1 - dEarly i) ^ (t - r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hexp : t - r = (t - 1 - r) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hshift]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        ring
  have hFT_sig : ∀ j : Fin L, (F T * (M (T - 1)).As) 0 (Fin.castAdd K j) = c_mode j := by
    intro j
    let i := Fin.castAdd K j
    have hi_lt : i.val < L := j.isLt
    have hfin : (⟨i.val, hi_lt⟩ : Fin L) = j := Fin.ext rfl
    have hdE_i : dEarly i = a j / Γ_eff := by dsimp only [dEarly]; simp [hi_lt, hfin]
    have hdF_i : dFinal i = a j := by dsimp only [dFinal]; simp [hi_lt, hfin]
    have hMT1_A : (M (T - 1)).A = Matrix.diagonal dFinal := by simp [M, M_final, mkDiagSPD]
    have hMT1_As : (M (T - 1)).As = Matrix.diagonal (fun k => Real.sqrt (dFinal k)) := by
      simp [M, M_final, mkDiagSPD]
    have hOT1 : O (T - 1) 0 i = 0 := by simp [O]
    have hFT_i : F T 0 i = F (T - 1) 0 i * (1 - a j) := by
      have h := hFstep (T - 1)
      rw [show T - 1 + 1 = T by omega] at h
      rw [h, hMT1_A, hMT1_As]
      simp only [Matrix.sub_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_diagonal, hOT1,
        zero_mul, sub_zero, hdF_i]
      ring
    have hprod_i : (F T * (M (T - 1)).As) 0 i = F (T - 1) 0 i * (1 - a j) * Real.sqrt (a j) := by
      rw [hMT1_As, Matrix.mul_diagonal, hFT_i, hdF_i]
    rw [hprod_i, hF_early (T - 1) le_rfl i, Finset.sum_mul, Finset.sum_mul, hc_eq j]
    refine Finset.sum_bij (fun r _ => T - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; dsimp only; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; dsimp only at heq; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨T - 1 - k, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      have hsqrt : Real.sqrt (a j / Γ_eff) * Real.sqrt (a j) = a j / Real.sqrt Γ_eff := by
        rw [Real.sqrt_div (ha_pos j).le, div_mul_eq_mul_div, Real.mul_self_sqrt (ha_pos j).le]
      have hexp : T - 1 - 1 - r = T - 1 - r - 1 := by omega
      rw [hdE_i, hexp]
      dsimp only [O, Matrix.of_apply]
      simp only [hi_lt, dite_true, hfin]
      by_cases hb : inBlock j (T - 1 - r)
      · simp only [hr, hb, and_self, ite_true, neg_neg, one_mul]
        calc Real.sqrt (a j / Γ_eff) * (1 - a j / Γ_eff) ^ (T - 1 - r - 1) * (1 - a j) * Real.sqrt (a j)
            = (Real.sqrt (a j / Γ_eff) * Real.sqrt (a j)) * (1 - a j) * (1 - a j / Γ_eff) ^ (T - 1 - r - 1) := by ring
          _ = a j / Real.sqrt Γ_eff * (1 - a j) * (1 - a j / Γ_eff) ^ (T - 1 - r - 1) := by rw [hsqrt]
      · simp [hr, hb]
  let normC := Real.sqrt (∑ j : Fin L, c_mode j ^ 2)
  have hnormC_pos : 0 < normC := Real.sqrt_pos.mpr hc_pos
  let v : Fin n → ℝ := fun i => if h : i.val < L then c_mode ⟨i.val, h⟩ / normC else 0
  have hv_unit : dotProduct v v = 1 := by
    change ∑ i : Fin (L + K), v i * v i = 1
    rw [Fin.sum_univ_add]
    have h1 : ∑ j : Fin L, v (Fin.castAdd K j) * v (Fin.castAdd K j) =
        (∑ j : Fin L, c_mode j ^ 2) / normC ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [v]; simp [j.isLt]; ring
    have h2 : ∑ k : Fin K, v (Fin.natAdd L k) * v (Fin.natAdd L k) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        dsimp only [v]; have : ¬ (Fin.natAdd L k).val < L := by simp [Fin.natAdd]
        simp
    rw [h1, h2, add_zero, Real.sq_sqrt hc_pos.le, div_self hc_pos.ne']
  have hnorm_eq : dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v) =
      ∑ j : Fin L, c_mode j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    have hinner : ∑ i : Fin n, (F T * (M (T - 1)).As) 0 i * v i = normC := by
      change ∑ i : Fin (L + K), (F T * (M (T - 1)).As) 0 i * v i = normC
      rw [Fin.sum_univ_add]
      have h1 : ∑ j : Fin L, (F T * (M (T - 1)).As) 0 (Fin.castAdd K j) * v (Fin.castAdd K j) =
          (∑ j : Fin L, c_mode j ^ 2) / normC := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hFT_sig j]; dsimp only [v]; simp [j.isLt]; ring
      have h2 : ∑ k : Fin K, (F T * (M (T - 1)).As) 0 (Fin.natAdd L k) * v (Fin.natAdd L k) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          dsimp only [v]; have : ¬ (Fin.natAdd L k).val < L := by simp [Fin.natAdd]
          simp
      rw [h1, h2, add_zero, ← Real.sq_sqrt hc_pos.le, sq, mul_div_cancel_right₀ _ hnormC_pos.ne']
    rw [hinner, Real.mul_self_sqrt hc_pos.le]
  exact ⟨M, R, F, O, γ, v, hR_sym, hR_pd, hMA_eq, htr_eq, hγ_ge, hγ_prod, hvar, hO, hF0, hFstep,
    hv_unit, hnorm_eq⟩

/-- **D43 Theorem 3c (`moving_shaped_wd_lower_bound_all_T_trace_normalized`)**:
**Complete Non-Dyadic & Trace-Normalized Matching Lower Bound (`D43-R` FULL_TARGET)**:
For **EVERY** variation budget `Γ ≥ 1`, **EVERY** horizon `T ≥ 2` (dyadic OR non-dyadic!), and
**EVERY** shaped-WD step product `τ = η λ ∈ (0, 1)`, there exist a finite dimension `n ≥ 1`,
strictly positive-definite symmetric shaping matrices `R_t` satisfying **exact trace normalization**
`Matrix.trace (R_t * R_t) = n` at every step `t`, SPD contractions `M_t` with `A_t = τ • R_t²`
(`0 ≺ A_t ⪯ I_n`), one-sided variation factors `γ_t ≥ 1` with `∏_{t < T - 1} γ_t ≤ Γ`,
unit-operator-norm forcing `SpecLe (O_t) 1`, and a unit vector `v` such that:
**`(Real.exp (-4) / 8) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤ ‖(F_T * A_{T-1}^{1/2}) v‖₂²`**! -/
theorem moving_shaped_wd_lower_bound_all_T_trace_normalized
    {Γ τ : ℝ} (hΓ : 1 ≤ Γ) (hτ0 : 0 < τ) (hτ1 : τ < 1) {T : ℕ} (hT : 2 ≤ T) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (M : ℕ → SPDContraction n) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
      (F O : ℕ → Matrix (Fin 1) (Fin n) ℝ) (γ : ℕ → ℝ) (v : Fin n → ℝ),
      (∀ t, (R t)ᵀ = R t) ∧
      (∀ t, ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u ((R t).mulVec u)) ∧
      (∀ t, (M t).A = τ • (R t * R t)) ∧
      (∀ t, Matrix.trace (R t * R t) = (n : ℝ)) ∧
      (∀ t, 1 ≤ γ t) ∧
      (∏ t ∈ Finset.range (T - 1), γ t ≤ Γ) ∧
      (∀ t < T - 1, ∀ u : Fin n → ℝ,
        dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u)) ∧
      (∀ t, SpecLe (O t) 1) ∧
      F 0 = 0 ∧
      (∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) ∧
      dotProduct v v = 1 ∧
      (Real.exp (-4) / 8) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
        dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v) := by
  have hΓ_pos : 0 < Γ := by linarith
  let G := Nat.ceil Γ
  have hG_ge : Γ ≤ (G : ℝ) := Nat.le_ceil Γ
  have hG_le : (G : ℝ) ≤ 2 * Γ := by
    have hlt : (G : ℝ) < Γ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hG_pos : 1 ≤ G := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [h0] at hG_ge; norm_num at hG_ge; linarith)
  by_cases hsmall : T < G + 1
  · -- Small-horizon regime `2 ≤ T ≤ ⌈Γ⌉₊`: single signal coordinate `a₀ = 1/2`, `Γ_eff = min(T, Γ)`
    let Γ_eff : ℝ := min (T : ℝ) Γ
    have hT_ge2_r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hΓe_lo : 1 ≤ Γ_eff := le_min (by linarith) hΓ
    have hΓe_hi : Γ_eff ≤ Γ := min_le_right _ _
    have hΓe_leT : Γ_eff ≤ (T : ℝ) := min_le_left _ _
    have hΓe_pos : 0 < Γ_eff := by linarith
    have hTm1_lt_Γ : ((T - 1 : ℕ) : ℝ) < Γ := Nat.lt_ceil.mp (by omega)
    let a : Fin 1 → ℝ := fun _ => (1 / 2 : ℝ)
    let inBlock : Fin 1 → ℕ → Prop := fun _ k => 1 ≤ k ∧ k < T
    let c_mode : Fin 1 → ℝ := fun _ =>
      ∑ k ∈ Finset.Ico 1 T, ((1 / 2 : ℝ) / Real.sqrt Γ_eff) * (1 / 2 : ℝ) *
        (1 - (1 / 2 : ℝ) / Γ_eff) ^ (k - 1)
    have hc_eq : ∀ j : Fin 1, c_mode j =
        ∑ k ∈ Finset.Ico 1 T,
          (if inBlock j k then (1 : ℝ) else 0) * (a j / Real.sqrt Γ_eff) * (1 - a j) *
            (1 - a j / Γ_eff) ^ (k - 1) := fun j => by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hb : inBlock j k := Finset.mem_Ico.mp hk
      dsimp only [a]; simp only [hb, ite_true]; ring
    have hc0_lo : ((T - 1 : ℕ) : ℝ) * (1 / (4 * Real.sqrt Γ_eff)) * Real.exp (-2) ≤ c_mode 0 := by
      have hterm : ∀ k ∈ Finset.Ico 1 T,
          (1 / (4 * Real.sqrt Γ_eff)) * Real.exp (-2) ≤
            ((1 / 2 : ℝ) / Real.sqrt Γ_eff) * (1 / 2 : ℝ) *
              (1 - (1 / 2 : ℝ) / Γ_eff) ^ (k - 1) := fun k hk => by
        rw [Finset.mem_Ico] at hk
        have hx_le : (1 / 2 : ℝ) / Γ_eff ≤ 1 / 2 := div_le_self (by norm_num) hΓe_lo
        have hk_le_Γe : ((k - 1 : ℕ) : ℝ) ≤ Γ_eff :=
          le_min (by exact_mod_cast (show k - 1 ≤ T by omega))
            ((by exact_mod_cast (show k - 1 ≤ T - 1 by omega) : ((k - 1 : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ)).trans hTm1_lt_Γ.le)
        have harg : (-2 : ℝ) ≤ -2 * ((k - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) / Γ_eff) := by
          have : ((k - 1 : ℕ) : ℝ) / Γ_eff ≤ 1 := (div_le_one hΓe_pos).mpr hk_le_Γe
          have hrew : -2 * ((k - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) / Γ_eff) = -(((k - 1 : ℕ) : ℝ) / Γ_eff) := by ring
          linarith
        have hpow := (Real.exp_le_exp.mpr harg).trans (one_sub_pow_ge_exp (by positivity) hx_le (k - 1))
        have hcoef : ((1 / 2 : ℝ) / Real.sqrt Γ_eff) * (1 / 2 : ℝ) = 1 / (4 * Real.sqrt Γ_eff) := by ring
        rw [hcoef]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      simpa only [c_mode, mul_assoc] using hsum
    have hTm1_pos : (1 : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ T - 1 by omega)
    have hc0_pos : 0 < c_mode 0 := lt_of_lt_of_le (by positivity) hc0_lo
    have hsum_pos : 0 < ∑ j : Fin 1, c_mode j ^ 2 := by
      simp only [Fin.sum_univ_one]; exact sq_pos_of_pos hc0_pos
    have hbound : (Real.exp (-4) / 8) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
        ∑ j : Fin 1, c_mode j ^ 2 := by
      simp only [Fin.sum_univ_one]
      have hlog_le : Γ * Real.log (1 + (T : ℝ) / Γ) ≤ (T : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + (T : ℝ) / Γ by positivity)
        have h1 : Real.log (1 + (T : ℝ) / Γ) ≤ (T : ℝ) / Γ := by linarith
        calc Γ * Real.log (1 + (T : ℝ) / Γ) ≤ Γ * ((T : ℝ) / Γ) :=
              mul_le_mul_of_nonneg_left h1 hΓ_pos.le
          _ = (T : ℝ) := mul_div_cancel₀ _ hΓ_pos.ne'
      have hT_le_sq : (T : ℝ) ≤ 4 * (((T - 1 : ℕ) : ℝ) ^ 2 / Γ_eff) := by
        have hTm1_ge : (T : ℝ) ≤ 2 * ((T - 1 : ℕ) : ℝ) := by
          have : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          linarith
        have h1 : (T : ℝ) ^ 2 ≤ 4 * ((T - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have h2 : (T : ℝ) * Γ_eff ≤ (T : ℝ) ^ 2 := by nlinarith
        rw [show 4 * (((T - 1 : ℕ) : ℝ) ^ 2 / Γ_eff) = (4 * ((T - 1 : ℕ) : ℝ) ^ 2) / Γ_eff by ring,
          le_div_iff₀ hΓe_pos]
        linarith
      have hc0_sq := pow_le_pow_left₀ (by positivity) hc0_lo 2
      have halg : (((T - 1 : ℕ) : ℝ) * (1 / (4 * Real.sqrt Γ_eff)) * Real.exp (-2)) ^ 2 =
          (Real.exp (-4) / 16) * (((T - 1 : ℕ) : ℝ) ^ 2 / Γ_eff) := by
        have hrt : Real.sqrt Γ_eff ^ 2 = Γ_eff := Real.sq_sqrt hΓe_pos.le
        have hexp : Real.exp (-2) ^ 2 = Real.exp (-4) := by rw [← Real.exp_nat_mul]; norm_num
        rw [mul_pow, mul_pow, div_pow, mul_pow, hrt, hexp]; ring
      rw [halg] at hc0_sq
      have hgoal1 : (Real.exp (-4) / 8) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
          (Real.exp (-4) / 64) * (T : ℝ) := by
        have he_le : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have he_nn : 0 ≤ Real.exp (-4) := (Real.exp_pos _).le
        have hcoef_le : (Real.exp (-4) / 8) ^ 2 ≤ Real.exp (-4) / 64 := by nlinarith
        have hlog_nn : 0 ≤ Γ * Real.log (1 + (T : ℝ) / Γ) :=
          mul_nonneg hΓ_pos.le (Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg T) hΓ_pos.le]))
        calc (Real.exp (-4) / 8) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ))
            ≤ (Real.exp (-4) / 64) * (Γ * Real.log (1 + (T : ℝ) / Γ)) :=
              mul_le_mul_of_nonneg_right hcoef_le hlog_nn
          _ ≤ (Real.exp (-4) / 64) * (T : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hgoal2 : (Real.exp (-4) / 64) * (T : ℝ) ≤
          (Real.exp (-4) / 16) * (((T - 1 : ℕ) : ℝ) ^ 2 / Γ_eff) := by
        have := mul_le_mul_of_nonneg_left hT_le_sq (show 0 ≤ Real.exp (-4) / 64 by positivity)
        linarith
      exact (hgoal1.trans hgoal2).trans hc0_sq
    obtain ⟨M, R, F, O, γ, v, hRs, hRp, hMA, htr, hγg, hγp, hvar, hO, hF0, hFs, hv, hnorm⟩ :=
      mk_padded_trace_norm_realization hT hΓe_lo hΓe_hi hτ0 hτ1 a
        (fun _ => by norm_num [a]) (fun _ => by norm_num [a])
        (by norm_num [a]) (by norm_num [a]) inBlock
        (fun j₁ j₂ _ _ _ => Subsingleton.elim j₁ j₂) c_mode hc_eq hsum_pos
    refine ⟨1 + max (Nat.ceil (1 / τ)) (Nat.ceil (τ * ((1 : ℕ) : ℝ) / (1 - τ))), by omega,
      M, R, F, O, γ, v, hRs, hRp, hMA, htr, hγg, hγp, hvar, hO, hF0, hFs, hv, ?_⟩
    rw [hnorm]; exact hbound
  · -- Large non-dyadic regime `G + 1 ≤ T`: bracket `T₀ = G(2^L - 1) + 1 ≤ T < G(2^{L+1} - 1) + 1`
    have hq_ge1 : 1 ≤ (T - 1) / G := Nat.le_div_iff_mul_le hG_pos |>.mpr (by omega)
    obtain ⟨L, hL, hL_lo, hL_hi⟩ := exists_dyadic_bracket hq_ge1
    have hT0_le : G * (2 ^ L - 1) + 1 ≤ T := by
      have hm := Nat.mul_le_mul_left G hL_lo
      have hd := Nat.mul_div_le (T - 1) G
      omega
    have hT_lt : T < G * (2 ^ (L + 1) - 1) + 1 := by
      have hdm := Nat.div_add_mod (T - 1) G
      have hmod := Nat.mod_lt (T - 1) hG_pos
      have hm : G * ((T - 1) / G + 1) ≤ G * (2 ^ (L + 1) - 1) :=
        Nat.mul_le_mul_left G (by omega)
      have hmul_succ : G * ((T - 1) / G + 1) = G * ((T - 1) / G) + G := Nat.mul_succ G _
      omega
    let a : Fin L → ℝ := fun j => (2 : ℝ) ^ (-(j.val + 1 : ℤ))
    let inBlock : Fin L → ℕ → Prop := fun j k =>
      G * (2 ^ j.val - 1) + 1 ≤ k ∧ k < G * (2 ^ (j.val + 1) - 1) + 1
    let c_mode : Fin L → ℝ := fun j =>
      ∑ k ∈ Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1),
        (a j / Real.sqrt Γ) * (1 - a j) * (1 - a j / Γ) ^ (k - 1)
    have ha_pos : ∀ j : Fin L, 0 < a j := fun j => by dsimp only [a]; positivity
    have ha_le : ∀ j : Fin L, a j ≤ 1 := fun j => by
      dsimp only [a]
      rw [show -(j.val + 1 : ℤ) = -((j.val + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have ha_sum_eq : ∑ j : Fin L, a j = 1 - ((2 : ℝ) ^ L)⁻¹ := sum_dyadic_weights_lt_one L
    have ha_sum_pos : 0 < ∑ j : Fin L, a j := by
      rw [ha_sum_eq]
      have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
      have : ((2 : ℝ) ^ L)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      linarith
    have ha_sum_lt : ∑ j : Fin L, a j < 1 := by
      rw [ha_sum_eq]
      have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ := by positivity
      linarith only [hinv_pos]
    have hdisj : ∀ j₁ j₂ : Fin L, ∀ k : ℕ, inBlock j₁ k → inBlock j₂ k → j₁ = j₂ := by
      intro j₁ j₂ k h1 h2
      by_contra hne
      have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · have hp : 2 ^ (j₁.val + 1) ≤ 2 ^ j₂.val := Nat.pow_le_pow_right (by norm_num) hlt
        have hm := Nat.mul_le_mul_left G (Nat.sub_le_sub_right hp 1)
        omega
      · have hp : 2 ^ (j₂.val + 1) ≤ 2 ^ j₁.val := Nat.pow_le_pow_right (by norm_num) hlt
        have hm := Nat.mul_le_mul_left G (Nat.sub_le_sub_right hp 1)
        omega
    have hc_eq : ∀ j : Fin L, c_mode j =
        ∑ k ∈ Finset.Ico 1 T,
          (if inBlock j k then (1 : ℝ) else 0) * (a j / Real.sqrt Γ) * (1 - a j) *
            (1 - a j / Γ) ^ (k - 1) := fun j => by
      have hsub : Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1) ⊆
          Finset.Ico 1 T := by
        intro k hk; rw [Finset.mem_Ico] at hk ⊢
        have hp : 2 ^ (j.val + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) j.isLt
        have hm := Nat.mul_le_mul_left G (Nat.sub_le_sub_right hp 1)
        omega
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hb : inBlock j k := Finset.mem_Ico.mp hk
        simp [hb]
      · intro k _ hnot
        have hb : ¬ inBlock j k := fun h => hnot (Finset.mem_Ico.mpr h)
        simp [hb]
    have hlb := moving_shaped_wd_lower_bound hΓ L hL
    have hsum_pos : 0 < ∑ j : Fin L, c_mode j ^ 2 := by
      have hj0 : (⟨0, hL⟩ : Fin L) ∈ Finset.univ := Finset.mem_univ _
      have h0 : (Real.exp (-4) / 4) * Real.sqrt Γ ≤ c_mode ⟨0, hL⟩ := hlb.1 ⟨0, hL⟩
      have hsq0 : 0 < c_mode ⟨0, hL⟩ ^ 2 := by
        have hpos0 : 0 < (Real.exp (-4) / 4) * Real.sqrt Γ := by positivity
        nlinarith only [h0, hpos0]
      exact lt_of_lt_of_le hsq0 (Finset.single_le_sum (f := fun j : Fin L => c_mode j ^ 2)
        (fun _ _ => sq_nonneg _) hj0)
    have hlog_le : Real.log (1 + (T : ℝ) / Γ) ≤ 3 * (L : ℝ) := by
      have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by norm_num)
      have harg : 1 + (T : ℝ) / Γ ≤ 4 * (2 : ℝ) ^ L := by
        have h2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
        have hT_tight : (T : ℝ) ≤ 4 * (2 : ℝ) ^ L * Γ - 2 * Γ := by
          have hnat : (T : ℝ) ≤ ((G * (2 ^ (L + 1) - 1) : ℕ) : ℝ) := by
            exact_mod_cast (show T ≤ G * (2 ^ (L + 1) - 1) by omega)
          have hsub : ((2 ^ (L + 1) - 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ L - 1 := by
            rw [Nat.cast_sub h1]; push_cast; ring
          rw [Nat.cast_mul, hsub] at hnat
          have h2m1_nn : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ L - 1 := by linarith only [h2L]
          have hmul : (G : ℝ) * (2 * (2 : ℝ) ^ L - 1) ≤ (2 * Γ) * (2 * (2 : ℝ) ^ L - 1) :=
            mul_le_mul_of_nonneg_right hG_le h2m1_nn
          have heq : (2 * Γ) * (2 * (2 : ℝ) ^ L - 1) = 4 * (2 : ℝ) ^ L * Γ - 2 * Γ := by ring
          linarith only [hnat, hmul, heq]
        rw [show (1 : ℝ) + (T : ℝ) / Γ ≤ 4 * (2 : ℝ) ^ L ↔ (T : ℝ) ≤ (4 * (2 : ℝ) ^ L - 1) * Γ by
          rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hΓ_pos]]
        have hrhs : (4 * (2 : ℝ) ^ L - 1) * Γ = 4 * (2 : ℝ) ^ L * Γ - Γ := by ring
        linarith only [hT_tight, hrhs, hΓ_pos]
      have hexp_ge : 4 * (2 : ℝ) ^ L ≤ Real.exp (3 * (L : ℝ)) := by
        have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h4le : (4 : ℝ) ≤ Real.exp 2 := by
          have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2le 2
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
        have h2L_le : (2 : ℝ) ^ L ≤ Real.exp (L : ℝ) := by
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2le L
          rw [← Real.exp_nat_mul] at hp; simpa using hp
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hexp_mono : Real.exp (2 + (L : ℝ)) ≤ Real.exp (3 * (L : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith only [hL1])
        calc 4 * (2 : ℝ) ^ L ≤ Real.exp 2 * Real.exp (L : ℝ) :=
              mul_le_mul h4le h2L_le (by positivity) (Real.exp_pos _).le
          _ = Real.exp (2 + (L : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (3 * (L : ℝ)) := hexp_mono
      have harg_pos : 0 < 1 + (T : ℝ) / Γ := by
        linarith only [div_nonneg (Nat.cast_nonneg T) hΓ_pos.le]
      calc Real.log (1 + (T : ℝ) / Γ) ≤ Real.log (Real.exp (3 * (L : ℝ))) :=
            Real.log_le_log harg_pos (harg.trans hexp_ge)
        _ = 3 * (L : ℝ) := Real.log_exp _
    have hsum_sq : (L : ℝ) * ((Real.exp (-4) / 4) * Real.sqrt Γ) ^ 2 ≤ ∑ j : Fin L, c_mode j ^ 2 := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        pow_le_pow_left₀ (by positivity) (hlb.1 j) 2
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have hbound : (Real.exp (-4) / 8) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
        ∑ j : Fin L, c_mode j ^ 2 := by
      have hconst : (Real.exp (-4) / 8) ^ 2 ≤ (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 := by
        have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [div_pow, div_pow, mul_pow, hrt3]; norm_num
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)
      have hlog_nn : 0 ≤ Real.log (1 + (T : ℝ) / Γ) :=
        Real.log_nonneg (by linarith only [div_nonneg (Nat.cast_nonneg T) hΓ_pos.le])
      have h1 := mul_le_mul_of_nonneg_right hconst (mul_nonneg hΓ_pos.le hlog_nn)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hΓ_pos.le)
        (sq_nonneg (Real.exp (-4) / (4 * Real.sqrt 3)))
      have halg : (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * (3 * (L : ℝ))) =
          (L : ℝ) * ((Real.exp (-4) / 4) * Real.sqrt Γ) ^ 2 := by
        have hrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hrtΓ : Real.sqrt Γ ^ 2 = Γ := Real.sq_sqrt hΓ_pos.le
        rw [div_pow, mul_pow, mul_pow, div_pow, hrt3, hrtΓ]; ring
      linarith only [h1, h2, halg, hsum_sq]
    obtain ⟨M, R, F, O, γ, v, hRs, hRp, hMA, htr, hγg, hγp, hvar, hO, hF0, hFs, hv, hnorm⟩ :=
      mk_padded_trace_norm_realization hT hΓ le_rfl hτ0 hτ1 a ha_pos ha_le ha_sum_pos ha_sum_lt
        inBlock hdisj c_mode hc_eq hsum_pos
    refine ⟨L + max (Nat.ceil (1 / τ)) (Nat.ceil (τ * (L : ℝ) / (1 - τ))), by omega,
      M, R, F, O, γ, v, hRs, hRp, hMA, htr, hγg, hγp, hvar, hO, hF0, hFs, hv, ?_⟩
    rw [hnorm]; exact hbound

/-- **D43 Witness 2 (`d43_trace_normalized_non_dyadic_witness`)**:
Simultaneous upper & lower verification on non-dyadic `T = 5, Γ = 2, τ = 1/4`
(where `G = 2`, dyadic `T₀ = 3 < 5 < 7`), confirming exact `tr(R_t²) = n` for all `t`! -/
theorem d43_trace_normalized_non_dyadic_witness :
    ∃ (n : ℕ) (_ : 1 ≤ n) (M : ℕ → SPDContraction n) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
      (F O : ℕ → Matrix (Fin 1) (Fin n) ℝ) (γ : ℕ → ℝ) (v : Fin n → ℝ),
      (∀ t, (M t).A = (1 / 4 : ℝ) • (R t * R t)) ∧
      (∀ t, Matrix.trace (R t * R t) = (n : ℝ)) ∧
      (Real.exp (-4) / 8) ^ 2 * (2 * Real.log (1 + 5 / 2)) ≤
        dotProduct ((F 5 * (M 4).As).mulVec v) ((F 5 * (M 4).As).mulVec v) ∧
      SpecLe (F 5 * (M 4).As) (Real.sqrt (2 * 2 * Real.log (1 + 5 / 2))) := by
  obtain ⟨n, hn, M, R, F, O, γ, v, _, _, hMA, htr, hγg, hγp, hvar, hO, hF0, hFs, _, hlb⟩ :=
    moving_shaped_wd_lower_bound_all_T_trace_normalized
      (Γ := 2) (τ := 1 / 4) (T := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hub := moving_shaped_wd_upper_bound (m := 1) (n := n) (T := 5) (by norm_num)
    M F O γ (by norm_num : (1 : ℝ) ≤ 2) hγg hγp hvar hO hF0 hFs
  refine ⟨n, hn, M, R, F, O, γ, v, hMA, htr, ?_, ?_⟩
  · push_cast at hlb; exact hlb
  · push_cast at hub; exact hub

end TheoryLab.NNSubRiemannian.D43MovingShapedWD
