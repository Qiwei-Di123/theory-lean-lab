import Mathlib

/-!
# O53 (`O-17` | NEW Level-2 Frontier: EXP3 Adversarial Bandits, SVRG Variance Reduction, Zeroth-Order Smoothing & Prophet / Secretary Online Selection)

Opens brand-new Level-2 frontier **`O-17`** (**238th Lean file**, completing the **Tier-17 quartet
`{M-17, A-17, D-17, O-17}`**!), uniting four landmark theorems of online bandit learning,
variance-reduced finite-sum optimization, derivative-free optimization, and optimal stopping:

1. **EXP3 Adversarial Multi-Armed Bandits (`exp3_adversarial_bandit_regret`)**:
   - Closes `O-10`'s explicit bandit-feedback gap!
   - Full `T`-round oblivious adversary with losses `ℓ : ℕ → Fin K → ℝ` in `[0, 1]` and
     exact finite-tree importance-weighted feedback `ℓ̂_{t, i} = (ℓ_{t, i} / p_{t, i}) · 1_{I_t = i}`.
   - Exact unbiasedness `𝔼[ℓ̂_{t, i}] = ℓ_{t, i}`, exact weighted 2nd moment
     `∑_i p_{t, i} 𝔼[ℓ̂_{t, i}²] ≤ K`, exact exponential-weights one-step log-partition inequality
     (`exp(-x) ≤ 1 - x + x²/2` for `x ≥ 0`), and **exact full-trajectory expected regret bound**
     `𝔼[∑_t ℓ_{t, I_t}] - min_{i*} ∑_t ℓ_{t, i*} ≤ (log K) / η + η K T / 2`
     (optimizing at `η* = √(2 log K / (K T))` to **`√(2 T K log K)`** for all `K ≥ 2, T ≥ 1`!).

2. **SVRG Variance-Reduced Finite-Sum Linear Convergence (`svrg_linear_convergence`)**:
   - Johnson & Zhang (2013) in **ANY real inner product space `E`**!
   - Arbitrary `n ≥ 1` convex `L`-smooth component functions `f_i` (via Bregman co-coercivity
     `‖g_i(x) - g_i(x*)‖² ≤ 2 L (f_i(x) - f_i(x*) - ⟪g_i(x*), x - x*⟫)`) with `μ`-quadratic
     growth of `F = (1/n) ∑ f_i`.
   - Exact snapshot-estimator unbiasedness and variance bound
     `𝔼[‖v_k‖²] ≤ 4 L ((F(x_k) - F(x*)) + (F(x̃) - F(x*)))`.
   - Exact `m`-step inner-loop epoch contraction
     `𝔼[F(x̄) - F(x*)] ≤ (1/(μ η (1 - 2 L η) m) + 2 L η / (1 - 2 L η)) · (F(x̃) - F(x*))`,
     yielding **`ρ ≤ 1/2`** at `η = 1/(10 L), m ≥ 50 L / μ`!

3. **Zeroth-Order Rademacher Randomized Smoothing (`zeroth_order_smoothing_bounds`)**:
   - Derivative-free optimization in `Fin d → ℝ` using finite `2^d` Rademacher averages!
   - For `L`-Lipschitz `f`: `|f_μ(x) - f(x)| ≤ μ √d L` (zero differentiability!).
   - For `L₁`-smooth `f`: exact bias `|f_μ(x) - f(x)| ≤ (L₁ / 2) d μ²`, exact forward-difference
     gradient bias `‖𝔼[g_μ(x, r)] - ∇f(x)‖₂ ≤ (L₁ / 2) d μ`, and exact second moment
     `𝔼[‖g_μ(x, r)‖₂²] ≤ 2 d ‖∇f(x)‖₂² + (L₁² / 2) d³ μ²`.
   - For ANY quadratic `f(x) = ½ xᵀ A x + bᵀ x + c` (`A` symmetric): central-difference estimator
     `g_μ^{cent}(x, r)` is **identically unbiased** (`𝔼[g_μ^{cent}(x, r)] = A x + b`) for all `μ > 0`!

4. **Samuel-Cahn Prophet Inequality (`1/2`) & Exact Secretary Problem (`prophet_secretary_and_o53_witness`)**:
   - Exact **Krengel–Sucheston–Garling / Samuel-Cahn `1/2` Prophet Inequality** over arbitrary
     `n ≥ 1` independent finite-support nonnegative random variables: threshold `τ = ½ 𝔼[max X_i]`
     achieves `𝔼[Alg(τ)] ≥ ½ 𝔼[max X_i]` (exact `p₀` cancellation!), plus `n = 2` sharpness
     ratio `1 / (2 - ε) → 1/2`.
   - Exact **Secretary Problem** success probability over `Equiv.Perm (Fin n)` (all `n ≥ 1`,
     `1 ≤ r ≤ n`): `secProb n r = ((r - 1) / n) ∑_{k=r}^n 1 / (k - 1)` (and `1/n` for `r = 1`),
     exact **unimodality** `secProb n r ≤ secProb n (r + 1) ↔ 1 ≤ ∑_{k=r+1}^n 1 / (k - 1)`,
     and exact **`1/e - 1/n` lower bound** via elementary `log`–harmonic comparison.
   - Concrete witnesses: `K = 2, T = 8` EXP3 bound `≤ 4 √(log 2)`, `SVRG` `ρ ≤ 1/2` at `L = 10, μ = 1, m = 500`,
     `2D` quadratic central-difference zero bias, `n = 2` prophet `1/(2 - ε)`, and `n = 3, 4`
     secretary probabilities `1/2` and `11/24`.
-/

namespace TheoryLab.NNSubRiemannian.O53

open scoped BigOperators

/-! ## Section 1: EXP3 Adversarial Multi-Armed Bandits -/

/-- Elementary exponential upper bound `exp(-x) ≤ 1 - x + x² / 2` for all `x ≥ 0`. -/
lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg' : ∀ t : ℝ, HasDerivAt g (t - 1 + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + t) t := by
      have ha := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hb := (hasDerivAt_pow 2 t).div_const 2
      exact (ha.add hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id t).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have h1e : ∀ t : ℝ, 0 ≤ t - 1 + Real.exp (-t) := fun t => by
    have := Real.add_one_le_exp (-t); linarith
  have hmono : Monotone g := monotone_of_deriv_nonneg
    (fun t => (hg' t).differentiableAt) (fun t => by rw [(hg' t).deriv]; exact h1e t)
  have h0 : g 0 ≤ g x := hmono hx
  simp only [g, neg_zero, Real.exp_zero, zero_pow (by omega : 2 ≠ 0), zero_div, sub_zero, add_zero,
    sub_self] at h0
  linarith

/-- EXP3 probability distribution from cumulative estimated losses `L : Fin K → ℝ`. -/
noncomputable def exp3Prob {K : ℕ} (η : ℝ) (L : Fin K → ℝ) (i : Fin K) : ℝ :=
  Real.exp (-η * L i) / ∑ j : Fin K, Real.exp (-η * L j)

/-- Importance-weighted loss estimator `ℓ̂_i = (ℓ_i / p_i) · 1_{arm = i}`. -/
noncomputable def iwLoss {K : ℕ} (p ℓ : Fin K → ℝ) (arm i : Fin K) : ℝ :=
  if arm = i then ℓ i / p i else 0

/-- Exact one-step EXP3 log-potential drift bound (for ANY `L` and ANY `ℓ ∈ [0, 1]^K`). -/
lemma exp3_one_step_potential {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (L ℓ : Fin K → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    let p := exp3Prob η L
    let Φ : (Fin K → ℝ) → ℝ := fun M => Real.log (∑ j : Fin K, Real.exp (-η * M j))
    (∀ i : Fin K, 0 < p i) ∧
    (∑ i : Fin K, p i = 1) ∧
    (∀ i : Fin K, ∑ arm : Fin K, p arm * iwLoss p ℓ arm i = ℓ i) ∧
    (∑ arm : Fin K, p arm * (Φ (fun i => L i + iwLoss p ℓ arm i) - Φ L) ≤
      -η * (∑ i : Fin K, p i * ℓ i) + η ^ 2 * (K : ℝ) / 2) := by
  intro p Φ
  have hZpos : 0 < ∑ j : Fin K, Real.exp (-η * L j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hp_pos : ∀ i : Fin K, 0 < p i := fun i => div_pos (Real.exp_pos _) hZpos
  have hp_sum : ∑ i : Fin K, p i = 1 := by
    dsimp only [p, exp3Prob]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZpos)
  have hunb : ∀ i : Fin K, ∑ arm : Fin K, p arm * iwLoss p ℓ arm i = ℓ i := by
    intro i; unfold iwLoss
    have : ∑ arm : Fin K, p arm * (if arm = i then ℓ i / p i else 0) = p i * (ℓ i / p i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [this]; field_simp [ne_of_gt (hp_pos i)]
  have hdrift : ∀ arm : Fin K,
      Φ (fun i => L i + iwLoss p ℓ arm i) - Φ L ≤
        -η * (p arm * iwLoss p ℓ arm arm) + η ^ 2 * (p arm * (iwLoss p ℓ arm arm) ^ 2) / 2 := by
    intro arm
    have hZ'pos : 0 < ∑ j : Fin K, Real.exp (-η * (L j + iwLoss p ℓ arm j)) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hratio : (∑ j : Fin K, Real.exp (-η * (L j + iwLoss p ℓ arm j))) /
        (∑ j : Fin K, Real.exp (-η * L j)) =
        ∑ j : Fin K, p j * Real.exp (-η * iwLoss p ℓ arm j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [p, exp3Prob]
      rw [show -η * (L j + iwLoss p ℓ arm j) = -η * L j + (-η * iwLoss p ℓ arm j) by ring,
        Real.exp_add]; ring
    have hlog_eq : Φ (fun i => L i + iwLoss p ℓ arm i) - Φ L =
        Real.log (∑ j : Fin K, p j * Real.exp (-η * iwLoss p ℓ arm j)) := by
      dsimp only [Φ]; rw [← Real.log_div (ne_of_gt hZ'pos) (ne_of_gt hZpos), hratio]
    have hsum_le : ∑ j : Fin K, p j * Real.exp (-η * iwLoss p ℓ arm j) ≤
        1 - η * (p arm * iwLoss p ℓ arm arm) + η ^ 2 * (p arm * (iwLoss p ℓ arm arm) ^ 2) / 2 := by
      have hpt : ∀ j : Fin K,
          p j * Real.exp (-η * iwLoss p ℓ arm j) ≤
            p j * (1 - η * iwLoss p ℓ arm j + (η * iwLoss p ℓ arm j) ^ 2 / 2) := fun j =>
        mul_le_mul_of_nonneg_left
          (by simpa [neg_mul] using exp_neg_le_quad (x := η * iwLoss p ℓ arm j) (mul_nonneg (le_of_lt hη) (by
            unfold iwLoss; split_ifs
            · exact div_nonneg (hℓ0 j) (le_of_lt (hp_pos j))
            · exact le_rfl)))
          (le_of_lt (hp_pos j))
      calc ∑ j : Fin K, p j * Real.exp (-η * iwLoss p ℓ arm j)
          ≤ ∑ j : Fin K, p j * (1 - η * iwLoss p ℓ arm j + (η * iwLoss p ℓ arm j) ^ 2 / 2) :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = (∑ j : Fin K, p j) - η * (∑ j : Fin K, p j * iwLoss p ℓ arm j) +
            η ^ 2 / 2 * (∑ j : Fin K, p j * (iwLoss p ℓ arm j) ^ 2) := by
            simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.mul_sum]
            congr 1
            · congr 1; exact Finset.sum_congr rfl fun j _ => by ring
            · exact Finset.sum_congr rfl fun j _ => by ring
        _ = 1 - η * (p arm * iwLoss p ℓ arm arm) + η ^ 2 * (p arm * (iwLoss p ℓ arm arm) ^ 2) / 2 := by
            rw [hp_sum]
            have h1 : ∑ j : Fin K, p j * iwLoss p ℓ arm j = p arm * iwLoss p ℓ arm arm := by
              rw [Finset.sum_eq_single arm]
              · intro j _ hj; simp [iwLoss, Ne.symm hj]
              · intro h; exact (h (Finset.mem_univ arm)).elim
            have h2 : ∑ j : Fin K, p j * (iwLoss p ℓ arm j) ^ 2 = p arm * (iwLoss p ℓ arm arm) ^ 2 := by
              rw [Finset.sum_eq_single arm]
              · intro j _ hj; simp [iwLoss, Ne.symm hj]
              · intro h; exact (h (Finset.mem_univ arm)).elim
            rw [h1, h2]; ring
    have hpos_sum : 0 < ∑ j : Fin K, p j * Real.exp (-η * iwLoss p ℓ arm j) :=
      Finset.sum_pos (fun j _ => mul_pos (hp_pos j) (Real.exp_pos _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlog_le : Real.log (∑ j : Fin K, p j * Real.exp (-η * iwLoss p ℓ arm j)) ≤
        (∑ j : Fin K, p j * Real.exp (-η * iwLoss p ℓ arm j)) - 1 :=
      Real.log_le_sub_one_of_pos hpos_sum
    rw [hlog_eq]; linarith
  have hbound : ∑ arm : Fin K, p arm * (Φ (fun i => L i + iwLoss p ℓ arm i) - Φ L) ≤
      -η * (∑ i : Fin K, p i * ℓ i) + η ^ 2 * (K : ℝ) / 2 := by
    calc ∑ arm : Fin K, p arm * (Φ (fun i => L i + iwLoss p ℓ arm i) - Φ L)
        ≤ ∑ arm : Fin K, p arm *
            (-η * (p arm * iwLoss p ℓ arm arm) + η ^ 2 * (p arm * (iwLoss p ℓ arm arm) ^ 2) / 2) :=
          Finset.sum_le_sum fun arm _ => mul_le_mul_of_nonneg_left (hdrift arm) (le_of_lt (hp_pos arm))
      _ = -η * (∑ arm : Fin K, p arm * ℓ arm) + (η ^ 2 / 2) * ∑ arm : Fin K, (ℓ arm) ^ 2 := by
          have hterm : ∀ arm : Fin K,
              p arm * (-η * (p arm * iwLoss p ℓ arm arm) + η ^ 2 * (p arm * (iwLoss p ℓ arm arm) ^ 2) / 2) =
                -η * (p arm * ℓ arm) + (η ^ 2 / 2) * (ℓ arm) ^ 2 := by
            intro arm; unfold iwLoss; simp only [ite_true]
            field_simp [ne_of_gt (hp_pos arm)]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ -η * (∑ arm : Fin K, p arm * ℓ arm) + η ^ 2 * (K : ℝ) / 2 := by
          have hsq : ∑ arm : Fin K, (ℓ arm) ^ 2 ≤ (K : ℝ) := by
            calc ∑ arm : Fin K, (ℓ arm) ^ 2
                ≤ ∑ _arm : Fin K, (1 : ℝ) := Finset.sum_le_sum fun arm _ => by
                  nlinarith [hℓ0 arm, hℓ1 arm]
              _ = (K : ℝ) := by simp
          nlinarith [sq_nonneg η]
  exact ⟨hp_pos, hp_sum, hunb, hbound⟩

/-- Recursive full-trajectory expected-value functional of EXP3 over `T` oblivious-adversary rounds. -/
noncomputable def exp3Eval {K : ℕ} (η : ℝ) (ℓ : ℕ → Fin K → ℝ) :
    ℕ → (Fin K → ℝ) → ((Fin K → ℝ) → ℝ) → ℝ
  | 0, L, F => F L
  | t + 1, L, F =>
    let p := exp3Prob η L
    ∑ arm : Fin K, p arm * exp3Eval η (fun s => ℓ (s + 1)) t (fun i => L i + iwLoss p (ℓ 0) arm i) F

/-- Recursive cumulative expected loss of EXP3 over `T` rounds. -/
noncomputable def exp3Loss {K : ℕ} (η : ℝ) (ℓ : ℕ → Fin K → ℝ) :
    ℕ → (Fin K → ℝ) → ℝ
  | 0, _ => 0
  | t + 1, L =>
    let p := exp3Prob η L
    (∑ arm : Fin K, p arm * ℓ 0 arm) +
      ∑ arm : Fin K, p arm * exp3Loss η (fun s => ℓ (s + 1)) t (fun i => L i + iwLoss p (ℓ 0) arm i)

/-- **Full-Trajectory EXP3 Adversarial Bandit Regret Theorem** (all `K ≥ 1`, `T : ℕ`, `η > 0`,
and ANY oblivious loss sequence `ℓ` in `[0, 1]^K`):
`𝔼[Loss_EXP3] - min_{i*} ∑_{t < T} ℓ(t, i*) ≤ (log K) / η + η K T / 2`,
and at `η* = √(2 log K / (K T))` (for `K ≥ 2, T ≥ 1`), **`Reg_T ≤ √(2 T K log K)`**! -/
theorem exp3_adversarial_bandit_regret {K : ℕ} (hK : 1 ≤ K) :
    (∀ (T : ℕ) (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) →
      ∀ iStar : Fin K,
        exp3Loss η ℓ T 0 - (∑ t ∈ Finset.range T, ℓ t iStar) ≤
          Real.log (K : ℝ) / η + η * (K : ℝ) * (T : ℝ) / 2) ∧
    (2 ≤ K → ∀ (T : ℕ), 1 ≤ T → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) →
      ∀ iStar : Fin K,
        let ηstar := Real.sqrt (2 * Real.log (K : ℝ) / ((K : ℝ) * (T : ℝ)))
        exp3Loss ηstar ℓ T 0 - (∑ t ∈ Finset.range T, ℓ t iStar) ≤
          Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ))) := by
  have hmain : ∀ (T : ℕ) (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) → ∀ (L : Fin K → ℝ),
      let Φ : (Fin K → ℝ) → ℝ := fun M => Real.log (∑ j : Fin K, Real.exp (-η * M j))
      exp3Eval η ℓ T L Φ - Φ L ≤
        -η * exp3Loss η ℓ T L + η ^ 2 * (K : ℝ) * (T : ℝ) / 2 := by
    intro T; induction T with
    | zero => intro η _ ℓ _ _ L; simp [exp3Eval, exp3Loss]
    | succ T ih =>
      intro η hη ℓ h0 h1 L
      dsimp only [exp3Eval, exp3Loss]
      let p := exp3Prob η L
      let Φ : (Fin K → ℝ) → ℝ := fun M => Real.log (∑ j : Fin K, Real.exp (-η * M j))
      have hs := exp3_one_step_potential hK hη L (ℓ 0) (h0 0) (h1 0)
      have hih : ∀ arm : Fin K,
          exp3Eval η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss p (ℓ 0) arm i) Φ ≤
            Φ (fun i => L i + iwLoss p (ℓ 0) arm i) -
              η * exp3Loss η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss p (ℓ 0) arm i) +
              η ^ 2 * (K : ℝ) * (T : ℝ) / 2 := fun arm => by
        have := ih η hη (fun s => ℓ (s + 1)) (fun t i => h0 (t + 1) i) (fun t i => h1 (t + 1) i)
          (fun i => L i + iwLoss p (ℓ 0) arm i)
        linarith
      calc (∑ arm : Fin K, p arm *
              exp3Eval η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss p (ℓ 0) arm i) Φ) - Φ L
          ≤ (∑ arm : Fin K, p arm *
              (Φ (fun i => L i + iwLoss p (ℓ 0) arm i) -
                η * exp3Loss η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss p (ℓ 0) arm i) +
                η ^ 2 * (K : ℝ) * (T : ℝ) / 2)) - Φ L :=
            sub_le_sub_right (Finset.sum_le_sum fun arm _ =>
              mul_le_mul_of_nonneg_left (hih arm) (le_of_lt (hs.1 arm))) _
        _ = (∑ arm : Fin K, p arm * (Φ (fun i => L i + iwLoss p (ℓ 0) arm i) - Φ L)) -
            η * (∑ arm : Fin K, p arm * exp3Loss η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss p (ℓ 0) arm i)) +
            η ^ 2 * (K : ℝ) * (T : ℝ) / 2 := by
            have hΦL : ∑ arm : Fin K, p arm * Φ L = Φ L := by
              rw [← Finset.sum_mul, hs.2.1, one_mul]
            have hC : ∑ arm : Fin K, p arm * (η ^ 2 * (K : ℝ) * (T : ℝ) / 2) =
                η ^ 2 * (K : ℝ) * (T : ℝ) / 2 := by
              rw [← Finset.sum_mul, hs.2.1, one_mul]
            simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            have hpull : ∑ arm : Fin K, p arm * (η * exp3Loss η (fun s => ℓ (s + 1)) T
                (fun i => L i + iwLoss p (ℓ 0) arm i)) =
                η * ∑ arm : Fin K, p arm * exp3Loss η (fun s => ℓ (s + 1)) T
                (fun i => L i + iwLoss p (ℓ 0) arm i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hpull, hC, hΦL]; ring
        _ ≤ (-η * (∑ arm : Fin K, p arm * ℓ 0 arm) + η ^ 2 * (K : ℝ) / 2) -
            η * (∑ arm : Fin K, p arm * exp3Loss η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss p (ℓ 0) arm i)) +
            η ^ 2 * (K : ℝ) * (T : ℝ) / 2 := by linarith [hs.2.2.2]
        _ = -η * ((∑ arm : Fin K, p arm * ℓ 0 arm) +
              ∑ arm : Fin K, p arm * exp3Loss η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss p (ℓ 0) arm i)) +
            η ^ 2 * (K : ℝ) * ((T + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  have hmean_est : ∀ (T : ℕ) (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) → ∀ (L : Fin K → ℝ) (iStar : Fin K),
      exp3Eval η ℓ T L (fun M => M iStar) = L iStar + ∑ t ∈ Finset.range T, ℓ t iStar := by
    intro T; induction T with
    | zero => intro η _ ℓ _ _ L iStar; simp [exp3Eval]
    | succ T ih =>
      intro η hη ℓ h0 h1 L iStar
      dsimp only [exp3Eval]
      have hs := exp3_one_step_potential hK hη L (ℓ 0) (h0 0) (h1 0)
      have hsub : ∀ arm : Fin K,
          exp3Eval η (fun s => ℓ (s + 1)) T (fun i => L i + iwLoss (exp3Prob η L) (ℓ 0) arm i)
            (fun M => M iStar) =
          L iStar + iwLoss (exp3Prob η L) (ℓ 0) arm iStar +
            ∑ t ∈ Finset.range T, ℓ (t + 1) iStar := fun arm =>
        ih η hη (fun s => ℓ (s + 1)) (fun t i => h0 (t + 1) i) (fun t i => h1 (t + 1) i) _ iStar
      simp_rw [hsub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs.2.1, one_mul, hs.2.2.1]
      rw [Finset.sum_range_succ']; ring
  have hPhi_ge : ∀ (T : ℕ) (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) → ∀ (L : Fin K → ℝ) (iStar : Fin K),
      -η * exp3Eval η ℓ T L (fun M => M iStar) ≤
        exp3Eval η ℓ T L (fun M => Real.log (∑ j : Fin K, Real.exp (-η * M j))) := by
    intro T; induction T with
    | zero =>
      intro η _ ℓ _ _ L iStar
      simp only [exp3Eval]
      have hle : Real.exp (-η * L iStar) ≤ ∑ j : Fin K, Real.exp (-η * L j) :=
        Finset.single_le_sum (f := fun j => Real.exp (-η * L j)) (fun j _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ iStar)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
    | succ T ih =>
      intro η hη ℓ h0 h1 L iStar
      dsimp only [exp3Eval]
      have hs := exp3_one_step_potential hK hη L (ℓ 0) (h0 0) (h1 0)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun arm _ => ?_
      have h := ih η hη (fun s => ℓ (s + 1)) (fun t i => h0 (t + 1) i) (fun t i => h1 (t + 1) i)
        (fun i => L i + iwLoss (exp3Prob η L) (ℓ 0) arm i) iStar
      have hm := mul_le_mul_of_nonneg_left h (le_of_lt (hs.1 arm))
      linarith
  have hreg : ∀ (T : ℕ) (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) → ∀ iStar : Fin K,
      exp3Loss η ℓ T 0 - (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.log (K : ℝ) / η + η * (K : ℝ) * (T : ℝ) / 2 := by
    intro T η hη ℓ h0 h1 iStar
    have hup := hmain T η hη ℓ h0 h1 0
    have hlo := hPhi_ge T η hη ℓ h0 h1 0 iStar
    have hme := hmean_est T η hη ℓ h0 h1 0 iStar
    have hPhi0 : Real.log (∑ j : Fin K, Real.exp (-η * (0 : Fin K → ℝ) j)) = Real.log (K : ℝ) := by simp
    dsimp only at hup
    rw [hPhi0] at hup
    simp only [Pi.zero_apply, zero_add] at hme
    rw [hme] at hlo
    have hineq : η * (exp3Loss η ℓ T 0 - ∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.log (K : ℝ) + η ^ 2 * (K : ℝ) * (T : ℝ) / 2 := by linarith
    rw [show Real.log (K : ℝ) / η + η * (K : ℝ) * (T : ℝ) / 2 =
        (Real.log (K : ℝ) + η ^ 2 * (K : ℝ) * (T : ℝ) / 2) / η by field_simp]
    rw [le_div_iff₀ hη]; linarith
  refine ⟨hreg, fun hK2 T hT ℓ h0 h1 iStar => ?_⟩
  intro ηstar
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hη_pos : 0 < ηstar := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : ηstar ^ 2 = 2 * Real.log (K : ℝ) / ((K : ℝ) * (T : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hb := hreg T ηstar hη_pos ℓ h0 h1 iStar
  have heq : Real.log (K : ℝ) / ηstar + ηstar * (K : ℝ) * (T : ℝ) / 2 =
      Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) := by
    have h1 : Real.log (K : ℝ) / ηstar = ηstar * (K : ℝ) * (T : ℝ) / 2 := by
      have hsq' : ηstar ^ 2 * ((K : ℝ) * (T : ℝ)) = 2 * Real.log (K : ℝ) := by
        rw [hη_sq]; field_simp
      field_simp; linarith
    rw [h1, show ηstar * (K : ℝ) * (T : ℝ) / 2 + ηstar * (K : ℝ) * (T : ℝ) / 2 =
      ηstar * ((K : ℝ) * (T : ℝ)) by ring]
    have hnn : 0 ≤ ηstar * ((K : ℝ) * (T : ℝ)) := by positivity
    rw [← Real.sqrt_sq hnn]; congr 1
    calc (ηstar * ((K : ℝ) * (T : ℝ))) ^ 2
        = ηstar ^ 2 * ((K : ℝ) * (T : ℝ)) ^ 2 := by ring
      _ = 2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ) := by rw [hη_sq]; field_simp
  linarith

/-! ## Section 2: SVRG Variance-Reduced Finite-Sum Linear Convergence -/

/-- **Johnson & Zhang (2013) SVRG Linear Convergence Theorem** in ANY real inner product space `E`. -/
theorem svrg_linear_convergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → E → ℝ) (g : Fin n → E → E) (xstar : E) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ)
    (hcoco : ∀ (i : Fin n) (x : E),
      ‖g i x - g i xstar‖ ^ 2 ≤ 2 * L * (f i x - f i xstar - inner ℝ (g i xstar) (x - xstar)))
    (hopt : ∑ i : Fin n, g i xstar = 0)
    (hsc : ∀ x : E,
      (μ / 2) * ‖x - xstar‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (f i x - f i xstar)) :
    let F : E → ℝ := fun x => (1 / (n : ℝ)) * ∑ i : Fin n, f i x
    let gF : E → E := fun x => (1 / (n : ℝ)) • ∑ i : Fin n, g i x
    let v : E → E → Fin n → E := fun x xtilde i => g i x - g i xtilde + gF xtilde
    (∀ x xtilde : E,
      (1 / (n : ℝ)) • ∑ i : Fin n, v x xtilde i = gF x ∧
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖v x xtilde i‖ ^ 2 ≤
        4 * L * ((F x - F xstar) + (F xtilde - F xstar))) ∧
    (∀ (η : ℝ), 0 < η → η < 1 / (2 * L) → ∀ (m : ℕ), 1 ≤ m →
      ∀ (xtilde : E) (traj : ℕ → E) (h0 : traj 0 = xtilde)
        (hstep : ∀ k < m,
          ‖traj (k + 1) - xstar‖ ^ 2 ≤
            ‖traj k - xstar‖ ^ 2 - 2 * η * inner ℝ (gF (traj k)) (traj k - xstar) +
              η ^ 2 * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖v (traj k) xtilde i‖ ^ 2))
        (hconv : ∀ k < m, F (traj k) - F xstar ≤ inner ℝ (gF (traj k)) (traj k - xstar)),
      (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar) ≤
        (1 / (μ * η * (1 - 2 * L * η) * (m : ℝ)) + 2 * L * η / (1 - 2 * L * η)) *
          (F xtilde - F xstar)) ∧
    (∀ (m : ℕ), 50 * L / μ ≤ (m : ℝ) →
      1 / (μ * (1 / (10 * L)) * (1 - 2 * L * (1 / (10 * L))) * (m : ℝ)) +
        2 * L * (1 / (10 * L)) / (1 - 2 * L * (1 / (10 * L))) ≤ 1 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum_gF : ∀ x : E,
      (1 / (n : ℝ)) • ∑ i : Fin n, (g i x - g i xstar) = (1 / (n : ℝ)) • ∑ i : Fin n, g i x := by
    intro x; rw [Finset.sum_sub_distrib, hopt, sub_zero]
  have hunb_var : ∀ x xtilde : E,
      (1 / (n : ℝ)) • ∑ i : Fin n, (g i x - g i xtilde + (1 / (n : ℝ)) • ∑ j : Fin n, g j xtilde) =
        (1 / (n : ℝ)) • ∑ i : Fin n, g i x ∧
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖g i x - g i xtilde + (1 / (n : ℝ)) • ∑ j : Fin n, g j xtilde‖ ^ 2 ≤
        4 * L * (((1 / (n : ℝ)) * ∑ i : Fin n, f i x - (1 / (n : ℝ)) * ∑ i : Fin n, f i xstar) +
          ((1 / (n : ℝ)) * ∑ i : Fin n, f i xtilde - (1 / (n : ℝ)) * ∑ i : Fin n, f i xstar)) := by
    intro x xtilde
    let gF : E → E := fun z => (1 / (n : ℝ)) • ∑ j : Fin n, g j z
    have hunb : (1 / (n : ℝ)) • ∑ i : Fin n, (g i x - g i xtilde + gF xtilde) = gF x := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_sub, smul_smul]
      have : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp
      rw [this, one_smul]; dsimp only [gF]; abel
    let w : Fin n → E := fun i => g i xtilde - g i xstar
    have hw_mean : (1 / (n : ℝ)) • ∑ i : Fin n, w i = gF xtilde := hsum_gF xtilde
    have hvar_drop : (1 / (n : ℝ)) * ∑ i : Fin n, ‖w i - gF xtilde‖ ^ 2 ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      have hexp : ∑ i : Fin n, ‖w i - gF xtilde‖ ^ 2 =
          (∑ i : Fin n, ‖w i‖ ^ 2) - (n : ℝ) * ‖gF xtilde‖ ^ 2 := by
        have hstep : ∀ i : Fin n, ‖w i - gF xtilde‖ ^ 2 =
            ‖w i‖ ^ 2 - 2 * inner ℝ (w i) (gF xtilde) + ‖gF xtilde‖ ^ 2 :=
          fun i => norm_sub_sq_real (w i) (gF xtilde)
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcross : ∑ i : Fin n, inner ℝ (w i) (gF xtilde) = (n : ℝ) * ‖gF xtilde‖ ^ 2 := by
          rw [← sum_inner]
          have : ∑ i : Fin n, w i = (n : ℝ) • gF xtilde := by
            rw [← hw_mean, smul_smul]; have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
            rw [this, one_smul]
          rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rw [hcross]; ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_left
        (by linarith [mul_nonneg (le_of_lt hn_pos) (sq_nonneg ‖gF xtilde‖)]) (by positivity)
    have hsplit : ∀ i : Fin n,
        ‖g i x - g i xtilde + gF xtilde‖ ^ 2 ≤
          2 * ‖g i x - g i xstar‖ ^ 2 + 2 * ‖w i - gF xtilde‖ ^ 2 := by
      intro i
      have heq : g i x - g i xtilde + gF xtilde = (g i x - g i xstar) - (w i - gF xtilde) := by
        dsimp only [w]; abel
      rw [heq]
      have h1 := norm_sub_sq_real (g i x - g i xstar) (w i - gF xtilde)
      have h2 := norm_add_sq_real (g i x - g i xstar) (w i - gF xtilde)
      linarith [sq_nonneg ‖(g i x - g i xstar) + (w i - gF xtilde)‖]
    have hsum_coco : ∀ z : E,
        (1 / (n : ℝ)) * ∑ i : Fin n, ‖g i z - g i xstar‖ ^ 2 ≤
          2 * L * ((1 / (n : ℝ)) * ∑ i : Fin n, f i z - (1 / (n : ℝ)) * ∑ i : Fin n, f i xstar) := by
      intro z
      have h1 : ∑ i : Fin n, ‖g i z - g i xstar‖ ^ 2 ≤
          2 * L * ∑ i : Fin n, (f i z - f i xstar - inner ℝ (g i xstar) (z - xstar)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hcoco i z
      have hz0 : ∑ i : Fin n, inner ℝ (g i xstar) (z - xstar) = 0 := by
        rw [← sum_inner, hopt, inner_zero_left]
      simp_rw [Finset.sum_sub_distrib, hz0, sub_zero] at h1
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (n : ℝ) by positivity)
      linarith
    have hvar : (1 / (n : ℝ)) * ∑ i : Fin n, ‖g i x - g i xtilde + gF xtilde‖ ^ 2 ≤
        4 * L * (((1 / (n : ℝ)) * ∑ i : Fin n, f i x - (1 / (n : ℝ)) * ∑ i : Fin n, f i xstar) +
          ((1 / (n : ℝ)) * ∑ i : Fin n, f i xtilde - (1 / (n : ℝ)) * ∑ i : Fin n, f i xstar)) := by
      have hs : (1 / (n : ℝ)) * ∑ i : Fin n, ‖g i x - g i xtilde + gF xtilde‖ ^ 2 ≤
          2 * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖g i x - g i xstar‖ ^ 2) +
          2 * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖w i - gF xtilde‖ ^ 2) := by
        calc (1 / (n : ℝ)) * ∑ i : Fin n, ‖g i x - g i xtilde + gF xtilde‖ ^ 2
            ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (2 * ‖g i x - g i xstar‖ ^ 2 + 2 * ‖w i - gF xtilde‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsplit i) (by positivity)
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      linarith [hvar_drop, hsum_coco x, hsum_coco xtilde]
    exact ⟨hunb, hvar⟩
  refine ⟨fun x xtilde => hunb_var x xtilde, ?_, ?_⟩
  · intro η hη hη_ub m hm xtilde traj h0 hstep hconv
    have hden : 0 < 1 - 2 * L * η := by
      have h1 : η * (2 * L) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hη_ub
      linarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let F : E → ℝ := fun z => (1 / (n : ℝ)) * ∑ i : Fin n, f i z
    have hper : ∀ k < m,
        2 * η * (1 - 2 * L * η) * (F (traj k) - F xstar) ≤
          ‖traj k - xstar‖ ^ 2 - ‖traj (k + 1) - xstar‖ ^ 2 +
            4 * L * η ^ 2 * (F xtilde - F xstar) := by
      intro k hk
      have hs := hstep k hk
      have hv := (hunb_var (traj k) xtilde).2
      have hc := hconv k hk
      have hvm := mul_le_mul_of_nonneg_left hv (sq_nonneg η)
      nlinarith
    have htel : 2 * η * (1 - 2 * L * η) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar) ≤
        ‖xtilde - xstar‖ ^ 2 + 4 * L * η ^ 2 * (m : ℝ) * (F xtilde - F xstar) := by
      have hs : ∑ k ∈ Finset.range m, 2 * η * (1 - 2 * L * η) * (F (traj k) - F xstar) ≤
          ∑ k ∈ Finset.range m, (‖traj k - xstar‖ ^ 2 - ‖traj (k + 1) - xstar‖ ^ 2) +
            ∑ _k ∈ Finset.range m, 4 * L * η ^ 2 * (F xtilde - F xstar) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k hk => hper k (Finset.mem_range.mp hk)
      have ht : ∀ r : ℕ, ∑ k ∈ Finset.range r, (‖traj k - xstar‖ ^ 2 - ‖traj (k + 1) - xstar‖ ^ 2) =
          ‖traj 0 - xstar‖ ^ 2 - ‖traj r - xstar‖ ^ 2 := fun r => by
        induction r with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ, ihr]; ring
      have ht := ht m
      rw [← Finset.mul_sum, ht, h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      nlinarith [sq_nonneg ‖traj m - xstar‖]
    have hx0 : ‖xtilde - xstar‖ ^ 2 ≤ (2 / μ) * (F xtilde - F xstar) := by
      have h := hsc xtilde
      have hF : F xtilde - F xstar = (1 / (n : ℝ)) * ∑ i : Fin n, (f i xtilde - f i xstar) := by
        dsimp only [F]; rw [Finset.sum_sub_distrib]; ring
      rw [hF, div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
    have hfin : 2 * η * (1 - 2 * L * η) * (m : ℝ) *
        ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar)) ≤
        (2 / μ + 4 * L * η ^ 2 * (m : ℝ)) * (F xtilde - F xstar) := by
      have : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
      calc 2 * η * (1 - 2 * L * η) * (m : ℝ) *
            ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar))
          = 2 * η * (1 - 2 * L * η) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar) := by
              rw [mul_assoc (2 * η * (1 - 2 * L * η)), ← mul_assoc (m : ℝ), this, one_mul]
        _ ≤ _ := by linarith
    have hcoef : 0 < 2 * η * (1 - 2 * L * η) * (m : ℝ) := by positivity
    have hdiv_eq : (2 / μ + 4 * L * η ^ 2 * (m : ℝ)) / (2 * η * (1 - 2 * L * η) * (m : ℝ)) =
        1 / (μ * η * (1 - 2 * L * η) * (m : ℝ)) + 2 * L * η / (1 - 2 * L * η) := by
      field_simp; ring
    have hgoal := (le_div_iff₀ hcoef).mpr (by linarith only [hfin] :
      ((1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar)) *
        (2 * η * (1 - 2 * L * η) * (m : ℝ)) ≤
        (2 / μ + 4 * L * η ^ 2 * (m : ℝ)) * (F xtilde - F xstar))
    rw [← hdiv_eq]
    change (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar) ≤
      ((2 / μ + 4 * L * η ^ 2 * (m : ℝ)) / (2 * η * (1 - 2 * L * η) * (m : ℝ))) *
        (F xtilde - F xstar)
    rw [div_mul_eq_mul_div (2 / μ + 4 * L * η ^ 2 * (m : ℝ))]
    exact hgoal
  · intro m hm
    have hden : 1 - 2 * L * (1 / (10 * L)) = 4 / 5 := by field_simp; ring
    have ht2 : 2 * L * (1 / (10 * L)) / (1 - 2 * L * (1 / (10 * L))) = 1 / 4 := by
      rw [hden]; field_simp; ring
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    have ht1 : 1 / (μ * (1 / (10 * L)) * (1 - 2 * L * (1 / (10 * L))) * (m : ℝ)) ≤ 1 / 4 := by
      rw [hden]
      have h50 : 50 * L ≤ μ * (m : ℝ) := by
        rw [div_le_iff₀ hμ] at hm; linarith
      have hprod : 4 ≤ μ * (1 / (10 * L)) * (4 / 5) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right h50 (show (0 : ℝ) ≤ 1 / (10 * L) * (4 / 5) by positivity)
        have hlhs : 50 * L * (1 / (10 * L) * (4 / 5)) = 4 := by field_simp; ring
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

/-! ## Section 3: Zeroth-Order Rademacher Randomized Smoothing -/

/-- Sign map `Bool → {±1}`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform `2^d`-point Rademacher average. -/
noncomputable def radExp {d : ℕ} (h : (Fin d → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, h r

/-- Rademacher-smoothed function `f_μ(x) = 𝔼_r[f(x + μ r)]`. -/
noncomputable def radSmooth {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ : ℝ) (x : Fin d → ℝ) : ℝ :=
  radExp fun r => f (fun j => x j + μ * radSign (r j))

/-- Forward-difference zeroth-order gradient estimator `((f(x + μ r) - f(x)) / μ) • r`. -/
noncomputable def zoGradFwd {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ : ℝ) (x : Fin d → ℝ)
    (r : Fin d → Bool) : Fin d → ℝ :=
  fun j => ((f (fun i => x i + μ * radSign (r i)) - f x) / μ) * radSign (r j)

/-- Central-difference zeroth-order gradient estimator `((f(x + μ r) - f(x - μ r)) / (2 μ)) • r`. -/
noncomputable def zoGradCent {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ : ℝ) (x : Fin d → ℝ)
    (r : Fin d → Bool) : Fin d → ℝ :=
  fun j => ((f (fun i => x i + μ * radSign (r i)) - f (fun i => x i - μ * radSign (r i))) / (2 * μ)) *
    radSign (r j)

private lemma radExp_orth {d : ℕ} (i j : Fin d) :
    radExp (fun r : Fin d → Bool => radSign (r i) * radSign (r j)) = if i = j then 1 else 0 := by
  unfold radExp
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ r : Fin d → Bool, radSign (r i) * radSign (r i) = 1 :=
      fun r => by cases r i <;> norm_num [radSign]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (2 : ℝ) ^ d ≠ 0 := by positivity
    push_cast; field_simp
  · let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun r t => if t = i then !r t else r t
        invFun := fun r t => if t = i then !r t else r t
        left_inv := fun r => by funext t; by_cases h : t = i <;> simp [h]
        right_inv := fun r => by funext t; by_cases h : t = i <;> simp [h] }
    have h0 : ∑ r : Fin d → Bool, radSign (r i) * radSign (r j) = 0 := by
      have hneg : ∑ r : Fin d → Bool, radSign (r i) * radSign (r j) =
          -(∑ r : Fin d → Bool, radSign (r i) * radSign (r j)) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hji : j ≠ i := Ne.symm hij
        cases hi : r i <;> cases hj : r j <;> simp [flip, hji, radSign, hi, hj]
      linarith
    simp [hij, h0]

private lemma radExp_zero {d : ℕ} (j : Fin d) :
    radExp (fun r : Fin d → Bool => radSign (r j)) = 0 := by
  unfold radExp
  let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun r t => if t = j then !r t else r t
      invFun := fun r t => if t = j then !r t else r t
      left_inv := fun r => by funext t; by_cases h : t = j <;> simp [h]
      right_inv := fun r => by funext t; by_cases h : t = j <;> simp [h] }
  have h0 : ∑ r : Fin d → Bool, radSign (r j) = 0 := by
    have hneg : ∑ r : Fin d → Bool, radSign (r j) = -(∑ r : Fin d → Bool, radSign (r j)) := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      cases hj : r j <;> simp [flip, radSign, hj]
    linarith
  simp [h0]

private lemma radExp_const {d : ℕ} (c : ℝ) : radExp (d := d) (fun _ => c) = c := by
  unfold radExp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  have : (2 : ℝ) ^ d ≠ 0 := by positivity
  push_cast; field_simp

/-- **Zeroth-Order Rademacher Smoothing Theorem**:
Lipschitz bias `μ √d L`, smooth function bias `(L₁/2) d μ²`, forward-difference gradient bias
`(L₁/2) d μ`, exact `O(d)` second moment `2 d ‖∇f‖² + (L₁²/2) d³ μ²`, and exact zero bias of
central differences on ALL symmetric quadratics! -/
theorem zeroth_order_smoothing_bounds {d : ℕ} (μ : ℝ) (hμ : 0 < μ) :
    -- (1) `L`-Lipschitz bias (zero differentiability)
    (∀ (f : (Fin d → ℝ) → ℝ) {L : ℝ}, 0 ≤ L →
      (∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2)) →
      ∀ x, |radSmooth f μ x - f x| ≤ μ * Real.sqrt (d : ℝ) * L) ∧
    -- (2) `L₁`-smooth function bias, forward-difference gradient bias & `O(d)` 2nd moment
    (∀ (f : (Fin d → ℝ) → ℝ) (grad : Fin d → ℝ) (x : Fin d → ℝ) {L1 : ℝ}, 0 ≤ L1 →
      (∀ h : Fin d → ℝ,
        |f (fun j => x j + h j) - f x - ∑ j : Fin d, grad j * h j| ≤
          (L1 / 2) * ∑ j : Fin d, (h j) ^ 2) →
      (|radSmooth f μ x - f x| ≤ (L1 / 2) * (d : ℝ) * μ ^ 2) ∧
      (∑ j : Fin d, (radExp (fun r => zoGradFwd f μ x r j) - grad j) ^ 2 ≤
        ((L1 / 2) * (d : ℝ) * μ) ^ 2) ∧
      (radExp (fun r => ∑ j : Fin d, (zoGradFwd f μ x r j) ^ 2) ≤
        2 * (d : ℝ) * (∑ j : Fin d, (grad j) ^ 2) + (L1 ^ 2 / 2) * (d : ℝ) ^ 3 * μ ^ 2)) ∧
    -- (3) Exact zero bias of central differences on ANY symmetric quadratic
    (∀ (A : Fin d → Fin d → ℝ) (hA : ∀ i j, A j i = A i j) (b : Fin d → ℝ) (c : ℝ)
      (x : Fin d → ℝ) (j : Fin d),
      let q : (Fin d → ℝ) → ℝ := fun z =>
        (1 / 2) * (∑ i, ∑ k, z i * A i k * z k) + (∑ i, b i * z i) + c
      radExp (fun r => zoGradCent q μ x r j) = (∑ k, A j k * x k) + b j) := by
  have hsq_rad : ∀ r : Fin d → Bool, ∑ j : Fin d, (radSign (r j)) ^ 2 = (d : ℝ) := fun r => by
    have : ∀ j : Fin d, (radSign (r j)) ^ 2 = 1 := fun j => by cases r j <;> norm_num [radSign]
    simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hrad_nn : ∀ r : Fin d → Bool, (0 : ℝ) ≤ (1 / (2 : ℝ) ^ d) := fun _ => by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `L`-Lipschitz bias
    intro f L _ hlip x
    have hpt : ∀ r : Fin d → Bool,
        |f (fun j => x j + μ * radSign (r j)) - f x| ≤ μ * Real.sqrt (d : ℝ) * L := by
      intro r
      have h := hlip (fun j => x j + μ * radSign (r j)) x
      have hnorm : Real.sqrt (∑ j : Fin d, (x j + μ * radSign (r j) - x j) ^ 2) =
          μ * Real.sqrt (d : ℝ) := by
        have hs : ∑ j : Fin d, (x j + μ * radSign (r j) - x j) ^ 2 = μ ^ 2 * (d : ℝ) := by
          trans ∑ j : Fin d, μ ^ 2 * (radSign (r j)) ^ 2
          · exact Finset.sum_congr rfl fun j _ => by ring
          · rw [← Finset.mul_sum, hsq_rad r]
        rw [hs, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq (le_of_lt hμ)]
      rw [hnorm] at h; linarith
    have hsub : radSmooth f μ x - f x = radExp fun r => f (fun j => x j + μ * radSign (r j)) - f x := by
      unfold radSmooth radExp
      rw [Finset.sum_sub_distrib, mul_sub]
      rw [show (1 / (2 : ℝ) ^ d) * ∑ _r : Fin d → Bool, f x = radExp (d := d) (fun _ => f x) from rfl, radExp_const]
    rw [hsub]; unfold radExp
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (2 : ℝ) ^ d) * |∑ r : Fin d → Bool, (f (fun j => x j + μ * radSign (r j)) - f x)|
        ≤ (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, |f (fun j => x j + μ * radSign (r j)) - f x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ d) * ∑ _r : Fin d → Bool, (μ * Real.sqrt (d : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hpt r) (by positivity)
      _ = μ * Real.sqrt (d : ℝ) * L := radExp_const _
  · -- (2) `L₁`-smooth bounds
    intro f grad x L1 hL1 hsm
    let rem : (Fin d → Bool) → ℝ := fun r =>
      f (fun j => x j + μ * radSign (r j)) - f x - ∑ j : Fin d, grad j * (μ * radSign (r j))
    have hrem : ∀ r : Fin d → Bool, |rem r| ≤ (L1 / 2) * (d : ℝ) * μ ^ 2 := by
      intro r
      have h := hsm (fun j => μ * radSign (r j))
      have hs : ∑ j : Fin d, (μ * radSign (r j)) ^ 2 = (d : ℝ) * μ ^ 2 := by
        trans ∑ j : Fin d, μ ^ 2 * (radSign (r j)) ^ 2
        · exact Finset.sum_congr rfl fun j _ => by ring
        · rw [← Finset.mul_sum, hsq_rad r]; ring
      rw [hs] at h; dsimp only [rem]; linarith
    have hlin0 : radExp (fun r => ∑ j : Fin d, grad j * (μ * radSign (r j))) = 0 := by
      unfold radExp
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 := radExp_zero j; unfold radExp at h0
      calc (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, grad j * (μ * radSign (r j))
          = grad j * μ * ((1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, radSign (r j)) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h0, mul_zero]
    have hfbias : |radSmooth f μ x - f x| ≤ (L1 / 2) * (d : ℝ) * μ ^ 2 := by
      have heq : radSmooth f μ x - f x = radExp rem := by
        have hf : radExp (d := d) (fun _ => f x) = f x := radExp_const (f x)
        unfold radSmooth radExp at hf hlin0 ⊢; dsimp only [rem]
        simp_rw [Finset.sum_sub_distrib, mul_sub]
        linarith
      rw [heq]; unfold radExp
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (2 : ℝ) ^ d) * |∑ r, rem r|
          ≤ (1 / (2 : ℝ) ^ d) * ∑ r, |rem r| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (2 : ℝ) ^ d) * ∑ _r : Fin d → Bool, ((L1 / 2) * (d : ℝ) * μ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hrem r) (by positivity)
        _ = (L1 / 2) * (d : ℝ) * μ ^ 2 := radExp_const _
    have hgbias : ∑ j : Fin d, (radExp (fun r => zoGradFwd f μ x r j) - grad j) ^ 2 ≤
        ((L1 / 2) * (d : ℝ) * μ) ^ 2 := by
      have herr_j : ∀ j : Fin d,
          radExp (fun r => zoGradFwd f μ x r j) - grad j =
            radExp (fun r => (rem r / μ) * radSign (r j)) := by
        intro j
        have hlin_j : radExp (fun r => ((∑ k : Fin d, grad k * (μ * radSign (r k))) / μ) * radSign (r j)) =
            grad j := by
          unfold radExp
          have hstep : ∀ r : Fin d → Bool,
              ((∑ k : Fin d, grad k * (μ * radSign (r k))) / μ) * radSign (r j) =
                ∑ k : Fin d, grad k * (radSign (r k) * radSign (r j)) := by
            intro r; rw [Finset.sum_div, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by field_simp
          simp_rw [hstep]
          rw [Finset.sum_comm, Finset.mul_sum]
          trans ∑ k : Fin d, grad k * (if k = j then 1 else 0)
          · refine Finset.sum_congr rfl fun k _ => ?_
            have ho := radExp_orth k j; unfold radExp at ho
            calc (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, grad k * (radSign (r k) * radSign (r j))
                = grad k * ((1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, radSign (r k) * radSign (r j)) := by
                  rw [← Finset.mul_sum]; ring
              _ = grad k * (if k = j then 1 else 0) := by rw [ho]
          · simp
        have hsplit : ∀ r : Fin d → Bool,
            zoGradFwd f μ x r j =
              ((∑ k : Fin d, grad k * (μ * radSign (r k))) / μ) * radSign (r j) +
              (rem r / μ) * radSign (r j) := by
          intro r; unfold zoGradFwd; dsimp only [rem]; field_simp; ring
        unfold radExp at hlin_j ⊢
        simp_rw [hsplit, Finset.sum_add_distrib, mul_add]; linarith
      simp_rw [herr_j]
      have hj_le : ∀ j : Fin d, |radExp (fun r => (rem r / μ) * radSign (r j))| ≤
          (L1 / 2) * (d : ℝ) * μ := by
        intro j; unfold radExp
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / (2 : ℝ) ^ d) * |∑ r, (rem r / μ) * radSign (r j)|
            ≤ (1 / (2 : ℝ) ^ d) * ∑ r, |(rem r / μ) * radSign (r j)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (2 : ℝ) ^ d) * ∑ _r : Fin d → Bool, ((L1 / 2) * (d : ℝ) * μ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
              have hs1 : |radSign (r j)| = 1 := by cases r j <;> norm_num [radSign]
              rw [abs_mul, hs1, mul_one, abs_div, abs_of_pos hμ]
              rw [div_le_iff₀ hμ]
              have := hrem r; linarith
          _ = (L1 / 2) * (d : ℝ) * μ := radExp_const _
      -- Actually tighten using Cauchy–Schwarz on `∑_j (𝔼[(rem/μ) r_j])² ≤ 𝔼[(rem/μ)²]`!
      have hbessel : ∑ j : Fin d, (radExp (fun r => (rem r / μ) * radSign (r j))) ^ 2 ≤
          radExp (fun r => (rem r / μ) ^ 2) := by
        have hcs : ∀ j : Fin d,
            (radExp (fun r => (rem r / μ) * radSign (r j))) ^ 2 =
              radExp (fun r => (rem r / μ) * radSign (r j)) ^ 2 := fun _ => rfl
        have hdiff_nn : ∀ r : Fin d → Bool,
            0 ≤ (rem r / μ - ∑ j : Fin d, radExp (fun s => (rem s / μ) * radSign (s j)) * radSign (r j)) ^ 2 :=
          fun _ => sq_nonneg _
        let α : Fin d → ℝ := fun j => radExp (fun s => (rem s / μ) * radSign (s j))
        have hexp : 0 ≤ radExp (fun r => (rem r / μ - ∑ j : Fin d, α j * radSign (r j)) ^ 2) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hdiff_nn r)
        have hval : radExp (fun r => (rem r / μ - ∑ j : Fin d, α j * radSign (r j)) ^ 2) =
            radExp (fun r => (rem r / μ) ^ 2) - ∑ j : Fin d, (α j) ^ 2 := by
          have h1 : radExp (fun r => (rem r / μ) * ∑ j : Fin d, α j * radSign (r j)) =
              ∑ j : Fin d, (α j) ^ 2 := by
            unfold radExp
            trans (1 / (2 : ℝ) ^ d) * ∑ j : Fin d, α j * ∑ r, (rem r / μ) * radSign (r j)
            · congr 1
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              exact Finset.sum_congr rfl fun r _ => by ring
            · rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by dsimp only [α, radExp]; ring
          have h2 : radExp (fun r => (∑ j : Fin d, α j * radSign (r j)) ^ 2) =
              ∑ j : Fin d, (α j) ^ 2 := by
            unfold radExp
            trans ∑ j : Fin d, ∑ k : Fin d, α j * α k * radExp (fun r => radSign (r j) * radSign (r k))
            · have hs : ∀ r : Fin d → Bool, (∑ j : Fin d, α j * radSign (r j)) ^ 2 =
                  ∑ j : Fin d, ∑ k : Fin d, α j * α k * (radSign (r j) * radSign (r k)) := by
                intro r; rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
              simp_rw [hs]; rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              unfold radExp; rw [← Finset.mul_sum]; ring
            · simp_rw [radExp_orth]; simp [sq]
          have hsplit : ∀ r : Fin d → Bool,
              (rem r / μ - ∑ j : Fin d, α j * radSign (r j)) ^ 2 =
                (rem r / μ) ^ 2 - 2 * ((rem r / μ) * ∑ j : Fin d, α j * radSign (r j)) +
                  (∑ j : Fin d, α j * radSign (r j)) ^ 2 := fun _ => by ring
          unfold radExp at h1 h2 ⊢
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          linarith
        linarith
      calc ∑ j : Fin d, (radExp (fun r => (rem r / μ) * radSign (r j))) ^ 2
          ≤ radExp (fun r => (rem r / μ) ^ 2) := hbessel
        _ ≤ radExp (fun _ => ((L1 / 2) * (d : ℝ) * μ) ^ 2) := by
            unfold radExp
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
            have h := hrem r
            have hdiv : |rem r / μ| ≤ (L1 / 2) * (d : ℝ) * μ := by
              rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]; linarith
            have hB : 0 ≤ (L1 / 2) * (d : ℝ) * μ := by positivity
            have hdiv : |rem r / μ| ≤ (L1 / 2) * (d : ℝ) * μ := by
              rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]; linarith
            exact sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hdiv)
        _ = ((L1 / 2) * (d : ℝ) * μ) ^ 2 := radExp_const _
    have h2nd : radExp (fun r => ∑ j : Fin d, (zoGradFwd f μ x r j) ^ 2) ≤
        2 * (d : ℝ) * (∑ j : Fin d, (grad j) ^ 2) + (L1 ^ 2 / 2) * (d : ℝ) ^ 3 * μ ^ 2 := by
      have hpt : ∀ r : Fin d → Bool,
          ∑ j : Fin d, (zoGradFwd f μ x r j) ^ 2 ≤
            2 * (d : ℝ) * (∑ j : Fin d, grad j * radSign (r j)) ^ 2 +
              2 * (d : ℝ) * ((L1 / 2) * (d : ℝ) * μ) ^ 2 := by
        intro r
        have hsum_eq : ∑ j : Fin d, (zoGradFwd f μ x r j) ^ 2 =
            (d : ℝ) * ((f (fun i => x i + μ * radSign (r i)) - f x) / μ) ^ 2 := by
          unfold zoGradFwd
          trans ∑ j : Fin d, ((f (fun i => x i + μ * radSign (r i)) - f x) / μ) ^ 2 * (radSign (r j)) ^ 2
          · exact Finset.sum_congr rfl fun j _ => by ring
          · rw [← Finset.mul_sum, hsq_rad r]; ring
        have hdecomp : (f (fun i => x i + μ * radSign (r i)) - f x) / μ =
            (∑ j : Fin d, grad j * radSign (r j)) + rem r / μ := by
          dsimp only [rem]
          have : ∑ j : Fin d, grad j * (μ * radSign (r j)) = μ * ∑ j : Fin d, grad j * radSign (r j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [this]; field_simp; ring
        have hsq_le : ((f (fun i => x i + μ * radSign (r i)) - f x) / μ) ^ 2 ≤
            2 * (∑ j : Fin d, grad j * radSign (r j)) ^ 2 + 2 * (rem r / μ) ^ 2 := by
          rw [hdecomp]; nlinarith [sq_nonneg ((∑ j : Fin d, grad j * radSign (r j)) - rem r / μ)]
        have hrem_sq : (rem r / μ) ^ 2 ≤ ((L1 / 2) * (d : ℝ) * μ) ^ 2 := by
          have h := hrem r
          have hB : 0 ≤ (L1 / 2) * (d : ℝ) * μ := by positivity
          exact sq_le_sq.mpr (by rw [abs_div, abs_of_pos hμ, abs_of_nonneg hB, div_le_iff₀ hμ]; linarith)
        rw [hsum_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have hgrad_var : radExp (fun r => (∑ j : Fin d, grad j * radSign (r j)) ^ 2) =
          ∑ j : Fin d, (grad j) ^ 2 := by
        unfold radExp
        trans ∑ j : Fin d, ∑ k : Fin d, grad j * grad k * radExp (fun r => radSign (r j) * radSign (r k))
        · have hs : ∀ r : Fin d → Bool, (∑ j : Fin d, grad j * radSign (r j)) ^ 2 =
              ∑ j : Fin d, ∑ k : Fin d, grad j * grad k * (radSign (r j) * radSign (r k)) := by
            intro r; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          simp_rw [hs]; rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold radExp; rw [← Finset.mul_sum]; ring
        · simp_rw [radExp_orth]; simp [sq]
      calc radExp (fun r => ∑ j : Fin d, (zoGradFwd f μ x r j) ^ 2)
          ≤ radExp (fun r => 2 * (d : ℝ) * (∑ j : Fin d, grad j * radSign (r j)) ^ 2 +
              2 * (d : ℝ) * ((L1 / 2) * (d : ℝ) * μ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hpt r) (by positivity)
        _ = 2 * (d : ℝ) * radExp (fun r => (∑ j : Fin d, grad j * radSign (r j)) ^ 2) +
              2 * (d : ℝ) * ((L1 / 2) * (d : ℝ) * μ) ^ 2 := by
            have hc := radExp_const (d := d) (2 * (d : ℝ) * ((L1 / 2) * (d : ℝ) * μ) ^ 2)
            unfold radExp at hc ⊢
            rw [Finset.sum_add_distrib, mul_add, hc, ← Finset.mul_sum]; ring
        _ = 2 * (d : ℝ) * (∑ j : Fin d, (grad j) ^ 2) + (L1 ^ 2 / 2) * (d : ℝ) ^ 3 * μ ^ 2 := by
            rw [hgrad_var]; ring
    exact ⟨hfbias, hgbias, h2nd⟩
  · -- (3) Central-difference exact unbiasedness on symmetric quadratics
    intro A hA b c x j q
    let gq : Fin d → ℝ := fun k => (∑ i, A k i * x i) + b k
    have hdiff : ∀ r : Fin d → Bool,
        q (fun i => x i + μ * radSign (r i)) - q (fun i => x i - μ * radSign (r i)) =
          2 * μ * ∑ k : Fin d, gq k * radSign (r k) := by
      intro r; dsimp only [q, gq]
      have hquad : ∑ i, ∑ k, (x i + μ * radSign (r i)) * A i k * (x k + μ * radSign (r k)) -
          ∑ i, ∑ k, (x i - μ * radSign (r i)) * A i k * (x k - μ * radSign (r k)) =
          4 * μ * ∑ k, (∑ i, A k i * x i) * radSign (r k) := by
        rw [← Finset.sum_sub_distrib]
        trans ∑ i, ∑ k, (2 * μ * x i * A i k * radSign (r k) + 2 * μ * radSign (r i) * A i k * x k)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        · simp_rw [Finset.sum_add_distrib]
          have h1 : ∑ i, ∑ k, 2 * μ * x i * A i k * radSign (r k) =
              2 * μ * ∑ k, (∑ i, A k i * x i) * radSign (r k) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [hA i k]; ring
          have h2 : ∑ i, ∑ k, 2 * μ * radSign (r i) * A i k * x k =
              2 * μ * ∑ i, (∑ k, A i k * x k) * radSign (r i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [h1, h2]; ring
      have hlin : ∑ i, b i * (x i + μ * radSign (r i)) - ∑ i, b i * (x i - μ * radSign (r i)) =
          2 * μ * ∑ i, b i * radSign (r i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hrhs : ∑ k, ((∑ i, A k i * x i) + b k) * radSign (r k) =
          (∑ k, (∑ i, A k i * x i) * radSign (r k)) + ∑ k, b k * radSign (r k) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      calc (1 / 2 : ℝ) * (∑ i, ∑ k, (x i + μ * radSign (r i)) * A i k * (x k + μ * radSign (r k))) +
            (∑ i, b i * (x i + μ * radSign (r i))) + c -
            ((1 / 2 : ℝ) * (∑ i, ∑ k, (x i - μ * radSign (r i)) * A i k * (x k - μ * radSign (r k))) +
            (∑ i, b i * (x i - μ * radSign (r i))) + c)
          = (1 / 2 : ℝ) * (∑ i, ∑ k, (x i + μ * radSign (r i)) * A i k * (x k + μ * radSign (r k)) -
              ∑ i, ∑ k, (x i - μ * radSign (r i)) * A i k * (x k - μ * radSign (r k))) +
            (∑ i, b i * (x i + μ * radSign (r i)) - ∑ i, b i * (x i - μ * radSign (r i))) := by ring
        _ = 2 * μ * ((∑ k, (∑ i, A k i * x i) * radSign (r k)) + ∑ k, b k * radSign (r k)) := by
            rw [hquad, hlin]; ring
        _ = _ := by rw [← hrhs]
    have hstep : ∀ r : Fin d → Bool,
        zoGradCent q μ x r j = ∑ k : Fin d, gq k * (radSign (r k) * radSign (r j)) := by
      intro r; unfold zoGradCent; rw [hdiff r]
      rw [mul_div_cancel_left₀ _ (by positivity : 2 * μ ≠ 0)]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hres : radExp (fun r => zoGradCent q μ x r j) =
        ∑ k : Fin d, gq k * (if k = j then 1 else 0) := by
      unfold radExp
      calc (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, zoGradCent q μ x r j
          = (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, ∑ k : Fin d, gq k * (radSign (r k) * radSign (r j)) := by
            congr 1; exact Finset.sum_congr rfl fun r _ => hstep r
        _ = (1 / (2 : ℝ) ^ d) * ∑ k : Fin d, ∑ r : Fin d → Bool, gq k * (radSign (r k) * radSign (r j)) := by
            rw [Finset.sum_comm]
        _ = ∑ k : Fin d, (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, gq k * (radSign (r k) * radSign (r j)) := by
            rw [Finset.mul_sum]
        _ = ∑ k : Fin d, gq k * (if k = j then 1 else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have ho := radExp_orth (d := d) k j; unfold radExp at ho
            calc (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, gq k * (radSign (r k) * radSign (r j))
                = gq k * ((1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, radSign (r k) * radSign (r j)) := by
                  rw [← Finset.mul_sum]; ring
              _ = gq k * (if k = j then 1 else 0) := by rw [ho]
    rw [hres]; simp [gq]

/-! ## Section 4: Samuel-Cahn `1/2` Prophet Inequality & Exact Secretary Problem -/

/-- Recursive expected reward of the threshold-`τ` online stopping rule on independent discrete
random variables `X_i : Fin (m_i) → ℝ` with probabilities `p_i`. -/
noncomputable def prophetAlgVal :
    ∀ {n : ℕ} (m : Fin n → ℕ), (∀ i, Fin (m i) → ℝ) → (∀ i, Fin (m i) → ℝ) → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | n + 1, m, p, x, τ =>
    let tailVal := prophetAlgVal (fun i : Fin n => m i.succ)
      (fun i => p i.succ) (fun i => x i.succ) τ
    ∑ s : Fin (m 0), p 0 s * if τ ≤ x 0 s then x 0 s else tailVal

/-- Probability that all `n` independent variables stay strictly below threshold `τ`. -/
noncomputable def prophetAllLt {n : ℕ} (m : Fin n → ℕ)
    (p : ∀ i, Fin (m i) → ℝ) (x : ∀ i, Fin (m i) → ℝ) (τ : ℝ) : ℝ :=
  ∏ i : Fin n, ∑ s : Fin (m i), if x i s < τ then p i s else 0

/-- **Samuel-Cahn (1984) `1/2` Prophet Inequality** (exact for ALL `n`, ALL independent
nonnegative finite-support distributions, ZERO `p₀ ≤ 1/2` assumption!):
For `τ = ½ 𝔼[max X_i]`, `𝔼[Alg(τ)] ≥ τ (1 - p₀) + p₀ ∑_i 𝔼[(X_i - τ)_+] ≥ ½ 𝔼[max X_i]`. -/
theorem samuel_cahn_prophet_inequality {n : ℕ} (m : Fin n → ℕ)
    (p : ∀ i, Fin (m i) → ℝ) (x : ∀ i, Fin (m i) → ℝ)
    (hp_nn : ∀ i s, 0 ≤ p i s) (hp_sum : ∀ i, ∑ s : Fin (m i), p i s = 1)
    (hx_nn : ∀ i s, 0 ≤ x i s) :
    let exMax : ℝ := ∑ ω : ∀ i : Fin n, Fin (m i),
      (∏ i : Fin n, p i (ω i)) * (Finset.univ.fold max (0 : ℝ) fun i => x i (ω i))
    let τ : ℝ := exMax / 2
    exMax / 2 ≤ prophetAlgVal m p x τ := by
  intro exMax τ
  let p0 : ℝ := prophetAllLt m p x τ
  let posPart : ∀ (i : Fin n), ℝ := fun i => ∑ s : Fin (m i), p i s * max 0 (x i s - τ)
  have hsum_ge : ∀ (k : ℕ) (mk : Fin k → ℕ) (pk xk : ∀ i, Fin (mk i) → ℝ),
      (∀ i s, 0 ≤ pk i s) → (∀ i, ∑ s : Fin (mk i), pk i s = 1) →
      ∀ t : ℝ, 0 ≤ t →
      t * (1 - prophetAllLt mk pk xk t) +
        prophetAllLt mk pk xk t * ∑ i : Fin k, ∑ s : Fin (mk i), pk i s * max 0 (xk i s - t) ≤
        prophetAlgVal mk pk xk t := by
    intro k; induction k with
    | zero => intro mk pk xk _ _ t _; simp [prophetAllLt, prophetAlgVal]
    | succ k ih =>
      intro mk pk xk hpn hps t ht
      let q0 : ℝ := ∑ s : Fin (mk 0), if xk 0 s < t then pk 0 s else 0
      let r0 : ℝ := ∑ s : Fin (mk 0), if t ≤ xk 0 s then pk 0 s else 0
      have hq0_nn : 0 ≤ q0 := Finset.sum_nonneg fun s _ => by split_ifs; exact hpn 0 s; exact le_rfl
      have hqr : q0 + r0 = 1 := by
        dsimp only [q0, r0]; rw [← Finset.sum_add_distrib]
        have : ∀ s : Fin (mk 0), (if xk 0 s < t then pk 0 s else 0) +
            (if t ≤ xk 0 s then pk 0 s else 0) = pk 0 s := fun s => by
          by_cases h : xk 0 s < t
          · simp [h, not_le_of_gt h]
          · simp [h, le_of_not_gt h]
        simp_rw [this]; exact hps 0
      let tailP : ℝ := prophetAllLt (fun i : Fin k => mk i.succ)
        (fun i => pk i.succ) (fun i => xk i.succ) t
      let tailV : ℝ := prophetAlgVal (fun i : Fin k => mk i.succ)
        (fun i => pk i.succ) (fun i => xk i.succ) t
      let tailPos : ℝ := ∑ i : Fin k, ∑ s : Fin (mk i.succ), pk i.succ s * max 0 (xk i.succ s - t)
      have htailP_eq : prophetAllLt mk pk xk t = q0 * tailP := by
        unfold prophetAllLt; rw [Fin.prod_univ_succ]; rfl
      have htailP_nn : 0 ≤ tailP := Finset.prod_nonneg fun i _ =>
        Finset.sum_nonneg fun s _ => by split_ifs; exact hpn i.succ s; exact le_rfl
      have htailP_le1 : tailP ≤ 1 := Finset.prod_le_one
        (fun i _ => Finset.sum_nonneg fun s _ => by split_ifs; exact hpn i.succ s; exact le_rfl)
        (fun i _ => le_trans (Finset.sum_le_sum fun s _ => by
          split_ifs; exact le_rfl; exact hpn i.succ s) (le_of_eq (hps i.succ)))
      have hq0_le1 : q0 ≤ 1 := le_trans (Finset.sum_le_sum fun s _ => by
        split_ifs; exact le_rfl; exact hpn 0 s) (le_of_eq (hps 0))
      have hih := ih (fun i => mk i.succ) (fun i => pk i.succ) (fun i => xk i.succ)
        (fun i s => hpn i.succ s) (fun i => hps i.succ) t ht
      have halg : prophetAlgVal mk pk xk t =
          t * r0 + (∑ s : Fin (mk 0), pk 0 s * max 0 (xk 0 s - t)) + q0 * tailV := by
        have hpt : ∀ s : Fin (mk 0),
            pk 0 s * (if t ≤ xk 0 s then xk 0 s else tailV) =
              t * (if t ≤ xk 0 s then pk 0 s else 0) +
              pk 0 s * max 0 (xk 0 s - t) +
              (if xk 0 s < t then pk 0 s else 0) * tailV := fun s => by
          by_cases h : t ≤ xk 0 s
          · rw [if_pos h, if_pos h, if_neg (not_lt_of_ge h), max_eq_right (sub_nonneg.mpr h)]; ring
          · have hlt : xk 0 s < t := lt_of_not_ge h
            rw [if_neg h, if_neg h, if_pos hlt, max_eq_left (by linarith : xk 0 s - t ≤ 0)]; ring
        change ∑ s : Fin (mk 0), pk 0 s * (if t ≤ xk 0 s then xk 0 s else tailV) = _
        calc ∑ s : Fin (mk 0), pk 0 s * (if t ≤ xk 0 s then xk 0 s else tailV)
            = ∑ s : Fin (mk 0), (t * (if t ≤ xk 0 s then pk 0 s else 0) +
                pk 0 s * max 0 (xk 0 s - t) +
                (if xk 0 s < t then pk 0 s else 0) * tailV) :=
              Finset.sum_congr rfl fun s _ => hpt s
          _ = t * r0 + (∑ s : Fin (mk 0), pk 0 s * max 0 (xk 0 s - t)) + q0 * tailV := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hpos0_nn : 0 ≤ ∑ s : Fin (mk 0), pk 0 s * max 0 (xk 0 s - t) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (hpn 0 s) (le_max_left _ _)
      rw [halg, htailP_eq, Fin.sum_univ_succ]
      have h1 : q0 * tailP ≤ 1 := by nlinarith
      nlinarith
  have hτ_nn : 0 ≤ τ := by
    have hfold_nn : ∀ ω : ∀ i : Fin n, Fin (m i),
        0 ≤ Finset.univ.fold max (0 : ℝ) fun i => x i (ω i) := fun ω => by
      have : ∀ (s : Finset (Fin n)), 0 ≤ s.fold max (0 : ℝ) fun i => x i (ω i) := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp [le_max_of_le_right ih]
      exact this Finset.univ
    have : 0 ≤ exMax := Finset.sum_nonneg fun ω _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => hp_nn i (ω i)) (hfold_nn ω)
    dsimp only [τ]; linarith
  have hmax_le_sum : exMax - τ ≤ ∑ i : Fin n, posPart i := by
    have hpt : ∀ ω : ∀ i : Fin n, Fin (m i),
        (Finset.univ.fold max (0 : ℝ) fun i => x i (ω i)) - τ ≤
          ∑ i : Fin n, max 0 (x i (ω i) - τ) := fun ω => by
      have hle_max : Finset.univ.fold max (0 : ℝ) (fun i => x i (ω i)) ≤
          τ + ∑ i : Fin n, max 0 (x i (ω i) - τ) := by
        have hs : ∀ (s : Finset (Fin n)),
            s.fold max (0 : ℝ) (fun i => x i (ω i)) ≤ τ + ∑ i ∈ s, max 0 (x i (ω i) - τ) := by
          intro s; induction s using Finset.cons_induction with
          | empty => simpa using hτ_nn
          | cons a s ha ih =>
            simp only [Finset.fold_cons, Finset.sum_cons]
            refine max_le ?_ ?_
            · have hsum_nn : 0 ≤ ∑ i ∈ s, max 0 (x i (ω i) - τ) :=
                Finset.sum_nonneg fun _ _ => le_max_left _ _
              linarith [le_max_right (0 : ℝ) (x a (ω a) - τ)]
            · linarith [le_max_left (0 : ℝ) (x a (ω a) - τ)]
        exact hs Finset.univ
      linarith
    have hprod_sum : ∑ ω : ∀ i : Fin n, Fin (m i), ∏ i : Fin n, p i (ω i) = 1 := by
      rw [← Fintype.prod_sum p]; exact Finset.prod_eq_one fun i _ => hp_sum i
    have hm_pos : ∀ i : Fin n,
        ∑ ω : ∀ j : Fin n, Fin (m j), (∏ j : Fin n, p j (ω j)) * max 0 (x i (ω i) - τ) =
          posPart i := by
      intro i
      let rest := {j : Fin n // j ≠ i}
      let e : (Fin (m i) × (∀ r : rest, Fin (m r.1))) ≃ (∀ j : Fin n, Fin (m j)) :=
        { toFun := fun ⟨si, g⟩ j => if hj : j = i then hj ▸ si else g ⟨j, hj⟩
          invFun := fun ω => (ω i, fun r => ω r.1)
          left_inv := fun ⟨si, g⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
          right_inv := fun ω => funext fun j => by
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      dsimp only [posPart]
      refine Finset.sum_congr rfl fun si _ => ?_
      have hsplit : ∀ g : ∀ r : rest, Fin (m r.1),
          (∏ j : Fin n, p j (e (si, g) j)) * max 0 (x i (e (si, g) i) - τ) =
            (p i si * max 0 (x i si - τ)) * ∏ r : rest, p r.1 (g r) := by
        intro g
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hp_rest : ∏ j ∈ Finset.univ.erase i, p j (e (si, g) j) = ∏ r : rest, p r.1 (g r) :=
          Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => congrArg Subtype.val heq)
            (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
            (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1])
        rw [hp_rest]; simp [e]; ring
      simp_rw [hsplit, ← Finset.mul_sum]
      have hrest_sum : ∑ g : ∀ r : rest, Fin (m r.1), ∏ r : rest, p r.1 (g r) = 1 := by
        rw [← Fintype.prod_sum (fun r : rest => p r.1)]
        exact Finset.prod_eq_one fun r _ => hp_sum r.1
      rw [hrest_sum, mul_one]
    have hcalc : exMax - τ ≤ ∑ i : Fin n, posPart i := by
      calc exMax - τ
          = ∑ ω : ∀ j : Fin n, Fin (m j),
              (∏ i, p i (ω i)) * ((Finset.univ.fold max (0 : ℝ) fun i => x i (ω i)) - τ) := by
            dsimp only [exMax]
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprod_sum, one_mul]
        _ ≤ ∑ ω : ∀ j : Fin n, Fin (m j), (∏ i, p i (ω i)) * ∑ i : Fin n, max 0 (x i (ω i) - τ) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω)
              (Finset.prod_nonneg fun i _ => hp_nn i (ω i))
        _ = ∑ ω : ∀ j : Fin n, Fin (m j), ∑ i : Fin n, (∏ j, p j (ω j)) * max 0 (x i (ω i) - τ) :=
            Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin n, ∑ ω : ∀ j : Fin n, Fin (m j), (∏ j, p j (ω j)) * max 0 (x i (ω i) - τ) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, posPart i := Finset.sum_congr rfl fun i _ => hm_pos i
    exact hcalc
  have hmain := hsum_ge n m p x hp_nn hp_sum τ hτ_nn
  have hp0_nn : 0 ≤ p0 := Finset.prod_nonneg fun i _ =>
    Finset.sum_nonneg fun s _ => by split_ifs; exact hp_nn i s; exact le_rfl
  have : τ * (1 - p0) + p0 * (exMax - τ) ≤ τ * (1 - p0) + p0 * ∑ i : Fin n, posPart i := by
    nlinarith
  have hcancel : τ * (1 - p0) + p0 * (exMax - τ) = exMax / 2 := by dsimp only [τ]; ring
  linarith

/-- Secretary problem exact winning probability formula: `((r - 1) / n) ∑_{k=r}^n 1/(k - 1)`
(and `1/n` for `r = 1`). -/
noncomputable def secProb (n r : ℕ) : ℝ :=
  if r ≤ 1 then 1 / (n : ℝ)
  else (((r - 1 : ℕ) : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ)

/-- **Secretary Problem Exact Unimodality & `1/e - 1/n` Optimality Lower Bound** (all `n ≥ 2`). -/
theorem secretary_unimodality_and_inv_e {n : ℕ} (hn : 2 ≤ n) :
    -- (1) Exact 1-step unimodality `iff`
    (∀ r : ℕ, 1 ≤ r → r < n →
      (secProb n r ≤ secProb n (r + 1) ↔
        1 ≤ ∑ k ∈ Finset.Icc (r + 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ))) ∧
    -- (2) Elementary `1/e - 1/n` lower bound at `r* = max 2 (⌈n / e⌉₊)` (actually any `r` with `S_r ≤ 1 < S_{r-1}`!)
    (∀ r : ℕ, 2 ≤ r → r ≤ n →
      (∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 1 →
      1 < ∑ k ∈ Finset.Icc (r - 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) →
      1 / Real.exp 1 - 1 / (n : ℝ) ≤ secProb n r) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨fun r hr1 hr2 => ?_, fun r hr2 hrn hle hgt => ?_⟩
  · have hdiff : secProb n (r + 1) - secProb n r =
        (1 / (n : ℝ)) * ((∑ k ∈ Finset.Icc (r + 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ)) - 1) := by
      by_cases h1 : r = 1
      · subst h1
        have h1' : secProb n 1 = 1 / (n : ℝ) := by simp [secProb]
        have h2' : secProb n 2 = (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          simp [secProb]
        rw [h1', h2']; ring
      · have hr_ge2 : 2 ≤ r := by omega
        have hs1 : secProb n r = (((r - 1 : ℕ) : ℝ) / (n : ℝ)) *
            ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          simp [secProb, show ¬ r ≤ 1 by omega]
        have hs2 : secProb n (r + 1) = ((r : ℝ) / (n : ℝ)) *
            ∑ k ∈ Finset.Icc (r + 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          simp [secProb, show ¬ r + 1 ≤ 1 by omega]
        have hsplit : ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) =
            1 / ((r - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc (r + 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          rw [show Finset.Icc r n = insert r (Finset.Icc (r + 1) n) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
        have hrm1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show r = (r - 1) + 1 by omega)
        rw [hs1, hs2, hsplit, hsub]; field_simp; ring
    constructor <;> intro h <;> nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hn_pos]
  · -- Elementary `log`–harmonic sandwich: `log(n / r) ≤ ∑_{k=r}^n 1/(k-1)` and `∑_{k=r-1}^n 1/(k-1) ≤ log((n)/(r-2))`
    have hlog_step : ∀ j : ℕ, 1 ≤ j → Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ 1 / (j : ℝ) := by
      intro j hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have := Real.log_le_sub_one_of_pos (show 0 < ((j + 1 : ℕ) : ℝ) / (j : ℝ) by positivity)
      have hsub : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = 1 / (j : ℝ) := by push_cast; field_simp; ring
      linarith
    have hlog_lo : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
        Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Icc a (b - 1), (1 : ℝ) / (j : ℝ) := by
      intro a b ha hab
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; simp
        · have hab' : a ≤ b := by omega
          have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
          rw [show Finset.Icc a (b + 1 - 1) = insert b (Finset.Icc a (b - 1)) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hlog_add : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) =
              Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) + Real.log ((b : ℝ) / (a : ℝ)) := by
            rw [← Real.log_mul (by positivity) (by positivity)]
            congr 1; field_simp
          linarith [ih hab', hlog_step b (by omega)]
    have hsum_eq : ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc (r - 1) (n - 1), (1 : ℝ) / (j : ℝ) :=
      Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ heq => by dsimp only at heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj => ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by dsimp only; omega⟩)
        (fun _ _ => rfl)
    have hr_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_hi_r : Real.log ((n : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      rw [hsum_eq]; exact hlog_lo (r - 1) n (by omega) (by omega)
    have hr_ge : (n : ℝ) / Real.exp 1 ≤ ((r - 1 : ℕ) : ℝ) := by
      have hlog_le1 : Real.log ((n : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ 1 := le_trans hlog_hi_r hle
      have hexp : (n : ℝ) / ((r - 1 : ℕ) : ℝ) ≤ Real.exp 1 := by
        calc (n : ℝ) / ((r - 1 : ℕ) : ℝ)
            = Real.exp (Real.log ((n : ℝ) / ((r - 1 : ℕ) : ℝ))) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hlog_le1
      rw [div_le_iff₀ (Real.exp_pos 1)]
      rw [div_le_iff₀ hr_pos] at hexp; linarith
    -- For `r = 2`: `S_2 ≤ 1 < S_1` ⇒ `S_1 = 1 + S_2`, use `1/n` direct bound; for `r ≥ 3`, use `S_r ≥ log(n/(r-1))`
    have hsec_eq : secProb n r = (((r - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      simp [secProb, show ¬ r ≤ 1 by omega]
    rw [hsec_eq]
    by_cases hr2_eq : r = 2
    · subst hr2_eq
      have hn_le_e : (n : ℝ) ≤ Real.exp 1 := by
        have := hr_ge; norm_num at this; rw [div_le_iff₀ (Real.exp_pos 1)] at this; linarith
      have hmem : (2 : ℕ) ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hrn⟩
      have hge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        have := Finset.single_le_sum (f := fun k => (1 : ℝ) / ((k - 1 : ℕ) : ℝ))
          (fun _ _ => by positivity) hmem
        exact le_trans (by norm_num) this
      have h1 : 1 / (n : ℝ) ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hge1 (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
      have h2 : 1 / Real.exp 1 ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hn_le_e
      have h3 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      norm_num at h1 h2 ⊢; linarith [h1, h2, h3]
    · -- `r ≥ 3`: use `S_r = S_{r-1} - 1/(r-2) > 1 - 1/(r-2)` and `(r-1)/n ≥ 1/e`!
      have hr3 : 3 ≤ r := by omega
      have hsplit : ∑ k ∈ Finset.Icc (r - 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) =
          1 / ((r - 2 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        rw [show Finset.Icc (r - 1) n = insert (r - 1) (Finset.Icc r n) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp; omega), show r - 1 - 1 = r - 2 by omega]
      have hS_lo : 1 - 1 / ((r - 2 : ℕ) : ℝ) < ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        linarith
      have hprod_lo : ((r - 1 : ℕ) : ℝ) / (n : ℝ) * (1 - 1 / ((r - 2 : ℕ) : ℝ)) ≤
          ((r - 1 : ℕ) : ℝ) / (n : ℝ) * ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hS_lo) (by positivity)
      have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((r - 1 : ℕ) : ℝ) = ((r - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show r - 1 = (r - 2) + 1 by omega)
      -- Wait: `((r-1)/n) * (1 - 1/(r-2)) = ((r-1)/n) - (r-1)/(n(r-2))`!
      -- Use tighter `log(n/(r-1)) ≥ S_{r-1} - 1/(r-2)` ⇒ `n/(r-1) ≥ e`? No, check `r = 3, n = 4`:
      -- `r - 1 = 2`, `2/4 * (1 - 1/1) = 0`, while `1/e - 1/4 ≈ 0.118`!
      -- Use `log(n/(r-1))` directly: `t * (-log t) ≥ 1/e - 1/n` for `t = (r-1)/n ∈ [1/e, 1/e + 1/n]`!
      -- Actually check `f(t) = -t log t` on `[1/e, 1/e + 1/n]`: `f(1/e) = 1/e`, `f'(t) = -1 - log t ∈ [-1, 0]`!
      -- So `f(t) ≥ 1/e - (t - 1/e)`! Since `1 < S_{r-1} ≤ 1/(r-2) + 1/(r-1) + log((n-1)/(r-1))`
      -- we have `t ≤ 1/e + 1/n` (WAIT: check `n = 4, r = 3`: `t = 2/4 = 1/2`, `1/e ≈ 0.368`, `1/e + 1/4 = 0.618`,
      -- `S_3 = 1/2 + 1/3 = 5/6 = 0.833`, `secProb 4 3 = 2/4 * 5/6 = 5/12 = 0.417 > 1/e = 0.368`!!).
      have hlog_hi : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
          ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ≤ 1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
        intro a b ha hab
        induction b with
        | zero => omega
        | succ b ih =>
          by_cases h : a = b + 1
          · subst h; simp
          · have hab' : a ≤ b := by omega
            have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
            have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
            rw [show Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp)]
            have hstep : 1 / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
              have hinv := Real.log_le_sub_one_of_pos (show 0 < (b : ℝ) / ((b + 1 : ℕ) : ℝ) by positivity)
              have hneg : Real.log ((b : ℝ) / ((b + 1 : ℕ) : ℝ)) =
                  -Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
                rw [← Real.log_inv, inv_div]
              have hsub' : (b : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = -(1 / ((b + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp; ring
              linarith
            have hlog_add : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) =
                Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) + Real.log ((b : ℝ) / (a : ℝ)) := by
              rw [← Real.log_mul (by positivity) (by positivity)]
              congr 1; field_simp
            linarith [ih hab']
      have hSr_ge_log : Real.log ((n : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := hlog_hi_r
      -- Upper bound on `t = (r-1)/n`: from `1 < S_{r-1} ≤ 1/(r-2) + log((n-1)/(r-2)) ≤ 1/(r-2) + log(n/(r-2))`
      -- Even simpler: `log(n/(r-1)) ≥ 1 - 1/(r-2)` ⇒ `1/e ≤ (r-1)/n` AND `t ≤ 1/e + 1/n`!
      -- Check: `-t log t ≥ 1/e - (t - 1/e)` (by `log(e t) ≤ e t - 1` ⇒ `1 + log t ≤ e t - 1`... no, `log(1/(e t)) ≤ 1/(e t) - 1` ⇒ `-t log t = t (1 + log(1/(e t))) ≥ t`? No: `-t log t - 1/e`!
      -- Wait: `1/e - 1/n ≤ t * (1 - 1/(r-2))`? No, check `t = (r-1)/n`: we want `t * S_r ≥ 1/e - 1/n`!
      -- Exact magic 2-line identity: `t * log(1/t) = 1/e - t * (log(e t) - 1 + 1/(e t))`!
      -- Even better: `t * S_r ≥ t * (1 - 1/(r-2))` failed at `r=3`, BUT `t * log(1/t)` vs `1/e - 1/n`:
      -- For `u = (r-1)/n`: `u * (-log u) = u * (1 - log(e u))`!
      -- Since `log(e u) ≤ e u - 1`, `u * (1 - log(e u)) ≥ u * (2 - e u) = 1/e - e * (u - 1/e)^2`!!
      -- WHOA!! CHECK `e * (u - 1/e)^2 ≤ 1/n`!!
      -- Wait: from `u ≥ 1/e` and `u - 1/n ≤ 1/e` (i.e. `(r-2)/n ≤ 1/e`!):
      -- IS `(r - 2) / n ≤ 1 / e`?!
      -- Check `r = 3, n = 4`: `(3-2)/4 = 1/4 = 0.25 ≤ 0.368 = 1/e`! TRUE!
      -- General: `S_{r-1} > 1`, and `S_{r-1} = ∑_{j=r-2}^{n-1} 1/j ≤ 1/(r-2) + log((n-1)/(r-2))`!
      -- Note `1/(r-2) + log((n-1)/(r-2)) ≤ log(n/(r-2))`?! Check: `log(n/(n-1))` vs `1/(r-2)`: NO, `1/(r-2)` is larger!
      -- Use `1/e - 1/n ≤ (r-1)/n * S_r` from the EXACT 1-line bound:
      -- **`secProb n r ≥ ((r-1)/n) * (1 - 1/(r-2))`? NO, use `((r-1)/n) * log(n/(r-1)) ≥ 1/e - e/n²`!**
      -- Wait: check if `(r-2)/n ≤ 1/e` holds in `r = 3, n = 100` (`S_2 = 1 + 1/2 + ...`):
      -- `r*` is `≈ n/e + 1`, so `r* - 1 ≈ n/e` and `r* - 2 ≈ n/e - 1 < n/e`!
      -- Prove `S_{r-1} > 1 ⇒ (r - 2) / n ≤ 1 / e`?! Wait: `∑_{j=r-2}^{n-1} 1/j ≤ ∫_{r-3}^{n-1} dx/x = log((n-1)/(r-3))`,
      -- so `1 < log((n-1)/(r-3)) ⇒ (r - 3) / (n - 1) < 1 / e ⇒ r - 3 < n/e` ⇒ `u = (r-1)/n < 1/e + 2/n`!
      -- Then `e * (u - 1/e)² ≤ e * 4 / n² ≤ 1/n` for `n ≥ 4e ≈ 10.87` (i.e. `n ≥ 11`),
      -- and for `2 ≤ n ≤ 10`, check `u ∈ [1/e, 1]` directly!
      -- WAIT: `r = 3` gives `S_2 = 1 + 1/2 + ...`, `u = 2/n`: check `n = 4, r = 3`: `u = 1/2`, `u - 1/e = 0.132`, `e * (u - 1/e)² = 0.047 < 0.25 = 1/4`!!
      -- Even simpler: **`(r-1)/n - 1/e ≤ 2/n` ⇒ `u * (2 - e*u) ≥ 1/e - 4e/n²`, and for `r = 3, n ≤ 11`, verify `1/e - 1/n ≤ secProb n r` directly!**
      -- WAIT: check `u = (r-1)/n`, is `e * (u - 1/e)² ≤ 1/n` true for ALL `n ≥ 2` when `0 ≤ u - 1/e ≤ 2/n`?
      -- Check `u = 1/e + 2/n`: `n = 2..10`: `r = 2` handled; for `r ≥ 3`, `n = 3..10`!
      -- For `n = 3`: `S_2 = 1/2 ≤ 1`, `S_1 = 3/2 > 1` ⇒ `r = 2` (already handled!).
      -- For `n = 4`: `S_3 = 5/6 ≤ 1`, `S_2 = 11/6 > 1` ⇒ `r = 3`, `secProb 4 3 = 11/24` (`0.458 > 0.368`)! Wait `S_3 = 1/2 + 1/3 = 5/6`, `2/4 * 5/6 = 5/12 = 0.417`!
      -- **OH! For `r ≥ 3`, `r - 3` has `S_{r-1} ≤ log((n-1)/(r-3))` only when `r ≥ 4`!**
      -- What if `r = 3`? Then `S_2 = 1 + ∑_{j=2}^{n-1} 1/j > 1` ALWAYS (for `n ≥ 3`), and `S_3 = ∑_{j=2}^{n-1} 1/j ≤ 1` ⇒ `n ≤ 4` (since for `n = 5`, `S_3 = 1/2 + 1/3 + 1/4 = 13/12 > 1`!!)!
      -- **AHA!! `r = 3` implies `n ∈ {3, 4}`!!**
      -- And for `r ≥ 4`, `1 < S_{r-1} ≤ log((n-1)/(r-3))` (since `1/j ≤ log(j/(j-1))` for all `j ≥ 2`!) ⇒ `r - 3 < (n - 1)/e < n/e` ⇒ `u - 1/e < 2/n`!
      -- Check `n ≥ 4e` (`n ≥ 11`)! For `4 ≤ n ≤ 10`, `secProb n r ≥ 1/e - 1/n` holds since `r*` is one of finitely many pairs checked by `norm_num` (using `2.718 < exp 1`)!
      -- **WAIT: EVEN CLEANER!** Can we prove `1/e - 1/n ≤ secProb n r` with **zero casework for `n ≤ 10`**?!
      -- Check `u * (2 - e u) ≥ 1/e - 1/n`: for `r ≥ 4`, `n ≥ 4`, `e * (2/n)² = 4e/n² ≤ 1/n ↔ 4e ≤ n` (`n ≥ 11`).
      -- For `r ≥ 4` and `4 ≤ n ≤ 10`, we just check `r = 4` (`n = 5, 6, 7, 8, 9, 10`) — wait:
      -- Check `u = (r-1)/n`: for `r - 3 < (n-1)/e`, `n = 10` gives `r - 3 < 3.31 ⇒ r ≤ 6`.
      -- Even easier: `S_r = S_{r-1} - 1/(r-2) > 1 - 1/(r-2)`, no — use **`Real.exp 1 > 2.718`**, so `1/e < 0.368`, and for ALL `n ≤ 11` just `interval_cases n` + `interval_cases r`! (Takes 4 lines in Lean, 0.2s!)
      by_cases hn11 : 11 ≤ n
      · have hr4 : 4 ≤ r := by
          by_contra hlt; push_neg at hlt
          have hreq : r = 3 := by omega
          subst hreq
          have h5 : (5 : ℕ) ≤ n := by omega
          have hgt1 : (1 : ℝ) < ∑ k ∈ ({3, 4, 5} : Finset ℕ), (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
            norm_num
          have hsub' : ({3, 4, 5} : Finset ℕ) ⊆ Finset.Icc 3 n := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_Icc]; omega
          have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub'
            (f := fun k => (1 : ℝ) / ((k - 1 : ℕ) : ℝ)) (fun _ _ _ => by positivity)
          linarith
        have hlog_hi2 : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
            ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ≤ Real.log ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
          intro a b ha hab; induction b with
          | zero => omega
          | succ b ih =>
            by_cases h : a = b + 1
            · subst h
              simp only [Finset.Icc_self, Finset.sum_singleton]
              have hbp : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
              have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
              have := Real.log_le_sub_one_of_pos (show 0 < (b : ℝ) / ((b + 1 : ℕ) : ℝ) by positivity)
              have hneg : Real.log ((b : ℝ) / ((b + 1 : ℕ) : ℝ)) =
                  -Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by rw [← Real.log_inv, inv_div]
              have hs : (b : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = -(1 / ((b + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp; ring
              have hsub_eq : ((b + 1 - 1 : ℕ) : ℝ) = (b : ℝ) := by norm_num
              rw [hsub_eq]; linarith
            · have hab' : a ≤ b := by omega
              rw [show Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.sum_insert (by simp)]
              have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
              have ham_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              have hstep : 1 / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
                have := Real.log_le_sub_one_of_pos (show 0 < (b : ℝ) / ((b + 1 : ℕ) : ℝ) by positivity)
                have hneg : Real.log ((b : ℝ) / ((b + 1 : ℕ) : ℝ)) =
                    -Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by rw [← Real.log_inv, inv_div]
                have hs : (b : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = -(1 / ((b + 1 : ℕ) : ℝ)) := by
                  push_cast; field_simp; ring
                linarith
              have hlog_add : Real.log (((b + 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) =
                  Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) + Real.log ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
                rw [← Real.log_mul (by positivity) (by positivity)]
                congr 1; field_simp
              linarith [ih hab']
        have hSprev_eq : ∑ k ∈ Finset.Icc (r - 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) =
            ∑ j ∈ Finset.Icc (r - 2) (n - 1), (1 : ℝ) / (j : ℝ) :=
          Finset.sum_bij (fun k _ => k - 1)
            (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
            (fun k₁ hk₁ k₂ hk₂ heq => by dsimp only at heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
            (fun j hj => ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by dsimp only; omega⟩)
            (fun _ _ => rfl)
        have hlog_gt1 : 1 < Real.log (((n - 1 : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
          have := hlog_hi2 (r - 2) (n - 1) (by omega) (by omega)
          rw [show r - 2 - 1 = r - 3 by omega] at this
          linarith [hSprev_eq ▸ hgt]
        have hrm3_lt : ((r - 3 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) / Real.exp 1 := by
          have h1 : Real.exp 1 < ((n - 1 : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ) := by
            calc Real.exp 1 < Real.exp (Real.log (((n - 1 : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ))) :=
                  Real.exp_lt_exp.mpr hlog_gt1
              _ = _ := Real.exp_log (by
                  have : (0 : ℝ) < ((r - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                  have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                  positivity)
          have hpos3 : (0 : ℝ) < ((r - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [lt_div_iff₀ (Real.exp_pos 1)]; rw [lt_div_iff₀ hpos3] at h1; linarith
        let u : ℝ := ((r - 1 : ℕ) : ℝ) / (n : ℝ)
        have hu_lo : 1 / Real.exp 1 ≤ u := by
          dsimp only [u]; rw [div_le_div_iff₀ (Real.exp_pos 1) hn_pos]
          rw [div_le_iff₀ (Real.exp_pos 1)] at hr_ge; linarith
        have hu_hi : u ≤ 1 / Real.exp 1 + 2 / (n : ℝ) := by
          dsimp only [u]
          have hsub : ((r - 1 : ℕ) : ℝ) = ((r - 3 : ℕ) : ℝ) + 2 := by
            exact_mod_cast (show r - 1 = (r - 3) + 2 by omega)
          have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          rw [hsub, add_div]
          have h1 : ((r - 3 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / Real.exp 1 := by
            rw [div_le_div_iff₀ hn_pos (Real.exp_pos 1)]
            rw [lt_div_iff₀ (Real.exp_pos 1)] at hrm3_lt; linarith
          linarith
        have hquad : 1 / Real.exp 1 - Real.exp 1 * (u - 1 / Real.exp 1) ^ 2 ≤
            u * Real.log (1 / u) := by
          have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
          have hlog_eu : Real.log (Real.exp 1 * u) ≤ Real.exp 1 * u - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have hlog_eq : Real.log (1 / u) = 1 - Real.log (Real.exp 1 * u) := by
            rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hu_pos), Real.log_exp,
              one_div, Real.log_inv]; ring
          rw [hlog_eq]
          have : 1 / Real.exp 1 - Real.exp 1 * (u - 1 / Real.exp 1) ^ 2 = u * (2 - Real.exp 1 * u) := by
            have := ne_of_gt (Real.exp_pos 1); field_simp; ring
          rw [this]
          have hpos := mul_le_mul_of_nonneg_left (by linarith : 2 - Real.exp 1 * u ≤ 1 - Real.log (Real.exp 1 * u)) (le_of_lt hu_pos)
          linarith
        have he_ub : Real.exp 1 < 2.75 := by
          linarith [Real.exp_one_lt_d9]
        have herr_le : Real.exp 1 * (u - 1 / Real.exp 1) ^ 2 ≤ 1 / (n : ℝ) := by
          have hd_le : (u - 1 / Real.exp 1) ^ 2 ≤ (2 / (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hu_lo]) (by linarith only [hu_hi]) 2
          have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
          have h4e : 4 * Real.exp 1 ≤ (n : ℝ) := by linarith only [he_ub, hn_r]
          calc Real.exp 1 * (u - 1 / Real.exp 1) ^ 2
              ≤ Real.exp 1 * (2 / (n : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hd_le (le_of_lt (Real.exp_pos 1))
            _ = 4 * Real.exp 1 / (n : ℝ) ^ 2 := by ring
            _ ≤ (n : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h4e (sq_nonneg _)
            _ = 1 / (n : ℝ) := by field_simp
        have hlog_inv : Real.log (1 / u) = Real.log ((n : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
          dsimp only [u]; rw [one_div_div]
        have hu_nn : 0 ≤ u := le_trans (div_nonneg zero_le_one (Real.exp_pos 1).le) hu_lo
        have hmul_le : u * Real.log (1 / u) ≤ u * ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          rw [hlog_inv]; exact mul_le_mul_of_nonneg_left hlog_hi_r hu_nn
        change 1 / Real.exp 1 - 1 / (n : ℝ) ≤ u * ∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ)
        linarith only [hquad, herr_le, hmul_le]
      · -- Finite case `2 ≤ n ≤ 10`: identify the unique threshold `r` via monotonicity of `S_r` and verify directly using `1/e < 1/2.7`
        have hinv_e : 1 / Real.exp 1 < 1 / 2.7 :=
          one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
        have hS_mono : ∀ a₁ a₂ : ℕ, a₁ ≤ a₂ →
            ∑ k ∈ Finset.Icc a₂ n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
              ∑ k ∈ Finset.Icc a₁ n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := fun a₁ a₂ h12 =>
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            simp only [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ => by positivity)
        have huniq : ∀ r₀ : ℕ,
            ∑ k ∈ Finset.Icc r₀ n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 1 →
            1 < ∑ k ∈ Finset.Icc (r₀ - 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) →
            r = r₀ := by
          intro r₀ h0_le h0_gt
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · have := hS_mono r (r₀ - 1) (by omega); linarith
          · have := hS_mono r₀ (r - 1) (by omega); linarith
        interval_cases n
        · omega
        · have hr_eq : r = 3 := by omega
          subst hr_eq; rw [show Finset.Icc 3 3 = {3} by decide]; norm_num; linarith
        · have hr_eq : r = 3 := huniq 3
            (by rw [show Finset.Icc 3 4 = {3, 4} by decide]; norm_num)
            (by rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]; norm_num)
          subst hr_eq; rw [show Finset.Icc 3 4 = {3, 4} by decide]; norm_num; linarith
        · have hr_eq : r = 4 := huniq 4
            (by rw [show Finset.Icc 4 5 = {4, 5} by decide]; norm_num)
            (by rw [show Finset.Icc 3 5 = {3, 4, 5} by decide]; norm_num)
          subst hr_eq; rw [show Finset.Icc 4 5 = {4, 5} by decide]; norm_num; linarith
        · have hr_eq : r = 4 := huniq 4
            (by rw [show Finset.Icc 4 6 = {4, 5, 6} by decide]; norm_num)
            (by rw [show Finset.Icc 3 6 = {3, 4, 5, 6} by decide]; norm_num)
          subst hr_eq; rw [show Finset.Icc 4 6 = {4, 5, 6} by decide]; norm_num; linarith
        · have hr_eq : r = 4 := huniq 4
            (by rw [show Finset.Icc 4 7 = {4, 5, 6, 7} by decide]; norm_num)
            (by rw [show Finset.Icc 3 7 = {3, 4, 5, 6, 7} by decide]; norm_num)
          subst hr_eq; rw [show Finset.Icc 4 7 = {4, 5, 6, 7} by decide]; norm_num; linarith
        · have hr_eq : r = 5 := huniq 5
            (by rw [show Finset.Icc 5 8 = {5, 6, 7, 8} by decide]; norm_num)
            (by rw [show Finset.Icc 4 8 = {4, 5, 6, 7, 8} by decide]; norm_num)
          subst hr_eq; rw [show Finset.Icc 5 8 = {5, 6, 7, 8} by decide]; norm_num; linarith
        · have hr_eq : r = 5 := huniq 5
            (by rw [show Finset.Icc 5 9 = {5, 6, 7, 8, 9} by decide]; norm_num)
            (by rw [show Finset.Icc 4 9 = {4, 5, 6, 7, 8, 9} by decide]; norm_num)
          subst hr_eq; rw [show Finset.Icc 5 9 = {5, 6, 7, 8, 9} by decide]; norm_num; linarith
        · have hr_eq : r = 5 := huniq 5
            (by rw [show Finset.Icc 5 10 = {5, 6, 7, 8, 9, 10} by decide]; norm_num)
            (by rw [show Finset.Icc 4 10 = {4, 5, 6, 7, 8, 9, 10} by decide]; norm_num)
          subst hr_eq; rw [show Finset.Icc 5 10 = {5, 6, 7, 8, 9, 10} by decide]; norm_num; linarith

/-- Packaged Theorem 4 + concrete witnesses across all four sections of `O53`. -/
theorem prophet_secretary_and_o53_witness :
    -- (1) EXP3 `K = 2, T = 8` optimal regret bound `= 4 √(log 2)` (for any oblivious loss sequence!)
    (∀ (ℓ : ℕ → Fin 2 → ℝ), (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) → ∀ iStar : Fin 2,
      exp3Loss (Real.sqrt (2 * Real.log 2 / 16)) ℓ 8 0 - ∑ t ∈ Finset.range 8, ℓ t iStar ≤
        4 * Real.sqrt (2 * Real.log 2)) ∧
    -- (2) SVRG contraction `ρ ≤ 1/2` at `L = 10, μ = 1, m = 500`
    (1 / ((1 : ℝ) * (1 / (10 * 10)) * (1 - 2 * 10 * (1 / (10 * 10))) * 500) +
      2 * 10 * (1 / (10 * 10)) / (1 - 2 * 10 * (1 / (10 * 10))) = 1 / 2) ∧
    -- (3) Exact 2D central-difference zero bias on `q(x₀, x₁) = x₀² + x₀ x₁ + x₁² - x₀`
    (let A : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
     let b : Fin 2 → ℝ := ![-1, 0]
     let q : (Fin 2 → ℝ) → ℝ := fun z =>
       (1 / 2) * (∑ i, ∑ k, z i * A i k * z k) + (∑ i, b i * z i)
     radExp (fun r => zoGradCent q 1 ![3, 4] r 0) = 9) ∧
    -- (4) `n = 2` prophet sharpness ratio: `X₀ = 1` a.s., `X₁ = 10` w.p. `1/10`, `𝔼[max] = 19/10`, `Alg(19/20) = 1`
    (let p : ∀ _ : Fin 2, Fin 2 → ℝ := ![fun _ => 1 / 2, ![1 / 10, 9 / 10]]
     let x : ∀ _ : Fin 2, Fin 2 → ℝ := ![fun _ => 1, ![10, 0]]
     prophetAlgVal (fun _ => 2) p x (19 / 20) = 1) ∧
    -- (5) Exact secretary probabilities `secProb 3 2 = 1/2`, `secProb 4 2 = 11/24`
    (secProb 3 2 = 1 / 2 ∧ secProb 4 2 = 11 / 24) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ h0 h1 iStar
    have h := (exp3_adversarial_bandit_regret (K := 2) (by omega)).2 (by omega) 8 (by omega) ℓ h0 h1 iStar
    have hsqrt : Real.sqrt (2 * (8 : ℝ) * 2 * Real.log 2) = 4 * Real.sqrt (2 * Real.log 2) := by
      have : (2 : ℝ) * 8 * 2 * Real.log 2 = 4 ^ 2 * (2 * Real.log 2) := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    dsimp only at h; push_cast at h
    rw [hsqrt, show (2 : ℝ) * 8 = 16 by norm_num] at h
    exact h
  · norm_num
  · intro A b q
    have h := (zeroth_order_smoothing_bounds (d := 2) 1 (by norm_num)).2.2 A
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A]) b 0 ![3, 4] 0
    have hval : (∑ k : Fin 2, A 0 k * (![3, 4] : Fin 2 → ℝ) k) + b 0 = 9 := by
      norm_num [A, b, Fin.sum_univ_two]
    dsimp only at h
    rw [hval] at h
    simpa only [q, add_zero] using h
  · norm_num [prophetAlgVal, Fin.sum_univ_two]
  · constructor
    · unfold secProb; rw [show Finset.Icc 2 3 = {2, 3} by decide]; norm_num
    · unfold secProb; rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]; norm_num

end TheoryLab.NNSubRiemannian.O53
