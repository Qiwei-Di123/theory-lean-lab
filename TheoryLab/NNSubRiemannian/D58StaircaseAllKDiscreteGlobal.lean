import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D57StaircaseBregmanLyapunovGlobal

/-!
# D58 (`D-1` | `D38 × D40 × D41 × D50 × D52 × D56 × D57`):
# Unconditional All-`K`, All-`α > 0`, All-`w₀ ≥ 0` Discrete Fixed-Step Gradient Descent:
# Euler–Grönwall Shadowing, `D41` Balance-PL Sublevel Trapping, `K`-Independent `1 - η / 144` Tail,
# and Sharp `η = 2` / `η = 3` / Boundary-Saddle Counterexamples

Closes `D-1`'s discrete fixed-step GD open gap left by `D52`/`D56`/`D57` (which only covered
`K = 2, 3` discrete GD and continuous-time GF for general `K`):

1. **Line-Segment Smoothness & Exact Discrete Descent Lemma (`stairGDStep`, `staircaseLoss_descent`)**:
   - Defines `stairGDStep α η w := w + η • stairNegGrad α w`.
   - Proves exact directional `HasDerivAt` of `staircaseLoss α (w + s • d)` along any ray,
     `ℓ₂` descent lemma `L(w + η g) ≤ L(w) - η (1 - η K L_lip / 2) ∑ g_i²` on `closedBall 0 R`,
     and `K`-universal nonnegativity preservation `w_i + η g_i ≥ w_i (1 - η K R^{2(K-1)})`.
2. **General-`α > 0` `D41` Balance-PL Sublevel Trapping & Geometric Convergence
   (`staircase_sublevel_bounds`, `staircase_arb_alpha_balance_pl`, `staircase_sublevel_gd_geometric`)**:
   - Proves globally (zero `hw ≥ 0` assumption!) that `L(w) ≤ ε₀ := (min_i α_i)² / 8` forces
     `α_i / 2 ≤ p_i(w) ≤ (3/2) α_i` and `targetW α i / 3 ≤ w_i ≤ 3 * targetW α i` for all `i`.
   - Uses `D41`'s exact adjacent identity `w_i g_i - w_{i+1} g_{i+1} = (α_i - p_i) p_i` to prove
     the `K`-independent balance-PL inequality `μ * L(w) ≤ ∑ g_i²` (giving `μ = 1/72` for `α ≡ 1`,
     hence discrete contraction `1 - η / 144` independent of `K`!).
   - Deduces unconditional forward invariance of `{L ≤ ε₀}`, geometric loss decay
     `L(w_n) ≤ (1 - η μ_d)^n L(w₀)`, and parameter convergence `w_n → targetW α` via the exact
     telescoping recurrence `w_i - u_i = ((p_i - α_i) - u_i (p_{i-1} - α_{i-1})) / p_{i-1}`.
3. **Explicit Finite-Time Euler–Grönwall Shadowing (`staircase_euler_shadowing`)**:
   - Shadows `D57`'s unique global continuous GF trajectory `w_GF` on `[0, T]` with exact
     telescoping error bound `‖w_GD n - w_GF (n η)‖ ≤ (exp (L (T + 1)) - 1) * M * η`.
4. **Unconditional `FULL_TARGET` All-`K` Discrete GD Global Convergence
   (`staircase_all_K_arb_alpha_gd_global_conv`, `staircase_unit_zero_gd_K_indep_rate`)**:
   - For ALL `K : ℕ`, ALL `α > 0`, and ALL `w₀ ≥ 0` (incl. exact `w₀ = 0`), there exists `η₀ > 0`
     such that for every `0 < η ≤ η₀`, fixed-step discrete GD stays nonnegative forever, enters
     `{L ≤ ε₀}` in finite steps `N₁`, contracts geometrically `(1 - η μ_d)^{n - N₁}` thereafter,
     and converges to `staircaseLoss α → 0` and `w_n → targetW α` (with `K`-independent rate
     `1 - η / 144` when `α ≡ 1`!).
5. **Sharp Step-Size & Boundary Counterexamples + Concrete Witnesses
   (`staircase_k1_gd_period2_and_blowup_counterexample`,
    `staircase_k2_neg_saddle_gd_counterexample`,
    `d58_all_k_discrete_gd_witness`)**:
   - `K = 1, α = ![1], w₀ = ![0]`: `η = 2` gives exact period-2 `0 ↔ 2` (`L = 1/2` forever),
     `η = 3` diverges (`|w_n| → ∞`, `L → ∞`).
   - `K = 2, α = ![1, 1], w₀ = ![0, -1]`: fixed forever at `L = 1` for ALL `η > 0`.
   - `K = 4, α ≡ 1, w₀ = 0` (`1 - η / 144` tail) and `K = 5, α = ![2, 1, 3, 3/2, 1],
     w₀ = ![0, 4, 0, 2, 0]` (`w_n → ![2, 1/2, 3, 1/2, 2/3]`).
-/

open scoped BigOperators NNReal
open Filter Topology Metric Set
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase
open TheoryLab.NNSubRiemannian.D50AllKStaircase
open TheoryLab.NNSubRiemannian.D57StaircaseBregmanLyapunov

namespace TheoryLab.NNSubRiemannian.D58StaircaseDiscreteGlobal

/-! ### 0. Discrete GD Step & Elementary Helpers -/

/-- One fixed-step explicit gradient descent step on `staircaseLoss α`. -/
def stairGDStep {K : ℕ} (α : Fin K → ℝ) (η : ℝ) (w : Fin K → ℝ) : Fin K → ℝ :=
  w + η • stairNegGrad α w

lemma stairGDStep_apply {K : ℕ} (α : Fin K → ℝ) (η : ℝ) (w : Fin K → ℝ) (i : Fin K) :
    stairGDStep α η w i = w i + η * stairNegGrad α w i := rfl

private lemma abs_prodExcept_le_pow {K : ℕ} {w : Fin K → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hw : ∀ j : Fin K, |w j| ≤ R) (m : ℕ) (i : Fin K) :
    |prodExcept w m i| ≤ R ^ (K - 1) := by
  unfold prodExcept
  rw [Finset.abs_prod]
  calc ∏ j : Fin K, |if j.val ≤ m ∧ j ≠ i then w j else 1|
      ≤ ∏ j : Fin K, (if j ≠ i then R else 1) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
        by_cases hji : j = i
        · simp [hji]
        · by_cases hjm : j.val ≤ m
          · simp [hji, hjm, hw j]
          · simp [hji, hjm]; linarith
    _ = ∏ _j ∈ Finset.univ.erase i, R := by
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun j _ => j) ?_ ?_ ?_ ?_
        · intro j hj; simpa using (Finset.mem_filter.mp hj).2
        · intro _ _ _ _ h; exact h
        · intro j hj; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_erase.mp hj).1⟩, rfl⟩
        · intro _ _; rfl
    _ = R ^ (K - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private lemma abs_prefixProdW_le_pow {K : ℕ} {w : Fin K → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hw : ∀ j : Fin K, |w j| ≤ R) (m : ℕ) :
    |prefixProdW w m| ≤ R ^ K := by
  unfold prefixProdW
  rw [Finset.abs_prod]
  calc ∏ j : Fin K, |if j.val ≤ m then w j else 1|
      ≤ ∏ _j : Fin K, R := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
        by_cases hjm : j.val ≤ m
        · simp [hjm, hw j]
        · simp [hjm]; linarith
    _ = R ^ K := by rw [Finset.prod_const, Finset.card_fin]

private lemma prefixProdW_succ_eq {K : ℕ} (w : Fin K → ℝ) {k : ℕ} (hk : k + 1 < K) :
    prefixProdW w (k + 1) = prefixProdW w k * w ⟨k + 1, hk⟩ := by
  unfold prefixProdW
  have hrew : (∏ j : Fin K, if j.val ≤ k + 1 then w j else 1) =
      (∏ j : Fin K, if j.val ≤ k then w j else 1) *
      (∏ j : Fin K, if j = ⟨k + 1, hk⟩ then w j else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h1 : j.val ≤ k
    · have h2 : j.val ≤ k + 1 := by omega
      have h3 : j ≠ ⟨k + 1, hk⟩ := fun heq => by subst heq; dsimp at h1; omega
      simp [h1, h2, h3]
    · by_cases h3 : j = ⟨k + 1, hk⟩
      · subst h3; simp
      · have h2 : ¬ j.val ≤ k + 1 := by
          intro hle; apply h3; ext; dsimp; omega
        simp [h1, h2, h3]
  rw [hrew, Finset.prod_ite_eq']
  simp

private lemma prefixProdW_zero_eq {K : ℕ} (w : Fin K → ℝ) (h0 : 0 < K) :
    prefixProdW w 0 = w ⟨0, h0⟩ := by
  unfold prefixProdW
  have : ∀ j : Fin K, (if j.val ≤ 0 then w j else 1) = if j = ⟨0, h0⟩ then w j else 1 := fun j => by
    by_cases hj : j = ⟨0, h0⟩
    · subst hj; simp
    · have hpos : ¬ j.val ≤ 0 := by intro hle; apply hj; ext; dsimp; omega
      simp [hj, hpos]
  simp_rw [this]
  rw [Finset.prod_ite_eq']; simp

/-- Nonnegativity preservation of a single discrete GD step on `closedBall 0 R`. -/
lemma stairGDStep_nonneg_of_step_le {K : ℕ} {α w : Fin K → ℝ} {R η : ℝ}
    (hα : ∀ i : Fin K, 0 ≤ α i) (hR : 1 ≤ R)
    (hw_nn : ∀ i : Fin K, 0 ≤ w i) (hw_le : ∀ i : Fin K, w i ≤ R)
    (hη0 : 0 ≤ η) (hη_hi : η * ((K : ℝ) * R ^ (2 * (K - 1))) ≤ 1) :
    ∀ i : Fin K, 0 ≤ stairGDStep α η w i := fun i => by
  rw [stairGDStep_apply]
  have hw_abs : ∀ j : Fin K, |w j| ≤ R := fun j => by rw [abs_of_nonneg (hw_nn j)]; exact hw_le j
  have hpe_nn : ∀ m : ℕ, 0 ≤ prodExcept w m i := fun m => prodExcept_nonneg_of_nonneg hw_nn m i
  have hpe_le : ∀ m : ℕ, prodExcept w m i ≤ R ^ (K - 1) := fun m => by
    have := abs_prodExcept_le_pow hR hw_abs m i; rwa [abs_of_nonneg (hpe_nn m)] at this
  have hg_lo : -((K : ℝ) * R ^ (2 * (K - 1))) * w i ≤ stairNegGrad α w i := by
    unfold stairNegGrad
    calc -((K : ℝ) * R ^ (2 * (K - 1))) * w i
        = ∑ _m : Fin K, -(R ^ (2 * (K - 1)) * w i) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ m : Fin K, if i.val ≤ m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0 := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases h : i.val ≤ m.val
          · simp only [h, ↓reduceIte]
            have h1 : -(prefixProdW w m.val * prodExcept w m.val i) ≤
                (α m - prefixProdW w m.val) * prodExcept w m.val i := by
              nlinarith [mul_nonneg (hα m) (hpe_nn m.val)]
            have h2 : prefixProdW w m.val * prodExcept w m.val i =
                w i * (prodExcept w m.val i) ^ 2 := by
              rw [prefixProdW_eq_mul_except w h]; ring
            have hsq : (prodExcept w m.val i) ^ 2 ≤ R ^ (2 * (K - 1)) := by
              calc (prodExcept w m.val i) ^ 2 ≤ (R ^ (K - 1)) ^ 2 :=
                    pow_le_pow_left₀ (hpe_nn m.val) (hpe_le m.val) 2
                _ = R ^ (2 * (K - 1)) := by rw [← pow_mul, mul_comm]
            have h3 : w i * (prodExcept w m.val i) ^ 2 ≤ R ^ (2 * (K - 1)) * w i := by
              nlinarith [mul_le_mul_of_nonneg_left hsq (hw_nn i)]
            linarith
          · simp only [h, ↓reduceIte]
            have : 0 ≤ R ^ (2 * (K - 1)) * w i := mul_nonneg (by positivity) (hw_nn i)
            linarith
  have hm := mul_le_mul_of_nonneg_left hg_lo hη0
  have hpos : 0 ≤ (1 - η * ((K : ℝ) * R ^ (2 * (K - 1)))) * w i :=
    mul_nonneg (by linarith) (hw_nn i)
  linarith

/-! ### 1. Exact Line-Segment Derivative & `ℓ₂` Descent Lemma -/

/-- Exact directional derivative of `prefixProdW` along any line `s ↦ w + s • d`. -/
lemma hasDerivAt_prefixProdW_line {K : ℕ} (w d : Fin K → ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun τ => prefixProdW (w + τ • d) m)
      (∑ i : Fin K, if i.val ≤ m then d i * prodExcept (w + s • d) m i else 0) s := by
  unfold prefixProdW
  have hfac : ∀ j : Fin K,
      HasDerivAt (fun τ => if j.val ≤ m then (w + τ • d) j else 1)
        (if j.val ≤ m then d j else 0) s := fun j => by
    by_cases hjm : j.val ≤ m
    · simp only [hjm, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (((hasDerivAt_id s).mul_const (d j)).const_add (w j)).congr_deriv (by simp)
    · simp only [hjm, ↓reduceIte]; exact hasDerivAt_const s 1
  have hprod := HasDerivAt.fun_finset_prod (u := Finset.univ) (fun j _ => hfac j)
  refine hprod.congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases him : i.val ≤ m
  · simp only [him, ↓reduceIte, smul_eq_mul]
    rw [mul_comm]; congr 1
    unfold prodExcept
    have hrew : ∀ j ∈ Finset.univ.erase i,
        (if j.val ≤ m then (w + s • d) j else 1) =
        (if j.val ≤ m ∧ j ≠ i then (w + s • d) j else 1) := fun j hj => by
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [Finset.prod_congr rfl hrew, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp
  · simp [him]

/-- Exact directional derivative of `staircaseLoss α` along any line `s ↦ w + s • d`. -/
theorem hasDerivAt_staircaseLoss_line {K : ℕ} (α w d : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun τ => staircaseLoss α (w + τ • d))
      (-(∑ i : Fin K, stairNegGrad α (w + s • d) i * d i)) s := by
  unfold staircaseLoss
  have hterm : ∀ m : Fin K,
      HasDerivAt (fun τ => (prefixProdW (w + τ • d) m.val - α m) ^ 2)
        (2 * (prefixProdW (w + s • d) m.val - α m) *
          ∑ i : Fin K, if i.val ≤ m.val then d i * prodExcept (w + s • d) m.val i else 0) s :=
    fun m => (((hasDerivAt_prefixProdW_line w d m.val s).sub_const (α m)).pow 2).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => hterm m)).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  unfold stairNegGrad
  have hlhs : (1 / 2 : ℝ) * ∑ m : Fin K,
      2 * (prefixProdW (w + s • d) m.val - α m) *
        ∑ i : Fin K, (if i.val ≤ m.val then d i * prodExcept (w + s • d) m.val i else 0) =
      ∑ m : Fin K, ∑ i : Fin K,
        if i.val ≤ m.val then (prefixProdW (w + s • d) m.val - α m) * prodExcept (w + s • d) m.val i * d i else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (1 / 2 : ℝ) * (2 * (prefixProdW (w + s • d) m.val - α m) *
        ∑ i : Fin K, if i.val ≤ m.val then d i * prodExcept (w + s • d) m.val i else 0) =
        (prefixProdW (w + s • d) m.val - α m) *
        ∑ i : Fin K, if i.val ≤ m.val then d i * prodExcept (w + s • d) m.val i else 0 by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val ≤ m.val <;> simp [h]; ring
  rw [hlhs, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : i.val ≤ m.val <;> simp [h]; ring

/-- `staircaseLoss α` is antitone along any `Ici 0` gradient-flow solution. -/
lemma staircaseLoss_antitone_of_gf {K : ℕ} {α : Fin K → ℝ} {w : ℝ → Fin K → ℝ}
    (hfd : ∀ t ≥ 0, HasDerivWithinAt w (stairNegGrad α (w t)) (Ici 0) t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    staircaseLoss α (w t) ≤ staircaseLoss α (w s) := by
  have hderiv : ∀ τ ≥ 0,
      HasDerivWithinAt (fun u => staircaseLoss α (w u))
        (-(∑ i : Fin K, stairNegGrad α (w τ) i ^ 2)) (Ici 0) τ := fun τ hτ => by
    unfold staircaseLoss
    have hcoord : ∀ i : Fin K, HasDerivWithinAt (fun u => w u i) (stairNegGrad α (w τ) i) (Ici 0) τ :=
      fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
        τ (hfd τ hτ)
    have hpp : ∀ m : ℕ, HasDerivWithinAt (fun u => prefixProdW (w u) m)
        (∑ i : Fin K, if i.val ≤ m then stairNegGrad α (w τ) i * prodExcept (w τ) m i else 0) (Ici 0) τ :=
      fun m => by
        unfold prefixProdW
        have hfac : ∀ j : Fin K,
            HasDerivWithinAt (fun u => if j.val ≤ m then w u j else 1)
              (if j.val ≤ m then stairNegGrad α (w τ) j else 0) (Ici 0) τ := fun j => by
          by_cases hjm : j.val ≤ m
          · simp only [hjm, ↓reduceIte]; exact hcoord j
          · simp only [hjm, ↓reduceIte]; exact hasDerivWithinAt_const τ _ 1
        refine (HasDerivWithinAt.fun_finset_prod (u := Finset.univ) (fun j _ => hfac j)).congr_deriv ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases him : i.val ≤ m
        · simp only [him, ↓reduceIte, smul_eq_mul]; rw [mul_comm]; congr 1
          unfold prodExcept
          have hrew : ∀ j ∈ Finset.univ.erase i,
              (if j.val ≤ m then w τ j else 1) = (if j.val ≤ m ∧ j ≠ i then w τ j else 1) :=
            fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [Finset.prod_congr rfl hrew, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; simp
        · simp [him]
    have hterm : ∀ m : Fin K,
        HasDerivWithinAt (fun u => (prefixProdW (w u) m.val - α m) ^ 2)
          (2 * (prefixProdW (w τ) m.val - α m) *
            ∑ i : Fin K, if i.val ≤ m.val then stairNegGrad α (w τ) i * prodExcept (w τ) m.val i else 0)
          (Ici 0) τ := fun m =>
      (((hpp m.val).sub_const (α m)).pow 2).congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
    refine ((HasDerivWithinAt.fun_sum (u := Finset.univ) (fun m _ => hterm m)).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    unfold stairNegGrad
    have hlhs : (1 / 2 : ℝ) * ∑ m : Fin K,
        2 * (prefixProdW (w τ) m.val - α m) *
          ∑ i : Fin K, (if i.val ≤ m.val then (∑ m' : Fin K, if i.val ≤ m'.val then (α m' - prefixProdW (w τ) m'.val) * prodExcept (w τ) m'.val i else 0) * prodExcept (w τ) m.val i else 0) =
        ∑ m : Fin K, ∑ i : Fin K,
          if i.val ≤ m.val then (prefixProdW (w τ) m.val - α m) * prodExcept (w τ) m.val i *
            (∑ m' : Fin K, if i.val ≤ m'.val then (α m' - prefixProdW (w τ) m'.val) * prodExcept (w τ) m'.val i else 0) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [show (1 / 2 : ℝ) * (2 * (prefixProdW (w τ) m.val - α m) *
          ∑ i : Fin K, if i.val ≤ m.val then (∑ m' : Fin K, if i.val ≤ m'.val then (α m' - prefixProdW (w τ) m'.val) * prodExcept (w τ) m'.val i else 0) * prodExcept (w τ) m.val i else 0) =
          (prefixProdW (w τ) m.val - α m) *
          ∑ i : Fin K, if i.val ≤ m.val then (∑ m' : Fin K, if i.val ≤ m'.val then (α m' - prefixProdW (w τ) m'.val) * prodExcept (w τ) m'.val i else 0) * prodExcept (w τ) m.val i else 0 by ring,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val ≤ m.val <;> simp [h]; ring
    rw [hlhs, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : i.val ≤ m.val <;> simp [h]; ring
  have hanti : AntitoneOn (fun u => staircaseLoss α (w u)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun τ hτ => (hderiv τ hτ).continuousWithinAt)
      (fun τ hτ => (hderiv τ (interior_subset hτ)).differentiableWithinAt.differentiableAt
        (Ici_mem_nhds (by rwa [interior_Ici] at hτ)) |>.differentiableWithinAt)
      (fun τ hτ => by
        have hmem : Ici (0 : ℝ) ∈ 𝓝 τ := Ici_mem_nhds (by rwa [interior_Ici] at hτ)
        rw [((hderiv τ (interior_subset hτ)).hasDerivAt hmem).deriv]
        have hnn : 0 ≤ ∑ i : Fin K, stairNegGrad α (w τ) i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith)
  exact hanti hs (le_trans hs hst) hst

/-- Smoothness descent lemma for `stairGDStep` whenever the line segment lies in `closedBall 0 R`. -/
theorem staircaseLoss_gd_descent {K : ℕ} {α w : Fin K → ℝ} {R η : ℝ}
    (hR : 1 ≤ R) (hη : 0 ≤ η)
    (hw : w ∈ closedBall (0 : Fin K → ℝ) R)
    (hstep : stairGDStep α η w ∈ closedBall (0 : Fin K → ℝ) R)
    (hηL : η * (K : ℝ) * stairFieldALip α R ≤ 1) :
    staircaseLoss α (stairGDStep α η w) ≤
      staircaseLoss α w - (η / 2) * ∑ i : Fin K, stairNegGrad α w i ^ 2 := by
  set g := stairNegGrad α w
  set L := stairFieldALip α R
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, w + s • (η • g) ∈ closedBall (0 : Fin K → ℝ) R := fun s hs => by
    have hconv : w + s • (η • g) = (1 - s) • w + s • stairGDStep α η w := by
      unfold stairGDStep; ext i; simp [g]; ring
    rw [hconv]
    exact convex_closedBall (0 : Fin K → ℝ) R hw hstep (by linarith [hs.2]) hs.1 (by ring)
  set φ : ℝ → ℝ := fun s =>
    staircaseLoss α (w + s • (η • g)) - staircaseLoss α w +
      s * η * ∑ i : Fin K, g i ^ 2 -
      (1 / 2 : ℝ) * ((K : ℝ) * L * η ^ 2 * ∑ i : Fin K, g i ^ 2) * s ^ 2
  have hφd : ∀ s : ℝ, HasDerivAt φ
      (-(∑ i : Fin K, stairNegGrad α (w + s • (η • g)) i * (η * g i)) +
        η * ∑ i : Fin K, g i ^ 2 -
        ((K : ℝ) * L * η ^ 2 * ∑ i : Fin K, g i ^ 2) * s) s := fun s => by
    have h1 := hasDerivAt_staircaseLoss_line α w (η • g) s
    have h2 : HasDerivAt (fun τ : ℝ => τ * η * ∑ i : Fin K, g i ^ 2)
        (η * ∑ i : Fin K, g i ^ 2) s := by
      simpa [mul_assoc] using (hasDerivAt_id s).mul_const (η * ∑ i : Fin K, g i ^ 2)
    have h3 : HasDerivAt
        (fun τ : ℝ => (1 / 2 : ℝ) * ((K : ℝ) * L * η ^ 2 * ∑ i : Fin K, g i ^ 2) * τ ^ 2)
        (((K : ℝ) * L * η ^ 2 * ∑ i : Fin K, g i ^ 2) * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul
        ((1 / 2 : ℝ) * ((K : ℝ) * L * η ^ 2 * ∑ i : Fin K, g i ^ 2))) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    exact (((h1.sub_const _).add h2).sub h3).congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul])
  have hanti : AntitoneOn φ (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ => (hφd s).continuousAt.continuousWithinAt)
      (fun s _ => (hφd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hφd s).deriv]
        have hsI : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
        have hlip := (stairFieldA_lipschitzOnWith_closedBall α hR).dist_le_mul
          (w + s • (η • g)) (hmem s hsI) w hw
        have hnorm_diff : ‖stairNegGrad α (w + s • (η • g)) - g‖ ≤ L * (s * η * ‖g‖) := by
          rw [dist_eq_norm, dist_eq_norm] at hlip
          calc ‖stairNegGrad α (w + s • (η • g)) - g‖
              ≤ L * ‖w + s • (η • g) - w‖ := by simpa [L] using hlip
            _ = L * ‖s • (η • g)‖ := by rw [add_sub_cancel_left]
            _ = L * (s * η * ‖g‖) := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hsI.1, Real.norm_of_nonneg hη]; ring
        have hsum_bd : ∑ i : Fin K, (g i - stairNegGrad α (w + s • (η • g)) i) * (η * g i) ≤
            (K : ℝ) * L * η ^ 2 * (∑ i : Fin K, g i ^ 2) * s := by
          calc ∑ i : Fin K, (g i - stairNegGrad α (w + s • (η • g)) i) * (η * g i)
              ≤ ∑ i : Fin K, |(g i - stairNegGrad α (w + s • (η • g)) i) * (η * g i)| :=
                Finset.sum_le_sum fun _ _ => le_abs_self _
            _ ≤ ∑ _i : Fin K, (L * (s * η * ‖g‖)) * (η * ‖g‖) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg hη]
                have h1 : |g i - stairNegGrad α (w + s • (η • g)) i| ≤ L * (s * η * ‖g‖) := by
                  rw [abs_sub_comm]
                  have h1_pi := norm_le_pi_norm (stairNegGrad α (w + s • (η • g)) - g) i
                  rw [Real.norm_eq_abs, Pi.sub_apply] at h1_pi
                  exact h1_pi.trans hnorm_diff
                have h2 : |g i| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm g i
                have hL_nn : 0 ≤ L := by
                  dsimp only [L, stairFieldALip]
                  have hαe : 0 ≤ alphaEnv α := by linarith [alphaEnv_ge_one α]
                  positivity
                exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hη) (by positivity)
                  (mul_nonneg hL_nn (mul_nonneg (mul_nonneg hsI.1 hη) (norm_nonneg g)))
            _ = (K : ℝ) * L * η ^ 2 * s * ‖g‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            _ ≤ (K : ℝ) * L * η ^ 2 * s * (∑ i : Fin K, g i ^ 2) := by
                have hsq : ‖g‖ ^ 2 ≤ ∑ i : Fin K, g i ^ 2 := by
                  rcases Nat.eq_zero_or_pos K with rfl | hK
                  · rw [Subsingleton.elim g 0]; simp
                  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin K)))
                      ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i => ‖g i‖)
                    have hnorm_le : ‖g‖ ≤ |g i₀| :=
                      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
                        have hle := Finset.le_sup' (f := fun j : Fin K => ‖g j‖) (Finset.mem_univ i)
                        rw [hi₀, Real.norm_eq_abs] at hle; exact hle
                    calc ‖g‖ ^ 2 ≤ |g i₀| ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hnorm_le 2
                      _ = g i₀ ^ 2 := sq_abs _
                      _ ≤ ∑ i : Fin K, g i ^ 2 :=
                          Finset.single_le_sum (f := fun j : Fin K => g j ^ 2)
                            (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
                have hL_nn : 0 ≤ L := by
                  dsimp only [L, stairFieldALip]
                  have hαe : 0 ≤ alphaEnv α := by linarith [alphaEnv_ge_one α]
                  positivity
                exact mul_le_mul_of_nonneg_left hsq
                  (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hL_nn) (sq_nonneg η)) hsI.1)
            _ = (K : ℝ) * L * η ^ 2 * (∑ i : Fin K, g i ^ 2) * s := by ring
        have hrew : -(∑ i : Fin K, stairNegGrad α (w + s • (η • g)) i * (η * g i)) +
            η * ∑ i : Fin K, g i ^ 2 =
            ∑ i : Fin K, (g i - stairNegGrad α (w + s • (η • g)) i) * (η * g i) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith)
  have h01 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = staircaseLoss α (stairGDStep α η w) - staircaseLoss α w +
      η * ∑ i : Fin K, g i ^ 2 - (1 / 2 : ℝ) * ((K : ℝ) * L * η ^ 2 * ∑ i : Fin K, g i ^ 2) := by
    simp [φ, stairGDStep, g]
  rw [hφ0, hφ1] at h01
  have hgsq : 0 ≤ ∑ i : Fin K, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hη_sq : η * ((K : ℝ) * L * η) ≤ η := (mul_le_mul_of_nonneg_left (by linarith : (K : ℝ) * L * η ≤ 1) hη).trans_eq (mul_one η)
  nlinarith [mul_le_mul_of_nonneg_right hη_sq hgsq]

/-! ### 2. Sublevel Trapping, `D41` Balance-PL & Geometric Late-Time Convergence -/

/-- Minimum positive target value `min_i α_i` (defaulting to `1` when `K = 0`). -/
noncomputable def minAlpha {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  if h : 0 < K then
    Finset.inf' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩ α
  else 1

lemma minAlpha_pos {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) : 0 < minAlpha α := by
  unfold minAlpha
  split_ifs with h
  · exact (Finset.lt_inf'_iff _).mpr fun i _ => hα i
  · exact one_pos

lemma minAlpha_le {K : ℕ} (α : Fin K → ℝ) (i : Fin K) : minAlpha α ≤ α i := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold minAlpha; simp only [hK, ↓reduceDIte]
  exact Finset.inf'_le α (Finset.mem_univ i)

/-- Maximum positive target weight `max_i targetW α i` (defaulting to `1` when `K = 0`). -/
noncomputable def maxTargetW {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  if h : 0 < K then
    Finset.sup' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩ (targetW α)
  else 1

lemma maxTargetW_ge_one_or_pos {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) :
    0 < maxTargetW α := by
  unfold maxTargetW
  split_ifs with h
  · exact lt_of_lt_of_le (targetW_pos hα ⟨0, h⟩) (Finset.le_sup' (targetW α) (Finset.mem_univ _))
  · exact one_pos

lemma targetW_le_maxTargetW {K : ℕ} (α : Fin K → ℝ) (i : Fin K) :
    targetW α i ≤ maxTargetW α := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold maxTargetW; simp only [hK, ↓reduceDIte]
  exact Finset.le_sup' (targetW α) (Finset.mem_univ i)

/-- **Global Sublevel Box Theorem (NO `w ≥ 0` assumption!)**:
`staircaseLoss α w ≤ (minAlpha α)² / 8` automatically implies
`α_i / 2 ≤ p_i(w) ≤ (3/2) α_i` AND `targetW α i / 3 ≤ w_i ≤ 3 * targetW α i` for ALL `i`. -/
theorem staircase_sublevel_bounds {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i)
    (hL : staircaseLoss α w ≤ minAlpha α ^ 2 / 8) :
    (∀ i : Fin K, α i / 2 ≤ prefixProdW w i.val ∧ prefixProdW w i.val ≤ (3 / 2) * α i) ∧
    (∀ i : Fin K, targetW α i / 3 ≤ w i ∧ w i ≤ 3 * targetW α i) := by
  have hp_bd : ∀ i : Fin K, α i / 2 ≤ prefixProdW w i.val ∧ prefixProdW w i.val ≤ (3 / 2) * α i := fun i => by
    have hsq : (prefixProdW w i.val - α i) ^ 2 ≤ (α i / 2) ^ 2 := by
      have h1 : (prefixProdW w i.val - α i) ^ 2 ≤ ∑ m : Fin K, (prefixProdW w m.val - α m) ^ 2 :=
        Finset.single_le_sum (f := fun m : Fin K => (prefixProdW w m.val - α m) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 : ∑ m : Fin K, (prefixProdW w m.val - α m) ^ 2 = 2 * staircaseLoss α w := by
        unfold staircaseLoss; ring
      have h3 : minAlpha α ^ 2 ≤ α i ^ 2 :=
        pow_le_pow_left₀ (minAlpha_pos hα).le (minAlpha_le α i) 2
      nlinarith
    have habs : |prefixProdW w i.val - α i| ≤ α i / 2 := by
      have := abs_le_of_sq_le_sq hsq (by linarith [hα i]); exact this
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  refine ⟨hp_bd, fun i => ?_⟩
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi_eq : i = ⟨0, hK⟩ := Fin.ext h0
    subst hi_eq
    have hp0 := hp_bd ⟨0, hK⟩
    rw [prefixProdW_zero_eq w hK] at hp0
    have hu0 : targetW α ⟨0, hK⟩ = α ⟨0, hK⟩ := by simp [targetW]
    rw [hu0]
    exact ⟨by linarith [hp0.1, hα ⟨0, hK⟩], by linarith [hp0.2, hα ⟨0, hK⟩]⟩
  · have hprev_lt : i.val - 1 < K := by omega
    have hsucc_eq : i.val - 1 + 1 = i.val := by omega
    have hmul : prefixProdW w i.val = prefixProdW w (i.val - 1) * w i := by
      have h1 : prefixProdW w (i.val - 1 + 1) = prefixProdW w (i.val - 1) * w ⟨i.val - 1 + 1, by omega⟩ :=
        prefixProdW_succ_eq w (k := i.val - 1) (by omega)
      have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin K) = i := Fin.ext hsucc_eq
      calc prefixProdW w i.val = prefixProdW w (i.val - 1 + 1) := congrArg (prefixProdW w) hsucc_eq.symm
        _ = prefixProdW w (i.val - 1) * w ⟨i.val - 1 + 1, by omega⟩ := h1
        _ = prefixProdW w (i.val - 1) * w i := by rw [hfin]
    have hp_prev := hp_bd ⟨i.val - 1, hprev_lt⟩
    have hp_cur := hp_bd i
    have hpp_pos : 0 < prefixProdW w (i.val - 1) := by linarith [hp_prev.1, hα ⟨i.val - 1, hprev_lt⟩]
    have hu_eq : targetW α i = α i / α ⟨i.val - 1, hprev_lt⟩ := by
      unfold targetW; split_ifs with h0
      · omega
      · rfl
    rw [hu_eq]
    rw [hmul] at hp_cur
    constructor
    · rw [div_div, div_le_iff₀ (by linarith [hα ⟨i.val - 1, hprev_lt⟩])]
      have : α i / 2 ≤ ((3 / 2) * α ⟨i.val - 1, hprev_lt⟩) * w i :=
        hp_cur.1.trans (mul_le_mul_of_nonneg_right hp_prev.2 (by
          by_contra hneg; push_neg at hneg
          linarith [mul_neg_of_pos_of_neg hpp_pos hneg, hp_cur.1, hα i]))
      linarith
    · rw [mul_div_assoc', le_div_iff₀ (hα ⟨i.val - 1, hprev_lt⟩)]
      have hw_pos : 0 ≤ w i := by
        by_contra hneg; push_neg at hneg
        linarith [mul_neg_of_pos_of_neg hpp_pos hneg, hp_cur.1, hα i]
      have : (α ⟨i.val - 1, hprev_lt⟩ / 2) * w i ≤ (3 / 2) * α i :=
        (mul_le_mul_of_nonneg_right hp_prev.1 hw_pos).trans hp_cur.2
      linarith

/-- **General-`α > 0` `D41` Balance-PL Inequality**:
Whenever `c ≤ p_i(w)` and `|w_i| ≤ B` (`c, B > 0`), `D41`'s exact adjacent identity
`w_i g_i - w_{i+1} g_{i+1} = (α_i - p_i) p_i` yields
`(c² / (2 B²)) * staircaseLoss α w ≤ ∑ i, stairNegGrad α w i ^ 2` for ALL `K : ℕ`! -/
theorem staircase_arb_alpha_balance_pl {K : ℕ} {α w : Fin K → ℝ} {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B)
    (hp : ∀ i : Fin K, c ≤ prefixProdW w i.val)
    (hw : ∀ i : Fin K, |w i| ≤ B) :
    (c ^ 2 / (2 * B ^ 2)) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2 := by
  have hwg_eq : ∀ i : Fin K, w i * stairNegGrad α w i =
      ∑ m : Fin K, if i.val ≤ m.val then (α m - prefixProdW w m.val) * prefixProdW w m.val else 0 :=
    fun i => by
      unfold stairNegGrad; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : i.val ≤ m.val
      · simp only [h, ↓reduceIte]; rw [prefixProdW_eq_mul_except w h]; ring
      · simp [h]
  have hdiff : ∀ i : Fin K, (α i - prefixProdW w i.val) * prefixProdW w i.val =
      w i * stairNegGrad α w i -
        if h : i.val + 1 < K then w ⟨i.val + 1, h⟩ * stairNegGrad α w ⟨i.val + 1, h⟩ else 0 :=
    fun i => by
      rw [hwg_eq i]
      by_cases h : i.val + 1 < K
      · simp only [h, ↓reduceDIte]
        rw [hwg_eq ⟨i.val + 1, h⟩, ← Finset.sum_sub_distrib]
        have hrew : ∀ m : Fin K,
            (if i.val ≤ m.val then (α m - prefixProdW w m.val) * prefixProdW w m.val else 0) -
            (if i.val + 1 ≤ m.val then (α m - prefixProdW w m.val) * prefixProdW w m.val else 0) =
            if m = i then (α m - prefixProdW w m.val) * prefixProdW w m.val else 0 := fun m => by
          by_cases hm : m = i
          · subst hm; simp
          · by_cases h1 : i.val ≤ m.val
            · have h2 : i.val + 1 ≤ m.val := by
                by_contra hlt; apply hm; ext; omega
              simp [hm, h1, h2]
            · have h2 : ¬ i.val + 1 ≤ m.val := by omega
              simp [hm, h1, h2]
        simp_rw [hrew]; simp
      · simp only [h, ↓reduceDIte, sub_zero]
        have hrew : ∀ m : Fin K,
            (if i.val ≤ m.val then (α m - prefixProdW w m.val) * prefixProdW w m.val else 0) =
            if m = i then (α m - prefixProdW w m.val) * prefixProdW w m.val else 0 := fun m => by
          by_cases hm : m = i
          · subst hm; simp
          · have h1 : ¬ i.val ≤ m.val := by intro hle; apply hm; ext; omega
            simp [hm, h1]
        simp_rw [hrew]; simp
  have hterm_sq : ∀ i : Fin K, c ^ 2 * (prefixProdW w i.val - α i) ^ 2 ≤
      2 * B ^ 2 * (stairNegGrad α w i ^ 2 +
        if h : i.val + 1 < K then stairNegGrad α w ⟨i.val + 1, h⟩ ^ 2 else 0) := fun i => by
    have hp_pos : 0 < prefixProdW w i.val := lt_of_lt_of_le hc (hp i)
    have h1 : c * |prefixProdW w i.val - α i| ≤ |(α i - prefixProdW w i.val) * prefixProdW w i.val| := by
      rw [abs_mul, abs_sub_comm, abs_of_pos hp_pos, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)
    set gn : ℝ := if h : i.val + 1 < K then stairNegGrad α w ⟨i.val + 1, h⟩ else 0
    have h2 : |(α i - prefixProdW w i.val) * prefixProdW w i.val| ≤ B * (|stairNegGrad α w i| + |gn|) := by
      rw [hdiff i]
      by_cases h : i.val + 1 < K
      · simp only [h, ↓reduceDIte, gn] at ⊢
        calc |w i * stairNegGrad α w i - w ⟨i.val + 1, h⟩ * stairNegGrad α w ⟨i.val + 1, h⟩|
            ≤ |w i * stairNegGrad α w i| + |w ⟨i.val + 1, h⟩ * stairNegGrad α w ⟨i.val + 1, h⟩| := abs_sub _ _
          _ = |w i| * |stairNegGrad α w i| + |w ⟨i.val + 1, h⟩| * |stairNegGrad α w ⟨i.val + 1, h⟩| := by
              rw [abs_mul, abs_mul]
          _ ≤ B * |stairNegGrad α w i| + B * |stairNegGrad α w ⟨i.val + 1, h⟩| :=
              add_le_add (mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (hw ⟨i.val + 1, h⟩) (abs_nonneg _))
          _ = B * (|stairNegGrad α w i| + |stairNegGrad α w ⟨i.val + 1, h⟩|) := by ring
      · simp only [h, ↓reduceDIte, sub_zero, gn, abs_zero, add_zero]
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)
    have h12 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
    have hgn_sq : gn ^ 2 = if h : i.val + 1 < K then stairNegGrad α w ⟨i.val + 1, h⟩ ^ 2 else 0 := by
      dsimp only [gn]; split_ifs <;> simp
    rw [mul_pow, sq_abs, mul_pow] at h12
    nlinarith [sq_nonneg (|stairNegGrad α w i| - |gn|), sq_abs (stairNegGrad α w i), sq_abs gn, hB, hgn_sq]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun i _ => hterm_sq i
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hshift : ∑ i : Fin K, (if h : i.val + 1 < K then stairNegGrad α w ⟨i.val + 1, h⟩ ^ 2 else 0) ≤
      ∑ i : Fin K, stairNegGrad α w i ^ 2 := by
    have hrew : ∀ i : Fin K,
        (if h : i.val + 1 < K then stairNegGrad α w ⟨i.val + 1, h⟩ ^ 2 else 0) =
        ∑ j : Fin K, if j.val = i.val + 1 then stairNegGrad α w j ^ 2 else 0 := fun i => by
      by_cases h : i.val + 1 < K
      · simp only [h, ↓reduceDIte]
        have hcongr : ∀ j : Fin K,
            (if j.val = i.val + 1 then stairNegGrad α w j ^ 2 else 0) =
            (if j = ⟨i.val + 1, h⟩ then stairNegGrad α w j ^ 2 else 0) := fun j => by
          by_cases hj : j = ⟨i.val + 1, h⟩
          · subst hj; simp
          · have hne : j.val ≠ i.val + 1 := fun heq => hj (Fin.ext heq)
            simp [hj, hne]
        simp_rw [hcongr]; simp
      · simp only [h, ↓reduceDIte]
        symm; exact Finset.sum_eq_zero fun j _ => by
          have : j.val ≠ i.val + 1 := by omega
          simp [this]
    simp_rw [hrew]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
    · have : ∀ i : Fin K, j.val ≠ i.val + 1 := fun i => by omega
      simp [this, sq_nonneg]
    · have hprev : j.val - 1 < K := by omega
      have hcongr : ∀ i : Fin K,
          (if j.val = i.val + 1 then stairNegGrad α w j ^ 2 else 0) =
          (if i = ⟨j.val - 1, hprev⟩ then stairNegGrad α w j ^ 2 else 0) := fun i => by
        by_cases hi : i = ⟨j.val - 1, hprev⟩
        · subst hi; simp; omega
        · have hne : j.val ≠ i.val + 1 := fun heq => hi (Fin.ext (by dsimp; omega))
          simp [hi, hne]
      simp_rw [hcongr]; simp
  have hfin : c ^ 2 * ∑ i : Fin K, (prefixProdW w i.val - α i) ^ 2 ≤
      4 * B ^ 2 * ∑ i : Fin K, stairNegGrad α w i ^ 2 := by nlinarith [hB]
  unfold staircaseLoss
  rw [show c ^ 2 / (2 * B ^ 2) * ((1 / 2 : ℝ) * ∑ i : Fin K, (prefixProdW w i.val - α i) ^ 2) =
      (c ^ 2 * ∑ i : Fin K, (prefixProdW w i.val - α i) ^ 2) / (4 * B ^ 2) by ring,
    div_le_iff₀ (by positivity)]
  linarith

/-- Telescoping parameter error bound inside `{L ≤ ε₀}`: `p_i → α_i` implies `w_i → targetW α i`. -/
lemma abs_sub_targetW_le_of_sublevel {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i)
    (hL : staircaseLoss α w ≤ minAlpha α ^ 2 / 8) (i : Fin K) :
    |w i - targetW α i| ≤
      (2 / minAlpha α) * (1 + maxTargetW α) * Real.sqrt (2 * staircaseLoss α w) := by
  have hm_pos : 0 < minAlpha α := minAlpha_pos hα
  have hM_pos : 0 < maxTargetW α := maxTargetW_ge_one_or_pos hα
  have hsqrt_bd : ∀ j : Fin K, |prefixProdW w j.val - α j| ≤ Real.sqrt (2 * staircaseLoss α w) :=
    fun j => by
      have h1 : (prefixProdW w j.val - α j) ^ 2 ≤ 2 * staircaseLoss α w := by
        unfold staircaseLoss
        have := Finset.single_le_sum (f := fun m : Fin K => (prefixProdW w m.val - α m) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        linarith
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  have hL_nn : 0 ≤ 2 * staircaseLoss α w := by unfold staircaseLoss; positivity
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi_eq : i = ⟨0, hK⟩ := Fin.ext h0
    subst hi_eq
    have hu0 : targetW α ⟨0, hK⟩ = α ⟨0, hK⟩ := by simp [targetW]
    rw [hu0, ← prefixProdW_zero_eq w hK]
    rcases le_or_gt (minAlpha α) 1 with hm1 | hm1
    · have hc : 1 ≤ (2 / minAlpha α) * (1 + maxTargetW α) := by
        rw [show (2 / minAlpha α) * (1 + maxTargetW α) = 2 * (1 + maxTargetW α) / minAlpha α by ring,
          le_div_iff₀ hm_pos]
        linarith
      exact (hsqrt_bd ⟨0, hK⟩).trans (by nlinarith [Real.sqrt_nonneg (2 * staircaseLoss α w)])
    · have hu_ge : minAlpha α ≤ maxTargetW α := by
        have := targetW_le_maxTargetW α ⟨0, hK⟩; rw [hu0] at this; exact (minAlpha_le α ⟨0, hK⟩).trans this
      have hc : 1 ≤ (2 / minAlpha α) * (1 + maxTargetW α) := by
        rw [show (2 / minAlpha α) * (1 + maxTargetW α) = 2 * (1 + maxTargetW α) / minAlpha α by ring,
          le_div_iff₀ hm_pos]
        linarith
      exact (hsqrt_bd ⟨0, hK⟩).trans (by nlinarith [Real.sqrt_nonneg (2 * staircaseLoss α w)])
  · have hprev_lt : i.val - 1 < K := by omega
    have hsucc_eq : i.val - 1 + 1 = i.val := by omega
    have hmul : prefixProdW w i.val = prefixProdW w (i.val - 1) * w i := by
      have h1 : prefixProdW w (i.val - 1 + 1) = prefixProdW w (i.val - 1) * w ⟨i.val - 1 + 1, by omega⟩ :=
        prefixProdW_succ_eq w (k := i.val - 1) (by omega)
      have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin K) = i := Fin.ext hsucc_eq
      calc prefixProdW w i.val = prefixProdW w (i.val - 1 + 1) := congrArg (prefixProdW w) hsucc_eq.symm
        _ = prefixProdW w (i.val - 1) * w ⟨i.val - 1 + 1, by omega⟩ := h1
        _ = prefixProdW w (i.val - 1) * w i := by rw [hfin]
    have hu_eq : targetW α i = α i / α ⟨i.val - 1, hprev_lt⟩ := by
      unfold targetW; split_ifs with h0
      · omega
      · rfl
    have hpp_ge : minAlpha α / 2 ≤ prefixProdW w (i.val - 1) :=
      le_trans (by linarith [minAlpha_le α ⟨i.val - 1, hprev_lt⟩])
        ((staircase_sublevel_bounds hα hL).1 ⟨i.val - 1, hprev_lt⟩).1
    have hpp_pos : 0 < prefixProdW w (i.val - 1) := by linarith
    have hrel : prefixProdW w (i.val - 1) * (w i - targetW α i) =
        (prefixProdW w i.val - α i) - targetW α i * (prefixProdW w (i.val - 1) - α ⟨i.val - 1, hprev_lt⟩) := by
      have : targetW α i * α ⟨i.val - 1, hprev_lt⟩ = α i := by
        rw [hu_eq, div_mul_cancel₀ _ (hα ⟨i.val - 1, hprev_lt⟩).ne']
      linarith
    have h1 : (minAlpha α / 2) * |w i - targetW α i| ≤
        (1 + maxTargetW α) * Real.sqrt (2 * staircaseLoss α w) := by
      calc (minAlpha α / 2) * |w i - targetW α i|
          ≤ prefixProdW w (i.val - 1) * |w i - targetW α i| := mul_le_mul_of_nonneg_right hpp_ge (abs_nonneg _)
        _ = |prefixProdW w (i.val - 1) * (w i - targetW α i)| := by rw [abs_mul, abs_of_pos hpp_pos]
        _ = |(prefixProdW w i.val - α i) - targetW α i * (prefixProdW w (i.val - 1) - α ⟨i.val - 1, hprev_lt⟩)| := by rw [hrel]
        _ ≤ |prefixProdW w i.val - α i| + |targetW α i| * |prefixProdW w (i.val - 1) - α ⟨i.val - 1, hprev_lt⟩| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ Real.sqrt (2 * staircaseLoss α w) + maxTargetW α * Real.sqrt (2 * staircaseLoss α w) := by
            have htu : |targetW α i| ≤ maxTargetW α := by
              rw [abs_of_pos (targetW_pos hα i)]; exact targetW_le_maxTargetW α i
            exact add_le_add (hsqrt_bd i) (mul_le_mul htu (hsqrt_bd ⟨i.val - 1, hprev_lt⟩) (abs_nonneg _) hM_pos.le)
        _ = (1 + maxTargetW α) * Real.sqrt (2 * staircaseLoss α w) := by ring
    calc |w i - targetW α i|
        = (2 / minAlpha α) * ((minAlpha α / 2) * |w i - targetW α i|) := by field_simp [hm_pos.ne']
      _ ≤ (2 / minAlpha α) * ((1 + maxTargetW α) * Real.sqrt (2 * staircaseLoss α w)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / minAlpha α) * (1 + maxTargetW α) * Real.sqrt (2 * staircaseLoss α w) := by ring

/-- **Late-Time Sublevel Geometric Convergence**:
Once `staircaseLoss α w₀ ≤ minAlpha α ^ 2 / 8`, fixed-step GD stays strictly positive inside
`[targetW α i / 3, 3 * targetW α i]`, contracts geometrically at rate `1 - η * μ / 2`, and
converges to `targetW α`. -/
theorem staircase_sublevel_gd_geometric {K : ℕ} {α w₀ : Fin K → ℝ} {η : ℝ}
    (hα : ∀ i : Fin K, 0 < α i)
    (hL₀ : staircaseLoss α w₀ ≤ minAlpha α ^ 2 / 8)
    (hη0 : 0 < η) :
    let c := minAlpha α / 2
    let B := max 1 (3 * maxTargetW α)
    let R := B + max 1 (maxTargetW α)
    let μ := c ^ 2 / (2 * B ^ 2)
    η * stairFieldABound α R ≤ max 1 (maxTargetW α) →
    η * (K : ℝ) * stairFieldALip α R ≤ 1 →
    η * μ < 2 →
    let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
    (∀ n : ℕ, ∀ i : Fin K, targetW α i / 3 ≤ wn n i ∧ wn n i ≤ 3 * targetW α i) ∧
    (∀ n : ℕ, staircaseLoss α (wn n) ≤ (1 - η * μ / 2) ^ n * staircaseLoss α w₀) ∧
    Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 (targetW α i))) := by
  intro c B R μ hη_step hη_lip hη_μ wn
  have hc_pos : 0 < c := div_pos (minAlpha_pos hα) (by norm_num)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [le_max_left (1 : ℝ) (maxTargetW α)]
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hstep_sub : ∀ w : Fin K → ℝ, staircaseLoss α w ≤ minAlpha α ^ 2 / 8 →
      staircaseLoss α (stairGDStep α η w) ≤ (1 - η * μ / 2) * staircaseLoss α w ∧
      staircaseLoss α (stairGDStep α η w) ≤ minAlpha α ^ 2 / 8 := fun w hwL => by
    have hsub := staircase_sublevel_bounds hα hwL
    have hw_abs : ∀ i : Fin K, |w i| ≤ B := fun i => by
      rw [abs_of_pos (lt_of_lt_of_le (div_pos (targetW_pos hα i) (by norm_num)) (hsub.2 i).1)]
      exact (hsub.2 i).2.trans ((mul_le_mul_of_nonneg_left (targetW_le_maxTargetW α i) (by norm_num)).trans (le_max_right _ _))
    have hw_ball : w ∈ closedBall (0 : Fin K → ℝ) R := by
      rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => by
        rw [Real.norm_eq_abs]; exact (hw_abs i).trans (by dsimp only [R]; linarith [le_max_left (1 : ℝ) (maxTargetW α)])
    have hg_bd : ‖stairNegGrad α w‖ ≤ stairFieldABound α R := stairFieldA_norm_le_closedBall α hR1 hw_ball
    have hnext_ball : stairGDStep α η w ∈ closedBall (0 : Fin K → ℝ) R := by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
      rw [Real.norm_eq_abs, stairGDStep_apply]
      have hgi : |stairNegGrad α w i| ≤ stairFieldABound α R :=
        le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (stairNegGrad α w) i) hg_bd
      calc |w i + η * stairNegGrad α w i| ≤ |w i| + |η * stairNegGrad α w i| := abs_add_le _ _
        _ = |w i| + η * |stairNegGrad α w i| := by rw [abs_mul, abs_of_pos hη0]
        _ ≤ B + η * stairFieldABound α R := add_le_add (hw_abs i) (mul_le_mul_of_nonneg_left hgi hη0.le)
        _ ≤ R := by dsimp only [R]; linarith
    have hdesc := staircaseLoss_gd_descent hR1 hη0.le hw_ball hnext_ball hη_lip
    have hpl := staircase_arb_alpha_balance_pl (α := α) hc_pos hB_pos
      (fun i => le_trans (div_le_div_of_nonneg_right (minAlpha_le α i) (by norm_num)) (hsub.1 i).1) hw_abs
    have hdec : staircaseLoss α (stairGDStep α η w) ≤ (1 - η * μ / 2) * staircaseLoss α w := by
      have hm := mul_le_mul_of_nonneg_left hpl (div_nonneg hη0.le (by norm_num : (0 : ℝ) ≤ 2))
      have hμ_eq : η / 2 * ((c ^ 2 / (2 * B ^ 2)) * staircaseLoss α w) =
          (η * μ / 2) * staircaseLoss α w := by dsimp only [μ]; ring
      linarith
    have hnnL : 0 ≤ staircaseLoss α w := by unfold staircaseLoss; positivity
    exact ⟨hdec, hdec.trans ((mul_le_mul_of_nonneg_right
      (show 1 - η * μ / 2 ≤ 1 by linarith [mul_pos hη0 hμ_pos]) hnnL).trans
      (by rw [one_mul]; exact hwL))⟩
  have hind : ∀ n : ℕ, staircaseLoss α (wn n) ≤ minAlpha α ^ 2 / 8 ∧
      staircaseLoss α (wn n) ≤ (1 - η * μ / 2) ^ n * staircaseLoss α w₀ := fun n => by
    induction n with
    | zero => exact ⟨hL₀, by simp [wn]⟩
    | succ k ih =>
      dsimp only [wn]; rw [Function.iterate_succ_apply']
      obtain ⟨hdec, hle⟩ := hstep_sub _ ih.1
      refine ⟨hle, ?_⟩
      calc staircaseLoss α (stairGDStep α η ((stairGDStep α η)^[k] w₀))
          ≤ (1 - η * μ / 2) * staircaseLoss α ((stairGDStep α η)^[k] w₀) := hdec
        _ ≤ (1 - η * μ / 2) * ((1 - η * μ / 2) ^ k * staircaseLoss α w₀) :=
            mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ = (1 - η * μ / 2) ^ (k + 1) * staircaseLoss α w₀ := by ring
  have hboxes : ∀ n : ℕ, ∀ i : Fin K, targetW α i / 3 ≤ wn n i ∧ wn n i ≤ 3 * targetW α i :=
    fun n => (staircase_sublevel_bounds hα (hind n).1).2
  have hL_tend : Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (1 - η * μ / 2) ^ n * staircaseLoss α w₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - η * μ / 2)
        (by linarith [mul_pos hη0 hμ_pos])).mul_const (staircaseLoss α w₀)
    exact squeeze_zero (fun _ => by unfold staircaseLoss; positivity) (fun n => (hind n).2) h0
  have hw_tend : ∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 (targetW α i)) := fun i => by
    have hsq0 : Tendsto (fun n => (2 / minAlpha α) * (1 + maxTargetW α) *
        Real.sqrt (2 * staircaseLoss α (wn n))) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp (by simpa using hL_tend.const_mul 2)).const_mul
        ((2 / minAlpha α) * (1 + maxTargetW α))
      simpa using this
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by simpa [Real.norm_eq_abs] using abs_sub_targetW_le_of_sublevel hα (hind n).1 i) hsq0)
  exact ⟨hboxes, fun n => (hind n).2, hL_tend, hw_tend⟩

/-! ### 3. Explicit Finite-Time Euler–Grönwall Shadowing -/

/-- Explicit Euler–Grönwall shadowing of any bounded `Ici 0` gradient-flow trajectory `wGF`
on `[0, T]` with error `‖w_GD n - w_GF (n η)‖ ≤ (exp (L (T + 1)) - 1) * M * η`. -/
theorem staircase_euler_shadowing {K : ℕ} {α : Fin K → ℝ} {wGF : ℝ → Fin K → ℝ}
    {B T η : ℝ} (hB : 1 ≤ B) (hT : 0 ≤ T) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hfd : ∀ t ≥ 0, HasDerivWithinAt wGF (stairNegGrad α (wGF t)) (Ici 0) t)
    (hbd : ∀ t ≥ 0, wGF t ∈ closedBall (0 : Fin K → ℝ) B) :
    let R := B + 1
    let M := stairFieldABound α R
    let L := stairFieldALip α R
    (Real.exp (L * (T + 1)) - 1) * M * η ≤ 1 →
    let N := Nat.ceil (T / η)
    ∀ n ≤ N,
      (stairGDStep α η)^[n] (wGF 0) ∈ closedBall (0 : Fin K → ℝ) R ∧
      ‖(stairGDStep α η)^[n] (wGF 0) - wGF ((n : ℝ) * η)‖ ≤
        (Real.exp (L * ((n : ℝ) * η)) - 1) * M * η := by
  intro R M L hsmall N
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith
  have hαe_nn : 0 ≤ alphaEnv α := by linarith [alphaEnv_ge_one α]
  have hM_nn : 0 ≤ M := by dsimp only [M, stairFieldABound]; positivity
  have hL_nn : 0 ≤ L := by dsimp only [L, stairFieldALip]; positivity
  have hNη_le : (N : ℝ) * η ≤ T + 1 := by
    have h1 : (N : ℝ) < T / η + 1 := Nat.ceil_lt_add_one (div_nonneg hT hη0.le)
    have h2 : (N : ℝ) * η ≤ T + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη0.le
      rw [add_mul, div_mul_cancel₀ T hη0.ne', one_mul] at this; exact this
    linarith
  have hgf_R : ∀ t ≥ 0, wGF t ∈ closedBall (0 : Fin K → ℝ) R := fun t ht => by
    rw [mem_closedBall_zero_iff] at ⊢
    exact (mem_closedBall_zero_iff.mp (hbd t ht)).trans (by dsimp only [R]; linarith)
  have hstep_trunc : ∀ k : ℕ,
      ‖wGF (((k + 1 : ℕ) : ℝ) * η) - wGF ((k : ℝ) * η) - η • stairNegGrad α (wGF ((k : ℝ) * η))‖ ≤
        L * M * η ^ 2 := fun k => by
    set t0 : ℝ := (k : ℝ) * η
    set t1 : ℝ := t0 + η
    have ht0 : 0 ≤ t0 := by positivity
    have hrew_t1 : ((k + 1 : ℕ) : ℝ) * η = t1 := by dsimp only [t1, t0]; push_cast; ring
    rw [hrew_t1]
    have hg_const : ∀ t ≥ 0, ‖stairNegGrad α (wGF t)‖ ≤ M := fun t ht =>
      stairFieldA_norm_le_closedBall α hR1 (hgf_R t ht)
    have hgf_lip_t : ∀ t ∈ Icc t0 t1, ‖wGF t - wGF t0‖ ≤ M * η := fun t ht => by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := wGF) (f' := fun τ => stairNegGrad α (wGF τ)) (s := Icc t0 t1)
        (fun τ hτ => (hfd τ (le_trans ht0 hτ.1)).mono (fun u hu => le_trans ht0 hu.1))
        (fun τ hτ => hg_const τ (le_trans ht0 hτ.1))
        (convex_Icc t0 t1) ⟨le_rfl, by dsimp only [t1]; linarith⟩ ht
      have hlen : ‖t - t0‖ ≤ η := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      exact hmvt.trans (mul_le_mul_of_nonneg_left hlen hM_nn)
    set h : ℝ → Fin K → ℝ := fun t => wGF t - (t - t0) • stairNegGrad α (wGF t0)
    have hhd : ∀ t ∈ Icc t0 t1,
        HasDerivWithinAt h (stairNegGrad α (wGF t) - stairNegGrad α (wGF t0)) (Icc t0 t1) t :=
      fun t hτ =>
        ((hfd t (le_trans ht0 hτ.1)).mono (fun u hu => le_trans ht0 hu.1)).sub
          ((((hasDerivWithinAt_id t (Icc t0 t1)).sub_const t0).smul_const
            (stairNegGrad α (wGF t0))).congr_deriv (by simp))
    have hhbd : ∀ t ∈ Icc t0 t1,
        ‖stairNegGrad α (wGF t) - stairNegGrad α (wGF t0)‖ ≤ L * M * η := fun t ht => by
      have hl := (stairFieldA_lipschitzOnWith_closedBall α hR1).dist_le_mul
        (wGF t) (hgf_R t (le_trans ht0 ht.1)) (wGF t0) (hgf_R t0 ht0)
      rw [dist_eq_norm, dist_eq_norm] at hl
      have hl' : ‖stairNegGrad α (wGF t) - stairNegGrad α (wGF t0)‖ ≤ L * ‖wGF t - wGF t0‖ := by
        simpa [L] using hl
      exact hl'.trans ((mul_le_mul_of_nonneg_left (hgf_lip_t t ht) hL_nn).trans_eq (by ring))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := fun τ => stairNegGrad α (wGF τ) - stairNegGrad α (wGF t0)) (s := Icc t0 t1)
      hhd hhbd (convex_Icc t0 t1) ⟨le_rfl, by dsimp only [t1]; linarith⟩
      ⟨by dsimp only [t1]; linarith, le_rfl⟩
    have heq_sub : h t1 - h t0 = wGF t1 - wGF t0 - η • stairNegGrad α (wGF t0) := by
      dsimp only [h, t1]; ext i; simp; ring
    have hnorm_len : ‖t1 - t0‖ = η := by
      rw [show t1 - t0 = η by dsimp only [t1]; ring, Real.norm_of_nonneg hη0.le]
    rw [heq_sub, hnorm_len] at hmvt
    linarith
  have hind : ∀ n : ℕ, n ≤ N →
      (stairGDStep α η)^[n] (wGF 0) ∈ closedBall (0 : Fin K → ℝ) R ∧
      ‖(stairGDStep α η)^[n] (wGF 0) - wGF ((n : ℝ) * η)‖ ≤
        (Real.exp (L * ((n : ℝ) * η)) - 1) * M * η := fun n => by
    induction n with
    | zero =>
      intro _
      refine ⟨by simpa using hgf_R 0 le_rfl, by simp⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨hball_k, herr_k⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set wk := (stairGDStep α η)^[k] (wGF 0)
      set tk := (k : ℝ) * η
      set tk1 := ((k + 1 : ℕ) : ℝ) * η
      have htri : ‖stairGDStep α η wk - wGF tk1‖ ≤
          ‖wk - wGF tk‖ + η * ‖stairNegGrad α wk - stairNegGrad α (wGF tk)‖ +
          ‖wGF tk1 - wGF tk - η • stairNegGrad α (wGF tk)‖ := by
        have hdecomp : stairGDStep α η wk - wGF tk1 =
            (wk - wGF tk) + η • (stairNegGrad α wk - stairNegGrad α (wGF tk)) -
            (wGF tk1 - wGF tk - η • stairNegGrad α (wGF tk)) := by
          unfold stairGDStep; ext i; simp; ring
        rw [hdecomp]
        calc ‖(wk - wGF tk) + η • (stairNegGrad α wk - stairNegGrad α (wGF tk)) -
              (wGF tk1 - wGF tk - η • stairNegGrad α (wGF tk))‖
            ≤ ‖(wk - wGF tk) + η • (stairNegGrad α wk - stairNegGrad α (wGF tk))‖ +
              ‖wGF tk1 - wGF tk - η • stairNegGrad α (wGF tk)‖ := norm_sub_le _ _
          _ ≤ ‖wk - wGF tk‖ + ‖η • (stairNegGrad α wk - stairNegGrad α (wGF tk))‖ +
              ‖wGF tk1 - wGF tk - η • stairNegGrad α (wGF tk)‖ := by
              linarith [norm_add_le (wk - wGF tk) (η • (stairNegGrad α wk - stairNegGrad α (wGF tk)))]
          _ = _ := by rw [norm_smul, Real.norm_of_nonneg hη0.le]
      have hlip_k : ‖stairNegGrad α wk - stairNegGrad α (wGF tk)‖ ≤ L * ‖wk - wGF tk‖ := by
        have hl := (stairFieldA_lipschitzOnWith_closedBall α hR1).dist_le_mul
          wk hball_k (wGF tk) (hgf_R tk (by positivity))
        rw [dist_eq_norm, dist_eq_norm] at hl
        simpa [L] using hl
      have htrunc := hstep_trunc k
      have herr_next : ‖stairGDStep α η wk - wGF tk1‖ ≤ (Real.exp (L * tk1) - 1) * M * η := by
        have h1 : ‖stairGDStep α η wk - wGF tk1‖ ≤ (1 + η * L) * ‖wk - wGF tk‖ + L * M * η ^ 2 := by
          have := mul_le_mul_of_nonneg_left hlip_k hη0.le; linarith
        have h2 : (1 + η * L) * ‖wk - wGF tk‖ + L * M * η ^ 2 ≤
            (1 + η * L) * ((Real.exp (L * tk) - 1) * M * η) + L * M * η ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left herr_k (by positivity : 0 ≤ 1 + η * L)]
        have h3 : (1 + η * L) * ((Real.exp (L * tk) - 1) * M * η) + L * M * η ^ 2 =
            ((1 + η * L) * Real.exp (L * tk) - 1) * M * η := by ring
        have h4 : (1 + η * L) * Real.exp (L * tk) ≤ Real.exp (L * tk1) := by
          have he : 1 + η * L ≤ Real.exp (η * L) := by linarith [Real.add_one_le_exp (η * L)]
          calc (1 + η * L) * Real.exp (L * tk)
              ≤ Real.exp (η * L) * Real.exp (L * tk) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
            _ = Real.exp (η * L + L * tk) := (Real.exp_add _ _).symm
            _ = Real.exp (L * tk1) := by congr 1; dsimp only [tk, tk1]; push_cast; ring
        have h5 : ((1 + η * L) * Real.exp (L * tk) - 1) * M * η ≤ (Real.exp (L * tk1) - 1) * M * η := by
          have := mul_le_mul_of_nonneg_right (sub_le_sub_right h4 1) (mul_nonneg hM_nn hη0.le)
          linarith
        exact h1.trans (h2.trans (h3.trans_le h5))
      have htk1_le : tk1 ≤ T + 1 := by
        have hkN : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
        calc tk1 = (k + 1 : ℝ) * η := by dsimp only [tk1]; push_cast; ring
          _ ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_right hkN hη0.le
          _ ≤ T + 1 := hNη_le
      have hdist1 : ‖stairGDStep α η wk - wGF tk1‖ ≤ 1 := by
        have he_le : Real.exp (L * tk1) ≤ Real.exp (L * (T + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htk1_le hL_nn)
        exact herr_next.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_sub_right he_le 1) hM_nn) hη0.le).trans hsmall)
      have hball_next : stairGDStep α η wk ∈ closedBall (0 : Fin K → ℝ) R := by
        rw [mem_closedBall_zero_iff]
        calc ‖stairGDStep α η wk‖
            = ‖wGF tk1 + (stairGDStep α η wk - wGF tk1)‖ := by rw [add_sub_cancel]
          _ ≤ ‖wGF tk1‖ + ‖stairGDStep α η wk - wGF tk1‖ := norm_add_le _ _
          _ ≤ B + 1 := add_le_add (mem_closedBall_zero_iff.mp (hbd tk1 (by positivity))) hdist1
      exact ⟨hball_next, herr_next⟩
  exact hind

/-! ### 4. Unconditional `FULL_TARGET` All-`K` Discrete Fixed-Step GD Global Convergence -/

/-- **Unconditional All-`K`, All-`α > 0`, All-`w₀ ≥ 0` Discrete Fixed-Step GD Global Convergence**:
ZERO `hode`, `hnn`, `hbound`, `htail`, or `hL_hit`!
For EVERY `K : ℕ`, EVERY `α > 0`, and EVERY `w₀ ≥ 0` (including exact `w₀ = 0`), there exists
`η₀ > 0` such that for EVERY step size `0 < η ≤ η₀`, fixed-step discrete GD
`w_n = (stairGDStep α η)^[n] w₀`:
1. Remains nonnegative forever (`∀ n i, 0 ≤ w_n i`);
2. Enters `{L ≤ (min_i α_i)² / 8}` at some finite step `N₁`, stays strictly inside
   `[targetW α i / 3, 3 * targetW α i]` for all `n ≥ N₁`, and contracts geometrically at rate
   `1 - η * μ / 2` (with `μ = (min_i α_i / 2)² / (2 * max(1, 3 * max_i targetW α i)²)`,
   giving the **`K`-independent `1 - η / 144` tail** when `α ≡ 1`!);
3. Converges globally: `staircaseLoss α (w_n) → 0` and `∀ i, w_n i → targetW α i`! -/
theorem staircase_all_K_arb_alpha_gd_global_conv {K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let c := minAlpha α / 2
    let Bsub := max 1 (3 * maxTargetW α)
    let μ := c ^ 2 / (2 * Bsub ^ 2)
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin K, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ,
        (∀ n ≥ N₁, ∀ i : Fin K, targetW α i / 3 ≤ wn n i ∧ wn n i ≤ 3 * targetW α i) ∧
        (∀ n ≥ N₁, staircaseLoss α (wn n) ≤
          (1 - η * μ / 2) ^ (n - N₁) * staircaseLoss α (wn N₁))) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 (targetW α i))) := by
  intro c Bsub μ
  obtain ⟨wGF, hgf0, hgfd, _, _, hgf_bd, _, _, _, _, _, hgf_L_tend, _, _⟩ :=
    staircase_all_K_arb_alpha_well_posed_and_global_conv hα hw₀
  set ε₀ : ℝ := minAlpha α ^ 2 / 8
  have hε₀_pos : 0 < ε₀ := div_pos (sq_pos_of_pos (minAlpha_pos hα)) (by norm_num)
  obtain ⟨T₁, hT₁_nn, hT₁_le⟩ : ∃ T₁ ≥ 0, staircaseLoss α (wGF T₁) ≤ ε₀ / 2 := by
    have hev := (Metric.tendsto_atTop.mp hgf_L_tend) (ε₀ / 2) (half_pos hε₀_pos)
    obtain ⟨T, hT⟩ := hev
    refine ⟨max 0 T, le_max_left _ _, ?_⟩
    have hd := hT (max 0 T) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold staircaseLoss; positivity)] at hd
    exact hd.le
  set B₀ : ℝ := max 1 (Real.sqrt (4 * stairBregman α w₀ + Real.exp 2 * ∑ i : Fin K, targetW α i ^ 2))
  have hB₀1 : 1 ≤ B₀ := le_max_left _ _
  set R₀ : ℝ := B₀ + 1
  have hR₀1 : 1 ≤ R₀ := by dsimp only [R₀]; linarith
  set M₀ : ℝ := stairFieldABound α R₀
  set L₀ : ℝ := stairFieldALip α R₀
  have hαe_nn : 0 ≤ alphaEnv α := by linarith [alphaEnv_ge_one α]
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀, stairFieldABound]; positivity
  have hL₀_nn : 0 ≤ L₀ := by dsimp only [L₀, stairFieldALip]; positivity
  -- Continuity of `staircaseLoss α` gives `δ > 0` on `closedBall 0 R₀`
  have hcont_L : ContinuousOn (staircaseLoss α) (closedBall (0 : Fin K → ℝ) R₀) := by
    refine Continuous.continuousOn ?_
    unfold staircaseLoss
    refine continuous_const.mul (continuous_finset_sum _ fun m _ => ?_)
    refine (Continuous.sub ?_ continuous_const).pow 2
    unfold prefixProdW
    refine continuous_finset_prod _ fun j _ => ?_
    by_cases hjm : j.val ≤ m.val
    · simp only [hjm, ↓reduceIte]; exact continuous_apply j
    · simp only [hjm, ↓reduceIte]; exact continuous_const
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Fin K → ℝ) R₀).uniformContinuousOn_of_continuous hcont_L)
    (ε₀ / 2) (half_pos hε₀_pos)
  set Rsub : ℝ := Bsub + max 1 (maxTargetW α)
  have hRsub1 : 1 ≤ Rsub := by
    dsimp only [Rsub, Bsub]
    linarith [le_max_left (1 : ℝ) (3 * maxTargetW α), le_max_left (1 : ℝ) (maxTargetW α)]
  have hμ_pos : 0 < μ := by
    dsimp only [μ, c, Bsub]
    have := minAlpha_pos hα; have := le_max_left (1 : ℝ) (3 * maxTargetW α); positivity
  set Csh : ℝ := (Real.exp (L₀ * (T₁ + 1)) - 1) * M₀ + 1
  have hCsh_pos : 0 < Csh := by
    have : 0 ≤ Real.exp (L₀ * (T₁ + 1)) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    dsimp only [Csh]; linarith [mul_nonneg this hM₀_nn]
  set η₀ : ℝ := min (min 1 (min (1 / Csh) (δ / (2 * Csh))))
    (min (1 / ((K : ℝ) * R₀ ^ (2 * (K - 1)) + 1))
      (min (max 1 (maxTargetW α) / (stairFieldABound α Rsub + 1))
        (min (1 / ((K : ℝ) * stairFieldALip α Rsub + 1)) (1 / μ))))
  have hη₀_pos : 0 < η₀ := by
    have h1 : 0 < stairFieldABound α Rsub + 1 := by
      unfold stairFieldABound; positivity
    have h2 : 0 < (K : ℝ) * stairFieldALip α Rsub + 1 := by
      unfold stairFieldALip; positivity
    exact lt_min
      (lt_min one_pos (lt_min (div_pos one_pos hCsh_pos) (div_pos hδ_pos (by positivity))))
      (lt_min (div_pos one_pos (by positivity))
        (lt_min (div_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) h1)
          (lt_min (div_pos one_pos h2) (div_pos one_pos hμ_pos))))
  refine ⟨η₀, hη₀_pos, fun η hη_pos hη_le => ?_⟩
  have hη1 : η ≤ 1 := hη_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_sh1 : η ≤ 1 / Csh := hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_δ : η ≤ δ / (2 * Csh) := hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη_nn : η ≤ 1 / ((K : ℝ) * R₀ ^ (2 * (K - 1)) + 1) := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_step : η ≤ max 1 (maxTargetW α) / (stairFieldABound α Rsub + 1) :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_lip : η ≤ 1 / ((K : ℝ) * stairFieldALip α Rsub + 1) :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_μ : η ≤ 1 / μ :=
    hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hgf_B₀ : ∀ t ≥ 0, wGF t ∈ closedBall (0 : Fin K → ℝ) B₀ := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgf_bd t ht i).1]
      exact (hgf_bd t ht i).2.trans (le_max_right _ _)
  have hsmall : (Real.exp (L₀ * (T₁ + 1)) - 1) * M₀ * η ≤ 1 := by
    have h1 : (Real.exp (L₀ * (T₁ + 1)) - 1) * M₀ ≤ Csh := by dsimp only [Csh]; linarith
    calc (Real.exp (L₀ * (T₁ + 1)) - 1) * M₀ * η ≤ Csh * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
      _ ≤ Csh * (1 / Csh) := mul_le_mul_of_nonneg_left hη_sh1 hCsh_pos.le
      _ = 1 := by field_simp [hCsh_pos.ne']
  have hshadow := staircase_euler_shadowing hB₀1 hT₁_nn hη_pos hη1 hgfd hgf_B₀ hsmall
  set N₁ := Nat.ceil (T₁ / η)
  set wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
  have hwn_eq : ∀ n : ℕ, (stairGDStep α η)^[n] (wGF 0) = wn n := fun n => by rw [hgf0]
  -- Nonnegativity for `n ≤ N₁`
  have hnn_pre : ∀ n ≤ N₁, ∀ i : Fin K, 0 ≤ wn n i := fun n hn => by
    induction n with
    | zero => exact hw₀
    | succ k ih =>
      have hk_ball := (hshadow k (by omega)).1
      rw [hwn_eq k] at hk_ball
      have hk_nn := ih (by omega)
      have hk_le : ∀ j : Fin K, wn k j ≤ R₀ := fun j => by
        have := le_trans (norm_le_pi_norm (wn k) j) (mem_closedBall_zero_iff.mp hk_ball)
        rw [Real.norm_eq_abs, abs_of_nonneg (hk_nn j)] at this; exact this
      have hη_c : η * ((K : ℝ) * R₀ ^ (2 * (K - 1))) ≤ 1 := by
        calc η * ((K : ℝ) * R₀ ^ (2 * (K - 1)))
            ≤ η * ((K : ℝ) * R₀ ^ (2 * (K - 1)) + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
          _ ≤ (1 / ((K : ℝ) * R₀ ^ (2 * (K - 1)) + 1)) * ((K : ℝ) * R₀ ^ (2 * (K - 1)) + 1) :=
              mul_le_mul_of_nonneg_right hη_nn (by positivity)
          _ = 1 := by field_simp
      dsimp only [wn]; rw [Function.iterate_succ_apply']
      exact stairGDStep_nonneg_of_step_le (fun i => (hα i).le) hR₀1 hk_nn hk_le hη_pos.le hη_c
  -- `wn N₁` enters `{L ≤ ε₀}`
  have hN1_L : staircaseLoss α (wn N₁) ≤ ε₀ := by
    obtain ⟨hball_N1, herr_N1⟩ := hshadow N₁ le_rfl
    rw [hwn_eq N₁] at hball_N1 herr_N1
    have hN1η_ge : T₁ ≤ (N₁ : ℝ) * η := by
      have := Nat.le_ceil (T₁ / η)
      exact (div_le_iff₀ hη_pos).mp this
    have hN1η_le : (N₁ : ℝ) * η ≤ T₁ + 1 := by
      have h1 := (Nat.ceil_lt_add_one (div_nonneg hT₁_nn hη_pos.le)).le
      have h2 := mul_le_mul_of_nonneg_right h1 hη_pos.le
      rw [add_mul, div_mul_cancel₀ T₁ hη_pos.ne', one_mul] at h2; linarith
    have hdist_lt : dist (wn N₁) (wGF ((N₁ : ℝ) * η)) < δ := by
      rw [dist_eq_norm]
      have he_le : Real.exp (L₀ * ((N₁ : ℝ) * η)) ≤ Real.exp (L₀ * (T₁ + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN1η_le hL₀_nn)
      have h1 : ‖wn N₁ - wGF ((N₁ : ℝ) * η)‖ ≤ Csh * η :=
        herr_N1.trans (mul_le_mul_of_nonneg_right
          (by have := mul_le_mul_of_nonneg_right (sub_le_sub_right he_le 1) hM₀_nn
              dsimp only [Csh]; linarith) hη_pos.le)
      have h2 : Csh * η ≤ δ / 2 := by
        calc Csh * η ≤ Csh * (δ / (2 * Csh)) := mul_le_mul_of_nonneg_left hη_δ hCsh_pos.le
          _ = δ / 2 := by field_simp [hCsh_pos.ne']
      linarith
    have hgf_R0 : wGF ((N₁ : ℝ) * η) ∈ closedBall (0 : Fin K → ℝ) R₀ := by
      rw [mem_closedBall_zero_iff]
      exact (mem_closedBall_zero_iff.mp (hgf_B₀ _ (by positivity))).trans (by dsimp only [R₀]; linarith)
    have hLdiff := hδ_unif (wn N₁) hball_N1 (wGF ((N₁ : ℝ) * η)) hgf_R0 hdist_lt
    rw [Real.dist_eq] at hLdiff
    have hgf_le : staircaseLoss α (wGF ((N₁ : ℝ) * η)) ≤ ε₀ / 2 :=
      (staircaseLoss_antitone_of_gf hgfd hT₁_nn hN1η_ge).trans hT₁_le
    linarith [(abs_lt.mp hLdiff).2]
  -- Late-time geometric convergence from `wn N₁`
  have hsub_step : η * stairFieldABound α Rsub ≤ max 1 (maxTargetW α) := by
    have h1 : 0 < stairFieldABound α Rsub + 1 := by
      unfold stairFieldABound; positivity
    calc η * stairFieldABound α Rsub ≤ η * (stairFieldABound α Rsub + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      _ ≤ (max 1 (maxTargetW α) / (stairFieldABound α Rsub + 1)) * (stairFieldABound α Rsub + 1) :=
          mul_le_mul_of_nonneg_right hη_step h1.le
      _ = max 1 (maxTargetW α) := by field_simp [h1.ne']
  have hsub_lip : η * (K : ℝ) * stairFieldALip α Rsub ≤ 1 := by
    have h1 : 0 < (K : ℝ) * stairFieldALip α Rsub + 1 := by
      unfold stairFieldALip; positivity
    calc η * (K : ℝ) * stairFieldALip α Rsub = η * ((K : ℝ) * stairFieldALip α Rsub) := by ring
      _ ≤ η * ((K : ℝ) * stairFieldALip α Rsub + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      _ ≤ (1 / ((K : ℝ) * stairFieldALip α Rsub + 1)) * ((K : ℝ) * stairFieldALip α Rsub + 1) :=
          mul_le_mul_of_nonneg_right hη_lip h1.le
      _ = 1 := by field_simp [h1.ne']
  have hsub_μ : η * μ < 2 := by
    have : η * μ ≤ 1 := (mul_le_mul_of_nonneg_right hη_μ hμ_pos.le).trans_eq (by field_simp [hμ_pos.ne'])
    linarith
  obtain ⟨hboxes, hgeom, hL_tail, hw_tail⟩ :=
    staircase_sublevel_gd_geometric hα hN1_L hη_pos hsub_step hsub_lip hsub_μ
  have hshift : ∀ n ≥ N₁, wn n = (stairGDStep α η)^[n - N₁] (wn N₁) := fun n hn => by
    dsimp only [wn]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]
  refine ⟨fun n => ?_, ⟨N₁, ?_, ?_⟩, ?_, fun i => ?_⟩
  · by_cases hn : n ≤ N₁
    · exact hnn_pre n hn
    · rw [hshift n (by omega)]
      exact fun i => le_trans (div_pos (targetW_pos hα i) (by norm_num)).le (hboxes (n - N₁) i).1
  · intro n hn i; rw [hshift n hn]; exact hboxes (n - N₁) i
  · intro n hn; rw [hshift n hn]; exact hgeom (n - N₁)
  · exact (tendsto_add_atTop_iff_nat N₁).mp (by
      refine hL_tail.congr fun k => ?_
      dsimp only [wn]; rw [← Function.iterate_add_apply])
  · exact (tendsto_add_atTop_iff_nat N₁).mp (by
      refine (hw_tail i).congr fun k => ?_
      dsimp only [wn]; rw [← Function.iterate_add_apply])

/-- **`K`-Independent `1 - η / 144` Discrete GD Corollary (`α ≡ 1, w₀ ≥ 0`)**. -/
theorem staircase_unit_gd_K_indep_rate {K : ℕ}
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let α : Fin K → ℝ := fun _ => 1
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin K, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ, ∀ n ≥ N₁, staircaseLoss α (wn n) ≤
        (1 - η / 144) ^ (n - N₁) * staircaseLoss α (wn N₁)) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 1)) := by
  intro α
  have hα : ∀ i : Fin K, 0 < α i := fun _ => one_pos
  have htarg : ∀ i : Fin K, targetW α i = 1 := fun i => by
    unfold targetW α; split_ifs <;> simp
  have hmin : minAlpha α = 1 := by
    unfold minAlpha; split_ifs with h
    · exact le_antisymm (Finset.inf'_le α (Finset.mem_univ ⟨0, h⟩)) ((Finset.le_inf'_iff _ _).mpr fun _ _ => le_rfl)
    · rfl
  have hmax : maxTargetW α = 1 := by
    unfold maxTargetW; split_ifs with h
    · exact le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ => (htarg i).le)
        (by rw [← htarg ⟨0, h⟩]; exact Finset.le_sup' (targetW α) (Finset.mem_univ _))
    · rfl
  have hμ_eq : (minAlpha α / 2) ^ 2 / (2 * max 1 (3 * maxTargetW α) ^ 2) / 2 = 1 / 144 := by
    rw [hmin, hmax]; norm_num
  obtain ⟨η₀, hη₀_pos, hconv⟩ := staircase_all_K_arb_alpha_gd_global_conv hα hw₀
  refine ⟨η₀, hη₀_pos, fun η hη_pos hη_le => ?_⟩
  obtain ⟨hnn, ⟨N₁, _, hgeom⟩, hL, hw⟩ := hconv η hη_pos hη_le
  refine ⟨hnn, ⟨N₁, fun n hn => ?_⟩, hL, fun i => by simpa [htarg i] using hw i⟩
  have h := hgeom n hn
  rw [show η * ((minAlpha α / 2) ^ 2 / (2 * max 1 (3 * maxTargetW α) ^ 2)) / 2 =
      η * ((minAlpha α / 2) ^ 2 / (2 * max 1 (3 * maxTargetW α) ^ 2) / 2) by ring, hμ_eq,
    show η * (1 / 144) = η / 144 by ring] at h
  exact h

/-! ### 5. Sharp Step-Size / Boundary Counterexamples & Concrete Witnesses -/

/-- **Sharp `K = 1` Step-Size Counterexample**:
On `K = 1, α = ![1], w₀ = ![0]`:
- `η = 2` traps GD in the exact period-2 cycle `0 ↔ 2` (`L = 1/2` forever).
- `η = 3` diverges geometrically (`w_n 0 = 1 - (-2)^n`, `L → +∞`). -/
theorem staircase_k1_gd_period2_and_blowup_counterexample :
    let α : Fin 1 → ℝ := fun _ => 1
    let w₀ : Fin 1 → ℝ := fun _ => 0
    (∀ n : ℕ, (stairGDStep α 2)^[n] w₀ 0 = (if Even n then 0 else 2) ∧
      staircaseLoss α ((stairGDStep α 2)^[n] w₀) = 1 / 2) ∧
    (∀ n : ℕ, (stairGDStep α 3)^[n] w₀ 0 = 1 - (-2 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ => staircaseLoss α ((stairGDStep α 3)^[n] w₀)) atTop atTop := by
  intro α w₀
  have hstep1 : ∀ (η : ℝ) (w : Fin 1 → ℝ), stairGDStep α η w 0 = w 0 + η * (1 - w 0) :=
    fun η w => by
      simp [stairGDStep, stairNegGrad, prodExcept, prefixProdW, α]
  have hloss1 : ∀ w : Fin 1 → ℝ, staircaseLoss α w = (1 / 2 : ℝ) * (w 0 - 1) ^ 2 :=
    fun w => by simp [staircaseLoss, prefixProdW, α]
  have hper : ∀ n : ℕ, (stairGDStep α 2)^[n] w₀ 0 = if Even n then 0 else 2 := fun n => by
    induction n with
    | zero => simp [w₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hstep1, ih]
      by_cases hk : Even k
      · have hne : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
        simp [hk, hne]
      · have he : Even (k + 1) := by rwa [Nat.even_add_one]
        simp [hk, he]; norm_num
  have hblow : ∀ n : ℕ, (stairGDStep α 3)^[n] w₀ 0 = 1 - (-2 : ℝ) ^ n := fun n => by
    induction n with
    | zero => simp [w₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hstep1, ih, pow_succ]; ring
  refine ⟨fun n => ⟨hper n, ?_⟩, hblow, ?_⟩
  · rw [hloss1, hper n]; split_ifs <;> norm_num
  · have hrew : (fun n : ℕ => staircaseLoss α ((stairGDStep α 3)^[n] w₀)) =
        fun n : ℕ => (1 / 2 : ℝ) * (4 : ℝ) ^ n := by
      ext n; rw [hloss1, hblow n]
      calc (1 / 2 : ℝ) * (1 - (-2 : ℝ) ^ n - 1) ^ 2
          = (1 / 2 : ℝ) * ((-2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
        _ = (1 / 2 : ℝ) * (4 : ℝ) ^ n := by norm_num
    rw [hrew]
    exact Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- **Boundary Saddle Counterexample for Discrete GD (`K = 2, w₀ = ![0, -1]`)**:
For ALL `η : ℝ`, `stairGDStep ![1, 1] η ![0, -1] = ![0, -1]` and `L = 1` forever. -/
theorem staircase_k2_neg_saddle_gd_counterexample (η : ℝ) :
    let α : Fin 2 → ℝ := fun _ => 1
    let w₀ : Fin 2 → ℝ := ![0, -1]
    (∀ n : ℕ, (stairGDStep α η)^[n] w₀ = w₀) ∧
    (∀ n : ℕ, staircaseLoss α ((stairGDStep α η)^[n] w₀) = 1) := by
  intro α w₀
  have hfix : stairGDStep α η w₀ = w₀ := by
    ext i; fin_cases i <;>
      simp [stairGDStep, stairNegGrad, prodExcept, prefixProdW, α, w₀, Fin.sum_univ_two, Fin.prod_univ_two]
  have hit : ∀ n : ℕ, (stairGDStep α η)^[n] w₀ = w₀ := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨hit, fun n => ?_⟩
  rw [hit n]
  simp [staircaseLoss, prefixProdW, α, w₀, Fin.prod_univ_two]

/-- **Concrete `D58` Witnesses**:
1. `K = 4, α ≡ 1, w₀ = 0`: unconditional discrete fixed-step GD global convergence with
   `K`-independent `1 - η / 144` late-time geometric rate.
2. `K = 5, α = ![2, 1, 3, 3/2, 1], w₀ = ![0, 4, 0, 2, 0]`: unconditional discrete GD convergence
   to the exact non-monotone target `![2, 1/2, 3, 1/2, 2/3]`.
3. `K = 1` (`η = 2` period-2, `η = 3` blowup) & `K = 2` (`w₀ = ![0, -1]`) counterexamples. -/
theorem d58_all_k_discrete_gd_witness :
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep (fun _ : Fin 4 => (1 : ℝ)) η)^[n] 0
      (∀ n : ℕ, ∀ i : Fin 4, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ, ∀ n ≥ N₁, staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn n) ≤
        (1 - η / 144) ^ (n - N₁) * staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn N₁)) ∧
      Tendsto (fun n => staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun n => wn n i) atTop (𝓝 1))) ∧
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let α : Fin 5 → ℝ := ![2, 1, 3, 3 / 2, 1]
      let w₀ : Fin 5 → ℝ := ![0, 4, 0, 2, 0]
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin 5, 0 ≤ wn n i) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin 5, Tendsto (fun n => wn n i) atTop (𝓝 ((![2, 1 / 2, 3, 1 / 2, 2 / 3] : Fin 5 → ℝ) i)))) ∧
    (∀ n : ℕ, staircaseLoss (fun _ : Fin 1 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 1 => (1 : ℝ)) 2)^[n] 0) = 1 / 2) ∧
    Tendsto (fun n : ℕ => staircaseLoss (fun _ : Fin 1 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 1 => (1 : ℝ)) 3)^[n] 0)) atTop atTop ∧
    (∀ η : ℝ, ∀ n : ℕ, staircaseLoss (fun _ : Fin 2 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 2 => (1 : ℝ)) η)^[n] ![0, -1]) = 1) := by
  have h1 := staircase_unit_gd_K_indep_rate (K := 4) (w₀ := 0) (fun _ => le_rfl)
  have hα5 : ∀ i : Fin 5, 0 < (![2, 1, 3, 3 / 2, 1] : Fin 5 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hw5 : ∀ i : Fin 5, 0 ≤ (![0, 4, 0, 2, 0] : Fin 5 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have ht5 : ∀ i : Fin 5, targetW (![2, 1, 3, 3 / 2, 1] : Fin 5 → ℝ) i =
      (![2, 1 / 2, 3, 1 / 2, 2 / 3] : Fin 5 → ℝ) i := fun i => by
    fin_cases i <;> simp [targetW]
    norm_num
  have h2_raw := staircase_all_K_arb_alpha_gd_global_conv hα5 hw5
  have h2 : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let α : Fin 5 → ℝ := ![2, 1, 3, 3 / 2, 1]
      let w₀ : Fin 5 → ℝ := ![0, 4, 0, 2, 0]
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin 5, 0 ≤ wn n i) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin 5, Tendsto (fun n => wn n i) atTop (𝓝 ((![2, 1 / 2, 3, 1 / 2, 2 / 3] : Fin 5 → ℝ) i))) := by
    obtain ⟨η₀, hη₀_pos, hc⟩ := h2_raw
    exact ⟨η₀, hη₀_pos, fun η hη0 hη1 => by
      obtain ⟨hnn, _, hL, hw⟩ := hc η hη0 hη1
      exact ⟨hnn, hL, fun i => by simpa [ht5 i] using hw i⟩⟩
  have hk1 := staircase_k1_gd_period2_and_blowup_counterexample
  exact ⟨h1, h2, fun n => (hk1.1 n).2, hk1.2.2, fun η n => (staircase_k2_neg_saddle_gd_counterexample η).2 n⟩

end TheoryLab.NNSubRiemannian.D58StaircaseDiscreteGlobal
