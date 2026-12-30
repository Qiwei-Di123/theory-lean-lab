import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# D36 (`D-5`, `D-4` | `D01 × D30 × E04`):
# End-to-End Two-Stage Dynamical Grokking Transition Under Full-Batch GD + Weight Decay

Closes the key dynamical gap noted in `FRAMEWORK.md` **`D-5`** (*"open: delayed test-accuracy
Grokking transition"*) and **`D30` (`D42`)** (which proved the static `O(p)` vs `Ω(|S|)` `L₂`
norm crossover rather than the full two-stage `t_mem ≪ t_grok` training trajectory):

1. **Concrete `2(n + 1)`-Parameter 2-Layer Homogeneous Feature-vs-Memorizer Network & Exact
   Sign-Gauge Reduction**:
   On ANY finite training set `xTr : Fin n → α` (injective, `n ≥ 1`), disjoint test input `xTe`,
   generalizing binary feature `φ : α → ℝ` (`φ x ^ 2 = 1`, instantiated concretely for modular
   addition parity on `ZMod (2 * k) × ZMod (2 * k)` and 2-bit XOR on `Fin d → Bool`), and labels
   `yTr i = s * φ (xTr i)` (`s ∈ {±1}`), defines
   `f_θ(x) = (u_g² - v_g²) φ(x) + ∑_i (u_i² - v_i²) 1_{x = xTr i}`
   with `L₂`-regularized empirical MSE loss `grokLoss`.
   - Proves all 4 exact `HasDerivAt` partial derivatives (`hasDerivAt_grokLoss_*`).
   - Proves exact sign-gauge reduction (`grokFullGD_sign_gauge_reduction`) from the full
     `2(n+1)`-parameter GD+WD trajectory initialized **label-agnostically** at
     `u_g = v_g = r₀, u_i = v_i = m₀` (zero dependence on `yTr`, `s`, or `φ`!) to the exact
     4-variable system `grokRedStep`.
2. **Zero-Weight-Decay Permanent Non-Generalization (`grok_no_wd_never_generalizes`)**:
   At `λ = 0`, proves the exact Bernoulli invariant `u_g(t) / r₀ ≤ (m(t) / m₀)^n` using
   `one_add_mul_le_pow` — yielding exponential memorization `trainLoss(t) ≤ (1/2)(1 - 4η m₀²/n)^{2t}`
   while `G(t) ≤ r₀² (1 + 1/m₀²)^n` and `testLoss(t) ≥ (1/2)(1 - r₀²(1+1/m₀²)^n)²` for **ALL `t : ℕ`**!
3. **Exact Global Invariants & Slow-Manifold Trap Under Weight Decay (`grok_wd_global_invariants`,
   `grok_phase1_fast_memorization`)**:
   For `λ > 0`, proves `0 ≤ E(t) ≤ 1`, `v_g(t) ≤ r₀ (1 - ηλ)^t`, `w(t) ≤ m₀ (1 - ηλ)^t`,
   `u_g² ≤ 1 + r₀²`, `m² ≤ 1 + m₀²`, and `m(t)/u_g(t) ≤ m₀/r₀` for ALL `t : ℕ`, plus exact
   fast memorization into the permanent near-zero-train-loss trap
   `∀ t ≥ T_mem, E(t) ≤ nλ/2 + 2ηλ` (`trainLoss(t) ≤ (1/2)(nλ/2 + 2ηλ)²`).
4. **Long Memorization Plateau (`grok_phase2_plateau`) & Delayed Generalization + Memorization
   Extinction (`grok_phase3_delayed_generalization`)**:
   - Proves `testLoss(t) ≥ (1/2)(1 - δ_te)²` across the entire plateau `[T_mem, T_plat]` with
     `T_plat = Ω((1/(η(n-1)λ)) log(1/r₀))` while `trainLoss(t) ≤ (1/2)(nλ/2 + 2ηλ)²`.
   - Proves the exact `m(t)/u_g(t)` ratio contraction after `E(t) ≥ λ/2 - 2λε` sets in, driving
     memorization `M(t) → 0` and generalization `G(t) → 1 - λ/2`, dropping BOTH `trainLoss`
     (by an additional factor of `n²`!) and `testLoss` below `(1/2)(λ/2 + (1 + 3λ)ε_M)²` for all
     `t ≥ T_grok`!
5. **Concrete Witnesses (`d36_grokking_witness`, `d36_zmod4_gauge_witness`)**:
   - At `n = 10, η = 1/20, m₀ = 4, r₀ = 10⁻¹²`:
     - `λ = 0`: `trainLoss(18) < 1/1000`, yet `∀ t : ℕ, testLoss(t) > 49/100` (never groks!);
     - `λ = 1/50`: `trainLoss(t) < 6/1000` for ALL `t ≥ 18`, `testLoss(t) > 49/100` for ALL
       `t ∈ [18, 2000]` (**`111×` plateau!**), and `∃ T_grok, ∀ t ≥ T_grok,
       M(t) ≤ 1/1000 ∧ trainLoss(t) < 1/1000 ∧ testLoss(t) < 1/1000`!
   - Full 22-parameter `ZMod 4 × ZMod 4` modular-parity instantiation (`s = -1`, label-agnostic
     init) and `xorPairFeature` on `Fin d → Bool`.
-/

noncomputable section

namespace TheoryLab.NNSubRiemannian.D36

open scoped BigOperators

set_option maxHeartbeats 800000

/-! ### 1. Full `2(n+1)`-Parameter Feature-vs-Memorizer Network & Exact Sign-Gauge Reduction -/

/-- Full parameter tuple `θ = (u_g, v_g, u, v)` for the 2-layer homogeneous
generalizing-feature + `n`-memorizer network. -/
@[ext]
structure GrokParams (n : ℕ) where
  ug : ℝ
  vg : ℝ
  u : Fin n → ℝ
  v : Fin n → ℝ

/-- Forward evaluation `f_θ(x) = (u_g² - v_g²) φ(x) + ∑_i (u_i² - v_i²) 1_{x = xTr i}`. -/
def grokNet {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (θ : GrokParams n) (x : α) : ℝ :=
  (θ.ug ^ 2 - θ.vg ^ 2) * φ x +
    ∑ i : Fin n, (θ.u i ^ 2 - θ.v i ^ 2) * (if x = xTr i then 1 else 0)

/-- Exact evaluation on any training sample `xTr i` (when `xTr` is injective). -/
lemma grokNet_eval_train {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (θ : GrokParams n) (i : Fin n) :
    grokNet φ xTr θ (xTr i) =
      (θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (θ.u i ^ 2 - θ.v i ^ 2) := by
  simp only [grokNet]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have : xTr i ≠ xTr j := fun h => hji (hinj h).symm
    simp [this]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact evaluation on any test point `xTe` disjoint from the training set. -/
lemma grokNet_eval_test {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (θ : GrokParams n) (xTe : α)
    (hdisj : ∀ i : Fin n, xTe ≠ xTr i) :
    grokNet φ xTr θ xTe = (θ.ug ^ 2 - θ.vg ^ 2) * φ xTe := by
  simp only [grokNet]
  have hsum : ∑ i : Fin n, (θ.u i ^ 2 - θ.v i ^ 2) * (if xTe = xTr i then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [hdisj i]
  rw [hsum, add_zero]

/-- Empirical MSE training loss (unregularized). -/
def grokTrainLoss {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (θ : GrokParams n) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) ^ 2

/-- `L₂`-regularized training objective `grokTrainLoss + (λ/2) ‖θ‖₂²`. -/
def grokLoss {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) : ℝ :=
  grokTrainLoss φ xTr yTr θ +
    (lam / 2) * (θ.ug ^ 2 + θ.vg ^ 2 + ∑ i : Fin n, (θ.u i ^ 2 + θ.v i ^ 2))

/-- Test squared error `(1/2)(f_θ(xTe) - yTe)²`. -/
def grokTestLoss {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (xTe : α) (yTe : ℝ) (θ : GrokParams n) : ℝ :=
  (1 / 2 : ℝ) * (grokNet φ xTr θ xTe - yTe) ^ 2

/-- Exact partial derivative of `grokLoss` with respect to `u_g`. -/
theorem hasDerivAt_grokLoss_ug {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨t, θ.vg, θ.u, θ.v⟩)
      ((2 / (n : ℝ)) * (∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i)) * θ.ug +
        lam * θ.ug) θ.ug := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => (grokNet φ xTr ⟨t, θ.vg, θ.u, θ.v⟩ (xTr i) - yTr i) ^ 2)
        (2 * (grokNet φ xTr θ (xTr i) - yTr i) * (2 * θ.ug * φ (xTr i))) θ.ug := fun i => by
    have hnet : HasDerivAt (fun t : ℝ => grokNet φ xTr ⟨t, θ.vg, θ.u, θ.v⟩ (xTr i) - yTr i)
        (2 * θ.ug * φ (xTr i)) θ.ug := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 - θ.vg ^ 2) (2 * θ.ug) θ.ug := by
        simpa using (hasDerivAt_pow 2 θ.ug).sub_const (θ.vg ^ 2)
      have h1 := hsq.mul_const (φ (xTr i))
      have h2 := h1.add_const (∑ j : Fin n, (θ.u j ^ 2 - θ.v j ^ 2) * (if xTr i = xTr j then 1 else 0))
      exact h2.sub_const (yTr i)
    have hpow := (hasDerivAt_pow 2 (grokNet φ xTr θ (xTr i) - yTr i)).comp θ.ug hnet
    simpa [mul_assoc] using hpow
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n, (grokNet φ xTr ⟨t, θ.vg, θ.u, θ.v⟩ (xTr i) - yTr i) ^ 2)
      (∑ i : Fin n, 2 * (grokNet φ xTr θ (xTr i) - yTr i) * (2 * θ.ug * φ (xTr i))) θ.ug :=
    HasDerivAt.fun_sum fun i _ => hterm i
  have htr := hsum.const_mul (1 / (2 * (n : ℝ)))
  have hreg : HasDerivAt
      (fun t : ℝ => (lam / 2) * (t ^ 2 + θ.vg ^ 2 + ∑ i : Fin n, (θ.u i ^ 2 + θ.v i ^ 2)))
      ((lam / 2) * (2 * θ.ug)) θ.ug := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * θ.ug) θ.ug := by simpa using hasDerivAt_pow 2 θ.ug
    exact ((hsq.add_const (θ.vg ^ 2)).add_const _).const_mul (lam / 2)
  refine (htr.add hreg).congr_deriv ?_
  have hrew : ∑ i : Fin n, 2 * (grokNet φ xTr θ (xTr i) - yTr i) * (2 * θ.ug * φ (xTr i)) =
      4 * θ.ug * ∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]; ring

/-- Exact partial derivative of `grokLoss` with respect to `v_g`. -/
theorem hasDerivAt_grokLoss_vg {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, t, θ.u, θ.v⟩)
      (-(2 / (n : ℝ)) * (∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i)) * θ.vg +
        lam * θ.vg) θ.vg := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => (grokNet φ xTr ⟨θ.ug, t, θ.u, θ.v⟩ (xTr i) - yTr i) ^ 2)
        (2 * (grokNet φ xTr θ (xTr i) - yTr i) * (-(2 * θ.vg) * φ (xTr i))) θ.vg := fun i => by
    have hnet : HasDerivAt (fun t : ℝ => grokNet φ xTr ⟨θ.ug, t, θ.u, θ.v⟩ (xTr i) - yTr i)
        (-(2 * θ.vg) * φ (xTr i)) θ.vg := by
      have hsq : HasDerivAt (fun t : ℝ => θ.ug ^ 2 - t ^ 2) (-(2 * θ.vg)) θ.vg := by
        simpa using (hasDerivAt_const θ.vg (θ.ug ^ 2)).sub (hasDerivAt_pow 2 θ.vg)
      have h1 := hsq.mul_const (φ (xTr i))
      have h2 := h1.add_const (∑ j : Fin n, (θ.u j ^ 2 - θ.v j ^ 2) * (if xTr i = xTr j then 1 else 0))
      exact h2.sub_const (yTr i)
    have hpow := (hasDerivAt_pow 2 (grokNet φ xTr θ (xTr i) - yTr i)).comp θ.vg hnet
    simpa [mul_assoc] using hpow
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n, (grokNet φ xTr ⟨θ.ug, t, θ.u, θ.v⟩ (xTr i) - yTr i) ^ 2)
      (∑ i : Fin n, 2 * (grokNet φ xTr θ (xTr i) - yTr i) * (-(2 * θ.vg) * φ (xTr i))) θ.vg :=
    HasDerivAt.fun_sum fun i _ => hterm i
  have htr := hsum.const_mul (1 / (2 * (n : ℝ)))
  have hreg : HasDerivAt
      (fun t : ℝ => (lam / 2) * (θ.ug ^ 2 + t ^ 2 + ∑ i : Fin n, (θ.u i ^ 2 + θ.v i ^ 2)))
      ((lam / 2) * (2 * θ.vg)) θ.vg := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * θ.vg) θ.vg := by simpa using hasDerivAt_pow 2 θ.vg
    simpa using (((hasDerivAt_const θ.vg (θ.ug ^ 2)).add hsq).add_const
      (∑ i : Fin n, (θ.u i ^ 2 + θ.v i ^ 2))).const_mul (lam / 2)
  refine (htr.add hreg).congr_deriv ?_
  have hrew : ∑ i : Fin n, 2 * (grokNet φ xTr θ (xTr i) - yTr i) * (-(2 * θ.vg) * φ (xTr i)) =
      -(4 * θ.vg) * ∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]; ring

/-- Exact partial derivative of `grokLoss` with respect to memorizing coordinate `u i`. -/
theorem hasDerivAt_grokLoss_u {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, Function.update θ.u i t, θ.v⟩)
      ((2 / (n : ℝ)) * (grokNet φ xTr θ (xTr i) - yTr i) * θ.u i + lam * θ.u i) (θ.u i) := by
  have heq : (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, Function.update θ.u i t, θ.v⟩) =
      (fun t : ℝ =>
        (1 / (2 * (n : ℝ))) *
          (((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (t ^ 2 - θ.v i ^ 2) - yTr i) ^ 2 +
            ∑ j ∈ Finset.univ.erase i, (grokNet φ xTr θ (xTr j) - yTr j) ^ 2) +
        (lam / 2) * (θ.ug ^ 2 + θ.vg ^ 2 +
          ((t ^ 2 + θ.v i ^ 2) + ∑ j ∈ Finset.univ.erase i, (θ.u j ^ 2 + θ.v j ^ 2)))) := by
    ext t
    simp only [grokLoss, grokTrainLoss]
    congr 2
    · congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [grokNet_eval_train φ xTr hinj]; simp
      · exact Finset.sum_congr rfl fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          rw [grokNet_eval_train φ xTr hinj, grokNet_eval_train φ xTr hinj]
          simp [hji]
    · congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun j hj => by
          simp [(Finset.mem_erase.mp hj).1]
  rw [heq]
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * θ.u i) (θ.u i) := by
    simpa using hasDerivAt_pow 2 (θ.u i)
  have hres : HasDerivAt
      (fun t : ℝ => (θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (t ^ 2 - θ.v i ^ 2) - yTr i)
      (2 * θ.u i) (θ.u i) := by
    simpa using (((hsq.sub_const (θ.v i ^ 2)).const_add ((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i))).sub_const (yTr i))
  have hres2 := (hasDerivAt_pow 2 ((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (θ.u i ^ 2 - θ.v i ^ 2) - yTr i)).comp
    (θ.u i) hres
  have htr := (hres2.add_const (∑ j ∈ Finset.univ.erase i, (grokNet φ xTr θ (xTr j) - yTr j) ^ 2)).const_mul
    (1 / (2 * (n : ℝ)))
  have hreg := (((hsq.add_const (θ.v i ^ 2)).add_const
    (∑ j ∈ Finset.univ.erase i, (θ.u j ^ 2 + θ.v j ^ 2))).const_add
    (θ.ug ^ 2 + θ.vg ^ 2)).const_mul (lam / 2)
  refine (htr.add hreg).congr_deriv ?_
  rw [grokNet_eval_train φ xTr hinj]
  ring

/-- Exact partial derivative of `grokLoss` with respect to memorizing coordinate `v i`. -/
theorem hasDerivAt_grokLoss_v {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, θ.u, Function.update θ.v i t⟩)
      (-(2 / (n : ℝ)) * (grokNet φ xTr θ (xTr i) - yTr i) * θ.v i + lam * θ.v i) (θ.v i) := by
  have heq : (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, θ.u, Function.update θ.v i t⟩) =
      (fun t : ℝ =>
        (1 / (2 * (n : ℝ))) *
          (((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (θ.u i ^ 2 - t ^ 2) - yTr i) ^ 2 +
            ∑ j ∈ Finset.univ.erase i, (grokNet φ xTr θ (xTr j) - yTr j) ^ 2) +
        (lam / 2) * (θ.ug ^ 2 + θ.vg ^ 2 +
          ((θ.u i ^ 2 + t ^ 2) + ∑ j ∈ Finset.univ.erase i, (θ.u j ^ 2 + θ.v j ^ 2)))) := by
    ext t
    simp only [grokLoss, grokTrainLoss]
    congr 2
    · congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [grokNet_eval_train φ xTr hinj]; simp
      · exact Finset.sum_congr rfl fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          rw [grokNet_eval_train φ xTr hinj, grokNet_eval_train φ xTr hinj]
          simp [hji]
    · congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun j hj => by
          simp [(Finset.mem_erase.mp hj).1]
  rw [heq]
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * θ.v i) (θ.v i) := by
    simpa using hasDerivAt_pow 2 (θ.v i)
  have hres : HasDerivAt
      (fun t : ℝ => (θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (θ.u i ^ 2 - t ^ 2) - yTr i)
      (-(2 * θ.v i)) (θ.v i) := by
    simpa using ((((hasDerivAt_const (θ.v i) (θ.u i ^ 2)).sub hsq).const_add
      ((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i))).sub_const (yTr i))
  have hres2 := (hasDerivAt_pow 2 ((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (θ.u i ^ 2 - θ.v i ^ 2) - yTr i)).comp
    (θ.v i) hres
  have htr := (hres2.add_const (∑ j ∈ Finset.univ.erase i, (grokNet φ xTr θ (xTr j) - yTr j) ^ 2)).const_mul
    (1 / (2 * (n : ℝ)))
  have hreg := ((((hasDerivAt_const (θ.v i) (θ.u i ^ 2)).add hsq).add_const
    (∑ j ∈ Finset.univ.erase i, (θ.u j ^ 2 + θ.v j ^ 2))).const_add
    (θ.ug ^ 2 + θ.vg ^ 2)).const_mul (lam / 2)
  refine (htr.add hreg).congr_deriv ?_
  rw [grokNet_eval_train φ xTr hinj]
  ring

/-- One exact full-batch gradient descent step with weight decay `λ` on all `2(n+1)` parameters. -/
def grokFullStep {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (η lam : ℝ) (θ : GrokParams n) :
    GrokParams n :=
  let r : Fin n → ℝ := fun i => grokNet φ xTr θ (xTr i) - yTr i
  let gSum : ℝ := ∑ i : Fin n, r i * φ (xTr i)
  { ug := θ.ug - η * ((2 / (n : ℝ)) * gSum * θ.ug + lam * θ.ug)
    vg := θ.vg - η * (-(2 / (n : ℝ)) * gSum * θ.vg + lam * θ.vg)
    u  := fun i => θ.u i - η * ((2 / (n : ℝ)) * r i * θ.u i + lam * θ.u i)
    v  := fun i => θ.v i - η * (-(2 / (n : ℝ)) * r i * θ.v i + lam * θ.v i) }

/-- Exact 4-variable reduced GD+WD dynamical system `(ug, vg, m, w)`. -/
def grokRedStep (n : ℕ) (η lam : ℝ) (st : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let ug := st.1
  let vg := st.2.1
  let m := st.2.2.1
  let w := st.2.2.2
  let E := 1 - (ug ^ 2 - vg ^ 2) - (m ^ 2 - w ^ 2)
  (ug * (1 + 2 * η * E - η * lam),
   vg * (1 - 2 * η * E - η * lam),
   m * (1 + 2 * η * E / (n : ℝ) - η * lam),
   w * (1 - 2 * η * E / (n : ℝ) - η * lam))

/-- Sign-swap gauge embedding a 4-state reduced point into all `2(n+1)` parameters. -/
def signGauge {α : Type*} {n : ℕ} (φ : α → ℝ) (xTr : Fin n → α) (s : ℝ)
    (st : ℝ × ℝ × ℝ × ℝ) : GrokParams n :=
  { ug := if s = 1 then st.1 else st.2.1
    vg := if s = 1 then st.2.1 else st.1
    u  := fun i => if s * φ (xTr i) = 1 then st.2.2.1 else st.2.2.2
    v  := fun i => if s * φ (xTr i) = 1 then st.2.2.2 else st.2.2.1 }

/-- **D36 Theorem 1 (Exact Sign-Gauge Trajectory Reduction)**:
For ANY `n ≥ 1`, ANY injective training set `xTr`, ANY binary generalizing feature `φ`
(`φ x ^ 2 = 1`), ANY target sign `s ∈ {1, -1}` (`yTr i = s * φ (xTr i)`), and ANY step count
`t : ℕ`, the full `2(n+1)`-parameter GD+WD trajectory started from `signGauge` (in particular
the **100% label-agnostic** init `u_g = v_g = r₀, u_i = v_i = m₀`!) equals
`signGauge (grokRedStep^[t] st₀)`, with exact training loss `(1/2) E(t)²` and exact test loss
`(1/2)(1 - G(t))²` on every disjoint test point `xTe`! -/
theorem grokFullGD_sign_gauge_reduction {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 0 < n) (φ : α → ℝ) (hφ : ∀ x, φ x ^ 2 = 1)
    (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (xTe : α) (hdisj : ∀ i : Fin n, xTe ≠ xTr i)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (η lam : ℝ) (st₀ : ℝ × ℝ × ℝ × ℝ) :
    let yTr : Fin n → ℝ := fun i => s * φ (xTr i)
    let yTe : ℝ := s * φ xTe
    let full := fun t : ℕ => (grokFullStep φ xTr yTr η lam)^[t] (signGauge φ xTr s st₀)
    let red := fun t : ℕ => (grokRedStep n η lam)^[t] st₀
    (∀ t : ℕ, full t = signGauge φ xTr s (red t)) ∧
    (∀ t : ℕ, grokTrainLoss φ xTr yTr (full t) =
      (1 / 2 : ℝ) * (1 - ((red t).1 ^ 2 - (red t).2.1 ^ 2) -
        ((red t).2.2.1 ^ 2 - (red t).2.2.2 ^ 2)) ^ 2) ∧
    (∀ t : ℕ, grokTestLoss φ xTr xTe yTe (full t) =
      (1 / 2 : ℝ) * (1 - ((red t).1 ^ 2 - (red t).2.1 ^ 2)) ^ 2) := by
  intro yTr yTe full red
  have hφ_pm : ∀ x, φ x = 1 ∨ φ x = -1 := fun x => by
    have : (φ x - 1) * (φ x + 1) = 0 := by linarith [hφ x]
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have hm1_ne : (-1 : ℝ) ≠ 1 := by norm_num
  have hstep : ∀ st : ℝ × ℝ × ℝ × ℝ,
      grokFullStep φ xTr yTr η lam (signGauge φ xTr s st) =
        signGauge φ xTr s (grokRedStep n η lam st) := fun ⟨ug, vg, m, w⟩ => by
    set E := 1 - (ug ^ 2 - vg ^ 2) - (m ^ 2 - w ^ 2)
    have hG_eq : (signGauge φ xTr s (ug, vg, m, w)).ug ^ 2 -
        (signGauge φ xTr s (ug, vg, m, w)).vg ^ 2 = s * (ug ^ 2 - vg ^ 2) := by
      rcases hs with rfl | rfl <;> simp [signGauge, hm1_ne]
    have hM_eq : ∀ i : Fin n,
        (signGauge φ xTr s (ug, vg, m, w)).u i ^ 2 -
        (signGauge φ xTr s (ug, vg, m, w)).v i ^ 2 = yTr i * (m ^ 2 - w ^ 2) := fun i => by
      rcases hs with rfl | rfl <;> rcases hφ_pm (xTr i) with h | h <;>
        simp [signGauge, yTr, h, hm1_ne]
    have hres : ∀ i : Fin n,
        grokNet φ xTr (signGauge φ xTr s (ug, vg, m, w)) (xTr i) - yTr i =
          -(yTr i * E) := fun i => by
      rw [grokNet_eval_train φ xTr hinj, hG_eq, hM_eq i]
      simp only [yTr, E]; ring
    have hgSum : ∑ i : Fin n,
        (grokNet φ xTr (signGauge φ xTr s (ug, vg, m, w)) (xTr i) - yTr i) * φ (xTr i) =
        -((n : ℝ) * (s * E)) := by
      calc ∑ i : Fin n,
            (grokNet φ xTr (signGauge φ xTr s (ug, vg, m, w)) (xTr i) - yTr i) * φ (xTr i)
          = ∑ i : Fin n, -(s * E * φ (xTr i) ^ 2) :=
              Finset.sum_congr rfl fun i _ => by rw [hres i]; simp only [yTr]; ring
        _ = ∑ _i : Fin n, -(s * E) :=
              Finset.sum_congr rfl fun i _ => by rw [hφ (xTr i), mul_one]
        _ = -((n : ℝ) * (s * E)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hcoef_g : (2 / (n : ℝ)) * (-((n : ℝ) * (s * E))) = -(2 * s * E) := by
      field_simp [hn_ne]
    rcases hs with rfl | rfl
    · ext
      · simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hgSum, hcoef_g]; simp only [signGauge, ↓reduceIte]; ring
      · simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hgSum]
        have hc2 : -(2 / (n : ℝ)) * (-((n : ℝ) * ((1 : ℝ) * E))) = 2 * E := by field_simp [hn_ne]
        rw [show -(2 / (n : ℝ)) * -((n : ℝ) * (1 * E)) *
              (signGauge φ xTr 1 (ug, vg, m, w)).vg =
              (2 * E) * (signGauge φ xTr 1 (ug, vg, m, w)).vg by
            rw [← hc2]]
        simp only [signGauge, ↓reduceIte]; ring
      · rename_i i
        simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hres i]
        rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
      · rename_i i
        simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hres i]
        rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
    · ext
      · simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hgSum, hcoef_g]; simp only [signGauge, hm1_ne, ↓reduceIte]; ring
      · simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hgSum]
        have hc2 : -(2 / (n : ℝ)) * (-((n : ℝ) * ((-1 : ℝ) * E))) = -(2 * E) := by field_simp [hn_ne]
        rw [show -(2 / (n : ℝ)) * -((n : ℝ) * (-1 * E)) *
              (signGauge φ xTr (-1) (ug, vg, m, w)).vg =
              (-(2 * E)) * (signGauge φ xTr (-1) (ug, vg, m, w)).vg by
            rw [← hc2]]
        simp only [signGauge, hm1_ne, ↓reduceIte]; ring
      · rename_i i
        simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hres i]
        rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
      · rename_i i
        simp only [grokFullStep, grokRedStep]; dsimp only
        rw [hres i]
        rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
  have htraj : ∀ t : ℕ, full t = signGauge φ xTr s (red t) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
        simp only [full, red, Function.iterate_succ_apply', ih, hstep]
  refine ⟨htraj, ?_, ?_⟩
  · intro t
    rw [htraj t]
    set st := red t
    set E := 1 - (st.1 ^ 2 - st.2.1 ^ 2) - (st.2.2.1 ^ 2 - st.2.2.2 ^ 2)
    have hG_eq : (signGauge φ xTr s st).ug ^ 2 - (signGauge φ xTr s st).vg ^ 2 =
        s * (st.1 ^ 2 - st.2.1 ^ 2) := by
      rcases hs with rfl | rfl <;> simp [signGauge, hm1_ne]
    have hM_eq : ∀ i : Fin n,
        (signGauge φ xTr s st).u i ^ 2 - (signGauge φ xTr s st).v i ^ 2 =
          yTr i * (st.2.2.1 ^ 2 - st.2.2.2 ^ 2) := fun i => by
      rcases hs with rfl | rfl <;> rcases hφ_pm (xTr i) with h | h <;>
        simp [signGauge, yTr, h, hm1_ne]
    have hsq : ∀ i : Fin n, (grokNet φ xTr (signGauge φ xTr s st) (xTr i) - yTr i) ^ 2 = E ^ 2 :=
      fun i => by
        rw [grokNet_eval_train φ xTr hinj, hG_eq, hM_eq i]
        have hy2 : yTr i ^ 2 = 1 := by
          simp only [yTr, mul_pow, hφ (xTr i), mul_one]
          rcases hs with rfl | rfl <;> norm_num
        calc (s * (st.1 ^ 2 - st.2.1 ^ 2) * φ (xTr i) +
                yTr i * (st.2.2.1 ^ 2 - st.2.2.2 ^ 2) - yTr i) ^ 2
            = (-(yTr i * E)) ^ 2 := by congr 1; simp only [yTr, E]; ring
          _ = yTr i ^ 2 * E ^ 2 := by ring
          _ = E ^ 2 := by rw [hy2, one_mul]
    simp only [grokTrainLoss]
    rw [Finset.sum_congr rfl fun i _ => hsq i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  · intro t
    rw [htraj t]
    set st := red t
    have hG_eq : (signGauge φ xTr s st).ug ^ 2 - (signGauge φ xTr s st).vg ^ 2 =
        s * (st.1 ^ 2 - st.2.1 ^ 2) := by
      rcases hs with rfl | rfl <;> simp [signGauge, hm1_ne]
    simp only [grokTestLoss]
    rw [grokNet_eval_test φ xTr _ xTe hdisj, hG_eq]
    have hy2 : yTe ^ 2 = 1 := by
      simp only [yTe, mul_pow, hφ xTe, mul_one]
      rcases hs with rfl | rfl <;> norm_num
    congr 1
    calc (s * (st.1 ^ 2 - st.2.1 ^ 2) * φ xTe - yTe) ^ 2
        = (-(yTe * (1 - (st.1 ^ 2 - st.2.1 ^ 2)))) ^ 2 := by congr 1; simp only [yTe]; ring
      _ = yTe ^ 2 * (1 - (st.1 ^ 2 - st.2.1 ^ 2)) ^ 2 := by ring
      _ = (1 - (st.1 ^ 2 - st.2.1 ^ 2)) ^ 2 := by rw [hy2, one_mul]

/-! ### 2. Exact Reduced-System Algebraic Step Identities -/

lemma grokRed_G_step (n : ℕ) (η lam : ℝ) (st : ℝ × ℝ × ℝ × ℝ) :
    let E := 1 - (st.1 ^ 2 - st.2.1 ^ 2) - (st.2.2.1 ^ 2 - st.2.2.2 ^ 2)
    let a := 2 * η * E
    let c := η * lam
    (grokRedStep n η lam st).1 ^ 2 - (grokRedStep n η lam st).2.1 ^ 2 =
      (1 - c + a) ^ 2 * (st.1 ^ 2 - st.2.1 ^ 2) + 4 * a * (1 - c) * st.2.1 ^ 2 := by
  simp only [grokRedStep]; ring

lemma grokRed_M_step (n : ℕ) (η lam : ℝ) (st : ℝ × ℝ × ℝ × ℝ) :
    let E := 1 - (st.1 ^ 2 - st.2.1 ^ 2) - (st.2.2.1 ^ 2 - st.2.2.2 ^ 2)
    let b := 2 * η * E / (n : ℝ)
    let c := η * lam
    (grokRedStep n η lam st).2.2.1 ^ 2 - (grokRedStep n η lam st).2.2.2 ^ 2 =
      (1 - c + b) ^ 2 * (st.2.2.1 ^ 2 - st.2.2.2 ^ 2) + 4 * b * (1 - c) * st.2.2.2 ^ 2 := by
  simp only [grokRedStep]; ring

/-! ### 3. Pure-Scalar Single-Step Helpers & Zero-Weight-Decay Non-Generalization (`λ = 0`) -/

private lemma scalar_E_nonneg_step {n : ℕ} (hn : 1 ≤ n)
    {η lam r₀ m₀ G M vg w : ℝ}
    (hη : 0 < η) (hlam : 0 ≤ lam) (hr₀ : 0 ≤ r₀) (hm₀ : 0 ≤ m₀)
    (h2η : 2 * η ≤ 1 / 3) (hcle : η * lam ≤ 1 / 12)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    (hvg0 : 0 ≤ vg) (hvg_r : vg ≤ r₀) (hw0 : 0 ≤ w) (hw_m : w ≤ m₀)
    (hG0 : 0 ≤ G) (hM0 : 0 ≤ M) (hE0 : 0 ≤ 1 - G - M) :
    let E := 1 - G - M
    let a := 2 * η * E
    let b := a / (n : ℝ)
    let c := η * lam
    let G' := (1 - c + a) ^ 2 * G + 4 * a * (1 - c) * vg ^ 2
    let M' := (1 - c + b) ^ 2 * M + 4 * b * (1 - c) * w ^ 2
    0 ≤ G' ∧ 0 ≤ M' ∧ 0 ≤ 1 - G' - M' ∧ 1 - G' - M' ≤ 1 := by
  intro E a b c G' M'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG1 : G ≤ 1 := by linarith only [hM0, hE0]
  have hM1 : M ≤ 1 := by linarith only [hG0, hE0]
  have hE1 : E ≤ 1 := by dsimp only [E]; linarith only [hG0, hM0]
  have ha0 : 0 ≤ a := mul_nonneg (by linarith only [hη]) hE0
  have ha_le : a ≤ 1 / 3 := by
    calc a = 2 * η * E := rfl
      _ ≤ (1 / 3) * 1 := mul_le_mul h2η hE1 hE0 (by norm_num)
      _ = 1 / 3 := mul_one _
  have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
  have hb_le : b ≤ 1 / 3 := le_trans (div_le_self ha0 (by exact_mod_cast hn)) ha_le
  have hc0 : 0 ≤ c := mul_nonneg hη.le hlam
  have h1mc : 0 ≤ 1 - c := by linarith only [hcle]
  have hG'0 : 0 ≤ G' :=
    add_nonneg (mul_nonneg (sq_nonneg _) hG0) (mul_nonneg (mul_nonneg (by linarith only [ha0]) h1mc) (sq_nonneg _))
  have hM'0 : 0 ≤ M' :=
    add_nonneg (mul_nonneg (sq_nonneg _) hM0) (mul_nonneg (mul_nonneg (by linarith only [hb0]) h1mc) (sq_nonneg _))
  have hquad_inc : ∀ x u u0 : ℝ, 0 ≤ x → x ≤ 1 / 3 → 0 ≤ u → u ≤ 1 →
      ((1 - c + x) ^ 2 - 1) * u + 4 * x * (1 - c) * u0 ^ 2 ≤ x * (3 + 4 * u0 ^ 2) :=
    fun x u u0 hx0 hx1 hu0 hu1 => by
      have hfac : (1 - c + x) ^ 2 - 1 = (x - c) * (2 - c + x) := by ring
      have h1 : (1 - c + x) ^ 2 - 1 ≤ 3 * x := by
        rw [hfac]
        by_cases hxc : x ≤ c
        · have : (x - c) * (2 - c + x) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith only [hxc]) (by linarith only [hcle, hx0])
          linarith only [this, hx0]
        · have hpos : 0 ≤ x - c := by linarith only [hxc]
          have h2 : 2 - c + x ≤ 3 := by linarith only [hc0, hx1]
          calc (x - c) * (2 - c + x) ≤ (x - c) * 3 := mul_le_mul_of_nonneg_left h2 hpos
            _ ≤ x * 3 := by linarith only [hc0]
            _ = 3 * x := mul_comm _ _
      have hterm1 : ((1 - c + x) ^ 2 - 1) * u ≤ 3 * x :=
        le_trans (mul_le_mul_of_nonneg_right h1 hu0) (mul_le_of_le_one_right (by linarith only [hx0]) hu1)
      have hterm2 : 4 * x * (1 - c) * u0 ^ 2 ≤ 4 * x * u0 ^ 2 := by
        have : 1 - c ≤ 1 := by linarith only [hc0]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by linarith only [hx0]) this) (sq_nonneg _)
      linarith only [hterm1, hterm2]
  have hvg2 : vg ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hvg0 hvg_r 2
  have hw2 : w ^ 2 ≤ m₀ ^ 2 := pow_le_pow_left₀ hw0 hw_m 2
  have hGi : G' - G ≤ a * (3 + 4 * r₀ ^ 2) := by
    have h1 := hquad_inc a G vg ha0 ha_le hG0 hG1
    have h2 : a * (3 + 4 * vg ^ 2) ≤ a * (3 + 4 * r₀ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hvg2]) ha0
    have heq : G' - G = ((1 - c + a) ^ 2 - 1) * G + 4 * a * (1 - c) * vg ^ 2 := by
      dsimp only [G']; ring
    linarith only [heq, h1, h2]
  have hMi : M' - M ≤ b * (3 + 4 * m₀ ^ 2) := by
    have h1 := hquad_inc b M w hb0 hb_le hM0 hM1
    have h2 : b * (3 + 4 * w ^ 2) ≤ b * (3 + 4 * m₀ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw2]) hb0
    have heq : M' - M = ((1 - c + b) ^ 2 - 1) * M + 4 * b * (1 - c) * w ^ 2 := by
      dsimp only [M']; ring
    linarith only [heq, h1, h2]
  have hsum : (G' - G) + (M' - M) ≤ E := by
    calc (G' - G) + (M' - M)
        ≤ a * (3 + 4 * r₀ ^ 2) + b * (3 + 4 * m₀ ^ 2) := add_le_add hGi hMi
      _ = E * (2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ))) := by
            dsimp only [a, b]; ring
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left hstep hE0
      _ = E := mul_one _
  have hE'0 : 0 ≤ 1 - G' - M' := by dsimp only [E] at hsum; linarith only [hsum]
  exact ⟨hG'0, hM'0, hE'0, by linarith only [hG'0, hM'0]⟩

/-- **D36 Theorem 2 (No Weight Decay ⇒ Fast Memorization, Permanent Non-Generalization)**:
At `λ = 0`, exact Bernoulli inequality `1 + a ≤ (1 + a/n)^n` forces
`u_g(t) / r₀ ≤ (m(t) / m₀)^n ≤ (1 + 1/m₀²)^{n/2}` for **ALL `t : ℕ`**!
Consequently `trainLoss(t) → 0` geometrically at rate `(1 - 4η m₀²/n)^{2t}`, while
`G(t) ≤ r₀² (1 + 1/m₀²)^n` and `testLoss(t) ≥ (1/2)(1 - r₀²(1 + 1/m₀²)^n)²` FOREVER! -/
theorem grok_no_wd_never_generalizes {n : ℕ} (hn : 1 ≤ n)
    {η r₀ m₀ : ℝ} (hη : 0 < η) (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    (hsmall : r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n ≤ 1) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η 0)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    (∀ t : ℕ, 0 ≤ E t ∧ E t ≤ 1) ∧
    (∀ t : ℕ, E t ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ t) ∧
    (∀ t : ℕ, (traj t).1 ≤ r₀ * ((traj t).2.2.1 / m₀) ^ n) ∧
    (∀ t : ℕ, G t ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n) ∧
    (∀ t : ℕ, (1 / 2 : ℝ) * (1 - r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n) ^ 2 ≤
      (1 / 2 : ℝ) * (1 - G t) ^ 2) := by
  intro traj G M E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2η_le : 2 * η ≤ 1 / 3 := by
    have hnn : 0 ≤ 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by positivity
    nlinarith only [hη, hstep, hnn]
  have hinv : ∀ t : ℕ,
      0 ≤ (traj t).2.1 ∧ (traj t).2.1 ≤ (traj t).1 ∧ (traj t).2.1 ≤ r₀ ∧
      0 ≤ (traj t).2.2.2 ∧ m₀ ≤ (traj t).2.2.1 ∧ (traj t).2.2.2 ≤ (traj t).2.2.1 ∧
      (traj t).2.2.2 ≤ m₀ ∧
      0 ≤ G t ∧ 0 ≤ M t ∧ 0 ≤ E t ∧ E t ≤ 1 ∧
      (traj t).1 ≤ r₀ * ((traj t).2.2.1 / m₀) ^ n := by
    intro t
    induction t with
    | zero =>
        simp only [traj, G, M, E, Function.iterate_zero, id_eq, sub_self, sub_zero]
        refine ⟨hr₀.le, le_rfl, le_rfl, hm₀.le, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          by norm_num, le_rfl, ?_⟩
        rw [div_self hm₀.ne', one_pow, mul_one]
    | succ t ih =>
        rcases ih with ⟨hvg0, hvg_ug, hvg_r, hw0, hm_lo, hw_m, hw_m0, hG0, hM0, hE0, hE1, hbern⟩
        have hstep_eq : traj (t + 1) = grokRedStep n η 0 (traj t) :=
          Function.iterate_succ_apply' _ _ _
        have hs := scalar_E_nonneg_step hn hη le_rfl hr₀.le hm₀.le h2η_le (by norm_num) hstep
          hvg0 hvg_r hw0 hw_m0 hG0 hM0 hE0
        have hG_next : G (t + 1) = (1 + 2 * η * E t) ^ 2 * G t + 4 * (2 * η * E t) * (traj t).2.1 ^ 2 := by
          have := grokRed_G_step n η 0 (traj t)
          dsimp only [G, M, E] at this ⊢
          rw [hstep_eq]; simp only [mul_zero, sub_zero, mul_one] at this; exact this
        have hM_next : M (t + 1) = (1 + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
            4 * (2 * η * E t / (n : ℝ)) * (traj t).2.2.2 ^ 2 := by
          have := grokRed_M_step n η 0 (traj t)
          dsimp only [G, M, E] at this ⊢
          rw [hstep_eq]; simp only [mul_zero, sub_zero, mul_one] at this; exact this
        have hE_next : E (t + 1) = 1 - G (t + 1) - M (t + 1) := rfl
        have hsc_G : (1 - η * 0 + 2 * η * E t) ^ 2 * G t +
            4 * (2 * η * E t) * (1 - η * 0) * (traj t).2.1 ^ 2 = G (t + 1) := by
          rw [hG_next]; ring
        have hsc_M : (1 - η * 0 + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
            4 * (2 * η * E t / (n : ℝ)) * (1 - η * 0) * (traj t).2.2.2 ^ 2 = M (t + 1) := by
          rw [hM_next]; ring
        have hG0' : 0 ≤ G (t + 1) := by rw [← hsc_G]; exact hs.1
        have hM0' : 0 ≤ M (t + 1) := by rw [← hsc_M]; exact hs.2.1
        have hE0' : 0 ≤ E (t + 1) := by rw [hE_next, ← hsc_G, ← hsc_M]; exact hs.2.2.1
        have hE1' : E (t + 1) ≤ 1 := by rw [hE_next, ← hsc_G, ← hsc_M]; exact hs.2.2.2
        have ha0 : 0 ≤ 2 * η * E t := mul_nonneg (by linarith only [hη]) hE0
        have ha1 : 2 * η * E t ≤ 1 := by
          have := mul_le_mul h2η_le hE1 hE0 (by norm_num); linarith only [this]
        have hb0 : 0 ≤ 2 * η * E t / (n : ℝ) := div_nonneg ha0 hn_pos.le
        have hb1 : 2 * η * E t / (n : ℝ) ≤ 1 :=
          le_trans (div_le_self ha0 (by exact_mod_cast hn)) ha1
        have hug_eq : (traj (t + 1)).1 = (traj t).1 * (1 + 2 * η * E t) := by
          rw [hstep_eq]; simp only [grokRedStep, mul_zero, sub_zero]; rfl
        have hvg_eq : (traj (t + 1)).2.1 = (traj t).2.1 * (1 - 2 * η * E t) := by
          rw [hstep_eq]; simp only [grokRedStep, mul_zero, sub_zero]; rfl
        have hm_eq : (traj (t + 1)).2.2.1 = (traj t).2.2.1 * (1 + 2 * η * E t / (n : ℝ)) := by
          rw [hstep_eq]; simp only [grokRedStep, mul_zero, sub_zero]; rfl
        have hw_eq : (traj (t + 1)).2.2.2 = (traj t).2.2.2 * (1 - 2 * η * E t / (n : ℝ)) := by
          rw [hstep_eq]; simp only [grokRedStep, mul_zero, sub_zero]; rfl
        have hvg0' : 0 ≤ (traj (t + 1)).2.1 := by
          rw [hvg_eq]; exact mul_nonneg hvg0 (by linarith only [ha1])
        have hvg_ug' : (traj (t + 1)).2.1 ≤ (traj (t + 1)).1 := by
          rw [hvg_eq, hug_eq]
          exact mul_le_mul hvg_ug (by linarith only [ha0]) (by linarith only [ha1]) (le_trans hvg0 hvg_ug)
        have hvg_r' : (traj (t + 1)).2.1 ≤ r₀ := by
          rw [hvg_eq]
          exact le_trans (mul_le_of_le_one_right hvg0 (by linarith only [ha0])) hvg_r
        have hw0' : 0 ≤ (traj (t + 1)).2.2.2 := by
          rw [hw_eq]; exact mul_nonneg hw0 (by linarith only [hb1])
        have hm_lo' : m₀ ≤ (traj (t + 1)).2.2.1 := by
          rw [hm_eq]
          exact le_trans hm_lo (le_mul_of_one_le_right (le_trans hm₀.le hm_lo) (by linarith only [hb0]))
        have hw_m' : (traj (t + 1)).2.2.2 ≤ (traj (t + 1)).2.2.1 := by
          rw [hw_eq, hm_eq]
          exact mul_le_mul hw_m (by linarith only [hb0]) (by linarith only [hb1]) (le_trans hm₀.le hm_lo)
        have hw_m0' : (traj (t + 1)).2.2.2 ≤ m₀ := by
          rw [hw_eq]
          exact le_trans (mul_le_of_le_one_right hw0 (by linarith only [hb0])) hw_m0
        have hbern' : (traj (t + 1)).1 ≤ r₀ * ((traj (t + 1)).2.2.1 / m₀) ^ n := by
          rw [hug_eq, hm_eq, mul_div_right_comm, mul_pow]
          have hpow : 1 + 2 * η * E t ≤ (1 + 2 * η * E t / (n : ℝ)) ^ n := by
            have h1 := one_add_mul_le_pow (by linarith only [hb0] : (-2 : ℝ) ≤ 2 * η * E t / (n : ℝ)) n
            have hnb : (n : ℝ) * (2 * η * E t / (n : ℝ)) = 2 * η * E t := by field_simp [hn_pos.ne']
            linarith only [h1, hnb]
          calc (traj t).1 * (1 + 2 * η * E t)
              ≤ (r₀ * ((traj t).2.2.1 / m₀) ^ n) * (1 + 2 * η * E t / (n : ℝ)) ^ n :=
                mul_le_mul hbern hpow (by linarith only [ha0])
                  (mul_nonneg hr₀.le (pow_nonneg (div_nonneg (le_trans hm₀.le hm_lo) hm₀.le) n))
            _ = r₀ * (((traj t).2.2.1 / m₀) ^ n * (1 + 2 * η * E t / (n : ℝ)) ^ n) := by ring
        exact ⟨hvg0', hvg_ug', hvg_r', hw0', hm_lo', hw_m', hw_m0', hG0', hM0', hE0', hE1', hbern'⟩
  have hρ_nn : 0 ≤ 1 - 4 * η * m₀ ^ 2 / (n : ℝ) := by
    have hsplit : 4 * m₀ ^ 2 / (n : ℝ) ≤ 3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by
      rw [add_div]; linarith only [sq_nonneg r₀, div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hn_pos.le]
    have h1 : 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hsplit (by linarith only [hη])) hstep
    have h2 : 0 ≤ η * m₀ ^ 2 / (n : ℝ) := div_nonneg (mul_nonneg hη.le (sq_nonneg _)) hn_pos.le
    have heq1 : 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) = 8 * (η * m₀ ^ 2 / (n : ℝ)) := by ring
    have heq2 : 4 * η * m₀ ^ 2 / (n : ℝ) = 4 * (η * m₀ ^ 2 / (n : ℝ)) := by ring
    linarith only [h1, h2, heq1, heq2]
  have hE_rate : ∀ t : ℕ, E t ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ t := fun t => by
    induction t with
    | zero =>
        simp only [E, G, M, traj, Function.iterate_zero, id_eq, sub_self, sub_zero, pow_zero, le_rfl]
    | succ t ih =>
        rcases hinv t with ⟨_, _, _, _, hm_lo, _, _, hG0, hM0, hE0, _, _⟩
        have hstep_eq : traj (t + 1) = grokRedStep n η 0 (traj t) :=
          Function.iterate_succ_apply' _ _ _
        have hG_next : G (t + 1) = (1 + 2 * η * E t) ^ 2 * G t + 4 * (2 * η * E t) * (traj t).2.1 ^ 2 := by
          have := grokRed_G_step n η 0 (traj t)
          dsimp only [G, M, E] at this ⊢
          rw [hstep_eq]; simp only [mul_zero, sub_zero, mul_one] at this; exact this
        have hM_next : M (t + 1) = (1 + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
            4 * (2 * η * E t / (n : ℝ)) * (traj t).2.2.2 ^ 2 := by
          have := grokRed_M_step n η 0 (traj t)
          dsimp only [G, M, E] at this ⊢
          rw [hstep_eq]; simp only [mul_zero, sub_zero, mul_one] at this; exact this
        have ha0 : 0 ≤ 2 * η * E t := mul_nonneg (by linarith only [hη]) hE0
        have hb0 : 0 ≤ 2 * η * E t / (n : ℝ) := div_nonneg ha0 hn_pos.le
        have hG_ge : G t ≤ G (t + 1) := by
          rw [hG_next]
          have h1 : G t ≤ (1 + 2 * η * E t) ^ 2 * G t :=
            le_mul_of_one_le_left hG0 (by nlinarith only [ha0])
          have h2 : 0 ≤ 4 * (2 * η * E t) * (traj t).2.1 ^ 2 :=
            mul_nonneg (by linarith only [ha0]) (sq_nonneg _)
          linarith only [h1, h2]
        have hM_inc : 2 * (2 * η * E t / (n : ℝ)) * m₀ ^ 2 ≤ M (t + 1) - M t := by
          rw [hM_next]
          have h1 : 2 * (2 * η * E t / (n : ℝ)) ≤ (1 + 2 * η * E t / (n : ℝ)) ^ 2 - 1 := by
            nlinarith only [sq_nonneg (2 * η * E t / (n : ℝ))]
          have h2 : 2 * (2 * η * E t / (n : ℝ)) * (M t + (traj t).2.2.2 ^ 2) ≤
              ((1 + 2 * η * E t / (n : ℝ)) ^ 2 - 1) * M t +
              4 * (2 * η * E t / (n : ℝ)) * (traj t).2.2.2 ^ 2 := by
            have h2a := mul_le_mul_of_nonneg_right h1 hM0
            have h2b : 2 * (2 * η * E t / (n : ℝ)) * (traj t).2.2.2 ^ 2 ≤
                4 * (2 * η * E t / (n : ℝ)) * (traj t).2.2.2 ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith only [hb0]) (sq_nonneg _)
            linarith only [h2a, h2b]
          have h3 : m₀ ^ 2 ≤ M t + (traj t).2.2.2 ^ 2 := by
            have : M t + (traj t).2.2.2 ^ 2 = (traj t).2.2.1 ^ 2 := by dsimp only [M]; ring
            rw [this]; exact pow_le_pow_left₀ hm₀.le hm_lo 2
          calc 2 * (2 * η * E t / (n : ℝ)) * m₀ ^ 2
              ≤ 2 * (2 * η * E t / (n : ℝ)) * (M t + (traj t).2.2.2 ^ 2) :=
                mul_le_mul_of_nonneg_left h3 (by linarith only [hb0])
            _ ≤ (1 + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
                  4 * (2 * η * E t / (n : ℝ)) * (traj t).2.2.2 ^ 2 - M t := by
                linarith only [h2]
        have hE_step : E (t + 1) ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) * E t := by
          have hfac : 2 * (2 * η * E t / (n : ℝ)) * m₀ ^ 2 = (4 * η * m₀ ^ 2 / (n : ℝ)) * E t := by ring
          have hsub : E (t + 1) = E t - (G (t + 1) - G t) - (M (t + 1) - M t) := by
            dsimp only [E]; ring
          linarith only [hsub, hG_ge, hM_inc, hfac]
        rw [pow_succ']
        exact le_trans hE_step (mul_le_mul_of_nonneg_left ih hρ_nn)
  have hG_cap : ∀ t : ℕ, G t ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n := fun t => by
    rcases hinv t with ⟨hvg0, hvg_ug, _, hw0, _, _, hw_m0, hG0, _, hE0, _, hbern⟩
    have hm_sq : (traj t).2.2.1 ^ 2 ≤ m₀ ^ 2 * (1 + 1 / m₀ ^ 2) := by
      have hM_le1 : M t ≤ 1 := by dsimp only [E] at hE0; linarith only [hG0, hE0]
      have hw_sq : (traj t).2.2.2 ^ 2 ≤ m₀ ^ 2 := pow_le_pow_left₀ hw0 hw_m0 2
      have hsum : (traj t).2.2.1 ^ 2 = M t + (traj t).2.2.2 ^ 2 := by dsimp only [M]; ring
      have hrhs : m₀ ^ 2 * (1 + 1 / m₀ ^ 2) = m₀ ^ 2 + 1 := by field_simp [hm₀.ne']
      linarith only [hsum, hM_le1, hw_sq, hrhs]
    have hdiv_sq : ((traj t).2.2.1 / m₀) ^ 2 ≤ 1 + 1 / m₀ ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm₀)]; linarith only [hm_sq]
    have hug_sq : (traj t).1 ^ 2 ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n := by
      have h1 : (traj t).1 ^ 2 ≤ (r₀ * ((traj t).2.2.1 / m₀) ^ n) ^ 2 :=
        pow_le_pow_left₀ (le_trans hvg0 hvg_ug) hbern 2
      calc (traj t).1 ^ 2
          ≤ r₀ ^ 2 * (((traj t).2.2.1 / m₀) ^ 2) ^ n := by
              rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at h1; exact h1
        _ ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hdiv_sq n) (sq_nonneg _)
    have hG_le : G t ≤ (traj t).1 ^ 2 := by dsimp only [G]; linarith only [sq_nonneg (traj t).2.1]
    linarith only [hG_le, hug_sq]
  refine ⟨fun t => ⟨(hinv t).2.2.2.2.2.2.2.2.2.1, (hinv t).2.2.2.2.2.2.2.2.2.2.1⟩, hE_rate,
    fun t => (hinv t).2.2.2.2.2.2.2.2.2.2.2, hG_cap, fun t => ?_⟩
  have hGt := hG_cap t
  have hle : 1 - r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n ≤ 1 - G t := by linarith only [hGt]
  have hsq : (1 - r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n) ^ 2 ≤ (1 - G t) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hsmall]) hle 2
  linarith only [hsq]

/-! ### 4. Global Invariants & Three-Phase Dynamical Grokking Under Weight Decay (`λ > 0`) -/

/-- Exact global invariants of the weight-decay system (`λ > 0`):
for ALL `t : ℕ`, `0 ≤ E(t) ≤ 1`, `v_g` & `w` decay exponentially by `(1 - ηλ)^t`, `G, M ∈ [0, 1]`,
`u_g² ≤ 1 + r₀²`, `m² ≤ 1 + m₀²`, and the ratio `m(t) / u_g(t) ≤ m₀ / r₀` is non-increasing! -/
theorem grok_wd_global_invariants {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ,
      0 < (traj t).1 ∧ 0 ≤ (traj t).2.1 ∧ (traj t).2.1 ≤ (traj t).1 ∧
      (traj t).2.1 ≤ r₀ * (1 - η * lam) ^ t ∧
      0 < (traj t).2.2.1 ∧ 0 ≤ (traj t).2.2.2 ∧ (traj t).2.2.2 ≤ (traj t).2.2.1 ∧
      (traj t).2.2.2 ≤ m₀ * (1 - η * lam) ^ t ∧
      0 ≤ G t ∧ G t ≤ 1 ∧ 0 ≤ M t ∧ M t ≤ 1 ∧
      0 ≤ E t ∧ E t ≤ 1 ∧
      (traj t).1 ^ 2 ≤ 1 + r₀ ^ 2 ∧
      (traj t).2.2.1 ^ 2 ≤ 1 + m₀ ^ 2 ∧
      (traj t).2.2.1 * r₀ ≤ m₀ * (traj t).1 := by
  intro traj G M E
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2η_le : 2 * η ≤ 1 / 3 := by
    have hnn : 0 ≤ 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by positivity
    nlinarith only [hη, hstep, hnn]
  have hc_pos : 0 < η * lam := mul_pos hη hlam
  have hc_le : η * lam ≤ 1 / 12 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlam_le : lam ≤ 1 / 4 := by nlinarith only [hn2, hnlam, hlam]
    nlinarith only [h2η_le, hlam_le, hη, hlam]
  intro t
  induction t with
  | zero =>
      simp only [traj, G, M, E, Function.iterate_zero, id_eq, pow_zero, mul_one, sub_self, sub_zero]
      refine ⟨hr₀, hr₀.le, le_rfl, le_rfl, hm₀, hm₀.le, le_rfl, le_rfl,
        le_rfl, by norm_num, le_rfl, by norm_num, by norm_num, le_rfl,
        by linarith only [show (0 : ℝ) ≤ 1 by norm_num],
        by linarith only [show (0 : ℝ) ≤ 1 by norm_num],
        by rw [mul_comm]⟩
  | succ t ih =>
      rcases ih with ⟨hug_p, hvg0, hvg_ug, hvg_dec, hm_p, hw0, hw_m, hw_dec,
        hG0, hG1, hM0, hM1, hE0, hE1, _, _, hratio⟩
      have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) :=
        Function.iterate_succ_apply' _ _ _
      have h1mc_pow : (1 - η * lam) ^ t ≤ 1 := pow_le_one₀ (by linarith only [hc_le]) (by linarith only [hc_pos])
      have hvg_r : (traj t).2.1 ≤ r₀ := le_trans hvg_dec (mul_le_of_le_one_right hr₀.le h1mc_pow)
      have hw_m0 : (traj t).2.2.2 ≤ m₀ := le_trans hw_dec (mul_le_of_le_one_right hm₀.le h1mc_pow)
      have hs := scalar_E_nonneg_step hn1 hη hlam.le hr₀.le hm₀.le h2η_le hc_le hstep
        hvg0 hvg_r hw0 hw_m0 hG0 hM0 hE0
      have hG_next : G (t + 1) = (1 - η * lam + 2 * η * E t) ^ 2 * G t +
          4 * (2 * η * E t) * (1 - η * lam) * (traj t).2.1 ^ 2 := by
        have := grokRed_G_step n η lam (traj t)
        dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
      have hM_next : M (t + 1) = (1 - η * lam + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
          4 * (2 * η * E t / (n : ℝ)) * (1 - η * lam) * (traj t).2.2.2 ^ 2 := by
        have := grokRed_M_step n η lam (traj t)
        dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
      have hE_next : E (t + 1) = 1 - G (t + 1) - M (t + 1) := rfl
      have hG0' : 0 ≤ G (t + 1) := by rw [hG_next]; exact hs.1
      have hM0' : 0 ≤ M (t + 1) := by rw [hM_next]; exact hs.2.1
      have hE0' : 0 ≤ E (t + 1) := by rw [hE_next, hG_next, hM_next]; exact hs.2.2.1
      have hE1' : E (t + 1) ≤ 1 := by rw [hE_next, hG_next, hM_next]; exact hs.2.2.2
      have hG1' : G (t + 1) ≤ 1 := by linarith only [hM0', hE0', hE_next]
      have hM1' : M (t + 1) ≤ 1 := by linarith only [hG0', hE0', hE_next]
      have ha0 : 0 ≤ 2 * η * E t := mul_nonneg (by linarith only [hη]) hE0
      have ha_le : 2 * η * E t ≤ 1 / 3 := by
        have := mul_le_mul h2η_le hE1 hE0 (by norm_num); linarith only [this]
      have hb0 : 0 ≤ 2 * η * E t / (n : ℝ) := div_nonneg ha0 hn_pos.le
      have hb_le_a : 2 * η * E t / (n : ℝ) ≤ 2 * η * E t := div_le_self ha0 (by exact_mod_cast hn1)
      have hb_le : 2 * η * E t / (n : ℝ) ≤ 1 / 3 := le_trans hb_le_a ha_le
      have hug_eq : (traj (t + 1)).1 = (traj t).1 * (1 - η * lam + 2 * η * E t) := by
        rw [hstep_eq]; simp only [grokRedStep]; dsimp only [E, G, M]; ring
      have hvg_eq : (traj (t + 1)).2.1 = (traj t).2.1 * (1 - η * lam - 2 * η * E t) := by
        rw [hstep_eq]; simp only [grokRedStep]; dsimp only [E, G, M]; ring
      have hm_eq : (traj (t + 1)).2.2.1 = (traj t).2.2.1 * (1 - η * lam + 2 * η * E t / (n : ℝ)) := by
        rw [hstep_eq]; simp only [grokRedStep]; dsimp only [E, G, M]; ring
      have hw_eq : (traj (t + 1)).2.2.2 = (traj t).2.2.2 * (1 - η * lam - 2 * η * E t / (n : ℝ)) := by
        rw [hstep_eq]; simp only [grokRedStep]; dsimp only [E, G, M]; ring
      have hug_p' : 0 < (traj (t + 1)).1 := by
        rw [hug_eq]; exact mul_pos hug_p (by linarith only [hc_le, ha0])
      have hvg0' : 0 ≤ (traj (t + 1)).2.1 := by
        rw [hvg_eq]; exact mul_nonneg hvg0 (by linarith only [hc_le, ha_le])
      have hvg_ug' : (traj (t + 1)).2.1 ≤ (traj (t + 1)).1 := by
        rw [hvg_eq, hug_eq]
        exact mul_le_mul hvg_ug (by linarith only [ha0]) (by linarith only [hc_le, ha_le]) hug_p.le
      have hvg_dec' : (traj (t + 1)).2.1 ≤ r₀ * (1 - η * lam) ^ (t + 1) := by
        rw [hvg_eq, pow_succ, ← mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [ha0]) hvg0)
          (mul_le_mul_of_nonneg_right hvg_dec (by linarith only [hc_le]))
      have hm_p' : 0 < (traj (t + 1)).2.2.1 := by
        rw [hm_eq]; exact mul_pos hm_p (by linarith only [hc_le, hb0])
      have hw0' : 0 ≤ (traj (t + 1)).2.2.2 := by
        rw [hw_eq]; exact mul_nonneg hw0 (by linarith only [hc_le, hb_le])
      have hw_m' : (traj (t + 1)).2.2.2 ≤ (traj (t + 1)).2.2.1 := by
        rw [hw_eq, hm_eq]
        exact mul_le_mul hw_m (by linarith only [hb0]) (by linarith only [hc_le, hb_le]) hm_p.le
      have hw_dec' : (traj (t + 1)).2.2.2 ≤ m₀ * (1 - η * lam) ^ (t + 1) := by
        rw [hw_eq, pow_succ, ← mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hb0]) hw0)
          (mul_le_mul_of_nonneg_right hw_dec (by linarith only [hc_le]))
      have h1mc_pow' : (1 - η * lam) ^ (t + 1) ≤ 1 :=
        pow_le_one₀ (by linarith only [hc_le]) (by linarith only [hc_pos])
      have hvg_r' : (traj (t + 1)).2.1 ≤ r₀ :=
        le_trans hvg_dec' (mul_le_of_le_one_right hr₀.le h1mc_pow')
      have hw_m0' : (traj (t + 1)).2.2.2 ≤ m₀ :=
        le_trans hw_dec' (mul_le_of_le_one_right hm₀.le h1mc_pow')
      have hug_sq' : (traj (t + 1)).1 ^ 2 ≤ 1 + r₀ ^ 2 := by
        have h1 : (traj (t + 1)).1 ^ 2 = G (t + 1) + (traj (t + 1)).2.1 ^ 2 := by dsimp only [G]; ring
        have h2 : (traj (t + 1)).2.1 ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hvg0' hvg_r' 2
        linarith only [h1, hG1', h2]
      have hm_sq' : (traj (t + 1)).2.2.1 ^ 2 ≤ 1 + m₀ ^ 2 := by
        have h1 : (traj (t + 1)).2.2.1 ^ 2 = M (t + 1) + (traj (t + 1)).2.2.2 ^ 2 := by dsimp only [M]; ring
        have h2 : (traj (t + 1)).2.2.2 ^ 2 ≤ m₀ ^ 2 := pow_le_pow_left₀ hw0' hw_m0' 2
        linarith only [h1, hM1', h2]
      have hratio' : (traj (t + 1)).2.2.1 * r₀ ≤ m₀ * (traj (t + 1)).1 := by
        rw [hm_eq, hug_eq]
        calc (traj t).2.2.1 * (1 - η * lam + 2 * η * E t / (n : ℝ)) * r₀
            = ((traj t).2.2.1 * r₀) * (1 - η * lam + 2 * η * E t / (n : ℝ)) := by ring
          _ ≤ (m₀ * (traj t).1) * (1 - η * lam + 2 * η * E t) :=
              mul_le_mul hratio (by linarith only [hb_le_a])
                (by linarith only [hc_le, hb0]) (mul_nonneg hm₀.le hug_p.le)
          _ = m₀ * ((traj t).1 * (1 - η * lam + 2 * η * E t)) := by ring
      exact ⟨hug_p', hvg0', hvg_ug', hvg_dec', hm_p', hw0', hw_m', hw_dec',
        hG0', hG1', hM0', hM1', hE0', hE1', hug_sq', hm_sq', hratio'⟩

private lemma scalar_trap_step {n : ℕ} (hn : 1 ≤ n)
    {η lam G M vg w : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hcle : η * lam ≤ 1 / 12)
    (hG0 : 0 ≤ G) (hM0 : 0 ≤ M) (hE0 : 0 ≤ 1 - G - M)
    (hEt : 1 - G - M ≤ (n : ℝ) * lam / 2 + 2 * η * lam) :
    let E := 1 - G - M
    let a := 2 * η * E
    let b := a / (n : ℝ)
    let c := η * lam
    let G' := (1 - c + a) ^ 2 * G + 4 * a * (1 - c) * vg ^ 2
    let M' := (1 - c + b) ^ 2 * M + 4 * b * (1 - c) * w ^ 2
    1 - G' - M' ≤ (n : ℝ) * lam / 2 + 2 * η * lam := by
  intro E a b c G' M'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ a := mul_nonneg (by linarith only [hη]) hE0
  have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
  have hba : b ≤ a := div_le_self ha0 (by exact_mod_cast hn)
  have h1mc : 0 ≤ 1 - c := by linarith only [hcle]
  by_cases hhi : (n : ℝ) * lam / 2 ≤ E
  · have hbc : c ≤ b := by
      dsimp only [b, a, c]; rw [le_div_iff₀ hn_pos]; nlinarith only [hη, hhi]
    have hG_ge : G ≤ G' := by
      have hsq : 1 ≤ (1 - c + a) ^ 2 := by nlinarith only [hbc, hba]
      have h1 : G ≤ (1 - c + a) ^ 2 * G := le_mul_of_one_le_left hG0 hsq
      have h2 : 0 ≤ 4 * a * (1 - c) * vg ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [ha0]) h1mc) (sq_nonneg _)
      dsimp only [G']; linarith only [h1, h2]
    have hM_ge : M ≤ M' := by
      have hsq : 1 ≤ (1 - c + b) ^ 2 := by nlinarith only [hbc]
      have h1 : M ≤ (1 - c + b) ^ 2 * M := le_mul_of_one_le_left hM0 hsq
      have h2 : 0 ≤ 4 * b * (1 - c) * w ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [hb0]) h1mc) (sq_nonneg _)
      dsimp only [M']; linarith only [h1, h2]
    linarith only [hG_ge, hM_ge, hEt]
  · have hG_lb : (1 - 2 * c) * G ≤ G' := by
      have hsq : 1 - 2 * c ≤ (1 - c + a) ^ 2 := by nlinarith only [ha0, sq_nonneg (a - c)]
      have h1 := mul_le_mul_of_nonneg_right hsq hG0
      have h2 : 0 ≤ 4 * a * (1 - c) * vg ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [ha0]) h1mc) (sq_nonneg _)
      dsimp only [G']; linarith only [h1, h2]
    have hM_lb : (1 - 2 * c) * M ≤ M' := by
      have hsq : 1 - 2 * c ≤ (1 - c + b) ^ 2 := by nlinarith only [hb0, sq_nonneg (b - c)]
      have h1 := mul_le_mul_of_nonneg_right hsq hM0
      have h2 : 0 ≤ 4 * b * (1 - c) * w ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [hb0]) h1mc) (sq_nonneg _)
      dsimp only [M']; linarith only [h1, h2]
    have hGM1 : G + M ≤ 1 := by linarith only [hE0]
    have h2c : 2 * c * (G + M) ≤ 2 * η * lam :=
      mul_le_of_le_one_right (by nlinarith only [hη, hlam]) hGM1
    linarith only [hG_lb, hM_lb, h2c, hhi]

/-- **D36 Theorem 3 (Phase 1 — Fast Memorization & Permanent Zero-Train-Loss Trap)**:
With `λ > 0`, as soon as `T_mem` satisfies `(1 - 4 η m₀² / n)^{T_mem} ≤ 2 η λ`,
`E(t) ≤ nλ/2 + 2 η λ` holds for **ALL `t ≥ T_mem`** — so `trainLoss(t) ≤ (1/2)(nλ/2 + 2 η λ)²`
permanently from `T_mem` onward! -/
theorem grok_phase1_fast_memorization {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem : ℕ} (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ, T_mem ≤ t → E t ≤ (n : ℝ) * lam / 2 + 2 * η * lam := by
  intro traj G M E
  have hinv := grok_wd_global_invariants hn hη hlam hnlam hr₀ hm₀ hstep
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2η_le : 2 * η ≤ 1 / 3 := by
    have hnn : 0 ≤ 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by positivity
    nlinarith only [hη, hstep, hnn]
  have hc_le : η * lam ≤ 1 / 12 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlam_le : lam ≤ 1 / 4 := by nlinarith only [hn2, hnlam, hlam]
    nlinarith only [h2η_le, hlam_le, hη, hlam]
  have hρ_nn : 0 ≤ 1 - 4 * η * m₀ ^ 2 / (n : ℝ) := by
    have hsplit : 4 * m₀ ^ 2 / (n : ℝ) ≤ 3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by
      rw [add_div]; linarith only [sq_nonneg r₀, div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hn_pos.le]
    have h1 : 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hsplit (by linarith only [hη])) hstep
    have h2 : 0 ≤ η * m₀ ^ 2 / (n : ℝ) := div_nonneg (mul_nonneg hη.le (sq_nonneg _)) hn_pos.le
    have heq1 : 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) = 8 * (η * m₀ ^ 2 / (n : ℝ)) := by ring
    have heq2 : 4 * η * m₀ ^ 2 / (n : ℝ) = 4 * (η * m₀ ^ 2 / (n : ℝ)) := by ring
    linarith only [h1, h2, heq1, heq2]
  have htrap : ∀ t : ℕ, E t ≤ (n : ℝ) * lam / 2 + 2 * η * lam →
      E (t + 1) ≤ (n : ℝ) * lam / 2 + 2 * η * lam := by
    intro t hEt
    rcases hinv t with ⟨_, _, _, _, _, _, _, _, hG0, _, hM0, _, hE0, _, _, _, _⟩
    have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) :=
      Function.iterate_succ_apply' _ _ _
    have hG_next : G (t + 1) = (1 - η * lam + 2 * η * E t) ^ 2 * G t +
        4 * (2 * η * E t) * (1 - η * lam) * (traj t).2.1 ^ 2 := by
      have := grokRed_G_step n η lam (traj t)
      dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
    have hM_next : M (t + 1) = (1 - η * lam + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
        4 * (2 * η * E t / (n : ℝ)) * (1 - η * lam) * (traj t).2.2.2 ^ 2 := by
      have := grokRed_M_step n η lam (traj t)
      dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
    have h := scalar_trap_step hn1 hη hlam hc_le hG0 hM0 hE0 hEt
    have hE_next : E (t + 1) = 1 - G (t + 1) - M (t + 1) := rfl
    rw [hE_next, hG_next, hM_next]
    exact h
  have hpre : ∀ t : ℕ, (∀ s < t, (n : ℝ) * lam / 2 < E s) →
      m₀ ≤ (traj t).2.2.1 ∧
      E t - (n : ℝ) * lam / 2 ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ t := fun t hall => by
    induction t with
    | zero =>
        simp only [traj, E, G, M, Function.iterate_zero, id_eq, sub_self, sub_zero, pow_zero]
        exact ⟨le_rfl, by linarith only [mul_nonneg (Nat.cast_nonneg n) hlam.le]⟩
    | succ t ih =>
        have ih' := ih fun s hs => hall s (Nat.lt_succ_of_lt hs)
        have hEt : (n : ℝ) * lam / 2 < E t := hall t (Nat.lt_succ_self t)
        rcases hinv t with ⟨_, _, _, _, _, _, _, _, hG0, _, hM0, _, hE0, _, _, _, _⟩
        have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) :=
          Function.iterate_succ_apply' _ _ _
        set a := 2 * η * E t; set b := a / (n : ℝ); set c := η * lam
        have hbc : c ≤ b := by
          dsimp only [b, a, c]; rw [le_div_iff₀ hn_pos]; nlinarith only [hη, hEt]
        have hba : b ≤ a := div_le_self (mul_nonneg (by linarith only [hη]) hE0) (by exact_mod_cast hn1)
        have h1mc : 0 ≤ 1 - c := by linarith only [hc_le]
        have hm_next : m₀ ≤ (traj (t + 1)).2.2.1 := by
          have hm_eq : (traj (t + 1)).2.2.1 = (traj t).2.2.1 * (1 - c + b) := by
            rw [hstep_eq]; simp only [grokRedStep]; dsimp only [b, a, c, E, G, M]; ring
          rw [hm_eq]
          exact le_trans ih'.1 (le_mul_of_one_le_right (le_trans hm₀.le ih'.1) (by linarith only [hbc]))
        have hG_ge : G t ≤ G (t + 1) := by
          have hG_next : G (t + 1) = (1 - c + a) ^ 2 * G t + 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by
            have := grokRed_G_step n η lam (traj t)
            dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
          rw [hG_next]
          have h1 : G t ≤ (1 - c + a) ^ 2 * G t :=
            le_mul_of_one_le_left hG0 (by nlinarith only [hbc, hba])
          have h2 : 0 ≤ 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by
            have hc0 : 0 ≤ c := mul_nonneg hη.le hlam.le
            exact mul_nonneg (mul_nonneg (by linarith only [hbc, hba, hc0]) h1mc) (sq_nonneg _)
          linarith only [h1, h2]
        have hM_inc : 2 * (b - c) * m₀ ^ 2 ≤ M (t + 1) - M t := by
          have hM_next : M (t + 1) = (1 - c + b) ^ 2 * M t + 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by
            have := grokRed_M_step n η lam (traj t)
            dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
          rw [hM_next]
          have h1 : 2 * (b - c) * M t ≤ ((1 - c + b) ^ 2 - 1) * M t :=
            mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (b - c)]) hM0
          have h2 : 2 * (b - c) * (traj t).2.2.2 ^ 2 ≤ 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by
            have hbc0 : 0 ≤ c := mul_nonneg hη.le hlam.le
            have hb0 : 0 ≤ b := le_trans hbc0 hbc
            have hcoef : 2 * (b - c) ≤ 4 * b * (1 - c) := by
              have : 2 * b ≤ 4 * b * (1 - c) := by
                have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - c by linarith only [hc_le]) hb0
                linarith only [this]
              linarith only [this, hbc0]
            exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          have h3 : m₀ ^ 2 ≤ M t + (traj t).2.2.2 ^ 2 := by
            have : M t + (traj t).2.2.2 ^ 2 = (traj t).2.2.1 ^ 2 := by dsimp only [M]; ring
            rw [this]; exact pow_le_pow_left₀ hm₀.le ih'.1 2
          calc 2 * (b - c) * m₀ ^ 2
              ≤ 2 * (b - c) * (M t + (traj t).2.2.2 ^ 2) :=
                mul_le_mul_of_nonneg_left h3 (by linarith only [hbc])
            _ ≤ _ := by linarith only [h1, h2]
        have hfac : 2 * (b - c) * m₀ ^ 2 = (4 * η * m₀ ^ 2 / (n : ℝ)) * (E t - (n : ℝ) * lam / 2) := by
          dsimp only [b, a, c]; field_simp [hn_pos.ne']; ring
        have hE_step : E (t + 1) - (n : ℝ) * lam / 2 ≤
            (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) * (E t - (n : ℝ) * lam / 2) := by
          have hsub : E (t + 1) = E t - (G (t + 1) - G t) - (M (t + 1) - M t) := by
            dsimp only [E]; ring
          linarith only [hsub, hG_ge, hM_inc, hfac]
        refine ⟨hm_next, ?_⟩
        rw [pow_succ']
        exact le_trans hE_step (mul_le_mul_of_nonneg_left ih'.2 hρ_nn)
  have hAtT : E T_mem ≤ (n : ℝ) * lam / 2 + 2 * η * lam := by
    by_cases hhit : ∃ s < T_mem, E s ≤ (n : ℝ) * lam / 2
    · rcases hhit with ⟨s, hs, hEs⟩
      have hfrom : ∀ k : ℕ, E (s + k) ≤ (n : ℝ) * lam / 2 + 2 * η * lam := fun k => by
        induction k with
        | zero => simp only [Nat.add_zero]; linarith only [hEs, mul_pos hη hlam]
        | succ k ihk => rw [← Nat.add_assoc]; exact htrap (s + k) ihk
      have := hfrom (T_mem - s)
      rwa [Nat.add_sub_cancel' hs.le] at this
    · push_neg at hhit
      have h1 := (hpre T_mem hhit).2
      linarith only [h1, hT_mem]
  intro t ht
  have hfrom : ∀ k : ℕ, E (T_mem + k) ≤ (n : ℝ) * lam / 2 + 2 * η * lam := fun k => by
    induction k with
    | zero => simpa only [Nat.add_zero] using hAtT
    | succ k ihk => rw [← Nat.add_assoc]; exact htrap (T_mem + k) ihk
  have := hfrom (t - T_mem)
  rwa [Nat.add_sub_cancel' ht] at this

/-- **D36 Theorem 4 (Phase 2 — Long Memorization Plateau)**:
For ALL `t ∈ [T_mem, T_plat]`, `trainLoss(t)` stays glued near zero while `G(t) ≤ δ_te` and
`testLoss(t) ≥ (1/2)(1 - δ_te)²`, where `T_plat = Ω((1/(η(n-1)λ)) log(1/r₀))`! -/
theorem grok_phase2_plateau {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ δ_te : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) (hδ_le : δ_te ≤ 1)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem T_plat : ℕ} (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam)
    (hplat : r₀ ^ 2 * (1 + 2 * η) ^ (2 * T_mem) *
      (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (2 * (T_plat - T_mem)) ≤ δ_te) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ, T_mem ≤ t → t ≤ T_plat →
      (1 / 2 : ℝ) * E t ^ 2 ≤ (1 / 2 : ℝ) * ((n : ℝ) * lam / 2 + 2 * η * lam) ^ 2 ∧
      G t ≤ δ_te ∧
      (1 / 2 : ℝ) * (1 - δ_te) ^ 2 ≤ (1 / 2 : ℝ) * (1 - G t) ^ 2 := by
  intro traj G M E
  have hinv := grok_wd_global_invariants hn hη hlam hnlam hr₀ hm₀ hstep
  have hp1 := grok_phase1_fast_memorization hn hη hlam hnlam hr₀ hm₀ hstep hT_mem
  have hbase_ge1 : 1 ≤ 1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 : 0 ≤ η * ((n : ℝ) - 1) * lam := mul_nonneg (mul_nonneg hη.le (by linarith only [hn1])) hlam.le
    have h2 : 0 ≤ 4 * η ^ 2 * lam := by positivity
    linarith only [h1, h2]
  have hug_mem : (traj T_mem).1 ≤ r₀ * (1 + 2 * η) ^ T_mem := by
    have hpre : ∀ k : ℕ, (traj k).1 ≤ r₀ * (1 + 2 * η) ^ k := fun k => by
      induction k with
      | zero => simp [traj]
      | succ k ih =>
          rcases hinv k with ⟨hug_p, _, _, _, _, _, _, _, _, _, _, _, _, hE1, _, _, _⟩
          have hstep_eq : traj (k + 1) = grokRedStep n η lam (traj k) :=
            Function.iterate_succ_apply' _ _ _
          have hug_eq : (traj (k + 1)).1 = (traj k).1 * (1 + 2 * η * E k - η * lam) := by
            rw [hstep_eq]; simp only [grokRedStep]; rfl
          rw [hug_eq, pow_succ, ← mul_assoc]
          have hfac : 1 + 2 * η * E k - η * lam ≤ 1 + 2 * η := by
            have := mul_le_of_le_one_right (by linarith only [hη]) hE1
            linarith only [this, mul_pos hη hlam]
          exact le_trans (mul_le_mul_of_nonneg_left hfac hug_p.le)
            (mul_le_mul_of_nonneg_right ih (by linarith only [hη]))
    exact hpre T_mem
  have hug_plat : ∀ k : ℕ,
      (traj (T_mem + k)).1 ≤
        (traj T_mem).1 * (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        have hug_p : 0 < (traj (T_mem + k)).1 := (hinv (T_mem + k)).1
        have hEk := hp1 (T_mem + k) (Nat.le_add_right T_mem k)
        have hstep_eq : traj (T_mem + k + 1) = grokRedStep n η lam (traj (T_mem + k)) :=
          Function.iterate_succ_apply' _ _ _
        have hug_eq : (traj (T_mem + k + 1)).1 =
            (traj (T_mem + k)).1 * (1 + 2 * η * E (T_mem + k) - η * lam) := by
          rw [hstep_eq]; simp only [grokRedStep]; rfl
        rw [← Nat.add_assoc, hug_eq, pow_succ, ← mul_assoc]
        have hfac : 1 + 2 * η * E (T_mem + k) - η * lam ≤
            1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam := by
          have hmul := mul_le_mul_of_nonneg_left hEk (show 0 ≤ 2 * η by linarith only [hη])
          linarith only [hmul]
        exact le_trans (mul_le_mul_of_nonneg_left hfac hug_p.le)
          (mul_le_mul_of_nonneg_right ih (by linarith only [hbase_ge1]))
  intro t ht1 ht2
  rcases hinv t with ⟨hug_p, _, _, _, _, _, _, _, _, hG1, _, _, hE0, _, _, _, _⟩
  have hEt := hp1 t ht1
  have hug_t : (traj t).1 ≤
      r₀ * (1 + 2 * η) ^ T_mem *
        (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (T_plat - T_mem) := by
    have h1 := hug_plat (t - T_mem)
    rw [Nat.add_sub_cancel' ht1] at h1
    have hpow_le := pow_le_pow_right₀ hbase_ge1 (Nat.sub_le_sub_right ht2 T_mem)
    exact le_trans h1 (mul_le_mul hug_mem hpow_le (pow_nonneg (by linarith only [hbase_ge1]) _)
      (mul_nonneg hr₀.le (pow_nonneg (by linarith only [hη]) _)))
  have hGt : G t ≤ δ_te := by
    have h1 := pow_le_pow_left₀ hug_p.le hug_t 2
    have h2 : (r₀ * (1 + 2 * η) ^ T_mem *
          (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (T_plat - T_mem)) ^ 2 =
        r₀ ^ 2 * (1 + 2 * η) ^ (2 * T_mem) *
          (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (2 * (T_plat - T_mem)) := by
      simp only [mul_pow, ← pow_mul, mul_comm _ 2]
    have h3 : G t ≤ (traj t).1 ^ 2 := by dsimp only [G]; linarith only [sq_nonneg (traj t).2.1]
    linarith only [h1, h2, h3, hplat]
  refine ⟨?_, hGt, ?_⟩
  · have := pow_le_pow_left₀ hE0 hEt 2; linarith only [this]
  · have hle : 1 - δ_te ≤ 1 - G t := by linarith only [hGt]
    have := pow_le_pow_left₀ (by linarith only [hδ_le]) hle 2
    linarith only [this]

private lemma scalar_delta_step {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ ε G M vg w : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (h2η : 2 * η ≤ 1 / 3) (hcle : η * lam ≤ 1 / 12)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    (hε0 : 0 < ε) (hvg0 : 0 ≤ vg) (hvg_r : vg ≤ r₀) (hw0 : 0 ≤ w) (hw_m : w ≤ m₀)
    (hdec : 4 * (vg ^ 2 + w ^ 2 / (n : ℝ)) ≤ ε)
    (hG0 : 0 ≤ G) (hM0 : 0 ≤ M) (hE0 : 0 ≤ 1 - G - M) (hE_hi : 1 - G - M ≤ 1 / 2) :
    let E := 1 - G - M
    let a := 2 * η * E
    let b := a / (n : ℝ)
    let c := η * lam
    let G' := (1 - c + a) ^ 2 * G + 4 * a * (1 - c) * vg ^ 2
    let M' := (1 - c + b) ^ 2 * M + 4 * b * (1 - c) * w ^ 2
    max 0 (lam / 2 - (1 - G' - M')) ≤ (1 - η) * max 0 (lam / 2 - E) + η * lam * ε := by
  intro E a b c G' M'
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mc : 0 ≤ 1 - c := by linarith only [hcle]
  have hc0 : 0 ≤ c := mul_nonneg hη.le hlam.le
  have ha0 : 0 ≤ a := mul_nonneg (by linarith only [hη]) hE0
  have ha_le : a ≤ 1 / 3 := by
    calc a = 2 * η * E := rfl
      _ ≤ (1 / 3) * 1 := mul_le_mul h2η (by linarith only [hE_hi]) hE0 (by norm_num)
      _ = 1 / 3 := mul_one _
  have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
  have hba : b ≤ a := div_le_self ha0 (by exact_mod_cast hn1)
  have hb_le : b ≤ 1 / 3 := le_trans hba ha_le
  have hbound : lam / 2 - (1 - G' - M') ≤ (1 - η) * max 0 (lam / 2 - E) + c * ε := by
    by_cases hE_ge : lam / 2 ≤ E
    · have hac : c ≤ a := by dsimp only [a, c]; nlinarith only [hη, hE_ge]
      have hG1 : (1 - c + a) ^ 2 - 1 ≤ 3 * (a - c) := by
        have hfac : (1 - c + a) ^ 2 - 1 = (a - c) * (2 - c + a) := by ring
        rw [hfac, mul_comm 3 (a - c)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hc0, ha_le]) (by linarith only [hac])
      have hM1 : (1 - c + b) ^ 2 - 1 ≤ 3 * (a - c) := by
        have hfac : (1 - c + b) ^ 2 - 1 = (b - c) * (2 - c + b) := by ring
        rw [hfac, mul_comm 3 (a - c)]
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hba]) (by linarith only [hcle, hb0]))
          (mul_le_mul_of_nonneg_left (by linarith only [hc0, hb_le]) (by linarith only [hac]))
      have hGi : G' - G ≤ (a - c) * (3 * G + 4 * vg ^ 2) + 4 * c * vg ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hG1 hG0
        have h2 : 4 * a * (1 - c) * vg ^ 2 ≤ 4 * a * vg ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith only [ha0]) (by linarith only [hc0])) (sq_nonneg _)
        have heq : G' - G = ((1 - c + a) ^ 2 - 1) * G + 4 * a * (1 - c) * vg ^ 2 := by
          dsimp only [G']; ring
        linarith only [heq, h1, h2]
      have hMi : M' - M ≤ (a - c) * (3 * M + 4 * (w ^ 2 / (n : ℝ))) + 4 * c * (w ^ 2 / (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hM1 hM0
        have h2 : 4 * b * (1 - c) * w ^ 2 ≤ 4 * b * w ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith only [hb0]) (by linarith only [hc0])) (sq_nonneg _)
        have h3 : 4 * b * w ^ 2 = 4 * a * (w ^ 2 / (n : ℝ)) := by dsimp only [b]; ring
        have heq : M' - M = ((1 - c + b) ^ 2 - 1) * M + 4 * b * (1 - c) * w ^ 2 := by
          dsimp only [M']; ring
        linarith only [heq, h1, h2, h3]
      have hGM_sum : 3 * G + 3 * M + 4 * (vg ^ 2 + w ^ 2 / (n : ℝ)) ≤
          3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ) := by
        have hGM1 : G + M ≤ 1 := by linarith only [hE0]
        have hv2 : vg ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hvg0 hvg_r 2
        have hw2 : w ^ 2 / (n : ℝ) ≤ m₀ ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw_m 2) hn_pos.le
        have h4r : 4 * m₀ ^ 2 / (n : ℝ) = 4 * (m₀ ^ 2 / (n : ℝ)) := by ring
        linarith only [hGM1, hv2, hw2, h4r]
      have hstep_small : 2 * η * (3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ)) ≤ 1 := by
        have : 4 * m₀ ^ 2 / (n : ℝ) ≤ (3 + 4 * m₀ ^ 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ 3 by norm_num]) hn_pos.le
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [this]) (by linarith only [hη])) hstep
      have hmain : (a - c) * (3 * G + 3 * M + 4 * (vg ^ 2 + w ^ 2 / (n : ℝ))) ≤ E - lam / 2 := by
        calc (a - c) * (3 * G + 3 * M + 4 * (vg ^ 2 + w ^ 2 / (n : ℝ)))
            ≤ (a - c) * (3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hGM_sum (by linarith only [hac])
          _ = (E - lam / 2) * (2 * η * (3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ))) := by
              dsimp only [a, c]; ring
          _ ≤ (E - lam / 2) * 1 := mul_le_mul_of_nonneg_left hstep_small (by linarith only [hE_ge])
          _ = E - lam / 2 := mul_one _
      have hdec_c : 4 * c * (vg ^ 2 + w ^ 2 / (n : ℝ)) ≤ c * ε := by
        have := mul_le_mul_of_nonneg_left hdec hc0; linarith only [this]
      have hsub : lam / 2 - (1 - G' - M') = lam / 2 - E + ((G' - G) + (M' - M)) := by
        dsimp only [E]; ring
      have hmax_nn : 0 ≤ (1 - η) * max 0 (lam / 2 - E) :=
        mul_nonneg (by linarith only [h2η]) (le_max_left _ _)
      linarith only [hsub, hGi, hMi, hmain, hdec_c, hmax_nn]
    · have hac : a ≤ c := by dsimp only [a, c]; nlinarith only [hη, hE_ge]
      have hG1 : (1 - c + a) ^ 2 - 1 ≤ -(c - a) := by
        have hfac : (1 - c + a) ^ 2 - 1 = -(c - a) * (2 - (c - a)) := by ring
        have h2 : 1 ≤ 2 - (c - a) := by linarith only [hcle, ha0]
        rw [hfac]
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c - a by linarith only [hac])
        linarith only [this]
      have hM1 : (1 - c + b) ^ 2 - 1 ≤ -(c - a) := by
        have hbc : b ≤ c := le_trans hba hac
        have hfac : (1 - c + b) ^ 2 - 1 = -(c - b) * (2 - (c - b)) := by ring
        have h2 : 1 ≤ 2 - (c - b) := by linarith only [hcle, hb0]
        rw [hfac]
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c - b by linarith only [hbc])
        linarith only [this, hba]
      have hGi : G' - G ≤ -(c - a) * G + 4 * c * vg ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hG1 hG0
        have h2 : 4 * a * (1 - c) * vg ^ 2 ≤ 4 * c * vg ^ 2 :=
          mul_le_mul_of_nonneg_right
            (le_trans (mul_le_of_le_one_right (by linarith only [ha0]) (by linarith only [hc0])) (by linarith only [hac]))
            (sq_nonneg _)
        have heq : G' - G = ((1 - c + a) ^ 2 - 1) * G + 4 * a * (1 - c) * vg ^ 2 := by
          dsimp only [G']; ring
        linarith only [heq, h1, h2]
      have hMi : M' - M ≤ -(c - a) * M + 4 * c * (w ^ 2 / (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hM1 hM0
        have h2 : 4 * b * (1 - c) * w ^ 2 ≤ 4 * c * (w ^ 2 / (n : ℝ)) := by
          have h2a : 4 * b * (1 - c) * w ^ 2 ≤ 4 * b * w ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith only [hb0]) (by linarith only [hc0])) (sq_nonneg _)
          have h2b : 4 * b * w ^ 2 = 4 * a * (w ^ 2 / (n : ℝ)) := by dsimp only [b]; ring
          have h2c : 4 * a * (w ^ 2 / (n : ℝ)) ≤ 4 * c * (w ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hac]) (div_nonneg (sq_nonneg _) hn_pos.le)
          linarith only [h2a, h2b, h2c]
        have heq : M' - M = ((1 - c + b) ^ 2 - 1) * M + 4 * b * (1 - c) * w ^ 2 := by
          dsimp only [M']; ring
        linarith only [heq, h1, h2]
      have hGM_lb : 1 / 2 ≤ G + M := by linarith only [hE_hi]
      have hca : -(c - a) * (G + M) ≤ -η * (lam / 2 - E) := by
        have hca0 : 0 ≤ c - a := by linarith only [hac]
        have h1 := mul_le_mul_of_nonneg_left hGM_lb hca0
        have h2 : (c - a) * (1 / 2) = η * (lam / 2 - E) := by dsimp only [a, c]; ring
        linarith only [h1, h2]
      have hdec_c : 4 * c * (vg ^ 2 + w ^ 2 / (n : ℝ)) ≤ c * ε := by
        have := mul_le_mul_of_nonneg_left hdec hc0; linarith only [this]
      have hsub : lam / 2 - (1 - G' - M') = lam / 2 - E + ((G' - G) + (M' - M)) := by
        dsimp only [E]; ring
      rw [max_eq_right (by linarith only [hE_ge])]
      linarith only [hsub, hGi, hMi, hca, hdec_c]
  have hrhs_nn : 0 ≤ (1 - η) * max 0 (lam / 2 - E) + η * lam * ε :=
    add_nonneg (mul_nonneg (by linarith only [h2η]) (le_max_left _ _))
      (mul_nonneg (mul_nonneg hη.le hlam.le) hε0.le)
  exact max_le hrhs_nn hbound

private lemma scalar_H_step {n : ℕ} (hn : 1 ≤ n)
    {η lam ε_M G M vg w : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (h2η : 2 * η ≤ 1 / 3) (hcle : η * lam ≤ 1 / 12)
    (hεM0 : 0 ≤ ε_M) (hG0 : 0 ≤ G) (hG_lb : 1 / 4 ≤ G) (hG1 : G ≤ 1)
    (hM0 : 0 ≤ M) (hMt : M ≤ ε_M) (hE0 : 0 ≤ 1 - G - M) :
    let E := 1 - G - M
    let a := 2 * η * E
    let b := a / (n : ℝ)
    let c := η * lam
    let G' := (1 - c + a) ^ 2 * G + 4 * a * (1 - c) * vg ^ 2
    let M' := (1 - c + b) ^ 2 * M + 4 * b * (1 - c) * w ^ 2
    max 0 ((1 - G' - M') - lam / 2) ≤ (1 - η) * max 0 (E - lam / 2) + 2 * η * lam * ε_M := by
  intro E a b c G' M'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1mc : 0 ≤ 1 - c := by linarith only [hcle]
  have hc0 : 0 ≤ c := mul_nonneg hη.le hlam.le
  have ha0 : 0 ≤ a := mul_nonneg (by linarith only [hη]) hE0
  have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
  have hM_lb : -2 * c * ε_M ≤ M' - M := by
    have hsq : 1 - 2 * c ≤ (1 - c + b) ^ 2 := by nlinarith only [hb0, sq_nonneg (b - c)]
    have h1 := mul_le_mul_of_nonneg_right hsq hM0
    have h2 : 0 ≤ 4 * b * (1 - c) * w ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith only [hb0]) h1mc) (sq_nonneg _)
    have h3 : -2 * c * ε_M ≤ -2 * c * M := by
      have := mul_le_mul_of_nonneg_left hMt (show 0 ≤ 2 * c by linarith only [hc0])
      linarith only [this]
    dsimp only [M']; linarith only [h1, h2, h3]
  have hbd : (1 - G' - M') - lam / 2 ≤ (1 - η) * max 0 (E - lam / 2) + 2 * c * ε_M := by
    by_cases hE_ge : lam / 2 ≤ E
    · have h1 : 2 * (a - c) ≤ (1 - c + a) ^ 2 - 1 := by nlinarith only [sq_nonneg (a - c)]
      have hG_inc : η * (E - lam / 2) ≤ G' - G := by
        have h1' := mul_le_mul_of_nonneg_right h1 hG0
        have h2 : 0 ≤ 4 * a * (1 - c) * vg ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith only [ha0]) h1mc) (sq_nonneg _)
        have h3 : η * (E - lam / 2) ≤ 2 * (a - c) * G := by
          have hac : 0 ≤ a - c := by dsimp only [a, c]; nlinarith only [hη, hE_ge]
          have := mul_le_mul_of_nonneg_left hG_lb (show 0 ≤ 2 * (a - c) by linarith only [hac])
          have heq : 2 * (a - c) * (1 / 4) = η * (E - lam / 2) := by dsimp only [a, c]; ring
          linarith only [this, heq]
        have heq : G' - G = ((1 - c + a) ^ 2 - 1) * G + 4 * a * (1 - c) * vg ^ 2 := by
          dsimp only [G']; ring
        linarith only [heq, h1', h2, h3]
      have hsub : (1 - G' - M') - lam / 2 = E - lam / 2 - (G' - G) - (M' - M) := by
        dsimp only [E]; ring
      rw [max_eq_right (by linarith only [hE_ge])]
      linarith only [hsub, hG_inc, hM_lb]
    · have h1 : -2 * (c - a) ≤ (1 - c + a) ^ 2 - 1 := by nlinarith only [sq_nonneg (c - a)]
      have hG_inc : -2 * (c - a) * G ≤ G' - G := by
        have h1' := mul_le_mul_of_nonneg_right h1 hG0
        have h2 : 0 ≤ 4 * a * (1 - c) * vg ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith only [ha0]) h1mc) (sq_nonneg _)
        have heq : G' - G = ((1 - c + a) ^ 2 - 1) * G + 4 * a * (1 - c) * vg ^ 2 := by
          dsimp only [G']; ring
        linarith only [heq, h1', h2]
      have hca : 2 * (c - a) * G ≤ lam / 2 - E := by
        have hca0 : 0 ≤ c - a := by dsimp only [a, c]; nlinarith only [hη, hE_ge]
        have h1' := mul_le_mul_of_nonneg_left hG1 (show 0 ≤ 2 * (c - a) by linarith only [hca0])
        have h2 : 2 * (c - a) = 4 * η * (lam / 2 - E) := by dsimp only [a, c]; ring
        have h3 : 4 * η ≤ 1 := by linarith only [h2η]
        have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ lam / 2 - E by linarith only [hE_ge])
        linarith only [h1', h2, h4]
      have hsub : (1 - G' - M') - lam / 2 = E - lam / 2 - (G' - G) - (M' - M) := by
        dsimp only [E]; ring
      have hmax_nn : 0 ≤ (1 - η) * max 0 (E - lam / 2) :=
        mul_nonneg (by linarith only [h2η]) (le_max_left _ _)
      linarith only [hsub, hG_inc, hM_lb, hca, hmax_nn]
  have hrhs_nn : 0 ≤ (1 - η) * max 0 (E - lam / 2) + 2 * η * lam * ε_M :=
    add_nonneg (mul_nonneg (by linarith only [h2η]) (le_max_left _ _))
      (mul_nonneg (by linarith only [mul_pos hη hlam]) hεM0)
  exact max_le hrhs_nn (by dsimp only [c] at hbd; linarith only [hbd])

/-- **D36 Theorem 5 (Phase 3 — Delayed Generalization, Memorization Extinction & Secondary
Train-Loss Drop)**:
After `T_dec` (once `(1 - ηλ)^{2 T_dec}` shrinks `v_g² + w²/n`), proves:
1. `E(t)` recovers and stays `≥ λ/2 - 2λε` for ALL `t ≥ T_rec := max T_mem T_dec + T_r`;
2. The exact ratio `m(t) / u_g(t)` contracts geometrically at rate `ρ_r = 1 - η(n-1)λ/(4n)`,
   driving memorization `M(t) ≤ ε_M` for ALL `t ≥ T_M`;
3. Once `M(t) ≤ ε_M ≤ 1/4`, `G(t) ≥ 1/4` pulls `E(t)` geometrically down from `nλ/2` to
   `λ/2 + 3λε_M`, driving **BOTH** `trainLoss(t) ≤ (1/2)(λ/2 + 3λε_M)²` AND
   `testLoss(t) ≤ (1/2)(λ/2 + (1 + 3λ)ε_M)²` for **ALL `t ≥ T_grok := T_M + T_fin`**! -/
theorem grok_phase3_delayed_generalization {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ ε ε_M : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    (hεM0 : 0 < ε_M) (hεM_le : ε_M ≤ 1 / 4)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem T_dec T_r T_M T_fin : ℕ}
    (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam)
    (hT_dec : 4 * (r₀ ^ 2 + m₀ ^ 2 / (n : ℝ)) * (1 - η * lam) ^ (2 * T_dec) ≤ ε)
    (hT_r : (1 - η) ^ T_r ≤ 2 * ε)
    (hT_rec_le : max T_mem T_dec + T_r ≤ T_M)
    (hT_M : (1 + r₀ ^ 2) * (m₀ / r₀) ^ 2 *
      (1 - η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))) ^ (2 * (T_M - (max T_mem T_dec + T_r))) ≤ ε_M)
    (hT_fin : (1 - η) ^ T_fin * ((n : ℝ) * lam / 2 + 2 * η * lam) ≤ lam * ε_M) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    let T_grok := T_M + T_fin
    ∀ t : ℕ, T_grok ≤ t →
      M t ≤ ε_M ∧
      lam / 2 - 2 * lam * ε ≤ E t ∧
      E t ≤ lam / 2 + 3 * lam * ε_M ∧
      1 - lam / 2 - (1 + 3 * lam) * ε_M ≤ G t ∧
      (1 / 2 : ℝ) * E t ^ 2 ≤ (1 / 2 : ℝ) * (lam / 2 + 3 * lam * ε_M) ^ 2 ∧
      (1 / 2 : ℝ) * (1 - G t) ^ 2 ≤ (1 / 2 : ℝ) * (lam / 2 + (1 + 3 * lam) * ε_M) ^ 2 := by
  intro traj G M E T_grok
  have hinv := grok_wd_global_invariants hn hη hlam hnlam hr₀ hm₀ hstep
  have hp1 := grok_phase1_fast_memorization hn hη hlam hnlam hr₀ hm₀ hstep hT_mem
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2η_le : 2 * η ≤ 1 / 3 := by
    have hnn : 0 ≤ 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by positivity
    nlinarith only [hη, hstep, hnn]
  have hlam_le : lam ≤ 1 / 4 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hn2, hnlam, hlam]
  have hc_le : η * lam ≤ 1 / 12 := by nlinarith only [h2η_le, hlam_le, hη, hlam]
  have hc_pos : 0 < η * lam := mul_pos hη hlam
  set T_rec := max T_mem T_dec + T_r
  have hΔ_step : ∀ t : ℕ, max T_mem T_dec ≤ t →
      max 0 (lam / 2 - E (t + 1)) ≤ (1 - η) * max 0 (lam / 2 - E t) + η * lam * ε := fun t ht => by
    rcases hinv t with ⟨_, hvg0, _, hvg_dec, _, hw0, _, hw_dec, hG0, _, hM0, _, hE0, _, _, _, _⟩
    have hEt_hi : E t ≤ 1 / 2 := by
      have h1 := hp1 t (le_trans (le_max_left _ _) ht)
      have h2 : 2 * η * lam ≤ 1 / 6 := by linarith only [hc_le]
      linarith only [h1, hnlam, h2]
    have h1mc_pow : (1 - η * lam) ^ t ≤ 1 := pow_le_one₀ (by linarith only [hc_le]) (by linarith only [hc_pos])
    have hvg_r : (traj t).2.1 ≤ r₀ := le_trans hvg_dec (mul_le_of_le_one_right hr₀.le h1mc_pow)
    have hw_m0 : (traj t).2.2.2 ≤ m₀ := le_trans hw_dec (mul_le_of_le_one_right hm₀.le h1mc_pow)
    have hdec_t : 4 * ((traj t).2.1 ^ 2 + (traj t).2.2.2 ^ 2 / (n : ℝ)) ≤ ε := by
      have htD : T_dec ≤ t := le_trans (le_max_right _ _) ht
      have hpowD : (1 - η * lam) ^ t ≤ (1 - η * lam) ^ T_dec :=
        pow_le_pow_of_le_one (by linarith only [hc_le]) (by linarith only [hc_pos]) htD
      have hvg2 : (traj t).2.1 ^ 2 ≤ r₀ ^ 2 * (1 - η * lam) ^ (2 * T_dec) := by
        have h1 := pow_le_pow_left₀ hvg0 (le_trans hvg_dec (mul_le_mul_of_nonneg_left hpowD hr₀.le)) 2
        rwa [mul_pow, ← pow_mul, mul_comm T_dec 2] at h1
      have hw2 : (traj t).2.2.2 ^ 2 ≤ m₀ ^ 2 * (1 - η * lam) ^ (2 * T_dec) := by
        have h1 := pow_le_pow_left₀ hw0 (le_trans hw_dec (mul_le_mul_of_nonneg_left hpowD hm₀.le)) 2
        rwa [mul_pow, ← pow_mul, mul_comm T_dec 2] at h1
      have hwdiv : (traj t).2.2.2 ^ 2 / (n : ℝ) ≤ m₀ ^ 2 / (n : ℝ) * (1 - η * lam) ^ (2 * T_dec) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hw2 hn_pos.le
      have hsum4 := mul_le_mul_of_nonneg_left (add_le_add hvg2 hwdiv) (by norm_num : (0 : ℝ) ≤ 4)
      have hfac4 : 4 * (r₀ ^ 2 * (1 - η * lam) ^ (2 * T_dec) +
          m₀ ^ 2 / (n : ℝ) * (1 - η * lam) ^ (2 * T_dec)) =
          4 * (r₀ ^ 2 + m₀ ^ 2 / (n : ℝ)) * (1 - η * lam) ^ (2 * T_dec) := by ring
      linarith only [hsum4, hfac4, hT_dec]
    have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) :=
      Function.iterate_succ_apply' _ _ _
    have hG_next : G (t + 1) = (1 - η * lam + 2 * η * E t) ^ 2 * G t +
        4 * (2 * η * E t) * (1 - η * lam) * (traj t).2.1 ^ 2 := by
      have := grokRed_G_step n η lam (traj t)
      dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
    have hM_next : M (t + 1) = (1 - η * lam + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
        4 * (2 * η * E t / (n : ℝ)) * (1 - η * lam) * (traj t).2.2.2 ^ 2 := by
      have := grokRed_M_step n η lam (traj t)
      dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
    have hE_next : E (t + 1) = 1 - G (t + 1) - M (t + 1) := rfl
    rw [hE_next, hG_next, hM_next]
    exact scalar_delta_step hn hη hlam h2η_le hc_le hstep hε0 hvg0 hvg_r hw0 hw_m0 hdec_t
      hG0 hM0 hE0 hEt_hi
  have hE_rec : ∀ t : ℕ, T_rec ≤ t → lam / 2 - 2 * lam * ε ≤ E t := by
    set T0 := max T_mem T_dec
    have hgeom : ∀ k : ℕ,
        max 0 (lam / 2 - E (T0 + k)) ≤ (1 - η) ^ k * (lam / 2) + lam * ε := fun k => by
      induction k with
      | zero =>
          simp only [Nat.add_zero, pow_zero, one_mul]
          have h0 : 0 ≤ E T0 := (hinv T0).2.2.2.2.2.2.2.2.2.2.2.2.1
          have hm : max 0 (lam / 2 - E T0) ≤ lam / 2 :=
            max_le (by linarith only [hlam]) (by linarith only [h0])
          linarith only [hm, mul_nonneg hlam.le hε0.le]
      | succ k ih =>
          rw [← Nat.add_assoc]
          have hs := hΔ_step (T0 + k) (Nat.le_add_right T0 k)
          have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - η by linarith only [h2η_le])
          have hrew : (1 - η) * ((1 - η) ^ k * (lam / 2) + lam * ε) + η * lam * ε =
              (1 - η) ^ (k + 1) * (lam / 2) + lam * ε := by rw [pow_succ']; ring
          linarith only [hs, hmul, hrew]
    have hstay : ∀ k : ℕ, max 0 (lam / 2 - E (T_rec + k)) ≤ 2 * lam * ε := fun k => by
      induction k with
      | zero =>
          simp only [Nat.add_zero]
          have hle : T0 + T_r ≤ T_rec := by simp only [T0, T_rec]; omega
          have hstep_from : ∀ j : ℕ, max 0 (lam / 2 - E (T0 + T_r + j)) ≤ 2 * lam * ε := fun j => by
            induction j with
            | zero =>
                simp only [Nat.add_zero]
                have h1 := hgeom T_r
                have h2 := mul_le_mul_of_nonneg_right hT_r (show 0 ≤ lam / 2 by linarith only [hlam])
                linarith only [h1, h2]
            | succ j ihj =>
                rw [← Nat.add_assoc]
                have hs := hΔ_step (T0 + T_r + j) (by omega)
                have hmul := mul_le_mul_of_nonneg_left ihj (show 0 ≤ 1 - η by linarith only [h2η_le])
                have hnn : 0 ≤ η * lam * ε := mul_nonneg (mul_nonneg hη.le hlam.le) hε0.le
                linarith only [hs, hmul, hnn]
          have := hstep_from (T_rec - (T0 + T_r))
          rwa [Nat.add_sub_cancel' hle] at this
      | succ k ihk =>
          rw [← Nat.add_assoc]
          have hs := hΔ_step (T_rec + k) (by omega)
          have hmul := mul_le_mul_of_nonneg_left ihk (show 0 ≤ 1 - η by linarith only [h2η_le])
          have hnn : 0 ≤ η * lam * ε := mul_nonneg (mul_nonneg hη.le hlam.le) hε0.le
          linarith only [hs, hmul, hnn]
    intro t ht
    have h1 := hstay (t - T_rec)
    rw [Nat.add_sub_cancel' ht] at h1
    have h2 := le_trans (le_max_right 0 (lam / 2 - E t)) h1
    linarith only [h2]
  set ρr : ℝ := 1 - η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hρr_nn : 0 ≤ ρr := by
    have h1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith only [hn1_r])
    have h2 : η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) =
        (η * lam / 4) * (((n : ℝ) - 1) / (n : ℝ)) := by ring
    have h3 : (η * lam / 4) * (((n : ℝ) - 1) / (n : ℝ)) ≤ η * lam / 4 :=
      mul_le_of_le_one_right (by linarith only [hc_pos]) h1
    dsimp only [ρr]; linarith only [h2, h3, hc_le]
  have hρr_le1 : ρr ≤ 1 := by
    have : 0 ≤ η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) :=
      div_nonneg (mul_nonneg (mul_nonneg hη.le (by linarith only [hn1_r])) hlam.le) (by linarith only [hn_pos])
    dsimp only [ρr]; linarith only [this]
  have hratio_decay : ∀ k : ℕ,
      (traj (T_rec + k)).2.2.1 ≤ (m₀ / r₀) * ρr ^ k * (traj (T_rec + k)).1 := fun k => by
    induction k with
    | zero =>
        simp only [Nat.add_zero, pow_zero, mul_one]
        have hr := (hinv T_rec).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]; linarith only [hr]
    | succ k ih =>
        rw [← Nat.add_assoc]
        rcases hinv (T_rec + k) with ⟨hug_p, _, _, _, _, _, _, _, _, _, _, _, hE0, hE1, _, _, _⟩
        have hEk := hE_rec (T_rec + k) (Nat.le_add_right T_rec k)
        have hEk_lb : lam / 4 ≤ E (T_rec + k) := by
          have := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 2 * lam by linarith only [hlam])
          linarith only [hEk, this]
        have hstep_eq : traj (T_rec + k + 1) = grokRedStep n η lam (traj (T_rec + k)) :=
          Function.iterate_succ_apply' _ _ _
        set a := 2 * η * E (T_rec + k); set b := a / (n : ℝ); set c := η * lam
        have hm_eq : (traj (T_rec + k + 1)).2.2.1 = (traj (T_rec + k)).2.2.1 * (1 - c + b) := by
          rw [hstep_eq]; simp only [grokRedStep]; dsimp only [b, a, c, E, G, M]; ring
        have hug_eq : (traj (T_rec + k + 1)).1 = (traj (T_rec + k)).1 * (1 - c + a) := by
          rw [hstep_eq]; simp only [grokRedStep]; dsimp only [a, c, E, G, M]; ring
        have hfac : 1 - c + b ≤ ρr * (1 - c + a) := by
          have ha_le : a ≤ 1 / 3 := by
            have := mul_le_mul h2η_le hE1 hE0 (by norm_num); linarith only [this]
          have hden_le : 1 - c + a ≤ 2 := by linarith only [hc_pos, ha_le]
          have hdiff : η * ((n : ℝ) - 1) * lam / (2 * (n : ℝ)) ≤ a - b := by
            have h1 : a - b = 2 * η * E (T_rec + k) * (((n : ℝ) - 1) / (n : ℝ)) := by
              dsimp only [b, a]; field_simp [hn_pos.ne'] <;> ring
            have hn_frac : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith only [hn1_r]) hn_pos.le
            have h2 : 2 * η * (lam / 4) * (((n : ℝ) - 1) / (n : ℝ)) ≤
                2 * η * E (T_rec + k) * (((n : ℝ) - 1) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hEk_lb (by linarith only [hη])) hn_frac
            have h3 : η * ((n : ℝ) - 1) * lam / (2 * (n : ℝ)) =
                2 * η * (lam / 4) * (((n : ℝ) - 1) / (n : ℝ)) := by ring
            linarith only [h1, h2, h3]
          have hnn : 0 ≤ η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) :=
            div_nonneg (mul_nonneg (mul_nonneg hη.le (by linarith only [hn1_r])) hlam.le) (by linarith only [hn_pos])
          have hstep1 := mul_le_mul_of_nonneg_left hden_le hnn
          have heq : η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) * 2 =
              η * ((n : ℝ) - 1) * lam / (2 * (n : ℝ)) := by ring
          dsimp only [ρr]; linarith only [hstep1, heq, hdiff]
        rw [hm_eq, hug_eq, pow_succ]
        have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (by linarith only [hη]) hE0) hn_pos.le
        have hpos_m : 0 ≤ (m₀ / r₀) * ρr ^ k := mul_nonneg (div_nonneg hm₀.le hr₀.le) (pow_nonneg hρr_nn k)
        calc (traj (T_rec + k)).2.2.1 * (1 - c + b)
            ≤ ((m₀ / r₀) * ρr ^ k * (traj (T_rec + k)).1) * (ρr * (1 - c + a)) :=
              mul_le_mul ih hfac (by linarith only [hc_le, hb0]) (mul_nonneg hpos_m hug_p.le)
          _ = (m₀ / r₀) * (ρr ^ k * ρr) * ((traj (T_rec + k)).1 * (1 - c + a)) := by ring
  have hM_small : ∀ t : ℕ, T_M ≤ t → M t ≤ ε_M := fun t ht => by
    have ht_rec : T_rec ≤ t := le_trans hT_rec_le ht
    have h1 := hratio_decay (t - T_rec)
    rw [Nat.add_sub_cancel' ht_rec] at h1
    rcases hinv t with ⟨_, _, _, _, hm_p, _, _, _, _, _, _, _, _, _, hug_sq, _, _⟩
    have hsq := pow_le_pow_left₀ hm_p.le h1 2
    have hpow_le := pow_le_pow_of_le_one hρr_nn hρr_le1 (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right ht T_rec))
    have hMt_le : M t ≤ (traj t).2.2.1 ^ 2 := by dsimp only [M]; linarith only [sq_nonneg (traj t).2.2.2]
    calc M t ≤ (m₀ / r₀) ^ 2 * ρr ^ (2 * (t - T_rec)) * (traj t).1 ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (t - T_rec) 2] at hsq; linarith only [hMt_le, hsq]
      _ ≤ (m₀ / r₀) ^ 2 * ρr ^ (2 * (T_M - T_rec)) * (1 + r₀ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)) hug_sq
              (sq_nonneg _) (mul_nonneg (sq_nonneg _) (pow_nonneg hρr_nn _))
      _ = (1 + r₀ ^ 2) * (m₀ / r₀) ^ 2 * ρr ^ (2 * (T_M - T_rec)) := by ring
      _ ≤ ε_M := hT_M
  have hH_step : ∀ t : ℕ, T_M ≤ t →
      max 0 (E (t + 1) - lam / 2) ≤ (1 - η) * max 0 (E t - lam / 2) + 2 * η * lam * ε_M :=
    fun t ht => by
      rcases hinv t with ⟨_, _, _, _, _, _, _, _, hG0, hG1, hM0, _, hE0, _, _, _, _⟩
      have hMt := hM_small t ht
      have hEt_hi : E t ≤ 1 / 2 := by
        have h1 := hp1 t (le_trans (le_trans (le_max_left _ _) hT_rec_le) ht)
        have h2 : 2 * η * lam ≤ 1 / 6 := by linarith only [hc_le]
        linarith only [h1, hnlam, h2]
      have hGt_lb : 1 / 4 ≤ G t := by dsimp only [E] at hEt_hi; linarith only [hEt_hi, hMt, hεM_le]
      have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) :=
        Function.iterate_succ_apply' _ _ _
      have hG_next : G (t + 1) = (1 - η * lam + 2 * η * E t) ^ 2 * G t +
          4 * (2 * η * E t) * (1 - η * lam) * (traj t).2.1 ^ 2 := by
        have := grokRed_G_step n η lam (traj t)
        dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
      have hM_next : M (t + 1) = (1 - η * lam + 2 * η * E t / (n : ℝ)) ^ 2 * M t +
          4 * (2 * η * E t / (n : ℝ)) * (1 - η * lam) * (traj t).2.2.2 ^ 2 := by
        have := grokRed_M_step n η lam (traj t)
        dsimp only [G, M, E] at this ⊢; rw [hstep_eq]; exact this
      have hE_next : E (t + 1) = 1 - G (t + 1) - M (t + 1) := rfl
      rw [hE_next, hG_next, hM_next]
      exact scalar_H_step hn1 hη hlam h2η_le hc_le hεM0.le hG0 hGt_lb hG1 hM0 hMt hE0
  have hH_decay : ∀ k : ℕ,
      max 0 (E (T_M + k) - lam / 2) ≤
        (1 - η) ^ k * ((n : ℝ) * lam / 2 + 2 * η * lam) + 2 * lam * ε_M := fun k => by
    induction k with
    | zero =>
        simp only [Nat.add_zero, pow_zero, one_mul]
        have hE0 := hp1 T_M (le_trans (le_max_left _ _) hT_rec_le)
        have hnn : 0 ≤ (n : ℝ) * lam / 2 + 2 * η * lam :=
          add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hlam.le) (by norm_num))
            (by linarith only [hc_pos])
        have hm : max 0 (E T_M - lam / 2) ≤ (n : ℝ) * lam / 2 + 2 * η * lam :=
          max_le hnn (by linarith only [hE0, hlam])
        linarith only [hm, mul_nonneg (show 0 ≤ 2 * lam by linarith only [hlam]) hεM0.le]
    | succ k ih =>
        rw [← Nat.add_assoc]
        have hs := hH_step (T_M + k) (Nat.le_add_right T_M k)
        have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - η by linarith only [h2η_le])
        have hrew : (1 - η) * ((1 - η) ^ k * ((n : ℝ) * lam / 2 + 2 * η * lam) + 2 * lam * ε_M) +
            2 * η * lam * ε_M =
            (1 - η) ^ (k + 1) * ((n : ℝ) * lam / 2 + 2 * η * lam) + 2 * lam * ε_M := by
          rw [pow_succ']; ring
        linarith only [hs, hmul, hrew]
  have hE_hi_all : ∀ k : ℕ, E (T_grok + k) ≤ lam / 2 + 3 * lam * ε_M := fun k => by
    induction k with
    | zero =>
        simp only [Nat.add_zero, T_grok]
        have h1 := hH_decay T_fin
        have h2 := le_max_right 0 (E (T_M + T_fin) - lam / 2)
        linarith only [h1, h2, hT_fin]
    | succ k ih =>
        rw [← Nat.add_assoc]
        have hs := hH_step (T_grok + k) (by omega)
        have hmax : max 0 (E (T_grok + k) - lam / 2) ≤ 3 * lam * ε_M :=
          max_le (mul_nonneg (by linarith only [hlam]) hεM0.le) (by linarith only [ih])
        have hmul := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 1 - η by linarith only [h2η_le])
        have h2 := le_max_right 0 (E (T_grok + k + 1) - lam / 2)
        have hnn : 0 ≤ η * lam * ε_M := mul_nonneg (mul_nonneg hη.le hlam.le) hεM0.le
        linarith only [hs, hmul, h2, hnn]
  intro t ht
  rcases hinv t with ⟨_, _, _, _, _, _, _, _, _, hG1, _, _, hE_nn, _, _, _, _⟩
  have hMt := hM_small t (by omega)
  have hElo := hE_rec t (by omega)
  have hEhi : E t ≤ lam / 2 + 3 * lam * ε_M := by
    have := hE_hi_all (t - T_grok); rwa [Nat.add_sub_cancel' ht] at this
  have hGlo : 1 - lam / 2 - (1 + 3 * lam) * ε_M ≤ G t := by
    dsimp only [E] at hEhi; linarith only [hEhi, hMt]
  have h1mG_nn : 0 ≤ 1 - G t := by linarith only [hG1]
  refine ⟨hMt, hElo, hEhi, hGlo, ?_, ?_⟩
  · have := pow_le_pow_left₀ hE_nn hEhi 2; linarith only [this]
  · have := pow_le_pow_left₀ h1mG_nn (by linarith only [hGlo] : 1 - G t ≤ lam / 2 + (1 + 3 * lam) * ε_M) 2
    linarith only [this]

/-! ### 5. Concrete Modular-Parity / XOR Instantiations & Numerical Grokking Witness -/

/-- Modular addition parity feature `φ(a, b) = (-1)^(a + b)` on `ZMod (2 * k) × ZMod (2 * k)`. -/
def modParityFeature (k : ℕ) (x : ZMod (2 * k) × ZMod (2 * k)) : ℝ :=
  if (x.1.val + x.2.val) % 2 = 0 then 1 else -1

lemma modParityFeature_sq (k : ℕ) (x : ZMod (2 * k) × ZMod (2 * k)) :
    modParityFeature k x ^ 2 = 1 := by
  unfold modParityFeature; split_ifs <;> norm_num

/-- Two-bit XOR parity feature `φ(x) = sgn(x_p) sgn(x_q)` on `Fin d → Bool`. -/
def xorPairFeature {d : ℕ} (p q : Fin d) (x : Fin d → Bool) : ℝ :=
  (if x p then (1 : ℝ) else -1) * (if x q then (1 : ℝ) else -1)

lemma xorPairFeature_sq {d : ℕ} (p q : Fin d) (x : Fin d → Bool) :
    xorPairFeature p q x ^ 2 = 1 := by
  unfold xorPairFeature; cases x p <;> cases x q <;> norm_num

/-- **D36 Concrete Witness (`n = 10, η = 1/20, m₀ = 4, r₀ = 10⁻¹²`, `λ = 0` vs `λ = 1/50`)**:
1. **No Weight Decay (`λ = 0`)**: By `t = 18`, `trainLoss(18) < 1/1000`, yet for **ALL `t : ℕ`**,
   `testLoss(t) > 49/100` (memorizes immediately, NEVER generalizes!);
2. **With Weight Decay (`λ = 1/50`)**:
   - **Fast memorization + permanent near-zero train loss**: `∀ t ≥ 18, trainLoss(t) < 6/1000`;
   - **Long memorization plateau (`111×` longer than `T_mem = 18`!)**:
     `∀ t ∈ [18, 2000], testLoss(t) > 49/100`;
   - **Delayed Grokking + memorization extinction**: `∃ T_grok, ∀ t ≥ T_grok,
     M(t) ≤ 1/1000 ∧ trainLoss(t) < 1/1000 ∧ testLoss(t) < 1/1000`! -/
theorem d36_grokking_witness :
    let r0 : ℝ := 1 / 10 ^ 12
    let traj0 := fun t => (grokRedStep 10 (1 / 20) 0)^[t] (r0, r0, 4, 4)
    let trajW := fun t => (grokRedStep 10 (1 / 20) (1 / 50))^[t] (r0, r0, 4, 4)
    let G := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => (tr t).1 ^ 2 - (tr t).2.1 ^ 2
    let M := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => (tr t).2.2.1 ^ 2 - (tr t).2.2.2 ^ 2
    let E := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => 1 - G tr t - M tr t
    ((1 / 2 : ℝ) * E traj0 18 ^ 2 < 1 / 1000 ∧
      ∀ t : ℕ, (49 / 100 : ℝ) < (1 / 2 : ℝ) * (1 - G traj0 t) ^ 2) ∧
    ((∀ t : ℕ, 18 ≤ t → (1 / 2 : ℝ) * E trajW t ^ 2 < 6 / 1000) ∧
      (∀ t : ℕ, 18 ≤ t → t ≤ 2000 → (49 / 100 : ℝ) < (1 / 2 : ℝ) * (1 - G trajW t) ^ 2) ∧
      (∃ T_grok : ℕ, ∀ t : ℕ, T_grok ≤ t →
        M trajW t ≤ 1 / 1000 ∧
        (1 / 2 : ℝ) * E trajW t ^ 2 < 1 / 1000 ∧
        (1 / 2 : ℝ) * (1 - G trajW t) ^ 2 < 1 / 1000)) := by
  intro r0 traj0 trajW G M E
  have hstep : 2 * (1 / 20 : ℝ) * (3 + 4 * r0 ^ 2 +
      (3 + 4 * (4 : ℝ) ^ 2) / (10 : ℝ)) ≤ 1 := by simp only [r0]; norm_num
  have hT_mem : (1 - 4 * (1 / 20 : ℝ) * (4 : ℝ) ^ 2 / (10 : ℝ)) ^ 18 ≤
      2 * (1 / 20 : ℝ) * (1 / 50 : ℝ) := by
    have h1 : (1 - 4 * (1 / 20 : ℝ) * (4 : ℝ) ^ 2 / (10 : ℝ)) = 17 / 25 := by norm_num
    rw [h1]
    have hpow3 : (17 / 25 : ℝ) ^ 3 ≤ 1 / 3 := by norm_num
    calc (17 / 25 : ℝ) ^ 18 = ((17 / 25 : ℝ) ^ 3) ^ 6 := by rw [← pow_mul]
      _ ≤ (1 / 3 : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hpow3 6
      _ ≤ 2 * (1 / 20 : ℝ) * (1 / 50 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := grok_no_wd_never_generalizes (n := 10) (by norm_num) (η := 1 / 20)
      (r₀ := r0) (m₀ := 4) (by norm_num) (by simp [r0]) (by norm_num) hstep
      (by simp only [r0]; norm_num)
    refine ⟨?_, fun t => ?_⟩
    · have hE18 : E traj0 18 ≤ (1 - 4 * (1 / 20 : ℝ) * (4 : ℝ) ^ 2 / (10 : ℝ)) ^ 18 := h0.2.1 18
      have hE0 : 0 ≤ E traj0 18 := (h0.1 18).1
      have hpow : (1 - 4 * (1 / 20 : ℝ) * (4 : ℝ) ^ 2 / (10 : ℝ)) ^ 18 ≤ 1 / 500 := by linarith only [hT_mem]
      nlinarith only [hE18, hE0, hpow]
    · have ht := h0.2.2.2.2 t
      have ht' : (1 / 2 : ℝ) * (1 - r0 ^ 2 * (1 + 1 / (4 : ℝ) ^ 2) ^ 10) ^ 2 ≤
          (1 / 2 : ℝ) * (1 - G traj0 t) ^ 2 := ht
      have hnum : (49 / 100 : ℝ) < (1 / 2 : ℝ) * (1 - r0 ^ 2 * (1 + 1 / (4 : ℝ) ^ 2) ^ 10) ^ 2 := by
        simp only [r0]; norm_num
      linarith only [ht', hnum]
  · intro t ht
    have h1 : E trajW t ≤ (10 : ℝ) * (1 / 50) / 2 + 2 * (1 / 20) * (1 / 50) :=
      grok_phase1_fast_memorization (n := 10) (by norm_num) (η := 1 / 20) (lam := 1 / 50)
        (r₀ := r0) (m₀ := 4) (by norm_num) (by norm_num) (by norm_num) (by simp [r0])
        (by norm_num) hstep hT_mem t ht
    have h0 : 0 ≤ E trajW t :=
      (grok_wd_global_invariants (n := 10) (by norm_num) (η := 1 / 20) (lam := 1 / 50)
        (r₀ := r0) (m₀ := 4) (by norm_num) (by norm_num) (by norm_num) (by simp [r0])
        (by norm_num) hstep t).2.2.2.2.2.2.2.2.2.2.2.2.1
    nlinarith only [h1, h0]
  · have hplat : r0 ^ 2 * (1 + 2 * (1 / 20 : ℝ)) ^ (2 * 18) *
        (1 + (1 / 20 : ℝ) * ((10 : ℝ) - 1) * (1 / 50 : ℝ) +
          4 * (1 / 20 : ℝ) ^ 2 * (1 / 50 : ℝ)) ^ (2 * (2000 - 18)) ≤ 1 / 100 := by
      have hp1 : (1 + 2 * (1 / 20 : ℝ)) ^ (2 * 18) ≤ 64 := by
        have h6 : (11 / 10 : ℝ) ^ 6 ≤ 2 := by norm_num
        rw [show (1 + 2 * (1 / 20 : ℝ)) = 11 / 10 by norm_num, show 2 * 18 = 6 * 6 by norm_num, pow_mul]
        calc ((11 / 10 : ℝ) ^ 6) ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) h6 6
          _ = 64 := by norm_num
      have hp2 : (1 + (1 / 20 : ℝ) * ((10 : ℝ) - 1) * (1 / 50 : ℝ) +
          4 * (1 / 20 : ℝ) ^ 2 * (1 / 50 : ℝ)) ^ (2 * (2000 - 18)) ≤ 10 ^ 19 := by
        have hbase : 1 + (1 / 20 : ℝ) * ((10 : ℝ) - 1) * (1 / 50 : ℝ) +
            4 * (1 / 20 : ℝ) ^ 2 * (1 / 50 : ℝ) ≤ 101 / 100 := by norm_num
        have h67 : (101 / 100 : ℝ) ^ 67 ≤ 2 := by norm_num
        have h2_60 : (2 : ℝ) ^ 60 ≤ 10 ^ 19 := by norm_num
        calc _ ≤ (101 / 100 : ℝ) ^ (2 * (2000 - 18)) := pow_le_pow_left₀ (by norm_num) hbase _
          _ ≤ (101 / 100 : ℝ) ^ (67 * 60) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ = ((101 / 100 : ℝ) ^ 67) ^ 60 := by rw [pow_mul]
          _ ≤ (2 : ℝ) ^ 60 := pow_le_pow_left₀ (by norm_num) h67 60
          _ ≤ 10 ^ 19 := h2_60
      calc r0 ^ 2 * (1 + 2 * (1 / 20 : ℝ)) ^ (2 * 18) *
            (1 + (1 / 20 : ℝ) * ((10 : ℝ) - 1) * (1 / 50 : ℝ) +
              4 * (1 / 20 : ℝ) ^ 2 * (1 / 50 : ℝ)) ^ (2 * (2000 - 18))
          ≤ r0 ^ 2 * 64 * 10 ^ 19 := by
              have h1 : r0 ^ 2 * (1 + 2 * (1 / 20 : ℝ)) ^ (2 * 18) ≤ r0 ^ 2 * 64 :=
                mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
              exact mul_le_mul h1 hp2 (by positivity) (by positivity)
        _ ≤ 1 / 100 := by simp only [r0]; norm_num
    intro t ht1 ht2
    have h2 : (1 / 2 : ℝ) * (1 - 1 / 100) ^ 2 ≤ (1 / 2 : ℝ) * (1 - G trajW t) ^ 2 :=
      (grok_phase2_plateau (n := 10) (by norm_num) (η := 1 / 20) (lam := 1 / 50)
        (r₀ := r0) (m₀ := 4) (δ_te := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
        (by simp [r0]) (by norm_num) (by norm_num) hstep (T_mem := 18) (T_plat := 2000) hT_mem hplat t ht1 ht2).2.2
    exact lt_of_lt_of_le (by norm_num) h2
  · have hex_dec : ∃ T_dec : ℕ,
        4 * (r0 ^ 2 + (4 : ℝ) ^ 2 / (10 : ℝ)) *
          (1 - (1 / 20 : ℝ) * (1 / 50 : ℝ)) ^ (2 * T_dec) ≤ 1 / 8 := by
      have hpos : (0 : ℝ) < 4 * (r0 ^ 2 + (4 : ℝ) ^ 2 / (10 : ℝ)) := by positivity
      rcases exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 8) hpos)
        (by norm_num : (1 - (1 / 20 : ℝ) * (1 / 50 : ℝ)) ^ 2 < 1) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [pow_mul]
      have := (lt_div_iff₀' hpos).mp hk
      linarith
    rcases hex_dec with ⟨T_dec, hT_dec⟩
    rcases exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 2 * (1 / 8))
      (by norm_num : (1 - (1 / 20 : ℝ)) < 1) with ⟨T_r, hT_r⟩
    set T_rec := max 18 T_dec + T_r
    have hposM : (0 : ℝ) < (1 + r0 ^ 2) * ((4 : ℝ) / r0) ^ 2 := by simp only [r0]; positivity
    rcases exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 1000) hposM)
      (by norm_num : (1 - (1 / 20 : ℝ) * ((10 : ℝ) - 1) * (1 / 50 : ℝ) / (4 * (10 : ℝ))) ^ 2 < 1)
      with ⟨kM, hkM⟩
    set T_M := T_rec + kM
    have hT_M : (1 + r0 ^ 2) * ((4 : ℝ) / r0) ^ 2 *
        (1 - (1 / 20 : ℝ) * ((10 : ℝ) - 1) * (1 / 50 : ℝ) / (4 * (10 : ℝ))) ^ (2 * (T_M - T_rec)) ≤
        1 / 1000 := by
      have hsub : T_M - T_rec = kM := Nat.add_sub_cancel_left T_rec kM
      rw [hsub, pow_mul]
      have := (lt_div_iff₀' hposM).mp hkM
      linarith
    have hposF : (0 : ℝ) < (10 : ℝ) * (1 / 50) / 2 + 2 * (1 / 20) * (1 / 50) := by norm_num
    rcases exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < (1 / 50) * (1 / 1000)) hposF)
      (by norm_num : (1 - (1 / 20 : ℝ)) < 1) with ⟨T_fin, hT_fin⟩
    have hT_fin' : (1 - (1 / 20 : ℝ)) ^ T_fin *
        ((10 : ℝ) * (1 / 50) / 2 + 2 * (1 / 20) * (1 / 50)) ≤ (1 / 50) * (1 / 1000) :=
      ((lt_div_iff₀ hposF).mp hT_fin).le
    have h3 := grok_phase3_delayed_generalization (n := 10) (by norm_num)
      (η := 1 / 20) (lam := 1 / 50) (r₀ := r0) (m₀ := 4) (ε := 1 / 8) (ε_M := 1 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by simp [r0]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hstep
      (T_mem := 18) (T_dec := T_dec) (T_r := T_r) (T_M := T_M) (T_fin := T_fin)
      hT_mem hT_dec hT_r.le (Nat.le_add_right _ _) hT_M hT_fin'
    refine ⟨T_M + T_fin, fun t ht => ?_⟩
    have ht3 := h3 t ht
    have hM' : M trajW t ≤ 1 / 1000 := ht3.1
    have htr' : (1 / 2 : ℝ) * E trajW t ^ 2 ≤ (1 / 2 : ℝ) * (1 / 50 / 2 + 3 * (1 / 50) * (1 / 1000)) ^ 2 :=
      ht3.2.2.2.2.1
    have hte' : (1 / 2 : ℝ) * (1 - G trajW t) ^ 2 ≤ (1 / 2 : ℝ) * (1 / 50 / 2 + (1 + 3 * (1 / 50)) * (1 / 1000)) ^ 2 :=
      ht3.2.2.2.2.2
    refine ⟨hM', lt_of_le_of_lt htr' (by norm_num), lt_of_le_of_lt hte' (by norm_num)⟩

/-- **D36 Full `22`-Parameter `ZMod 4 × ZMod 4` Modular-Parity Sign-Gauge Witness**:
Connects `grokFullGD_sign_gauge_reduction` directly to `modParityFeature 2` on `10` distinct
pairs in `ZMod 4 × ZMod 4` and a held-out test pair `(3, 3)`, proving exact loss equivalence
from the **label-agnostic** initialization `(r₀, r₀, 4, 4)` under target sign `s = -1`! -/
theorem d36_zmod4_gauge_witness (t : ℕ) :
    let xTr : Fin 10 → ZMod 4 × ZMod 4 :=
      ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1)]
    let xTe : ZMod 4 × ZMod 4 := (3, 3)
    let r0 : ℝ := 1 / 10 ^ 12
    let yTr : Fin 10 → ℝ := fun i => -1 * modParityFeature 2 (xTr i)
    let init : GrokParams 10 := ⟨r0, r0, fun _ => 4, fun _ => 4⟩
    let full := (grokFullStep (modParityFeature 2) xTr yTr (1 / 20) (1 / 50))^[t] init
    let red := (grokRedStep 10 (1 / 20) (1 / 50))^[t] (r0, r0, 4, 4)
    grokTestLoss (modParityFeature 2) xTr xTe (-1 * modParityFeature 2 xTe) full =
      (1 / 2 : ℝ) * (1 - (red.1 ^ 2 - red.2.1 ^ 2)) ^ 2 := by
  intro xTr xTe r0 yTr init full red
  have hinj : Function.Injective xTr := by decide
  have hdisj : ∀ i : Fin 10, xTe ≠ xTr i := by decide
  have hinit : init = signGauge (modParityFeature 2) xTr (-1) (r0, r0, 4, 4) := by
    ext <;> simp [init, signGauge]
  have h := (grokFullGD_sign_gauge_reduction (by norm_num) (modParityFeature 2)
    (modParityFeature_sq 2) xTr hinj xTe hdisj (Or.inr rfl) (1 / 20) (1 / 50)
    (r0, r0, 4, 4)).2.2 t
  simpa only [full, red, yTr, hinit] using h

end TheoryLab.NNSubRiemannian.D36
