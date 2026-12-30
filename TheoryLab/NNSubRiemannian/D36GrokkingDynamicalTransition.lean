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
    simpa using (((hsq.sub_const (θ.v i ^ 2)).const_add _).sub_const (yTr i))
  have hres2 := (hasDerivAt_pow 2 ((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (θ.u i ^ 2 - θ.v i ^ 2) - yTr i)).comp
    (θ.u i) hres
  have htr := (hres2.add_const _).const_mul (1 / (2 * (n : ℝ)))
  have hreg := (((hsq.add_const (θ.v i ^ 2)).add_const _).const_add (θ.ug ^ 2 + θ.vg ^ 2)).const_mul (lam / 2)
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
    simpa using ((((hasDerivAt_const (θ.v i) (θ.u i ^ 2)).sub hsq).const_add _).sub_const (yTr i))
  have hres2 := (hasDerivAt_pow 2 ((θ.ug ^ 2 - θ.vg ^ 2) * φ (xTr i) + (θ.u i ^ 2 - θ.v i ^ 2) - yTr i)).comp
    (θ.v i) hres
  have htr := (hres2.add_const _).const_mul (1 / (2 * (n : ℝ)))
  have hreg := ((((hasDerivAt_const (θ.v i) (θ.u i ^ 2)).add hsq).add_const _).const_add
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
      · change (signGauge φ xTr 1 (ug, vg, m, w)).ug -
            η * ((2 / (n : ℝ)) * (∑ i, (grokNet φ xTr (signGauge φ xTr 1 (ug, vg, m, w)) (xTr i) - yTr i) * φ (xTr i)) *
              (signGauge φ xTr 1 (ug, vg, m, w)).ug + lam * (signGauge φ xTr 1 (ug, vg, m, w)).ug) =
          ug * (1 + 2 * η * E - η * lam)
        rw [hgSum, hcoef_g]; simp only [signGauge, ↓reduceIte]; ring
      · change (signGauge φ xTr 1 (ug, vg, m, w)).vg -
            η * (-(2 / (n : ℝ)) * (∑ i, (grokNet φ xTr (signGauge φ xTr 1 (ug, vg, m, w)) (xTr i) - yTr i) * φ (xTr i)) *
              (signGauge φ xTr 1 (ug, vg, m, w)).vg + lam * (signGauge φ xTr 1 (ug, vg, m, w)).vg) =
          vg * (1 - 2 * η * E - η * lam)
        rw [hgSum]
        have hc2 : -(2 / (n : ℝ)) * (-((n : ℝ) * ((1 : ℝ) * E))) = 2 * E := by field_simp [hn_ne]
        rw [hc2]; simp only [signGauge, ↓reduceIte]; ring
      · rename_i i
        change (signGauge φ xTr 1 (ug, vg, m, w)).u i -
            η * ((2 / (n : ℝ)) * (grokNet φ xTr (signGauge φ xTr 1 (ug, vg, m, w)) (xTr i) - yTr i) *
              (signGauge φ xTr 1 (ug, vg, m, w)).u i + lam * (signGauge φ xTr 1 (ug, vg, m, w)).u i) =
          if 1 * φ (xTr i) = 1 then m * (1 + 2 * η * E / (n : ℝ) - η * lam)
          else w * (1 - 2 * η * E / (n : ℝ) - η * lam)
        rw [hres i]; rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
      · rename_i i
        change (signGauge φ xTr 1 (ug, vg, m, w)).v i -
            η * (-(2 / (n : ℝ)) * (grokNet φ xTr (signGauge φ xTr 1 (ug, vg, m, w)) (xTr i) - yTr i) *
              (signGauge φ xTr 1 (ug, vg, m, w)).v i + lam * (signGauge φ xTr 1 (ug, vg, m, w)).v i) =
          if 1 * φ (xTr i) = 1 then w * (1 - 2 * η * E / (n : ℝ) - η * lam)
          else m * (1 + 2 * η * E / (n : ℝ) - η * lam)
        rw [hres i]; rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
    · ext
      · change (signGauge φ xTr (-1) (ug, vg, m, w)).ug -
            η * ((2 / (n : ℝ)) * (∑ i, (grokNet φ xTr (signGauge φ xTr (-1) (ug, vg, m, w)) (xTr i) - yTr i) * φ (xTr i)) *
              (signGauge φ xTr (-1) (ug, vg, m, w)).ug + lam * (signGauge φ xTr (-1) (ug, vg, m, w)).ug) =
          vg * (1 - 2 * η * E - η * lam)
        rw [hgSum, hcoef_g]; simp only [signGauge, hm1_ne, ↓reduceIte]; ring
      · change (signGauge φ xTr (-1) (ug, vg, m, w)).vg -
            η * (-(2 / (n : ℝ)) * (∑ i, (grokNet φ xTr (signGauge φ xTr (-1) (ug, vg, m, w)) (xTr i) - yTr i) * φ (xTr i)) *
              (signGauge φ xTr (-1) (ug, vg, m, w)).vg + lam * (signGauge φ xTr (-1) (ug, vg, m, w)).vg) =
          ug * (1 + 2 * η * E - η * lam)
        rw [hgSum]
        have hc2 : -(2 / (n : ℝ)) * (-((n : ℝ) * ((-1 : ℝ) * E))) = -(2 * E) := by field_simp [hn_ne]
        rw [hc2]; simp only [signGauge, hm1_ne, ↓reduceIte]; ring
      · rename_i i
        change (signGauge φ xTr (-1) (ug, vg, m, w)).u i -
            η * ((2 / (n : ℝ)) * (grokNet φ xTr (signGauge φ xTr (-1) (ug, vg, m, w)) (xTr i) - yTr i) *
              (signGauge φ xTr (-1) (ug, vg, m, w)).u i + lam * (signGauge φ xTr (-1) (ug, vg, m, w)).u i) =
          if (-1) * φ (xTr i) = 1 then m * (1 + 2 * η * E / (n : ℝ) - η * lam)
          else w * (1 - 2 * η * E / (n : ℝ) - η * lam)
        rw [hres i]; rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
      · rename_i i
        change (signGauge φ xTr (-1) (ug, vg, m, w)).v i -
            η * (-(2 / (n : ℝ)) * (grokNet φ xTr (signGauge φ xTr (-1) (ug, vg, m, w)) (xTr i) - yTr i) *
              (signGauge φ xTr (-1) (ug, vg, m, w)).v i + lam * (signGauge φ xTr (-1) (ug, vg, m, w)).v i) =
          if (-1) * φ (xTr i) = 1 then w * (1 - 2 * η * E / (n : ℝ) - η * lam)
          else m * (1 + 2 * η * E / (n : ℝ) - η * lam)
        rw [hres i]; rcases hφ_pm (xTr i) with h | h <;> simp [signGauge, yTr, h, hm1_ne] <;> ring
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

/-! ### 3. Zero-Weight-Decay Permanent Non-Generalization (`λ = 0`) -/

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
    nlinarith
  have hinv : ∀ t : ℕ,
      0 ≤ (traj t).2.1 ∧ (traj t).2.1 ≤ (traj t).1 ∧ (traj t).2.1 ≤ r₀ ∧
      0 ≤ (traj t).2.2.2 ∧ m₀ ≤ (traj t).2.2.1 ∧ (traj t).2.2.2 ≤ (traj t).2.2.1 ∧
      (traj t).2.2.2 ≤ m₀ ∧
      0 ≤ G t ∧ 0 ≤ M t ∧ 0 ≤ E t ∧ E t ≤ 1 ∧
      (traj t).1 ≤ r₀ * ((traj t).2.2.1 / m₀) ^ n := by
    intro t
    induction t with
    | zero =>
        simp only [traj, G, M, E, Function.iterate_zero, id_eq]
        refine ⟨hr₀.le, le_rfl, le_rfl, hm₀.le, le_rfl, le_rfl, le_rfl, by ring_nf; norm_num,
          by ring_nf; norm_num, by norm_num, by norm_num, ?_⟩
        rw [div_self hm₀.ne', one_pow, mul_one]
    | succ t ih =>
        rcases ih with ⟨hvg0, hvg_ug, hvg_r, hw0, hm_lo, hw_m, hw_m0, hG0, hM0, hE0, hE1, hbern⟩
        have hstep_eq : traj (t + 1) = grokRedStep n η 0 (traj t) := Function.iterate_succ_apply' _ _ _
        set ug := (traj t).1; set vg := (traj t).2.1
        set m := (traj t).2.2.1; set w := (traj t).2.2.2
        set a := 2 * η * E t; set b := a / (n : ℝ)
        have ha0 : 0 ≤ a := mul_nonneg (by linarith) hE0
        have ha_le1 : a ≤ 1 := by
          have : a ≤ 2 * η := by nlinarith
          linarith
        have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
        have hb_le_a : b ≤ a := div_le_self ha0 (by exact_mod_cast hn)
        have hG_next : G (t + 1) = (1 + a) ^ 2 * G t + 4 * a * vg ^ 2 := by
          simpa [G, hstep_eq, a, E, M, ug, vg, m, w] using grokRed_G_step n η 0 (traj t)
        have hM_next : M (t + 1) = (1 + b) ^ 2 * M t + 4 * b * w ^ 2 := by
          simpa [M, hstep_eq, b, a, E, G, ug, vg, m, w, div_eq_mul_inv] using
            grokRed_M_step n η 0 (traj t)
        have hG_ge : G t ≤ G (t + 1) := by rw [hG_next]; nlinarith only [ha0, hG0, sq_nonneg a, sq_nonneg vg]
        have hM_ge : M t ≤ M (t + 1) := by rw [hM_next]; nlinarith only [hb0, hM0, sq_nonneg b, sq_nonneg w]
        have hG_le1 : G t ≤ 1 := by linarith
        have hM_le1 : M t ≤ 1 := by linarith
        have hG_inc : G (t + 1) - G t ≤ a * (3 + 4 * r₀ ^ 2) := by
          rw [hG_next]
          have h1 : ((1 + a) ^ 2 - 1) * G t ≤ 3 * a := by nlinarith only [ha0, ha_le1, hG0, hG_le1]
          have h2 : vg ^ 2 ≤ r₀ ^ 2 := by nlinarith only [hvg0, hvg_r]
          nlinarith only [h1, h2, ha0]
        have hM_inc : M (t + 1) - M t ≤ b * (3 + 4 * m₀ ^ 2) := by
          rw [hM_next]
          have h1 : ((1 + b) ^ 2 - 1) * M t ≤ 3 * b := by
            have hb1 : b ≤ 1 := le_trans hb_le_a ha_le1
            nlinarith only [hb0, hb1, hM0, hM_le1]
          have h2 : w ^ 2 ≤ m₀ ^ 2 := by nlinarith only [hw0, hw_m0]
          nlinarith only [h1, h2, hb0]
        have hE_next_nn : 0 ≤ E (t + 1) := by
          have hsum_inc : (G (t + 1) - G t) + (M (t + 1) - M t) ≤ E t := by
            calc (G (t + 1) - G t) + (M (t + 1) - M t)
                ≤ a * (3 + 4 * r₀ ^ 2) + b * (3 + 4 * m₀ ^ 2) := add_le_add hG_inc hM_inc
              _ = E t * (2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ))) := by
                    simp only [a, b]; ring
              _ ≤ E t * 1 := mul_le_mul_of_nonneg_left hstep hE0
              _ = E t := mul_one _
          have : E (t + 1) = E t - ((G (t + 1) - G t) + (M (t + 1) - M t)) := by
            simp only [E]; ring
          linarith
        have hE_next_le1 : E (t + 1) ≤ 1 := by simp only [E]; linarith
        have hvg_next_eq : (traj (t + 1)).2.1 = vg * (1 - a) := by
          simp [hstep_eq, grokRedStep, a, E, G, M]
        have hug_next_eq : (traj (t + 1)).1 = ug * (1 + a) := by
          simp [hstep_eq, grokRedStep, a, E, G, M]
        have hw_next_eq : (traj (t + 1)).2.2.2 = w * (1 - b) := by
          simp [hstep_eq, grokRedStep, b, a, E, G, M]; ring
        have hm_next_eq : (traj (t + 1)).2.2.1 = m * (1 + b) := by
          simp [hstep_eq, grokRedStep, b, a, E, G, M]; ring
        have hvg0' : 0 ≤ (traj (t + 1)).2.1 := by rw [hvg_next_eq]; nlinarith
        have hvg_ug' : (traj (t + 1)).2.1 ≤ (traj (t + 1)).1 := by
          rw [hvg_next_eq, hug_next_eq]; nlinarith
        have hvg_r' : (traj (t + 1)).2.1 ≤ r₀ := by rw [hvg_next_eq]; nlinarith
        have hw0' : 0 ≤ (traj (t + 1)).2.2.2 := by rw [hw_next_eq]; nlinarith
        have hm_lo' : m₀ ≤ (traj (t + 1)).2.2.1 := by rw [hm_next_eq]; nlinarith
        have hw_m' : (traj (t + 1)).2.2.2 ≤ (traj (t + 1)).2.2.1 := by
          rw [hw_next_eq, hm_next_eq]; nlinarith
        have hw_m0' : (traj (t + 1)).2.2.2 ≤ m₀ := by rw [hw_next_eq]; nlinarith
        have hbern' : (traj (t + 1)).1 ≤ r₀ * ((traj (t + 1)).2.2.1 / m₀) ^ n := by
          rw [hug_next_eq, hm_next_eq, mul_div_right_comm, mul_pow]
          have hpow : 1 + a ≤ (1 + b) ^ n := by
            have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b) n
            have hnb : (n : ℝ) * b = a := by simp only [b]; field_simp [hn_pos.ne']
            linarith
          calc ug * (1 + a)
              ≤ (r₀ * (m / m₀) ^ n) * (1 + b) ^ n :=
                  mul_le_mul hbern hpow (by linarith) (mul_nonneg hr₀.le (pow_nonneg (div_nonneg (by linarith) hm₀.le) n))
            _ = r₀ * ((m / m₀) ^ n * (1 + b) ^ n) := by ring
        exact ⟨hvg0', hvg_ug', hvg_r', hw0', hm_lo', hw_m', hw_m0',
          by linarith, by linarith, hE_next_nn, hE_next_le1, hbern'⟩
  have hE_rate : ∀ t : ℕ, E t ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ t := fun t => by
    induction t with
    | zero => simp [E, G, M, traj]
    | succ t ih =>
        have hi := hinv t
        have hstep_eq : traj (t + 1) = grokRedStep n η 0 (traj t) := Function.iterate_succ_apply' _ _ _
        set a := 2 * η * E t; set b := a / (n : ℝ)
        have hG_next : G (t + 1) = (1 + a) ^ 2 * G t + 4 * a * (traj t).2.1 ^ 2 := by
          simpa [G, hstep_eq, a, E, M] using grokRed_G_step n η 0 (traj t)
        have hM_next : M (t + 1) = (1 + b) ^ 2 * M t + 4 * b * (traj t).2.2.2 ^ 2 := by
          simpa [M, hstep_eq, b, a, E, G, div_eq_mul_inv] using grokRed_M_step n η 0 (traj t)
        have ha0 : 0 ≤ a := mul_nonneg (by linarith) hi.2.2.2.2.2.2.2.2.2.1
        have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
        have hG_ge : G t ≤ G (t + 1) := by
          rw [hG_next]; nlinarith [sq_nonneg a, sq_nonneg (traj t).2.1, hi.2.2.2.2.2.2.2.1]
        have hM_inc : 2 * b * m₀ ^ 2 ≤ M (t + 1) - M t := by
          rw [hM_next]
          have h1 : 2 * b * (M t + (traj t).2.2.2 ^ 2) ≤ ((1 + b) ^ 2 - 1) * M t + 4 * b * (traj t).2.2.2 ^ 2 := by
            nlinarith [sq_nonneg b, sq_nonneg (traj t).2.2.2, hi.2.2.2.2.2.2.2.2.1]
          have h2 : m₀ ^ 2 ≤ M t + (traj t).2.2.2 ^ 2 := by
            simp only [M]; nlinarith [hi.2.2.2.2.1]
          nlinarith
        have hE_step : E (t + 1) ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) * E t := by
          have : 2 * b * m₀ ^ 2 = (4 * η * m₀ ^ 2 / (n : ℝ)) * E t := by simp only [b, a]; ring
          have hsub : E (t + 1) = E t - (G (t + 1) - G t) - (M (t + 1) - M t) := by
            simp only [E]; ring
          linarith
        have hρ_nn : 0 ≤ 1 - 4 * η * m₀ ^ 2 / (n : ℝ) := by
          have : 4 * η * m₀ ^ 2 / (n : ℝ) ≤ 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) := by ring_nf; linarith
          have hbound : 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) ≤ 1 := by
            nlinarith [hstep, sq_nonneg r₀, show (0 : ℝ) ≤ 3 + 3 / (n : ℝ) by positivity]
          linarith
        rw [pow_succ']
        exact le_trans hE_step (mul_le_mul_of_nonneg_left ih hρ_nn)
  have hG_cap : ∀ t : ℕ, G t ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n := fun t => by
    have hi := hinv t
    have hm_sq : (traj t).2.2.1 ^ 2 ≤ m₀ ^ 2 * (1 + 1 / m₀ ^ 2) := by
      have hM_le1 : M t ≤ 1 := by linarith [hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.1]
      have hw_sq : (traj t).2.2.2 ^ 2 ≤ m₀ ^ 2 := by nlinarith [hi.2.2.2.1, hi.2.2.2.2.2.2.1]
      have hsum : (traj t).2.2.1 ^ 2 = M t + (traj t).2.2.2 ^ 2 := by simp only [M]; ring
      rw [hsum]
      have hrhs : m₀ ^ 2 * (1 + 1 / m₀ ^ 2) = m₀ ^ 2 + 1 := by field_simp [hm₀.ne']
      linarith
    have hdiv_sq : ((traj t).2.2.1 / m₀) ^ 2 ≤ 1 + 1 / m₀ ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm₀)]; linarith
    have hug_sq : (traj t).1 ^ 2 ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n := by
      have h1 : (traj t).1 ^ 2 ≤ (r₀ * ((traj t).2.2.1 / m₀) ^ n) ^ 2 :=
        pow_le_pow_left₀ (le_trans hi.1 hi.2.1) hi.2.2.2.2.2.2.2.2.2.2.2 2
      calc (traj t).1 ^ 2
          ≤ r₀ ^ 2 * (((traj t).2.2.1 / m₀) ^ 2) ^ n := by
              rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at h1; exact h1
        _ ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (sq_nonneg _) hdiv_sq n) (sq_nonneg _)
    have : G t ≤ (traj t).1 ^ 2 := by simp only [G]; nlinarith [sq_nonneg (traj t).2.1]
    linarith
  refine ⟨fun t => ⟨(hinv t).2.2.2.2.2.2.2.2.2.1, (hinv t).2.2.2.2.2.2.2.2.2.2.1⟩, hE_rate,
    fun t => (hinv t).2.2.2.2.2.2.2.2.2.2.2, hG_cap, fun t => ?_⟩
  have hG := hG_cap t
  nlinarith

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
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2η_le : 2 * η ≤ 1 / 3 := by
    have hnn : 0 ≤ 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by positivity
    nlinarith
  have hc_pos : 0 < η * lam := mul_pos hη hlam
  have hc_le : η * lam ≤ 1 / 12 := by
    have hlam_le : lam ≤ 1 / 4 := by
      have : (2 : ℝ) * lam ≤ (n : ℝ) * lam := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      linarith
    nlinarith
  intro t
  induction t with
  | zero =>
      simp only [traj, G, M, E, Function.iterate_zero, id_eq, pow_zero, mul_one]
      refine ⟨hr₀, hr₀.le, le_rfl, le_rfl, hm₀, hm₀.le, le_rfl, le_rfl,
        by ring_nf; norm_num, by ring_nf; norm_num,
        by ring_nf; norm_num, by ring_nf; norm_num,
        by norm_num, by norm_num, by nlinarith, by nlinarith, by nlinarith⟩
  | succ t ih =>
      rcases ih with ⟨hug_p, hvg0, hvg_ug, hvg_dec, hm_p, hw0, hw_m, hw_dec,
        hG0, hG1, hM0, hM1, hE0, hE1, hug_sq, hm_sq, hratio⟩
      have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) := Function.iterate_succ_apply' _ _ _
      set ug := (traj t).1; set vg := (traj t).2.1
      set m := (traj t).2.2.1; set w := (traj t).2.2.2
      set a := 2 * η * E t; set b := a / (n : ℝ); set c := η * lam
      have ha0 : 0 ≤ a := mul_nonneg (by linarith) hE0
      have ha_le : a ≤ 1 / 3 := by nlinarith
      have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
      have hb_le_a : b ≤ a := div_le_self ha0 (by exact_mod_cast (by omega : 1 ≤ n))
      have h1mc_pow : (1 - c) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hvg_r : vg ≤ r₀ := le_trans hvg_dec (mul_le_of_le_one_right hr₀.le h1mc_pow)
      have hw_m0 : w ≤ m₀ := le_trans hw_dec (mul_le_of_le_one_right hm₀.le h1mc_pow)
      have hG_next : G (t + 1) = (1 - c + a) ^ 2 * G t + 4 * a * (1 - c) * vg ^ 2 := by
        simpa [G, hstep_eq, a, c, E, M, ug, vg, m, w] using grokRed_G_step n η lam (traj t)
      have hM_next : M (t + 1) = (1 - c + b) ^ 2 * M t + 4 * b * (1 - c) * w ^ 2 := by
        simpa [M, hstep_eq, b, a, c, E, G, ug, vg, m, w, div_eq_mul_inv] using
          grokRed_M_step n η lam (traj t)
      have hG0' : 0 ≤ G (t + 1) := by
        rw [hG_next]; exact add_nonneg (mul_nonneg (sq_nonneg _) hG0) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
      have hM0' : 0 ≤ M (t + 1) := by
        rw [hM_next]; exact add_nonneg (mul_nonneg (sq_nonneg _) hM0) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
      have hG_inc : G (t + 1) - G t ≤ a * (3 + 4 * r₀ ^ 2) := by
        rw [hG_next]
        have h1 : ((1 - c + a) ^ 2 - 1) * G t ≤ 3 * a := by
          have hfac : (1 - c + a) ^ 2 - 1 = (a - c) * (2 - c + a) := by ring
          rw [hfac]
          by_cases hac : a ≤ c
          · have : (a - c) * (2 - c + a) ≤ 0 := by nlinarith only [hac, hc_le, ha0]
            nlinarith only [this, hG0, ha0]
          · have : (a - c) * (2 - c + a) ≤ 3 * a := by nlinarith only [hac, hc_pos, hc_le, ha0, ha_le]
            nlinarith only [this, hG0, hG1, ha0]
        have h2 : 4 * a * (1 - c) * vg ^ 2 ≤ 4 * a * r₀ ^ 2 := by
          have hv2 : vg ^ 2 ≤ r₀ ^ 2 := by nlinarith only [hvg0, hvg_r]
          nlinarith only [hv2, ha0, hc_pos, hc_le, sq_nonneg r₀]
        linarith
      have hM_inc : M (t + 1) - M t ≤ b * (3 + 4 * m₀ ^ 2) := by
        rw [hM_next]
        have hb_le : b ≤ 1 / 3 := le_trans hb_le_a ha_le
        have h1 : ((1 - c + b) ^ 2 - 1) * M t ≤ 3 * b := by
          have hfac : (1 - c + b) ^ 2 - 1 = (b - c) * (2 - c + b) := by ring
          rw [hfac]
          by_cases hbc : b ≤ c
          · have : (b - c) * (2 - c + b) ≤ 0 := by nlinarith only [hbc, hc_le, hb0]
            nlinarith only [this, hM0, hb0]
          · have : (b - c) * (2 - c + b) ≤ 3 * b := by nlinarith only [hbc, hc_pos, hc_le, hb0, hb_le]
            nlinarith only [this, hM0, hM1, hb0]
        have h2 : 4 * b * (1 - c) * w ^ 2 ≤ 4 * b * m₀ ^ 2 := by
          have hw2 : w ^ 2 ≤ m₀ ^ 2 := by nlinarith only [hw0, hw_m0]
          nlinarith only [hw2, hb0, hc_pos, hc_le, sq_nonneg m₀]
        linarith
      have hE0' : 0 ≤ E (t + 1) := by
        have hsum_inc : (G (t + 1) - G t) + (M (t + 1) - M t) ≤ E t := by
          calc (G (t + 1) - G t) + (M (t + 1) - M t)
              ≤ a * (3 + 4 * r₀ ^ 2) + b * (3 + 4 * m₀ ^ 2) := add_le_add hG_inc hM_inc
            _ = E t * (2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ))) := by
                  simp only [a, b]; ring
            _ ≤ E t * 1 := mul_le_mul_of_nonneg_left hstep hE0
            _ = E t := mul_one _
        have : E (t + 1) = E t - ((G (t + 1) - G t) + (M (t + 1) - M t)) := by
          simp only [E]; ring
        linarith
      have hG1' : G (t + 1) ≤ 1 := by simp only [E] at hE0'; linarith
      have hM1' : M (t + 1) ≤ 1 := by simp only [E] at hE0'; linarith
      have hE1' : E (t + 1) ≤ 1 := by simp only [E]; linarith
      have hug_eq : (traj (t + 1)).1 = ug * (1 - c + a) := by
        simp [hstep_eq, grokRedStep, a, c, E, G, M]; ring
      have hvg_eq : (traj (t + 1)).2.1 = vg * (1 - c - a) := by
        simp [hstep_eq, grokRedStep, a, c, E, G, M]; ring
      have hm_eq : (traj (t + 1)).2.2.1 = m * (1 - c + b) := by
        simp [hstep_eq, grokRedStep, b, a, c, E, G, M]; ring
      have hw_eq : (traj (t + 1)).2.2.2 = w * (1 - c - b) := by
        simp [hstep_eq, grokRedStep, b, a, c, E, G, M]; ring
      have hug_p' : 0 < (traj (t + 1)).1 := by rw [hug_eq]; exact mul_pos hug_p (by linarith)
      have hvg0' : 0 ≤ (traj (t + 1)).2.1 := by rw [hvg_eq]; nlinarith
      have hvg_ug' : (traj (t + 1)).2.1 ≤ (traj (t + 1)).1 := by
        rw [hvg_eq, hug_eq]; nlinarith
      have hvg_dec' : (traj (t + 1)).2.1 ≤ r₀ * (1 - c) ^ (t + 1) := by
        rw [hvg_eq, pow_succ, ← mul_assoc]
        calc vg * (1 - c - a) ≤ vg * (1 - c) := by nlinarith
          _ ≤ r₀ * (1 - c) ^ t * (1 - c) := mul_le_mul_of_nonneg_right hvg_dec (by linarith)
      have hm_p' : 0 < (traj (t + 1)).2.2.1 := by rw [hm_eq]; exact mul_pos hm_p (by linarith)
      have hw0' : 0 ≤ (traj (t + 1)).2.2.2 := by rw [hw_eq]; nlinarith
      have hw_m' : (traj (t + 1)).2.2.2 ≤ (traj (t + 1)).2.2.1 := by
        rw [hw_eq, hm_eq]; nlinarith
      have hw_dec' : (traj (t + 1)).2.2.2 ≤ m₀ * (1 - c) ^ (t + 1) := by
        rw [hw_eq, pow_succ, ← mul_assoc]
        calc w * (1 - c - b) ≤ w * (1 - c) := by nlinarith
          _ ≤ m₀ * (1 - c) ^ t * (1 - c) := mul_le_mul_of_nonneg_right hw_dec (by linarith)
      have hvg_r' : (traj (t + 1)).2.1 ≤ r₀ :=
        le_trans hvg_dec' (mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by linarith) (by linarith)))
      have hw_m0' : (traj (t + 1)).2.2.2 ≤ m₀ :=
        le_trans hw_dec' (mul_le_of_le_one_right hm₀.le (pow_le_one₀ (by linarith) (by linarith)))
      have hug_sq' : (traj (t + 1)).1 ^ 2 ≤ 1 + r₀ ^ 2 := by
        have : (traj (t + 1)).1 ^ 2 = G (t + 1) + (traj (t + 1)).2.1 ^ 2 := by simp only [G]; ring
        rw [this]; nlinarith
      have hm_sq' : (traj (t + 1)).2.2.1 ^ 2 ≤ 1 + m₀ ^ 2 := by
        have : (traj (t + 1)).2.2.1 ^ 2 = M (t + 1) + (traj (t + 1)).2.2.2 ^ 2 := by simp only [M]; ring
        rw [this]; nlinarith
      have hratio' : (traj (t + 1)).2.2.1 * r₀ ≤ m₀ * (traj (t + 1)).1 := by
        rw [hm_eq, hug_eq]
        calc m * (1 - c + b) * r₀
            = (m * r₀) * (1 - c + b) := by ring
          _ ≤ (m₀ * ug) * (1 - c + a) :=
                mul_le_mul hratio (by linarith) (by linarith) (mul_nonneg hm₀.le hug_p.le)
          _ = m₀ * (ug * (1 - c + a)) := by ring
      exact ⟨hug_p', hvg0', hvg_ug', hvg_dec', hm_p', hw0', hw_m', hw_dec',
        hG0', hG1', hM0', hM1', hE0', hE1', hug_sq', hm_sq', hratio'⟩

/-- **D36 Theorem 3 (Phase 1 — Fast Memorization & Permanent Zero-Train-Loss Trap)**:
With `λ > 0`, as soon as `T_mem` satisfies `(1 - 4 η m₀² / n)^{T_mem} ≤ 2 η λ`
(Wait: and `m(t) ≥ m₀` while `E ≥ nλ/2`, automatically maintained until entry!),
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
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2η_le : 2 * η ≤ 1 / 3 := by
    have hnn : 0 ≤ 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by positivity
    nlinarith
  have hc_pos : 0 < η * lam := mul_pos hη hlam
  have hc_le : η * lam ≤ 1 / 12 := by
    have : lam ≤ 1 / 4 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    nlinarith
  have hρ_nn : 0 ≤ 1 - 4 * η * m₀ ^ 2 / (n : ℝ) := by
    have hsplit : 4 * m₀ ^ 2 / (n : ℝ) ≤ 3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by
      rw [add_div]; linarith [sq_nonneg r₀, div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hn_pos.le]
    have h1 : 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hsplit (by linarith)) hstep
    have h2 : 4 * η * m₀ ^ 2 / (n : ℝ) ≤ 2 * η * (4 * m₀ ^ 2 / (n : ℝ)) := by
      have : 0 ≤ η * m₀ ^ 2 / (n : ℝ) := div_nonneg (mul_nonneg hη.le (sq_nonneg _)) hn_pos.le
      linarith
    linarith
  -- Step 1: trap invariance `E t ≤ n*lam/2 + 2*η*lam → E (t+1) ≤ n*lam/2 + 2*η*lam`
  have htrap : ∀ t : ℕ, E t ≤ (n : ℝ) * lam / 2 + 2 * η * lam →
      E (t + 1) ≤ (n : ℝ) * lam / 2 + 2 * η * lam := fun t hEt => by
    have hi := hinv t
    have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) := Function.iterate_succ_apply' _ _ _
    set a := 2 * η * E t; set b := a / (n : ℝ); set c := η * lam
    have hG_next : G (t + 1) = (1 - c + a) ^ 2 * G t + 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by
      simpa [G, hstep_eq, a, c, E, M] using grokRed_G_step n η lam (traj t)
    have hM_next : M (t + 1) = (1 - c + b) ^ 2 * M t + 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by
      simpa [M, hstep_eq, b, a, c, E, G, div_eq_mul_inv] using grokRed_M_step n η lam (traj t)
    have ha0 : 0 ≤ a := mul_nonneg (by linarith) hi.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
    have hb_le_a : b ≤ a := div_le_self ha0 (by exact_mod_cast (by omega : 1 ≤ n))
    by_cases hhi : (n : ℝ) * lam / 2 ≤ E t
    · have hbc : c ≤ b := by
        simp only [b, a, c]
        rw [le_div_iff₀ hn_pos]; nlinarith only [hη, hhi]
      have hG_ge : G t ≤ G (t + 1) := by
        rw [hG_next]
        have hsq : 1 ≤ (1 - c + a) ^ 2 := by nlinarith only [hbc, hb_le_a]
        have h1 : G t ≤ (1 - c + a) ^ 2 * G t := le_mul_of_one_le_left hi.2.2.2.2.2.2.2.2.1 hsq
        have h2 : 0 ≤ 4 * a * (1 - c) * (traj t).2.1 ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
        linarith
      have hM_ge : M t ≤ M (t + 1) := by
        rw [hM_next]
        have hsq : 1 ≤ (1 - c + b) ^ 2 := by nlinarith only [hbc]
        have h1 : M t ≤ (1 - c + b) ^ 2 * M t := le_mul_of_one_le_left hi.2.2.2.2.2.2.2.2.2.2.1 hsq
        have h2 : 0 ≤ 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
        linarith
      have : E (t + 1) ≤ E t := by simp only [E]; linarith
      linarith
    · push_neg at hhi
      have hG_lb : G t - 2 * c * G t ≤ G (t + 1) := by
        rw [hG_next]
        have h1 : 1 - 2 * c ≤ (1 - c + a) ^ 2 := by nlinarith [ha0, sq_nonneg (a - c)]
        have h2 : 0 ≤ 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by positivity
        nlinarith [hi.2.2.2.2.2.2.2.2.1]
      have hM_lb : M t - 2 * c * M t ≤ M (t + 1) := by
        rw [hM_next]
        have h1 : 1 - 2 * c ≤ (1 - c + b) ^ 2 := by nlinarith [hb0, sq_nonneg (b - c)]
        have h2 : 0 ≤ 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by positivity
        nlinarith [hi.2.2.2.2.2.2.2.2.2.2.1]
      have hGM_le : G t + M t ≤ 1 := by linarith [hi.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hsub : E (t + 1) ≤ E t + 2 * c * (G t + M t) := by simp only [E]; linarith
      have : 2 * c * (G t + M t) ≤ 2 * η * lam := by simp only [c]; nlinarith
      linarith
  -- Step 2: either we already entered the trap at some s ≤ T_mem, or m stays ≥ m₀ and E shrinks
  have hpre : ∀ t : ℕ, (∀ s < t, (n : ℝ) * lam / 2 < E s) →
      m₀ ≤ (traj t).2.2.1 ∧
      E t - (n : ℝ) * lam / 2 ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ t := fun t hall => by
    induction t with
    | zero =>
        simp only [traj, E, G, M, Function.iterate_zero, id_eq, pow_zero]
        exact ⟨le_rfl, by linarith⟩
    | succ t ih =>
        have ih' := ih fun s hs => hall s (Nat.lt_succ_of_lt hs)
        have hEt : (n : ℝ) * lam / 2 < E t := hall t (Nat.lt_succ_self t)
        have hi := hinv t
        have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) := Function.iterate_succ_apply' _ _ _
        set a := 2 * η * E t; set b := a / (n : ℝ); set c := η * lam
        have hbc : c ≤ b := by
          simp only [b, a, c]; rw [le_div_iff₀ hn_pos]; nlinarith only [hη, hEt]
        have hac : c ≤ a := le_trans hbc (div_le_self (mul_nonneg (by linarith) (by linarith))
          (by exact_mod_cast (by omega : 1 ≤ n)))
        have hm_next : m₀ ≤ (traj (t + 1)).2.2.1 := by
          have : (traj (t + 1)).2.2.1 = (traj t).2.2.1 * (1 - c + b) := by
            simp [hstep_eq, grokRedStep, b, a, c, E, G, M]; ring
          rw [this]; nlinarith [ih'.1]
        have hG_ge : G t ≤ G (t + 1) := by
          have hG_next : G (t + 1) = (1 - c + a) ^ 2 * G t + 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by
            simpa [G, hstep_eq, a, c, E, M] using grokRed_G_step n η lam (traj t)
          rw [hG_next]
          nlinarith [hi.2.2.2.2.2.2.2.2.1, sq_nonneg (traj t).2.1]
        have hM_inc : 2 * (b - c) * m₀ ^ 2 ≤ M (t + 1) - M t := by
          have hM_next : M (t + 1) = (1 - c + b) ^ 2 * M t + 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by
            simpa [M, hstep_eq, b, a, c, E, G, div_eq_mul_inv] using grokRed_M_step n η lam (traj t)
          rw [hM_next]
          have h1 : 2 * (b - c) * M t ≤ ((1 - c + b) ^ 2 - 1) * M t := by
            nlinarith [hi.2.2.2.2.2.2.2.2.2.2.1, sq_nonneg (b - c)]
          have h2 : 2 * (b - c) * (traj t).2.2.2 ^ 2 ≤ 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by
            have : 2 * (b - c) ≤ 4 * b * (1 - c) := by nlinarith
            nlinarith [sq_nonneg (traj t).2.2.2]
          have h3 : m₀ ^ 2 ≤ M t + (traj t).2.2.2 ^ 2 := by
            simp only [M]; nlinarith [ih'.1]
          nlinarith
        have hfac : 2 * (b - c) * m₀ ^ 2 = (4 * η * m₀ ^ 2 / (n : ℝ)) * (E t - (n : ℝ) * lam / 2) := by
          simp only [b, a, c]; field_simp [hn_pos.ne']; ring
        have hE_step : E (t + 1) - (n : ℝ) * lam / 2 ≤
            (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) * (E t - (n : ℝ) * lam / 2) := by
          have : E (t + 1) = E t - (G (t + 1) - G t) - (M (t + 1) - M t) := by
            simp only [E]; ring
          linarith
        refine ⟨hm_next, ?_⟩
        rw [pow_succ']
        exact le_trans hE_step (mul_le_mul_of_nonneg_left ih'.2 hρ_nn)
  have hAtT : E T_mem ≤ (n : ℝ) * lam / 2 + 2 * η * lam := by
    by_cases hhit : ∃ s < T_mem, E s ≤ (n : ℝ) * lam / 2
    · rcases hhit with ⟨s, hs, hEs⟩
      have hfrom : ∀ k : ℕ, E (s + k) ≤ (n : ℝ) * lam / 2 + 2 * η * lam := fun k => by
        induction k with
        | zero => simp; linarith
        | succ k ihk => rw [← Nat.add_assoc]; exact htrap (s + k) ihk
      have := hfrom (T_mem - s)
      rwa [Nat.add_sub_cancel' hs.le] at this
    · push_neg at hhit
      have h1 := (hpre T_mem hhit).2
      linarith
  intro t ht
  have hfrom : ∀ k : ℕ, E (T_mem + k) ≤ (n : ℝ) * lam / 2 + 2 * η * lam := fun k => by
    induction k with
    | zero => simpa using hAtT
    | succ k ihk => rw [← Nat.add_assoc]; exact htrap (T_mem + k) ihk
  have := hfrom (t - T_mem)
  rwa [Nat.add_sub_cancel' ht] at this

/-- **D36 Theorem 4 (Phase 2 — Long Memorization Plateau)**:
For ALL `t ∈ [T_mem, T_plat]`, `trainLoss(t)` stays glued near zero while `G(t) ≤ δ_te` and
`testLoss(t) ≥ (1/2)(1 - δ_te)²`, where `T_plat = Ω((1/(η(n-1)λ)) log(1/r₀))`! -/
theorem grok_phase2_plateau {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ δ_te : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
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
  have hug_mem : (traj T_mem).1 ≤ r₀ * (1 + 2 * η) ^ T_mem := by
    have hpre : ∀ k : ℕ, (traj k).1 ≤ r₀ * (1 + 2 * η) ^ k := fun k => by
      induction k with
      | zero => simp [traj]
      | succ k ih =>
          have hi := hinv k
          have hstep_eq : traj (k + 1) = grokRedStep n η lam (traj k) := Function.iterate_succ_apply' _ _ _
          have hug_eq : (traj (k + 1)).1 = (traj k).1 * (1 + 2 * η * E k - η * lam) := by
            simp [hstep_eq, grokRedStep, E, G, M]
          rw [hug_eq, pow_succ, ← mul_assoc]
          have : 1 + 2 * η * E k - η * lam ≤ 1 + 2 * η := by
            nlinarith [hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1, mul_pos hη hlam]
          exact le_trans (mul_le_mul_of_nonneg_left this hi.1.le)
            (mul_le_mul_of_nonneg_right ih (by linarith))
    exact hpre T_mem
  have hug_plat : ∀ k : ℕ,
      (traj (T_mem + k)).1 ≤
        (traj T_mem).1 * (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        have hi := hinv (T_mem + k)
        have hEk := hp1 (T_mem + k) (Nat.le_add_right T_mem k)
        have hstep_eq : traj (T_mem + k + 1) = grokRedStep n η lam (traj (T_mem + k)) := Function.iterate_succ_apply' _ _ _
        have hug_eq : (traj (T_mem + k + 1)).1 =
            (traj (T_mem + k)).1 * (1 + 2 * η * E (T_mem + k) - η * lam) := by
          simp [hstep_eq, grokRedStep, E, G, M]
        rw [← Nat.add_assoc, hug_eq, pow_succ, ← mul_assoc]
        have hfac : 1 + 2 * η * E (T_mem + k) - η * lam ≤
            1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam := by
          nlinarith
        have hbase_nn : 0 ≤ 1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith [mul_pos hη hlam, sq_nonneg η]
        exact le_trans (mul_le_mul_of_nonneg_left hfac hi.1.le)
          (mul_le_mul_of_nonneg_right ih hbase_nn)
  intro t ht1 ht2
  have hi := hinv t
  have hEt := hp1 t ht1
  have hbase_ge1 : 1 ≤ 1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [mul_pos hη hlam, sq_nonneg η]
  have hug_t : (traj t).1 ≤
      r₀ * (1 + 2 * η) ^ T_mem *
        (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (T_plat - T_mem) := by
    have h1 := hug_plat (t - T_mem)
    rw [Nat.add_sub_cancel' ht1] at h1
    have hpow_le :
        (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (t - T_mem) ≤
        (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (T_plat - T_mem) :=
      pow_le_pow_right₀ hbase_ge1 (Nat.sub_le_sub_right ht2 T_mem)
    calc (traj t).1
        ≤ (traj T_mem).1 * (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (t - T_mem) := h1
      _ ≤ (r₀ * (1 + 2 * η) ^ T_mem) *
            (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (T_plat - T_mem) :=
          mul_le_mul hug_mem hpow_le (pow_nonneg (by linarith) _)
            (mul_nonneg hr₀.le (pow_nonneg (by linarith) _))
  have hGt : G t ≤ δ_te := by
    have h1 : (traj t).1 ^ 2 ≤
        (r₀ * (1 + 2 * η) ^ T_mem *
          (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (T_plat - T_mem)) ^ 2 :=
      pow_le_pow_left₀ hi.1.le hug_t 2
    have h2 : (r₀ * (1 + 2 * η) ^ T_mem *
          (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (T_plat - T_mem)) ^ 2 =
        r₀ ^ 2 * (1 + 2 * η) ^ (2 * T_mem) *
          (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (2 * (T_plat - T_mem)) := by
      simp only [mul_pow, ← pow_mul, mul_comm _ 2]
    have h3 : G t ≤ (traj t).1 ^ 2 := by simp only [G]; nlinarith [sq_nonneg (traj t).2.1]
    linarith
  refine ⟨?_, hGt, ?_⟩
  · nlinarith [hi.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · nlinarith [hi.2.2.2.2.2.2.2.2.2.1]

/-- **D36 Theorem 5 (Phase 3 — Delayed Generalization, Memorization Extinction & Secondary
Train-Loss Drop)**:
After `T_dec` (once `(1 - ηλ)^{2 T_dec}` shrinks `v_g² + w²/n`), proves:
1. `E(t)` recovers and stays `≥ λ/2 - 2λε` for ALL `t ≥ T_rec := max T_mem (T_dec + T_r)`;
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
    (hT_rec_le : max T_mem (T_dec + T_r) ≤ T_M)
    (hT_M : (1 + r₀ ^ 2) * (m₀ / r₀) ^ 2 *
      (1 - η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))) ^ (2 * (T_M - max T_mem (T_dec + T_r))) ≤ ε_M)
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
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2η_le : 2 * η ≤ 1 / 3 := by
    have hnn : 0 ≤ 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ) := by positivity
    nlinarith
  have hc_pos : 0 < η * lam := mul_pos hη hlam
  have hlam_le : lam ≤ 1 / 4 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hc_le : η * lam ≤ 1 / 12 := by nlinarith
  -- Step 1: Lower-bound recovery `E t ≥ lam/2 - 2*lam*ε` for all `t ≥ T_rec := max T_mem (T_dec + T_r)`
  set T_rec := max T_mem (T_dec + T_r)
  have hΔ_step : ∀ t : ℕ, max T_mem T_dec ≤ t →
      max 0 (lam / 2 - E (t + 1)) ≤
        (1 - η) * max 0 (lam / 2 - E t) + η * lam * ε := fun t ht => by
    have hi := hinv t
    have hEt_hi : E t ≤ 1 / 2 := by
      have := hp1 t (le_trans (le_max_left _ _) ht)
      nlinarith
    have hdec_t : 4 * ((traj t).2.1 ^ 2 + (traj t).2.2.2 ^ 2 / (n : ℝ)) ≤ ε := by
      have htD : T_dec ≤ t := le_trans (le_max_right _ _) ht
      have hvg2 : (traj t).2.1 ^ 2 ≤ r₀ ^ 2 * (1 - η * lam) ^ (2 * T_dec) := by
        have h1 : (traj t).2.1 ≤ r₀ * (1 - η * lam) ^ T_dec :=
          le_trans hi.2.2.2.1 (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by linarith) (by linarith) htD) hr₀.le)
        have h2 := pow_le_pow_left₀ hi.2.1 h1 2
        rwa [mul_pow, ← pow_mul, mul_comm T_dec 2] at h2
      have hw2 : (traj t).2.2.2 ^ 2 ≤ m₀ ^ 2 * (1 - η * lam) ^ (2 * T_dec) := by
        have h1 : (traj t).2.2.2 ≤ m₀ * (1 - η * lam) ^ T_dec :=
          le_trans hi.2.2.2.2.2.2.2.1 (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by linarith) (by linarith) htD) hm₀.le)
        have h2 := pow_le_pow_left₀ hi.2.2.2.2.2.1 h1 2
        rwa [mul_pow, ← pow_mul, mul_comm T_dec 2] at h2
      have : 4 * ((traj t).2.1 ^ 2 + (traj t).2.2.2 ^ 2 / (n : ℝ)) ≤
          4 * (r₀ ^ 2 + m₀ ^ 2 / (n : ℝ)) * (1 - η * lam) ^ (2 * T_dec) := by
        have hwdiv : (traj t).2.2.2 ^ 2 / (n : ℝ) ≤ m₀ ^ 2 / (n : ℝ) * (1 - η * lam) ^ (2 * T_dec) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hw2 hn_pos.le
        linarith
      linarith
    have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) := Function.iterate_succ_apply' _ _ _
    set a := 2 * η * E t; set b := a / (n : ℝ); set c := η * lam
    have hG_next : G (t + 1) = (1 - c + a) ^ 2 * G t + 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by
      simpa [G, hstep_eq, a, c, E, M] using grokRed_G_step n η lam (traj t)
    have hM_next : M (t + 1) = (1 - c + b) ^ 2 * M t + 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by
      simpa [M, hstep_eq, b, a, c, E, G, div_eq_mul_inv] using grokRed_M_step n η lam (traj t)
    have ha0 : 0 ≤ a := mul_nonneg (by linarith) hi.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
    have hb_le_a : b ≤ a := div_le_self ha0 (by exact_mod_cast (by omega : 1 ≤ n))
    have hbound : lam / 2 - E (t + 1) ≤ (1 - η) * max 0 (lam / 2 - E t) + c * ε := by
      by_cases hE_hi : lam / 2 ≤ E t
      · have hac : c ≤ a := by simp only [a, c]; nlinarith only [hη, hE_hi]
        have hG_inc : G (t + 1) - G t ≤ (a - c) * (3 * G t + 4 * (traj t).2.1 ^ 2) +
            4 * c * (traj t).2.1 ^ 2 := by
          rw [hG_next]
          have h1 : (1 - c + a) ^ 2 - 1 ≤ 3 * (a - c) := by nlinarith [show a ≤ 1 / 3 by nlinarith]
          have h2 : 4 * a * (1 - c) * (traj t).2.1 ^ 2 ≤ 4 * a * (traj t).2.1 ^ 2 := by
            nlinarith [sq_nonneg (traj t).2.1]
          nlinarith [hi.2.2.2.2.2.2.2.2.1]
        have hM_inc : M (t + 1) - M t ≤ (a - c) * (3 * M t + 4 * (traj t).2.2.2 ^ 2 / (n : ℝ)) +
            4 * c * ((traj t).2.2.2 ^ 2 / (n : ℝ)) := by
          rw [hM_next]
          have h1 : (1 - c + b) ^ 2 - 1 ≤ 3 * (a - c) := by nlinarith [show b ≤ 1 / 3 by nlinarith]
          have h2 : 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 ≤
              4 * b * (traj t).2.2.2 ^ 2 := by nlinarith [sq_nonneg (traj t).2.2.2]
          have h3 : 4 * b * (traj t).2.2.2 ^ 2 =
              4 * (a - c) * ((traj t).2.2.2 ^ 2 / (n : ℝ)) +
              4 * c * ((traj t).2.2.2 ^ 2 / (n : ℝ)) := by simp only [b]; ring
          nlinarith [hi.2.2.2.2.2.2.2.2.2.2.1]
        have hGM_sum : 3 * G t + 3 * M t + 4 * ((traj t).2.1 ^ 2 + (traj t).2.2.2 ^ 2 / (n : ℝ)) ≤
            3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ) := by
          have hGM1 : G t + M t ≤ 1 := by linarith [hi.2.2.2.2.2.2.2.2.2.2.2.2.1]
          have hv2 : (traj t).2.1 ^ 2 ≤ r₀ ^ 2 := by
            have h1 := le_trans hi.2.2.2.1 (mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by linarith) (by linarith)))
            nlinarith [hi.2.1]
          have hw2 : (traj t).2.2.2 ^ 2 ≤ m₀ ^ 2 := by
            have h1 := le_trans hi.2.2.2.2.2.2.2.1 (mul_le_of_le_one_right hm₀.le (pow_le_one₀ (by linarith) (by linarith)))
            nlinarith [hi.2.2.2.2.2.1]
          have hwd : (traj t).2.2.2 ^ 2 / (n : ℝ) ≤ m₀ ^ 2 / (n : ℝ) :=
            div_le_div_of_nonneg_right hw2 hn_pos.le
          linarith
        have hstep_small : 2 * η * (3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ)) ≤ 1 := by
          nlinarith [hstep, show (0 : ℝ) ≤ 3 / (n : ℝ) by positivity]
        have hmain : (a - c) * (3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ)) ≤ E t - lam / 2 := by
          have hfac : a - c = 2 * η * (E t - lam / 2) := by simp only [a, c]; ring
          rw [hfac, mul_assoc, mul_comm (E t - lam / 2), ← mul_assoc]
          exact mul_le_of_le_one_left (by linarith) hstep_small
        have hinc_tot : (G (t + 1) - G t) + (M (t + 1) - M t) ≤ (E t - lam / 2) + c * ε := by
          have h1 : (a - c) * (3 * G t + 3 * M t + 4 * ((traj t).2.1 ^ 2 + (traj t).2.2.2 ^ 2 / (n : ℝ))) ≤
              (a - c) * (3 + 4 * r₀ ^ 2 + 4 * m₀ ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hGM_sum (by linarith)
          have h2 : 4 * c * ((traj t).2.1 ^ 2 + (traj t).2.2.2 ^ 2 / (n : ℝ)) ≤ c * ε := by
            nlinarith
          linarith
        have hsub : lam / 2 - E (t + 1) = lam / 2 - E t + ((G (t + 1) - G t) + (M (t + 1) - M t)) := by
          simp only [E]; ring
        have hmax_nn : 0 ≤ (1 - η) * max 0 (lam / 2 - E t) :=
          mul_nonneg (by linarith) (le_max_left _ _)
        linarith
      · push_neg at hE_hi
        have hac : a ≤ c := by simp only [a, c]; nlinarith only [hη, hE_hi]
        have hG_inc : G (t + 1) - G t ≤ -(c - a) * G t + 4 * c * (traj t).2.1 ^ 2 := by
          rw [hG_next]
          have h1 : (1 - c + a) ^ 2 - 1 ≤ -(c - a) := by nlinarith
          have h2 : 4 * a * (1 - c) * (traj t).2.1 ^ 2 ≤ 4 * c * (traj t).2.1 ^ 2 := by
            nlinarith [sq_nonneg (traj t).2.1]
          nlinarith [hi.2.2.2.2.2.2.2.2.1]
        have hM_inc : M (t + 1) - M t ≤ -(c - a) * M t + 4 * c * ((traj t).2.2.2 ^ 2 / (n : ℝ)) := by
          rw [hM_next]
          have h1 : (1 - c + b) ^ 2 - 1 ≤ -(c - a) := by nlinarith
          have h2 : 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 ≤ 4 * c * ((traj t).2.2.2 ^ 2 / (n : ℝ)) := by
            have hbc : b ≤ c / (n : ℝ) := div_le_div_of_nonneg_right hac hn_pos.le
            have : 4 * b * (1 - c) ≤ 4 * b := by nlinarith
            have hbw : 4 * b * (traj t).2.2.2 ^ 2 ≤ 4 * (c / (n : ℝ)) * (traj t).2.2.2 ^ 2 := by
              nlinarith [sq_nonneg (traj t).2.2.2]
            have heq : 4 * (c / (n : ℝ)) * (traj t).2.2.2 ^ 2 =
                4 * c * ((traj t).2.2.2 ^ 2 / (n : ℝ)) := by ring
            nlinarith [sq_nonneg (traj t).2.2.2]
          nlinarith [hi.2.2.2.2.2.2.2.2.2.2.1]
        have hGM_lb : 1 / 2 ≤ G t + M t := by simp only [E] at hEt_hi; linarith
        have hca : -(c - a) * (G t + M t) ≤ -η * (lam / 2 - E t) := by
          have : c - a = 2 * η * (lam / 2 - E t) := by simp only [a, c]; ring
          nlinarith
        have hsub : lam / 2 - E (t + 1) = lam / 2 - E t + ((G (t + 1) - G t) + (M (t + 1) - M t)) := by
          simp only [E]; ring
        have hmax_eq : max 0 (lam / 2 - E t) = lam / 2 - E t := max_eq_right (by linarith)
        rw [hmax_eq]; nlinarith
    exact max_le (add_nonneg (mul_nonneg (by linarith) (le_max_left _ _)) (by positivity)) hbound
  have hE_rec : ∀ t : ℕ, T_rec ≤ t → lam / 2 - 2 * lam * ε ≤ E t := by
    set T0 := max T_mem T_dec
    have hgeom : ∀ k : ℕ,
        max 0 (lam / 2 - E (T0 + k)) ≤ (1 - η) ^ k * (lam / 2) + lam * ε := fun k => by
      induction k with
      | zero =>
          simp only [Nat.add_zero, pow_zero, one_mul]
          have h0 : 0 ≤ E T0 := (hinv T0).2.2.2.2.2.2.2.2.2.2.2.2.1
          have : max 0 (lam / 2 - E T0) ≤ lam / 2 := max_le (by linarith) (by linarith)
          nlinarith
      | succ k ih =>
          rw [← Nat.add_assoc]
          have hs := hΔ_step (T0 + k) (Nat.le_add_right T0 k)
          calc max 0 (lam / 2 - E (T0 + k + 1))
              ≤ (1 - η) * ((1 - η) ^ k * (lam / 2) + lam * ε) + η * lam * ε := by
                  nlinarith
            _ = (1 - η) ^ (k + 1) * (lam / 2) + lam * ε := by rw [pow_succ']; ring
    have hstay : ∀ k : ℕ, max 0 (lam / 2 - E (T_rec + k)) ≤ 2 * lam * ε := fun k => by
      induction k with
      | zero =>
          simp only [Nat.add_zero]
          have hle : T0 + T_r ≤ T_rec := by
            simp only [T0, T_rec]; omega
          have hstep_from : ∀ j : ℕ,
              max 0 (lam / 2 - E (T0 + T_r + j)) ≤ 2 * lam * ε := fun j => by
            induction j with
            | zero =>
                simp only [Nat.add_zero]
                have h1 := hgeom T_r
                nlinarith [hT_r]
            | succ j ihj =>
                rw [← Nat.add_assoc]
                have hs := hΔ_step (T0 + T_r + j) (by omega)
                nlinarith
          have := hstep_from (T_rec - (T0 + T_r))
          rwa [Nat.add_sub_cancel' hle] at this
      | succ k ihk =>
          rw [← Nat.add_assoc]
          have hs := hΔ_step (T_rec + k) (by omega)
          nlinarith
    intro t ht
    have := hstay (t - T_rec)
    rw [Nat.add_sub_cancel' ht] at this
    have := le_trans (le_max_right 0 (lam / 2 - E t)) this
    linarith
  -- Step 2: Ratio contraction `m(t) / u_g(t)` for all `t ≥ T_rec`, giving `M(t) ≤ ε_M` for all `t ≥ T_M`
  set ρr : ℝ := 1 - η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))
  have hρr_nn : 0 ≤ ρr := by
    have : η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) ≤ η * lam / 4 := by
      have h1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      have h2 : η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) =
          (η * lam / 4) * (((n : ℝ) - 1) / (n : ℝ)) := by ring
      rw [h2]; nlinarith
    simp only [ρr]; linarith
  have hratio_decay : ∀ k : ℕ,
      (traj (T_rec + k)).2.2.1 ≤ (m₀ / r₀) * ρr ^ k * (traj (T_rec + k)).1 := fun k => by
    induction k with
    | zero =>
        simp only [Nat.add_zero, pow_zero, mul_one]
        have hi := hinv T_rec
        have := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]; linarith
    | succ k ih =>
        rw [← Nat.add_assoc]
        have hi := hinv (T_rec + k)
        have hEk := hE_rec (T_rec + k) (Nat.le_add_right T_rec k)
        have hEk_lb : lam / 4 ≤ E (T_rec + k) := by nlinarith
        have hstep_eq : traj (T_rec + k + 1) = grokRedStep n η lam (traj (T_rec + k)) := Function.iterate_succ_apply' _ _ _
        set a := 2 * η * E (T_rec + k); set b := a / (n : ℝ); set c := η * lam
        have hm_eq : (traj (T_rec + k + 1)).2.2.1 = (traj (T_rec + k)).2.2.1 * (1 - c + b) := by
          simp [hstep_eq, grokRedStep, b, a, c, E, G, M]; ring
        have hug_eq : (traj (T_rec + k + 1)).1 = (traj (T_rec + k)).1 * (1 - c + a) := by
          simp [hstep_eq, grokRedStep, a, c, E, G, M]; ring
        have hfac : 1 - c + b ≤ ρr * (1 - c + a) := by
          have ha_le : a ≤ 1 / 3 := by nlinarith [hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          have hden_le : 1 - c + a ≤ 2 := by linarith
          have hdiff : η * ((n : ℝ) - 1) * lam / (2 * (n : ℝ)) ≤ a - b := by
            have : a - b = 2 * η * E (T_rec + k) * (((n : ℝ) - 1) / (n : ℝ)) := by
              simp only [b, a]; field_simp [hn_pos.ne']
            rw [this]
            have hn1 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) :=
              div_nonneg (by have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n); linarith) hn_pos.le
            have : η * ((n : ℝ) - 1) * lam / (2 * (n : ℝ)) =
                2 * η * (lam / 4) * (((n : ℝ) - 1) / (n : ℝ)) := by ring
            rw [this]; nlinarith
          have : (η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))) * (1 - c + a) ≤ a - b := by
            have hnn : 0 ≤ η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              exact div_nonneg (mul_nonneg (mul_nonneg hη.le (by linarith)) hlam.le) (by linarith)
            calc (η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))) * (1 - c + a)
                ≤ (η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))) * 2 :=
                    mul_le_mul_of_nonneg_left hden_le hnn
              _ = η * ((n : ℝ) - 1) * lam / (2 * (n : ℝ)) := by ring
              _ ≤ a - b := hdiff
          simp only [ρr]; linarith
        rw [hm_eq, hug_eq, pow_succ]
        have hpos_m : 0 ≤ (m₀ / r₀) * ρr ^ k := mul_nonneg (div_nonneg hm₀.le hr₀.le) (pow_nonneg hρr_nn k)
        calc (traj (T_rec + k)).2.2.1 * (1 - c + b)
            ≤ ((m₀ / r₀) * ρr ^ k * (traj (T_rec + k)).1) * (ρr * (1 - c + a)) :=
                mul_le_mul ih hfac (by linarith [div_nonneg (mul_nonneg (by linarith) hi.2.2.2.2.2.2.2.2.2.2.2.2.1) hn_pos.le])
                  (mul_nonneg hpos_m hi.1.le)
          _ = (m₀ / r₀) * (ρr ^ k * ρr) * ((traj (T_rec + k)).1 * (1 - c + a)) := by ring
  have hM_small : ∀ t : ℕ, T_M ≤ t → M t ≤ ε_M := fun t ht => by
    have ht_rec : T_rec ≤ t := le_trans hT_rec_le ht
    have h1 := hratio_decay (t - T_rec)
    rw [Nat.add_sub_cancel' ht_rec] at h1
    have hi := hinv t
    have hsq := pow_le_pow_left₀ hi.2.2.2.2.1.le h1 2
    have hpow_le : ρr ^ (2 * (t - T_rec)) ≤ ρr ^ (2 * (T_M - T_rec)) :=
      pow_le_pow_of_le_one hρr_nn (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have : 0 ≤ η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ)) :=
          div_nonneg (mul_nonneg (mul_nonneg hη.le (by linarith)) hlam.le) (by linarith)
        simp only [ρr]; linarith) (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right ht T_rec))
    have hMt_le : M t ≤ (traj t).2.2.1 ^ 2 := by simp only [M]; nlinarith [sq_nonneg (traj t).2.2.2]
    calc M t ≤ (m₀ / r₀) ^ 2 * ρr ^ (2 * (t - T_rec)) * (traj t).1 ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (t - T_rec) 2] at hsq; linarith
      _ ≤ (m₀ / r₀) ^ 2 * ρr ^ (2 * (T_M - T_rec)) * (1 + r₀ ^ 2) := by
            have hnn1 : 0 ≤ (m₀ / r₀) ^ 2 * ρr ^ (2 * (t - T_rec)) := by positivity
            have hnn2 : 0 ≤ (1 + r₀ ^ 2 : ℝ) := by positivity
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)) hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              (sq_nonneg _) (by positivity)
      _ = (1 + r₀ ^ 2) * (m₀ / r₀) ^ 2 * ρr ^ (2 * (T_M - T_rec)) := by ring
      _ ≤ ε_M := hT_M
  -- Step 3: For `t ≥ T_M`, `G(t) ≥ 1/4`, pulling `E(t) - lam/2` down geometrically to `3*lam*ε_M`!
  have hH_step : ∀ t : ℕ, T_M ≤ t →
      max 0 (E (t + 1) - lam / 2) ≤ (1 - η) * max 0 (E t - lam / 2) + 2 * η * lam * ε_M :=
    fun t ht => by
      have hi := hinv t
      have hMt := hM_small t ht
      have hEt_hi : E t ≤ 1 / 2 := by
        have := hp1 t (le_trans (le_trans (le_max_left _ _) hT_rec_le) ht); nlinarith
      have hGt_lb : 1 / 4 ≤ G t := by simp only [E] at hEt_hi; linarith
      have hstep_eq : traj (t + 1) = grokRedStep n η lam (traj t) := Function.iterate_succ_apply' _ _ _
      set a := 2 * η * E t; set b := a / (n : ℝ); set c := η * lam
      have hG_next : G (t + 1) = (1 - c + a) ^ 2 * G t + 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by
        simpa [G, hstep_eq, a, c, E, M] using grokRed_G_step n η lam (traj t)
      have hM_next : M (t + 1) = (1 - c + b) ^ 2 * M t + 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by
        simpa [M, hstep_eq, b, a, c, E, G, div_eq_mul_inv] using grokRed_M_step n η lam (traj t)
      have ha0 : 0 ≤ a := mul_nonneg (by linarith) hi.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hb0 : 0 ≤ b := div_nonneg ha0 hn_pos.le
      have hM_lb : -2 * c * ε_M ≤ M (t + 1) - M t := by
        rw [hM_next]
        have h1 : 1 - 2 * c ≤ (1 - c + b) ^ 2 := by nlinarith [hb0, sq_nonneg (b - c)]
        have h2 : 0 ≤ 4 * b * (1 - c) * (traj t).2.2.2 ^ 2 := by positivity
        nlinarith [hi.2.2.2.2.2.2.2.2.2.2.1]
      have hbd : E (t + 1) - lam / 2 ≤ (1 - η) * max 0 (E t - lam / 2) + 2 * c * ε_M := by
        by_cases hE_ge : lam / 2 ≤ E t
        · have hG_lb_inc : η * (E t - lam / 2) ≤ G (t + 1) - G t := by
            rw [hG_next]
            have h1 : 2 * (a - c) ≤ (1 - c + a) ^ 2 - 1 := by nlinarith [sq_nonneg (a - c)]
            have h2 : 0 ≤ 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by positivity
            have h3 : 2 * (a - c) * G t ≥ η * (E t - lam / 2) := by
              have : a - c = 2 * η * (E t - lam / 2) := by simp only [a, c]; ring
              nlinarith
            nlinarith [hi.2.2.2.2.2.2.2.2.1]
          have hsub : E (t + 1) - lam / 2 = E t - lam / 2 - (G (t + 1) - G t) - (M (t + 1) - M t) := by
            simp only [E]; ring
          have hmax_eq : max 0 (E t - lam / 2) = E t - lam / 2 := max_eq_right (by linarith)
          rw [hmax_eq]; linarith
        · push_neg at hE_ge
          have hG_lb_inc : -2 * (c - a) * G t ≤ G (t + 1) - G t := by
            rw [hG_next]
            have h1 : -2 * (c - a) ≤ (1 - c + a) ^ 2 - 1 := by nlinarith [sq_nonneg (c - a)]
            have h2 : 0 ≤ 4 * a * (1 - c) * (traj t).2.1 ^ 2 := by positivity
            nlinarith [hi.2.2.2.2.2.2.2.2.1]
          have hsub : E (t + 1) - lam / 2 = E t - lam / 2 - (G (t + 1) - G t) - (M (t + 1) - M t) := by
            simp only [E]; ring
          have hca : 2 * (c - a) * G t ≤ lam / 2 - E t := by
            have : c - a = 2 * η * (lam / 2 - E t) := by simp only [a, c]; ring
            nlinarith [hi.2.2.2.2.2.2.2.2.2.1]
          have hmax_nn : 0 ≤ (1 - η) * max 0 (E t - lam / 2) :=
            mul_nonneg (by linarith) (le_max_left _ _)
          linarith
      exact max_le (add_nonneg (mul_nonneg (by linarith) (le_max_left _ _)) (by positivity))
        (by simpa [c, mul_assoc] using hbd)
  have hH_decay : ∀ k : ℕ,
      max 0 (E (T_M + k) - lam / 2) ≤
        (1 - η) ^ k * ((n : ℝ) * lam / 2 + 2 * η * lam) + 2 * lam * ε_M := fun k => by
    induction k with
    | zero =>
        simp only [Nat.add_zero, pow_zero, one_mul]
        have hE0 := hp1 T_M (le_trans (le_max_left _ _) hT_rec_le)
        have : max 0 (E T_M - lam / 2) ≤ (n : ℝ) * lam / 2 + 2 * η * lam :=
          max_le (by positivity) (by linarith)
        nlinarith
    | succ k ih =>
        rw [← Nat.add_assoc]
        have hs := hH_step (T_M + k) (Nat.le_add_right T_M k)
        calc max 0 (E (T_M + k + 1) - lam / 2)
            ≤ (1 - η) * ((1 - η) ^ k * ((n : ℝ) * lam / 2 + 2 * η * lam) + 2 * lam * ε_M) +
                2 * η * lam * ε_M := by nlinarith
          _ = (1 - η) ^ (k + 1) * ((n : ℝ) * lam / 2 + 2 * η * lam) + 2 * lam * ε_M := by
                rw [pow_succ']; ring
  have hE_hi_all : ∀ k : ℕ, E (T_grok + k) ≤ lam / 2 + 3 * lam * ε_M := fun k => by
    induction k with
    | zero =>
        simp only [Nat.add_zero, T_grok]
        have h1 := hH_decay T_fin
        have h2 : E (T_M + T_fin) - lam / 2 ≤ max 0 (E (T_M + T_fin) - lam / 2) := le_max_right _ _
        linarith
    | succ k ih =>
        rw [← Nat.add_assoc]
        have hs := hH_step (T_grok + k) (by omega)
        have hmax : max 0 (E (T_grok + k) - lam / 2) ≤ 3 * lam * ε_M :=
          max_le (by positivity) (by linarith)
        have h2 : E (T_grok + k + 1) - lam / 2 ≤ max 0 (E (T_grok + k + 1) - lam / 2) :=
          le_max_right _ _
        nlinarith
  intro t ht
  have hi := hinv t
  have hMt := hM_small t (by omega)
  have hElo := hE_rec t (by omega)
  have hEhi : E t ≤ lam / 2 + 3 * lam * ε_M := by
    have := hE_hi_all (t - T_grok); rwa [Nat.add_sub_cancel' ht] at this
  have hGlo : 1 - lam / 2 - (1 + 3 * lam) * ε_M ≤ G t := by simp only [E] at hEhi; linarith
  have hE_nn : 0 ≤ E t := hi.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1mG_nn : 0 ≤ 1 - G t := by linarith [hi.2.2.2.2.2.2.2.2.2.1]
  refine ⟨hMt, hElo, hEhi, hGlo, ?_, ?_⟩
  · nlinarith
  · nlinarith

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
        (by simp [r0]) (by norm_num) hstep (T_mem := 18) (T_plat := 2000) hT_mem hplat t ht1 ht2).2.2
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
    set T_rec := max 18 (T_dec + T_r)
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
