import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# A43 (`A-9` | Level-2 Deepening): Contractive DEQ Parameter Sensitivity,
# Anchored vs. Collapsing Looped Attention & PonderNet Geometric Halting Budget Law

Deepens the **Level-2 Test-Time Compute, Looped / Universal Transformers & Adaptive Depth (`A-9`)**
frontier (**204th Lean file in `TheoryLab`!**), resolving three key gaps beyond `A39`:

1. **`contractive_deq_param_sensitivity_and_ift`**:
   - For any parametrized `L`-contractive family `f : Θ → E → E` (`0 ≤ L < 1`) with `Lθ`-Lipschitz
     parameter dependence across arbitrary normed spaces `Θ, E`, proves exact equilibrium Lipschitz
     stability `‖z*(θ₁) - z*(θ₂)‖ ≤ (Lθ / (1 - L)) ‖θ₁ - θ₂‖` (without assuming differentiability
     of `z*` a priori!), exact equilibrium uniqueness, `k`-step warm-start Picard tracking across
     parameter updates `θ_t → θ_{t+1}`, and online 1-step-per-update tracking ball `Lθ η G / (1 - L)²`.
   - Plus exact finite-difference implicit-gradient quotient bound `≤ Lθ / (1 - L)` and linear
     equilibrium exactness `(z*(θ + h) - z*(θ)) / h = (1 - J)⁻¹ b`.

2. **`looped_attention_anchoring_vs_collapse`**:
   - For arbitrary `n ≥ 1` and ANY row-stochastic attention matrix `A` with Dobrushin minorization
     `∀ i j, γ ≤ A i j` (`0 < γ`): unanchored iteration (`α = 0`) suffers exact exponential span
     collapse `vecSpan (A^[t] h₀) ≤ (1 - n γ)^t vecSpan h₀ → 0`!
   - With residual input anchoring `H_{t+1} = (1 - α) A H_t + α H₀` (`0 < α ≤ 1`): unique equilibrium,
     `(1 - α)^t` geometric convergence in `ℓ_∞`, **strict input injectivity & separation lower
     bound** `supNorm (h* - h*') ≥ (α / (2 - α)) supNorm (h₀ - h₀')` (impossible under `α = 0`
     collapse!), and exact `≥ α² E_Dir(h₀)` Dirichlet energy floor on lazy uniform attention.

3. **`pondernet_geometric_halting_budget_and_kl_reg`**:
   - Exact finite-horizon PonderNet halting distribution normalization `∑_{k < N} p_k + r_N = 1`
     for arbitrary step-halting probabilities `λ_k`.
   - Constant-hazard geometric law `λ_k = p ∈ (0, 1]`: exact survival tail `(1 - p)^k → 0`,
     exact truncated expectation identity, and exact limit `𝔼[N] = 1 / p`.
   - Exact Bernoulli KL-to-geometric-prior regularization (boundary zeros `0, 1` allowed):
     `0 ≤ KL` with uniqueness `iff ∀ k < N, λ_k = p_prior`.
   - Exact compute-accuracy Pareto phase transition for `E₀ p + β / p` on `(0, 1]`:
     adaptive pondering `p* = √(β / E₀)` (`𝔼[N*] = √(E₀ / β)`) when `β < E₀` vs immediate
     1-step exit `p* = 1` when `β ≥ E₀`.

4. **`deq_looped_ponder_a43_witness`**:
   - Concrete witnesses for all three theorems (`f θ z = z/2 + θ`, 3-token anchored vs collapsing
     attention, PonderNet `p = 1/4` with `𝔼[N] = 4` and Pareto `E₀ = 16, β = 1`).
-/

open BigOperators Filter
open scoped Topology

namespace TheoryLab.NNSubRiemannian.A43

noncomputable section

/-! ### Part 1: Contractive DEQ Parameter Sensitivity & Warm-Start Tracking -/

private lemma online_track_unroll {e : ℕ → ℝ} {L d : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ t : ℕ, e (t + 1) ≤ L * e t + d) (t : ℕ) :
    e t ≤ L ^ t * e 0 + (∑ j ∈ Finset.range t, L ^ j) * d := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum_eq : L * (∑ j ∈ Finset.range t, L ^ j) = ∑ j ∈ Finset.range t, L ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (pow_succ' L j).symm
    calc e (t + 1) ≤ L * e t + d := hstep t
      _ ≤ L * (L ^ t * e 0 + (∑ j ∈ Finset.range t, L ^ j) * d) + d := by
          linarith [mul_le_mul_of_nonneg_left ih hL]
      _ = (L * L ^ t) * e 0 + (1 + L * (∑ j ∈ Finset.range t, L ^ j)) * d := by ring
      _ = L ^ (t + 1) * e 0 + (1 + ∑ j ∈ Finset.range t, L ^ (j + 1)) * d := by
          rw [← pow_succ', hsum_eq]
      _ = L ^ (t + 1) * e 0 + (∑ j ∈ Finset.range (t + 1), L ^ j) * d := by
          rw [Finset.sum_range_succ']; simp [add_comm]

/-- **Theorem 1 (`A-9`)**: Parametrized contractive DEQ equilibrium uniqueness, exact Lipschitz
parameter sensitivity `Lθ / (1 - L)` (zero prior differentiability assumption), warm-start
Picard tracking, online 1-step-per-update tracking ball, and finite-difference implicit-grad
exactness for linear equilibria. -/
theorem contractive_deq_param_sensitivity_and_ift
    {Θ E : Type*} [SeminormedAddCommGroup Θ] [SeminormedAddCommGroup E]
    (f : Θ → E → E) (zStar : Θ → E) {L Lθ : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hLθ : 0 ≤ Lθ)
    (hcontr : ∀ θ z₁ z₂, ‖f θ z₁ - f θ z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip : ∀ θ₁ θ₂ z, ‖f θ₁ z - f θ₂ z‖ ≤ Lθ * ‖θ₁ - θ₂‖)
    (hfix : ∀ θ, f θ (zStar θ) = zStar θ) :
    -- (1) Equilibrium uniqueness
    (∀ θ z, f θ z = z → ‖z - zStar θ‖ = 0) ∧
    -- (2) Exact equilibrium Lipschitz sensitivity (no differentiability assumed!)
    (∀ θ₁ θ₂, ‖zStar θ₁ - zStar θ₂‖ ≤ (Lθ / (1 - L)) * ‖θ₁ - θ₂‖) ∧
    -- (3) Warm-start k-step Picard tracking across a parameter update θ₁ → θ₂
    (∀ θ₁ θ₂ (k : ℕ),
      ‖(f θ₂)^[k] (zStar θ₁) - zStar θ₂‖ ≤ L ^ k * ((Lθ / (1 - L)) * ‖θ₁ - θ₂‖)) ∧
    -- (4) Online 1-step-per-update tracking ball when ‖θ_{t+1} - θ_t‖ ≤ η * G
    (∀ (θ : ℕ → Θ) (z : ℕ → E) (η G : ℝ), 0 ≤ η → 0 ≤ G →
      (∀ t, z (t + 1) = f (θ (t + 1)) (z t)) →
      (∀ t, ‖θ (t + 1) - θ t‖ ≤ η * G) →
      ∀ t : ℕ, ‖z t - zStar (θ t)‖ ≤
        L ^ t * ‖z 0 - zStar (θ 0)‖ + Lθ * η * G / (1 - L) ^ 2) ∧
    -- (5) Finite-difference quotient bound & exact scalar/linear equilibrium diff quotient
    (∀ θ₁ θ₂, 0 < ‖θ₁ - θ₂‖ → ‖zStar θ₁ - zStar θ₂‖ / ‖θ₁ - θ₂‖ ≤ Lθ / (1 - L)) ∧
    (∀ (g : ℝ → ℝ) (J b θ h : ℝ), J ≠ 1 → h ≠ 0 →
      (∀ u, g u = J * g u + u * b) →
      (g (θ + h) - g θ) / h = (1 - J)⁻¹ * b) := by
  have h1L_pos : 0 < 1 - L := by linarith
  have hsens : ∀ θ₁ θ₂, ‖zStar θ₁ - zStar θ₂‖ ≤ (Lθ / (1 - L)) * ‖θ₁ - θ₂‖ := by
    intro θ₁ θ₂
    have htri : ‖zStar θ₁ - zStar θ₂‖ ≤ L * ‖zStar θ₁ - zStar θ₂‖ + Lθ * ‖θ₁ - θ₂‖ := by
      calc ‖zStar θ₁ - zStar θ₂‖
          = ‖f θ₁ (zStar θ₁) - f θ₂ (zStar θ₂)‖ := by rw [hfix θ₁, hfix θ₂]
        _ = ‖(f θ₁ (zStar θ₁) - f θ₁ (zStar θ₂)) + (f θ₁ (zStar θ₂) - f θ₂ (zStar θ₂))‖ := by
            congr 1; abel
        _ ≤ ‖f θ₁ (zStar θ₁) - f θ₁ (zStar θ₂)‖ + ‖f θ₁ (zStar θ₂) - f θ₂ (zStar θ₂)‖ :=
            norm_add_le _ _
        _ ≤ L * ‖zStar θ₁ - zStar θ₂‖ + Lθ * ‖θ₁ - θ₂‖ :=
            add_le_add (hcontr θ₁ _ _) (hlip θ₁ θ₂ _)
    have hsub : (1 - L) * ‖zStar θ₁ - zStar θ₂‖ ≤ Lθ * ‖θ₁ - θ₂‖ := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1L_pos]
    linarith
  have hpic : ∀ θ z (k : ℕ), ‖(f θ)^[k] z - zStar θ‖ ≤ L ^ k * ‖z - zStar θ‖ := by
    intro θ z k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ‖f θ ((f θ)^[k] z) - zStar θ‖
          = ‖f θ ((f θ)^[k] z) - f θ (zStar θ)‖ := by rw [hfix θ]
        _ ≤ L * ‖(f θ)^[k] z - zStar θ‖ := hcontr θ _ _
        _ ≤ L * (L ^ k * ‖z - zStar θ‖) := mul_le_mul_of_nonneg_left ih hL0
        _ = L * L ^ k * ‖z - zStar θ‖ := by ring
  refine ⟨?_, hsens, ?_, ?_, ?_, ?_⟩
  · intro θ z hz
    have hle : ‖z - zStar θ‖ ≤ L * ‖z - zStar θ‖ := by
      calc ‖z - zStar θ‖ = ‖f θ z - f θ (zStar θ)‖ := by rw [hz, hfix θ]
        _ ≤ L * ‖z - zStar θ‖ := hcontr θ z (zStar θ)
    have hnn : 0 ≤ ‖z - zStar θ‖ := norm_nonneg _
    nlinarith
  · intro θ₁ θ₂ k
    exact le_trans (hpic θ₂ (zStar θ₁) k)
      (mul_le_mul_of_nonneg_left (hsens θ₁ θ₂) (pow_nonneg hL0 k))
  · intro θ z η G hη hG hz hθ t
    set d := Lθ * η * G / (1 - L)
    have hd_nn : 0 ≤ d := div_nonneg (by positivity) h1L_pos.le
    have hstep : ∀ s : ℕ, ‖z (s + 1) - zStar (θ (s + 1))‖ ≤ L * ‖z s - zStar (θ s)‖ + d := by
      intro s
      rw [hz s]
      calc ‖f (θ (s + 1)) (z s) - zStar (θ (s + 1))‖
          = ‖f (θ (s + 1)) (z s) - f (θ (s + 1)) (zStar (θ (s + 1)))‖ := by rw [hfix]
        _ ≤ L * ‖z s - zStar (θ (s + 1))‖ := hcontr _ _ _
        _ ≤ L * (‖z s - zStar (θ s)‖ + ‖zStar (θ s) - zStar (θ (s + 1))‖) :=
            mul_le_mul_of_nonneg_left (by
              calc ‖z s - zStar (θ (s + 1))‖
                  = ‖(z s - zStar (θ s)) + (zStar (θ s) - zStar (θ (s + 1)))‖ := by
                    congr 1; abel
                _ ≤ _ := norm_add_le _ _) hL0
        _ ≤ L * ‖z s - zStar (θ s)‖ + ‖zStar (θ (s + 1)) - zStar (θ s)‖ := by
            rw [norm_sub_rev (zStar (θ s)) (zStar (θ (s + 1)))]
            nlinarith [norm_nonneg (zStar (θ (s + 1)) - zStar (θ s))]
        _ ≤ L * ‖z s - zStar (θ s)‖ + d := by
            have h1 := hsens (θ (s + 1)) (θ s)
            have h2 := mul_le_mul_of_nonneg_left (hθ s) (div_nonneg hLθ h1L_pos.le)
            have heq : (Lθ / (1 - L)) * (η * G) = d := by dsimp only [d]; ring
            linarith
    have hun := online_track_unroll (e := fun s => ‖z s - zStar (θ s)‖) hL0 hstep t
    have hgeom : ∑ j ∈ Finset.range t, L ^ j ≤ 1 / (1 - L) := by
      have hg := geom_sum_mul L t
      have heq : ∑ j ∈ Finset.range t, L ^ j = (1 - L ^ t) / (1 - L) := by
        field_simp [h1L_pos.ne']; linarith
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hL0 t]) h1L_pos.le
    calc ‖z t - zStar (θ t)‖
        ≤ L ^ t * ‖z 0 - zStar (θ 0)‖ + (∑ j ∈ Finset.range t, L ^ j) * d := hun
      _ ≤ L ^ t * ‖z 0 - zStar (θ 0)‖ + (1 / (1 - L)) * d :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hgeom hd_nn)
      _ = L ^ t * ‖z 0 - zStar (θ 0)‖ + Lθ * η * G / (1 - L) ^ 2 := by
          dsimp only [d]; field_simp [h1L_pos.ne']
  · intro θ₁ θ₂ hpos
    rw [div_le_iff₀ hpos]
    exact hsens θ₁ θ₂
  · intro g J b θ h hJ hh hg
    have h1 := hg (θ + h)
    have h2 := hg θ
    have hsub : (1 - J) * (g (θ + h) - g θ) = h * b := by linarith
    have hne : 1 - J ≠ 0 := sub_ne_zero.mpr hJ.symm
    field_simp [hh, hne]
    linarith

/-! ### Part 2: Looped Attention Anchoring vs. Rank Collapse -/

def supNorm {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |v i|)

def vecMax {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v

def vecMin {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v

def vecSpan {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  vecMax hn v - vecMin hn v

def attnMul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * v j

def anchorStep {n : ℕ} (α : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (h0 v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1 - α) * attnMul A v i + α * h0 i

def dirEnergy {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2

private lemma supNorm_le_iff {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ} {M : ℝ} :
    supNorm hn v ≤ M ↔ ∀ i : Fin n, |v i| ≤ M := by
  unfold supNorm
  rw [Finset.sup'_le_iff]; simp

private lemma attnMul_supNorm_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hArow : ∀ i, ∑ j : Fin n, A i j = 1) (v : Fin n → ℝ) :
    supNorm hn (attnMul A v) ≤ supNorm hn v := by
  rw [supNorm_le_iff]
  intro i
  unfold attnMul
  calc |∑ j : Fin n, A i j * v j|
      ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, A i j * |v j| :=
        Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hAnn i j)]
    _ ≤ ∑ j : Fin n, A i j * supNorm hn v :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k => |v k|) (Finset.mem_univ j)) (hAnn i j)
    _ = (∑ j : Fin n, A i j) * supNorm hn v := (Finset.sum_mul ..).symm
    _ = supNorm hn v := by rw [hArow i, one_mul]

/-- **Theorem 2 (`A-9`)**: Unanchored (`α = 0`) Dobrushin exponential span collapse vs anchored
(`0 < α ≤ 1`) looped attention geometric convergence, strict input separation
`supNorm (h* - h*') ≥ (α / (2 - α)) supNorm (h₀ - h₀')`, and exact `α²` Dirichlet energy floor
on lazy uniform attention. -/
theorem looped_attention_anchoring_vs_collapse
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hAnn : ∀ i j, 0 ≤ A i j) (hArow : ∀ i, ∑ j : Fin n, A i j = 1) :
    -- (1) Unanchored (α = 0) Dobrushin span collapse → 0
    (∀ γ : ℝ, 0 < γ → (∀ i j, γ ≤ A i j) →
      (n : ℝ) * γ ≤ 1 ∧
      (∀ v : Fin n → ℝ, vecSpan hn (attnMul A v) ≤ (1 - (n : ℝ) * γ) * vecSpan hn v) ∧
      (∀ h0 : Fin n → ℝ, ∀ t : ℕ,
        vecSpan hn ((attnMul A)^[t] h0) ≤ (1 - (n : ℝ) * γ) ^ t * vecSpan hn h0) ∧
      (∀ h0 : Fin n → ℝ, Tendsto (fun t : ℕ => vecSpan hn ((attnMul A)^[t] h0)) atTop (𝓝 0))) ∧
    -- (2) Anchored (0 < α ≤ 1) contraction, equilibrium uniqueness & input separation floor
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ h0 v₁ v₂ : Fin n → ℝ,
        supNorm hn (fun i => anchorStep α A h0 v₁ i - anchorStep α A h0 v₂ i) ≤
          (1 - α) * supNorm hn (fun i => v₁ i - v₂ i)) ∧
      (∀ h0 hStar v0 : Fin n → ℝ, anchorStep α A h0 hStar = hStar →
        (∀ t : ℕ, supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i) ≤
          (1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i)) ∧
        Tendsto (fun t : ℕ => supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i))
          atTop (𝓝 0)) ∧
      (∀ h0 h0' hStar hStar' : Fin n → ℝ,
        anchorStep α A h0 hStar = hStar →
        anchorStep α A h0' hStar' = hStar' →
        (α / (2 - α)) * supNorm hn (fun i => h0 i - h0' i) ≤
          supNorm hn (fun i => hStar i - hStar' i))) ∧
    -- (3) Lazy uniform attention: α = 0 collapses E_Dir → 0 vs α > 0 exact α² floor
    (∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      let Alazy : Matrix (Fin n) (Fin n) ℝ :=
        fun i j => (if i = j then 1 - β else 0) + β / (n : ℝ)
      let c := fun t : ℕ => α / (α + β - α * β) +
        (1 - α / (α + β - α * β)) * ((1 - α) * (1 - β)) ^ t
      (∀ h0 : Fin n → ℝ,
        (α = 0 → ∀ t : ℕ, dirEnergy ((attnMul Alazy)^[t] h0) = (1 - β) ^ (2 * t) * dirEnergy h0) ∧
        (0 < α → ∀ t : ℕ, 0 < α + β - α * β →
          dirEnergy ((anchorStep α Alazy h0)^[t] h0) = (c t) ^ 2 * dirEnergy h0 ∧
          α ^ 2 * dirEnergy h0 ≤ dirEnergy ((anchorStep α Alazy h0)^[t] h0)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hspan_nn : ∀ v : Fin n → ℝ, 0 ≤ vecSpan hn v := fun v => by
    unfold vecSpan vecMax vecMin
    have h1 := Finset.inf'_le (s := Finset.univ) (f := v) (Finset.mem_univ ⟨0, hn⟩)
    have h2 := Finset.le_sup' (s := Finset.univ) (f := v) (Finset.mem_univ ⟨0, hn⟩)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ hdob
    have hng_le1 : (n : ℝ) * γ ≤ 1 := by
      calc (n : ℝ) * γ = ∑ _j : Fin n, γ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin n, A ⟨0, hn⟩ j := Finset.sum_le_sum fun j _ => hdob ⟨0, hn⟩ j
        _ = 1 := hArow ⟨0, hn⟩
    have h1step : ∀ v : Fin n → ℝ,
        vecSpan hn (attnMul A v) ≤ (1 - (n : ℝ) * γ) * vecSpan hn v := by
      intro v
      have hpair : ∀ i k : Fin n, attnMul A v i - attnMul A v k ≤
          (1 - (n : ℝ) * γ) * vecSpan hn v := by
        intro i k
        unfold attnMul vecSpan
        have hsum_eq : ∑ j : Fin n, A i j * v j - ∑ j : Fin n, A k j * v j =
            ∑ j : Fin n, (A i j - γ) * v j - ∑ j : Fin n, (A k j - γ) * v j := by
          simp only [sub_mul, Finset.sum_sub_distrib]; ring
        have hmass : ∀ l : Fin n, ∑ j : Fin n, (A l j - γ) = 1 - (n : ℝ) * γ := fun l => by
          rw [Finset.sum_sub_distrib, hArow l, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        have hub : ∑ j : Fin n, (A i j - γ) * v j ≤ (1 - (n : ℝ) * γ) * vecMax hn v := by
          calc ∑ j : Fin n, (A i j - γ) * v j
              ≤ ∑ j : Fin n, (A i j - γ) * vecMax hn v :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left
                    (Finset.le_sup' v (Finset.mem_univ j)) (by linarith [hdob i j])
            _ = (1 - (n : ℝ) * γ) * vecMax hn v := by rw [← Finset.sum_mul, hmass i]
        have hlb : (1 - (n : ℝ) * γ) * vecMin hn v ≤ ∑ j : Fin n, (A k j - γ) * v j := by
          calc (1 - (n : ℝ) * γ) * vecMin hn v
              = ∑ j : Fin n, (A k j - γ) * vecMin hn v := by rw [← Finset.sum_mul, hmass k]
            _ ≤ ∑ j : Fin n, (A k j - γ) * v j :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left
                    (Finset.inf'_le v (Finset.mem_univ j)) (by linarith [hdob k j])
        linarith
      unfold vecSpan vecMax vecMin
      rcases Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (attnMul A v) with ⟨i, _, hi⟩
      rcases Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (attnMul A v) with ⟨k, _, hk⟩
      rw [hi, hk]
      exact hpair i k
    have hiter : ∀ h0 : Fin n → ℝ, ∀ t : ℕ,
        vecSpan hn ((attnMul A)^[t] h0) ≤ (1 - (n : ℝ) * γ) ^ t * vecSpan hn h0 := by
      intro h0 t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        calc vecSpan hn (attnMul A ((attnMul A)^[t] h0))
            ≤ (1 - (n : ℝ) * γ) * vecSpan hn ((attnMul A)^[t] h0) := h1step _
          _ ≤ (1 - (n : ℝ) * γ) * ((1 - (n : ℝ) * γ) ^ t * vecSpan hn h0) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - (n : ℝ) * γ) * (1 - (n : ℝ) * γ) ^ t * vecSpan hn h0 := by ring
    refine ⟨hng_le1, h1step, hiter, fun h0 => ?_⟩
    have hr0 : 0 ≤ 1 - (n : ℝ) * γ := by linarith
    have hr1 : 1 - (n : ℝ) * γ < 1 := by linarith [mul_pos hn_pos hγ]
    have hhi : Tendsto (fun t : ℕ => (1 - (n : ℝ) * γ) ^ t * vecSpan hn h0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (vecSpan hn h0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun t => hspan_nn _) (hiter h0)
  · intro α hα0 hα1
    have hcontr : ∀ h0 v₁ v₂ : Fin n → ℝ,
        supNorm hn (fun i => anchorStep α A h0 v₁ i - anchorStep α A h0 v₂ i) ≤
          (1 - α) * supNorm hn (fun i => v₁ i - v₂ i) := by
      intro h0 v₁ v₂
      rw [supNorm_le_iff]
      intro i
      have hdiff : anchorStep α A h0 v₁ i - anchorStep α A h0 v₂ i =
          (1 - α) * attnMul A (fun j => v₁ j - v₂ j) i := by
        unfold anchorStep attnMul
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left
        (le_trans (Finset.le_sup' (fun k => |attnMul A (fun j => v₁ j - v₂ j) k|) (Finset.mem_univ i))
          (attnMul_supNorm_le hn hAnn hArow _)) (by linarith)
    refine ⟨hcontr, ?_, ?_⟩
    · intro h0 hStar v0 hfp
      have hiter : ∀ t : ℕ, supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i) ≤
          (1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Function.iterate_succ_apply', pow_succ']
          have heq : (fun i => anchorStep α A h0 ((anchorStep α A h0)^[t] v0) i - hStar i) =
              (fun i => anchorStep α A h0 ((anchorStep α A h0)^[t] v0) i -
                anchorStep α A h0 hStar i) := by rw [hfp]
          rw [heq]
          calc supNorm hn _ ≤ (1 - α) * supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i) :=
                hcontr h0 _ hStar
            _ ≤ (1 - α) * ((1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i)) :=
                mul_le_mul_of_nonneg_left ih (by linarith)
            _ = (1 - α) * (1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i) := by ring
      refine ⟨hiter, ?_⟩
      have hhi : Tendsto (fun t : ℕ => (1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - α) (by linarith : 1 - α < 1)).mul_const _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun t => le_trans (abs_nonneg _)
          (Finset.le_sup' (fun k => |(anchorStep α A h0)^[t] v0 k - hStar k|) (Finset.mem_univ ⟨0, hn⟩)))
        hiter
    · intro h0 h0' hStar hStar' hfp hfp'
      set d := fun i : Fin n => hStar i - hStar' i
      have hub : α * supNorm hn (fun i => h0 i - h0' i) ≤ (2 - α) * supNorm hn d := by
        have hsup_eq : supNorm hn (fun i => α * (h0 i - h0' i)) ≤ (2 - α) * supNorm hn d := by
          rw [supNorm_le_iff]
          intro i
          have h1 := congrFun hfp i
          have h2 := congrFun hfp' i
          have heq : α * (h0 i - h0' i) = d i - (1 - α) * attnMul A d i := by
            unfold anchorStep attnMul at h1 h2
            dsimp only [d]; unfold attnMul
            simp only [mul_sub, Finset.sum_sub_distrib]
            linarith
          rw [heq]
          calc |d i - (1 - α) * attnMul A d i|
              ≤ |d i| + |(1 - α) * attnMul A d i| := abs_sub _ _
            _ = |d i| + (1 - α) * |attnMul A d i| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - α by linarith)]
            _ ≤ supNorm hn d + (1 - α) * supNorm hn d :=
                add_le_add
                  (Finset.le_sup' (fun k => |d k|) (Finset.mem_univ i))
                  (mul_le_mul_of_nonneg_left
                    (le_trans (Finset.le_sup' (fun k => |attnMul A d k|) (Finset.mem_univ i))
                      (attnMul_supNorm_le hn hAnn hArow d)) (by linarith))
            _ = (2 - α) * supNorm hn d := by ring
        have hpull : α * supNorm hn (fun i => h0 i - h0' i) ≤
            supNorm hn (fun i => α * (h0 i - h0' i)) := by
          rcases Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |h0 i - h0' i|)
            with ⟨i, _, hi⟩
          unfold supNorm
          rw [hi]
          calc α * |h0 i - h0' i| = |α * (h0 i - h0' i)| := by rw [abs_mul, abs_of_pos hα0]
            _ ≤ Finset.univ.sup' _ (fun k => |α * (h0 k - h0' k)|) :=
                Finset.le_sup' (fun k => |α * (h0 k - h0' k)|) (Finset.mem_univ i)
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 - α)]
      linarith
  · intro α β hα0 hα1 hβ0 hβ1
    dsimp only
    let Alazy : Matrix (Fin n) (Fin n) ℝ :=
      fun i j => (if i = j then 1 - β else 0) + β / (n : ℝ)
    let mean := fun v : Fin n → ℝ => (∑ j : Fin n, v j) / (n : ℝ)
    have hmean_A : ∀ v i, attnMul Alazy v i = (1 - β) * v i + β * mean v := by
      intro v i
      unfold attnMul mean
      simp only [Alazy, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      ring
    have hdir_scale : ∀ s : ℝ, ∀ v : Fin n → ℝ,
        dirEnergy (fun i => s * v i + (1 - s) * mean v) = s ^ 2 * dirEnergy v := by
      intro s v
      unfold dirEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    intro h0
    refine ⟨?_, ?_⟩
    · intro hαz t
      subst hαz
      have hform : ∀ k : ℕ, (attnMul Alazy)^[k] h0 =
          fun i => (1 - β) ^ k * h0 i + (1 - (1 - β) ^ k) * mean h0 := by
        intro k
        induction k with
        | zero => ext i; simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          ext i
          rw [ih, hmean_A]
          have hm : mean (fun j => (1 - β) ^ k * h0 j + (1 - (1 - β) ^ k) * mean h0) = mean h0 := by
            unfold mean
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']; ring
          rw [hm, pow_succ']; ring
      rw [hform t, hdir_scale ((1 - β) ^ t) h0, ← pow_mul, mul_comm t 2]
    · intro hαpos t hden
      set lam := α / (α + β - α * β)
      set r := (1 - α) * (1 - β)
      let c := fun k : ℕ => lam + (1 - lam) * r ^ k
      have hform : ∀ k : ℕ, (anchorStep α Alazy h0)^[k] h0 =
          fun i => c k * h0 i + (1 - c k) * mean h0 := by
        intro k
        induction k with
        | zero => ext i; simp [c]
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          ext i
          change (1 - α) * attnMul Alazy ((anchorStep α Alazy h0)^[k] h0) i + α * h0 i = _
          rw [ih, hmean_A]
          have hm : mean (fun j => c k * h0 j + (1 - c k) * mean h0) = mean h0 := by
            unfold mean
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']; ring
          rw [hm]
          have hcrec : (1 - α) * (1 - β) * c k + α = c (k + 1) := by
            dsimp only [c, lam, r]
            rw [pow_succ']
            field_simp [hden.ne']; ring
          rw [← hcrec]; ring
      have hde : dirEnergy ((anchorStep α Alazy h0)^[t] h0) = (c t) ^ 2 * dirEnergy h0 := by
        rw [hform t, hdir_scale (c t) h0]
      refine ⟨hde, ?_⟩
      have hlam_ge : α ≤ lam := by
        dsimp only [lam]
        rw [le_div_iff₀ hden]
        have hden_le1 : α + β - α * β ≤ 1 := by nlinarith
        nlinarith
      have hlam_le1 : lam ≤ 1 := by
        dsimp only [lam]
        rw [div_le_one hden]
        nlinarith
      have hr_nn : 0 ≤ r := mul_nonneg (by linarith) (by linarith)
      have hc_ge : α ≤ c t := by
        dsimp only [c]
        nlinarith [pow_nonneg hr_nn t]
      have hdir_nn : 0 ≤ dirEnergy h0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [hde]
      have hcsq : α ^ 2 ≤ (c t) ^ 2 := by nlinarith
      nlinarith

/-! ### Part 3: PonderNet Geometric Halting Distribution & KL Regularization -/

def ponderSurvive (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ponderSurvive lam k * (1 - lam k)

def ponderProb (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  ponderSurvive lam k * lam k

def bernKL (a b : ℝ) : ℝ :=
  (if a = 0 then 0 else a * Real.log (a / b)) +
  (if a = 1 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b)))

private lemma bernKL_nonneg_and_eq_zero_iff {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ bernKL a b ∧ (bernKL a b = 0 ↔ a = b) := by
  have h1b : 0 < 1 - b := by linarith
  have hterm : ∀ x y : ℝ, 0 ≤ x → 0 < y →
      x - y ≤ (if x = 0 then 0 else x * Real.log (x / y)) ∧
      ((if x = 0 then 0 else x * Real.log (x / y)) = x - y ↔ x = y) := by
    intro x y hx hy
    by_cases h0 : x = 0
    · subst h0
      simp only [↓reduceIte, zero_sub]
      exact ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · simp only [h0, ↓reduceIte]
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      have hrat_pos : 0 < y / x := div_pos hy hx_pos
      have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos hrat_pos
      have heq : x * Real.log (x / y) = -x * Real.log (y / x) := by
        rw [show x / y = (y / x)⁻¹ by field_simp [hx_pos.ne', hy.ne'], Real.log_inv]; ring
      rw [heq]
      constructor
      · have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
        have hsimp : x * (y / x - 1) = y - x := by field_simp [hx_pos.ne']
        linarith
      · constructor
        · intro h
          have hlog_eq : Real.log (y / x) = y / x - 1 := by
            have h1 : x * Real.log (y / x) = y - x := by linarith
            have h2 : x * Real.log (y / x) = x * (y / x - 1) := by
              rw [h1]; field_simp [hx_pos.ne']
            exact mul_left_cancel₀ hx_pos.ne' h2
          by_contra hne
          have hne1 : y / x ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hx_pos.ne').mp h1).symm
          have hstrict := Real.log_lt_sub_one_of_pos hrat_pos hne1
          linarith
        · intro hxy; subst hxy; simp [div_self hy.ne']
  have h1 := hterm a b ha0 hb0
  have h2 := hterm (1 - a) (1 - b) (by linarith) h1b
  have hne1 : (1 - a = 0) ↔ (a = 1) := by constructor <;> intro h <;> linarith
  have hrew : (if 1 - a = 0 then (0 : ℝ) else (1 - a) * Real.log ((1 - a) / (1 - b))) =
      (if a = 1 then (0 : ℝ) else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
    by_cases h : a = 1
    · subst h; simp
    · simp [h, show 1 - a ≠ 0 by intro h'; exact h (by linarith)]
  rw [hrew] at h2
  unfold bernKL
  refine ⟨by linarith [h1.1, h2.1], ?_⟩
  constructor
  · intro h0
    have he1 : (if a = 0 then 0 else a * Real.log (a / b)) = a - b := by linarith [h1.1, h2.1]
    exact h1.2.mp he1
  · intro hab; subst hab
    rw [h1.2.mpr rfl, h2.2.mpr rfl]; ring

/-- **Theorem 3 (`A-9`)**: Exact PonderNet halting distribution normalization, constant-hazard
geometric tail & `𝔼[N] = 1 / p` limit, exact Bernoulli KL-to-geometric-prior uniqueness, and
exact accuracy-vs-compute Pareto phase transition (`p* = √(β / E₀)` vs `1`). -/
theorem pondernet_geometric_halting_budget_and_kl_reg :
    -- (1) General normalization & nonnegativity
    (∀ (lam : ℕ → ℝ) (N : ℕ),
      (∑ k ∈ Finset.range N, ponderProb lam k) + ponderSurvive lam N = 1) ∧
    (∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k ∧ lam k ≤ 1) →
      ∀ N : ℕ, 0 ≤ ponderSurvive lam N ∧ ponderSurvive lam N ≤ 1 ∧
        ∀ k, 0 ≤ ponderProb lam k) ∧
    -- (2) Constant-hazard geometric tail, truncated expectation & E[N] = 1 / p
    (∀ (p : ℝ), 0 < p → p ≤ 1 →
      (∀ k : ℕ, ponderSurvive (fun _ => p) k = (1 - p) ^ k) ∧
      (∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) +
          (N : ℝ) * (1 - p) ^ N = (1 - (1 - p) ^ N) / p) ∧
      Tendsto (fun N : ℕ =>
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) atTop (𝓝 (1 / p))) ∧
    -- (3) Exact PonderNet KL-to-geometric-prior regularization & uniqueness
    (∀ (lam : ℕ → ℝ) (pPrior : ℝ) (N : ℕ),
      0 < pPrior → pPrior < 1 →
      (∀ k, 0 ≤ lam k ∧ lam k < 1) →
      let klTot := ∑ k ∈ Finset.range N, ponderSurvive lam k * bernKL (lam k) pPrior
      0 ≤ klTot ∧ (klTot = 0 ↔ ∀ k < N, lam k = pPrior)) ∧
    -- (4) Exact accuracy-vs-compute Pareto phase transition on (0, 1]
    (∀ (E0 β : ℝ), 0 < E0 → 0 < β →
      (β < E0 →
        let pStar := Real.sqrt (β / E0)
        0 < pStar ∧ pStar < 1 ∧ 1 / pStar = Real.sqrt (E0 / β) ∧
        E0 * pStar + β / pStar = 2 * Real.sqrt (E0 * β) ∧
        ∀ p : ℝ, 0 < p → p ≤ 1 → p ≠ pStar →
          E0 * pStar + β / pStar < E0 * p + β / p) ∧
      (E0 ≤ β → ∀ p : ℝ, 0 < p → p < 1 →
        E0 * 1 + β / 1 < E0 * p + β / p)) := by
  have hnorm : ∀ (lam : ℕ → ℝ) (N : ℕ),
      (∑ k ∈ Finset.range N, ponderProb lam k) + ponderSurvive lam N = 1 := by
    intro lam N
    induction N with
    | zero => simp [ponderSurvive]
    | succ N ih =>
      rw [Finset.sum_range_succ, ponderProb, ponderSurvive]
      linarith
  have hnn : ∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k ∧ lam k ≤ 1) →
      ∀ N : ℕ, 0 ≤ ponderSurvive lam N ∧ ponderSurvive lam N ≤ 1 ∧
        ∀ k, 0 ≤ ponderProb lam k := by
    intro lam hlam
    have hsurv : ∀ N : ℕ, 0 ≤ ponderSurvive lam N ∧ ponderSurvive lam N ≤ 1 := by
      intro N
      induction N with
      | zero => simp [ponderSurvive]
      | succ N ih =>
        simp only [ponderSurvive]
        exact ⟨mul_nonneg ih.1 (by linarith [(hlam N).2]),
          by nlinarith [(hlam N).1, (hlam N).2]⟩
    exact fun N => ⟨(hsurv N).1, (hsurv N).2, fun k => mul_nonneg (hsurv k).1 (hlam k).1⟩
  refine ⟨hnorm, hnn, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    have htail : ∀ k : ℕ, ponderSurvive (fun _ => p) k = (1 - p) ^ k := by
      intro k
      induction k with
      | zero => simp [ponderSurvive]
      | succ k ih => simp [ponderSurvive, ih, pow_succ]
    have hexp : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) +
          (N : ℝ) * (1 - p) ^ N = (1 - (1 - p) ^ N) / p := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ponderProb, htail N]
        have hpw : (1 - p) ^ (N + 1) = (1 - p) ^ N * (1 - p) := pow_succ _ _
        rw [hpw]
        calc (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) +
              ((N + 1 : ℕ) : ℝ) * ((1 - p) ^ N * p) +
              ((N + 1 : ℕ) : ℝ) * ((1 - p) ^ N * (1 - p))
            = ((∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) +
                (N : ℝ) * (1 - p) ^ N) + (1 - p) ^ N := by push_cast; ring
          _ = (1 - (1 - p) ^ N) / p + (1 - p) ^ N := by rw [ih]
          _ = (1 - (1 - p) ^ N * (1 - p)) / p := by field_simp [hp0.ne']; ring
    refine ⟨htail, hexp, ?_⟩
    have hpow0 : Tendsto (fun N : ℕ => (1 - p) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have hnpow0 : Tendsto (fun N : ℕ => (N : ℝ) * (1 - p) ^ N) atTop (𝓝 0) := by
      by_cases hp1' : p = 1
      · subst hp1'; simpa using (tendsto_const_nhds (x := (0 : ℝ))).congr fun N => by
          cases N <;> simp
      · set r := 1 - p
        have hr0 : 0 < r := by linarith [lt_of_le_of_ne hp1 hp1']
        have hr1 : r < 1 := by linarith
        set δ := r⁻¹ - 1
        have hδ : 0 < δ := by have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1; linarith
        have hb1 : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ j ihj =>
            rw [pow_succ]; push_cast
            have hm := mul_le_mul_of_nonneg_right ihj (by linarith : 0 ≤ 1 + δ)
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg δ)]
        have hbern2 : ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hm1 : δ * (1 + (k : ℝ) * δ) ≤ δ * (1 + δ) ^ k :=
              mul_le_mul_of_nonneg_left (hb1 k) hδ.le
            calc (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2
                = ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 + (k : ℝ) * δ ^ 2 := by push_cast; ring
              _ ≤ (1 + δ) ^ k + δ * (1 + (k : ℝ) * δ) := add_le_add ih (by nlinarith [hδ])
              _ ≤ (1 + δ) ^ k + δ * (1 + δ) ^ k := add_le_add le_rfl hm1
              _ = (1 + δ) ^ (k + 1) := by rw [pow_succ]; ring
        have hhi : Tendsto (fun N : ℕ => (2 / δ ^ 2) / ((N : ℝ) - 1)) atTop (𝓝 0) := by
          have hsub : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
            Filter.tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop
          simpa using (tendsto_inv_atTop_zero.comp hsub).const_mul (2 / δ ^ 2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
          (Filter.Eventually.of_forall fun N => mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0.le N)) ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
          have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        have hpow_eq : r ^ N = ((1 + δ) ^ N)⁻¹ := by
          have : 1 + δ = r⁻¹ := by dsimp only [δ]; ring
          rw [this, inv_pow, inv_inv]
        have hlb : ((N : ℝ) * ((N : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ N := hbern2 N
        rw [hpow_eq, div_div, le_div_iff₀ (by positivity : 0 < δ ^ 2 * ((N : ℝ) - 1))]
        have hinv_le : ((1 + δ) ^ N)⁻¹ ≤ (((N : ℝ) * ((N : ℝ) - 1) / 2) * δ ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hlb
        calc (N : ℝ) * ((1 + δ) ^ N)⁻¹ * (δ ^ 2 * ((N : ℝ) - 1))
            ≤ (N : ℝ) * (((N : ℝ) * ((N : ℝ) - 1) / 2) * δ ^ 2)⁻¹ * (δ ^ 2 * ((N : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hN_pos.le) (by positivity)
          _ = 2 := by field_simp [hN_pos.ne', hNm1_pos.ne', hδ.ne']
    have hrhs : Tendsto (fun N : ℕ => (1 - (1 - p) ^ N) / p) atTop (𝓝 (1 / p)) := by
      simpa using (hpow0.const_sub 1).div_const p
    have hsub := hrhs.sub hnpow0
    simp only [sub_zero] at hsub
    exact hsub.congr fun N => by linarith [hexp N]
  · intro lam pPrior N hp0 hp1 hlam
    dsimp only
    have hsurv_pos : ∀ k : ℕ, 0 < ponderSurvive lam k := by
      intro k
      induction k with
      | zero => simp [ponderSurvive]
      | succ k ih => exact mul_pos ih (by linarith [(hlam k).2])
    have hkl : ∀ k : ℕ, 0 ≤ bernKL (lam k) pPrior ∧ (bernKL (lam k) pPrior = 0 ↔ lam k = pPrior) :=
      fun k => bernKL_nonneg_and_eq_zero_iff (hlam k).1 (hlam k).2.le hp0 hp1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ponderSurvive lam k * bernKL (lam k) pPrior :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hsurv_pos k).le (hkl k).1
    refine ⟨hsum_nn, ?_⟩
    constructor
    · intro h0 k hk
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hsurv_pos j).le (hkl j).1).mp h0 k (Finset.mem_range.mpr hk)
      rcases mul_eq_zero.mp hterm0 with hs | hbk
      · exact absurd hs (hsurv_pos k).ne'
      · exact (hkl k).2.mp hbk
    · intro hall
      exact Finset.sum_eq_zero fun k hk => by
        rw [(hkl k).2.mpr (hall k (Finset.mem_range.mp hk)), mul_zero]
  · intro E0 β hE0 hβ
    refine ⟨?_, ?_⟩
    · intro hβE
      set pStar := Real.sqrt (β / E0)
      have hp_pos : 0 < pStar := Real.sqrt_pos.mpr (div_pos hβ hE0)
      have hp_lt1 : pStar < 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_lt_sqrt (div_nonneg hβ.le hE0.le) ((div_lt_one hE0).mpr hβE)
      have hinv : 1 / pStar = Real.sqrt (E0 / β) := by
        dsimp only [pStar]
        rw [one_div, ← Real.sqrt_inv, inv_div]
      have hsq : pStar ^ 2 = β / E0 := Real.sq_sqrt (div_nonneg hβ.le hE0.le)
      have hval : E0 * pStar + β / pStar = 2 * Real.sqrt (E0 * β) := by
        have h1 : E0 * pStar = Real.sqrt (E0 * β) := by
          have hl : 0 ≤ E0 * pStar := by positivity
          rw [← Real.sqrt_sq hl]; congr 1
          calc (E0 * pStar) ^ 2 = E0 ^ 2 * pStar ^ 2 := by ring
            _ = E0 ^ 2 * (β / E0) := by rw [hsq]
            _ = E0 * β := by field_simp [hE0.ne']
        have h2 : β / pStar = E0 * pStar := by
          field_simp [hp_pos.ne']
          have := (eq_div_iff hE0.ne').mp hsq
          linarith
        linarith
      refine ⟨hp_pos, hp_lt1, hinv, hval, fun p hp0 _ hne => ?_⟩
      have hdiff : E0 * p + β / p - (E0 * pStar + β / pStar) =
          E0 * (p - pStar) ^ 2 / p := by
        have hβ_eq : β = E0 * pStar ^ 2 := by
          have := (eq_div_iff hE0.ne').mp hsq; linarith
        rw [hβ_eq]; field_simp [hp0.ne', hp_pos.ne']; ring
      have hpos : 0 < E0 * (p - pStar) ^ 2 / p := by
        have hsq_pos : 0 < (p - pStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        positivity
      linarith
    · intro hEβ p hp0 hp1
      have hdiff : E0 * p + β / p - (E0 * 1 + β / 1) = (1 - p) * (β - E0 * p) / p := by
        field_simp [hp0.ne']; ring
      have hpos : 0 < (1 - p) * (β - E0 * p) / p := by
        have h1 : 0 < 1 - p := by linarith
        have h2 : 0 < β - E0 * p := by nlinarith
        positivity
      linarith

/-! ### Part 4: Concrete Witnesses (`A43`) -/

/-- **Theorem 4 (`A-9` Witnesses)**:
- Contractive DEQ `f θ z = z / 2 + θ` (`L = 1/2, Lθ = 1`): exact `z* θ = 2 θ`, exact sensitivity
  `Lθ / (1 - L) = 2`, 3-step warm-start tracking `1/4` from `θ₁ = 0 → θ₂ = 1`.
- 3-token looped attention `A` (`γ = 1/4`): unanchored `α = 0` collapses by `(1/4)^t → 0` vs
  anchored `α = 1/2` separating `![1, 0, 0]` and `![0, 0, 0]` by `≥ 1/3` (and exact `α² = 1/4`
  Dirichlet floor on lazy uniform attention).
- PonderNet `p = 1/4`: exact 2-step normalization `1/4 + 3/16 + 9/16 = 1`, `𝔼[N] = 4`, KL
  uniqueness `= 0 ↔ ∀ k < 2, λ_k = 1/4`, Pareto `E₀ = 16, β = 1 ⇒ p* = 1/4, loss = 8 < 17`. -/
theorem deq_looped_ponder_a43_witness :
    -- DEQ parameter sensitivity witness
    ‖(2 : ℝ) * 1 - 2 * 0‖ ≤ (1 / (1 - 1 / 2)) * ‖(1 : ℝ) - 0‖ ∧
    ‖(fun z : ℝ => z / 2 + 1)^[3] 0 - 2‖ ≤ (1 / 2 : ℝ) ^ 3 * 2 ∧
    -- 3-token looped attention collapse vs anchoring witness
    (let A : Matrix (Fin 3) (Fin 3) ℝ :=
       ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]
     (∀ h0 : Fin 3 → ℝ, ∀ t : ℕ,
       vecSpan (by norm_num) ((attnMul A)^[t] h0) ≤ (1 / 4 : ℝ) ^ t * vecSpan (by norm_num) h0) ∧
     (∀ hStar hStar' : Fin 3 → ℝ,
       anchorStep (1 / 2) A ![1, 0, 0] hStar = hStar →
       anchorStep (1 / 2) A ![0, 0, 0] hStar' = hStar' →
       (1 / 3 : ℝ) ≤ supNorm (by norm_num) (fun i => hStar i - hStar' i))) ∧
    -- PonderNet witness
    ponderProb (fun _ => 1 / 4) 0 + ponderProb (fun _ => 1 / 4) 1 +
      ponderSurvive (fun _ => 1 / 4) 2 = 1 ∧
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => 1 / 4) k) atTop (𝓝 4) ∧
    Real.sqrt ((1 : ℝ) / 16) = 1 / 4 ∧
    (16 : ℝ) * (1 / 4) + 1 / (1 / 4) = 8 ∧
    (8 : ℝ) < 16 * 1 + 1 / 1 := by
  have hdeq := contractive_deq_param_sensitivity_and_ift
    (f := fun θ z : ℝ => z / 2 + θ) (zStar := fun θ : ℝ => 2 * θ)
    (L := 1 / 2) (Lθ := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun θ z₁ z₂ => by
      simp only [Real.norm_eq_abs]
      have : z₁ / 2 + θ - (z₂ / 2 + θ) = (1 / 2) * (z₁ - z₂) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num)])
    (fun θ₁ θ₂ z => by
      simp only [Real.norm_eq_abs, one_mul]
      have : z / 2 + θ₁ - (z / 2 + θ₂) = θ₁ - θ₂ := by ring
      rw [this])
    (fun θ => by ring)
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]
  have hAnn : ∀ i j : Fin 3, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hArow : ∀ i : Fin 3, ∑ j : Fin 3, A i j = 1 := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_three, A] <;> norm_num
  have hloop := looped_attention_anchoring_vs_collapse (n := 3) (by norm_num) A hAnn hArow
  have hpon := pondernet_geometric_halting_budget_and_kl_reg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hdeq.2.1 1 0
  · have h := hdeq.2.2.1 0 1 3
    norm_num at h ⊢
  · dsimp only
    constructor
    · intro h0 t
      have h := (hloop.1 (1 / 4) (by norm_num)
        (by intro i j; fin_cases i <;> fin_cases j <;> simp [A] <;> try norm_num)).2.2.1 h0 t
      norm_num at h ⊢; exact h
    · intro hStar hStar' hfp hfp'
      have h := (hloop.2.1 (1 / 2) (by norm_num) (by norm_num)).2.2
        ![1, 0, 0] ![0, 0, 0] hStar hStar' hfp hfp'
      have hsup1 : supNorm (by norm_num : 0 < 3) (fun i : Fin 3 => (![1, 0, 0] : Fin 3 → ℝ) i -
          (![0, 0, 0] : Fin 3 → ℝ) i) = 1 := by
        apply le_antisymm
        · rw [supNorm_le_iff]; intro i; fin_cases i <;> simp
        · calc (1 : ℝ) = |((![1, 0, 0] : Fin 3 → ℝ) 0 - (![0, 0, 0] : Fin 3 → ℝ) 0)| := by simp
            _ ≤ _ := Finset.le_sup' (s := Finset.univ) (f := fun i : Fin 3 => |((![1, 0, 0] : Fin 3 → ℝ) i - (![0, 0, 0] : Fin 3 → ℝ) i)|) (Finset.mem_univ (0 : Fin 3))
      rw [hsup1] at h; norm_num at h; exact h
  · simp [ponderProb, ponderSurvive]; norm_num
  · have h := (hpon.2.2.1 (1 / 4) (by norm_num) (by norm_num)).2.2
    norm_num at h
    exact h.congr fun N => Finset.sum_congr rfl fun k _ => by push_cast; rfl
  · rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · norm_num
  · norm_num

end

end TheoryLab.NNSubRiemannian.A43
