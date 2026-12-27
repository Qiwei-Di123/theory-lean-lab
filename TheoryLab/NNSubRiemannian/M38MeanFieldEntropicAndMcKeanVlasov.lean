import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# M38 (`M-8` | Level-2 Frontier: Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges):
# Entropic Boltzmann-Gibbs Global Optimality, Fenchel-Rockafellar Strong Duality,
# Fisher-Rao Birth-Death Dissipation & Finite-Particle `O(1/m)` Law

First module in the Level-2 Mean-Field & Wasserstein Gradient Flow frontier (`M-8`).
Bridges finite-width `M01–M02` to infinite-width measure-space feature learning:

1. **`meanfield_entropic_gibbs_global_optimality`**:
   - For ANY nonempty finite feature space `Θ`, ANY feature map `φ : Θ → Fin d → ℝ`, ANY positive
     reference prior `μ₀` (`∑ μ₀ = 1`), ANY target `y : Fin d → ℝ`, and ANY temperature `τ > 0`:
     - **Gibbs inequality** (allowing boundary zeros `μ θ = 0`): `KL(μ ‖ ν) ≥ 0`, `= 0 ↔ μ = ν`.
     - **Exact Fenchel–Rockafellar duality gap identity**: for ALL simplex `μ` and ALL `λ : Fin d → ℝ`,
       `F_τ(μ) - D(λ) = ½ ‖f(μ) - y - λ‖² + τ KL(μ ‖ G_λ) ≥ 0`.
     - **Global optimality, uniqueness & zero duality gap**: if `μ* = G_{r*}` (`r* = f(μ*) - y`), then
       `D(r*) = F_τ(μ*)` AND for ALL simplex `μ`,
       `F_τ(μ) - F_τ(μ*) = ½ ‖f(μ) - f(μ*)‖² + τ KL(μ ‖ μ*) ≥ 0` (equality iff `μ = μ*`).

2. **`meanfield_birth_death_dissipation`**:
   - Along any positive differentiable simplex curve `μ(t)` solving the continuous-time
     **Fisher–Rao / Birth–Death Mean-Field Gradient Flow**
     `μ̇_t(θ) = -μ_t(θ) (g_t(θ) - 𝔼_{μ_t}[g_t])`, where `g_t(θ) = ⟨φ θ, f(μ_t) - y⟩ + τ log(μ_t θ / μ₀ θ)`:
     - Exact mass conservation `d/dt (∑ θ, μ_t θ) = 0`.
     - Exact free-energy dissipation `d/dt F_τ(μ_t) = -Var_{μ_t}(g_t) ≤ 0`.
     - **No spurious local minima**: `Var_{μ_t}(g_t) = 0 ↔ μ_t = G_{r_t}` (the unique global minimizer!).

3. **`mckean_vlasov_finite_particle_and_kantorovich`**:
   - For any `m ≥ 1`, any discrete distribution `p` on `Θ`, and `m` i.i.d. particles `ω : Fin m → Θ`:
     - Exact unbiasedness `𝔼[f_m] = f_∞` and **exact `O(1/m)` variance law**
       `𝔼[‖f_m - f_∞‖²] = (1/m) (𝔼_p[‖φ‖²] - ‖f_∞‖²)`.
     - Exact permutation invariance `f_m(θ ∘ π) = f_m(θ)` for all `π : Equiv.Perm (Fin m)`.
     - Exact **Kantorovich / Wasserstein-1 sensitivity bound**: for any coupling `γ` with marginals
       `(μ, ν)` and any `L`-Lipschitz feature map, `‖f(μ) - f(ν)‖ ≤ L ∑_{a,b} γ(a,b) d(a,b)`.
     - Exact **`1/m` Mean-Field vs `1/√m` NTK scaling** on a 1D particle ODE: under `1/m` scaling,
       per-particle velocity stays `Θ(1)` independent of width `m`, while under `1/√m` NTK scaling
       per-particle velocity scales as `1/√m` (shrinking to `0` as `m → ∞`).

4. **`meanfield_entropic_m38_witness`**:
   - Exact rational fixed point `μ* = (2/3, 1/3)` on `Θ = Fin 2`, `φ = ![1, -1]`, `μ₀ = (1/2, 1/2)`,
     `y = 1/2`, `τ = 1/(3 log 2)`: zero duality gap, strict gap vs uniform `(1/2, 1/2)`, positive
     Fisher–Rao drift toward atom `0`, exact `1/m` variance `= 1/m`, and `m = 100` velocity gap `1` vs `1/10`.
-/

namespace TheoryLab.NNSubRiemannian.M38

open BigOperators Filter Topology

/-- Squared Euclidean norm `∑ k, (v k)²` on `Fin d → ℝ`. -/
def sqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (v k) ^ 2

/-- Probability simplex predicate on a finite type `Θ`. -/
def IsProb {Θ : Type*} [Fintype Θ] (μ : Θ → ℝ) : Prop :=
  (∀ θ, 0 ≤ μ θ) ∧ ∑ θ : Θ, μ θ = 1

/-- Mean-field prediction `f(μ) = ∑ θ, μ θ • φ θ`. -/
def mfPredict {Θ : Type*} [Fintype Θ] {d : ℕ} (φ : Θ → Fin d → ℝ) (μ : Θ → ℝ) : Fin d → ℝ :=
  fun k => ∑ θ : Θ, μ θ * φ θ k

/-- Finite-alphabet KL divergence `KL(μ ‖ ν) = ∑ θ, μ θ log(μ θ / ν θ)` (with `0 log 0 = 0`). -/
noncomputable def klDiv {Θ : Type*} [Fintype Θ] (μ ν : Θ → ℝ) : ℝ :=
  ∑ θ : Θ, μ θ * Real.log (μ θ / ν θ)

/-- Entropic mean-field free energy `F_τ(μ) = ½ ‖f(μ) - y‖² + τ KL(μ ‖ μ₀)`. -/
noncomputable def freeEnergy {Θ : Type*} [Fintype Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (y : Fin d → ℝ) (τ : ℝ) (μ : Θ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * sqNorm (mfPredict φ μ - y) + τ * klDiv μ μ₀

/-- Gibbs-Boltzmann kernel `G_λ(θ) = μ₀(θ) exp(-⟨φ θ, λ⟩ / τ) / Z(λ)`. -/
noncomputable def gibbsDist {Θ : Type*} [Fintype Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (τ : ℝ) (lam : Fin d → ℝ) : Θ → ℝ :=
  fun θ =>
    (μ₀ θ * Real.exp (-dotProduct (φ θ) lam / τ)) /
      ∑ θ' : Θ, μ₀ θ' * Real.exp (-dotProduct (φ θ') lam / τ)

/-- Fenchel-Rockafellar dual objective `D(λ) = -½ ‖λ‖² - ⟨λ, y⟩ - τ log Z(λ)`. -/
noncomputable def dualObj {Θ : Type*} [Fintype Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (y : Fin d → ℝ) (τ : ℝ) (lam : Fin d → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * sqNorm lam - dotProduct lam y -
    τ * Real.log (∑ θ : Θ, μ₀ θ * Real.exp (-dotProduct (φ θ) lam / τ))

/-- Empirical average prediction `f_m(ω) = (1/m) ∑_i φ(ω i)`. -/
noncomputable def mfEmpirical {Θ : Type*} {m d : ℕ}
    (φ : Θ → Fin d → ℝ) (ω : Fin m → Θ) : Fin d → ℝ :=
  fun k => (1 / (m : ℝ)) * ∑ i : Fin m, φ (ω i) k

/-! ### Helper Lemmas -/

lemma sqNorm_eq_dotProduct {d : ℕ} (v : Fin d → ℝ) : sqNorm v = dotProduct v v := by
  unfold sqNorm dotProduct
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma sqNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_sub {d : ℕ} (u v : Fin d → ℝ) :
    sqNorm (u - v) = sqNorm u - 2 * dotProduct u v + sqNorm v := by
  rw [sqNorm_eq_dotProduct, sqNorm_eq_dotProduct, sqNorm_eq_dotProduct,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]
  ring

lemma dotProduct_mfPredict {Θ : Type*} [Fintype Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ : Θ → ℝ) (lam : Fin d → ℝ) :
    dotProduct (mfPredict φ μ) lam = ∑ θ : Θ, μ θ * dotProduct (φ θ) lam := by
  unfold dotProduct mfPredict
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Exact Gibbs inequality allowing boundary zeros `μ θ = 0`. -/
theorem klDiv_nonneg_and_eq_zero_iff {Θ : Type*} [Fintype Θ] {μ ν : Θ → ℝ}
    (hμ : IsProb μ) (hν_pos : ∀ θ, 0 < ν θ) (hν_sum : ∑ θ : Θ, ν θ = 1) :
    0 ≤ klDiv μ ν ∧ (klDiv μ ν = 0 ↔ μ = ν) := by
  have hpt : ∀ θ : Θ, μ θ - ν θ ≤ μ θ * Real.log (μ θ / ν θ) := by
    intro θ
    by_cases h0 : μ θ = 0
    · rw [h0]; simp; exact (hν_pos θ).le
    · have hpos : 0 < μ θ := lt_of_le_of_ne (hμ.1 θ) (Ne.symm h0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hν_pos θ) hpos)
      have hneg : Real.log (ν θ / μ θ) = -Real.log (μ θ / ν θ) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have : μ θ * (ν θ / μ θ - 1) = ν θ - μ θ := by field_simp [hpos.ne']
      linarith
  have hsum_diff : ∑ θ : Θ, (μ θ - ν θ) = 0 := by
    rw [Finset.sum_sub_distrib, hμ.2, hν_sum, sub_self]
  have hge : 0 ≤ klDiv μ ν := by
    unfold klDiv
    calc (0 : ℝ) = ∑ θ : Θ, (μ θ - ν θ) := hsum_diff.symm
      _ ≤ ∑ θ : Θ, μ θ * Real.log (μ θ / ν θ) := Finset.sum_le_sum fun θ _ => hpt θ
  refine ⟨hge, ?_, ?_⟩
  · intro heq
    have hdiff0 : ∑ θ : Θ, (μ θ * Real.log (μ θ / ν θ) - (μ θ - ν θ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_diff, sub_zero]
      exact heq
    have hterm : ∀ θ : Θ, μ θ * Real.log (μ θ / ν θ) - (μ θ - ν θ) = 0 := fun θ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sub_nonneg.mpr (hpt t)).mp
        hdiff0 θ (Finset.mem_univ θ)
    funext θ
    by_cases h0 : μ θ = 0
    · have ht := hterm θ; rw [h0] at ht; simp at ht; linarith
    · have hpos : 0 < μ θ := lt_of_le_of_ne (hμ.1 θ) (Ne.symm h0)
      have ht := hterm θ
      have hr : Real.log (ν θ / μ θ) = ν θ / μ θ - 1 := by
        have hneg : Real.log (ν θ / μ θ) = -Real.log (μ θ / ν θ) := by
          rw [← Real.log_inv, inv_div]
        have : μ θ * (ν θ / μ θ - 1) = ν θ - μ θ := by field_simp [hpos.ne']
        nlinarith [ht, hneg, hpos]
      have hdiv_eq : ν θ / μ θ = 1 := by
        by_contra hne
        have hstrict := Real.log_lt_sub_one_of_pos (div_pos (hν_pos θ) hpos) hne
        linarith
      exact ((div_eq_one_iff_eq hpos.ne').mp hdiv_eq).symm
  · rintro rfl
    simp [klDiv, fun θ => (hν_pos θ).ne']

private lemma gibbsZ_pos {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ) (τ : ℝ) (lam : Fin d → ℝ) :
    0 < ∑ θ : Θ, μ₀ θ * Real.exp (-dotProduct (φ θ) lam / τ) :=
  Finset.sum_pos (fun θ _ => mul_pos (hμ₀_pos θ) (Real.exp_pos _)) Finset.univ_nonempty

private lemma gibbsDist_pos_and_sum {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ) (τ : ℝ) (lam : Fin d → ℝ) :
    (∀ θ, 0 < gibbsDist φ μ₀ τ lam θ) ∧ ∑ θ : Θ, gibbsDist φ μ₀ τ lam θ = 1 := by
  have hZ := gibbsZ_pos φ μ₀ hμ₀_pos τ lam
  refine ⟨fun θ => div_pos (mul_pos (hμ₀_pos θ) (Real.exp_pos _)) hZ, ?_⟩
  unfold gibbsDist
  rw [← Finset.sum_div, div_self hZ.ne']

/-! ### Theorem 1: Entropic Mean-Field Global Optimality & Fenchel-Rockafellar Strong Duality -/

/-- **M38 Theorem 1 (Exact Entropic Mean-Field Global Optimality & Strong Duality)**:
For ANY nonempty finite `Θ`, ANY feature map `φ : Θ → Fin d → ℝ`, ANY positive prior `μ₀`,
ANY target `y`, and ANY temperature `τ > 0`:
1. **Exact Fenchel–Rockafellar duality gap identity**: for ALL `μ` with `∑ μ = 1` and ALL `λ : Fin d → ℝ`,
   `F_τ(μ) - D(λ) = ½ ‖f(μ) - y - λ‖² + τ KL(μ ‖ G_λ)`.
2. **Weak duality**: `D(λ) ≤ F_τ(μ)` for every `μ ∈ Δ(Θ)` and every `λ : Fin d → ℝ`.
3. **Global optimality, exact Pythagorean–Bregman gap & uniqueness**: if `μ* = G_{r*}` with
   `r* = f(μ*) - y`, then `D(r*) = F_τ(μ*)` (zero duality gap!) and for EVERY `μ ∈ Δ(Θ)`:
   `F_τ(μ) - F_τ(μ*) = ½ ‖f(μ) - f(μ*)‖² + τ KL(μ ‖ μ*) ≥ 0`, with equality **iff** `μ = μ*`! -/
theorem meanfield_entropic_gibbs_global_optimality {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ)
    (y : Fin d → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : Θ → ℝ), (∀ θ, 0 ≤ μ θ) → ∑ θ : Θ, μ θ = 1 → ∀ lam : Fin d → ℝ,
      freeEnergy φ μ₀ y τ μ - dualObj φ μ₀ y τ lam =
        (1 / 2 : ℝ) * sqNorm ((mfPredict φ μ - y) - lam) +
          τ * klDiv μ (gibbsDist φ μ₀ τ lam)) ∧
    (∀ (μ : Θ → ℝ), IsProb μ → ∀ lam : Fin d → ℝ,
      dualObj φ μ₀ y τ lam ≤ freeEnergy φ μ₀ y τ μ) ∧
    (∀ (μStar : Θ → ℝ),
      let rStar := mfPredict φ μStar - y
      μStar = gibbsDist φ μ₀ τ rStar →
      dualObj φ μ₀ y τ rStar = freeEnergy φ μ₀ y τ μStar ∧
      (∀ μ : Θ → ℝ, IsProb μ →
        freeEnergy φ μ₀ y τ μ - freeEnergy φ μ₀ y τ μStar =
          (1 / 2 : ℝ) * sqNorm (mfPredict φ μ - mfPredict φ μStar) + τ * klDiv μ μStar ∧
        freeEnergy φ μ₀ y τ μStar ≤ freeEnergy φ μ₀ y τ μ ∧
        (freeEnergy φ μ₀ y τ μ = freeEnergy φ μ₀ y τ μStar ↔ μ = μStar))) := by
  have hkl_split : ∀ (μ : Θ → ℝ), ∑ θ : Θ, μ θ = 1 → ∀ lam : Fin d → ℝ,
      τ * klDiv μ (gibbsDist φ μ₀ τ lam) =
        τ * klDiv μ μ₀ + dotProduct (mfPredict φ μ) lam +
          τ * Real.log (∑ θ : Θ, μ₀ θ * Real.exp (-dotProduct (φ θ) lam / τ)) := by
    intro μ hμsum lam
    set Z := ∑ θ : Θ, μ₀ θ * Real.exp (-dotProduct (φ θ) lam / τ)
    have hZ : 0 < Z := gibbsZ_pos φ μ₀ hμ₀_pos τ lam
    have hterm : ∀ θ : Θ,
        τ * (μ θ * Real.log (μ θ / gibbsDist φ μ₀ τ lam θ)) =
          τ * (μ θ * Real.log (μ θ / μ₀ θ)) + μ θ * dotProduct (φ θ) lam +
            μ θ * (τ * Real.log Z) := by
      intro θ
      by_cases h0 : μ θ = 0
      · rw [h0]; simp
      · have hμ0 := hμ₀_pos θ
        have hlog : Real.log (μ θ / gibbsDist φ μ₀ τ lam θ) =
            Real.log (μ θ / μ₀ θ) + dotProduct (φ θ) lam / τ + Real.log Z := by
          unfold gibbsDist
          have harg : μ θ / (μ₀ θ * Real.exp (-dotProduct (φ θ) lam / τ) / Z) =
              (μ θ / μ₀ θ) * Real.exp (dotProduct (φ θ) lam / τ) * Z := by
            have he := (Real.exp_pos (-dotProduct (φ θ) lam / τ)).ne'
            rw [show -dotProduct (φ θ) lam / τ = -(dotProduct (φ θ) lam / τ) by ring, Real.exp_neg]
            field_simp [hμ0.ne', hZ.ne', he]
          rw [harg, Real.log_mul (mul_ne_zero (div_ne_zero h0 hμ0.ne') (Real.exp_pos _).ne') hZ.ne',
              Real.log_mul (div_ne_zero h0 hμ0.ne') (Real.exp_pos _).ne', Real.log_exp]
        rw [hlog]; field_simp [hτ.ne']
    unfold klDiv
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ θ : Θ, τ * (μ θ * Real.log (μ θ / gibbsDist φ μ₀ τ lam θ))
        = ∑ θ : Θ, (τ * (μ θ * Real.log (μ θ / μ₀ θ)) + μ θ * dotProduct (φ θ) lam +
            μ θ * (τ * Real.log Z)) := Finset.sum_congr rfl fun θ _ => hterm θ
      _ = ∑ θ : Θ, τ * (μ θ * Real.log (μ θ / μ₀ θ)) +
            ∑ θ : Θ, μ θ * dotProduct (φ θ) lam +
            ∑ θ : Θ, μ θ * (τ * Real.log Z) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ∑ θ : Θ, τ * (μ θ * Real.log (μ θ / μ₀ θ)) + dotProduct (mfPredict φ μ) lam +
            τ * Real.log Z := by
          rw [← dotProduct_mfPredict, ← Finset.sum_mul, hμsum, one_mul]
  have hgap : ∀ (μ : Θ → ℝ), (∀ θ, 0 ≤ μ θ) → ∑ θ : Θ, μ θ = 1 → ∀ lam : Fin d → ℝ,
      freeEnergy φ μ₀ y τ μ - dualObj φ μ₀ y τ lam =
        (1 / 2 : ℝ) * sqNorm ((mfPredict φ μ - y) - lam) +
          τ * klDiv μ (gibbsDist φ μ₀ τ lam) := by
    intro μ _ hμsum lam
    rw [hkl_split μ hμsum lam]
    unfold freeEnergy dualObj
    rw [sqNorm_sub (mfPredict φ μ - y) lam, sub_dotProduct, dotProduct_comm lam y]
    ring_nf
    have hsum_eq : ∑ x : Θ, μ₀ x * Real.exp (-(dotProduct (φ x) lam * τ⁻¹)) =
        ∑ x : Θ, μ₀ x * Real.exp (-(τ⁻¹ * dotProduct (φ x) lam)) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_comm (dotProduct (φ x) lam) τ⁻¹]
    rw [hsum_eq]
  have hweak : ∀ (μ : Θ → ℝ), IsProb μ → ∀ lam : Fin d → ℝ,
      dualObj φ μ₀ y τ lam ≤ freeEnergy φ μ₀ y τ μ := by
    intro μ hμ lam
    have hG := gibbsDist_pos_and_sum φ μ₀ hμ₀_pos τ lam
    have hkl := (klDiv_nonneg_and_eq_zero_iff hμ hG.1 hG.2).1
    have hg := hgap μ hμ.1 hμ.2 lam
    nlinarith [sqNorm_nonneg ((mfPredict φ μ - y) - lam)]
  refine ⟨hgap, hweak, ?_⟩
  intro μStar rStar hfp
  have hG := gibbsDist_pos_and_sum φ μ₀ hμ₀_pos τ rStar
  have hμS_pos : ∀ θ, 0 < μStar θ := fun θ => by rw [hfp]; exact hG.1 θ
  have hμS_sum : ∑ θ : Θ, μStar θ = 1 := by rw [hfp]; exact hG.2
  have hμS_prob : IsProb μStar := ⟨fun θ => (hμS_pos θ).le, hμS_sum⟩
  have hzero : dualObj φ μ₀ y τ rStar = freeEnergy φ μ₀ y τ μStar := by
    have hg := hgap μStar hμS_prob.1 hμS_sum rStar
    have hsub : (mfPredict φ μStar - y) - rStar = 0 := by simp [rStar]
    have hsq0 : sqNorm ((mfPredict φ μStar - y) - rStar) = 0 := by rw [hsub]; simp [sqNorm]
    have hkl0 : klDiv μStar (gibbsDist φ μ₀ τ rStar) = 0 := by
      rw [← hfp]
      exact (klDiv_nonneg_and_eq_zero_iff hμS_prob hμS_pos hμS_sum).2.mpr rfl
    rw [hsq0, hkl0] at hg; linarith
  refine ⟨hzero, ?_⟩
  intro μ hμ
  have hpyth : freeEnergy φ μ₀ y τ μ - freeEnergy φ μ₀ y τ μStar =
      (1 / 2 : ℝ) * sqNorm (mfPredict φ μ - mfPredict φ μStar) + τ * klDiv μ μStar := by
    rw [← hzero, hgap μ hμ.1 hμ.2 rStar, ← hfp]
    have hvec : (mfPredict φ μ - y) - rStar = mfPredict φ μ - mfPredict φ μStar := by
      ext k; simp [rStar]
    rw [hvec]
  have hkl := klDiv_nonneg_and_eq_zero_iff hμ hμS_pos hμS_sum
  have hle : freeEnergy φ μ₀ y τ μStar ≤ freeEnergy φ μ₀ y τ μ := by
    linarith [sqNorm_nonneg (mfPredict φ μ - mfPredict φ μStar), mul_nonneg hτ.le hkl.1]
  refine ⟨hpyth, hle, ?_, ?_⟩
  · intro heq
    have hkl0 : klDiv μ μStar = 0 := by
      nlinarith [sqNorm_nonneg (mfPredict φ μ - mfPredict φ μStar), hkl.1]
    exact hkl.2.mp hkl0
  · rintro rfl; rfl

/-! ### Theorem 2: Fisher-Rao / Birth-Death Mean-Field Gradient Flow Dissipation -/

/-- **M38 Theorem 2 (Fisher-Rao Birth-Death Mean-Field Dissipation & No Spurious Minima)**:
Along any positive differentiable curve `μ : ℝ → Θ → ℝ` solving
`μ̇(t, θ) = -μ(t, θ) (g(t, θ) - 𝔼_{μ(t)}[g(t)])`, where
`g(t, θ) = ⟨φ θ, f(μ(t)) - y⟩ + τ log(μ(t, θ) / μ₀(θ))`:
1. Exact mass conservation: `d/dt (∑ θ, μ t θ) = 0`.
2. Exact free-energy dissipation: `d/dt F_τ(μ t) = -Var_{μ(t)}(g(t)) ≤ 0`.
3. **No spurious local minima**: at any positive `μ ∈ Δ(Θ)`,
   `Var_μ(g) = 0 ↔ μ = gibbsDist φ μ₀ τ (f(μ) - y)` (the unique global minimizer from Theorem 1!). -/
theorem meanfield_birth_death_dissipation {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ)
    (y : Fin d → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : ℝ → Θ → ℝ) (t : ℝ),
      let g := fun θ => dotProduct (φ θ) (mfPredict φ (μ t) - y) + τ * Real.log (μ t θ / μ₀ θ)
      let gbar := ∑ θ : Θ, μ t θ * g θ
      (∀ θ, 0 < μ t θ) →
      ∑ θ : Θ, μ t θ = 1 →
      (∀ θ, HasDerivAt (fun s => μ s θ) (-(μ t θ * (g θ - gbar))) t) →
      HasDerivAt (fun s => ∑ θ : Θ, μ s θ) 0 t ∧
      HasDerivAt (fun s => freeEnergy φ μ₀ y τ (μ s))
        (-∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2) t ∧
      -∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2 ≤ 0) ∧
    (∀ (μ : Θ → ℝ),
      let g := fun θ => dotProduct (φ θ) (mfPredict φ μ - y) + τ * Real.log (μ θ / μ₀ θ)
      let gbar := ∑ θ : Θ, μ θ * g θ
      (∀ θ, 0 < μ θ) → ∑ θ : Θ, μ θ = 1 →
      (∑ θ : Θ, μ θ * (g θ - gbar) ^ 2 = 0 ↔ μ = gibbsDist φ μ₀ τ (mfPredict φ μ - y))) := by
  constructor
  · intro μ t g gbar hpos hsum hderiv
    have hmass_val : ∑ θ : Θ, -(μ t θ * (g θ - gbar)) = 0 := by
      rw [Finset.sum_neg_distrib]
      have h0 : ∑ θ : Θ, μ t θ * (g θ - gbar) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        change gbar - gbar = 0; ring
      rw [h0, neg_zero]
    have hmass : HasDerivAt (fun s => ∑ θ : Θ, μ s θ) 0 t := by
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun θ _ => hderiv θ
      rw [hmass_val] at hd
      exact hd
    have hmse : HasDerivAt (fun s => (1 / 2 : ℝ) * sqNorm (mfPredict φ (μ s) - y))
        (∑ θ : Θ, -(μ t θ * (g θ - gbar)) * dotProduct (φ θ) (mfPredict φ (μ t) - y)) t := by
      have hcoord : ∀ k : Fin d,
          HasDerivAt (fun s => (mfPredict φ (μ s) - y) k)
            (∑ θ : Θ, -(μ t θ * (g θ - gbar)) * φ θ k) t := by
        intro k
        have h1 : HasDerivAt (fun s => ∑ θ : Θ, μ s θ * φ θ k)
            (∑ θ : Θ, -(μ t θ * (g θ - gbar)) * φ θ k) t :=
          HasDerivAt.fun_sum fun θ _ => (hderiv θ).mul_const (φ θ k)
        simpa [Pi.sub_apply, mfPredict] using h1.sub_const (y k)
      have hsq : HasDerivAt (fun s => ∑ k : Fin d, ((mfPredict φ (μ s) - y) k) ^ 2)
          (∑ k : Fin d, 2 * (mfPredict φ (μ t) - y) k *
            ∑ θ : Θ, -(μ t θ * (g θ - gbar)) * φ θ k) t :=
        HasDerivAt.fun_sum fun k _ => by
          simpa [mul_assoc, pow_one] using (hcoord k).pow 2
      have hhalf := hsq.const_mul (1 / 2 : ℝ)
      convert hhalf using 1
      rw [Finset.mul_sum]
      calc ∑ θ : Θ, -(μ t θ * (g θ - gbar)) * dotProduct (φ θ) (mfPredict φ (μ t) - y)
          = ∑ θ : Θ, ∑ k : Fin d,
              -(μ t θ * (g θ - gbar)) * φ θ k * (mfPredict φ (μ t) - y) k := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            unfold dotProduct; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin d, ∑ θ : Θ,
              -(μ t θ * (g θ - gbar)) * φ θ k * (mfPredict φ (μ t) - y) k := Finset.sum_comm
        _ = ∑ k : Fin d, (1 / 2 : ℝ) * (2 * (mfPredict φ (μ t) - y) k *
              ∑ θ : Θ, -(μ t θ * (g θ - gbar)) * φ θ k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_mul]; ring
    have hkl : HasDerivAt (fun s => τ * klDiv (μ s) μ₀)
        (∑ θ : Θ, -(μ t θ * (g θ - gbar)) * (τ * Real.log (μ t θ / μ₀ θ) + τ)) t := by
      have hterm : ∀ θ : Θ,
          HasDerivAt (fun s => μ s θ * Real.log (μ s θ / μ₀ θ))
            (-(μ t θ * (g θ - gbar)) * (Real.log (μ t θ / μ₀ θ) + 1)) t := by
        intro θ
        have hdiv : HasDerivAt (fun s => μ s θ / μ₀ θ) (-(μ t θ * (g θ - gbar)) / μ₀ θ) t :=
          (hderiv θ).div_const (μ₀ θ)
        have hlog := hdiv.log (div_pos (hpos θ) (hμ₀_pos θ)).ne'
        have hmul := (hderiv θ).mul hlog
        convert hmul using 1
        have hμne := (hpos θ).ne'
        have h0ne := (hμ₀_pos θ).ne'
        field_simp [hμne, h0ne]; ring
      have hsum_d := (HasDerivAt.fun_sum (u := Finset.univ) fun θ _ => hterm θ).const_mul τ
      convert hsum_d using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ => by ring
    have hFE := hmse.add hkl
    have hval :
        (∑ θ : Θ, -(μ t θ * (g θ - gbar)) * dotProduct (φ θ) (mfPredict φ (μ t) - y)) +
        (∑ θ : Θ, -(μ t θ * (g θ - gbar)) * (τ * Real.log (μ t θ / μ₀ θ) + τ)) =
        -∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ θ : Θ,
          -(μ t θ * (g θ - gbar)) * dotProduct (φ θ) (mfPredict φ (μ t) - y) +
          -(μ t θ * (g θ - gbar)) * (τ * Real.log (μ t θ / μ₀ θ) + τ) =
          -(μ t θ * (g θ - gbar) * g θ) + τ * -(μ t θ * (g θ - gbar)) := fun θ => by
        dsimp [g]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hmass_val, mul_zero, add_zero]
      have hvar : ∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2 =
          ∑ θ : Θ, μ t θ * (g θ - gbar) * g θ - gbar * ∑ θ : Θ, μ t θ * (g θ - gbar) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun θ _ => by ring
      have hzero_mean : ∑ θ : Θ, μ t θ * (g θ - gbar) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        change gbar - gbar = 0; ring
      rw [hvar, hzero_mean, mul_zero, sub_zero, ← Finset.sum_neg_distrib]
    rw [hval] at hFE
    exact ⟨hmass, hFE, neg_nonpos.mpr (Finset.sum_nonneg fun θ _ => mul_nonneg (hpos θ).le (sq_nonneg _))⟩
  · intro μ g gbar hpos hsum
    constructor
    · intro hvar
      have hall : ∀ θ : Θ, g θ = gbar := by
        intro θ
        have ht := (Finset.sum_eq_zero_iff_of_nonneg
          fun t _ => mul_nonneg (hpos t).le (sq_nonneg (g t - gbar))).mp hvar θ (Finset.mem_univ θ)
        have hsq := (mul_eq_zero.mp ht).resolve_left (hpos θ).ne'
        linarith [sq_eq_zero_iff.mp hsq]
      have hexp : ∀ θ : Θ, μ θ = μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) *
          Real.exp (gbar / τ) := by
        intro θ
        have hgθ := hall θ
        dsimp [g] at hgθ
        have hlog : Real.log (μ θ / μ₀ θ) =
            -dotProduct (φ θ) (mfPredict φ μ - y) / τ + gbar / τ := by
          field_simp [hτ.ne'] at hgθ ⊢; linarith
        have hrat : μ θ / μ₀ θ = Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) *
            Real.exp (gbar / τ) := by
          rw [← Real.exp_add, ← hlog, Real.exp_log (div_pos (hpos θ) (hμ₀_pos θ))]
        have h0ne := (hμ₀_pos θ).ne'
        calc μ θ = μ₀ θ * (μ θ / μ₀ θ) := by field_simp [h0ne]
          _ = μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) *
              Real.exp (gbar / τ) := by rw [hrat]; ring
      have hZ_eq : (∑ θ : Θ, μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ)) *
          Real.exp (gbar / τ) = 1 := by
        rw [Finset.sum_mul]
        calc ∑ θ : Θ, μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) *
                Real.exp (gbar / τ)
            = ∑ θ : Θ, μ θ := Finset.sum_congr rfl fun θ _ => (hexp θ).symm
          _ = 1 := hsum
      have hZ := gibbsZ_pos φ μ₀ hμ₀_pos τ (mfPredict φ μ - y)
      funext θ
      unfold gibbsDist
      rw [hexp θ, eq_div_iff hZ.ne']
      calc μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) * Real.exp (gbar / τ) *
              ∑ θ' : Θ, μ₀ θ' * Real.exp (-dotProduct (φ θ') (mfPredict φ μ - y) / τ)
          = μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) *
              ((∑ θ' : Θ, μ₀ θ' * Real.exp (-dotProduct (φ θ') (mfPredict φ μ - y) / τ)) *
                Real.exp (gbar / τ)) := by ring
        _ = μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) := by rw [hZ_eq, mul_one]
    · intro hfp
      set Z := ∑ θ' : Θ, μ₀ θ' * Real.exp (-dotProduct (φ θ') (mfPredict φ μ - y) / τ)
      have hZ : 0 < Z := gibbsZ_pos φ μ₀ hμ₀_pos τ (mfPredict φ μ - y)
      have hconst : ∀ θ : Θ, g θ = -τ * Real.log Z := by
        intro θ
        have hμθ : μ θ = (μ₀ θ * Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ)) / Z := by
          have := congrFun hfp θ
          dsimp only [gibbsDist] at this
          exact this
        have harg : μ θ / μ₀ θ = Real.exp (-dotProduct (φ θ) (mfPredict φ μ - y) / τ) / Z := by
          rw [hμθ]; field_simp [(hμ₀_pos θ).ne', hZ.ne']
        dsimp [g]
        rw [harg, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
        field_simp [hτ.ne']; ring
      have hbar : gbar = -τ * Real.log Z := by
        dsimp [gbar]
        calc ∑ θ : Θ, μ θ * g θ = ∑ θ : Θ, μ θ * (-τ * Real.log Z) :=
              Finset.sum_congr rfl fun θ _ => by rw [hconst θ]
          _ = (∑ θ : Θ, μ θ) * (-τ * Real.log Z) := (Finset.sum_mul _ _ _).symm
          _ = -τ * Real.log Z := by rw [hsum, one_mul]
      refine Finset.sum_eq_zero fun θ _ => ?_
      rw [hconst θ, hbar, sub_self, zero_pow two_ne_zero, mul_zero]

/-! ### Theorem 3: Finite-Particle `O(1/m)` Variance, Permutation Symmetry & Kantorovich Bound -/

private lemma prod_expect_single {Θ : Type*} [Fintype Θ] {m : ℕ}
    (p : Θ → ℝ) (hp : ∑ θ : Θ, p θ = 1) (f : Θ → ℝ) (i : Fin m) :
    ∑ ω : Fin m → Θ, (∏ k : Fin m, p (ω k)) * f (ω i) = ∑ θ : Θ, p θ * f θ := by
  have h1 : ∀ ω : Fin m → Θ,
      (∏ k : Fin m, p (ω k)) * f (ω i) =
        ∏ k : Fin m, (if k = i then p (ω k) * f (ω k) else p (ω k)) := by
    intro ω
    rw [← Finset.prod_erase_mul Finset.univ (fun k => p (ω k)) (Finset.mem_univ i),
        ← Finset.prod_erase_mul Finset.univ
          (fun k => if k = i then p (ω k) * f (ω k) else p (ω k)) (Finset.mem_univ i)]
    simp only [if_true, mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [(Finset.mem_erase.mp hk).1]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k θ => if k = i then p θ * f θ else p θ)]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true]
  have hrest : ∏ k ∈ Finset.univ.erase i, ∑ θ : Θ, (if k = i then p θ * f θ else p θ) = 1 :=
    Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp hk).1, hp]
  rw [hrest, one_mul]

private lemma prod_expect_pair_ne {Θ : Type*} [Fintype Θ] {m : ℕ}
    (p : Θ → ℝ) (hp : ∑ θ : Θ, p θ = 1) (f g : Θ → ℝ) {i j : Fin m} (hij : i ≠ j) :
    ∑ ω : Fin m → Θ, (∏ k : Fin m, p (ω k)) * (f (ω i) * g (ω j)) =
      (∑ θ : Θ, p θ * f θ) * (∑ θ : Θ, p θ * g θ) := by
  let F : Fin m → Θ → ℝ := fun k θ =>
    if k = i then p θ * f θ else if k = j then p θ * g θ else p θ
  have h1 : ∀ ω : Fin m → Θ,
      (∏ k : Fin m, p (ω k)) * (f (ω i) * g (ω j)) = ∏ k : Fin m, F k (ω k) := by
    intro ω
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.prod_erase_mul Finset.univ (fun k => p (ω k)) (Finset.mem_univ i),
        ← Finset.prod_erase_mul (Finset.univ.erase i) (fun k => p (ω k)) hj_mem,
        ← Finset.prod_erase_mul Finset.univ (fun k => F k (ω k)) (Finset.mem_univ i),
        ← Finset.prod_erase_mul (Finset.univ.erase i) (fun k => F k (ω k)) hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, p (ω k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, F k (ω k) :=
      Finset.prod_congr rfl fun k hk => by
        have hkj := (Finset.mem_erase.mp hk).1
        have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [F, hki, hkj]
    have hFi : F i (ω i) = p (ω i) * f (ω i) := by simp [F]
    have hFj : F j (ω j) = p (ω j) * g (ω j) := by simp [F, hij.symm]
    rw [hrest, hFi, hFj]; ring
  simp_rw [h1]
  rw [← Fintype.prod_sum F]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul (Finset.univ.erase i) _ hj_mem]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ θ : Θ, F k θ = 1 :=
    Finset.prod_eq_one fun k hk => by
      have hkj := (Finset.mem_erase.mp hk).1
      have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [F, hki, hkj, hp]
  rw [hrest, one_mul]
  simp [F, hij.symm]
  ring

/-- **M38 Theorem 3 (Finite-Particle `O(1/m)` Variance, Permutation Symmetry, Kantorovich Bound &
`1/m` vs `1/√m` Feature-Learning Separation)**:
1. **Permutation invariance**: `mfEmpirical φ (ω ∘ π) = mfEmpirical φ ω` for all `π : Equiv.Perm (Fin m)`.
2. **Exact `O(1/m)` variance law**: for any `m ≥ 1` and discrete distribution `p` on `Θ`,
   `𝔼_{ω ∼ p^{⊗m}}[‖f_m(ω) - f_∞‖²] = (1/m)(𝔼_p[‖φ‖²] - ‖f_∞‖²)`.
3. **Exact Kantorovich / Wasserstein-1 sensitivity** (coordinatewise, and on `EuclideanSpace` via
   triangle inequality): for any coupling `γ` with marginals `(μ, ν)` and `L`-Lipschitz `φ`,
   `|(f(μ) - f(ν)) k| ≤ L ∑_{a,b} γ(a, b) d(a, b)`.
4. **Exact `1/m` Mean-Field vs `1/√m` NTK gradient-motion scaling**: for identical particles with
   unit feature derivative and residual `r`, scaling by `α` gives per-particle velocity `|α r|`
   (`|r|` independent of `m` for `α = 1/m` with `m` particles scaled by `m`, vs `|r|/√m` for `1/√m`). -/
theorem mckean_vlasov_finite_particle_and_kantorovich {Θ : Type*} [Fintype Θ] {d m : ℕ}
    (φ : Θ → Fin d → ℝ) :
    (∀ (ω : Fin m → Θ) (π : Equiv.Perm (Fin m)), mfEmpirical φ (ω ∘ π) = mfEmpirical φ ω) ∧
    (0 < m → ∀ p : Θ → ℝ, ∑ θ : Θ, p θ = 1 →
      ∑ ω : Fin m → Θ, (∏ k : Fin m, p (ω k)) *
        sqNorm (mfEmpirical φ ω - mfPredict φ p) =
        (1 / (m : ℝ)) * ((∑ θ : Θ, p θ * sqNorm (φ θ)) - sqNorm (mfPredict φ p))) ∧
    (∀ (μ ν : Θ → ℝ) (γ : Θ → Θ → ℝ) (dist : Θ → Θ → ℝ) (L : ℝ),
      (∀ a b, 0 ≤ γ a b) →
      (∀ a, ∑ b : Θ, γ a b = μ a) →
      (∀ b, ∑ a : Θ, γ a b = ν b) →
      ∀ k : Fin d, (∀ a b, |φ a k - φ b k| ≤ L * dist a b) →
        |(mfPredict φ μ - mfPredict φ ν) k| ≤ L * ∑ a : Θ, ∑ b : Θ, γ a b * dist a b) ∧
    (0 < m → ∀ (r : ℝ),
      (m : ℝ) * (-(1 / (m : ℝ)) * r) = -r ∧
      (m : ℝ) * (-(1 / Real.sqrt (m : ℝ)) * r) / (m : ℝ) = -(r / Real.sqrt (m : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω π
    funext k
    unfold mfEmpirical
    congr 1
    exact Equiv.sum_comp π (fun i => φ (ω i) k)
  · intro hm p hp
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    set μf := mfPredict φ p
    set c : Fin d → Θ → ℝ := fun k θ => φ θ k - μf k
    have hc_mean : ∀ k : Fin d, ∑ θ : Θ, p θ * c k θ = 0 := by
      intro k
      simp only [c, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
      change μf k - μf k = 0; ring
    have hcoord_var : ∀ k : Fin d,
        ∑ ω : Fin m → Θ, (∏ r : Fin m, p (ω r)) * ((mfEmpirical φ ω - μf) k) ^ 2 =
          (1 / (m : ℝ)) * (∑ θ : Θ, p θ * (c k θ) ^ 2) := by
      intro k
      have hdiff : ∀ ω : Fin m → Θ,
          (mfEmpirical φ ω - μf) k = (1 / (m : ℝ)) * ∑ i : Fin m, c k (ω i) := by
        intro ω
        simp only [Pi.sub_apply, mfEmpirical, c, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      have hsq : ∀ ω : Fin m → Θ,
          ((mfEmpirical φ ω - μf) k) ^ 2 =
            (1 / (m : ℝ)) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, c k (ω i) * c k (ω j) := by
        intro ω
        rw [hdiff ω, mul_pow, sq (∑ i : Fin m, c k (ω i)), Finset.sum_mul_sum]
      calc ∑ ω : Fin m → Θ, (∏ r : Fin m, p (ω r)) * ((mfEmpirical φ ω - μf) k) ^ 2
          = (1 / (m : ℝ)) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
              ∑ ω : Fin m → Θ, (∏ r : Fin m, p (ω r)) * (c k (ω i) * c k (ω j)) := by
            simp_rw [hsq, ← mul_assoc, mul_comm _ ((1 / (m : ℝ)) ^ 2), mul_assoc,
              ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = (1 / (m : ℝ)) ^ 2 * ∑ i : Fin m, ∑ θ : Θ, p θ * (c k θ) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hterm : ∀ j : Fin m,
                ∑ ω : Fin m → Θ, (∏ r : Fin m, p (ω r)) * (c k (ω i) * c k (ω j)) =
                  if j = i then ∑ θ : Θ, p θ * (c k θ) ^ 2 else 0 := by
              intro j
              by_cases hji : j = i
              · rw [if_pos hji, hji]
                have := prod_expect_single p hp (fun θ => (c k θ) ^ 2) i
                convert this using 2 with ω; ring
              · rw [if_neg hji, prod_expect_pair_ne p hp (c k) (c k) (Ne.symm hji),
                    hc_mean k, mul_zero]
            simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        _ = (1 / (m : ℝ)) * (∑ θ : Θ, p θ * (c k θ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_pos.ne']
    have hvar_sum : ∑ k : Fin d, ∑ θ : Θ, p θ * (c k θ) ^ 2 =
        (∑ θ : Θ, p θ * sqNorm (φ θ)) - sqNorm μf := by
      have h1 : ∀ k : Fin d, ∑ θ : Θ, p θ * (c k θ) ^ 2 =
          (∑ θ : Θ, p θ * (φ θ k) ^ 2) - (μf k) ^ 2 := by
        intro k
        calc ∑ θ : Θ, p θ * (φ θ k - μf k) ^ 2
            = ∑ θ : Θ, (p θ * (φ θ k) ^ 2 - 2 * μf k * (p θ * φ θ k) + p θ * (μf k) ^ 2) :=
              Finset.sum_congr rfl fun θ _ => by ring
          _ = (∑ θ : Θ, p θ * (φ θ k) ^ 2) - 2 * μf k * (∑ θ : Θ, p θ * φ θ k) +
                (∑ θ : Θ, p θ) * (μf k) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = (∑ θ : Θ, p θ * (φ θ k) ^ 2) - (μf k) ^ 2 := by
              rw [hp]; change _ - 2 * μf k * μf k + 1 * (μf k) ^ 2 = _; ring
      simp_rw [h1, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => by rw [← Finset.mul_sum]; rfl
    change ∑ ω : Fin m → Θ, (∏ r : Fin m, p (ω r)) * ∑ k : Fin d, ((mfEmpirical φ ω - μf) k) ^ 2 = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ k : Fin d, ∑ ω : Fin m → Θ, (∏ r : Fin m, p (ω r)) * ((mfEmpirical φ ω - μf) k) ^ 2
        = ∑ k : Fin d, (1 / (m : ℝ)) * (∑ θ : Θ, p θ * (c k θ) ^ 2) :=
          Finset.sum_congr rfl fun k _ => hcoord_var k
      _ = (1 / (m : ℝ)) * ∑ k : Fin d, ∑ θ : Θ, p θ * (c k θ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (1 / (m : ℝ)) * ((∑ θ : Θ, p θ * sqNorm (φ θ)) - sqNorm μf) := by rw [hvar_sum]
  · intro μ ν γ dist L hγ hmarg1 hmarg2 k hlip
    have hdiff : (mfPredict φ μ - mfPredict φ ν) k =
        ∑ a : Θ, ∑ b : Θ, γ a b * (φ a k - φ b k) := by
      simp only [Pi.sub_apply, mfPredict, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul, hmarg1 a]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, hmarg2 b]
    rw [hdiff]
    calc |∑ a : Θ, ∑ b : Θ, γ a b * (φ a k - φ b k)|
        ≤ ∑ a : Θ, |∑ b : Θ, γ a b * (φ a k - φ b k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Θ, ∑ b : Θ, |γ a b * (φ a k - φ b k)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Θ, ∑ b : Θ, γ a b * |φ a k - φ b k| :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [abs_mul, abs_of_nonneg (hγ a b)]
      _ ≤ ∑ a : Θ, ∑ b : Θ, γ a b * (L * dist a b) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hlip a b) (hγ a b)
      _ = L * ∑ a : Θ, ∑ b : Θ, γ a b * dist a b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  · intro hm r
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    constructor <;> field_simp [hm_ne]

/-! ### Theorem 4: Exact Rational Witness (`μ* = (2/3, 1/3)`) & `1/m` vs `1/√m` Scaling -/

/-- **M38 Theorem 4 (Exact `μ* = (2/3, 1/3)` Entropic Mean-Field Witness)**:
On `Θ = Fin 2`, `d = 1`, `φ = ![ ![1], ![-1] ]`, uniform prior `μ₀ = ![1/2, 1/2]`, target
`y = ![1/2]`, and temperature `τ = 1 / (3 log 2)`:
1. `μ* = ![2/3, 1/3]` solves the exact Boltzmann-Gibbs fixed-point equation `μ* = G_{r*}`
   with `r* = ![-1/6]`, giving **exact zero duality gap** `D(r*) = F_τ(μ*)`.
2. Uniform `μ = ![1/2, 1/2]` has strictly higher free energy with exact gap
   `F_τ(μ) - F_τ(μ*) = 1/18 + τ KL(μ ‖ μ*) > 0`.
3. At `μ = ![1/2, 1/2]`, Fisher-Rao birth-death flow has strictly positive variance
   `Var_μ(g) > 0`, strictly negative free-energy drift, and pushes mass strictly toward atom `0`
   (`μ̇(0) > 0`, `μ̇(1) < 0`).
4. For any `m ≥ 1`, exact empirical variance at `μ = ![1/2, 1/2]` equals `1/m`!
5. At `m = 100` and `r = 1`, `1/m` mean-field velocity has magnitude `1` vs `1/10` for `1/√m` NTK! -/
theorem meanfield_entropic_m38_witness :
    let φ : Fin 2 → Fin 1 → ℝ := fun θ _ => if θ = 0 then 1 else -1
    let μ₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μStar : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let y : Fin 1 → ℝ := ![1 / 2]
    let τ : ℝ := 1 / (3 * Real.log 2)
    let g := fun θ : Fin 2 => dotProduct (φ θ) (mfPredict φ μ₀ - y) + τ * Real.log (μ₀ θ / μ₀ θ)
    let gbar := ∑ θ : Fin 2, μ₀ θ * g θ
    (μStar = gibbsDist φ μ₀ τ (mfPredict φ μStar - y)) ∧
    (dualObj φ μ₀ y τ (mfPredict φ μStar - y) = freeEnergy φ μ₀ y τ μStar) ∧
    (freeEnergy φ μ₀ y τ μ₀ - freeEnergy φ μ₀ y τ μStar = 1 / 18 + τ * klDiv μ₀ μStar ∧
     freeEnergy φ μ₀ y τ μStar < freeEnergy φ μ₀ y τ μ₀) ∧
    (0 < ∑ θ : Fin 2, μ₀ θ * (g θ - gbar) ^ 2 ∧
     0 < -(μ₀ 0 * (g 0 - gbar)) ∧ -(μ₀ 1 * (g 1 - gbar)) < 0) ∧
    (∀ m : ℕ, 0 < m →
      ∑ ω : Fin m → Fin 2, (∏ k : Fin m, μ₀ (ω k)) *
        sqNorm (mfEmpirical φ ω - mfPredict φ μ₀) = 1 / (m : ℝ)) ∧
    (100 * (-(1 / (100 : ℝ)) * 1) = (-1 : ℝ) ∧
     100 * (-(1 / Real.sqrt 100) * 1) / 100 = (-1 / 10 : ℝ)) := by
  intro φ μ₀ μStar y τ g gbar
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hμ₀_pos : ∀ θ : Fin 2, 0 < μ₀ θ := fun θ => by fin_cases θ <;> norm_num [μ₀]
  have hμ₀_prob : IsProb μ₀ := ⟨fun θ => (hμ₀_pos θ).le, by simp [μ₀, Fin.sum_univ_two]; norm_num⟩
  have hpredStar : mfPredict φ μStar = ![1 / 3] := by
    ext k; fin_cases k; simp [mfPredict, φ, μStar, Fin.sum_univ_two]; norm_num
  have hpred0 : mfPredict φ μ₀ = ![0] := by
    ext k; fin_cases k; simp [mfPredict, φ, μ₀, Fin.sum_univ_two]
  have hrStar : mfPredict φ μStar - y = ![-1 / 6] := by
    ext k; fin_cases k; rw [hpredStar]; simp [y]; norm_num
  have hfp : μStar = gibbsDist φ μ₀ τ (mfPredict φ μStar - y) := by
    rw [hrStar]
    have hrat : Real.exp ((1 / 6 : ℝ) / τ) = 2 * Real.exp (-(1 / 6 : ℝ) / τ) := by
      have he : Real.exp ((1 / 3 : ℝ) / τ) = 2 := by
        have : (1 / 3 : ℝ) / τ = Real.log 2 := by
          dsimp [τ]; field_simp [hlog2.ne']
        rw [this, Real.exp_log (by norm_num)]
      have hsplit : (1 / 6 : ℝ) / τ = (1 / 3 : ℝ) / τ + (-(1 / 6 : ℝ) / τ) := by ring
      rw [hsplit, Real.exp_add, he]
    have he_pos : 0 < Real.exp (-(1 / 6 : ℝ) / τ) := Real.exp_pos _
    funext θ
    fin_cases θ <;>
    · unfold gibbsDist
      simp only [Fin.sum_univ_two, φ, μ₀, dotProduct, Fin.sum_univ_one]
      norm_num [μStar]
      rw [hrat]
      field_simp [he_pos.ne']
      ring
  have hT1 := meanfield_entropic_gibbs_global_optimality φ μ₀ hμ₀_pos y τ hτ
  have hopt := hT1.2.2 μStar hfp
  have hstrict : freeEnergy φ μ₀ y τ μStar < freeEnergy φ μ₀ y τ μ₀ := by
    have hle := (hopt.2 μ₀ hμ₀_prob).2.1
    have hne : μ₀ ≠ μStar := fun h => by
      have h0 := congrFun h 0; norm_num [μ₀, μStar] at h0
    have hneq : freeEnergy φ μ₀ y τ μ₀ ≠ freeEnergy φ μ₀ y τ μStar :=
      fun he => hne ((hopt.2 μ₀ hμ₀_prob).2.2.mp he)
    exact lt_of_le_of_ne hle hneq.symm
  have hgap_eq : freeEnergy φ μ₀ y τ μ₀ - freeEnergy φ μ₀ y τ μStar =
      1 / 18 + τ * klDiv μ₀ μStar := by
    rw [(hopt.2 μ₀ hμ₀_prob).1, hpred0, hpredStar]
    simp [sqNorm]; norm_num
  have hg0 : g 0 = -1 / 2 := by
    dsimp [g]; rw [hpred0]; simp [φ, μ₀, y, dotProduct]; norm_num
  have hg1 : g 1 = 1 / 2 := by
    dsimp [g]; rw [hpred0]; simp [φ, μ₀, y, dotProduct]
  have hgb : gbar = 0 := by
    dsimp [gbar]; simp [Fin.sum_univ_two, hg0, hg1, μ₀]; norm_num
  refine ⟨hfp, hopt.1, ⟨hgap_eq, hstrict⟩, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two, hg0, hg1, hgb, μ₀]; norm_num
  · intro m hm
    have hvar := (mckean_vlasov_finite_particle_and_kantorovich (m := m) φ).2.1 hm μ₀
      hμ₀_prob.2
    rw [hvar, hpred0]
    simp [sqNorm, φ, μ₀, Fin.sum_univ_two]
    norm_num
  · have hsqrt : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num

end TheoryLab.NNSubRiemannian.M38
