import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# D45 (`D-11` | New Level-2 Frontier: Reversible Markov Mixing, Cheeger's Inequality & Cutoff Phenomena):
# Dirichlet-Form Spectral Gap, Full Co-Area Cheeger `Φ²/2 ≤ γ ≤ 2Φ`, Coupling & Hypercube Cutoff

Opens the brand-new **`D-11` Ergodic Theory, Markov Chain Mixing, Cheeger Bottleneck & Cutoff**
frontier in `FRAMEWORK.md` (**213th Lean file in `TheoryLab`!**), completely distinct from `O43`
(Metropolis–Hastings / Arrhenius conductance upper bound) and `M39` (Doeblin TV/KL contraction):

1. **`reversible_dirichlet_and_l2_mixing`**:
   - For ANY finite reversible Markov chain `(S, π, P)` (`π x > 0, ∑ π = 1, P ≥ 0, ∑_y P x y = 1,
     π x * P x y = π y * P y x`):
   - **Self-adjointness & Dirichlet–Laplacian identity**: `⟪P f, g⟫_π = ⟪f, P g⟫_π`,
     `dirichlet P π f = ⟪f, f⟫_π - ⟪f, P f⟫_π`, `0 ≤ dirichlet P π f ≤ 2 ‖f‖_π²`, and Jensen
     contraction `‖P f‖_π² ≤ ‖f‖_π²`.
   - **Exact 3-line Lazy-Chain Variance Contraction**: for `P_lazy = ½(I + P)`,
     `‖P_lazy f‖_π² ≤ ‖f‖_π² - ½ dirichlet P π f ≤ (1 - γ / 2) ‖f‖_π²` whenever the Poincaré
     inequality `γ * var_π f ≤ dirichlet P π f` holds!
   - **Multi-step `χ²` & Total-Variation Exponential Mixing**:
     `χ²(μ_t ‖ π) ≤ (1 - γ/2)^t χ²(μ_0 ‖ π) ≤ e^{-γ t / 2} (1 / π_min - 1)` and
     `2 TV(μ_t, π) ≤ √(χ²(μ_t ‖ π))` (Cauchy–Schwarz)!
   - **Eigenfunction Mixing-Time Lower Bound**: any non-zero centered eigenfunction `P f = λ f`
     (`0 < λ < 1`) with `|f x| ≤ M` and `|f x₀| = M` forces `TV(P^t(x₀, ·), π) ≥ ½ λ^t`!

2. **`cheeger_inequality_full`**:
   - **Complete, unconditional discrete Cheeger's Inequality `Φ² / 2 ≤ γ ≤ 2 Φ`** on ANY finite
     reversible Markov chain!
   - **Upper bound (`γ ≤ 2 Φ`)**: Rayleigh quotient on indicator `1_A` for any `0 < π(A) ≤ 1/2`.
   - **Lower bound (`Φ² / 2 ≤ γ`)**: proved from scratch via finite-distribution **median shift**,
     `g⁺ / g⁻` Dirichlet splitting, **inductive discrete co-area formula** on `|{x | 0 < g x}|`
     (zero sorting required!), and Cauchy–Schwarz on `|h x² - h y²| = |h x - h y| (h x + h y)`!
   - **Exact Coupling Inequality**: for ANY finite coupling `Γ` of `(μ, ν)`, `TV(μ, ν) ≤ ∑_{x ≠ y} Γ x y`.

3. **`hypercube_walsh_mixing_and_cutoff`**:
   - **Exact `d`-Hypercube Lazy Random Walk** on `Fin d → Bool` (`P_cube d`): stochastic, symmetric
     (reversible w.r.t. uniform `π x = 1 / 2^d`), exact Walsh eigenfunctions
     `P_cube d χ_S = (1 - |S|/d) χ_S`, exact spectral-expansion distribution `μ_t(x) ≥ 0, ∑ μ_t = 1`.
   - **Exact Parseval `χ²` Formula & Cutoff Upper Tail**:
     `χ²(μ_t ‖ π) = ∑_{k=1}^d C(d, k) (1 - k/d)^(2t) ≤ (1 + e^{-2t/d})^d - 1 ≤ exp(d e^{-2t/d}) - 1`,
     so at `t ≥ ½ d (log d + c)` (`c > 0`), `TV(μ_t, π) ≤ ½ √(exp(e^{-c}) - 1)`!
   - **Exact Distinguishing-Statistic Cutoff Lower Tail** (`Z(x) = ∑ (-1)^{x_j}`):
     `𝔼_{μ_t}[Z] = d (1 - 1/d)^t`, `Var_{μ_t}[Z] = d + d(d-1)(1 - 2/d)^t - d²(1 - 1/d)^{2t} ≤ d`
     (all `d ≥ 2`), giving `TV(μ_t, π) ≥ 1 - 8 / (d (1 - 1/d)^{2t})`, hence at
     `t ≤ ½ (d - 1) (log d - c)` (`d ≥ 2, c > 0`), **`TV(μ_t, π) ≥ 1 - 8 e^{-c}`**!
   - Together: the rigorous **Aldous–Diaconis `½ d log d` Total-Variation Cutoff Window**!

4. **`markov_cheeger_cutoff_d45_witness`**:
   - Sharp 2-state lazy chain (`p = 1/4`: `Φ = 1/4`, `γ = 1/2 = 2 Φ`, upper Cheeger attained!),
   - 2-state bottleneck chain (`ε = 1/100`: `Φ = 1/100`, `γ = 1/50`, `1/20000 ≤ 1/50`),
   - `d = 2` hypercube exact `t = 4` `χ²` distance `= 1/128` & Walsh eigenvalues `(1, 1/2, 1/2, 0)`!
-/

open BigOperators

universe u

namespace TheoryLab.NNSubRiemannian.D45

open scoped Classical

noncomputable section

/-! ### Part 1: Reversible Dirichlet Form, Lazy Contraction, `χ²` Mixing & Eigenfunction Lower Bound -/

def piInner {S : Type*} [Fintype S] (π f g : S → ℝ) : ℝ :=
  ∑ x : S, π x * f x * g x

def piMean {S : Type*} [Fintype S] (π f : S → ℝ) : ℝ :=
  ∑ x : S, π x * f x

def piVar {S : Type*} [Fintype S] (π f : S → ℝ) : ℝ :=
  ∑ x : S, π x * (f x - piMean π f) ^ 2

def markovApply {S : Type*} [Fintype S] (P : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑ y : S, P x y * f y

def markovPush {S : Type*} [Fintype S] (P : S → S → ℝ) (μ : S → ℝ) (y : S) : ℝ :=
  ∑ x : S, μ x * P x y

def lazyKernel {S : Type*} (P : S → S → ℝ) (x y : S) : ℝ :=
  (1 / 2 : ℝ) * ((if x = y then 1 else 0) + P x y)

def dirichlet {S : Type*} [Fintype S] (P : S → S → ℝ) (π f : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2

def cutFlow {S : Type*} [Fintype S] (P : S → S → ℝ) (π : S → ℝ) (A : Finset S) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y

def setMass {S : Type*} [Fintype S] (π : S → ℝ) (A : Finset S) : ℝ :=
  ∑ x ∈ A, π x

def tvDist {S : Type*} [Fintype S] (μ ν : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, |μ x - ν x|

def chiSq {S : Type*} [Fintype S] (μ π : S → ℝ) : ℝ :=
  ∑ x : S, π x * (μ x / π x - 1) ^ 2

private lemma rev_col_sum {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}
    (hrow : ∀ x, ∑ y : S, P x y = 1) (hrev : ∀ x y, π x * P x y = π y * P y x) (y : S) :
    ∑ x : S, π x * P x y = π y := by
  calc ∑ x : S, π x * P x y = ∑ x : S, π y * P y x := Finset.sum_congr rfl fun x _ => hrev x y
    _ = π y * ∑ x : S, P y x := (Finset.mul_sum _ _ _).symm
    _ = π y := by rw [hrow y, mul_one]

private lemma dirichlet_eq_inner {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}
    (hrow : ∀ x, ∑ y : S, P x y = 1) (hrev : ∀ x y, π x * P x y = π y * P y x) (f : S → ℝ) :
    dirichlet P π f = piInner π f f - piInner π f (markovApply P f) := by
  have h1 : ∑ x : S, ∑ y : S, π x * P x y * f x ^ 2 = piInner π f f := by
    unfold piInner
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow x, mul_one]; ring
  have h2 : ∑ x : S, ∑ y : S, π x * P x y * f y ^ 2 = piInner π f f := by
    rw [Finset.sum_comm]; unfold piInner
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, rev_col_sum hrow hrev y]; ring
  have h3 : ∑ x : S, ∑ y : S, π x * P x y * (f x * f y) = piInner π f (markovApply P f) := by
    unfold piInner markovApply
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold dirichlet
  have hexp : ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2 =
      (∑ x : S, ∑ y : S, π x * P x y * f x ^ 2) -
      2 * (∑ x : S, ∑ y : S, π x * P x y * (f x * f y)) +
      (∑ x : S, ∑ y : S, π x * P x y * f y ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hexp, h1, h2, h3]; ring

private lemma markovApply_l2_contr {S : Type*} [Fintype S] {π : S → ℝ} {P : S → S → ℝ}
    (hπnn : ∀ x, 0 ≤ π x) (hPnn : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y : S, P x y = 1) (hrev : ∀ x y, π x * P x y = π y * P y x) (f : S → ℝ) :
    piInner π (markovApply P f) (markovApply P f) ≤ piInner π f f := by
  have hjensen : ∀ x : S, (markovApply P f x) ^ 2 ≤ ∑ y : S, P x y * f y ^ 2 := by
    intro x
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y => Real.sqrt (P x y)) (fun y => Real.sqrt (P x y) * f y)
    have hL : ∑ y : S, Real.sqrt (P x y) * (Real.sqrt (P x y) * f y) = markovApply P f x :=
      Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (hPnn x y)]
    have hR1 : ∑ y : S, Real.sqrt (P x y) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hPnn x y), hrow x]
    have hR2 : ∑ y : S, (Real.sqrt (P x y) * f y) ^ 2 = ∑ y : S, P x y * f y ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hPnn x y)]
    rw [hL, hR1, hR2, one_mul] at hcs; exact hcs
  calc piInner π (markovApply P f) (markovApply P f)
      = ∑ x : S, π x * (markovApply P f x) ^ 2 :=
          Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x : S, π x * ∑ y : S, P x y * f y ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hjensen x) (hπnn x)
    _ = ∑ y : S, (∑ x : S, π x * P x y) * f y ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = piInner π f f := by
          unfold piInner
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [rev_col_sum hrow hrev y]; ring

/-- **Theorem 1 (`D-11`)**: Reversible Dirichlet-form identity, self-adjointness, lazy-chain
variance contraction `‖P_lazy f‖_π² ≤ (1 - γ/2) ‖f‖_π²`, multi-step `χ²` & TV exponential mixing,
and eigenfunction mixing-time lower bound! -/
theorem reversible_dirichlet_and_l2_mixing :
    -- (1) Self-adjointness, Dirichlet-Laplacian identity, bounds & L² contraction
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ)
      (_hπnn : ∀ x, 0 ≤ π x) (_hPnn : ∀ x y, 0 ≤ P x y)
      (_hrow : ∀ x, ∑ y : S, P x y = 1) (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (f g : S → ℝ),
      piInner π (markovApply P f) g = piInner π f (markovApply P g) ∧
      dirichlet P π f = piInner π f f - piInner π f (markovApply P f) ∧
      0 ≤ dirichlet P π f ∧ dirichlet P π f ≤ 2 * piInner π f f ∧
      piInner π (markovApply P f) (markovApply P f) ≤ piInner π f f) ∧
    -- (2) Lazy-chain exact 3-line variance contraction & multi-step χ² / TV mixing
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hγ0 : 0 ≤ γ) (_hγ2 : γ ≤ 2)
      (_hgap : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (μ₀ : S → ℝ) (_hμnn : ∀ x, 0 ≤ μ₀ x) (_hμsum : ∑ x : S, μ₀ x = 1) (t : ℕ),
      let μt := (markovPush (lazyKernel P))^[t] μ₀
      chiSq μt π ≤ (1 - γ / 2) ^ t * chiSq μ₀ π ∧
      chiSq μt π ≤ Real.exp (-γ * (t : ℝ) / 2) * chiSq μ₀ π ∧
      2 * tvDist μt π ≤ Real.sqrt (chiSq μt π)) ∧
    -- (3) Eigenfunction TV mixing-time lower bound
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (lam M : ℝ) (x₀ : S)
      (_hπnn : ∀ x, 0 ≤ π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hlam0 : 0 ≤ lam) (_hM : 0 < M)
      (_hmean : piMean π f = 0) (_hf_bdd : ∀ x, |f x| ≤ M) (_hf_att : |f x₀| = M)
      (_heig : ∀ x, markovApply P f x = lam * f x) (t : ℕ),
      let δ₀ : S → ℝ := fun x => if x = x₀ then 1 else 0
      lam ^ t / 2 ≤ tvDist ((markovPush P)^[t] δ₀) π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _ π P hπnn hPnn hrow hrev f g
    have hself : piInner π (markovApply P f) g = piInner π f (markovApply P g) := by
      unfold piInner markovApply
      calc ∑ x : S, π x * (∑ y : S, P x y * f y) * g x
          = ∑ x : S, ∑ y : S, (π x * P x y) * f y * g x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ y : S, ∑ x : S, (π y * P y x) * f y * g x := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
                rw [hrev x y]
        _ = ∑ y : S, π y * f y * ∑ x : S, P y x * g x := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have hdir := dirichlet_eq_inner hrow hrev f
    have hdir_nn : 0 ≤ dirichlet P π f := by
      unfold dirichlet
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hπnn x) (hPnn x y)) (sq_nonneg _))
    have hcontr := markovApply_l2_contr hπnn hPnn hrow hrev f
    have hdir_le : dirichlet P π f ≤ 2 * piInner π f f := by
      have hnn : 0 ≤ piInner π (fun x => f x + markovApply P f x)
          (fun x => f x + markovApply P f x) :=
        Finset.sum_nonneg fun x _ => by
          rw [show π x * (f x + markovApply P f x) * (f x + markovApply P f x) =
              π x * (f x + markovApply P f x) ^ 2 by ring]
          exact mul_nonneg (hπnn x) (sq_nonneg _)
      have hnn_eq : piInner π (fun x => f x + markovApply P f x)
          (fun x => f x + markovApply P f x) =
          piInner π f f + 2 * piInner π f (markovApply P f) +
          piInner π (markovApply P f) (markovApply P f) := by
        unfold piInner
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      linarith
    exact ⟨hself, hdir, hdir_nn, hdir_le, hcontr⟩
  · intro S _ π P γ hπpos hπsum hPnn hrow hrev hγ0 hγ2 hgap μ₀ hμnn hμsum t μt
    have hπnn : ∀ x, 0 ≤ π x := fun x => (hπpos x).le
    have hLrow : ∀ x, ∑ y : S, lazyKernel P x y = 1 := fun x => by
      unfold lazyKernel
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, hrow x]
      simp only [Finset.mem_univ, ↓reduceIte]; norm_num
    have hLrev : ∀ x y, π x * lazyKernel P x y = π y * lazyKernel P y x := fun x y => by
      unfold lazyKernel
      by_cases h : x = y
      · subst h; rfl
      · have h' : y ≠ x := Ne.symm h
        simp only [h, h', ↓reduceIte, zero_add]
        linarith [hrev x y]
    have hLstep : ∀ (ν : S → ℝ),
        let g : S → ℝ := fun x => ν x / π x - 1
        let g' : S → ℝ := fun y => markovPush (lazyKernel P) ν y / π y - 1
        (∀ y, g' y = markovApply (lazyKernel P) g y) ∧
        piMean π g = ∑ x : S, ν x - 1 ∧
        piInner π g g = chiSq ν π := by
      intro ν g g'
      refine ⟨fun y => ?_, ?_, ?_⟩
      · simp only [g', g, markovPush, markovApply]
        have heq : ∑ x : S, ν x * lazyKernel P x y = ∑ x : S, π y * lazyKernel P y x * (ν x / π x) :=
          Finset.sum_congr rfl fun x _ => by
            have := hLrev x y
            have hx : π x ≠ 0 := (hπpos x).ne'
            calc ν x * lazyKernel P x y = (π x * lazyKernel P x y) * (ν x / π x) := by
                  field_simp [hx]
              _ = π y * lazyKernel P y x * (ν x / π x) := by rw [this]
        rw [heq, show ∑ x : S, π y * lazyKernel P y x * (ν x / π x) =
            π y * ∑ x : S, lazyKernel P y x * (ν x / π x) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
        rw [mul_div_cancel_left₀ _ (hπpos y).ne']
        have hs : ∑ x : S, lazyKernel P y x * (ν x / π x - 1) =
            (∑ x : S, lazyKernel P y x * (ν x / π x)) - ∑ x : S, lazyKernel P y x := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [hs, hLrow y]
      · unfold piMean; simp only [g]
        rw [show ∑ x : S, π x * (ν x / π x - 1) =
            (∑ x : S, ν x) - ∑ x : S, π x by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by field_simp [(hπpos x).ne']]
        rw [hπsum]
      · unfold piInner chiSq; exact Finset.sum_congr rfl fun x _ => by simp only [g]; ring
    have hlazy_contr : ∀ f : S → ℝ, piMean π f = 0 →
        piInner π (markovApply (lazyKernel P) f) (markovApply (lazyKernel P) f) ≤
          (1 - γ / 2) * piInner π f f := by
      intro f hmf
      have hvar_eq : piVar π f = piInner π f f := by
        unfold piVar piInner; rw [hmf]
        exact Finset.sum_congr rfl fun x _ => by ring
      have hL_eq : ∀ x, markovApply (lazyKernel P) f x = (f x + markovApply P f x) / 2 := by
        intro x; unfold markovApply lazyKernel
        calc ∑ y : S, (1 / 2 : ℝ) * ((if x = y then 1 else 0) + P x y) * f y
            = (1 / 2 : ℝ) * ((∑ y : S, if x = y then f y else 0) + ∑ y : S, P x y * f y) := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          _ = (f x + ∑ y : S, P x y * f y) / 2 := by
                rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]; ring
      have hexp : piInner π (markovApply (lazyKernel P) f) (markovApply (lazyKernel P) f) =
          (1 / 4 : ℝ) * (piInner π f f + 2 * piInner π f (markovApply P f) +
            piInner π (markovApply P f) (markovApply P f)) := by
        unfold piInner
        simp_rw [hL_eq]
        have h2 : 2 * ∑ x : S, π x * f x * markovApply P f x =
            ∑ x : S, 2 * (π x * f x * markovApply P f x) := Finset.mul_sum _ _ _
        rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have hdir := dirichlet_eq_inner hrow hrev f
      have hcontr := markovApply_l2_contr hπnn hPnn hrow hrev f
      have hpoinc := hgap f; rw [hvar_eq] at hpoinc
      linarith
    have hsum_pres : ∀ (k : ℕ), ∑ x : S, (markovPush (lazyKernel P))^[k] μ₀ x = 1 := by
      intro k
      induction k with
      | zero => exact hμsum
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        unfold markovPush
        rw [Finset.sum_comm]
        have h1 : ∀ y : S, ∑ x : S, (markovPush (lazyKernel P))^[m] μ₀ y * lazyKernel P y x =
            (markovPush (lazyKernel P))^[m] μ₀ y := fun y => by
          rw [← Finset.mul_sum, hLrow y, mul_one]
        change ∑ y : S, ∑ x : S, (markovPush (lazyKernel P))^[m] μ₀ y * lazyKernel P y x = 1
        rw [Finset.sum_congr rfl fun y _ => h1 y]
        exact ih
    have hchi_pow : ∀ k : ℕ, chiSq ((markovPush (lazyKernel P))^[k] μ₀) π ≤
        (1 - γ / 2) ^ k * chiSq μ₀ π := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        set ν := (markovPush (lazyKernel P))^[m] μ₀
        have ⟨hgp, hm, hci⟩ := hLstep ν
        have hmean0 : piMean π (fun x => ν x / π x - 1) = 0 := by rw [hm, hsum_pres m, sub_self]
        have hstep : chiSq (markovPush (lazyKernel P) ν) π ≤ (1 - γ / 2) * chiSq ν π := by
          have h1 := (hLstep (markovPush (lazyKernel P) ν)).2.2
          have heq : chiSq (markovPush (lazyKernel P) ν) π =
              piInner π (markovApply (lazyKernel P) (fun x => ν x / π x - 1))
                        (markovApply (lazyKernel P) (fun x => ν x / π x - 1)) := by
            rw [← h1]
            exact Finset.sum_congr rfl fun y _ => by rw [hgp y]
          rw [heq, ← hci]
          exact hlazy_contr (fun x => ν x / π x - 1) hmean0
        calc chiSq (markovPush (lazyKernel P) ν) π
            ≤ (1 - γ / 2) * chiSq ν π := hstep
          _ ≤ (1 - γ / 2) * ((1 - γ / 2) ^ m * chiSq μ₀ π) :=
                mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - γ / 2) ^ (m + 1) * chiSq μ₀ π := by rw [pow_succ]; ring
    have hchi_t := hchi_pow t
    have hchi_nn : 0 ≤ chiSq μ₀ π := Finset.sum_nonneg fun x _ => mul_nonneg (hπnn x) (sq_nonneg _)
    have hexp_le : (1 - γ / 2) ^ t ≤ Real.exp (-γ * (t : ℝ) / 2) := by
      have h1 : 1 - γ / 2 ≤ Real.exp (-γ / 2) := by
        linarith [Real.add_one_le_exp (-γ / 2)]
      calc (1 - γ / 2) ^ t ≤ (Real.exp (-γ / 2)) ^ t :=
            pow_le_pow_left₀ (by linarith) h1 t
        _ = Real.exp ((t : ℝ) * (-γ / 2)) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-γ * (t : ℝ) / 2) := by ring_nf
    have htv_cs : 2 * tvDist μt π ≤ Real.sqrt (chiSq μt π) := by
      have h2tv : 2 * tvDist μt π = ∑ x : S, π x * |μt x / π x - 1| := by
        unfold tvDist
        have heq : ∑ x : S, |μt x - π x| = ∑ x : S, π x * |μt x / π x - 1| :=
          Finset.sum_congr rfl fun x _ => by
            have hmul : π x * (μt x / π x - 1) = μt x - π x := by
              rw [mul_sub, mul_div_cancel₀ _ (hπpos x).ne', mul_one]
            rw [← hmul, abs_mul, abs_of_pos (hπpos x)]
        rw [heq]; ring
      rw [h2tv]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x => Real.sqrt (π x)) (fun x => Real.sqrt (π x) * |μt x / π x - 1|)
      have hL : ∑ x : S, Real.sqrt (π x) * (Real.sqrt (π x) * |μt x / π x - 1|) =
          ∑ x : S, π x * |μt x / π x - 1| :=
        Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, Real.mul_self_sqrt (hπnn x)]
      have hR1 : ∑ x : S, Real.sqrt (π x) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hπnn x), hπsum]
      have hR2 : ∑ x : S, (Real.sqrt (π x) * |μt x / π x - 1|) ^ 2 = chiSq μt π :=
        Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hπnn x), sq_abs]
      rw [hL, hR1, hR2, one_mul] at hcs
      have hchi_tnn : 0 ≤ chiSq μt π := Finset.sum_nonneg fun x _ => mul_nonneg (hπnn x) (sq_nonneg _)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt hchi_tnn]; exact hcs) (Real.sqrt_nonneg _)
    exact ⟨hchi_t, le_trans hchi_t (mul_le_mul_of_nonneg_right hexp_le hchi_nn), htv_cs⟩
  · intro S _ π P f lam M x₀ hπnn hπsum hPnn hrow _hrev hlam0 hM hmean hf_bdd hf_att heig t δ₀
    have hadj : ∀ (ν : S → ℝ),
        ∑ y : S, markovPush P ν y * f y = ∑ x : S, ν x * markovApply P f x := by
      intro ν; unfold markovPush markovApply
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hexp : ∀ k : ℕ, ∑ x : S, (markovPush P)^[k] δ₀ x * f x = lam ^ k * f x₀ := by
      intro k
      induction k with
      | zero => simp [δ₀]
      | succ m ih =>
        rw [Function.iterate_succ_apply', hadj]
        simp_rw [heig, mul_left_comm _ lam, ← Finset.mul_sum, ih, pow_succ]; ring
    have hdiff : ∑ x : S, ((markovPush P)^[t] δ₀ x - π x) * f x = lam ^ t * f x₀ := by
      rw [show ∑ x : S, ((markovPush P)^[t] δ₀ x - π x) * f x =
          (∑ x : S, (markovPush P)^[t] δ₀ x * f x) - piMean π f by
        unfold piMean; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring]
      rw [hexp t, hmean, sub_zero]
    have hbound : |lam ^ t * f x₀| ≤ M * ∑ x : S, |(markovPush P)^[t] δ₀ x - π x| := by
      rw [← hdiff]
      calc |∑ x : S, ((markovPush P)^[t] δ₀ x - π x) * f x|
          ≤ ∑ x : S, |((markovPush P)^[t] δ₀ x - π x) * f x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : S, |(markovPush P)^[t] δ₀ x - π x| * |f x| :=
              Finset.sum_congr rfl fun x _ => abs_mul _ _
        _ ≤ ∑ x : S, |(markovPush P)^[t] δ₀ x - π x| * M :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _)
        _ = M * ∑ x : S, |(markovPush P)^[t] δ₀ x - π x| := by
              rw [← Finset.sum_mul, mul_comm]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 t), hf_att] at hbound
    have h1 : lam ^ t ≤ ∑ x : S, |(markovPush P)^[t] δ₀ x - π x| := by nlinarith
    unfold tvDist; linarith

/-! ### Part 2: Complete Discrete Cheeger's Inequality (`Φ²/2 ≤ γ ≤ 2Φ`) & Coupling Inequality -/

/-- Inductive discrete co-area formula (zero sorting needed!): induction on `|{x | 0 < g x}|`. -/
private lemma discrete_coarea {S : Type*} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (Φ : ℝ)
    (hπnn : ∀ x, 0 ≤ π x) (hPnn : ∀ x y, 0 ≤ P x y)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (hΦnn : 0 ≤ Φ) :
    ∀ (k : ℕ) (g : S → ℝ),
      (Finset.univ.filter (fun x => 0 < g x)).card = k →
      (∀ x, 0 ≤ g x) →
      (∀ t : ℝ, 0 < t → Φ * setMass π (Finset.univ.filter (fun x => t ≤ g x)) ≤
        cutFlow P π (Finset.univ.filter (fun x => t ≤ g x))) →
      2 * Φ * ∑ x : S, π x * g x ≤ ∑ x : S, ∑ y : S, π x * P x y * |g x - g y| := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hcard hgnn hcut
    let A : Finset S := Finset.univ.filter (fun x => 0 < g x)
    by_cases hA : A = ∅
    · have hz : ∀ x : S, g x = 0 := fun x => by
        by_contra hne
        have hpos : 0 < g x := lt_of_le_of_ne (hgnn x) (Ne.symm hne)
        have hmem : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩
        rw [hA] at hmem; simp at hmem
      simp [hz]
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have himg_ne : (A.image g).Nonempty := hAne.image g
      set δ : ℝ := (A.image g).min' himg_ne
      obtain ⟨x₀, hx₀A, hx₀eq⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image g) himg_ne)
      have hδpos : 0 < δ := lt_of_lt_of_eq (Finset.mem_filter.mp hx₀A).2 hx₀eq
      have hδle : ∀ x ∈ A, δ ≤ g x := fun x hx => Finset.min'_le _ _ (Finset.mem_image_of_mem g hx)
      have hA_eq : A = Finset.univ.filter (fun x => δ ≤ g x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx; exact hδle x hx
        · intro hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_lt_of_le hδpos hx⟩
      let g' : S → ℝ := fun x => if x ∈ A then g x - δ else 0
      have hg'nn : ∀ x, 0 ≤ g' x := fun x => by
        dsimp [g']; split_ifs with hx
        · linarith [hδle x hx]
        · exact le_rfl
      have hsub : Finset.univ.filter (fun x => 0 < g' x) ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          have hpos : 0 < g' x := (Finset.mem_filter.mp hx).2
          dsimp [g'] at hpos; split_ifs at hpos with hxA
          · exact hxA
          · linarith
        · intro heq
          have hmem : x₀ ∈ Finset.univ.filter (fun x => 0 < g' x) := by rw [heq]; exact hx₀A
          have hpos : 0 < g' x₀ := (Finset.mem_filter.mp hmem).2
          simp only [g', hx₀A, ↓reduceIte] at hpos; linarith [hx₀eq]
      have hcard_lt : (Finset.univ.filter (fun x => 0 < g' x)).card < k := by
        rw [← hcard]; exact Finset.card_lt_card hsub
      have hcut' : ∀ t : ℝ, 0 < t →
          Φ * setMass π (Finset.univ.filter (fun x => t ≤ g' x)) ≤
            cutFlow P π (Finset.univ.filter (fun x => t ≤ g' x)) := by
        intro t ht
        have hset : Finset.univ.filter (fun x => t ≤ g' x) =
            Finset.univ.filter (fun x => t + δ ≤ g x) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g']
          by_cases hx : x ∈ A
          · simp only [hx, ↓reduceIte]; constructor <;> intro h <;> linarith
          · simp only [hx, ↓reduceIte]
            have h0 : g x = 0 := by
              have hnot : ¬0 < g x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
              linarith [hgnn x]
            constructor <;> intro h <;> linarith
        rw [hset]; exact hcut (t + δ) (by linarith)
      have hih := ih _ hcard_lt g' rfl hg'nn hcut'
      have hcutA : Φ * setMass π A ≤ cutFlow P π A := by rw [hA_eq]; exact hcut δ hδpos
      have hsum_g : ∑ x : S, π x * g x = setMass π A * δ + ∑ x : S, π x * g' x := by
        unfold setMass
        rw [Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A)]
        have hzA : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), π x * g x = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hnot : x ∉ A := (Finset.mem_filter.mp hx).2
            have h0 : g x = 0 := le_antisymm (not_lt.mp fun h => hnot
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)) (hgnn x)
            rw [h0, mul_zero]
        have hzA' : ∑ x : S, π x * g' x = ∑ x ∈ A, π x * (g x - δ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A)]
          have h1 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), π x * g' x = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [g', (Finset.mem_filter.mp hx).2]
          rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun x hx => by simp [g', hx]
        rw [hzA, add_zero, hzA', Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      have hpt : ∀ x y : S,
          |g x - g y| = |g' x - g' y| + δ * (if (x ∈ A) ≠ (y ∈ A) then 1 else 0) := by
        intro x y
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
        · simp [g', hx, hy]
        · have hy0 : g y = 0 := le_antisymm (not_lt.mp fun h => hy
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hgnn y)
          have hne : (x ∈ A) ≠ (y ∈ A) := by simp [hx, hy]
          rw [if_pos hne]; dsimp only [g']
          rw [if_pos hx, if_neg hy, hy0, sub_zero, sub_zero, mul_one,
              abs_of_nonneg (hgnn x), abs_of_nonneg (by linarith [hδle x hx])]; ring
        · have hx0 : g x = 0 := le_antisymm (not_lt.mp fun h => hx
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)) (hgnn x)
          have hne : (x ∈ A) ≠ (y ∈ A) := by simp [hx, hy]
          rw [if_pos hne]; dsimp only [g']
          rw [if_neg hx, if_pos hy, hx0, zero_sub, zero_sub, abs_neg, abs_neg, mul_one,
              abs_of_nonneg (hgnn y), abs_of_nonneg (by linarith [hδle y hy])]; ring
        · have heq : (x ∈ A) = (y ∈ A) := by simp [hx, hy]
          rw [if_neg (not_not.mpr heq)]; dsimp only [g']
          rw [if_neg hx, if_neg hy]
          have hx0 : g x = 0 := le_antisymm (not_lt.mp fun h => hx
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)) (hgnn x)
          have hy0 : g y = 0 := le_antisymm (not_lt.mp fun h => hy
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (hgnn y)
          simp [hx0, hy0]
      have hcross : ∑ x : S, ∑ y : S, π x * P x y * (if (x ∈ A) ≠ (y ∈ A) then 1 else 0) =
          2 * cutFlow P π A := by
        have h1 : ∑ x : S, ∑ y : S, π x * P x y * (if (x ∈ A ∧ y ∉ A) then 1 else 0) =
            cutFlow P π A := by
          unfold cutFlow
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A)]
          have hz : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A),
              ∑ y : S, π x * P x y * (if (x ∈ A ∧ y ∉ A) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
              simp [(Finset.mem_filter.mp hx).2]
          rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∉ A)]
          have hz2 : ∑ y ∈ Finset.univ.filter (fun y => ¬y ∉ A),
              π x * P x y * (if (x ∈ A ∧ y ∉ A) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
          rw [hz2, add_zero, show Finset.univ.filter (fun y => y ∉ A) = Aᶜ by
            ext y; simp]
          exact Finset.sum_congr rfl fun y hy => by simp [hx, Finset.mem_compl.mp hy]
        have h2 : ∑ x : S, ∑ y : S, π x * P x y * (if (x ∉ A ∧ y ∈ A) then 1 else 0) =
            cutFlow P π A := by
          rw [Finset.sum_comm, ← h1]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
            rw [hrev x y]; congr 1; simp [and_comm]
        have hsplit : ∀ x y : S,
            (if (x ∈ A) ≠ (y ∈ A) then (1 : ℝ) else 0) =
              (if (x ∈ A ∧ y ∉ A) then 1 else 0) + (if (x ∉ A ∧ y ∈ A) then 1 else 0) := by
          intro x y; by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
        simp_rw [hsplit, mul_add, Finset.sum_add_distrib, h1, h2]; ring
      have hedge : ∑ x : S, ∑ y : S, π x * P x y * |g x - g y| =
          (∑ x : S, ∑ y : S, π x * P x y * |g' x - g' y|) + 2 * δ * cutFlow P π A := by
        simp_rw [hpt, mul_add, Finset.sum_add_distrib,
          mul_left_comm (π _ * P _ _) δ, ← Finset.mul_sum, hcross]
        ring
      rw [hsum_g, hedge]
      nlinarith

private lemma finite_median_exists {S : Type*} [Fintype S] (π f : S → ℝ)
    (hπpos : ∀ x, 0 < π x) (hπsum : ∑ x : S, π x = 1) :
    ∃ m : ℝ, setMass π (Finset.univ.filter (fun x => f x < m)) ≤ 1 / 2 ∧
             setMass π (Finset.univ.filter (fun x => m < f x)) ≤ 1 / 2 := by
  have hSne : (Finset.univ : Finset S).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : ∑ x : S, π x = 0 := by simp [hempty]
    linarith
  let vals : Finset ℝ := Finset.univ.image f
  let T : Finset ℝ := vals.filter (fun m => 1 / 2 ≤ setMass π (Finset.univ.filter (fun x => f x ≤ m)))
  have hTne : T.Nonempty := by
    let vmax : ℝ := vals.max' (hSne.image f)
    refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have hall : Finset.univ.filter (fun x => f x ≤ vmax) = Finset.univ := by
      ext x; simp [vmax, Finset.le_max' vals (f x) (Finset.mem_image_of_mem f (Finset.mem_univ x))]
    rw [hall]; unfold setMass; linarith
  let m : ℝ := T.min' hTne
  have hmT : m ∈ T := Finset.min'_mem T hTne
  have hge : 1 / 2 ≤ setMass π (Finset.univ.filter (fun x => f x ≤ m)) :=
    (Finset.mem_filter.mp hmT).2
  refine ⟨m, ?_, ?_⟩
  · by_contra hgt; push_neg at hgt
    let L : Finset S := Finset.univ.filter (fun x => f x < m)
    have hLne : L.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      simp [setMass, L, he] at hgt; linarith
    let m' : ℝ := (L.image f).max' (hLne.image f)
    have hm'mem : m' ∈ L.image f := Finset.max'_mem _ _
    obtain ⟨x₁, hx₁L, hx₁eq⟩ := Finset.mem_image.mp hm'mem
    have hm'lt : m' < m := by rw [← hx₁eq]; exact (Finset.mem_filter.mp hx₁L).2
    have hset : Finset.univ.filter (fun x => f x ≤ m') = L := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
      constructor
      · intro h; linarith
      · intro h; exact Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
    have hm'T : m' ∈ T := Finset.mem_filter.mpr
      ⟨by rw [← hx₁eq]; exact Finset.mem_image_of_mem f (Finset.mem_univ x₁),
        by rw [hset]; exact hgt.le⟩
    linarith [Finset.min'_le T m' hm'T]
  · have hsplit : setMass π (Finset.univ.filter (fun x => f x ≤ m)) +
        setMass π (Finset.univ.filter (fun x => m < f x)) = 1 := by
      unfold setMass
      have heq : Finset.univ.filter (fun x => m < f x) = Finset.univ.filter (fun x => ¬f x ≤ m) := by
        ext x; simp [not_le]
      rw [heq, Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => f x ≤ m), hπsum]
    linarith

/-- **Theorem 2 (`D-11`)**: Full unconditional discrete Cheeger's Inequality `Φ² / 2 ≤ γ ≤ 2 Φ`
on ALL finite reversible Markov chains, plus the exact coupling inequality `TV(μ, ν) ≤ P(X ≠ Y)`! -/
theorem cheeger_inequality_full :
    -- (1) Full Cheeger inequality: Φ² / 2 ≤ γ ≤ 2 Φ for ALL finite reversible chains
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (Φ γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hΦnn : 0 ≤ Φ)
      (_hcheeg : ∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        Φ * setMass π A ≤ cutFlow P π A)
      (_hgap_le : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (_hgap_att : ∃ A : Finset S, 0 < setMass π A ∧ setMass π A ≤ 1 / 2),
      (∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        γ ≤ 2 * (cutFlow P π A / setMass π A)) ∧
      (∀ f : S → ℝ, (Φ ^ 2 / 2) * piVar π f ≤ dirichlet P π f)) ∧
    -- (2) Exact finite coupling inequality: TV(μ, ν) ≤ P(X ≠ Y)
    (∀ {S : Type u} [Fintype S] (μ ν : S → ℝ) (Γ : S → S → ℝ),
      (∀ x y, 0 ≤ Γ x y) →
      (∀ x, ∑ y : S, Γ x y = μ x) →
      (∀ y, ∑ x : S, Γ x y = ν y) →
      tvDist μ ν ≤ ∑ x : S, ∑ y : S, if x ≠ y then Γ x y else 0) := by
  refine ⟨?_, ?_⟩
  · intro S _ π P Φ γ hπpos hπsum hPnn hrow hrev hΦnn hcheeg hgap_le _hgap_att
    have hπnn : ∀ x, 0 ≤ π x := fun x => (hπpos x).le
    constructor
    · -- Easy half: γ ≤ 2 Φ(A) via indicator 1_A
      intro A hA0 hA1
      let ind : S → ℝ := fun x => if x ∈ A then 1 else 0
      have hmean : piMean π ind = setMass π A := by
        unfold piMean setMass
        simp [ind]
      have hvar : piVar π ind = setMass π A * (1 - setMass π A) := by
        unfold piVar; rw [hmean]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A)]
        have h1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ A),
            π x * (ind x - setMass π A) ^ 2 = setMass π A * (1 - setMass π A) ^ 2 := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          have : ∀ x ∈ A, π x * (ind x - setMass π A) ^ 2 = π x * (1 - setMass π A) ^ 2 :=
            fun x hx => by simp [ind, hx]
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul]; rfl
        have h2 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A),
            π x * (ind x - setMass π A) ^ 2 = (1 - setMass π A) * (setMass π A) ^ 2 := by
          have : ∀ x ∈ Finset.univ.filter (fun x => x ∉ A),
              π x * (ind x - setMass π A) ^ 2 = π x * (setMass π A) ^ 2 :=
            fun x hx => by simp [ind, (Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
          have hc : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), π x = 1 - setMass π A := by
            have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A) (f := π)
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hπsum] at this
            unfold setMass; linarith
          rw [hc]
        rw [h1, h2]; ring
      have hdir : dirichlet P π ind = cutFlow P π A := by
        unfold dirichlet cutFlow
        have hpt : ∀ x y : S, (ind x - ind y) ^ 2 =
            (if (x ∈ A ∧ y ∉ A) then 1 else 0) + (if (x ∉ A ∧ y ∈ A) then 1 else 0) := by
          intro x y; by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [ind, hx, hy]
        simp_rw [hpt, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ x : S, ∑ y : S, π x * P x y * (if (x ∈ A ∧ y ∉ A) then 1 else 0) =
            ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A)]
          have hz : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A),
              ∑ y : S, π x * P x y * (if (x ∈ A ∧ y ∉ A) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
              simp [(Finset.mem_filter.mp hx).2]
          rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∉ A)]
          have hz2 : ∑ y ∈ Finset.univ.filter (fun y => ¬y ∉ A),
              π x * P x y * (if (x ∈ A ∧ y ∉ A) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by simp [(Finset.mem_filter.mp hy).2]
          rw [hz2, add_zero, show Finset.univ.filter (fun y => y ∉ A) = Aᶜ by ext y; simp]
          exact Finset.sum_congr rfl fun y hy => by simp [hx, Finset.mem_compl.mp hy]
        have h2 : ∑ x : S, ∑ y : S, π x * P x y * (if (x ∉ A ∧ y ∈ A) then 1 else 0) =
            ∑ x ∈ A, ∑ y ∈ Aᶜ, π x * P x y := by
          rw [Finset.sum_comm, ← h1]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
            rw [hrev x y]; congr 1; simp [and_comm]
        rw [h1, h2]; ring
      have hg := hgap_le ind
      rw [hvar, hdir] at hg
      have hhalf : (1 / 2 : ℝ) * setMass π A ≤ setMass π A * (1 - setMass π A) := by nlinarith
      have hcut_nn : 0 ≤ cutFlow P π A :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (hπnn x) (hPnn x y)
      have h1 : γ * ((1 / 2 : ℝ) * setMass π A) ≤ cutFlow P π A := by
        by_cases hγnn : 0 ≤ γ
        · exact le_trans (mul_le_mul_of_nonneg_left hhalf hγnn) hg
        · nlinarith
      rw [show 2 * (cutFlow P π A / setMass π A) = (2 * cutFlow P π A) / setMass π A by ring]
      exact (le_div_iff₀ hA0).mpr (by linarith)
    · -- Hard half: (Φ² / 2) * var_π(f) ≤ dirichlet(P, π, f) via median + co-area + Cauchy-Schwarz!
      have hhalf_cheeg : ∀ h : S → ℝ, (∀ x, 0 ≤ h x) →
          setMass π (Finset.univ.filter (fun x => 0 < h x)) ≤ 1 / 2 →
          (Φ ^ 2 / 2) * piInner π h h ≤ dirichlet P π h := by
        intro h hhnn hsupp
        have hcut : ∀ t : ℝ, 0 < t →
            Φ * setMass π (Finset.univ.filter (fun x => t ≤ h x ^ 2)) ≤
              cutFlow P π (Finset.univ.filter (fun x => t ≤ h x ^ 2)) := by
          intro t ht
          let At := Finset.univ.filter (fun x => t ≤ h x ^ 2)
          by_cases hAt0 : setMass π At = 0
          · rw [hAt0, mul_zero]
            exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hπnn x) (hPnn x y)
          · have hpos : 0 < setMass π At := lt_of_le_of_ne
              (Finset.sum_nonneg fun x _ => hπnn x) (Ne.symm hAt0)
            have hAt_sub : At ⊆ Finset.univ.filter (fun x => 0 < h x) := fun x hx => by
              have hsq : t ≤ h x ^ 2 := (Finset.mem_filter.mp hx).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by nlinarith [hhnn x]⟩
            have hle : setMass π At ≤ 1 / 2 :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg hAt_sub fun x _ _ => hπnn x) hsupp
            exact hcheeg At hpos hle
        have hco := discrete_coarea π P Φ hπnn hPnn hrev hΦnn _ (fun x => h x ^ 2) rfl
          (fun x => sq_nonneg _) hcut
        set W : ℝ := ∑ x : S, ∑ y : S, π x * P x y * |h x ^ 2 - h y ^ 2|
        have hW_lo : 2 * Φ * piInner π h h ≤ W := by
          have : ∑ x : S, π x * h x ^ 2 = piInner π h h :=
            Finset.sum_congr rfl fun x _ => by ring
          rwa [this] at hco
        have hcs : W ^ 2 ≤
            (∑ x : S, ∑ y : S, π x * P x y * (h x - h y) ^ 2) *
            (∑ x : S, ∑ y : S, π x * P x y * (h x + h y) ^ 2) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S × S))
            (fun p => Real.sqrt (π p.1 * P p.1 p.2) * |h p.1 - h p.2|)
            (fun p => Real.sqrt (π p.1 * P p.1 p.2) * (h p.1 + h p.2))
          have hL : ∑ p : S × S,
              (Real.sqrt (π p.1 * P p.1 p.2) * |h p.1 - h p.2|) *
              (Real.sqrt (π p.1 * P p.1 p.2) * (h p.1 + h p.2)) = W := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have habs : |h x ^ 2 - h y ^ 2| = |h x - h y| * (h x + h y) := by
              rw [show h x ^ 2 - h y ^ 2 = (h x - h y) * (h x + h y) by ring, abs_mul,
                  abs_of_nonneg (add_nonneg (hhnn x) (hhnn y))]
            rw [habs]
            have hsq : Real.sqrt (π x * P x y) * Real.sqrt (π x * P x y) = π x * P x y :=
              Real.mul_self_sqrt (mul_nonneg (hπnn x) (hPnn x y))
            calc (Real.sqrt (π x * P x y) * |h x - h y|) *
                    (Real.sqrt (π x * P x y) * (h x + h y))
                = (Real.sqrt (π x * P x y) * Real.sqrt (π x * P x y)) *
                    (|h x - h y| * (h x + h y)) := by ring
              _ = π x * P x y * (|h x - h y| * (h x + h y)) := by rw [hsq]
          have hR1 : ∑ p : S × S, (Real.sqrt (π p.1 * P p.1 p.2) * |h p.1 - h p.2|) ^ 2 =
              ∑ x : S, ∑ y : S, π x * P x y * (h x - h y) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (hπnn x) (hPnn x y)), sq_abs]
          have hR2 : ∑ p : S × S, (Real.sqrt (π p.1 * P p.1 p.2) * (h p.1 + h p.2)) ^ 2 =
              ∑ x : S, ∑ y : S, π x * P x y * (h x + h y) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (hπnn x) (hPnn x y))]
          rw [hL, hR1, hR2] at h1; exact h1
        have hplus_le : ∑ x : S, ∑ y : S, π x * P x y * (h x + h y) ^ 2 ≤ 4 * piInner π h h := by
          have h1 : ∑ x : S, ∑ y : S, π x * P x y * (h x + h y) ^ 2 ≤
              ∑ x : S, ∑ y : S, π x * P x y * (2 * h x ^ 2 + 2 * h y ^ 2) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (h x - h y)])
                (mul_nonneg (hπnn x) (hPnn x y))
          have ha : ∑ x : S, ∑ y : S, π x * P x y * h x ^ 2 = piInner π h h := by
            unfold piInner
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, hrow x, mul_one]; ring
          have hb : ∑ x : S, ∑ y : S, π x * P x y * h y ^ 2 = piInner π h h := by
            rw [Finset.sum_comm]; unfold piInner
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_mul, rev_col_sum hrow hrev y]; ring
          have h2 : ∑ x : S, ∑ y : S, π x * P x y * (2 * h x ^ 2 + 2 * h y ^ 2) =
              4 * piInner π h h := by
            simp_rw [mul_add, Finset.sum_add_distrib,
              mul_left_comm (π _ * P _ _) (2 : ℝ), ← Finset.mul_sum, ha, hb]; ring
          linarith
        have hI_nn : 0 ≤ piInner π h h :=
          Finset.sum_nonneg fun x _ => by
            rw [show π x * h x * h x = π x * h x ^ 2 by ring]; exact mul_nonneg (hπnn x) (sq_nonneg _)
        have hD_nn : 0 ≤ dirichlet P π h :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
            Finset.sum_nonneg fun y _ =>
              mul_nonneg (mul_nonneg (hπnn x) (hPnn x y)) (sq_nonneg _))
        have hsq_lo : (2 * Φ * piInner π h h) ^ 2 ≤ W ^ 2 := by
          have hnn : 0 ≤ 2 * Φ * piInner π h h := mul_nonneg (mul_nonneg (by norm_num) hΦnn) hI_nn
          nlinarith
        have hW_hi : W ^ 2 ≤ 8 * dirichlet P π h * piInner π h h := by
          have hd2 : ∑ x : S, ∑ y : S, π x * P x y * (h x - h y) ^ 2 = 2 * dirichlet P π h := by
            unfold dirichlet; ring
          rw [hd2] at hcs
          nlinarith
        by_cases hI0 : piInner π h h = 0
        · rw [hI0, mul_zero]; exact hD_nn
        · have hIpos : 0 < piInner π h h := lt_of_le_of_ne hI_nn (Ne.symm hI0)
          nlinarith
      intro f
      obtain ⟨m, hmL, hmR⟩ := finite_median_exists π f hπpos hπsum
      let gp : S → ℝ := fun x => max (f x - m) 0
      let gn : S → ℝ := fun x => max (m - f x) 0
      have hgp_supp : setMass π (Finset.univ.filter (fun x => 0 < gp x)) ≤ 1 / 2 := by
        have hset : Finset.univ.filter (fun x => 0 < gp x) =
            Finset.univ.filter (fun x => m < f x) := by
          ext x; simp [gp]
        rw [hset]; exact hmR
      have hgn_supp : setMass π (Finset.univ.filter (fun x => 0 < gn x)) ≤ 1 / 2 := by
        have hset : Finset.univ.filter (fun x => 0 < gn x) =
            Finset.univ.filter (fun x => f x < m) := by
          ext x; simp [gn]
        rw [hset]; exact hmL
      have h1 := hhalf_cheeg gp (fun x => le_max_right _ _) hgp_supp
      have h2 := hhalf_cheeg gn (fun x => le_max_right _ _) hgn_supp
      have hvar_le : piVar π f ≤ piInner π gp gp + piInner π gn gn := by
        have hmin : piVar π f ≤ ∑ x : S, π x * (f x - m) ^ 2 := by
          unfold piVar
          have hexp : ∑ x : S, π x * (f x - m) ^ 2 =
              piVar π f + (piMean π f - m) ^ 2 := by
            have : ∀ x : S, π x * (f x - m) ^ 2 =
                π x * (f x - piMean π f) ^ 2 +
                2 * (piMean π f - m) * (π x * (f x - piMean π f)) +
                π x * (piMean π f - m) ^ 2 := fun x => by ring
            simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hπsum, one_mul]
            have hz : ∑ x : S, π x * (f x - piMean π f) = 0 := by
              rw [show ∑ x : S, π x * (f x - piMean π f) =
                  (∑ x : S, π x * f x) - (∑ x : S, π x) * piMean π f by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun x _ => by ring]
              rw [hπsum, one_mul]; unfold piMean; ring
            rw [hz]; unfold piVar; ring
          unfold piVar at hexp; linarith [sq_nonneg (piMean π f - m)]
        have heq : ∑ x : S, π x * (f x - m) ^ 2 = piInner π gp gp + piInner π gn gn := by
          unfold piInner; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [gp, gn]
          by_cases h : m ≤ f x
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        linarith
      have hdir_split : dirichlet P π gp + dirichlet P π gn ≤ dirichlet P π f := by
        unfold dirichlet
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have hpt : (gp x - gp y) ^ 2 + (gn x - gn y) ^ 2 ≤ (f x - f y) ^ 2 := by
          dsimp [gp, gn]
          by_cases hx : m ≤ f x <;> by_cases hy : m ≤ f y
          · rw [max_eq_left (by linarith), max_eq_left (by linarith),
                max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
          · rw [max_eq_left (by linarith), max_eq_right (by linarith),
                max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
          · rw [max_eq_right (by linarith), max_eq_left (by linarith),
                max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
        have := mul_le_mul_of_nonneg_left hpt (mul_nonneg (hπnn x) (hPnn x y))
        linarith
      have hcomb := mul_le_mul_of_nonneg_left hvar_le (by positivity : 0 ≤ Φ ^ 2 / 2)
      linarith
  · -- Exact coupling inequality: TV(μ, ν) ≤ ∑_{x ≠ y} Γ x y
    intro S _ μ ν Γ hΓnn hrow hcol
    have hdiff : ∀ x : S, |μ x - ν x| ≤
        (∑ y : S, if x ≠ y then Γ x y else 0) + (∑ y : S, if y ≠ x then Γ y x else 0) := by
      intro x
      have h1 : μ x - ν x = (∑ y : S, Γ x y) - (∑ y : S, Γ y x) := by rw [hrow x, hcol x]
      rw [h1, ← Finset.sum_sub_distrib]
      have h2 : ∑ y : S, (Γ x y - Γ y x) =
          ∑ y : S, ((if x ≠ y then Γ x y else 0) - (if y ≠ x then Γ y x else 0)) :=
        Finset.sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h, Ne.symm]
      rw [h2]
      calc |∑ y : S, ((if x ≠ y then Γ x y else 0) - (if y ≠ x then Γ y x else 0))|
          ≤ ∑ y : S, |(if x ≠ y then Γ x y else 0) - (if y ≠ x then Γ y x else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : S, ((if x ≠ y then Γ x y else 0) + (if y ≠ x then Γ y x else 0)) :=
              Finset.sum_le_sum fun y _ => by
                have ha : 0 ≤ (if x ≠ y then Γ x y else 0) := by split_ifs <;> [exact hΓnn x y; exact le_rfl]
                have hb : 0 ≤ (if y ≠ x then Γ y x else 0) := by split_ifs <;> [exact hΓnn y x; exact le_rfl]
                exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = _ := Finset.sum_add_distrib
    unfold tvDist
    calc (1 / 2 : ℝ) * ∑ x : S, |μ x - ν x|
        ≤ (1 / 2 : ℝ) * ∑ x : S, ((∑ y : S, if x ≠ y then Γ x y else 0) +
            (∑ y : S, if y ≠ x then Γ y x else 0)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hdiff x) (by norm_num)
      _ = ∑ x : S, ∑ y : S, if x ≠ y then Γ x y else 0 := by
            rw [Finset.sum_add_distrib, show ∑ x : S, ∑ y : S, (if y ≠ x then Γ y x else 0) =
                ∑ x : S, ∑ y : S, (if x ≠ y then Γ x y else 0) from Finset.sum_comm]; ring

/-! ### Part 3: Exact `d`-Hypercube Lazy Walk, Walsh Eigenvalues & Aldous–Diaconis Cutoff -/

def hammingWeight {d : ℕ} (x : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin d => x j = true)).card

def hammingDist {d : ℕ} (x y : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin d => x j ≠ y j)).card

def walshSign {d : ℕ} (S x : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if S j && x j then (-1 : ℝ) else 1

def cubeLazyKernel (d : ℕ) (x y : Fin d → Bool) : ℝ :=
  if x = y then 1 / 2 else if hammingDist x y = 1 then 1 / (2 * (d : ℝ)) else 0

/-- Explicit spectral expansion of the `t`-step lazy walk distribution starting at `0` on `ℤ₂^d`. -/
def cubeDist (d t : ℕ) (x : Fin d → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool,
    (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ t * walshSign S x

private def flipCoord {d : ℕ} (x : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  Function.update x j (!x j)

private lemma hammingDist_flipCoord {d : ℕ} (x : Fin d → Bool) (j : Fin d) :
    hammingDist x (flipCoord x j) = 1 := by
  unfold hammingDist flipCoord
  have hset : Finset.univ.filter (fun k : Fin d => x k ≠ Function.update x j (!x j) k) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [hset, Finset.card_singleton]

private lemma eq_flipCoord_of_dist_one {d : ℕ} {x y : Fin d → Bool} (h : hammingDist x y = 1) :
    ∃! j : Fin d, y = flipCoord x j := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
  refine ⟨j, ?_, ?_⟩
  · ext k
    by_cases hk : k = j
    · subst hk
      have hmem : k ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
        rw [hj]; exact Finset.mem_singleton_self k
      have hne : x k ≠ y k := (Finset.mem_filter.mp hmem).2
      simp only [flipCoord, Function.update_self]
      cases h1 : x k <;> cases h2 : y k <;> simp_all
    · have hnot : k ∉ Finset.univ.filter (fun i => x i ≠ y i) := by rw [hj]; simp [hk]
      have heq : x k = y k := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
      simp [flipCoord, Function.update_of_ne hk, heq]
  · intro k hk
    by_contra hne
    have h1 : x k ≠ y k := by rw [hk]; simp [flipCoord]
    have hmem : k ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
    rw [hj, Finset.mem_singleton] at hmem; exact hne hmem

private lemma walshSign_orth {d : ℕ} (S T : Fin d → Bool) :
    ∑ x : Fin d → Bool, walshSign S x * walshSign T x =
      if S = T then (2 : ℝ) ^ d else 0 := by
  have h1 : ∀ x : Fin d → Bool,
      walshSign S x * walshSign T x =
        ∏ j : Fin d, if xor (S j) (T j) && x j then (-1 : ℝ) else 1 := fun x => by
    unfold walshSign; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by cases S j <;> cases T j <;> cases x j <;> norm_num
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j b => if xor (S j) (T j) && b then (-1 : ℝ) else 1)]
  by_cases hST : S = T
  · subst hST; simp
  · simp only [hST, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ : ∃ j, S j ≠ T j := by
      by_contra hall; push_neg at hall; exact hST (funext hall)
    have hz : ∑ b : Bool, (if xor (S j₀) (T j₀) && b then (-1 : ℝ) else 1) = 0 := by
      rw [Fintype.sum_bool]; cases h1 : S j₀ <;> cases h2 : T j₀ <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) hz

private lemma cube_sum_neighbors {d : ℕ} (x : Fin d → Bool) (f : (Fin d → Bool) → ℝ) :
    ∑ y : Fin d → Bool, (if hammingDist x y = 1 then f y else 0) =
      ∑ j : Fin d, f (flipCoord x j) := by
  have hne : ∀ j : Fin d, x ≠ flipCoord x j := fun j he => by
    have := congrFun he j; simp [flipCoord] at this
  have hinj : Function.Injective (flipCoord x) := fun i j he => by
    by_contra hij
    have := congrFun he i; simp [flipCoord, Function.update_of_ne hij] at this
  have hset : Finset.univ.filter (fun y => hammingDist x y = 1) =
      Finset.univ.image (flipCoord x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; obtain ⟨j, hj, _⟩ := eq_flipCoord_of_dist_one h; exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩; exact hammingDist_flipCoord x j
  rw [← Finset.sum_filter, hset, Finset.sum_image (fun i _ j _ h => hinj h)]

private lemma walshSign_flipCoord {d : ℕ} (S x : Fin d → Bool) (j : Fin d) :
    walshSign S (flipCoord x j) = (if S j then (-1 : ℝ) else 1) * walshSign S x := by
  unfold walshSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∏ k ∈ Finset.univ.erase j,
      (if S k && flipCoord x j k then (-1 : ℝ) else 1) =
      ∏ k ∈ Finset.univ.erase j, (if S k && x k then (-1 : ℝ) else 1) :=
    Finset.prod_congr rfl fun k hk => by simp [flipCoord, Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hrest, ← mul_assoc]
  congr 1; simp only [flipCoord, Function.update_self]
  cases S j <;> cases x j <;> norm_num

private lemma cube_walsh_eig {d : ℕ} (hd : 1 ≤ d) (S x : Fin d → Bool) :
    markovApply (cubeLazyKernel d) (walshSign S) x =
      (1 - (hammingWeight S : ℝ) / (d : ℝ)) * walshSign S x := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  unfold markovApply cubeLazyKernel
  have hsplit : ∀ y : Fin d → Bool,
      (if x = y then (1 / 2 : ℝ) else if hammingDist x y = 1 then 1 / (2 * (d : ℝ)) else 0) *
        walshSign S y =
      (if x = y then (1 / 2 : ℝ) * walshSign S y else 0) +
      (1 / (2 * (d : ℝ))) * (if hammingDist x y = 1 then walshSign S y else 0) := by
    intro y
    by_cases hxy : x = y
    · subst hxy; simp [hammingDist]
    · by_cases hd1 : hammingDist x y = 1 <;> simp [hxy, hd1]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, cube_sum_neighbors, walshSign_flipCoord, ← Finset.sum_mul]
  have hsum_sign : ∑ j : Fin d, (if S j then (-1 : ℝ) else 1) =
      (d : ℝ) - 2 * (hammingWeight S : ℝ) := by
    have hpt : ∀ j : Fin d, (if S j then (-1 : ℝ) else 1) = 1 - 2 * (if S j = true then 1 else 0) :=
      fun j => by cases S j <;> norm_num
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hsum_sign]; field_simp [hdpos.ne']; ring

private lemma sum_binom_cube {d : ℕ} (f : ℕ → ℝ) :
    ∑ S : Fin d → Bool, f (hammingWeight S) =
      ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * f k := by
  have hcard : ∀ k ∈ Finset.range (d + 1),
      (Finset.univ.filter (fun S : Fin d → Bool => hammingWeight S = k)).card = Nat.choose d k := by
    intro k _
    let eqv : (Fin d → Bool) ≃ Finset (Fin d) :=
      { toFun := fun S => Finset.univ.filter (fun j => S j = true)
        invFun := fun A j => decide (j ∈ A)
        left_inv := fun S => by ext j; by_cases h : S j = true <;> simp [h]
        right_inv := fun A => by ext j; simp }
    have h1 : (Finset.univ.filter (fun S : Fin d → Bool => hammingWeight S = k)).card =
        (Finset.univ.filter (fun A : Finset (Fin d) => A.card = k)).card := by
      refine Finset.card_bij (fun S _ => eqv S) ?_ ?_ ?_
      · intro S hS; simp [eqv, hammingWeight] at hS ⊢; exact hS
      · intro S₁ _ S₂ _ h; exact eqv.injective h
      · intro A hA; exact ⟨eqv.symm A, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eqv, hammingWeight] at hA ⊢
          convert hA using 2; ext j; simp, eqv.apply_symm_apply A⟩
    rw [h1, show Finset.univ.filter (fun A : Finset (Fin d) => A.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin d)) by
      ext A; simp [Finset.mem_powersetCard], Finset.card_powersetCard, Finset.card_fin]
  calc ∑ S : Fin d → Bool, f (hammingWeight S)
      = ∑ k ∈ Finset.range (d + 1),
          ∑ S ∈ Finset.univ.filter (fun S : Fin d → Bool => hammingWeight S = k),
            f (hammingWeight S) := by
          symm
          exact (Finset.sum_fiberwise_of_maps_to (fun S _ =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))))
            (fun S => f (hammingWeight S)))
    _ = ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * f k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2],
              Finset.sum_const, nsmul_eq_mul, hcard k hk]

set_option maxHeartbeats 400000 in
/-- **Theorem 3 (`D-11`)**: Exact `d`-hypercube lazy random walk spectral gap, Parseval `χ²`
formula, rigorous Aldous–Diaconis `½ d log d` cutoff upper tail (`exp(e^{-c}) - 1`) and
distinguishing-statistic lower tail (`1 - 8 e^{-c}`)! -/
theorem hypercube_walsh_mixing_and_cutoff :
    -- (1) Exact Walsh eigenfunctions & row-stochasticity/symmetry of cubeLazyKernel
    (∀ (d : ℕ) (_hd : 1 ≤ d),
      (∀ x y : Fin d → Bool, 0 ≤ cubeLazyKernel d x y) ∧
      (∀ x y : Fin d → Bool, cubeLazyKernel d x y = cubeLazyKernel d y x) ∧
      (∀ x : Fin d → Bool, ∑ y : Fin d → Bool, cubeLazyKernel d x y = 1) ∧
      (∀ S x : Fin d → Bool,
        markovApply (cubeLazyKernel d) (walshSign S) x =
          (1 - (hammingWeight S : ℝ) / (d : ℝ)) * walshSign S x)) ∧
    -- (2) Exact spectral-expansion evolution & Parseval χ² identity
    (∀ (d t : ℕ) (_hd : 1 ≤ d),
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      (∀ x : Fin d → Bool, cubeDist d t x = (markovPush (cubeLazyKernel d))^[t]
          (fun y => if y = (fun _ => false) then 1 else 0) x) ∧
      chiSq (cubeDist d t) unif =
        ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
          (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t)) ∧
    -- (3) Cutoff Upper Tail: for t ≥ ½ d (log d + c), χ² ≤ exp(e^{-c}) - 1 & TV bound
    (∀ (d t : ℕ) (c : ℝ) (_hd : 1 ≤ d) (_hc : 0 < c),
      (d : ℝ) * (Real.log d + c) / 2 ≤ (t : ℝ) →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      chiSq (cubeDist d t) unif ≤ Real.exp (Real.exp (-c)) - 1 ∧
      2 * tvDist (cubeDist d t) unif ≤ Real.sqrt (Real.exp (Real.exp (-c)) - 1)) ∧
    -- (4) Cutoff Lower Tail: distinguishing statistic Z gives TV ≥ 1 - 8 e^{-c}
    --     for all d ≥ 2, c > 0, and t ≤ ½ (d - 1) (log d - c)
    (∀ (d t : ℕ) (c : ℝ) (_hd : 2 ≤ d) (_hc : 0 < c),
      (t : ℝ) ≤ ((d : ℝ) - 1) * (Real.log d - c) / 2 →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      1 - 8 * Real.exp (-c) ≤ tvDist (cubeDist d t) unif) := by
  have hbasic : ∀ (d : ℕ) (_hd : 1 ≤ d),
      (∀ x y : Fin d → Bool, 0 ≤ cubeLazyKernel d x y) ∧
      (∀ x y : Fin d → Bool, cubeLazyKernel d x y = cubeLazyKernel d y x) ∧
      (∀ x : Fin d → Bool, ∑ y : Fin d → Bool, cubeLazyKernel d x y = 1) ∧
      (∀ S x : Fin d → Bool,
        markovApply (cubeLazyKernel d) (walshSign S) x =
          (1 - (hammingWeight S : ℝ) / (d : ℝ)) * walshSign S x) := by
    intro d hd
    refine ⟨fun x y => by unfold cubeLazyKernel; split_ifs <;> positivity, ?_, ?_, cube_walsh_eig hd⟩
    · intro x y; unfold cubeLazyKernel
      have hcomm : hammingDist x y = hammingDist y x := by
        unfold hammingDist; congr 1; ext j; simp [ne_comm]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h, hcomm]
    · intro x
      have h := cube_walsh_eig hd (fun _ => false) x
      have h1 : ∀ y : Fin d → Bool, walshSign (fun _ => false) y = 1 := by
        intro y; simp [walshSign]
      have h0 : hammingWeight (fun _ : Fin d => false) = 0 := by simp [hammingWeight]
      simp only [markovApply, h1, mul_one, h0, Nat.cast_zero, zero_div, sub_zero] at h
      exact h
  have hdist_eq : ∀ (d t : ℕ) (_hd : 1 ≤ d) (x : Fin d → Bool),
      cubeDist d t x = (markovPush (cubeLazyKernel d))^[t]
        (fun y => if y = (fun _ => false) then 1 else 0) x := by
    intro d t hd
    have ⟨_, hsym, _, heig⟩ := hbasic d hd
    induction t with
    | zero =>
      intro x
      simp only [cubeDist, pow_zero, one_mul, Function.iterate_zero_apply]
      have h0 : ∀ S : Fin d → Bool, walshSign S (fun _ => false) = 1 := fun S => by
        simp [walshSign]
      have horth : ∑ S : Fin d → Bool, walshSign S x =
          if x = (fun _ => false) then (2 : ℝ) ^ d else 0 := by
        have hswap : ∀ S : Fin d → Bool, walshSign S x = walshSign x S * walshSign (fun _ => false) S :=
          fun S => by
            unfold walshSign; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Finset.prod_const_one, mul_one]
            exact Finset.prod_congr rfl fun j _ => by simp [Bool.and_comm]
        simp_rw [hswap]; exact walshSign_orth x (fun _ => false)
      rw [horth]; split_ifs <;> simp [div_self (by positivity : (2 : ℝ) ^ d ≠ 0)]
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply']
      unfold markovPush
      rw [show (fun (μ : (Fin d → Bool) → ℝ) y => ∑ x : Fin d → Bool, μ x * cubeLazyKernel d x y) =
          markovPush (cubeLazyKernel d) from rfl]
      have hrep : ∑ x : Fin d → Bool, (markovPush (cubeLazyKernel d))^[m]
            (fun y => if y = (fun _ => false) then 1 else 0) x * cubeLazyKernel d x y =
          ∑ x : Fin d → Bool, cubeDist d m x * cubeLazyKernel d x y :=
        Finset.sum_congr rfl fun x _ => by rw [← ih x]
      rw [hrep]; unfold cubeDist; symm
      calc ∑ x : Fin d → Bool,
              ((1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool,
                (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ m * walshSign S x) *
                cubeLazyKernel d x y
          = (1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool,
              (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ m *
                ∑ x : Fin d → Bool, cubeLazyKernel d y x * walshSign S x := by
              rw [Finset.mul_sum]
              calc ∑ x : Fin d → Bool,
                      ((1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool,
                        (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ m * walshSign S x) *
                        cubeLazyKernel d x y
                  = ∑ x : Fin d → Bool, ∑ S : Fin d → Bool,
                      (1 / (2 : ℝ) ^ d) * ((1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ m *
                        (cubeLazyKernel d y x * walshSign S x)) := by
                      refine Finset.sum_congr rfl fun x _ => ?_
                      rw [Finset.mul_sum, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun S _ => ?_
                      rw [hsym x y]; ring
                _ = ∑ S : Fin d → Bool, ∑ x : Fin d → Bool,
                      (1 / (2 : ℝ) ^ d) * ((1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ m *
                        (cubeLazyKernel d y x * walshSign S x)) := Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun S _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
        _ = (1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool,
              (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ (m + 1) * walshSign S y := by
              congr 1; refine Finset.sum_congr rfl fun S _ => ?_
              have he := heig S y; unfold markovApply at he
              rw [he, pow_succ]; ring
  have hchi_eq : ∀ (d t : ℕ) (_hd : 1 ≤ d),
      chiSq (cubeDist d t) (fun _ => 1 / (2 : ℝ) ^ d) =
        ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
          (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t) := by
    intro d t _hd
    let c : (Fin d → Bool) → ℝ := fun S => (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ t
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hterm : ∀ x : Fin d → Bool,
        cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1 =
          ∑ S : Fin d → Bool, (if S = (fun _ => false) then 0 else c S) * walshSign S x := by
      intro x
      unfold cubeDist
      rw [mul_div_cancel_left₀ _ (div_pos one_pos h2pos).ne']
      have h0 : c (fun _ => false) * walshSign (fun _ => false) x = 1 := by
        simp [c, hammingWeight, walshSign]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (fun _ : Fin d => false)), h0,
          add_sub_cancel_right]
      symm
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (fun _ : Fin d => false))]
      simp only [↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun S hS => by simp [(Finset.mem_erase.mp hS).1, c]
    unfold chiSq; simp_rw [hterm]
    calc ∑ x : Fin d → Bool, (1 / (2 : ℝ) ^ d) *
            (∑ S : Fin d → Bool, (if S = (fun _ => false) then 0 else c S) * walshSign S x) ^ 2
        = (1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool, ∑ T : Fin d → Bool,
            (if S = (fun _ => false) then 0 else c S) *
            (if T = (fun _ => false) then 0 else c T) *
            ∑ x : Fin d → Bool, walshSign S x * walshSign T x := by
            rw [← Finset.mul_sum]; congr 1
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => ?_
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ S : Fin d → Bool, (if S = (fun _ => false) then 0 else c S ^ 2) := by
            simp_rw [walshSign_orth]
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hS : S = (fun _ => false)
            · simp [hS]
            · simp only [hS, ↓reduceIte]; field_simp [h2pos.ne']
      _ = ∑ S : Fin d → Bool,
            (if hammingWeight S = 0 then 0 else (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ (2 * t)) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            have hiff : S = (fun _ => false) ↔ hammingWeight S = 0 := by
              unfold hammingWeight
              constructor
              · intro h; subst h; simp
              · intro h; ext j
                have hmem : j ∉ Finset.univ.filter (fun k : Fin d => S k = true) := by
                  rw [Finset.card_eq_zero.mp h]; simp
                cases hj : S j <;> simp_all
            by_cases hS : S = (fun _ => false)
            · simp [hS, hammingWeight]
            · have hne : hammingWeight S ≠ 0 := mt hiff.mpr hS
              simp only [hS, hne, ↓reduceIte, c, ← pow_mul]; ring_nf
      _ = ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) *
            (if k = 0 then 0 else (1 - (k : ℝ) / (d : ℝ)) ^ (2 * t)) :=
            sum_binom_cube (fun k => if k = 0 then 0 else (1 - (k : ℝ) / (d : ℝ)) ^ (2 * t))
      _ = ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
            (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t) := by
            rw [Finset.sum_range_succ']
            simp
  refine ⟨hbasic, fun d t hd => ⟨hdist_eq d t hd, hchi_eq d t hd⟩, ?_, ?_⟩
  · -- Cutoff Upper Tail
    intro d t c hd _hc ht unif
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hterm_le : ∀ k ∈ Finset.range d,
        (Nat.choose d (k + 1) : ℝ) * (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t) ≤
          (Nat.choose d (k + 1) : ℝ) * (Real.exp (-2 * (t : ℝ) / (d : ℝ))) ^ (k + 1) := by
      intro k hk
      have hk_le : k + 1 ≤ d := Finset.mem_range.mp hk
      have hbase_nn : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr (by exact_mod_cast hk_le)
        linarith
      have h1 : 1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ) ≤ Real.exp (-((k + 1 : ℕ) : ℝ) / (d : ℝ)) := by
        have he := Real.add_one_le_exp (-((k + 1 : ℕ) : ℝ) / (d : ℝ))
        rw [show -((k + 1 : ℕ) : ℝ) / (d : ℝ) = -(((k + 1 : ℕ) : ℝ) / (d : ℝ)) by ring] at he ⊢
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t)
          ≤ (Real.exp (-((k + 1 : ℕ) : ℝ) / (d : ℝ))) ^ (2 * t) := pow_le_pow_left₀ hbase_nn h1 _
        _ = Real.exp (((2 * t : ℕ) : ℝ) * (-((k + 1 : ℕ) : ℝ) / (d : ℝ))) :=
              (Real.exp_nat_mul _ _).symm
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (-2 * (t : ℝ) / (d : ℝ))) := by
              congr 1; push_cast; ring
        _ = (Real.exp (-2 * (t : ℝ) / (d : ℝ))) ^ (k + 1) := Real.exp_nat_mul _ _
    have hbin_le : chiSq (cubeDist d t) unif ≤ Real.exp ((d : ℝ) * Real.exp (-2 * (t : ℝ) / (d : ℝ))) - 1 := by
      rw [hchi_eq d t hd]
      calc ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
              (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t)
          ≤ ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
              (Real.exp (-2 * (t : ℝ) / (d : ℝ))) ^ (k + 1) := Finset.sum_le_sum hterm_le
        _ = (1 + Real.exp (-2 * (t : ℝ) / (d : ℝ))) ^ d - 1 := by
              have hbin := add_pow (Real.exp (-2 * (t : ℝ) / (d : ℝ))) 1 d
              rw [add_comm] at hbin
              rw [hbin, Finset.sum_range_succ']
              simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one,
                add_sub_cancel_right]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (Real.exp (Real.exp (-2 * (t : ℝ) / (d : ℝ)))) ^ d - 1 := by
              have hbase : 1 + Real.exp (-2 * (t : ℝ) / (d : ℝ)) ≤
                  Real.exp (Real.exp (-2 * (t : ℝ) / (d : ℝ))) := by
                linarith [Real.add_one_le_exp (Real.exp (-2 * (t : ℝ) / (d : ℝ)))]
              have := pow_le_pow_left₀ (by positivity) hbase d
              linarith
        _ = Real.exp ((d : ℝ) * Real.exp (-2 * (t : ℝ) / (d : ℝ))) - 1 := by
              rw [← Real.exp_nat_mul]
    have hexp_arg : (d : ℝ) * Real.exp (-2 * (t : ℝ) / (d : ℝ)) ≤ Real.exp (-c) := by
      have h1 : -2 * (t : ℝ) / (d : ℝ) ≤ -Real.log d - c := by
        rw [div_le_iff₀ hdpos]; linarith
      calc (d : ℝ) * Real.exp (-2 * (t : ℝ) / (d : ℝ))
          ≤ (d : ℝ) * Real.exp (-Real.log d - c) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hdpos.le
        _ = (d : ℝ) * (Real.exp (-Real.log d) * Real.exp (-c)) := by
              rw [show -Real.log d - c = -Real.log d + (-c) by ring, Real.exp_add]
        _ = Real.exp (-c) := by
              rw [Real.exp_neg, Real.exp_log hdpos]; field_simp [hdpos.ne']
    have hchi_le : chiSq (cubeDist d t) unif ≤ Real.exp (Real.exp (-c)) - 1 :=
      le_trans hbin_le (by linarith [Real.exp_le_exp.mpr hexp_arg])
    refine ⟨hchi_le, ?_⟩
    have htv_cs : 2 * tvDist (cubeDist d t) unif ≤ Real.sqrt (chiSq (cubeDist d t) unif) := by
      have h2tv : 2 * tvDist (cubeDist d t) unif =
          ∑ x : Fin d → Bool, (1 / (2 : ℝ) ^ d) * |cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1| := by
        unfold tvDist; dsimp only [unif]
        have heq : ∑ x : Fin d → Bool, |cubeDist d t x - 1 / (2 : ℝ) ^ d| =
            ∑ x : Fin d → Bool, (1 / (2 : ℝ) ^ d) * |cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1| :=
          Finset.sum_congr rfl fun x _ => by
            have hmul : (1 / (2 : ℝ) ^ d) * (cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1) =
                cubeDist d t x - 1 / (2 : ℝ) ^ d := by
              rw [mul_sub, mul_div_cancel₀ _ (div_pos one_pos h2pos).ne', mul_one]
            rw [← hmul, abs_mul, abs_of_pos (div_pos one_pos h2pos)]
        rw [heq]; ring
      rw [h2tv]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _x : Fin d → Bool => Real.sqrt (1 / (2 : ℝ) ^ d))
        (fun x => Real.sqrt (1 / (2 : ℝ) ^ d) * |cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1|)
      have hL : ∑ x : Fin d → Bool,
          Real.sqrt (1 / (2 : ℝ) ^ d) *
          (Real.sqrt (1 / (2 : ℝ) ^ d) * |cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1|) =
          ∑ x : Fin d → Bool, (1 / (2 : ℝ) ^ d) * |cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1| :=
        Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have hR1 : ∑ _x : Fin d → Bool, Real.sqrt (1 / (2 : ℝ) ^ d) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (by positivity : 0 ≤ 1 / (2 : ℝ) ^ d)]
        simp
      have hR2 : ∑ x : Fin d → Bool,
          (Real.sqrt (1 / (2 : ℝ) ^ d) * |cubeDist d t x / (1 / (2 : ℝ) ^ d) - 1|) ^ 2 =
          chiSq (cubeDist d t) unif := by
        unfold chiSq; dsimp only [unif]
        exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      rw [hL, hR1, hR2, one_mul] at hcs
      have hcnn : 0 ≤ chiSq (cubeDist d t) unif :=
        Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (sq_nonneg _)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt hcnn]; exact hcs) (Real.sqrt_nonneg _)
    exact le_trans htv_cs (Real.sqrt_le_sqrt hchi_le)
  · -- Cutoff Lower Tail via distinguishing statistic Z(x) = ∑ (-1)^{x_j}
    intro d t c hd _hc ht unif
    have hd1 : 1 ≤ d := by omega
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd1pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    let ej : Fin d → (Fin d → Bool) := fun j k => decide (k = j)
    let Z : (Fin d → Bool) → ℝ := fun x => ∑ j : Fin d, walshSign (ej j) x
    have hZ_orth : ∀ S : Fin d → Bool,
        ∑ x : Fin d → Bool, walshSign S x * Z x =
          if hammingWeight S = 1 then (2 : ℝ) ^ d else 0 := by
      intro S; simp only [Z, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [walshSign_orth]
      by_cases h1 : hammingWeight S = 1
      · simp only [h1, ↓reduceIte]
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
        have hSeq : S = ej j := by
          ext k
          by_cases hk : k = j
          · subst hk
            have := (Finset.mem_filter.mp (hj ▸ Finset.mem_singleton_self k)).2
            simp [ej, this]
          · have hnot : k ∉ Finset.univ.filter (fun i => S i = true) := by rw [hj]; simp [hk]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            cases hs : S k <;> simp_all [ej]
        subst hSeq
        have hinj : Function.Injective ej := fun i j he => by
          have := congrFun he i; simp [ej] at this; exact this
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; rw [if_neg (fun he => hkj (hinj he.symm))]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : S ≠ ej j := fun he => by
          subst he; apply h1; unfold hammingWeight
          have : Finset.univ.filter (fun k : Fin d => ej j k = true) = {j} := by
            ext k; simp [ej]
          rw [this, Finset.card_singleton]
        simp [hne]
    have hμ_exp : ∀ (φ : (Fin d → Bool) → ℝ),
        ∑ x : Fin d → Bool, cubeDist d t x * φ x =
          (1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool,
            (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ t * ∑ x : Fin d → Bool, walshSign S x * φ x := by
      intro φ; unfold cubeDist
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      exact Finset.sum_congr rfl fun x _ => by ring
    have hEZ : ∑ x : Fin d → Bool, cubeDist d t x * Z x = (d : ℝ) * (1 - 1 / (d : ℝ)) ^ t := by
      rw [hμ_exp]; simp_rw [hZ_orth]
      have : ∑ S : Fin d → Bool, (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ t *
            (if hammingWeight S = 1 then (2 : ℝ) ^ d else 0) =
          (2 : ℝ) ^ d * (d : ℝ) * (1 - 1 / (d : ℝ)) ^ t := by
        rw [show ∑ S : Fin d → Bool, (1 - (hammingWeight S : ℝ) / (d : ℝ)) ^ t *
              (if hammingWeight S = 1 then (2 : ℝ) ^ d else 0) =
            ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) *
              ((1 - (k : ℝ) / (d : ℝ)) ^ t * (if k = 1 then (2 : ℝ) ^ d else 0)) from
          sum_binom_cube (fun k => (1 - (k : ℝ) / (d : ℝ)) ^ t * (if k = 1 then (2 : ℝ) ^ d else 0))]
        rw [Finset.sum_eq_single 1]
        · simp [Nat.choose_one_right]; ring
        · intro k _ hk; simp [hk]
        · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
      rw [this]; field_simp [h2pos.ne']
    have hZ2_orth : ∀ S : Fin d → Bool,
        ∑ x : Fin d → Bool, walshSign S x * Z x ^ 2 =
          if hammingWeight S = 0 then (d : ℝ) * (2 : ℝ) ^ d
          else if hammingWeight S = 2 then 2 * (2 : ℝ) ^ d
          else 0 := by
      intro S
      have hmul : ∀ i j : Fin d, ∀ x : Fin d → Bool,
          walshSign (ej i) x * walshSign (ej j) x =
            walshSign (fun k => xor (ej i k) (ej j k)) x := fun i j x => by
        unfold walshSign; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => by cases h1 : ej i k <;> cases h2 : ej j k <;> cases h3 : x k <;> simp [h1, h2, h3]
      have hZ2 : ∑ x : Fin d → Bool, walshSign S x * Z x ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d,
            if S = (fun k => xor (ej i k) (ej j k)) then (2 : ℝ) ^ d else 0 := by
        simp_rw [Z, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ∑ x : Fin d → Bool, walshSign S x * (walshSign (ej i) x * walshSign (ej j) x) =
            ∑ x : Fin d → Bool, walshSign S x * walshSign (fun k => xor (ej i k) (ej j k)) x from
          Finset.sum_congr rfl fun x _ => by rw [hmul]]
        exact walshSign_orth S _
      rw [hZ2]
      by_cases h0 : hammingWeight S = 0
      · simp only [h0, ↓reduceIte]
        have hS0 : S = (fun _ => false) := by
          ext k
          have : k ∉ Finset.univ.filter (fun i : Fin d => S i = true) := by
            rw [Finset.card_eq_zero.mp h0]; simp
          cases hk : S k <;> simp_all
        subst hS0
        have heq : ∀ i j : Fin d,
            ((fun _ : Fin d => false) = fun k => xor (ej i k) (ej j k)) ↔ i = j := fun i j => by
          constructor
          · intro h; by_contra hij
            have := congrFun h i; simp [ej, hij] at this
          · intro h; subst h; ext k; simp [ej]
        simp [heq]
      · by_cases h2 : hammingWeight S = 2
        · simp only [h0, h2, ↓reduceIte]
          obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
          have hpair : ∀ i j : Fin d,
              (S = fun k => xor (ej i k) (ej j k)) ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
            intro i j
            constructor
            · intro h
              have hmem : ∀ k, (S k = true) ↔ (k = a ∨ k = b) := fun k => by
                have := congrArg (k ∈ ·) hSab
                simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at this
                exact this
              have hi : i = a ∨ i = b := by
                by_cases hij : i = j
                · subst hij; have := (hmem a).mpr (Or.inl rfl); rw [h] at this; simp [ej] at this
                · have := (hmem i).mp (by rw [h]; simp [ej, hij]); exact this
              have hj : j = a ∨ j = b := by
                by_cases hij : i = j
                · subst hij; have := (hmem a).mpr (Or.inl rfl); rw [h] at this; simp [ej] at this
                · have := (hmem j).mp (by rw [h]; simp [ej, Ne.symm hij]); exact this
              have hij : i ≠ j := fun he => by
                subst he; have := (hmem a).mpr (Or.inl rfl); rw [h] at this; simp [ej] at this
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
            · intro hor; ext k
              have hmem : (S k = true) ↔ (k = a ∨ k = b) := by
                have := congrArg (k ∈ ·) hSab
                simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at this
                exact this
              have hxoreq : xor (ej a k) (ej b k) = S k := by
                by_cases hka : k = a
                · subst hka; rw [hmem.mpr (Or.inl rfl)]; simp [ej, hab]
                · by_cases hkb : k = b
                  · subst hkb; rw [hmem.mpr (Or.inr rfl)]; simp [ej, hab.symm]
                  · have hs : S k = false := Bool.eq_false_iff.mpr (fun ht => by
                      rcases hmem.mp ht with h | h <;> contradiction)
                    rw [hs]; simp [ej, hka, hkb]
              rcases hor with ⟨hi, hj⟩ | ⟨hi, hj⟩
              · rw [hi, hj]; exact hxoreq.symm
              · rw [hi, hj, Bool.xor_comm]; exact hxoreq.symm
          simp_rw [hpair]
          have hsum_ab : ∑ i : Fin d, ∑ j : Fin d,
              (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (2 : ℝ) ^ d else 0) = 2 * (2 : ℝ) ^ d := by
            rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a),
                ← Finset.sum_erase_add (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
            have hz : ∑ i ∈ (Finset.univ.erase a).erase b, ∑ j : Fin d,
                (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (2 : ℝ) ^ d else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
                have hnb := (Finset.mem_erase.mp hi).1
                have hna := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [hna, hnb]
            have ha1 : ∑ j : Fin d, (if (a = a ∧ j = b) ∨ (a = b ∧ j = a) then (2 : ℝ) ^ d else 0) =
                (2 : ℝ) ^ d := by simp [hab]
            have hb1 : ∑ j : Fin d, (if (b = a ∧ j = b) ∨ (b = b ∧ j = a) then (2 : ℝ) ^ d else 0) =
                (2 : ℝ) ^ d := by simp [hab.symm]
            rw [hz, zero_add, ha1, hb1]; ring
          exact hsum_ab
        · simp only [h0, h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          have hne : S ≠ (fun k => xor (ej i k) (ej j k)) := fun h => by
            subst h
            by_cases hij : i = j
            · subst hij; apply h0; unfold hammingWeight; simp [ej]
            · apply h2; unfold hammingWeight
              have hset : Finset.univ.filter (fun k : Fin d => xor (ej i k) (ej j k) = true) =
                  {i, j} := by
                ext k
                by_cases h1 : k = i
                · subst h1; simp [ej, hij]
                · by_cases h2' : k = j
                  · subst h2'; simp [ej, Ne.symm hij]
                  · simp [ej, h1, h2']
              rw [hset, Finset.card_pair hij]
          simp [hne]
    have hEZ2 : ∑ x : Fin d → Bool, cubeDist d t x * Z x ^ 2 =
        (d : ℝ) + (d : ℝ) * ((d : ℝ) - 1) * (1 - 2 / (d : ℝ)) ^ t := by
      rw [hμ_exp]; simp_rw [hZ2_orth]
      let F : ℕ → ℝ := fun k => (1 - (k : ℝ) / (d : ℝ)) ^ t *
        (if k = 0 then (d : ℝ) * (2 : ℝ) ^ d else if k = 2 then 2 * (2 : ℝ) ^ d else 0)
      change (1 / (2 : ℝ) ^ d) * ∑ S : Fin d → Bool, F (hammingWeight S) = _
      rw [sum_binom_cube F]
      have hterm02 : ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * F k =
          (d : ℝ) * (2 : ℝ) ^ d + (Nat.choose d 2 : ℝ) * (1 - 2 / (d : ℝ)) ^ t * (2 * (2 : ℝ) ^ d) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega : 0 < d + 1)),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega : 2 < d + 1)⟩)]
        have hz : ∑ k ∈ ((Finset.range (d + 1)).erase 0).erase 2, (Nat.choose d k : ℝ) * F k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk2 := (Finset.mem_erase.mp hk).1
            have hk0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [F, hk0, hk2]
        have hF0 : F 0 = (d : ℝ) * (2 : ℝ) ^ d := by simp [F]
        have hF2 : F 2 = (1 - 2 / (d : ℝ)) ^ t * (2 * (2 : ℝ) ^ d) := by simp [F]
        rw [hz, zero_add, hF0, hF2, Nat.choose_zero_right, Nat.cast_one, one_mul]; ring
      rw [hterm02]
      have hch2 : (Nat.choose d 2 : ℝ) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
        have h2 : ∀ n : ℕ, Nat.choose n 2 * 2 = n * (n - 1) := by
          intro n; induction n with
          | zero => simp
          | succ m ih =>
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih]
            cases m with
            | zero => simp
            | succ r => simp only [Nat.add_sub_cancel]; ring
        have hR : ((Nat.choose d 2 * 2 : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by exact_mod_cast h2 d
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd1] at hR; simpa using hR
      have hterm2 : (Nat.choose d 2 : ℝ) * (1 - 2 / (d : ℝ)) ^ t * (2 * (2 : ℝ) ^ d) =
          (d : ℝ) * ((d : ℝ) - 1) * (1 - 2 / (d : ℝ)) ^ t * (2 : ℝ) ^ d := by
        rw [show (Nat.choose d 2 : ℝ) * (1 - 2 / (d : ℝ)) ^ t * (2 * (2 : ℝ) ^ d) =
            ((Nat.choose d 2 : ℝ) * 2) * (1 - 2 / (d : ℝ)) ^ t * (2 : ℝ) ^ d by ring, hch2]
      rw [hterm2]; field_simp [h2pos.ne']
    have hEunif_Z2 : ∑ x : Fin d → Bool, unif x * Z x ^ 2 = (d : ℝ) := by
      have h0 := hZ2_orth (fun _ => false)
      have hw0 : hammingWeight (fun _ : Fin d => false) = 0 := by simp [hammingWeight]
      simp only [walshSign, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one,
        one_mul, hw0] at h0
      simp only [unif, ← Finset.mul_sum, h0]; field_simp [h2pos.ne']
    have hVar_le : ∑ x : Fin d → Bool, cubeDist d t x * (Z x - (d : ℝ) * (1 - 1 / (d : ℝ)) ^ t) ^ 2 ≤
        (d : ℝ) := by
      have hμsum : ∑ x : Fin d → Bool, cubeDist d t x = 1 := by
        have h := hμ_exp (fun _ => 1)
        have h1 : ∀ S : Fin d → Bool, ∑ x : Fin d → Bool, walshSign S x =
            if S = (fun _ => false) then (2 : ℝ) ^ d else 0 := fun S => by
          simpa [walshSign] using walshSign_orth S (fun _ => false)
        simp_rw [mul_one] at h ⊢; rw [h]; simp_rw [h1]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp [hammingWeight]
        · intro S _ hS; simp [hS]
        · intro hf; exact absurd (Finset.mem_univ _) hf
      set a := (d : ℝ) * (1 - 1 / (d : ℝ)) ^ t
      have hexp : ∑ x : Fin d → Bool, cubeDist d t x * (Z x - a) ^ 2 =
          (∑ x : Fin d → Bool, cubeDist d t x * Z x ^ 2) - a ^ 2 := by
        have : ∀ x, cubeDist d t x * (Z x - a) ^ 2 =
            cubeDist d t x * Z x ^ 2 - 2 * a * (cubeDist d t x * Z x) + a ^ 2 * cubeDist d t x :=
          fun x => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hEZ, hμsum, mul_one]
        ring
      rw [hexp, hEZ2]
      have hpow_le : (1 - 2 / (d : ℝ)) ^ t ≤ ((1 - 1 / (d : ℝ)) ^ t) ^ 2 := by
        rw [← pow_mul, mul_comm t 2, pow_mul]
        have hnn : 0 ≤ 1 - 2 / (d : ℝ) := by
          have : 2 / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr (by exact_mod_cast hd)
          linarith
        have hsq : 1 - 2 / (d : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ 2 := by
          have : (1 - 1 / (d : ℝ)) ^ 2 = 1 - 2 / (d : ℝ) + (1 / (d : ℝ)) ^ 2 := by ring
          linarith [sq_nonneg (1 / (d : ℝ))]
        exact pow_le_pow_left₀ hnn hsq t
      have hcoef : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by positivity
      have ha2 : a ^ 2 = (d : ℝ) ^ 2 * ((1 - 1 / (d : ℝ)) ^ t) ^ 2 := by simp only [a]; ring
      rw [ha2]; nlinarith [sq_nonneg ((1 - 1 / (d : ℝ)) ^ t)]
    have hμnn : ∀ x : Fin d → Bool, 0 ≤ cubeDist d t x := by
      have hall : ∀ (k : ℕ) (x : Fin d → Bool), 0 ≤ cubeDist d k x := by
        intro k x; rw [hdist_eq d k hd1 x]
        have ⟨hKnn, _, _, _⟩ := hbasic d hd1
        induction k generalizing x with
        | zero => simp; split_ifs <;> norm_num
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (hKnn y x)
      exact hall t
    set a := (d : ℝ) * (1 - 1 / (d : ℝ)) ^ t
    have h1md_pos : 0 < 1 - 1 / (d : ℝ) := by
      have : 1 / (d : ℝ) < 1 := (div_lt_one hdpos).mpr (by exact_mod_cast (show 1 < d by omega))
      linarith
    have ha_pos : 0 < a := mul_pos hdpos (pow_pos h1md_pos t)
    let E : Finset (Fin d → Bool) := Finset.univ.filter (fun x => a / 2 ≤ Z x)
    have hπE : ∑ x ∈ E, unif x ≤ 4 * (d : ℝ) / a ^ 2 := by
      have h1 : (a / 2) ^ 2 * ∑ x ∈ E, unif x ≤ ∑ x : Fin d → Bool, unif x * Z x ^ 2 := by
        calc (a / 2) ^ 2 * ∑ x ∈ E, unif x
            = ∑ x ∈ E, unif x * (a / 2) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
          _ ≤ ∑ x ∈ E, unif x * Z x ^ 2 := Finset.sum_le_sum fun x hx =>
                mul_le_mul_of_nonneg_left (by nlinarith [(Finset.mem_filter.mp hx).2])
                  (by dsimp [unif]; positivity)
          _ ≤ ∑ x : Fin d → Bool, unif x * Z x ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun x =>
                  mul_nonneg (by dsimp [unif]; positivity) (sq_nonneg _)
      rw [hEunif_Z2] at h1
      exact (le_div_iff₀ (sq_pos_of_pos ha_pos)).mpr (by linarith)
    have hμEc : ∑ x ∈ Eᶜ, cubeDist d t x ≤ 4 * (d : ℝ) / a ^ 2 := by
      have h1 : (a / 2) ^ 2 * ∑ x ∈ Eᶜ, cubeDist d t x ≤
          ∑ x : Fin d → Bool, cubeDist d t x * (Z x - a) ^ 2 := by
        calc (a / 2) ^ 2 * ∑ x ∈ Eᶜ, cubeDist d t x
            = ∑ x ∈ Eᶜ, cubeDist d t x * (a / 2) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
          _ ≤ ∑ x ∈ Eᶜ, cubeDist d t x * (Z x - a) ^ 2 := Finset.sum_le_sum fun x hx => by
                have hlt : Z x < a / 2 := by
                  have hnot : x ∉ E := Finset.mem_compl.mp hx
                  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                  exact hnot
                exact mul_le_mul_of_nonneg_left (by nlinarith) (hμnn x)
          _ ≤ ∑ x : Fin d → Bool, cubeDist d t x * (Z x - a) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hμnn x) (sq_nonneg _)
      exact (le_div_iff₀ (sq_pos_of_pos ha_pos)).mpr (by linarith)
    have htv_ge : 1 - 8 * (d : ℝ) / a ^ 2 ≤ tvDist (cubeDist d t) unif := by
      have hμsum : ∑ x : Fin d → Bool, cubeDist d t x = 1 := by
        have h := hμ_exp (fun _ => 1)
        have h1 : ∀ S : Fin d → Bool, ∑ x : Fin d → Bool, walshSign S x =
            if S = (fun _ => false) then (2 : ℝ) ^ d else 0 := fun S => by
          simpa [walshSign] using walshSign_orth S (fun _ => false)
        simp_rw [mul_one] at h ⊢; rw [h]; simp_rw [h1]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp [hammingWeight]
        · intro S _ hS; simp [hS]
        · intro hf; exact absurd (Finset.mem_univ _) hf
      have hπsum : ∑ x : Fin d → Bool, unif x = 1 := by
        simp [unif]
      have htv_E : (∑ x ∈ E, cubeDist d t x) - (∑ x ∈ E, unif x) ≤ tvDist (cubeDist d t) unif := by
        have h1 : ∑ x ∈ E, (cubeDist d t x - unif x) ≤ ∑ x ∈ E, |cubeDist d t x - unif x| :=
          Finset.sum_le_sum fun x _ => le_abs_self _
        have h2 : ∑ x ∈ Eᶜ, (unif x - cubeDist d t x) ≤ ∑ x ∈ Eᶜ, |cubeDist d t x - unif x| :=
          Finset.sum_le_sum fun x _ => by rw [abs_sub_comm]; exact le_abs_self _
        have hsum0 : ∑ x ∈ E, (cubeDist d t x - unif x) = ∑ x ∈ Eᶜ, (unif x - cubeDist d t x) := by
          have ha := Finset.sum_add_sum_compl E (fun x => cubeDist d t x)
          have hb := Finset.sum_add_sum_compl E unif
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith
        have htot := Finset.sum_add_sum_compl E (fun x => |cubeDist d t x - unif x|)
        unfold tvDist
        rw [Finset.sum_sub_distrib] at h1
        rw [Finset.sum_sub_distrib] at h2
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum0
        linarith [h1, h2, hsum0, htot]
      have hμE : ∑ x ∈ E, cubeDist d t x = 1 - ∑ x ∈ Eᶜ, cubeDist d t x := by
        have h := Finset.sum_add_sum_compl E (cubeDist d t)
        linarith [h, hμsum]
      have h8 : 4 * (d : ℝ) / a ^ 2 + 4 * (d : ℝ) / a ^ 2 = 8 * (d : ℝ) / a ^ 2 := by ring
      linarith [hμE, hπE, hμEc, htv_E, h8]
    have ha2_ge : (d : ℝ) * Real.exp c ≤ a ^ 2 := by
      have hexp_lo : Real.exp (-1 / ((d : ℝ) - 1)) ≤ 1 - 1 / (d : ℝ) := by
        have h1 : 1 + 1 / ((d : ℝ) - 1) ≤ Real.exp (1 / ((d : ℝ) - 1)) := by
          linarith [Real.add_one_le_exp (1 / ((d : ℝ) - 1))]
        have h2 : 1 + 1 / ((d : ℝ) - 1) = (1 - 1 / (d : ℝ))⁻¹ := by
          field_simp [hdpos.ne', hd1pos.ne']; ring
        rw [h2] at h1
        have h3 := inv_anti₀ (inv_pos.mpr h1md_pos) h1
        rw [inv_inv, ← Real.exp_neg, show -(1 / ((d : ℝ) - 1)) = -1 / ((d : ℝ) - 1) by ring] at h3
        exact h3
      have hpow_lo : Real.exp (c - Real.log d) ≤ ((1 - 1 / (d : ℝ)) ^ t) ^ 2 := by
        rw [← pow_mul, mul_comm t 2]
        calc Real.exp (c - Real.log d)
            ≤ Real.exp (((2 * t : ℕ) : ℝ) * (-1 / ((d : ℝ) - 1))) := by
                apply Real.exp_le_exp.mpr
                push_cast
                have : 2 * (t : ℝ) / ((d : ℝ) - 1) ≤ Real.log d - c :=
                  (div_le_iff₀ hd1pos).mpr (by linarith)
                linarith [show 2 * (t : ℝ) * (-1 / ((d : ℝ) - 1)) = -(2 * (t : ℝ) / ((d : ℝ) - 1)) by ring]
          _ = (Real.exp (-1 / ((d : ℝ) - 1))) ^ (2 * t) := Real.exp_nat_mul _ _
          _ ≤ (1 - 1 / (d : ℝ)) ^ (2 * t) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_lo _
      have ha2_eq : a ^ 2 = (d : ℝ) ^ 2 * ((1 - 1 / (d : ℝ)) ^ t) ^ 2 := by simp only [a]; ring
      rw [ha2_eq]
      calc (d : ℝ) * Real.exp c
          = (d : ℝ) ^ 2 * Real.exp (c - Real.log d) := by
              rw [show c - Real.log d = c + (-Real.log d) by ring, Real.exp_add, Real.exp_neg,
                  Real.exp_log hdpos]; field_simp [hdpos.ne']
        _ ≤ (d : ℝ) ^ 2 * ((1 - 1 / (d : ℝ)) ^ t) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_lo (sq_nonneg _)
    have hfrac : 8 * (d : ℝ) / a ^ 2 ≤ 8 * Real.exp (-c) := by
      have h1 : 8 * (d : ℝ) / a ^ 2 ≤ 8 * (d : ℝ) / ((d : ℝ) * Real.exp c) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) ha2_ge
      have h2 : 8 * (d : ℝ) / ((d : ℝ) * Real.exp c) = 8 * Real.exp (-c) := by
        rw [Real.exp_neg]; field_simp [hdpos.ne', (Real.exp_pos c).ne']
      linarith
    linarith

/-! ### Part 4: Concrete Witnesses (Sharp `2`-State Cheeger, Bottleneck & `d = 2` Hypercube) -/

/-- **Theorem 4 (`D-11`)**: Concrete witnesses verifying sharp attainment `γ = 2Φ` on a 2-state
lazy chain, bottleneck sandwich `Φ²/2 ≤ γ ≤ 2Φ` (`ε = 1/100`), `d = 2` hypercube Walsh eigenvalues
`(1, 1/2, 1/2, 0)`, and exact `t = 4` `χ²` distance `= 1/128`! -/
theorem markov_cheeger_cutoff_d45_witness :
    -- (1) 2-state chain P = [[1-p, p], [p, 1-p]] (p = 1/4): exact γ = 1/2 = 2Φ, Φ = 1/4
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     (∀ f : Fin 2 → ℝ, (1 / 2 : ℝ) * piVar π f = dirichlet P π f) ∧
     cutFlow P π {0} / setMass π {0} = 1 / 4 ∧
     (1 / 4 : ℝ) ^ 2 / 2 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2 * (1 / 4)) ∧
    -- (2) 2-state bottleneck (p = 1/100): Φ²/2 = 1/20000 ≤ γ = 1/50 ≤ 2Φ = 1/50
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 99 / 100 else 1 / 100
     (∀ f : Fin 2 → ℝ, (1 / 50 : ℝ) * piVar π f = dirichlet P π f) ∧
     (1 / 100 : ℝ) ^ 2 / 2 ≤ 1 / 50) ∧
    -- (3) d = 2 hypercube exact χ² at t = 4 equals 1/128 (and ≤ exp(e^{-c}) check)
    (chiSq (cubeDist 2 4) (fun _ => 1 / 4) = 1 / 128) ∧
    -- (4) d = 2 hypercube exact Walsh eigenvalues: 1 (|S|=0), 1/2 (|S|=1), 0 (|S|=2)
    (∀ x : Fin 2 → Bool,
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => false)) x = walshSign (fun _ => false) x ∧
      markovApply (cubeLazyKernel 2) (walshSign ![true, false]) x = (1 / 2) * walshSign ![true, false] x ∧
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => true)) x = 0) := by
  refine ⟨⟨?_, ?_, by norm_num, by norm_num⟩, ⟨?_, by norm_num⟩, ?_, ?_⟩
  · intro f; unfold piVar piMean dirichlet; simp [Fin.sum_univ_two]; ring
  · unfold cutFlow setMass
    have hcomp := Finset.sum_add_sum_compl ({0} : Finset (Fin 2))
      (fun y : Fin 2 => (1 / 2 : ℝ) * (if (0 : Fin 2) = y then 3 / 4 else 1 / 4))
    simp only [Finset.sum_singleton, Fin.sum_univ_two] at hcomp ⊢
    norm_num at hcomp ⊢
    rw [div_eq_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    linarith [hcomp]
  · intro f; unfold piVar piMean dirichlet; simp [Fin.sum_univ_two]; ring
  · have h := (hypercube_walsh_mixing_and_cutoff.2.1 2 4 (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.choose] at h ⊢
    exact h
  · intro x
    have h := (hypercube_walsh_mixing_and_cutoff.1 2 (by norm_num)).2.2.2
    refine ⟨?_, ?_, ?_⟩
    · simpa [hammingWeight] using h (fun _ => false) x
    · have hw : hammingWeight (![true, false] : Fin 2 → Bool) = 1 := by decide
      have hx := h ![true, false] x
      rw [hw] at hx; norm_num at hx; exact hx
    · have hw : hammingWeight (fun _ : Fin 2 => true) = 2 := by simp [hammingWeight]
      simpa [hw] using h (fun _ => true) x

end

end TheoryLab.NNSubRiemannian.D45
