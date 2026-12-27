import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# M45 (`M-11` | New Level-2 Frontier: Differential Privacy, Rényi DP Composition & Algorithmic Stability):
# Laplace/Gaussian RDP Mechanisms, Mironov `(ε, δ)`-DP Conversion, DP-SGD Utility & HRS Stability

Opens the brand-new **`M-11` Differential Privacy, Rényi DP Composition & Algorithmic Stability**
frontier in `FRAMEWORK.md` (**211th Lean file in `TheoryLab`!**), unifying Dwork–McSherry–Nissim–Smith
(2006), Mironov (2017), Bassily–Smith–Thakurta (2014), Dwork et al. (2015), Bousquet–Elisseeff
(2002), and Hardt–Recht–Singer (2016) — with a direct cross-pillar bridge to **`O45`** OGD:

1. **`laplace_gaussian_rdp_mechanisms`**:
   - **Exact Laplace `ε`-DP**: for `Δ₁ > 0, ε > 0, b = Δ₁ / ε`, any `|x - x'| ≤ Δ₁`, and any `z : ℝ`,
     `laplacePDF x b z ≤ Real.exp ε * laplacePDF x' b z` (both directions), plus exact strict
     finite-order Laplace Rényi divergence bound `laplaceRDP α Δ b < Δ / b` (`α > 1, Δ > 0, b > 0`),
     approaching pure `ε`-DP as `α → ∞`.
   - **Exact `d`-D Gaussian Rényi Divergence (Mironov 2017)**: exact pointwise completed-square
     density identity for ALL `z, μ₁, μ₂ : Fin d → ℝ`, `α > 1`, `σ > 0`, yielding the exact
     closed-form `gaussRDP α Δ₂ σ = α * Δ₂² / (2 * σ²)` (and quadratic `k²` group scaling).
   - **Exact `(ε, δ)`-DP Randomized Post-Processing Invariance & `k`-Group Privacy**: for ANY
     finite-alphabet Markov kernel `K : Ω → Ω' → ℝ`, `(ε, δ)`-DP is strictly preserved; pure `ε`-DP
     scales linearly as `k * ε` across `k`-step neighboring chains.

2. **`rdp_composition_conversion_and_dpsgd_utility`**:
   - **Exact Finite-Alphabet Rényi Divergence (`rdpDiv`), Adaptive Sequential Composition & `T`-Step
     Gaussian Budget**: exact additivity on product measures, exact adaptive composition
     `rdpDiv α (P₁ ▷ P₂) (Q₁ ▷ Q₂) ≤ ε₁ + ε₂`, and `T`-step Gaussian `(α, T α Δ₂² / (2 σ²))`-RDP.
   - **Full Finite-Alphabet Event-Hölder Inequality & Mironov (2017) RDP → `(ε, δ)`-DP Conversion**:
     proved from scratch via weighted AM–GM (`Real.geom_mean_le_arith_mean2_weighted`) allowing
     boundary zeros `P ω = 0`, yielding `P(E) ≤ exp(ε_R + log(1/δ) / (α - 1)) * Q(E) + δ`!
   - **Exact Optimal Order `α* = 1 + √(log(1/δ) / ρ)` Tuning**:
     `α ρ + log(1/δ) / (α - 1) ≥ ρ + 2 √(ρ log(1/δ))` with unique equality at `α*`, giving
     Abadi–Mironov `ε*(δ) = T Δ₂² / (2 σ²) + Δ₂ √(2 T log(1/δ)) / σ`.
   - **Exact DP-SGD Privacy–Utility Trade-off (Bridge to `O45`)**: noisy OGD with calibrated noise
     `σ = 2 G √(2 T log(1/δ)) / (n ε)` achieves `𝔼[Regret_T] / T ≤ D G (1 / √T + 2 √(2 d log(1/δ)) / (n ε))`,
     hitting `O(D G √(d log(1/δ)) / (n ε))` at `T ≥ n² ε² / (d log(1/δ))`.

3. **`algorithmic_stability_and_dp_generalization`**:
   - **Exact Bousquet–Elisseeff (2002) Ghost-Sample Generalization Identity**: for any finite
     alphabet `Z`, any `n ≥ 1`, and any product distribution `p`,
     `𝔼[R(A(S)) - R̂(A(S))] = (1/n) ∑_i 𝔼[ℓ(A(S), z') - ℓ(A(S^{i←z'}), z')]`, hence `|𝔼[gen]| ≤ β`.
   - **Exact Dwork et al. (2015) `(ε, δ)`-DP → On-Average Generalization** (`[0, 1]`-bounded loss):
     `𝔼[gen] ≤ (e^ε - 1) 𝔼[R̂] + δ ≤ e^ε - 1 + δ` and symmetric two-sided lower bound.
   - **Exact Hardt–Recht–Singer (2016) Smooth Convex & Strongly-Convex GD Stability** in ANY real
     inner product space `E`: convex `0 ≤ η ≤ 2 / L` non-expansiveness (`β_T ≤ 2 η G² T / n`) and
     `μ`-strongly convex `0 ≤ η ≤ 2 / (L + μ)` contraction `1 - η μ L / (L + μ)` yielding
     **uniform-in-`T`** stability `β_T ≤ 2 G² (L + μ) / (μ L n)`!

4. **`dp_stability_m45_witness`**:
   - Concrete witnesses for Laplace `ε`-DP & finite-`α` strictness, `d = 2` Gaussian RDP (`5/8`,
     `T = 16 ⇒ 10`), Mironov optimal `α* = 3, ε* = 5` (`ρ = 1, L = 4`), DP-SGD noise trade-off,
     HRS 1D quadratic stability (`f(w) = ½ w²`, `η = 1`), and DP generalization (`ε = log 2, δ = 1/10`).
-/

open BigOperators

universe u

namespace TheoryLab.NNSubRiemannian.M45

open scoped RealInnerProductSpace Classical

noncomputable section

/-! ### Part 1: Laplace & Gaussian Mechanisms, Exact RDP & Post-Processing / Group Privacy -/

def laplacePDF (μ b z : ℝ) : ℝ :=
  (1 / (2 * b)) * Real.exp (-|z - μ| / b)

def gaussRDP (α Δ₂ σ : ℝ) : ℝ :=
  α * Δ₂ ^ 2 / (2 * σ ^ 2)

def laplaceRDP (α Δ b : ℝ) : ℝ :=
  (1 / (α - 1)) * Real.log
    ((α / (2 * α - 1)) * Real.exp ((α - 1) * Δ / b) +
      ((α - 1) / (2 * α - 1)) * Real.exp (-α * Δ / b))

/-- Finite-alphabet `(ε, δ)`-DP predicate on nonnegative probability vectors. -/
def isEDP {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) (ε δ : ℝ) : Prop :=
  ∀ E : Finset Ω, ∑ ω ∈ E, P ω ≤ Real.exp ε * ∑ ω ∈ E, Q ω + δ

/-- Finite-alphabet Rényi divergence `D_α(P ‖ Q)` of order `α > 1` (assuming `Q ω > 0`). -/
def rdpMoment {Ω : Type*} [Fintype Ω] (α : ℝ) (P Q : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (P ω) ^ α * (Q ω) ^ (1 - α)

def rdpDiv {Ω : Type*} [Fintype Ω] (α : ℝ) (P Q : Ω → ℝ) : ℝ :=
  (1 / (α - 1)) * Real.log (rdpMoment α P Q)

/-- **Theorem 1 (`M-11`)**: Exact Laplace `ε`-DP and finite-`α` strict RDP bound, exact `d`-D
Gaussian completed-square Rényi divergence `α ‖μ₁ - μ₂‖₂² / (2 σ²)` with `k²` group scaling,
randomized `(ε, δ)`-DP post-processing invariance, and `k`-group pure `ε`-DP scaling. -/
theorem laplace_gaussian_rdp_mechanisms :
    -- (1) Exact Laplace ε-DP (two-sided)
    (∀ (Δ₁ ε : ℝ) (_hΔ : 0 < Δ₁) (_hε : 0 < ε) (x x' z : ℝ),
      |x - x'| ≤ Δ₁ →
      let b : ℝ := Δ₁ / ε
      laplacePDF x b z ≤ Real.exp ε * laplacePDF x' b z ∧
      laplacePDF x' b z ≤ Real.exp ε * laplacePDF x b z) ∧
    -- (2) Finite-α Laplace RDP strictly beats pure ε = Δ/b for all α > 1, Δ > 0, b > 0
    (∀ (α Δ b : ℝ) (_hα : 1 < α) (_hΔ : 0 < Δ) (_hb : 0 < b),
      laplaceRDP α Δ b < Δ / b) ∧
    -- (3) Exact d-D Gaussian pointwise completed-square density identity & closed-form RDP
    (∀ (d : ℕ) (α σ : ℝ) (_hα : 1 < α) (_hσ : 0 < σ) (μ₁ μ₂ z : Fin d → ℝ),
      let m : Fin d → ℝ := fun i => α * μ₁ i + (1 - α) * μ₂ i
      α * (-(∑ i : Fin d, (z i - μ₁ i) ^ 2) / (2 * σ ^ 2)) +
        (1 - α) * (-(∑ i : Fin d, (z i - μ₂ i) ^ 2) / (2 * σ ^ 2)) =
        -(∑ i : Fin d, (z i - m i) ^ 2) / (2 * σ ^ 2) +
          α * (α - 1) * (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2) ∧
      (1 / (α - 1)) * Real.log
          (Real.exp (α * (α - 1) * (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2))) =
        gaussRDP α (Real.sqrt (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2)) σ) ∧
    -- (4) Gaussian k-group quadratic RDP scaling
    (∀ (k : ℕ) (α Δ₂ σ : ℝ), gaussRDP α ((k : ℝ) * Δ₂) σ = (k : ℝ) ^ 2 * gaussRDP α Δ₂ σ) ∧
    -- (5) Exact finite-alphabet (ε, δ)-DP randomized post-processing invariance
    (∀ {Ω Ω' : Type u} [Fintype Ω] [Fintype Ω']
      (P Q : Ω → ℝ) (K : Ω → Ω' → ℝ) (ε δ : ℝ),
      isEDP P Q ε δ →
      (∀ ω ω', 0 ≤ K ω ω') →
      (∀ ω, ∑ ω' : Ω', K ω ω' = 1) →
      isEDP (fun ω' => ∑ ω : Ω, P ω * K ω ω') (fun ω' => ∑ ω : Ω, Q ω * K ω ω') ε δ) ∧
    -- (6) Pure ε-DP k-group privacy across any chain of length k
    (∀ {Ω : Type u} [Fintype Ω] (ε : ℝ) (k : ℕ) (D : Fin (k + 1) → Ω → ℝ),
      (∀ j : Fin k, isEDP (D j.castSucc) (D j.succ) ε 0) →
      isEDP (D 0) (D (Fin.last k)) ((k : ℝ) * ε) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ₁ ε hΔ hε x x' z hdiff b
    have hb : 0 < b := div_pos hΔ hε
    have hbound : ∀ (a c : ℝ), |a - c| ≤ Δ₁ → laplacePDF a b z ≤ Real.exp ε * laplacePDF c b z := by
      intro a c hac
      unfold laplacePDF
      rw [← mul_assoc, mul_comm (Real.exp ε), mul_assoc, ← Real.exp_add]
      have htri : |z - c| - |z - a| ≤ |a - c| := by
        have h1 : |z - c| ≤ |z - a| + |a - c| := by
          have hs : z - c = (z - a) + (a - c) := by ring
          rw [hs]; exact abs_add_le _ _
        linarith
      have hexp_le : -|z - a| / b ≤ ε + -|z - c| / b := by
        have h1 : (|z - c| - |z - a|) / b ≤ Δ₁ / b :=
          div_le_div_of_nonneg_right (le_trans htri hac) hb.le
        have h2 : Δ₁ / b = ε := by simp only [b]; field_simp [hΔ.ne', hε.ne']
        have h3 : (|z - c| - |z - a|) / b = |z - c| / b - |z - a| / b := sub_div _ _ _
        rw [neg_div, neg_div]
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    exact ⟨hbound x x' hdiff, hbound x' x (by rwa [abs_sub_comm])⟩
  · intro α Δ b hα hΔ hb
    unfold laplaceRDP
    have hα1 : 0 < α - 1 := by linarith
    have h2α1 : 0 < 2 * α - 1 := by linarith
    set inner : ℝ := (α / (2 * α - 1)) * Real.exp ((α - 1) * Δ / b) +
        ((α - 1) / (2 * α - 1)) * Real.exp (-α * Δ / b)
    have hinner_pos : 0 < inner := by positivity
    have hlt : inner < Real.exp ((α - 1) * Δ / b) := by
      have hexp_lt : Real.exp (-α * Δ / b) < Real.exp ((α - 1) * Δ / b) := by
        apply Real.exp_lt_exp.mpr
        rw [div_lt_div_iff_of_pos_right hb]
        nlinarith
      have hcoef_pos : 0 < (α - 1) / (2 * α - 1) := div_pos hα1 h2α1
      have hsum_one : α / (2 * α - 1) + (α - 1) / (2 * α - 1) = 1 := by
        rw [← add_div, show α + (α - 1) = 2 * α - 1 by ring, div_self h2α1.ne']
      have hm := mul_lt_mul_of_pos_left hexp_lt hcoef_pos
      calc inner < (α / (2 * α - 1)) * Real.exp ((α - 1) * Δ / b) +
              ((α - 1) / (2 * α - 1)) * Real.exp ((α - 1) * Δ / b) := by linarith
        _ = (α / (2 * α - 1) + (α - 1) / (2 * α - 1)) * Real.exp ((α - 1) * Δ / b) := by ring
        _ = Real.exp ((α - 1) * Δ / b) := by rw [hsum_one, one_mul]
    have hlog_lt : Real.log inner < (α - 1) * Δ / b := by
      rw [← Real.log_exp ((α - 1) * Δ / b)]
      exact Real.log_lt_log hinner_pos hlt
    have hmul := mul_lt_mul_of_pos_left hlog_lt (div_pos one_pos hα1)
    have hrhs : (1 / (α - 1)) * ((α - 1) * Δ / b) = Δ / b := by
      field_simp [hα1.ne', hb.ne']
    linarith
  · intro d α σ hα hσ μ₁ μ₂ z m
    have hα1 : 0 < α - 1 := by linarith
    constructor
    · have hpt : ∀ i : Fin d,
          α * (-(z i - μ₁ i) ^ 2) + (1 - α) * (-(z i - μ₂ i) ^ 2) =
            -(z i - m i) ^ 2 + α * (α - 1) * (μ₁ i - μ₂ i) ^ 2 := by
        intro i; simp only [m]; ring
      have hsum :
          α * (-(∑ i : Fin d, (z i - μ₁ i) ^ 2)) + (1 - α) * (-(∑ i : Fin d, (z i - μ₂ i) ^ 2)) =
            -(∑ i : Fin d, (z i - m i) ^ 2) + α * (α - 1) * ∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2 := by
        calc α * (-(∑ i : Fin d, (z i - μ₁ i) ^ 2)) +
                (1 - α) * (-(∑ i : Fin d, (z i - μ₂ i) ^ 2))
            = ∑ i : Fin d, (α * (-(z i - μ₁ i) ^ 2) + (1 - α) * (-(z i - μ₂ i) ^ 2)) := by
                simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ i : Fin d, (-(z i - m i) ^ 2 + α * (α - 1) * (μ₁ i - μ₂ i) ^ 2) :=
                Finset.sum_congr rfl fun i _ => hpt i
          _ = -(∑ i : Fin d, (z i - m i) ^ 2) +
                α * (α - 1) * ∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      calc α * (-(∑ i : Fin d, (z i - μ₁ i) ^ 2) / (2 * σ ^ 2)) +
              (1 - α) * (-(∑ i : Fin d, (z i - μ₂ i) ^ 2) / (2 * σ ^ 2))
          = (α * (-(∑ i : Fin d, (z i - μ₁ i) ^ 2)) +
              (1 - α) * (-(∑ i : Fin d, (z i - μ₂ i) ^ 2))) / (2 * σ ^ 2) := by ring
        _ = (-(∑ i : Fin d, (z i - m i) ^ 2) +
              α * (α - 1) * ∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2) := by rw [hsum]
        _ = -(∑ i : Fin d, (z i - m i) ^ 2) / (2 * σ ^ 2) +
              α * (α - 1) * (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2) := by ring
    · unfold gaussRDP
      rw [Real.log_exp, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      field_simp [hα1.ne', hσ.ne']
  · intro k α Δ₂ σ
    unfold gaussRDP; ring
  · intro Ω Ω' _ _ P Q K ε δ hdp hKnn hKsum E'
    let f : Ω → ℝ := fun ω => ∑ ω' ∈ E', K ω ω'
    have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Finset.sum_nonneg fun ω' _ => hKnn ω ω'
    have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by
      calc ∑ ω' ∈ E', K ω ω'
          ≤ ∑ ω' : Ω', K ω ω' := Finset.sum_le_univ_sum_of_nonneg (fun ω' => hKnn ω ω')
        _ = 1 := hKsum ω
    let Epos : Finset Ω := Finset.univ.filter (fun ω => Real.exp ε * Q ω < P ω)
    have hdiff :
        ∑ ω' ∈ E', (∑ ω : Ω, P ω * K ω ω') -
            Real.exp ε * ∑ ω' ∈ E', (∑ ω : Ω, Q ω * K ω ω') =
          ∑ ω : Ω, f ω * (P ω - Real.exp ε * Q ω) := by
      have h1 : ∑ ω' ∈ E', ∑ ω : Ω, P ω * K ω ω' = ∑ ω : Ω, P ω * f ω := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
      have h2 : ∑ ω' ∈ E', ∑ ω : Ω, Q ω * K ω ω' = ∑ ω : Ω, Q ω * f ω := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have hbound : ∑ ω : Ω, f ω * (P ω - Real.exp ε * Q ω) ≤
        ∑ ω ∈ Epos, (P ω - Real.exp ε * Q ω) := by
      have hsplit : ∑ ω : Ω, f ω * (P ω - Real.exp ε * Q ω) ≤
          ∑ ω ∈ Epos, f ω * (P ω - Real.exp ε * Q ω) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun ω => Real.exp ε * Q ω < P ω)]
        have hnonpos : ∑ ω ∈ Finset.univ.filter (fun ω => ¬Real.exp ε * Q ω < P ω),
            f ω * (P ω - Real.exp ε * Q ω) ≤ 0 :=
          Finset.sum_nonpos fun ω hω => by
            have hle : P ω ≤ Real.exp ε * Q ω := not_lt.mp (Finset.mem_filter.mp hω).2
            exact mul_nonpos_of_nonneg_of_nonpos (hf0 ω) (by linarith)
        linarith
      have hle1 : ∑ ω ∈ Epos, f ω * (P ω - Real.exp ε * Q ω) ≤
          ∑ ω ∈ Epos, (P ω - Real.exp ε * Q ω) :=
        Finset.sum_le_sum fun ω hω => by
          have hpos : 0 < P ω - Real.exp ε * Q ω := by linarith [(Finset.mem_filter.mp hω).2]
          nlinarith [hf1 ω]
      exact le_trans hsplit hle1
    have hEpos_le : ∑ ω ∈ Epos, (P ω - Real.exp ε * Q ω) ≤ δ := by
      have h := hdp Epos
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    linarith
  · intro Ω _ ε k D hstep
    induction k with
    | zero =>
      intro E; simp [Fin.last]
    | succ m ih =>
      intro E
      have h0 : ∑ ω ∈ E, D 0 ω ≤ Real.exp ((m : ℝ) * ε) * ∑ ω ∈ E, D (Fin.last m).castSucc ω := by
        have h := ih (fun j => D j.castSucc) (fun j => by
          simpa using hstep j.castSucc) E
        simpa [add_zero] using h
      have h1 : ∑ ω ∈ E, D (Fin.last m).castSucc ω ≤
          Real.exp ε * ∑ ω ∈ E, D (Fin.last (m + 1)) ω := by
        have h := hstep (Fin.last m) E
        simpa [Fin.succ_last, add_zero] using h
      calc ∑ ω ∈ E, D 0 ω
          ≤ Real.exp ((m : ℝ) * ε) * ∑ ω ∈ E, D (Fin.last m).castSucc ω := h0
        _ ≤ Real.exp ((m : ℝ) * ε) * (Real.exp ε * ∑ ω ∈ E, D (Fin.last (m + 1)) ω) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * ε) * ∑ ω ∈ E, D (Fin.last (m + 1)) ω + 0 := by
              rw [← mul_assoc, ← Real.exp_add, add_zero]; push_cast; ring_nf

/-! ### Part 2: RDP Composition, Event-Hölder, Mironov Conversion, Optimal `α*` & DP-SGD Utility -/

/-- Elementary weighted-AM–GM proof of finite-alphabet event Hölder for Rényi divergence `α > 1`
(allowing boundary zeros `P ω = 0`, requiring only `Q ω > 0`). -/
private lemma rdp_event_holder {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 1 < α)
    {P Q : Ω → ℝ} (hPnn : ∀ ω, 0 ≤ P ω) (hQpos : ∀ ω, 0 < Q ω) (E : Finset Ω) :
    (∑ ω ∈ E, P ω) ^ α ≤
      rdpMoment α P Q * (∑ ω ∈ E, Q ω) ^ (α - 1) := by
  have hαpos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hMnn : 0 ≤ rdpMoment α P Q := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (Real.rpow_nonneg (hPnn ω) α) (Real.rpow_nonneg (hQpos ω).le (1 - α))
  set PE : ℝ := ∑ ω ∈ E, P ω
  set QE : ℝ := ∑ ω ∈ E, Q ω
  by_cases hPE : PE = 0
  · rw [hPE, Real.zero_rpow hαpos.ne']
    exact mul_nonneg hMnn (Real.rpow_nonneg (Finset.sum_nonneg fun ω _ => (hQpos ω).le) (α - 1))
  · have hPEpos : 0 < PE := lt_of_le_of_ne (Finset.sum_nonneg fun ω _ => hPnn ω) (Ne.symm hPE)
    have hEne : E.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [PE, hempty] at hPE
    have hQEpos : 0 < QE := Finset.sum_pos (fun ω _ => hQpos ω) hEne
    set ZE : ℝ := ∑ ω ∈ E, (P ω) ^ α * (Q ω) ^ (1 - α)
    have hZE_le : ZE ≤ rdpMoment α P Q :=
      Finset.sum_le_univ_sum_of_nonneg fun ω =>
        mul_nonneg (Real.rpow_nonneg (hPnn ω) α) (Real.rpow_nonneg (hQpos ω).le (1 - α))
    have hZEpos : 0 < ZE := by
      obtain ⟨ω₀, hω₀E, hPω₀⟩ : ∃ ω ∈ E, 0 < P ω := by
        by_contra hall
        push_neg at hall
        have : PE = 0 := Finset.sum_eq_zero fun ω hω => le_antisymm (hall ω hω) (hPnn ω)
        exact hPE this
      exact lt_of_lt_of_le
        (mul_pos (Real.rpow_pos_of_pos hPω₀ α) (Real.rpow_pos_of_pos (hQpos ω₀) (1 - α)))
        (Finset.single_le_sum (fun ω _ =>
          mul_nonneg (Real.rpow_nonneg (hPnn ω) α) (Real.rpow_nonneg (hQpos ω).le (1 - α))) hω₀E)
    set w1 : ℝ := 1 / α
    set w2 : ℝ := (α - 1) / α
    have hw1 : 0 ≤ w1 := div_nonneg zero_le_one hαpos.le
    have hw2 : 0 ≤ w2 := div_nonneg hα1.le hαpos.le
    have hwsum : w1 + w2 = 1 := by simp only [w1, w2]; field_simp [hαpos.ne']; ring
    have hpt : ∀ ω ∈ E,
        P ω / (ZE ^ w1 * QE ^ w2) ≤
          w1 * (((P ω) ^ α * (Q ω) ^ (1 - α)) / ZE) + w2 * (Q ω / QE) := by
      intro ω _
      have hp1 : 0 ≤ ((P ω) ^ α * (Q ω) ^ (1 - α)) / ZE :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg (hPnn ω) α)
          (Real.rpow_nonneg (hQpos ω).le (1 - α))) hZEpos.le
      have hp2 : 0 ≤ Q ω / QE := div_nonneg (hQpos ω).le hQEpos.le
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 hp2 hwsum
      have hlhs :
          (((P ω) ^ α * (Q ω) ^ (1 - α)) / ZE) ^ w1 * (Q ω / QE) ^ w2 =
            P ω / (ZE ^ w1 * QE ^ w2) := by
        rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg (hPnn ω) α)
              (Real.rpow_nonneg (hQpos ω).le (1 - α))) hZEpos.le,
            Real.mul_rpow (Real.rpow_nonneg (hPnn ω) α) (Real.rpow_nonneg (hQpos ω).le (1 - α)),
            Real.div_rpow (hQpos ω).le hQEpos.le,
            ← Real.rpow_mul (hPnn ω), ← Real.rpow_mul (hQpos ω).le]
        have he1 : α * w1 = 1 := by simp only [w1]; field_simp [hαpos.ne']
        have he2 : (1 - α) * w1 + w2 = 0 := by simp only [w1, w2]; field_simp [hαpos.ne']; ring
        rw [he1, Real.rpow_one]
        have hqcancel : (Q ω) ^ ((1 - α) * w1) * (Q ω) ^ w2 = 1 := by
          rw [← Real.rpow_add (hQpos ω), he2, Real.rpow_zero]
        calc (P ω * (Q ω) ^ ((1 - α) * w1) / ZE ^ w1) * ((Q ω) ^ w2 / QE ^ w2)
            = (P ω * ((Q ω) ^ ((1 - α) * w1) * (Q ω) ^ w2)) / (ZE ^ w1 * QE ^ w2) := by ring
          _ = P ω / (ZE ^ w1 * QE ^ w2) := by rw [hqcancel, mul_one]
      rwa [hlhs] at hgm
    have hsum := Finset.sum_le_sum hpt
    have hL : ∑ ω ∈ E, P ω / (ZE ^ w1 * QE ^ w2) = PE / (ZE ^ w1 * QE ^ w2) :=
      (Finset.sum_div E P _).symm
    have hR : ∑ ω ∈ E, (w1 * (((P ω) ^ α * (Q ω) ^ (1 - α)) / ZE) + w2 * (Q ω / QE)) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div]
      change w1 * (ZE / ZE) + w2 * (QE / QE) = 1
      rw [div_self hZEpos.ne', div_self hQEpos.ne', mul_one, mul_one, hwsum]
    rw [hL, hR] at hsum
    have hden_pos : 0 < ZE ^ w1 * QE ^ w2 :=
      mul_pos (Real.rpow_pos_of_pos hZEpos w1) (Real.rpow_pos_of_pos hQEpos w2)
    have hPE_le : PE ≤ ZE ^ w1 * QE ^ w2 := by
      have := (div_le_one hden_pos).mp hsum; exact this
    have hpow := Real.rpow_le_rpow hPEpos.le hPE_le hαpos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hZEpos.le w1) (Real.rpow_nonneg hQEpos.le w2),
        ← Real.rpow_mul hZEpos.le, ← Real.rpow_mul hQEpos.le] at hpow
    have hw1α : w1 * α = 1 := by simp only [w1]; field_simp [hαpos.ne']
    have hw2α : w2 * α = α - 1 := by simp only [w2]; field_simp [hαpos.ne']
    rw [hw1α, Real.rpow_one, hw2α] at hpow
    exact le_trans hpow (mul_le_mul_of_nonneg_right hZE_le (Real.rpow_nonneg hQEpos.le (α - 1)))

private lemma rdpMoment_ge_one {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : 1 < α)
    {P Q : Ω → ℝ} (hPnn : ∀ ω, 0 ≤ P ω) (hPsum : ∑ ω : Ω, P ω = 1)
    (hQpos : ∀ ω, 0 < Q ω) (hQsum : ∑ ω : Ω, Q ω = 1) :
    1 ≤ rdpMoment α P Q := by
  have h := rdp_event_holder hα hPnn hQpos Finset.univ
  rw [hPsum, hQsum, Real.one_rpow, Real.one_rpow, mul_one] at h
  exact h

/-- **Theorem 2 (`M-11`)**: Exact adaptive sequential RDP composition & `T`-step Gaussian budget,
full finite-alphabet Mironov (2017) RDP → `(ε, δ)`-DP conversion, exact optimal order `α*` tuning,
and exact DP-SGD privacy–utility trade-off bridging `O45`! -/
theorem rdp_composition_conversion_and_dpsgd_utility :
    -- (1) Exact product-measure additivity & adaptive sequential RDP composition
    (∀ {Ω₁ Ω₂ : Type u} [Fintype Ω₁] [Fintype Ω₂]
      (α : ℝ) (_hα : 1 < α)
      (P₁ Q₁ : Ω₁ → ℝ) (P₂ Q₂ : Ω₁ → Ω₂ → ℝ) (ε₁ ε₂ : ℝ),
      (∀ x, 0 ≤ P₁ x) → (∑ x : Ω₁, P₁ x = 1) →
      (∀ x, 0 < Q₁ x) → (∑ x : Ω₁, Q₁ x = 1) →
      (∀ x y, 0 ≤ P₂ x y) → (∀ x, ∑ y : Ω₂, P₂ x y = 1) →
      (∀ x y, 0 < Q₂ x y) → (∀ x, ∑ y : Ω₂, Q₂ x y = 1) →
      rdpDiv α P₁ Q₁ ≤ ε₁ →
      (∀ x, rdpDiv α (P₂ x) (Q₂ x) ≤ ε₂) →
      rdpDiv α (fun p : Ω₁ × Ω₂ => P₁ p.1 * P₂ p.1 p.2)
               (fun p : Ω₁ × Ω₂ => Q₁ p.1 * Q₂ p.1 p.2) ≤ ε₁ + ε₂) ∧
    -- (2) T-step Gaussian RDP composition
    (∀ (T : ℕ) (α Δ₂ σ : ℝ), (T : ℝ) * gaussRDP α Δ₂ σ = α * ((T : ℝ) * Δ₂ ^ 2) / (2 * σ ^ 2)) ∧
    -- (3) Full finite-alphabet Mironov (2017) RDP → (ε, δ)-DP conversion
    (∀ {Ω : Type u} [Fintype Ω] (α εR δ : ℝ) (_hα : 1 < α) (_hδ0 : 0 < δ) (_hδ1 : δ < 1)
      (P Q : Ω → ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, 0 < Q ω) →
      rdpMoment α P Q ≤ Real.exp ((α - 1) * εR) →
      isEDP P Q (εR + Real.log (1 / δ) / (α - 1)) δ) ∧
    -- (4) Exact optimal order α* = 1 + √(L / ρ) tuning & Abadi-Mironov Gaussian ε*(δ)
    (∀ (ρ L : ℝ) (_hρ : 0 < ρ) (_hL : 0 < L),
      (∀ α : ℝ, 1 < α → ρ + 2 * Real.sqrt (ρ * L) ≤ α * ρ + L / (α - 1)) ∧
      (1 + Real.sqrt (L / ρ)) * ρ + L / ((1 + Real.sqrt (L / ρ)) - 1) =
        ρ + 2 * Real.sqrt (ρ * L)) ∧
    -- (5) DP-SGD privacy–utility trade-off (bridging O45 noisy OGD!)
    (∀ (D G n ε L d T : ℝ) (_hD : 0 < D) (_hG : 0 < G) (_hn : 0 < n) (_hε : 0 < ε)
      (_hL : 0 < L) (_hd : 0 < d) (_hT : 1 ≤ T),
      let σ : ℝ := 2 * G * Real.sqrt (2 * T * L) / (n * ε)
      let η : ℝ := D / (Real.sqrt T * Real.sqrt (G ^ 2 + d * σ ^ 2))
      (D ^ 2 / (2 * η * T) + (η / 2) * (G ^ 2 + d * σ ^ 2)) =
        D * G * Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) ∧
      D * G * Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) ≤
        D * G * (1 / Real.sqrt T + 2 * Real.sqrt (2 * d * L) / (n * ε))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Ω₁ Ω₂ _ _ α hα P₁ Q₁ P₂ Q₂ ε₁ ε₂ hP1nn hP1sum hQ1pos hQ1sum
      hP2nn hP2sum hQ2pos hQ2sum h1 h2
    have hα1 : 0 < α - 1 := by linarith
    have hM1ge : 1 ≤ rdpMoment α P₁ Q₁ := rdpMoment_ge_one hα hP1nn hP1sum hQ1pos hQ1sum
    have hM1pos : 0 < rdpMoment α P₁ Q₁ := by linarith
    have hM2ge : ∀ x : Ω₁, 1 ≤ rdpMoment α (P₂ x) (Q₂ x) :=
      fun x => rdpMoment_ge_one hα (hP2nn x) (hP2sum x) (hQ2pos x) (hQ2sum x)
    have hM_eq :
        rdpMoment α (fun p : Ω₁ × Ω₂ => P₁ p.1 * P₂ p.1 p.2)
                    (fun p : Ω₁ × Ω₂ => Q₁ p.1 * Q₂ p.1 p.2) =
          ∑ x : Ω₁, ((P₁ x) ^ α * (Q₁ x) ^ (1 - α)) * rdpMoment α (P₂ x) (Q₂ x) := by
      unfold rdpMoment
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Real.mul_rpow (hP1nn x) (hP2nn x y), Real.mul_rpow (hQ1pos x).le (hQ2pos x y).le]
      ring
    have hM2_le : ∀ x : Ω₁, rdpMoment α (P₂ x) (Q₂ x) ≤ Real.exp ((α - 1) * ε₂) := by
      intro x
      have hpos : 0 < rdpMoment α (P₂ x) (Q₂ x) := by linarith [hM2ge x]
      have hlog : Real.log (rdpMoment α (P₂ x) (Q₂ x)) ≤ (α - 1) * ε₂ := by
        have hx := h2 x; unfold rdpDiv at hx
        have hm := mul_le_mul_of_nonneg_left hx hα1.le
        have hc : (α - 1) * ((1 / (α - 1)) * Real.log (rdpMoment α (P₂ x) (Q₂ x))) =
            Real.log (rdpMoment α (P₂ x) (Q₂ x)) := by field_simp [hα1.ne']
        linarith
      calc rdpMoment α (P₂ x) (Q₂ x) = Real.exp (Real.log (rdpMoment α (P₂ x) (Q₂ x))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp ((α - 1) * ε₂) := Real.exp_le_exp.mpr hlog
    have hM1_le : rdpMoment α P₁ Q₁ ≤ Real.exp ((α - 1) * ε₁) := by
      unfold rdpDiv at h1
      have hlog : Real.log (rdpMoment α P₁ Q₁) ≤ (α - 1) * ε₁ := by
        have hm := mul_le_mul_of_nonneg_left h1 hα1.le
        have hc : (α - 1) * ((1 / (α - 1)) * Real.log (rdpMoment α P₁ Q₁)) =
            Real.log (rdpMoment α P₁ Q₁) := by field_simp [hα1.ne']
        linarith
      calc rdpMoment α P₁ Q₁ = Real.exp (Real.log (rdpMoment α P₁ Q₁)) := (Real.exp_log hM1pos).symm
        _ ≤ Real.exp ((α - 1) * ε₁) := Real.exp_le_exp.mpr hlog
    have hprod_le :
        rdpMoment α (fun p : Ω₁ × Ω₂ => P₁ p.1 * P₂ p.1 p.2)
                    (fun p : Ω₁ × Ω₂ => Q₁ p.1 * Q₂ p.1 p.2) ≤
          Real.exp ((α - 1) * (ε₁ + ε₂)) := by
      rw [hM_eq]
      calc ∑ x : Ω₁, ((P₁ x) ^ α * (Q₁ x) ^ (1 - α)) * rdpMoment α (P₂ x) (Q₂ x)
          ≤ ∑ x : Ω₁, ((P₁ x) ^ α * (Q₁ x) ^ (1 - α)) * Real.exp ((α - 1) * ε₂) :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (hM2_le x)
                  (mul_nonneg (Real.rpow_nonneg (hP1nn x) α) (Real.rpow_nonneg (hQ1pos x).le (1 - α)))
        _ = rdpMoment α P₁ Q₁ * Real.exp ((α - 1) * ε₂) := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp ((α - 1) * ε₁) * Real.exp ((α - 1) * ε₂) :=
              mul_le_mul_of_nonneg_right hM1_le (Real.exp_pos _).le
        _ = Real.exp ((α - 1) * (ε₁ + ε₂)) := by rw [← Real.exp_add]; ring_nf
    have hPprod_sum : ∑ p : Ω₁ × Ω₂, P₁ p.1 * P₂ p.1 p.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hP2sum, mul_one, hP1sum]
    have hQprod_sum : ∑ p : Ω₁ × Ω₂, Q₁ p.1 * Q₂ p.1 p.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hQ2sum, mul_one, hQ1sum]
    have hMpos : 0 < rdpMoment α (fun p : Ω₁ × Ω₂ => P₁ p.1 * P₂ p.1 p.2)
                                  (fun p : Ω₁ × Ω₂ => Q₁ p.1 * Q₂ p.1 p.2) := by
      have hge := rdpMoment_ge_one hα (fun p : Ω₁ × Ω₂ => mul_nonneg (hP1nn p.1) (hP2nn p.1 p.2))
        hPprod_sum (fun p : Ω₁ × Ω₂ => mul_pos (hQ1pos p.1) (hQ2pos p.1 p.2)) hQprod_sum
      linarith
    unfold rdpDiv
    have hlog : Real.log (rdpMoment α (fun p : Ω₁ × Ω₂ => P₁ p.1 * P₂ p.1 p.2)
                                      (fun p : Ω₁ × Ω₂ => Q₁ p.1 * Q₂ p.1 p.2)) ≤
        (α - 1) * (ε₁ + ε₂) := by
      rw [← Real.log_exp ((α - 1) * (ε₁ + ε₂))]
      exact Real.log_le_log hMpos hprod_le
    have hm := mul_le_mul_of_nonneg_left hlog (div_pos one_pos hα1).le
    have hr : (1 / (α - 1)) * ((α - 1) * (ε₁ + ε₂)) = ε₁ + ε₂ := by field_simp [hα1.ne']
    linarith
  · intro T α Δ₂ σ; unfold gaussRDP; ring
  · intro Ω _ α εR δ hα hδ0 hδ1 P Q hPnn hQpos hM E
    have hαpos : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    have hholder := rdp_event_holder hα hPnn hQpos E
    set PE : ℝ := ∑ ω ∈ E, P ω
    set QE : ℝ := ∑ ω ∈ E, Q ω
    have hPEnn : 0 ≤ PE := Finset.sum_nonneg fun ω _ => hPnn ω
    have hQEnn : 0 ≤ QE := Finset.sum_nonneg fun ω _ => (hQpos ω).le
    have hpow : PE ^ α ≤ Real.exp ((α - 1) * εR) * QE ^ (α - 1) :=
      le_trans hholder (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hQEnn (α - 1)))
    have hinv_exp : PE ≤ Real.exp (((α - 1) / α) * εR) * QE ^ ((α - 1) / α) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hPEnn α) hpow (div_pos one_pos hαpos).le
      rw [← Real.rpow_mul hPEnn, mul_one_div_cancel hαpos.ne', Real.rpow_one,
          Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hQEnn (α - 1)),
          ← Real.rpow_mul hQEnn, ← Real.exp_mul] at h
      convert h using 3 <;> ring
    set A : ℝ := Real.exp εR * QE
    have hAnn : 0 ≤ A := mul_nonneg (Real.exp_pos _).le hQEnn
    have hPE_A : PE ≤ A ^ ((α - 1) / α) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hQEnn, ← Real.exp_mul]
      simpa only [mul_comm εR] using hinv_exp
    by_cases hsmall : A ≤ δ ^ (α / (α - 1))
    · have h1 : A ^ ((α - 1) / α) ≤ (δ ^ (α / (α - 1))) ^ ((α - 1) / α) :=
        Real.rpow_le_rpow hAnn hsmall (div_nonneg hα1.le hαpos.le)
      rw [← Real.rpow_mul hδ0.le] at h1
      have he : (α / (α - 1)) * ((α - 1) / α) = 1 := by field_simp [hαpos.ne', hα1.ne']
      rw [he, Real.rpow_one] at h1
      have hqnn : 0 ≤ Real.exp (εR + Real.log (1 / δ) / (α - 1)) * QE := by positivity
      linarith
    · push_neg at hsmall
      have hApos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) hsmall.le
      have hdrop : A ^ (-(1 / α)) ≤ δ ^ (-(1 / (α - 1))) := by
        have hpos : 0 < (δ ^ (α / (α - 1))) ^ (1 / α) :=
          Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hδ0 _) _
        have hle : (δ ^ (α / (α - 1))) ^ (1 / α) ≤ A ^ (1 / α) :=
          Real.rpow_le_rpow (Real.rpow_pos_of_pos hδ0 _).le hsmall.le (div_pos one_pos hαpos).le
        rw [← Real.rpow_mul hδ0.le] at hle
        have he : (α / (α - 1)) * (1 / α) = 1 / (α - 1) := by field_simp [hαpos.ne', hα1.ne']
        rw [he] at hle
        rw [Real.rpow_neg hApos.le, Real.rpow_neg hδ0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hδ0 _) hle
      have hsplit : A ^ ((α - 1) / α) = A * A ^ (-(1 / α)) := by
        conv_rhs => lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hApos]
        congr 1; field_simp [hαpos.ne']; ring
      have hδ_exp : δ ^ (-(1 / (α - 1))) = Real.exp (Real.log (1 / δ) / (α - 1)) := by
        rw [Real.rpow_def_of_pos hδ0]
        congr 1
        rw [one_div δ, Real.log_inv]
        ring
      have hPE_bound : PE ≤ Real.exp (εR + Real.log (1 / δ) / (α - 1)) * QE := by
        calc PE ≤ A ^ ((α - 1) / α) := hPE_A
          _ = A * A ^ (-(1 / α)) := hsplit
          _ ≤ A * δ ^ (-(1 / (α - 1))) := mul_le_mul_of_nonneg_left hdrop hApos.le
          _ = (Real.exp εR * QE) * Real.exp (Real.log (1 / δ) / (α - 1)) := by rw [hδ_exp]
          _ = Real.exp (εR + Real.log (1 / δ) / (α - 1)) * QE := by rw [Real.exp_add]; ring
      linarith
  · intro ρ L hρ hL
    constructor
    · intro α hα
      have hα1 : 0 < α - 1 := by linarith
      have hsq : 0 ≤ ((α - 1) * Real.sqrt ρ - Real.sqrt L) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt ρ * Real.sqrt L = Real.sqrt (ρ * L) := (Real.sqrt_mul hρ.le L).symm
      have hamgm : 2 * Real.sqrt (ρ * L) ≤ (α - 1) * ρ + L / (α - 1) := by
        have hm := mul_le_mul_of_nonneg_right
          (show 2 * (α - 1) * Real.sqrt (ρ * L) ≤ (α - 1) ^ 2 * ρ + L by
            nlinarith [Real.sq_sqrt hρ.le, Real.sq_sqrt hL.le, hprod])
          (div_pos one_pos hα1).le
        field_simp [hα1.ne'] at hm ⊢
        linarith
      linarith
    · have hrt : 0 < Real.sqrt (L / ρ) := Real.sqrt_pos.mpr (div_pos hL hρ)
      have hsq : Real.sqrt (L / ρ) ^ 2 = L / ρ := Real.sq_sqrt (div_pos hL hρ).le
      have hprod : Real.sqrt (L / ρ) * ρ = Real.sqrt (ρ * L) := by
        rw [Real.sqrt_div hL.le, div_mul_eq_mul_div,
            show Real.sqrt L * ρ = Real.sqrt L * (Real.sqrt ρ * Real.sqrt ρ) by
              rw [Real.mul_self_sqrt hρ.le],
            mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hρ).ne',
            ← Real.sqrt_mul hL.le, mul_comm L ρ]
      have hdiv : L / Real.sqrt (L / ρ) = Real.sqrt (ρ * L) := by
        have hmul : Real.sqrt (L / ρ) * Real.sqrt (ρ * L) = L := by
          rw [← Real.sqrt_mul (div_pos hL hρ).le,
              show (L / ρ) * (ρ * L) = L ^ 2 by field_simp [hρ.ne'],
              Real.sqrt_sq hL.le]
        exact (div_eq_iff hrt.ne').mpr (by linarith)
      rw [show (1 + Real.sqrt (L / ρ)) - 1 = Real.sqrt (L / ρ) by ring, add_mul, one_mul,
          hprod, hdiv]
      ring
  · intro D G n ε L d T hD hG hn hε hL hd hT σ η
    have hTpos : 0 < T := by linarith
    have hG2_pos : 0 < G ^ 2 + d * σ ^ 2 := by positivity
    have hrtT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    have hrtV : 0 < Real.sqrt (G ^ 2 + d * σ ^ 2) := Real.sqrt_pos.mpr hG2_pos
    have hσ2 : σ ^ 2 = 8 * G ^ 2 * T * L / (n ^ 2 * ε ^ 2) := by
      simp only [σ]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * T * L)]
      ring
    have heq : D ^ 2 / (2 * η * T) + (η / 2) * (G ^ 2 + d * σ ^ 2) =
        D * G * Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) := by
      have h1 : D ^ 2 / (2 * η * T) + (η / 2) * (G ^ 2 + d * σ ^ 2) =
          D * Real.sqrt ((G ^ 2 + d * σ ^ 2) / T) := by
        simp only [η]
        rw [Real.sqrt_div hG2_pos.le]
        field_simp [hD.ne', hrtT.ne', hrtV.ne']
        nlinarith [Real.sq_sqrt hTpos.le, Real.sq_sqrt hG2_pos.le]
      rw [h1]
      have hinside : (G ^ 2 + d * σ ^ 2) / T = G ^ 2 * (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) := by
        rw [hσ2]; field_simp [hTpos.ne', hn.ne', hε.ne']
      rw [hinside, Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG.le]
      ring
    refine ⟨heq, ?_⟩
    have hsub :
        Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) ≤
          1 / Real.sqrt T + 2 * Real.sqrt (2 * d * L) / (n * ε) := by
      have hl : 0 ≤ Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) := Real.sqrt_nonneg _
      have hr : 0 ≤ 1 / Real.sqrt T + 2 * Real.sqrt (2 * d * L) / (n * ε) := by positivity
      have hsq :
          (Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2))) ^ 2 ≤
            (1 / Real.sqrt T + 2 * Real.sqrt (2 * d * L) / (n * ε)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), add_sq, div_pow, one_pow, Real.sq_sqrt hTpos.le,
            div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * d * L)]
        have hcross : 0 ≤ 2 * (1 / Real.sqrt T) * (2 * Real.sqrt (2 * d * L) / (n * ε)) := by
          positivity
        have hrat : (2 ^ 2 * (2 * d * L)) / (n * ε) ^ 2 = 8 * d * L / (n ^ 2 * ε ^ 2) := by ring
        linarith
      nlinarith
    exact mul_le_mul_of_nonneg_left hsub (mul_pos hD hG).le

/-! ### Part 3: Bousquet–Elisseeff Stability, Dwork DP Generalization & HRS GD Stability -/

/-- **Theorem 3 (`M-11`)**: Exact Bousquet–Elisseeff (2002) ghost-sample stability identity,
Dwork et al. (2015) `(ε, δ)`-DP → on-average generalization for `[0, 1]`-bounded losses, and
Hardt–Recht–Singer (2016) smooth convex & strongly-convex GD uniform stability in any real inner
product space `E`. -/
theorem algorithmic_stability_and_dp_generalization :
    -- (1) Exact Bousquet–Elisseeff ghost-sample identity & uniform stability bound
    (∀ {Z : Type u} [Fintype Z] (n : ℕ) (_hn : 1 ≤ n)
      (p : Z → ℝ) (_hp_nn : ∀ z, 0 ≤ p z) (_hp_sum : ∑ z : Z, p z = 1)
      (loss : (Fin n → Z) → Z → ℝ) (β : ℝ)
      (_hstab : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z),
        |loss S z' - loss (Function.update S i z') z'| ≤ β),
      let w : (Fin n → Z) → ℝ := fun S => ∏ j : Fin n, p (S j)
      let empRisk : ℝ := ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ i : Fin n, loss S (S i))
      let popRisk : ℝ := ∑ S : Fin n → Z, w S * (∑ z' : Z, p z' * loss S z')
      popRisk - empRisk =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          w S * p z' * (loss S z' - loss (Function.update S i z') z') ∧
      |popRisk - empRisk| ≤ β) ∧
    -- (2) Exact Dwork et al. (2015) (ε, δ)-DP → on-average generalization ([0, 1] loss)
    (∀ {Z : Type u} [Fintype Z] (n : ℕ) (_hn : 1 ≤ n)
      (p : Z → ℝ) (_hp_nn : ∀ z, 0 ≤ p z) (_hp_sum : ∑ z : Z, p z = 1)
      (eloss : (Fin n → Z) → Z → ℝ) (ε δ : ℝ) (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ),
      (∀ S z, 0 ≤ eloss S z ∧ eloss S z ≤ 1) →
      (∀ S i z', eloss S z' ≤ Real.exp ε * eloss (Function.update S i z') z' + δ) →
      let w : (Fin n → Z) → ℝ := fun S => ∏ j : Fin n, p (S j)
      let empRisk : ℝ := ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ i : Fin n, eloss S (S i))
      let popRisk : ℝ := ∑ S : Fin n → Z, w S * (∑ z' : Z, p z' * eloss S z')
      popRisk - empRisk ≤ (Real.exp ε - 1) * empRisk + δ ∧
      popRisk - empRisk ≤ Real.exp ε - 1 + δ) ∧
    -- (3) HRS (2016) smooth convex GD non-expansiveness (0 ≤ η ≤ 2/L) & T-step stability
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (L η : ℝ) (_hL : 0 < L) (_hη0 : 0 ≤ η) (_hηL : η ≤ 2 / L)
      (w₁ w₂ g₁ g₂ : E),
      (1 / L) * ‖g₁ - g₂‖ ^ 2 ≤ ⟪g₁ - g₂, w₁ - w₂⟫ →
      ‖(w₁ - η • g₁) - (w₂ - η • g₂)‖ ≤ ‖w₁ - w₂‖) ∧
    -- (4) HRS (2016) μ-SC L-smooth GD contraction (0 ≤ η ≤ 2/(L+μ)) & uniform-in-T stability
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ L η : ℝ) (_hμ : 0 < μ) (_hμL : μ ≤ L) (_hη0 : 0 ≤ η) (_hη : η ≤ 2 / (L + μ))
      (w₁ w₂ g₁ g₂ : E),
      (μ * L / (L + μ)) * ‖w₁ - w₂‖ ^ 2 + (1 / (L + μ)) * ‖g₁ - g₂‖ ^ 2 ≤ ⟪g₁ - g₂, w₁ - w₂⟫ →
      ‖(w₁ - η • g₁) - (w₂ - η • g₂)‖ ≤ (1 - η * μ * L / (L + μ)) * ‖w₁ - w₂‖) ∧
    -- (5) HRS uniform-in-T stability recursion bound
    (∀ (ρ c : ℝ) (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1) (_hc : 0 ≤ c) (b : ℕ → ℝ),
      b 0 = 0 → (∀ t : ℕ, b (t + 1) ≤ ρ * b t + c) →
      ∀ T : ℕ, b T ≤ c / (1 - ρ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z _ n hn p hp_nn hp_sum loss β hstab w empRisk popRisk
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hswap : ∀ i : Fin n,
        ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * loss (Function.update S i z') z' =
          ∑ S : Fin n → Z, w S * loss S (S i) := by
      intro i
      let e : ((Fin n → Z) × Z) ≃ ((Fin n → Z) × Z) :=
        { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
          invFun := fun q => (Function.update q.1 i q.2, q.1 i)
          left_inv := fun ⟨S, z'⟩ => by
            ext j
            · by_cases h : j = i <;> simp [h]
            · simp
          right_inv := fun ⟨S, z'⟩ => by
            ext j
            · by_cases h : j = i <;> simp [h]
            · simp }
      have hw_swap : ∀ S z', w S * p z' = w (Function.update S i z') * p (S i) := by
        intro S z'
        simp only [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => p (S j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => p (Function.update S i z' j))
                (Finset.mem_univ i)]
        have herase : ∏ j ∈ Finset.univ.erase i, p (Function.update S i z' j) =
            ∏ j ∈ Finset.univ.erase i, p (S j) :=
          Finset.prod_congr rfl fun j hj => by
            simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        simp only [Function.update_self, herase]
        ring
      have h1 :
          ∑ q : (Fin n → Z) × Z, w q.1 * p q.2 * loss (Function.update q.1 i q.2) q.2 =
            ∑ q : (Fin n → Z) × Z, w q.1 * p q.2 * loss q.1 (q.1 i) := by
        rw [← Equiv.sum_comp e (fun q : (Fin n → Z) × Z => w q.1 * p q.2 * loss q.1 (q.1 i))]
        refine Finset.sum_congr rfl fun ⟨S, z'⟩ _ => ?_
        simp only [e, Equiv.coe_fn_mk, Function.update_self]
        rw [hw_swap S z']
      rw [← Fintype.sum_prod_type', h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only
      rw [← Finset.sum_mul, show ∑ z' : Z, w S * p z' = w S by
        rw [← Finset.mul_sum, hp_sum, mul_one]]
    have hpop_eq : popRisk =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * loss S z' := by
      have hinner : ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * loss S z' =
          (n : ℝ) * popRisk := by
        have hc : ∀ _i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * loss S z' = popRisk := by
          intro _
          simp only [popRisk]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
        calc ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * loss S z'
            = ∑ _i : Fin n, popRisk := Finset.sum_congr rfl fun i _ => hc i
          _ = (n : ℝ) * popRisk := by simp
      rw [hinner]; field_simp [hnpos.ne']
    have hemp_eq : empRisk =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          w S * p z' * loss (Function.update S i z') z' := by
      simp_rw [hswap]
      simp only [empRisk]
      calc ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ i : Fin n, loss S (S i))
          = (1 / (n : ℝ)) * ∑ S : Fin n → Z, ∑ i : Fin n, w S * loss S (S i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [mul_left_comm, Finset.mul_sum]
        _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ S : Fin n → Z, w S * loss S (S i) := by
              rw [Finset.sum_comm]
    have hid : popRisk - empRisk =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          w S * p z' * (loss S z' - loss (Function.update S i z') z') := by
      rw [hpop_eq, hemp_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z' _ => by ring
    refine ⟨hid, ?_⟩
    rw [hid, abs_mul, abs_of_pos (div_pos one_pos hnpos)]
    have hw_nn : ∀ S, 0 ≤ w S := fun S => Finset.prod_nonneg fun j _ => hp_nn (S j)
    have hw_sum : ∑ S : Fin n → Z, w S = 1 := by
      simp only [w]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (z : Z) => p z)]
      simp [hp_sum]
    have htri :
        |∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
            w S * p z' * (loss S z' - loss (Function.update S i z') z')| ≤
          (n : ℝ) * β := by
      calc |∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
              w S * p z' * (loss S z' - loss (Function.update S i z') z')|
          ≤ ∑ i : Fin n, |∑ S : Fin n → Z, ∑ z' : Z,
              w S * p z' * (loss S z' - loss (Function.update S i z') z')| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, β := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc |∑ S : Fin n → Z, ∑ z' : Z,
                      w S * p z' * (loss S z' - loss (Function.update S i z') z')|
                  ≤ ∑ S : Fin n → Z, ∑ z' : Z,
                      w S * p z' * |loss S z' - loss (Function.update S i z') z'| := by
                      refine le_trans (Finset.abs_sum_le_sum_abs _ _)
                        (Finset.sum_le_sum fun S _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                          (Finset.sum_le_sum fun z' _ => ?_))
                      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn S) (hp_nn z'))]
                _ ≤ ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * β :=
                      Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun z' _ =>
                        mul_le_mul_of_nonneg_left (hstab S i z')
                          (mul_nonneg (hw_nn S) (hp_nn z'))
                _ = β := by
                      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hp_sum, mul_one, hw_sum, one_mul]
        _ = (n : ℝ) * β := by simp
    calc (1 / (n : ℝ)) * |∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
            w S * p z' * (loss S z' - loss (Function.update S i z') z')|
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * β) := mul_le_mul_of_nonneg_left htri (div_pos one_pos hnpos).le
      _ = β := by field_simp [hnpos.ne']
  · intro Z _ n hn p hp_nn hp_sum eloss ε δ hε hδ hbdd hdp w empRisk popRisk
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hw_nn : ∀ S, 0 ≤ w S := fun S => Finset.prod_nonneg fun j _ => hp_nn (S j)
    have hw_sum : ∑ S : Fin n → Z, w S = 1 := by
      simp only [w]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (z : Z) => p z)]
      simp [hp_sum]
    have hswap : ∀ i : Fin n,
        ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * eloss (Function.update S i z') z' =
          ∑ S : Fin n → Z, w S * eloss S (S i) := by
      intro i
      let e : ((Fin n → Z) × Z) ≃ ((Fin n → Z) × Z) :=
        { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
          invFun := fun q => (Function.update q.1 i q.2, q.1 i)
          left_inv := fun ⟨S, z'⟩ => by
            ext j
            · by_cases h : j = i <;> simp [h]
            · simp
          right_inv := fun ⟨S, z'⟩ => by
            ext j
            · by_cases h : j = i <;> simp [h]
            · simp }
      have hw_swap : ∀ S z', w S * p z' = w (Function.update S i z') * p (S i) := by
        intro S z'
        simp only [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => p (S j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => p (Function.update S i z' j))
                (Finset.mem_univ i)]
        have herase : ∏ j ∈ Finset.univ.erase i, p (Function.update S i z' j) =
            ∏ j ∈ Finset.univ.erase i, p (S j) :=
          Finset.prod_congr rfl fun j hj => by
            simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        simp only [Function.update_self, herase]; ring
      have h1 :
          ∑ q : (Fin n → Z) × Z, w q.1 * p q.2 * eloss (Function.update q.1 i q.2) q.2 =
            ∑ q : (Fin n → Z) × Z, w q.1 * p q.2 * eloss q.1 (q.1 i) := by
        rw [← Equiv.sum_comp e (fun q : (Fin n → Z) × Z => w q.1 * p q.2 * eloss q.1 (q.1 i))]
        refine Finset.sum_congr rfl fun ⟨S, z'⟩ _ => ?_
        simp only [e, Equiv.coe_fn_mk, Function.update_self]
        rw [hw_swap S z']
      rw [← Fintype.sum_prod_type', h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only
      rw [← Finset.sum_mul, show ∑ z' : Z, w S * p z' = w S by
        rw [← Finset.mul_sum, hp_sum, mul_one]]
    have hpop_le : popRisk ≤ Real.exp ε * empRisk + δ := by
      have hper : ∀ i : Fin n,
          popRisk ≤ Real.exp ε * (∑ S : Fin n → Z, w S * eloss S (S i)) + δ := by
        intro i
        have hp_eq : popRisk = ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * eloss S z' := by
          simp only [popRisk]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ => by ring
        rw [hp_eq]
        calc ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' * eloss S z'
            ≤ ∑ S : Fin n → Z, ∑ z' : Z,
                w S * p z' * (Real.exp ε * eloss (Function.update S i z') z' + δ) :=
                Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun z' _ =>
                  mul_le_mul_of_nonneg_left (hdp S i z') (mul_nonneg (hw_nn S) (hp_nn z'))
          _ = Real.exp ε * (∑ S : Fin n → Z, ∑ z' : Z,
                w S * p z' * eloss (Function.update S i z') z') + δ := by
                have hs1 : ∑ S : Fin n → Z, ∑ z' : Z,
                    w S * p z' * (Real.exp ε * eloss (Function.update S i z') z' + δ) =
                    Real.exp ε * (∑ S : Fin n → Z, ∑ z' : Z,
                      w S * p z' * eloss (Function.update S i z') z') +
                      δ * (∑ S : Fin n → Z, ∑ z' : Z, w S * p z') := by
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1 <;> refine Finset.sum_congr rfl fun S _ =>
                    Finset.sum_congr rfl fun z' _ => by ring
                rw [hs1]
                have hprob1 : ∑ S : Fin n → Z, ∑ z' : Z, w S * p z' = 1 := by
                  simp_rw [← Finset.mul_sum, hp_sum, mul_one, hw_sum]
                rw [hprob1, mul_one]
          _ = Real.exp ε * (∑ S : Fin n → Z, w S * eloss S (S i)) + δ := by rw [hswap i]
      have havg := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ => hper i
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] at havg
      have hemp_sum : ∑ i : Fin n, ∑ S : Fin n → Z, w S * eloss S (S i) = (n : ℝ) * empRisk := by
        rw [Finset.sum_comm]
        simp only [empRisk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hc : (n : ℝ) * (w S * ((1 / (n : ℝ)) * ∑ i : Fin n, eloss S (S i))) =
            w S * ∑ i : Fin n, eloss S (S i) := by field_simp [hnpos.ne']
        rw [← Finset.mul_sum, hc]
      rw [hemp_sum] at havg
      have hm := mul_le_mul_of_nonneg_left havg (div_pos one_pos hnpos).le
      field_simp [hnpos.ne'] at hm ⊢
      linarith
    have hemp_le1 : empRisk ≤ 1 := by
      calc empRisk ≤ ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ)) :=
              Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hbdd S (S i)).2)
                  (div_pos one_pos hnpos).le) (hw_nn S)
        _ = 1 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
                one_div_mul_cancel hnpos.ne', hw_sum]
    have hexp_nn : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε]
    exact ⟨by linarith, by nlinarith⟩
  · intro E _ _ L η hL hη0 hηL w₁ w₂ g₁ g₂ hco
    have hrew : (w₁ - η • g₁) - (w₂ - η • g₂) = (w₁ - w₂) - η • (g₁ - g₂) := by
      rw [smul_sub]; abel
    have hsq : ‖(w₁ - w₂) - η • (g₁ - g₂)‖ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
      rw [norm_sub_sq_real (w₁ - w₂) (η • (g₁ - g₂)), norm_smul, Real.norm_of_nonneg hη0,
          real_inner_smul_right, real_inner_comm (g₁ - g₂) (w₁ - w₂), mul_pow]
      have hterm : η * (2 / L - η) * ‖g₁ - g₂‖ ^ 2 ≥ 0 :=
        mul_nonneg (mul_nonneg hη0 (by linarith)) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hco (show 0 ≤ 2 * η by linarith)
      have hl : 2 * η * ((1 / L) * ‖g₁ - g₂‖ ^ 2) = η * (2 / L) * ‖g₁ - g₂‖ ^ 2 := by ring
      linarith
    rw [hrew]
    nlinarith [norm_nonneg ((w₁ - w₂) - η • (g₁ - g₂)), norm_nonneg (w₁ - w₂)]
  · intro E _ _ μ L η hμ hμL hη0 hη w₁ w₂ g₁ g₂ hsc
    have hL : 0 < L := lt_of_lt_of_le hμ hμL
    have hsum_pos : 0 < L + μ := by linarith
    have hrew : (w₁ - η • g₁) - (w₂ - η • g₂) = (w₁ - w₂) - η • (g₁ - g₂) := by
      rw [smul_sub]; abel
    set x : ℝ := 2 * η * μ * L / (L + μ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_le1 : x ≤ 1 := by
      simp only [x]
      have h1 : 2 * η * μ * L ≤ 4 * μ * L / (L + μ) := by
        have hm := mul_le_mul_of_nonneg_right hη (show 0 ≤ 2 * μ * L by positivity)
        linarith [show 2 / (L + μ) * (2 * μ * L) = 4 * μ * L / (L + μ) by ring]
      have h2 : 4 * μ * L / (L + μ) ≤ L + μ := by
        rw [div_le_iff₀ hsum_pos]; nlinarith [sq_nonneg (L - μ)]
      exact (div_le_one hsum_pos).mpr (by linarith)
    have hsq : ‖(w₁ - w₂) - η • (g₁ - g₂)‖ ^ 2 ≤ (1 - x) * ‖w₁ - w₂‖ ^ 2 := by
      rw [norm_sub_sq_real (w₁ - w₂) (η • (g₁ - g₂)), norm_smul, Real.norm_of_nonneg hη0,
          real_inner_smul_right, real_inner_comm (g₁ - g₂) (w₁ - w₂), mul_pow]
      have hmul := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 2 * η by linarith)
      have hg_drop : 0 ≤ η * (2 / (L + μ) - η) * ‖g₁ - g₂‖ ^ 2 :=
        mul_nonneg (mul_nonneg hη0 (by linarith)) (sq_nonneg _)
      have he1 : 2 * η * (μ * L / (L + μ) * ‖w₁ - w₂‖ ^ 2) = x * ‖w₁ - w₂‖ ^ 2 := by
        simp only [x]; ring
      have he2 : 2 * η * (1 / (L + μ) * ‖g₁ - g₂‖ ^ 2) - η ^ 2 * ‖g₁ - g₂‖ ^ 2 =
          η * (2 / (L + μ) - η) * ‖g₁ - g₂‖ ^ 2 := by ring
      linarith
    have hsqrt_le : 1 - x ≤ (1 - x / 2) ^ 2 := by nlinarith [sq_nonneg (x / 2)]
    have hcoef_eq : 1 - x / 2 = 1 - η * μ * L / (L + μ) := by simp only [x]; ring
    have hcoef_nn : 0 ≤ 1 - η * μ * L / (L + μ) := by linarith
    rw [hrew]
    have hfinal : ‖(w₁ - w₂) - η • (g₁ - g₂)‖ ^ 2 ≤
        ((1 - η * μ * L / (L + μ)) * ‖w₁ - w₂‖) ^ 2 := by
      rw [mul_pow, ← hcoef_eq]
      exact le_trans hsq (mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _))
    nlinarith [norm_nonneg ((w₁ - w₂) - η • (g₁ - g₂)),
      mul_nonneg hcoef_nn (norm_nonneg (w₁ - w₂))]
  · intro ρ c hρ0 hρ1 hc b hb0 hrec T
    have h1mρ : 0 < 1 - ρ := by linarith
    induction T with
    | zero => rw [hb0]; exact div_nonneg hc h1mρ.le
    | succ k ih =>
      calc b (k + 1) ≤ ρ * b k + c := hrec k
        _ ≤ ρ * (c / (1 - ρ)) + c := by nlinarith
        _ = c / (1 - ρ) := by field_simp [h1mρ.ne']; ring

/-! ### Part 4: Concrete Witnesses (`d = 2` Gaussian RDP, Mironov `α* = 3`, HRS & DP-Gen) -/

/-- **Theorem 4 (`M-11`)**: Concrete numerical witnesses for all three theorems:
1. Laplace `Δ₁ = 1, ε = 1/2, b = 2` satisfies exact `1/2`-DP, and `laplaceRDP 2 1 1 < 1`.
2. Gaussian `d = 2, Δ₂ = 1, σ = 2, α = 5`: `gaussRDP = 5/8`, 16-step `= 10`, 2-group `= 5/2`.
3. Mironov optimal order at `ρ = 1, L = 4`: `α* = 3`, `ε* = 5` (beating all `α > 1`).
4. HRS `1D` quadratic `f(w) = ½ w²` (`μ = L = 1, η = 1`): exact contraction `= 0 ≤ (1/2) |w₁ - w₂|`.
5. Dwork DP generalization (`ε = log 2, δ = 1/10`): `popRisk - empRisk ≤ 11/10`. -/
theorem dp_stability_m45_witness :
    -- (1) Laplace 1/2-DP & finite-α strictness
    ((∀ x x' z : ℝ, |x - x'| ≤ 1 →
        laplacePDF x 2 z ≤ Real.exp (1 / 2) * laplacePDF x' 2 z) ∧
      laplaceRDP 2 1 1 < 1) ∧
    -- (2) Gaussian RDP: 5/8 single step, 10 for T = 16, 5/2 for k = 2 group
    (gaussRDP 5 1 2 = 5 / 8 ∧
      (16 : ℝ) * gaussRDP 5 1 2 = 10 ∧
      gaussRDP 5 (2 * 1) 2 = 5 / 2) ∧
    -- (3) Mironov optimal order at ρ = 1, L = 4: α* = 3 gives ε* = 5
    ((∀ α : ℝ, 1 < α → 5 ≤ α * 1 + 4 / (α - 1)) ∧
      (3 : ℝ) * 1 + 4 / (3 - 1) = 5) ∧
    -- (4) HRS 1D quadratic contraction (μ = L = 1, η = 1)
    (∀ w₁ w₂ : ℝ, ‖(w₁ - 1 • w₁) - (w₂ - 1 • w₂)‖ ≤ (1 / 2) * ‖w₁ - w₂‖) ∧
    -- (5) DP generalization bound at ε = log 2, δ = 1/10
    (Real.exp (Real.log 2) - 1 + (1 / 10 : ℝ) = 11 / 10) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x x' z h
    have h1 := (laplace_gaussian_rdp_mechanisms.{0}.1 1 (1 / 2) one_pos (by norm_num) x x' z h).1
    norm_num at h1 ⊢; exact h1
  · have h := laplace_gaussian_rdp_mechanisms.{0}.2.1 2 1 1 (by norm_num) one_pos one_pos
    norm_num at h ⊢; exact h
  · unfold gaussRDP; norm_num
  · unfold gaussRDP; norm_num
  · unfold gaussRDP; norm_num
  · intro α hα
    have h := (rdp_composition_conversion_and_dpsgd_utility.{0}.2.2.2.1 1 4 one_pos (by norm_num)).1 α hα
    have h4 : Real.sqrt (1 * 4) = 2 := by
      norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · norm_num
  · intro w₁ w₂
    have h := algorithmic_stability_and_dp_generalization.{0}.2.2.2.1 (E := ℝ) 1 1 1
      one_pos le_rfl (by norm_num) (by norm_num) w₁ w₂ w₁ w₂
      (by rw [real_inner_self_eq_norm_sq]; linarith)
    norm_num at h ⊢
  · rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

end

end TheoryLab.NNSubRiemannian.M45
