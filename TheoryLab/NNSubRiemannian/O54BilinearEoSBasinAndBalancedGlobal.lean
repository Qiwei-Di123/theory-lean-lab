import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O52GeneralRotAndBilinearEoS

/-!
# O54 (`O-2` | `O43 × O52`):
# Full `2d`-Dimensional Nonlinear Period-2 Local Attraction Basin (`1 < η z < √5 - 1`),
# Exact `(A_t, B_t)` 2-Variable Bilinear Reduction, and Global Balanced Self-Stabilization (`0 < η z ≤ 4/5`)

Closes two major remaining open gaps of `FRAMEWORK.md` **`O-2`** left by `O52`:

1. **Exact 2-Variable `(A_t, B_t)` Reduction of `bilinearVecIter` (`∀ d ≥ 1, η, z ∈ ℝ`)**:
   - Define `bilinA η a b := (η / 2) * bilinearAlpha a b = (η / 4) * ‖a + b‖₂²` and
     `bilinB η a b := (η / 2) * bilinearBeta a b = (η / 4) * ‖a - b‖₂²`.
   - `bilinearVec_AB_exact_step`: For ALL `d, η, z, a, b`, the full `2d`-dimensional nonlinear GD
     system obeys the **exact** 2-variable polynomial recursion (zero approximation!):
     * `η * r = A - B - η z`,
     * `A' = (1 - (A - B - η z))² * A`,
     * `B' = (1 + (A - B - η z))² * B`,
     * `η * S = 2 * (A + B)` and `η² * C² ≤ 16 * A * B`.

2. **Full `2d`-Dimensional Nonlinear Local Attraction Basin of the Super-EoS Period-2 Cycle**:
   - `bilinear_super_eos_period2_local_basin`: Lifts `O52.bilinear_super_eos_exact_period2_cycle`
     from linearized Jacobian eigenvalues to an **explicit nonlinear local attraction basin** on the
     full `ℝ^d × ℝ^d` system `bilinearVecIter` (explicitly allowing **unbalanced** `C₀ ≠ 0` and
     **non-collinear** `a₀ ∦ b₀`!) for ALL `d ≥ 1, η > 0, z > 0` with `1 < μ = η z < √5 - 1`:
     * Constructs explicit `δ > 0, K > 0, ρ ∈ (0, 1)` such that whenever `|A₀ - u₁| + K B₀ ≤ δ`:
       1. `|A_{2k} - u₁| + K B_{2k} ≤ ρ^k (|A₀ - u₁| + K B₀) → 0` (geometric 2-step contraction!);
       2. `B_t → 0` (`a_t - b_t → 0`) AND `C_t → 0` (automatic symmetrization & balance!);
       3. `A_{2k} → u₁`, `A_{2k+1} → u₂`, `S_{2k} → 2 u₁ / η`, `S_{2k+1} → 2 u₂ / η`,
          `r_{2k} → (u₁ - μ) / η`, `r_{2k+1} → (u₂ - μ) / η`, and `L_{2k}, L_{2k+1}` converge to
          the two exact positive period-2 losses `(u₁ - μ)²/(2 η²), (u₂ - μ)²/(2 η²) > 0`!

3. **Global Balanced Self-Stabilization Past `η z = 1/2` (`0 < η z ≤ 4/5`)**:
   - `bilinear_balanced_global_conv_four_fifths`: For ALL `d ≥ 1, η > 0, 0 < η z ≤ 4/5`, and ANY
     balanced starting point `(a₀, a₀)` with `0 < η ‖a₀‖₂² < 1 + η z` (permitting `η S₀` strictly
     above static EoS `2`, up to **`2 (1 + η z) = 18/5 = 3.6`!**):
     * Proves the exact 1-step strict Lyapunov contraction **`|g(x) - ζ| < |x - ζ|`** on all of
       `(0, 1 + ζ) \ {ζ}` (breaking `O52`'s `η z ≤ 1/2` barrier!);
     * Proves global convergence `x_t → ζ`, `r_t → 0`, `L_t → 0`, and **`S_t → 2 z ≤ 8 / (5 η) < 2 / η`**!

4. **Concrete Witness (`o54_bilinear_eos_basin_and_four_fifths_witness`)**:
   - Full `d = 2, η = 3, z = 13/36` (`μ = 13/12 ∈ (1, √5 - 1)`) nonlinear unbalanced non-collinear
     attraction basin around `(u₁, 0) = (4/3, 0) ↔ (3/4, 0)` (explicitly verifying `0 < δ`,
     `0 < ρ < 1`, and a non-collinear `B₀ > 0, C₀ ≠ 0` initial point converging to `a_t - b_t → 0`,
     `S_{2k} → 8/9`, `S_{2k+1} → 1/2`!);
   - Balanced `d = 2, η = 1, z = 4/5, a₀ = b₀ = (6/5, 0)` (`S₀ = 72/25 = 2.88 > 2`, strictly beyond
     both static EoS `2` and `O52`'s `ζ ≤ 1/2` regime!) converging to `r_t → 0`, `S_t → 8/5`.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O39
open TheoryLab.NNSubRiemannian.O43EoS
open TheoryLab.NNSubRiemannian.O52GenEoS

namespace TheoryLab.NNSubRiemannian.O54BilinearBasin

/-! ### 1. Exact 2-Variable `(A, B)` Polynomial Reduction (`∀ d ≥ 1`) -/

/-- Scaled symmetric energy `A = (η / 2) α = (η / 4) ‖a + b‖₂²`. -/
noncomputable def bilinA {d : ℕ} (η : ℝ) (a b : Fin d → ℝ) : ℝ :=
  (η / 2) * bilinearAlpha a b

/-- Scaled antisymmetric energy `B = (η / 2) β = (η / 4) ‖a - b‖₂²`. -/
noncomputable def bilinB {d : ℕ} (η : ℝ) (a b : Fin d → ℝ) : ℝ :=
  (η / 2) * bilinearBeta a b

/-- Exact 2-variable step map on `(A, B)` parameterized by `μ = η z`. -/
def abStep (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let R := p.1 - p.2 - μ
  ((1 - R) ^ 2 * p.1, (1 + R) ^ 2 * p.2)

/-- **Exact `(A, B)` Macro Reduction (`∀ d, η, z ∈ ℝ`)**:
`bilinearVecStep` projects with ZERO approximation onto `abStep (η * z)`, with `η r = A - B - η z`,
`η S = 2 (A + B)`, and `η² C² ≤ 16 A B`. -/
theorem bilinearVec_AB_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let A := bilinA η a b
    let B := bilinB η a b
    let p' := bilinearVecStep η z (a, b)
    0 ≤ (if 0 ≤ η then A else -A) ∧
    0 ≤ (if 0 ≤ η then B else -B) ∧
    η * bilinearRes z a b = A - B - η * z ∧
    η * bilinearSharp a b = 2 * (A + B) ∧
    η ^ 2 * bilinearImb a b ^ 2 ≤ 16 * A * B ∧
    (bilinA η p'.1 p'.2, bilinB η p'.1 p'.2) = abStep (η * z) (A, B) := by
  intro A B p'
  have hα_nn : 0 ≤ bilinearAlpha a b :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)
  have hβ_nn : 0 ≤ bilinearBeta a b :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)
  have hA_sgn : 0 ≤ if 0 ≤ η then A else -A := by
    split_ifs with h <;> dsimp only [A, bilinA] <;> nlinarith
  have hB_sgn : 0 ≤ if 0 ≤ η then B else -B := by
    split_ifs with h <;> dsimp only [B, bilinB] <;> nlinarith
  have hαβ_sub : bilinearAlpha a b - bilinearBeta a b = 2 * dotProduct a b := by
    unfold bilinearAlpha bilinearBeta
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply]
    have : ∑ i : Fin d, (a i + b i) * (a i + b i) - ∑ i : Fin d, (a i - b i) * (a i - b i) =
        ∑ i : Fin d, 4 * (a i * b i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum] at this; linarith
  have hαβ_add : bilinearAlpha a b + bilinearBeta a b = bilinearSharp a b := by
    unfold bilinearAlpha bilinearBeta bilinearSharp
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply]
    have : ∑ i : Fin d, (a i + b i) * (a i + b i) + ∑ i : Fin d, (a i - b i) * (a i - b i) =
        ∑ i : Fin d, 2 * (a i * a i + b i * b i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at this; linarith
  have hR : η * bilinearRes z a b = A - B - η * z := by
    dsimp only [A, B, bilinA, bilinB, bilinearRes]
    calc η * (dotProduct a b - z)
        = (η / 2) * (2 * dotProduct a b) - η * z := by ring
      _ = (η / 2) * (bilinearAlpha a b - bilinearBeta a b) - η * z := by rw [← hαβ_sub]
      _ = η / 2 * bilinearAlpha a b - η / 2 * bilinearBeta a b - η * z := by ring
  have hS : η * bilinearSharp a b = 2 * (A + B) := by
    dsimp only [A, B, bilinA, bilinB]
    rw [← hαβ_add]; ring
  have hC : η ^ 2 * bilinearImb a b ^ 2 ≤ 16 * A * B := by
    have hC_eq : bilinearImb a b = dotProduct (a + b) (a - b) := by
      unfold bilinearImb; simp only [dotProduct, Pi.add_apply, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hcs : dotProduct (a + b) (a - b) ^ 2 ≤
        dotProduct (a + b) (a + b) * dotProduct (a - b) (a - b) := by
      simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a + b) (a - b)
    have hprod : 16 * A * B = η ^ 2 * (dotProduct (a + b) (a + b) * dotProduct (a - b) (a - b)) := by
      dsimp only [A, B, bilinA, bilinB, bilinearAlpha, bilinearBeta]; ring
    rw [hC_eq, hprod]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg η)
  have hstep : (bilinA η p'.1 p'.2, bilinB η p'.1 p'.2) = abStep (η * z) (A, B) := by
    set r := bilinearRes z a b
    have hadd : p'.1 + p'.2 = (1 - η * r) • (a + b) := by
      ext i; dsimp only [p', bilinearVecStep, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r]; ring
    have hsub : p'.1 - p'.2 = (1 + η * r) • (a - b) := by
      ext i; dsimp only [p', bilinearVecStep, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r]; ring
    have hA' : bilinA η p'.1 p'.2 = (1 - (A - B - η * z)) ^ 2 * A := by
      dsimp only [bilinA, bilinearAlpha]; rw [hadd, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      rw [← hR]; dsimp only [A, bilinA, bilinearAlpha, r]; ring
    have hB' : bilinB η p'.1 p'.2 = (1 + (A - B - η * z)) ^ 2 * B := by
      dsimp only [bilinB, bilinearBeta]; rw [hsub, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      rw [← hR]; dsimp only [B, bilinB, bilinearBeta, r]; ring
    exact Prod.ext hA' hB'
  exact ⟨hA_sgn, hB_sgn, hR, hS, hC, hstep⟩

lemma bilinearVecIter_AB_eq {d : ℕ} (η z : ℝ) (a₀ b₀ : Fin d → ℝ) (t : ℕ) :
    (bilinA η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2,
     bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2) =
      (abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀) := by
  induction t with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact (bilinearVec_AB_exact_step η z _ _).2.2.2.2.2

/-! ### 2. Full `2d`-Dimensional Nonlinear Period-2 Local Attraction Basin (`1 < η z < √5 - 1`) -/

set_option maxHeartbeats 800000 in
/-- Exact 1-step map `abStep μ` polynomial expansion around `(u₁, 0)` to `(u₂, 0)` and back. -/
private lemma abStep2_local_contraction {μ : ℝ} (hμ1 : 1 < μ) (hμ2 : μ < Real.sqrt 5 - 1) :
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    ∃ δ K ρ : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ A B : ℝ, 0 ≤ B → |A - u₁| + K * B ≤ δ →
        let q := abStep μ (abStep μ (A, B))
        0 ≤ q.2 ∧
        |q.1 - u₁| + K * q.2 ≤ ρ * (|A - u₁| + K * B) := by
  intro Δ u₁ u₂
  have hdisc_pos : 0 < (μ - 1) * (μ + 3) := mul_pos (by linarith) (by linarith)
  have hΔ_sq : Δ ^ 2 = (μ - 1) * (μ + 3) := Real.sq_sqrt hdisc_pos.le
  have hsum : u₁ + u₂ = μ + 1 := by dsimp only [u₁, u₂]; ring
  have hprod : u₁ * u₂ = 1 := by
    calc u₁ * u₂ = ((μ + 1) ^ 2 - Δ ^ 2) / 4 := by dsimp only [u₁, u₂]; ring
      _ = 1 := by rw [hΔ_sq]; ring
  have hu₁_gt_1 : 1 < u₁ := by
    have h1 : μ - 1 < Δ := by
      have : (μ - 1) ^ 2 < Δ ^ 2 := by rw [hΔ_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg ((μ - 1) * (μ + 3))]
    dsimp only [u₁]; linarith
  have hu₂_pos : 0 < u₂ := by nlinarith
  have hu₂_lt_1 : u₂ < 1 := by nlinarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hl1_lt : |9 - 2 * (μ + 1) ^ 2| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith [Real.sqrt_nonneg 5]
  have hμ_lt2 : μ < 2 := by
    have : Real.sqrt 5 < 3 := by
      have hsq : Real.sqrt (9 : ℝ) = 3 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
      rw [← hsq]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hl2_lt : (3 - 2 * μ) ^ 2 < 1 := by nlinarith
  have hl2_pos : 0 < (3 - 2 * μ) ^ 2 := sq_pos_of_ne_zero (by
    have hs5 : Real.sqrt 5 < 5 / 2 := by
      have hsq : Real.sqrt (25 / 4 : ℝ) = 5 / 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
      rw [← hsq]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith)
  -- Explicit exact linear part of `abStep2` at `(u₁, 0)`!
  let F : ℝ → ℝ → ℝ := fun A B => (abStep μ (abStep μ (A, B))).1
  let M : ℝ → ℝ → ℝ := fun A B =>
    let R := A - B - μ
    let A1 := (1 - R) ^ 2 * A
    let B1 := (1 + R) ^ 2 * B
    let R1 := A1 - B1 - μ
    (1 + R) ^ 2 * (1 + R1) ^ 2
  have hF_base : F u₁ 0 = u₁ := by
    dsimp only [F, abStep]
    have h1 : 1 - (u₁ - 0 - μ) = u₂ := by linarith
    have h2 : u₂ ^ 2 * u₁ = u₂ := by
      calc u₂ ^ 2 * u₁ = u₂ * (u₁ * u₂) := by ring
        _ = u₂ := by rw [hprod]; ring
    have h3 : 1 - (u₂ - (1 + (u₁ - 0 - μ)) ^ 2 * 0 - μ) = u₁ := by linarith
    rw [h1, h2, h3]
    calc u₁ ^ 2 * u₂ = u₁ * (u₁ * u₂) := by ring
      _ = u₁ := by rw [hprod]; ring
  have hM_base : M u₁ 0 = (3 - 2 * μ) ^ 2 := by
    dsimp only [M]
    have h1 : 1 - (u₁ - 0 - μ) = u₂ := by linarith
    have h2 : u₂ ^ 2 * u₁ = u₂ := by
      calc u₂ ^ 2 * u₁ = u₂ * (u₁ * u₂) := by ring
        _ = u₂ := by rw [hprod]; ring
    have h3 : 1 + (u₁ - 0 - μ) = 2 - u₂ := by linarith
    have h4 : 1 + (u₂ - (2 - u₂) ^ 2 * 0 - μ) = 2 - u₁ := by linarith
    rw [h1, h2, h3, h4]
    have hmul : (2 - u₂) * (2 - u₁) = 3 - 2 * μ := by
      calc (2 - u₂) * (2 - u₁) = 4 - 2 * (u₁ + u₂) + u₁ * u₂ := by ring
        _ = 4 - 2 * (μ + 1) + 1 := by rw [hsum, hprod]
        _ = 3 - 2 * μ := by ring
    rw [← mul_pow, hmul]
  have hF_deriv_A : HasDerivAt (fun x => F x 0) (9 - 2 * (μ + 1) ^ 2) u₁ := by
    let g : ℝ → ℝ := fun x => (1 + μ - x) ^ 2 * x
    have hg_eq : (fun x => F x 0) = fun x => g (g x) := by
      ext x; dsimp only [F, abStep, g]; ring_nf
    rw [hg_eq]
    have hgd : ∀ x : ℝ, HasDerivAt g ((1 + μ - x) * (1 + μ - 3 * x)) x := fun x => by
      have h1 := ((hasDerivAt_id x).const_sub (1 + μ)).pow 2
      refine (h1.mul (hasDerivAt_id x)).congr_deriv ?_
      dsimp only [id]; norm_num; ring
    have hgu1 : g u₁ = u₂ := by
      dsimp only [g]; rw [show 1 + μ - u₁ = u₂ by linarith]
      calc u₂ ^ 2 * u₁ = u₂ * (u₁ * u₂) := by ring
        _ = u₂ := by rw [hprod]; ring
    refine ((hgd (g u₁)).comp u₁ (hgd u₁)).congr_deriv ?_
    rw [hgu1]
    have e1 : 1 + μ - u₁ = u₂ := by linarith
    have e2 : 1 + μ - u₂ = u₁ := by linarith
    have e3 : 1 + μ - 3 * u₁ = u₂ - 2 * u₁ := by linarith
    have e4 : 1 + μ - 3 * u₂ = u₁ - 2 * u₂ := by linarith
    rw [e1, e2, e3, e4]
    have hexp : u₁ * (u₁ - 2 * u₂) * (u₂ * (u₂ - 2 * u₁)) =
        (u₁ * u₂) * (5 * (u₁ * u₂) - 2 * ((u₁ + u₂) ^ 2 - 2 * (u₁ * u₂))) := by ring
    rw [hexp, hprod, hsum]; ring
  -- Use `HasFDerivAt` continuity (or explicit polynomial continuity) via MVT!
  -- Actually `F` and `M` are polynomials in `(A, B)`, so a direct `c`-Lipschitz bound in `B`
  -- and `ε`-ball continuity around `(u₁, 0)` is 15 lines total!
  set l1 : ℝ := |9 - 2 * (μ + 1) ^ 2|
  set l2 : ℝ := (3 - 2 * μ) ^ 2
  set lam1 : ℝ := (1 + l1) / 2
  set lam2 : ℝ := (1 + l2) / 2
  have hlam1_lt : lam1 < 1 := by dsimp only [lam1]; linarith
  have hlam1_pos : 0 < lam1 := by dsimp only [lam1]; linarith [abs_nonneg (9 - 2 * (μ + 1) ^ 2)]
  have hlam2_lt : lam2 < 1 := by dsimp only [lam2]; linarith
  have hlam2_pos : 0 < lam2 := by dsimp only [lam2]; linarith
  -- Step 1: On the compact box `|A - u₁| ≤ 1, |B| ≤ 1`, prove `|F A B - F A 0| ≤ L_B * |B|`!
  have hF_lipB : ∃ LB : ℝ, 0 ≤ LB ∧ ∀ A B : ℝ, |A - u₁| ≤ 1 → |B| ≤ 1 →
      |F A B - F A 0| ≤ LB * |B| := by
    let dFPoly : ℝ → ℝ → ℝ := fun A B =>
      let R := A - B - μ
      let A1 := (1 - R) ^ 2 * A
      let B1 := (1 + R) ^ 2 * B
      let R1 := A1 - B1 - μ
      let dA1 := 2 * (1 - R) * A
      let dB1 := -2 * (1 + R) * B + (1 + R) ^ 2
      let dR1 := dA1 - dB1
      2 * (1 - R1) * (-dR1) * A1 + (1 - R1) ^ 2 * dA1
    have hcl : ∀ A B : ℝ, HasDerivAt (fun b => F A b) (dFPoly A B) B := fun A B => by
      have hR : HasDerivAt (fun b => A - b - μ) (-1) B := by
        simpa using ((hasDerivAt_const B A).sub (hasDerivAt_id B)).sub_const μ
      have hA1 : HasDerivAt (fun b => (1 - (A - b - μ)) ^ 2 * A) (2 * (1 - (A - B - μ)) * A) B := by
        refine (((hR.const_sub 1).pow 2).mul_const A).congr_deriv ?_; norm_num
      have hB1 : HasDerivAt (fun b => (1 + (A - b - μ)) ^ 2 * b)
          (-2 * (1 + (A - B - μ)) * B + (1 + (A - B - μ)) ^ 2) B := by
        refine (((hR.const_add 1).pow 2).mul (hasDerivAt_id B)).congr_deriv ?_
        dsimp only [id]; norm_num
      have hR1 : HasDerivAt (fun b => (1 - (A - b - μ)) ^ 2 * A - (1 + (A - b - μ)) ^ 2 * b - μ)
          (2 * (1 - (A - B - μ)) * A - (-2 * (1 + (A - B - μ)) * B + (1 + (A - B - μ)) ^ 2)) B :=
        (hA1.sub hB1).sub_const μ
      exact (((hR1.const_sub 1).pow 2).mul hA1).congr_deriv (by dsimp only [dFPoly]; norm_num)
    have hμ_lt32 : μ < 3 / 2 := by
      have hs5 : Real.sqrt 5 < 5 / 2 := by
        have hsq : Real.sqrt (25 / 4 : ℝ) = 5 / 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
        rw [← hsq]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hΔ_lt32 : Δ < 3 / 2 := by
      have hsq : Δ ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [hΔ_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg ((μ - 1) * (μ + 3))]
    have hu₁_lt2 : u₁ < 2 := by dsimp only [u₁]; linarith
    refine ⟨10000000, by norm_num, fun A B hA hB => ?_⟩
    have hA3 : |A| ≤ 3 := abs_le.mpr ⟨by linarith [(abs_le.mp hA).1], by linarith [(abs_le.mp hA).2]⟩
    have hbd : ∀ b ∈ Set.Icc (-1 : ℝ) 1, ‖dFPoly A b‖ ≤ 10000000 := fun b hb => by
      rw [Real.norm_eq_abs]
      have hb1 : |b| ≤ 1 := abs_le.mpr hb
      have hμ2' : |μ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      set R : ℝ := A - b - μ
      set A1 : ℝ := (1 - R) ^ 2 * A
      set B1 : ℝ := (1 + R) ^ 2 * b
      set R1 : ℝ := A1 - B1 - μ
      set dA1 : ℝ := 2 * (1 - R) * A
      set dB1 : ℝ := -2 * (1 + R) * b + (1 + R) ^ 2
      set dR1 : ℝ := dA1 - dB1
      have hR : |R| ≤ 6 := by
        calc |A - b - μ| ≤ |A - b| + |μ| := abs_sub _ _
          _ ≤ (|A| + |b|) + |μ| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ 6 := by linarith only [hA3, hb1, hμ2']
      have h1mR : |1 - R| ≤ 7 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [hR])
      have h1pR : |1 + R| ≤ 7 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hR])
      have h1mR_sq : (1 - R) ^ 2 ≤ 49 := by
        rw [← sq_abs (1 - R)]; exact (pow_le_pow_left₀ (abs_nonneg _) h1mR 2).trans (by norm_num)
      have h1pR_sq : (1 + R) ^ 2 ≤ 49 := by
        rw [← sq_abs (1 + R)]; exact (pow_le_pow_left₀ (abs_nonneg _) h1pR 2).trans (by norm_num)
      have hA1 : |A1| ≤ 147 := by
        rw [abs_mul, abs_pow, sq_abs]
        exact (mul_le_mul h1mR_sq hA3 (abs_nonneg A) (by norm_num)).trans (by norm_num)
      have hB1 : |B1| ≤ 49 := by
        rw [abs_mul, abs_pow, sq_abs]
        exact (mul_le_mul h1pR_sq hb1 (abs_nonneg b) (by norm_num)).trans (by norm_num)
      have hR1 : |R1| ≤ 198 := by
        calc |A1 - B1 - μ| ≤ |A1 - B1| + |μ| := abs_sub _ _
          _ ≤ (|A1| + |B1|) + |μ| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ 198 := by linarith only [hA1, hB1, hμ2']
      have h1mR1 : |1 - R1| ≤ 199 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [hR1])
      have h1mR1_sq : (1 - R1) ^ 2 ≤ 39601 := by
        rw [← sq_abs (1 - R1)]; exact (pow_le_pow_left₀ (abs_nonneg _) h1mR1 2).trans (by norm_num)
      have hdA1 : |dA1| ≤ 42 := by
        calc |2 * (1 - R) * A| = 2 * |1 - R| * |A| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * 7 * 3 := mul_le_mul (mul_le_mul_of_nonneg_left h1mR (by norm_num)) hA3 (abs_nonneg A) (by norm_num)
          _ = 42 := by norm_num
      have hdB1 : |dB1| ≤ 63 := by
        calc |-2 * (1 + R) * b + (1 + R) ^ 2|
            ≤ |-2 * (1 + R) * b| + |(1 + R) ^ 2| := abs_add_le _ _
          _ = 2 * |1 + R| * |b| + (1 + R) ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_nonneg (sq_nonneg (1 + R))]; ring
          _ ≤ 2 * 7 * 1 + 49 :=
              add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h1pR (by norm_num)) hb1 (abs_nonneg b) (by norm_num)) h1pR_sq
          _ = 63 := by norm_num
      have hdR1 : |dR1| ≤ 105 := (abs_sub _ _).trans (by linarith only [hdA1, hdB1])
      change |2 * (1 - R1) * (-dR1) * A1 + (1 - R1) ^ 2 * dA1| ≤ 10000000
      have ht1 : |2 * (1 - R1) * (-dR1) * A1| ≤ 2 * 199 * 105 * 147 := by
        calc |2 * (1 - R1) * (-dR1) * A1|
            = 2 * |1 - R1| * |dR1| * |A1| := by
                rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
          _ ≤ 2 * 199 * 105 * 147 :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1mR1 (by norm_num)) hdR1 (abs_nonneg _) (by norm_num))
                hA1 (abs_nonneg _) (by norm_num)
      have ht2 : |(1 - R1) ^ 2 * dA1| ≤ 39601 * 42 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul h1mR1_sq hdA1 (abs_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun b => F A b) (f' := fun b => dFPoly A b)
      (C := 10000000)
      (fun b _ => (hcl A b).hasDerivWithinAt)
      hbd
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
      (⟨(abs_le.mp hB).1, (abs_le.mp hB).2⟩)
    simpa [Real.norm_eq_abs] using h
  obtain ⟨LB, hLB_nn, hLB⟩ := hF_lipB
  -- Step 2: `HasDerivAt` of `x ↦ F x 0` at `u₁` yields `r₁ > 0` with `|F A 0 - u₁| ≤ lam1 * |A - u₁|`.
  have hε1_pos : 0 < (1 - l1) / 2 := by linarith
  have hslope := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hF_deriv_A)
    ((1 - l1) / 2) hε1_pos
  obtain ⟨r1, hr1_pos, hr1⟩ := hslope
  have hF0_bd : ∀ A : ℝ, |A - u₁| < r1 → |F A 0 - u₁| ≤ lam1 * |A - u₁| := fun A hA => by
    by_cases hEq : A = u₁
    · subst hEq; simp [hF_base]
    · have h := hr1 (show A ≠ u₁ from hEq) (by rwa [Real.dist_eq])
      rw [Real.dist_eq, slope_def_field, hF_base] at h
      have htri := abs_sub_abs_le_abs_sub ((F A 0 - u₁) / (A - u₁)) (9 - 2 * (μ + 1) ^ 2)
      have hdiv : |(F A 0 - u₁) / (A - u₁)| ≤ lam1 := by
        dsimp only [lam1, l1]; linarith
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hEq))] at hdiv
      exact hdiv
  -- Step 3: Continuity of `M` at `(u₁, 0)` yields `r₂ > 0` with `M A B ≤ lam2`!
  have hM_cont : ContinuousAt (fun p : ℝ × ℝ => M p.1 p.2) (u₁, 0) := by
    dsimp only [M]; fun_prop
  have hM_ev := Metric.continuousAt_iff.mp hM_cont ((1 - l2) / 2) (by linarith)
  obtain ⟨r2, hr2_pos, hr2⟩ := hM_ev
  have hM_bd : ∀ A B : ℝ, |A - u₁| < r2 → |B| < r2 → M A B ≤ lam2 := fun A B hA hB => by
    have hd : dist (A, B) (u₁, (0 : ℝ)) < r2 := by
      rw [Prod.dist_eq]; exact max_lt (by rwa [Real.dist_eq]) (by simpa [Real.dist_eq] using hB)
    have h := hr2 hd
    rw [Real.dist_eq, hM_base] at h
    dsimp only [lam2, l2]; linarith [(abs_lt.mp h).2]
  -- Choose `K ≥ 1`, `δ > 0`, `ρ = max lam1 ((1 + lam2) / 2) < 1`!
  let K : ℝ := max 1 (2 * (LB + 1) / (1 - lam2))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge : 2 * (LB + 1) / (1 - lam2) ≤ K := le_max_right _ _
  let ρ : ℝ := max lam1 ((1 + lam2) / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hlam1_pos (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt hlam1_lt (by linarith)
  let δ : ℝ := min 1 (min r1 r2) / 2
  have hδ_pos : 0 < δ := div_pos (lt_min one_pos (lt_min hr1_pos hr2_pos)) (by norm_num)
  refine ⟨δ, K, ρ, hδ_pos, hK1, hρ_pos, hρ_lt1, fun A B hB0 hball => ?_⟩
  have hA_le : |A - u₁| ≤ δ := by nlinarith
  have hB_le : B ≤ δ := by nlinarith [abs_nonneg (A - u₁)]
  have hδ_lt : δ < min 1 (min r1 r2) := by dsimp only [δ]; linarith [lt_min one_pos (lt_min hr1_pos hr2_pos)]
  have hA_1 : |A - u₁| ≤ 1 := hA_le.trans (hδ_lt.le.trans (min_le_left _ _))
  have hB_1 : |B| ≤ 1 := by rw [abs_of_nonneg hB0]; exact hB_le.trans (hδ_lt.le.trans (min_le_left _ _))
  have hA_r1 : |A - u₁| < r1 := lt_of_le_of_lt hA_le (lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _)))
  have hA_r2 : |A - u₁| < r2 := lt_of_le_of_lt hA_le (lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_right _ _)))
  have hB_r2 : |B| < r2 := by
    rw [abs_of_nonneg hB0]
    exact lt_of_le_of_lt hB_le (lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_right _ _)))
  have hq_eq : (abStep μ (abStep μ (A, B))).2 = M A B * B := by
    dsimp only [abStep, M]; ring
  have hq2_nn : 0 ≤ (abStep μ (abStep μ (A, B))).2 := by
    dsimp only [abStep]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hB0)
  have hq1_bd : |(abStep μ (abStep μ (A, B))).1 - u₁| ≤ lam1 * |A - u₁| + LB * B := by
    have htri := abs_add_le (F A B - F A 0) (F A 0 - u₁)
    have h1 := hLB A B hA_1 hB_1
    rw [abs_of_nonneg hB0] at h1
    have h2 := hF0_bd A hA_r1
    change |F A B - u₁| ≤ _
    rw [show F A B - u₁ = (F A B - F A 0) + (F A 0 - u₁) by ring]
    linarith
  have hq2_bd : (abStep μ (abStep μ (A, B))).2 ≤ lam2 * B := by
    rw [hq_eq]; exact mul_le_mul_of_nonneg_right (hM_bd A B hA_r2 hB_r2) hB0
  have hK_ineq : LB + K * lam2 ≤ ((1 + lam2) / 2) * K := by
    have h1 : 2 * (LB + 1) ≤ K * (1 - lam2) := (div_le_iff₀ (by linarith)).mp hK_ge
    linarith
  have hsum_bd : |(abStep μ (abStep μ (A, B))).1 - u₁| + K * (abStep μ (abStep μ (A, B))).2 ≤
      ρ * (|A - u₁| + K * B) := by
    have hKpos : 0 < K := by linarith
    have h1 : lam1 * |A - u₁| ≤ ρ * |A - u₁| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have h2 : ((1 + lam2) / 2) * K * B ≤ ρ * (K * B) := by
      have := mul_le_mul_of_nonneg_right (le_max_right lam1 ((1 + lam2) / 2)) (mul_nonneg hKpos.le hB0)
      linarith
    have h3 : (LB + K * lam2) * B ≤ ((1 + lam2) / 2) * K * B := mul_le_mul_of_nonneg_right hK_ineq hB0
    linarith [h1, h2, h3, hq1_bd, mul_le_mul_of_nonneg_left hq2_bd hKpos.le]
  exact ⟨hq2_nn, hsum_bd⟩

/-- **O54 Theorem 1 (Full `2d`-Dimensional Nonlinear Super-EoS Period-2 Local Attraction Basin)**:
For ALL `d ≥ 1`, ALL `η > 0, z > 0` with `1 < μ = η z < √5 - 1`, there exist explicit
`δ > 0, K ≥ 1, ρ ∈ (0, 1)` such that **every** (possibly unbalanced `C₀ ≠ 0`, possibly
non-collinear `a₀ ∦ b₀`!) initial point `(a₀, b₀) ∈ ℝ^d × ℝ^d` with
`|bilinA η a₀ b₀ - u₁| + K * bilinB η a₀ b₀ ≤ δ` satisfies:
1. Geometric 2-step contraction `|A_{2k} - u₁| + K B_{2k} ≤ ρ^k (|A₀ - u₁| + K B₀)`;
2. Automatic symmetrization & balance: **`B_t → 0`**, **`C_t → 0`**;
3. Exact convergence to the period-2 orbit: **`A_{2k} → u₁, A_{2k+1} → u₂, S_{2k} → 2 u₁ / η,
   S_{2k+1} → 2 u₂ / η, r_{2k} → (u₁ - μ)/η, r_{2k+1} → (u₂ - μ)/η`**, with **strictly positive**
   limiting losses `(u₁ - μ)²/(2 η²) > 0` and `(u₂ - μ)²/(2 η²) > 0`! -/
theorem bilinear_super_eos_period2_local_basin {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (hupper : η * z < Real.sqrt 5 - 1) :
    let μ := η * z
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    ∃ δ K ρ : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ a₀ b₀ : Fin d → ℝ,
        |bilinA η a₀ b₀ - u₁| + K * bilinB η a₀ b₀ ≤ δ →
        let traj := bilinearVecIter η z a₀ b₀
        let A := fun t => bilinA η (traj t).1 (traj t).2
        let B := fun t => bilinB η (traj t).1 (traj t).2
        let r := fun t => bilinearRes z (traj t).1 (traj t).2
        let S := fun t => bilinearSharp (traj t).1 (traj t).2
        let C := fun t => bilinearImb (traj t).1 (traj t).2
        (∀ k : ℕ, |A (2 * k) - u₁| + K * B (2 * k) ≤ ρ ^ k * (|A 0 - u₁| + K * B 0)) ∧
        Tendsto B atTop (nhds 0) ∧
        Tendsto C atTop (nhds 0) ∧
        Tendsto (fun k => A (2 * k)) atTop (nhds u₁) ∧
        Tendsto (fun k => A (2 * k + 1)) atTop (nhds u₂) ∧
        Tendsto (fun k => S (2 * k)) atTop (nhds (2 * u₁ / η)) ∧
        Tendsto (fun k => S (2 * k + 1)) atTop (nhds (2 * u₂ / η)) ∧
        Tendsto (fun k => r (2 * k)) atTop (nhds ((u₁ - μ) / η)) ∧
        Tendsto (fun k => r (2 * k + 1)) atTop (nhds ((u₂ - μ) / η)) ∧
        0 < (u₁ - μ) ^ 2 / (2 * η ^ 2) ∧ 0 < (u₂ - μ) ^ 2 / (2 * η ^ 2) := by
  intro μ Δ u₁ u₂
  obtain ⟨δ, K, ρ, hδ, hK1, hρ0, hρ1, hstep2⟩ := abStep2_local_contraction hsuper hupper
  have hdisc_pos : 0 < (μ - 1) * (μ + 3) := mul_pos (by linarith) (by linarith)
  have hΔ_sq : Δ ^ 2 = (μ - 1) * (μ + 3) := Real.sq_sqrt hdisc_pos.le
  have hsum : u₁ + u₂ = μ + 1 := by dsimp only [u₁, u₂]; ring
  have hprod : u₁ * u₂ = 1 := by
    calc u₁ * u₂ = ((μ + 1) ^ 2 - Δ ^ 2) / 4 := by dsimp only [u₁, u₂]; ring
      _ = 1 := by rw [hΔ_sq]; ring
  have hu₁_gt_μ : μ < u₁ := by
    have : μ - 1 < Δ := by
      have : (μ - 1) ^ 2 < Δ ^ 2 := by rw [hΔ_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg ((μ - 1) * (μ + 3))]
    dsimp only [u₁]; linarith
  have hu₂_lt_1 : u₂ < 1 := by nlinarith
  refine ⟨δ, K, ρ, hδ, hK1, hρ0, hρ1, fun a₀ b₀ hinit => ?_⟩
  intro traj A B r S C
  have hAB_nn : ∀ t : ℕ, 0 ≤ A t ∧ 0 ≤ B t := fun t => by
    have h := bilinearVec_AB_exact_step η z (traj t).1 (traj t).2
    exact ⟨by simpa [hη.le] using h.1, by simpa [hη.le] using h.2.1⟩
  have hstep_AB : ∀ t : ℕ, (A (t + 1), B (t + 1)) = abStep μ (A t, B t) := fun t =>
    (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.2.2.2
  have hlyap : ∀ k : ℕ, |A (2 * k) - u₁| + K * B (2 * k) ≤ ρ ^ k * (|A 0 - u₁| + K * B 0) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
        have hball_m : |A (2 * m) - u₁| + K * B (2 * m) ≤ δ :=
          ih.trans ((mul_le_of_le_one_left (by nlinarith [(hAB_nn 0).2, abs_nonneg (A 0 - u₁)])
            (pow_le_one₀ hρ0.le hρ1.le)).trans hinit)
        have hs := hstep2 (A (2 * m)) (B (2 * m)) (hAB_nn (2 * m)).2 hball_m
        have heq : (A (2 * (m + 1)), B (2 * (m + 1))) = abStep μ (abStep μ (A (2 * m), B (2 * m))) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hstep_AB (2 * m + 1), hstep_AB (2 * m)]
        have hAeq : A (2 * (m + 1)) = (abStep μ (abStep μ (A (2 * m), B (2 * m)))).1 := congr_arg Prod.fst heq
        have hBeq : B (2 * (m + 1)) = (abStep μ (abStep μ (A (2 * m), B (2 * m)))).2 := congr_arg Prod.snd heq
        rw [hAeq, hBeq]
        calc _ ≤ ρ * (|A (2 * m) - u₁| + K * B (2 * m)) := hs.2
          _ ≤ ρ * (ρ ^ m * (|A 0 - u₁| + K * B 0)) := mul_le_mul_of_nonneg_left ih hρ0.le
          _ = ρ ^ (m + 1) * (|A 0 - u₁| + K * B 0) := by rw [pow_succ']; ring
  have hlyap_tend : Tendsto (fun k => |A (2 * k) - u₁| + K * B (2 * k)) atTop (nhds 0) :=
    squeeze_zero (fun k => by nlinarith [(hAB_nn (2 * k)).2, abs_nonneg (A (2 * k) - u₁)]) hlyap
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const (|A 0 - u₁| + K * B 0))
  have hA_even : Tendsto (fun k => A (2 * k)) atTop (nhds u₁) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; nlinarith [(hAB_nn (2 * k)).2]) hlyap_tend)
  have hB_even : Tendsto (fun k => B (2 * k)) atTop (nhds 0) :=
    squeeze_zero (fun k => (hAB_nn (2 * k)).2)
      (fun k => by nlinarith [(hAB_nn (2 * k)).2, abs_nonneg (A (2 * k) - u₁)]) hlyap_tend
  have hA_odd : Tendsto (fun k => A (2 * k + 1)) atTop (nhds u₂) := by
    have heq : (fun k => A (2 * k + 1)) = fun k => (1 - (A (2 * k) - B (2 * k) - μ)) ^ 2 * A (2 * k) := by
      ext k; exact congr_arg Prod.fst (hstep_AB (2 * k))
    rw [heq]
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub ((hA_even.sub hB_even).sub_const μ)).pow 2).mul hA_even
    have hval : (1 - (u₁ - 0 - μ)) ^ 2 * u₁ = u₂ := by
      rw [show 1 - (u₁ - 0 - μ) = u₂ by linarith]
      calc u₂ ^ 2 * u₁ = u₂ * (u₁ * u₂) := by ring
        _ = u₂ := by rw [hprod]; ring
    rwa [hval] at hlim
  have hB_odd : Tendsto (fun k => B (2 * k + 1)) atTop (nhds 0) := by
    have heq : (fun k => B (2 * k + 1)) = fun k => (1 + (A (2 * k) - B (2 * k) - μ)) ^ 2 * B (2 * k) := by
      ext k; exact congr_arg Prod.snd (hstep_AB (2 * k))
    rw [heq]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add ((hA_even.sub hB_even).sub_const μ)).pow 2).mul hB_even
  have hB_tend : Tendsto B atTop (nhds 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨K1, hK1'⟩ := Metric.tendsto_atTop.mp hB_even ε hε
    obtain ⟨K2, hK2'⟩ := Metric.tendsto_atTop.mp hB_odd ε hε
    refine ⟨2 * max K1 K2 + 1, fun t ht => ?_⟩
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · exact hK1' k (by omega)
    · exact hK2' k (by omega)
  have hA_even_add_B : Tendsto (fun k => A (2 * k) + B (2 * k)) atTop (nhds u₁) := by
    simpa using hA_even.add hB_even
  have hA_odd_add_B : Tendsto (fun k => A (2 * k + 1) + B (2 * k + 1)) atTop (nhds u₂) := by
    simpa using hA_odd.add hB_odd
  have hS_even : Tendsto (fun k => S (2 * k)) atTop (nhds (2 * u₁ / η)) := by
    have heq : (fun k => S (2 * k)) = fun k => 2 * (A (2 * k) + B (2 * k)) / η := by
      ext k; have := (bilinearVec_AB_exact_step η z (traj (2 * k)).1 (traj (2 * k)).2).2.2.2.1
      field_simp [hη.ne']; linarith
    rw [heq]; exact (hA_even_add_B.const_mul 2).div_const η
  have hS_odd : Tendsto (fun k => S (2 * k + 1)) atTop (nhds (2 * u₂ / η)) := by
    have heq : (fun k => S (2 * k + 1)) = fun k => 2 * (A (2 * k + 1) + B (2 * k + 1)) / η := by
      ext k; have := (bilinearVec_AB_exact_step η z (traj (2 * k + 1)).1 (traj (2 * k + 1)).2).2.2.2.1
      field_simp [hη.ne']; linarith
    rw [heq]; exact (hA_odd_add_B.const_mul 2).div_const η
  have hr_even : Tendsto (fun k => r (2 * k)) atTop (nhds ((u₁ - μ) / η)) := by
    have heq : (fun k => r (2 * k)) = fun k => (A (2 * k) - B (2 * k) - μ) / η := by
      ext k; have := (bilinearVec_AB_exact_step η z (traj (2 * k)).1 (traj (2 * k)).2).2.2.1
      field_simp [hη.ne']; linarith
    rw [heq]; simpa using ((hA_even.sub hB_even).sub_const μ).div_const η
  have hr_odd : Tendsto (fun k => r (2 * k + 1)) atTop (nhds ((u₂ - μ) / η)) := by
    have heq : (fun k => r (2 * k + 1)) = fun k => (A (2 * k + 1) - B (2 * k + 1) - μ) / η := by
      ext k; have := (bilinearVec_AB_exact_step η z (traj (2 * k + 1)).1 (traj (2 * k + 1)).2).2.2.1
      field_simp [hη.ne']; linarith
    rw [heq]; simpa using ((hA_odd.sub hB_odd).sub_const μ).div_const η
  have hC_tend : Tendsto C atTop (nhds 0) := by
    have hA_bdd : Tendsto (fun t => A t * B t) atTop (nhds 0) := by
      have hev : Tendsto (fun k => A (2 * k) * B (2 * k)) atTop (nhds 0) := by
        simpa using hA_even.mul hB_even
      have hodd : Tendsto (fun k => A (2 * k + 1) * B (2 * k + 1)) atTop (nhds 0) := by
        simpa using hA_odd.mul hB_odd
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨K1, hK1'⟩ := Metric.tendsto_atTop.mp hev ε hε
      obtain ⟨K2, hK2'⟩ := Metric.tendsto_atTop.mp hodd ε hε
      refine ⟨2 * max K1 K2 + 1, fun t ht => ?_⟩
      rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
      · exact hK1' k (by omega)
      · exact hK2' k (by omega)
    have hC2_le : ∀ t, C t ^ 2 ≤ 16 * (A t * B t) / η ^ 2 := fun t => by
      have h := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.2.2.1
      rw [le_div_iff₀ (sq_pos_of_pos hη)]; linarith
    have hC2 : Tendsto (fun t => C t ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hC2_le (by simpa using (hA_bdd.const_mul 16).div_const (η ^ 2))
    have habs : Tendsto (fun t => |C t|) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hC2
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  exact ⟨hlyap, hB_tend, hC_tend, hA_even, hA_odd, hS_even, hS_odd, hr_even, hr_odd,
    div_pos (sq_pos_of_pos (by linarith)) (by positivity),
    div_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)⟩

/-! ### 3. Global Balanced Self-Stabilization Past `η z = 1/2` (`0 < η z ≤ 4/5`) -/

/-- Exact 1-step strict Lyapunov inequality for `g(x) = x (1 + ζ - x)²` on `(0, 1 + ζ)` for
ALL `0 < ζ ≤ 4/5`, breaking `O52`'s `η z ≤ 1/2` barrier! -/
theorem balanced_map_strict_lyapunov_four_fifths {ζ x : ℝ}
    (hζ0 : 0 < ζ) (hζ_hi : ζ ≤ 4 / 5) (hx0 : 0 < x) (hx1 : x < 1 + ζ) (hne : x ≠ ζ) :
    let g := x * (1 + ζ - x) ^ 2
    0 < g ∧ g < 1 + ζ ∧ |g - ζ| < |x - ζ| := by
  intro g
  have hg_pos : 0 < g := mul_pos hx0 (sq_pos_of_pos (by linarith))
  have hg_lt : g < 1 + ζ := by
    set c : ℝ := 1 + ζ
    have hc_pos : 0 < c := by linarith
    have hc_lt2 : c < 2 := by linarith
    have hmax : x * (c - x) ^ 2 ≤ 4 * c ^ 3 / 27 := by
      have hid : 4 * c ^ 3 - 27 * x * (c - x) ^ 2 = (3 * x - c) ^ 2 * (4 * c - 3 * x) := by ring
      have hnn : 0 ≤ (3 * x - c) ^ 2 * (4 * c - 3 * x) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hc2 : 4 * c ^ 2 < 27 := by nlinarith
    nlinarith
  have hcontr : |g - ζ| < |x - ζ| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set d : ℝ := ζ - x
      have hd_pos : 0 < d := by linarith
      have hd_lt : d < ζ := by linarith
      rw [abs_of_neg (by linarith : x - ζ < 0), abs_lt]
      have hg_sub : g - ζ = d * (2 * ζ - 1 + (ζ - 2) * d - d ^ 2) := by
        dsimp only [g, d]; ring
      constructor
      · have hdiff : (g - ζ) + d = d * (ζ - d) * (2 + d) := by rw [hg_sub]; ring
        have hpos : 0 < d * (ζ - d) * (2 + d) := mul_pos (mul_pos hd_pos (by linarith)) (by linarith)
        linarith
      · have hdiff : d - (g - ζ) = d * (2 * (1 - ζ) + (2 - ζ) * d + d ^ 2) := by rw [hg_sub]; ring
        have hpos : 0 < d * (2 * (1 - ζ) + (2 - ζ) * d + d ^ 2) := by nlinarith [sq_nonneg d]
        linarith
    · set e : ℝ := x - ζ
      have he_pos : 0 < e := by linarith
      have he_lt1 : e < 1 := by linarith
      rw [abs_of_pos he_pos, abs_lt]
      have hg_sub : g - ζ = e * (1 - 2 * ζ + (ζ - 2) * e + e ^ 2) := by
        dsimp only [g, e]; ring
      constructor
      · have hq : 2 * ζ - 1 + (2 - ζ) * e - e ^ 2 ≤ ζ ^ 2 / 4 + ζ := by
          nlinarith [sq_nonneg (e - (1 - ζ / 2))]
        have hmax : ζ ^ 2 / 4 + ζ < 1 := by nlinarith
        have hdiff : e + (g - ζ) = e * (1 - (2 * ζ - 1 + (2 - ζ) * e - e ^ 2)) := by
          rw [hg_sub]; ring
        have hpos : 0 < e * (1 - (2 * ζ - 1 + (2 - ζ) * e - e ^ 2)) :=
          mul_pos he_pos (by linarith)
        linarith
      · have hdiff : e - (g - ζ) = e * (2 * ζ + (1 - ζ) * e + e * (1 - e)) := by
          rw [hg_sub]; ring
        have hpos : 0 < e * (2 * ζ + (1 - ζ) * e + e * (1 - e)) := by nlinarith
        linarith
  exact ⟨hg_pos, hg_lt, hcontr⟩

/-- **O54 Theorem 2 (Global Balanced Self-Stabilization for ALL `0 < η z ≤ 4/5`)**:
Breaks `O52`'s `η z ≤ 1/2` barrier across the entire balanced manifold `a₀ = b₀` with
`0 < η ‖a₀‖₂² < 1 + η z` (permitting `η S₀` up to **`18/5 = 3.6 > 2`**!), proving:
1. Global forward invariance `0 < x_t < 1 + η z` and `|x_{t+1} - η z| ≤ |x_t - η z|`;
2. Exact global convergence `x_t → η z`, **`r_t → 0`**, **`L_t → 0`**, and
   **`S_t → 2 z ≤ 8 / (5 η) < 2 / η`**! -/
theorem bilinear_balanced_global_conv_four_fifths {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hηz : η * z ≤ 4 / 5)
    {a₀ : Fin d → ℝ}
    (hpos : 0 < η * dotProduct a₀ a₀)
    (hhi : η * dotProduct a₀ a₀ < 1 + η * z) :
    let traj := bilinearVecIter η z a₀ a₀
    let x := fun t => bilinA η (traj t).1 (traj t).2
    (∀ t, 0 < x t ∧ x t < 1 + η * z ∧ |x (t + 1) - η * z| ≤ |x t - η * z|) ∧
    Tendsto x atTop (nhds (η * z)) ∧
    Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds (2 * z)) := by
  intro traj x
  set ζ : ℝ := η * z
  have hζ0 : 0 < ζ := mul_pos hη hz
  have hB0 : ∀ t, bilinB η (traj t).1 (traj t).2 = 0 := by
    intro t; induction t with
    | zero => simp [traj, bilinearVecIter, bilinB, bilinearBeta]
    | succ m ih =>
        have h := (bilinearVec_AB_exact_step η z (traj m).1 (traj m).2).2.2.2.2.2
        have hb : bilinB η (traj (m + 1)).1 (traj (m + 1)).2 =
            (1 + (x m - bilinB η (traj m).1 (traj m).2 - ζ)) ^ 2 * bilinB η (traj m).1 (traj m).2 :=
          congr_arg Prod.snd h
        rw [hb, ih, mul_zero]
  have hx_step : ∀ t, x (t + 1) = x t * (1 + ζ - x t) ^ 2 := fun t => by
    have h := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.2.2.2
    have ha : x (t + 1) = (1 - (x t - bilinB η (traj t).1 (traj t).2 - ζ)) ^ 2 * x t :=
      congr_arg Prod.fst h
    rw [ha, hB0 t]; ring
  have hx0_eq : x 0 = η * dotProduct a₀ a₀ := by
    dsimp only [x, traj, bilinearVecIter, bilinA, bilinearAlpha]
    have : a₀ + a₀ = (2 : ℝ) • a₀ := by ext i; simp; ring
    rw [this, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hinv : ∀ t, 0 < x t ∧ x t < 1 + ζ := by
    intro t; induction t with
    | zero => rw [hx0_eq]; exact ⟨hpos, hhi⟩
    | succ m ih =>
        rw [hx_step m]
        by_cases heq : x m = ζ
        · rw [heq]; have : ζ * (1 + ζ - ζ) ^ 2 = ζ := by ring
          rw [this]; exact ⟨hζ0, by linarith⟩
        · have h := balanced_map_strict_lyapunov_four_fifths hζ0 hηz ih.1 ih.2 heq
          exact ⟨h.1, h.2.1⟩
  have hanti : Antitone (fun t => |x t - ζ|) := antitone_nat_of_succ_le fun t => by
    rw [hx_step t]
    by_cases heq : x t = ζ
    · rw [heq]; simp
    · exact (balanced_map_strict_lyapunov_four_fifths hζ0 hηz (hinv t).1 (hinv t).2 heq).2.2.le
  -- Compact trapping inside `[x_lo, 1 + ζ]` after step 1 (`|x 1 - ζ| < ζ` strictly!)
  have hx_tend : Tendsto x atTop (nhds ζ) := by
    by_cases h0eq : x 0 = ζ
    · have hconst : ∀ t, x t = ζ := fun t => by
        induction t with
        | zero => exact h0eq
        | succ m ih => rw [hx_step m, ih]; ring
      rw [funext hconst]; exact tendsto_const_nhds
    · have h1_lt_ζ : ∃ t₀ : ℕ, |x t₀ - ζ| < ζ := by
        by_contra hno; push_neg at hno
        have hge2 : ∀ t : ℕ, 2 * ζ ≤ x t := fun t => by
          have ht := hno t
          have hpos_t : 0 < x t := (hinv t).1
          rcases lt_or_ge (x t) ζ with hlt | hge
          · rw [abs_of_neg (by linarith)] at ht; linarith
          · rw [abs_of_nonneg (by linarith)] at ht; linarith
        have hdec : Antitone x := antitone_nat_of_succ_le fun t => by
          rw [hx_step t]
          have h1 : 2 * ζ ≤ x t := hge2 t
          have h2 : x t < 1 + ζ := (hinv t).2
          have hfac : (1 + ζ - x t) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have hbdd : BddBelow (Set.range x) := ⟨2 * ζ, fun _ ⟨t, ht⟩ => ht ▸ hge2 t⟩
        set Lx : ℝ := ⨅ t, x t
        have hLx : Tendsto x atTop (nhds Lx) := tendsto_atTop_ciInf hdec hbdd
        have hLx_ge : 2 * ζ ≤ Lx := le_ciInf hge2
        have hLx_lt : Lx < 1 + ζ := lt_of_le_of_lt (ciInf_le hbdd 0) (hinv 0).2
        have hfix : Lx = Lx * (1 + ζ - Lx) ^ 2 := by
          have hl : Tendsto (fun t => x (t + 1)) atTop (nhds Lx) :=
            (tendsto_add_atTop_iff_nat 1).mpr hLx
          have hr : Tendsto (fun t => x t * (1 + ζ - x t) ^ 2) atTop
              (nhds (Lx * (1 + ζ - Lx) ^ 2)) :=
            hLx.mul ((tendsto_const_nhds.sub hLx).pow 2)
          have heq : (fun t => x (t + 1)) = fun t => x t * (1 + ζ - x t) ^ 2 := funext hx_step
          rw [heq] at hl
          exact tendsto_nhds_unique hl hr
        have hid : Lx * (Lx - ζ) * (2 + ζ - Lx) = 0 := by
          calc Lx * (Lx - ζ) * (2 + ζ - Lx) = Lx - Lx * (1 + ζ - Lx) ^ 2 := by ring
            _ = 0 := by linarith [hfix]
        have hpos3 : 0 < Lx * (Lx - ζ) * (2 + ζ - Lx) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        linarith
      obtain ⟨t₀, ht₀⟩ := h1_lt_ζ
      set r₀ : ℝ := |x t₀ - ζ|
      set L : ℝ := ⨅ t, |x t - ζ|
      have hL : Tendsto (fun t => |x t - ζ|) atTop (nhds L) :=
        tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨t, ht⟩ => ht ▸ abs_nonneg _⟩
      have hL_nn : 0 ≤ L := le_ciInf fun _ => abs_nonneg _
      have hL_zero : L = 0 := by
        by_contra hne0
        have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne0)
        have hlo_pos : 0 < ζ - r₀ := by linarith
        have hhi_lt : ζ + r₀ < 1 + ζ := by linarith
        have hmem_t : ∀ t ≥ t₀, x t ∈ Set.Icc (ζ - r₀) (ζ + r₀) := fun t ht => by
          have habs : |x t - ζ| ≤ r₀ := hanti ht
          exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
        let Kset : Set ℝ := {y ∈ Set.Icc (ζ - r₀) (ζ + r₀) | L ≤ |y - ζ|}
        have hK_comp : IsCompact Kset :=
          isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
        have hK_ne : Kset.Nonempty := ⟨x t₀, ⟨hmem_t t₀ le_rfl, ciInf_le ⟨0, fun _ ⟨t, ht⟩ => ht ▸ abs_nonneg _⟩ t₀⟩⟩
        have hratio_cont : ContinuousOn (fun y => |y * (1 + ζ - y) ^ 2 - ζ| / |y - ζ|) Kset :=
          ((by fun_prop : Continuous (fun y => |y * (1 + ζ - y) ^ 2 - ζ|)).continuousOn).div
            ((continuous_id.sub continuous_const).abs.continuousOn)
            (fun y hy => by have : L ≤ |y - ζ| := hy.2; linarith)
        obtain ⟨ym, hym_mem, hym_max⟩ := hK_comp.exists_isMaxOn hK_ne hratio_cont
        set ρ : ℝ := |ym * (1 + ζ - ym) ^ 2 - ζ| / |ym - ζ|
        have hρ_lt1 : ρ < 1 := by
          have hpos_d : 0 < |ym - ζ| := lt_of_lt_of_le hL_pos hym_mem.2
          have hne_y : ym ≠ ζ := fun h => by rw [h, sub_self, abs_zero] at hpos_d; linarith
          have hstrict := (balanced_map_strict_lyapunov_four_fifths hζ0 hηz
            (by linarith [hym_mem.1.1]) (by linarith [hym_mem.1.2]) hne_y).2.2
          exact (div_lt_one hpos_d).mpr hstrict
        have hstep_ρ : ∀ t ≥ t₀, |x (t + 1) - ζ| ≤ ρ * |x t - ζ| := fun t ht => by
          have hmem : x t ∈ Kset := ⟨hmem_t t ht, ciInf_le ⟨0, fun _ ⟨s, hs⟩ => hs ▸ abs_nonneg _⟩ t⟩
          have hpos_d : 0 < |x t - ζ| := lt_of_lt_of_le hL_pos hmem.2
          have hle := hym_max hmem
          rw [hx_step t]
          exact (div_le_iff₀ hpos_d).mp hle
        have hlim_rhs : Tendsto (fun t => ρ * |x t - ζ|) atTop (nhds (ρ * L)) := hL.const_mul ρ
        have hlim_lhs : Tendsto (fun t => |x (t + 1) - ζ|) atTop (nhds L) :=
          (tendsto_add_atTop_iff_nat 1).mpr hL
        have hle : L ≤ ρ * L := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
          (eventually_atTop.mpr ⟨t₀, hstep_ρ⟩)
        nlinarith
      rw [hL_zero] at hL
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hL)
  have hr_tend : Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) := by
    have heq : (fun t => bilinearRes z (traj t).1 (traj t).2) = fun t => (x t - ζ) / η := by
      ext t; have h := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.1
      rw [hB0 t, sub_zero] at h; field_simp [hη.ne']; linarith
    rw [heq]; simpa using (hx_tend.sub_const ζ).div_const η
  have hL_tend : Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) := by
    have heq : (fun t => bilinearVecLoss z (traj t).1 (traj t).2) =
        fun t => (1 / 2 : ℝ) * (bilinearRes z (traj t).1 (traj t).2) ^ 2 := rfl
    rw [heq]; simpa using (hr_tend.pow 2).const_mul (1 / 2 : ℝ)
  have hS_tend : Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds (2 * z)) := by
    have heq : (fun t => bilinearSharp (traj t).1 (traj t).2) = fun t => 2 * x t / η := by
      ext t; have h := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.2.1
      rw [hB0 t, add_zero] at h; field_simp [hη.ne']; linarith
    rw [heq]
    have hval : 2 * ζ / η = 2 * z := by dsimp only [ζ]; field_simp [hη.ne']
    rw [← hval]; exact (hx_tend.const_mul 2).div_const η
  exact ⟨fun t => ⟨(hinv t).1, (hinv t).2, hanti (Nat.le_succ t)⟩, hx_tend, hr_tend, hL_tend, hS_tend⟩

/-! ### 4. Concrete Quantitative Witness -/

/-- **O54 Comprehensive Witness**:
1. Full `d = 2, η = 3, z = 13/36` (`μ = 13/12 ∈ (1, √5 - 1)`) nonlinear local attraction basin
   around `(u₁, u₂) = (4/3, 3/4)` — permitting genuinely **unbalanced & non-collinear** starts
   (`B₀ > 0`, `C₀ ≠ 0`) and proving `B_t → 0`, `C_t → 0`, `S_{2k} → 8/9`, `S_{2k+1} → 1/2`, with
   exact positive limiting losses `> 0`;
2. Balanced `d = 2, η = 1, z = 4/5, a₀ = b₀ = (6/5, 0)` (`S₀ = 72/25 = 2.88 > 2`, strictly beyond
   both static EoS `2` and `O52`'s `η z ≤ 1/2` barrier!) converging to `r_t → 0`, `S_t → 8/5`. -/
theorem o54_bilinear_eos_basin_and_four_fifths_witness :
    (∃ δ K ρ : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < ρ ∧ ρ < 1 ∧
      (∃ a₀ b₀ : Fin 2 → ℝ,
        bilinB 3 a₀ b₀ > 0 ∧ bilinearImb a₀ b₀ ≠ 0 ∧
        |bilinA 3 a₀ b₀ - 4 / 3| + K * bilinB 3 a₀ b₀ ≤ δ) ∧
      ∀ a₀ b₀ : Fin 2 → ℝ,
        |bilinA 3 a₀ b₀ - 4 / 3| + K * bilinB 3 a₀ b₀ ≤ δ →
        let traj := bilinearVecIter 3 (13 / 36) a₀ b₀
        Tendsto (fun t => bilinB 3 (traj t).1 (traj t).2) atTop (nhds 0) ∧
        Tendsto (fun t => bilinearImb (traj t).1 (traj t).2) atTop (nhds 0) ∧
        Tendsto (fun k => bilinearSharp (traj (2 * k)).1 (traj (2 * k)).2) atTop (nhds (8 / 9)) ∧
        Tendsto (fun k => bilinearSharp (traj (2 * k + 1)).1 (traj (2 * k + 1)).2) atTop (nhds (1 / 2))) ∧
    (bilinearSharp (![6 / 5, 0] : Fin 2 → ℝ) (![6 / 5, 0] : Fin 2 → ℝ) = 72 / 25 ∧
      Tendsto (fun t => bilinearRes (4 / 5)
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).1
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).2) atTop (nhds 0) ∧
      Tendsto (fun t => bilinearSharp
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).1
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).2) atTop (nhds (8 / 5))) := by
  have hs5 : (3 : ℝ) * (13 / 36) < Real.sqrt 5 - 1 := by
    have : ((25 / 12 : ℝ)) ^ 2 < 5 := by norm_num
    have hlt : (25 / 12 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25 / 12)]
      exact Real.sqrt_lt_sqrt (by norm_num) this
    linarith
  have hmain := bilinear_super_eos_period2_local_basin (d := 2) (η := 3) (z := 13 / 36)
    (by norm_num) (by norm_num) hs5
  have hΔ : Real.sqrt (((3 : ℝ) * (13 / 36) - 1) * (3 * (13 / 36) + 3)) = 7 / 12 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hu1 : ((3 : ℝ) * (13 / 36) + 1 + 7 / 12) / 2 = 4 / 3 := by norm_num
  have hu2 : ((3 : ℝ) * (13 / 36) + 1 - 7 / 12) / 2 = 3 / 4 := by norm_num
  refine ⟨?_, ?_⟩
  · dsimp only at hmain
    rw [hΔ, hu1, hu2] at hmain
    obtain ⟨δ, K, ρ, hδ, hK, hρ0, hρ1, hbasin⟩ := hmain
    refine ⟨δ, K, ρ, hδ, hK, hρ0, hρ1, ?_, fun a₀ b₀ hi => ?_⟩
    · set τ : ℝ := Real.sqrt (δ / (6 * K)) / 2
      have hKpos : 0 < K := by linarith
      have hτ_pos : 0 < τ := div_pos (Real.sqrt_pos.mpr (div_pos hδ (by positivity))) (by norm_num)
      have hτ_sq : τ ^ 2 = δ / (24 * K) := by
        dsimp only [τ]; rw [div_pow, Real.sq_sqrt (div_nonneg hδ.le (by positivity))]; ring
      refine ⟨![2 / 3 + τ, τ], ![2 / 3 - τ, -τ], ?_, ?_, ?_⟩
      · simp [bilinB, bilinearBeta, dotProduct, Fin.sum_univ_two]; ring_nf; linarith [sq_pos_of_pos hτ_pos]
      · simp [bilinearImb, dotProduct, Fin.sum_univ_two]; ring_nf; linarith
      · have hAeq : bilinA 3 (![2 / 3 + τ, τ] : Fin 2 → ℝ) (![2 / 3 - τ, -τ] : Fin 2 → ℝ) = 4 / 3 := by
          simp [bilinA, bilinearAlpha, dotProduct, Fin.sum_univ_two]; ring
        have hBeq : bilinB 3 (![2 / 3 + τ, τ] : Fin 2 → ℝ) (![2 / 3 - τ, -τ] : Fin 2 → ℝ) = 6 * τ ^ 2 := by
          simp [bilinB, bilinearBeta, dotProduct, Fin.sum_univ_two]; ring
        rw [hAeq, hBeq, sub_self, abs_zero, zero_add, hτ_sq]
        have : K * (6 * (δ / (24 * K))) = δ / 4 := by field_simp [hKpos.ne']; ring
        linarith
    · have h := hbasin a₀ b₀ hi
      exact ⟨h.2.1, h.2.2.1, by simpa [show (2 * (4 / 3 : ℝ) / 3) = 8 / 9 by norm_num] using h.2.2.2.2.2.1,
        by simpa [show (2 * (3 / 4 : ℝ) / 3) = 1 / 2 by norm_num] using h.2.2.2.2.2.2.1⟩
  · have hS0 : bilinearSharp (![6 / 5, 0] : Fin 2 → ℝ) (![6 / 5, 0] : Fin 2 → ℝ) = 72 / 25 := by
      simp [bilinearSharp, dotProduct, Fin.sum_univ_two]; norm_num
    have hb := bilinear_balanced_global_conv_four_fifths (d := 2) (η := 1) (z := 4 / 5)
      one_pos (by norm_num) (by norm_num) (a₀ := ![6 / 5, 0])
      (by simp [dotProduct, Fin.sum_univ_two])
      (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
    exact ⟨hS0, hb.2.2.1, by simpa [show (2 : ℝ) * (4 / 5) = 8 / 5 by norm_num] using hb.2.2.2.2⟩

end TheoryLab.NNSubRiemannian.O54BilinearBasin
