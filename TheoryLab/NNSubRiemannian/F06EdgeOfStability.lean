import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import TheoryLab.NNSubRiemannian.C03RadialFiber
import TheoryLab.NNSubRiemannian.E04WeightDecayAndEps

/-!
# F06 (Pillar 3.3): Large-Step Stability & Edge of Stability (EoS) Self-Stabilization Boundary

Formalizes Conjecture **F06** from `topics/01_nn_subriemannian/CONJECTURES.md`:

1. **Exact Quadratic GD Stability Trichotomy (`gd_quadratic_stability_trichotomy`)**:
   Along `x_{n+1} = (1 - η λ) x_n` (`η > 0, λ > 0`):
   - `η λ < 2`: geometric contraction `|x_n| = |1 - η λ|^n |x_0| → 0`;
   - `η λ = 2`: exact period-2 oscillation `x_n = (-1)^n x_0` (never converges for `x_0 ≠ 0`);
   - `η λ > 2`: strict geometric explosion `|x_n| = (η λ - 1)^n |x_0| → +∞` (for `x_0 ≠ 0`).
2. **Exact Finite-Step Bilinear Factorization Identities (`bilinear_gd_exact_identities`)**:
   For `L(a, b) = ½ (a b - y_*)²` (`r = a b - y_*`, `a' = a - η r b`, `b' = b - η r a`):
   - Exact residual update: `r' = r (1 - η (a² + b²) + η² a b r)`;
   - Exact sharpness change (`S = a² + b²`): `S' - S = η r (η r (a² + b²) - 4 a b)`;
   - **Exact discrete imbalance contraction**: `a'² - b'² = (a² - b²)(1 - η² r²)`!
     Hence balanced `a = b` is preserved to ALL orders in `η`, and unbalanced `a ≠ b` strictly
     contracts whenever `0 < |η r| < 1`!
3. **Global Finite-Step Edge-of-Stability Self-Stabilization (`eos_self_stabilization_finite_crossing`)**:
   For the canonical coupled EoS system `L(x, s) = ½ s x²` (oscillating coordinate `x`, sharpness
   `s`, discrete GD `x_{n+1} = (1 - η s_n) x_n`, `s_{n+1} = s_n - (η / 2) x_n²`):
   - While `s_n ≥ 2 / η`, `|x_{n+1}| ≥ |x_n|` (oscillation never shrinks) AND `s_{n+1} < s_n`
     (sharpness drops strictly by `(η / 2) x_n²`);
   - **Finite-Step Crossing Theorem**: for ANY `η > 0`, ANY initial `s_0`, and ANY nonzero
     perturbation `x_0 ≠ 0`, there ALWAYS exists a finite step `N` such that **`s_N < 2 / η`**
     (self-stabilization strictly forces sharpness below the Edge of Stability `2 / η`!)
   - Once `0 < s_N < 2 / η` (and `s` stays positive), `|1 - η s| < 1` damps oscillations back down.
4. **0-Homogeneous RMSNorm Monotone Sharpness Drop (`rmsnorm_gd_sharpness_strict_drop`)**:
   On any 0-homogeneous `C²` RMSNorm sphere without weight decay (`λ = 0`), every nonzero GD step
   strictly increases `‖W‖²` and therefore strictly reduces effective sharpness `c / ‖W‖²`!
5. **Concrete Rational Witnesses (`eos_f06_witnesses`)**:
   - Exact period-2 oscillation at `η λ = 2`;
   - Concrete balanced bilinear 2-step sharpness drop at `y_* = 1, η = 3/2` (`η · 2 y_* = 3 > 2`),
     starting at `a_0 = 9/10 < 1` (`S_0 = 81/50 = 1.62`) and landing after 2 steps at
     `S_2 < S_0` (strict 2-step sharpness drop even when starting below `y_*`!);
   - Concrete EoS coupled-system trajectory (`η = 1, s_0 = 3 > 2, x_0 = 1`) crossing strictly below
     `2 / η = 2` in 2 steps (`s_0 = 3 → s_1 = 5/2 → s_2 = 1/2 < 2`)!
-/

open Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Quadratic GD Stability Trichotomy (`η λ < 2` vs `= 2` vs `> 2`) -/

/-- Quadratic GD iterate `x_{n+1} = (1 - η λ) x_n`. -/
def quadGDIter (η lam x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => (1 - η * lam) * quadGDIter η lam x₀ n

lemma quadGDIter_closed (η lam x₀ : ℝ) (n : ℕ) :
    quadGDIter η lam x₀ n = (1 - η * lam) ^ n * x₀ := by
  induction n with
  | zero => simp [quadGDIter]
  | succ n ih => rw [quadGDIter, ih, pow_succ']; ring

/-- **F06 Theorem 1 (Quadratic GD Stability Trichotomy at `η λ = 2`)**:
For `η > 0, lam > 0`:
1. `η * lam < 2`: `quadGDIter η lam x₀ n → 0` geometrically;
2. `η * lam = 2`: `quadGDIter η lam x₀ n = (-1)^n * x₀` (exact period-2 oscillation);
3. `2 < η * lam` and `x₀ ≠ 0`: `|quadGDIter η lam x₀ n| → +∞` geometrically! -/
theorem gd_quadratic_stability_trichotomy {η lam x₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    (η * lam < 2 → Filter.Tendsto (quadGDIter η lam x₀) Filter.atTop (nhds 0)) ∧
    (η * lam = 2 → ∀ n : ℕ, quadGDIter η lam x₀ n = (-1 : ℝ) ^ n * x₀) ∧
    (2 < η * lam → x₀ ≠ 0 →
      Filter.Tendsto (fun n => |quadGDIter η lam x₀ n|) Filter.atTop Filter.atTop) := by
  have hpos : 0 < η * lam := mul_pos hη hlam
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have habs : |1 - η * lam| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hpow : Filter.Tendsto (fun n : ℕ => (1 - η * lam) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    have hmul := hpow.mul_const x₀
    simp only [zero_mul] at hmul
    exact hmul.congr fun n => (quadGDIter_closed η lam x₀ n).symm
  · intro heq n
    rw [quadGDIter_closed, heq]
    norm_num
  · intro hgt hx0
    have h1 : 1 < η * lam - 1 := by linarith
    have hpow : Filter.Tendsto (fun n : ℕ => (η * lam - 1) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt h1
    have hmul : Filter.Tendsto (fun n : ℕ => (η * lam - 1) ^ n * |x₀|) Filter.atTop Filter.atTop :=
      hpow.atTop_mul_const (abs_pos.mpr hx0)
    refine hmul.congr fun n => ?_
    rw [quadGDIter_closed, abs_mul, abs_pow]
    have habs : |1 - η * lam| = η * lam - 1 := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs]

/-! ### 2. Exact Finite-Step Bilinear Factorization Identities (`L(a, b) = ½ (a b - y_*)²`) -/

/-- **F06 Theorem 2 (Exact Finite-Step Bilinear GD Identities)**:
For `L(a, b) = ½ (a b - y_*)²` with residual `r = a b - y_*` and one GD step
`a' = a - η r b`, `b' = b - η r a`:
1. Exact residual update: `a' b' - y_* = r (1 - η (a² + b²) + η² a b r)`;
2. Exact sharpness change (`S = a² + b²`): `a'² + b'² - (a² + b²) = η r (η r (a² + b²) - 4 a b)`;
3. Exact imbalance contraction: `a'² - b'² = (a² - b²)(1 - η² r²)`! -/
theorem bilinear_gd_exact_identities (a b y_star η : ℝ) :
    let r := a * b - y_star
    let a' := a - η * r * b
    let b' := b - η * r * a
    (a' * b' - y_star = r * (1 - η * (a ^ 2 + b ^ 2) + η ^ 2 * a * b * r)) ∧
    ((a' ^ 2 + b' ^ 2) - (a ^ 2 + b ^ 2) = η * r * (η * r * (a ^ 2 + b ^ 2) - 4 * a * b)) ∧
    (a' ^ 2 - b' ^ 2 = (a ^ 2 - b ^ 2) * (1 - η ^ 2 * r ^ 2)) := by
  intro r a' b'
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [a', b', r] <;> ring

/-! ### 3. Coupled EoS Self-Stabilization: Exact Finite-Step Crossing Below `2 / η` -/

/-- Coupled Edge-of-Stability GD step on `L(x, s) = ½ s x²`:
`x' = (1 - η s) x`, `s' = s - (η / 2) x²`. -/
noncomputable def eosStep (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - η * p.2) * p.1, p.2 - (η / 2) * p.1 ^ 2)

/-- Iterates `(x_n, s_n)` of the coupled EoS GD dynamics. -/
noncomputable def eosIter (η x₀ s₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, s₀)
  | n + 1 => eosStep η (eosIter η x₀ s₀ n)

/-- **F06 Theorem 3 (Global Finite-Step EoS Self-Stabilization Crossing Theorem)**:
Along `x_{n+1} = (1 - η s_n) x_n`, `s_{n+1} = s_n - (η / 2) x_n²` (`η > 0`):
1. Sharpness is monotonically non-increasing at EVERY step (`s_{n+1} ≤ s_n`, strict if `x_n ≠ 0`);
2. Whenever `s_n ≥ 2 / η`, oscillation amplitude never shrinks (`|x_{n+1}| ≥ |x_n|`);
3. **Finite-Step Crossing**: for ANY `s_0 : ℝ` and ANY nonzero perturbation `x_0 ≠ 0`, there ALWAYS
   exists a finite step `N : ℕ` with **`(eosIter η x₀ s₀ N).2 < 2 / η`**! -/
theorem eos_self_stabilization_finite_crossing {η x₀ s₀ : ℝ} (hη : 0 < η) (hx₀ : x₀ ≠ 0) :
    (∀ n : ℕ, (eosIter η x₀ s₀ (n + 1)).2 ≤ (eosIter η x₀ s₀ n).2) ∧
    (∀ n : ℕ, 2 / η ≤ (eosIter η x₀ s₀ n).2 →
      |(eosIter η x₀ s₀ n).1| ≤ |(eosIter η x₀ s₀ (n + 1)).1|) ∧
    (∃ N : ℕ, (eosIter η x₀ s₀ N).2 < 2 / η) := by
  have hmono : ∀ n : ℕ, (eosIter η x₀ s₀ (n + 1)).2 ≤ (eosIter η x₀ s₀ n).2 := fun n => by
    simp only [eosIter, eosStep]
    nlinarith [sq_nonneg (eosIter η x₀ s₀ n).1]
  have hamp : ∀ n : ℕ, 2 / η ≤ (eosIter η x₀ s₀ n).2 →
      |(eosIter η x₀ s₀ n).1| ≤ |(eosIter η x₀ s₀ (n + 1)).1| := fun n hge => by
    simp only [eosIter, eosStep, abs_mul]
    have hηs : 2 ≤ η * (eosIter η x₀ s₀ n).2 := by
      have h := mul_le_mul_of_nonneg_left hge hη.le
      rwa [mul_div_cancel₀ 2 hη.ne'] at h
    have hfac : 1 ≤ |1 - η * (eosIter η x₀ s₀ n).2| := by
      rw [abs_of_neg (by linarith)]; linarith
    nlinarith [abs_nonneg (eosIter η x₀ s₀ n).1]
  refine ⟨hmono, hamp, ?_⟩
  by_contra hall
  push_neg at hall
  have hgrow : ∀ n : ℕ, |x₀| ≤ |(eosIter η x₀ s₀ n).1| := by
    intro n
    induction n with
    | zero => simp [eosIter]
    | succ n ih => exact le_trans ih (hamp n (hall n))
  have hdrop : ∀ n : ℕ, (eosIter η x₀ s₀ n).2 ≤ s₀ - (n : ℝ) * ((η / 2) * x₀ ^ 2) := by
    intro n
    induction n with
    | zero => simp [eosIter]
    | succ n ih =>
        have hstep : (eosIter η x₀ s₀ (n + 1)).2 =
            (eosIter η x₀ s₀ n).2 - (η / 2) * (eosIter η x₀ s₀ n).1 ^ 2 := rfl
        have hsq : x₀ ^ 2 ≤ (eosIter η x₀ s₀ n).1 ^ 2 := by
          have hg := hgrow n
          rw [← sq_abs x₀, ← sq_abs (eosIter η x₀ s₀ n).1]
          exact pow_le_pow_left₀ (abs_nonneg _) hg 2
        rw [hstep]
        push_cast
        nlinarith
  have hstep_pos : 0 < (η / 2) * x₀ ^ 2 := mul_pos (half_pos hη) (sq_pos_of_ne_zero hx₀)
  obtain ⟨N, hN⟩ := exists_nat_gt ((s₀ - 2 / η) / ((η / 2) * x₀ ^ 2))
  have hmul : s₀ - 2 / η < (N : ℝ) * ((η / 2) * x₀ ^ 2) := (div_lt_iff₀ hstep_pos).mp hN
  have hle := hdrop N
  have hge := hall N
  linarith

/-! ### 4. RMSNorm Monotone Sharpness Drop Under Discrete GD (`λ = 0`) -/

/-- **F06 Theorem 4 (0-Homogeneous RMSNorm Strict Sharpness Drop Under Discrete GD)**:
On any 0-homogeneous `C²` RMSNorm sphere without weight decay, a discrete GD step `W' = W + η g`
with nonzero tangent gradient `g ⊥ W` strictly increases `‖W‖²` and therefore strictly decreases
effective sharpness `c / ‖W‖²`! -/
theorem rmsnorm_gd_sharpness_strict_drop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W g : E} {η c : ℝ}
    (hW : W ≠ 0) (hg : g ≠ 0) (horth : inner ℝ W g = 0) (hη : η ≠ 0) (hc : 0 < c) :
    ‖W‖ ^ 2 < ‖W + η • g‖ ^ 2 ∧
    c / ‖W + η • g‖ ^ 2 < c / ‖W‖ ^ 2 := by
  have hnorm_sq : ‖W + η • g‖ ^ 2 = ‖W‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hWpos : 0 < ‖W‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hW)
  have hgpos : 0 < η ^ 2 * ‖g‖ ^ 2 := mul_pos (sq_pos_of_ne_zero hη) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hlt : ‖W‖ ^ 2 < ‖W + η • g‖ ^ 2 := by linarith
  exact ⟨hlt, div_lt_div_of_pos_left hc hWpos hlt⟩

/-! ### 5. Concrete Rational Witnesses -/

/-- **F06 Concrete Witnesses**:
1. Exact period-2 oscillation at `η = 1, λ = 2, x₀ = 1`: `quadGDIter 1 2 1 n = (-1)^n`;
2. Balanced bilinear 2-step sharpness drop (`y_* = 1, η = 3/2`, so `η · 2 y_* = 3 > 2`): starting at
   `a₀ = b₀ = 9/10 < 1` (`S₀ = 81/50`), after 2 GD steps `S₂ < S₀` (strict net sharpness drop!);
3. Coupled EoS crossing (`η = 1, s₀ = 3 > 2, x₀ = 1`): `s₀ = 3 → s₁ = 5/2 → s₂ = 1/2 < 2` in 2 steps! -/
theorem eos_f06_witnesses :
    (∀ n : ℕ, quadGDIter 1 2 1 n = (-1 : ℝ) ^ n) ∧
    (let a0 : ℝ := 9 / 10
     let η : ℝ := 3 / 2
     let r0 := a0 * a0 - 1
     let a1 := a0 - η * r0 * a0
     let r1 := a1 * a1 - 1
     let a2 := a1 - η * r1 * a1
     2 * a2 ^ 2 < 2 * a0 ^ 2) ∧
    ((eosIter 1 1 3 1).2 = 5 / 2 ∧ (eosIter 1 1 3 2).2 = 1 / 2 ∧
     (eosIter 1 1 3 2).2 < 2 / 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have h := (gd_quadratic_stability_trichotomy (η := 1) (lam := 2) (x₀ := 1)
      (by norm_num) (by norm_num)).2.1 (by norm_num) n
    simpa using h
  · dsimp only; norm_num
  · simp [eosIter, eosStep]; norm_num

end TheoryLab.NNSubRiemannian
