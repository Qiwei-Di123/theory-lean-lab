import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# A45 (`A-11` | New Level-2 Frontier: Approximation Theory, Barron Spaces & Depth-Rate Separations):
# Maurey–Barron `O(1/m)` Rate, Kolmogorov `m`-Width, Yarotsky `4^{-(K+1)}` ReLU Depth Separation,
# Bernstein Rates & Chebyshev Polynomial-Activation Obstruction

Opens the brand-new **`A-11` Universal Approximation, Barron Spaces & Depth-Rate Separations**
frontier in `FRAMEWORK.md` (**212th Lean file in `TheoryLab`!**), unifying Barron (1993) / Maurey,
Kolmogorov `m`-width / Walsh parities, Yarotsky (2017) exponential-depth ReLU approximation,
Bernstein (1912) / Popoviciu quantitative Weierstrass, and Chebyshev equioscillation:

1. **`maurey_barron_and_kolmogorov_width`**:
   - **Exact Finite-Alphabet Maurey–Barron Variance Identity & Dimension-Free `O(1/m)` Existence**
     in ANY real inner product space `E`: for any probability distribution `p` over atoms
     `g : Ω → E` with `‖g ω‖ ≤ B` and `f = ∑ p ω • g ω`, the `m`-atom equal-weight empirical mean
     has exact variance `(1/m) (∑ p ω ‖g ω‖² - ‖f‖²) ≤ (B² - ‖f‖²)/m ≤ B²/m`, hence there
     **exists** `s : Fin m → Ω` with `‖avg s - f‖² ≤ (B² - ‖f‖²)/m ≤ B²/m` (zero dimension `d`!).
   - **Rahimi–Recht Random-Feature Kernel Monte Carlo Bound**: exact `≤ (B⁴ - K²)/m ≤ B⁴/m`
     corollary on `E = ℝ`.
   - **Exact Kolmogorov `m`-Width / Curse-of-Dimensionality Lower Bound** in ANY `E`: for ANY
     orthonormal family `e : Fin N → E` and ANY `m`-element orthonormal basis `v : Fin m → E`
     (`m < N`), Bessel's inequality forces `∑ i, ‖e i - proj (e i)‖² ≥ N - m`, hence there
     **exists** `i` with `‖e i - ∑ r, c r • v r‖² ≥ 1 - m / N` for ALL coefficient vectors `c`!
   - **Concrete `2^d` Walsh–Parity Instantiation** on `EuclideanSpace ℝ (Fin d → Bool)`:
     `walshBasis d` is exactly orthonormal, forcing worst-case `L²` error **`≥ 1 - m / 2^d`**
     for ANY `m`-feature linear subspace!

2. **`yarotsky_exponential_depth_and_shallow_lower_bound`**:
   - **Exact 3-ReLU Tent Map & Yarotsky `x²` Approximation** `yarotskySq K x`: proved via the
     exact self-similar error recurrence `e_{K+1}(x) = (1/4) e_K(tent x)`, giving for ALL `K : ℕ`
     and ALL `x ∈ [0, 1]`: `0 ≤ yarotskySq K x - x² ≤ 1 / 4^(K + 1)`, exact attainment `= 1/4^(K+1)`
     at `x = 1 / 2^(K + 1)`, and exact dyadic interpolation at every `j / 2^K`!
   - **Exact Yarotsky Multiplication Primitive** on `[-1, 1]²`: `|yarotskyMul K x y - x * y| ≤ 1/4^(K+1)`
     (sign-matched cancellation preserves the `4^{-(K+1)}` constant!).
   - **Exact Shallow Width Lower Bound (`Ω(1/(m+1)²)` for `x²`)**: ANY continuous piecewise-linear
     function with `M` affine intervals — and specifically ANY 1-hidden-layer ReLU network
     `c + w₀ x + ∑ r : Fin m, a r * relu (x - b r)` with `m` arbitrary knots — suffers
     `∃ x ∈ [0, 1], 1 / (8 (m + 1)²) ≤ |h x - x²|` (exponential `O(log(1/ε))` vs `Ω(ε^{-1/2})`
     depth separation!).
   - **Exact 1-Hidden-Layer ReLU Expressivity**: telescoping slope-change representation reproduces
     ANY continuous piecewise-linear interpolant on arbitrary strictly increasing knots `t : Fin (M+1) → ℝ`.

3. **`bernstein_rate_and_chebyshev_polynomial_obstruction`**:
   - **Exact Bernstein Moments & Quantitative Weierstrass Rates** (all `n ≥ 1`):
     `bernstein n 1 x = 1`, `bernstein n id x = x`, `bernstein n (· - x)² x = x(1-x)/n`,
     Popoviciu Lipschitz rate `|B_n f(x) - f(x)| ≤ L √(x(1-x)/n) ≤ L / (2√n)`, and
     `C²` quadratic-envelope rate `≤ M x(1-x)/(2n) ≤ M/(8n)`.
   - **Exact Chebyshev Equioscillation & Monic Minimal-Deviation Theorem** (all `D : ℕ`):
     custom `chebPoly : ℕ → Polynomial ℝ` with `(chebPoly n).eval (cos θ) = cos (n θ)`,
     `natDegree = n`, `leadingCoeff = 2^(n-1)`, IVT alternating-root proof that EVERY `p` of
     degree `≤ D` satisfies `∃ j : Fin (D+2), 1 ≤ |p(cos(jπ/(D+1))) - cos(jπ)|`, exact monic
     `≥ 1/2^D` deviation with equality attained by `X^(D+1) - 2^{-D} chebPoly (D+1)`, and
     **width-independent polynomial-activation impossibility** (`≥ 1` error on `T_{D+1}` for ANY
     width `m` and degrees `k_r ≤ D`!).

4. **`approx_barron_yarotsky_a45_witness`**:
   - Concrete witnesses for Maurey–Barron (`1/4`), `d = 2` Walsh Kolmogorov width (`3/4`),
     Yarotsky `K = 3` (`≤ 1/256`, exact `= 1/256` at `1/16`, exact `1/4` at `1/2`), shallow `m = 3`
     ReLU lower bound (`≥ 1/128`), Bernstein `n = 4` on `x²` (`= 1/16`), and Chebyshev `D = 2`
     (`≥ 1/4`, exact equality at `(3/4) X`).
-/

open BigOperators Polynomial

universe u v

namespace TheoryLab.NNSubRiemannian.A45

open scoped RealInnerProductSpace Classical

noncomputable section

/-! ### Part 1: Maurey–Barron Dimension-Free `O(1/m)` Rate & Kolmogorov `m`-Width Lower Bound -/

/-- Normalized Walsh–parity basis vector `χ_S(x) = (-1)^{⟨S, x⟩} / √(2^d)` in
`EuclideanSpace ℝ (Fin d → Bool)`. -/
def walshBasis (d : ℕ) (S : Fin d → Bool) : EuclideanSpace ℝ (Fin d → Bool) :=
  WithLp.equiv 2 ((Fin d → Bool) → ℝ) |>.symm fun x =>
    (∏ j : Fin d, if S j && x j then (-1 : ℝ) else 1) / Real.sqrt ((2 : ℝ) ^ d)

private lemma walshBasis_orthonormal (d : ℕ) (S T : Fin d → Bool) :
    ⟪walshBasis d S, walshBasis d T⟫ = if S = T then 1 else 0 := by
  have hinner : ⟪walshBasis d S, walshBasis d T⟫ =
      (∑ x : Fin d → Bool,
        ∏ j : Fin d, if xor (S j) (T j) && x j then (-1 : ℝ) else 1) / (2 : ℝ) ^ d := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, walshBasis]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((∏ j : Fin d, if T j && x j then (-1 : ℝ) else 1) / Real.sqrt ((2 : ℝ) ^ d)) *
        ((∏ j : Fin d, if S j && x j then (-1 : ℝ) else 1) / Real.sqrt ((2 : ℝ) ^ d)) = _
    have hsq : Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt ((2 : ℝ) ^ d) = (2 : ℝ) ^ d :=
      Real.mul_self_sqrt (by positivity)
    rw [div_mul_div_comm, hsq, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases S j <;> cases T j <;> cases x j <;> norm_num
  rw [hinner]
  have hprod :
      ∑ x : Fin d → Bool, ∏ j : Fin d, (if xor (S j) (T j) && x j then (-1 : ℝ) else 1) =
        ∏ j : Fin d, ∑ b : Bool, (if xor (S j) (T j) && b then (-1 : ℝ) else 1) := by
    exact (Fintype.prod_sum (fun j b => if xor (S j) (T j) && b then (-1 : ℝ) else 1)).symm
  rw [hprod]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, Bool.xor_self, Bool.false_and, Bool.false_eq_true, Finset.sum_const,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact div_self (by positivity)
  · simp only [hST, ↓reduceIte]
    have ⟨j₀, hj₀⟩ : ∃ j : Fin d, S j ≠ T j := by
      by_contra hall; push_neg at hall; exact hST (funext hall)
    have hzero : ∑ b : Bool, (if xor (S j₀) (T j₀) && b then (-1 : ℝ) else 1) = 0 := by
      rw [Fintype.sum_bool]
      cases h1 : S j₀ <;> cases h2 : T j₀ <;> simp_all
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, zero_div]

private lemma bessel_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (e : Fin N → E) (horth : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0) (v : E) :
    ∑ i : Fin N, ⟪v, e i⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
  let p : E := ∑ i : Fin N, ⟪v, e i⟫ • e i
  have hnn : 0 ≤ ‖v - p‖ ^ 2 := sq_nonneg _
  have hcross : ⟪v, p⟫ = ∑ i : Fin N, ⟪v, e i⟫ ^ 2 := by
    simp only [p, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpp : ⟪p, p⟫ = ∑ i : Fin N, ⟪v, e i⟫ ^ 2 := by
    simp only [p, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [norm_sub_sq_real, hcross, ← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq p, hpp] at hnn
  rw [← real_inner_self_eq_norm_sq v]
  linarith

private lemma maurey_barron_core {Ω : Type u} {E : Type v} [Fintype Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (g : Ω → E) (B : ℝ) (_hB : 0 ≤ B) (hg_bdd : ∀ ω, ‖g ω‖ ≤ B)
    (m : ℕ) (hm : 1 ≤ m) :
    let f : E := ∑ ω : Ω, p ω • g ω
    let w : (Fin m → Ω) → ℝ := fun s => ∏ j : Fin m, p (s j)
    let avg : (Fin m → Ω) → E := fun s => (1 / (m : ℝ)) • ∑ j : Fin m, g (s j)
    (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 =
        (1 / (m : ℝ)) * ((∑ ω : Ω, p ω * ‖g ω‖ ^ 2) - ‖f‖ ^ 2)) ∧
    (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ)) ∧
    (∃ s : Fin m → Ω, ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) ∧
      ‖avg s - f‖ ^ 2 ≤ B ^ 2 / (m : ℝ)) := by
  intro f w avg
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hw_nn : ∀ s, 0 ≤ w s := fun s => Finset.prod_nonneg fun j _ => hp_nn (s j)
  have hw_sum : ∑ s : Fin m → Ω, w s = 1 := by
    simp only [w]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (ω : Ω) => p ω)]
    simp [hp_sum]
  let d : Ω → E := fun ω => g ω - f
  have hd_mean : ∑ ω : Ω, p ω • d ω = 0 := by
    simp only [d, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul]
    exact sub_self f
  have hd_var : ∑ ω : Ω, p ω * ‖d ω‖ ^ 2 = (∑ ω : Ω, p ω * ‖g ω‖ ^ 2) - ‖f‖ ^ 2 := by
    have hexp : ∀ ω : Ω, p ω * ‖g ω - f‖ ^ 2 =
        p ω * ‖g ω‖ ^ 2 - 2 * ⟪p ω • g ω, f⟫ + p ω * ‖f‖ ^ 2 := by
      intro ω
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    simp only [d, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner]
    have hfsum : ∑ x : Ω, p x * ‖f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [hfsum, show ∑ i : Ω, p i • g i = f from rfl, real_inner_self_eq_norm_sq]
    ring
  have hdiag : ∀ j : Fin m,
      ∑ s : Fin m → Ω, w s * ‖d (s j)‖ ^ 2 = ∑ ω : Ω, p ω * ‖d ω‖ ^ 2 := by
    intro j
    have hfactor : ∀ (φ : Ω → ℝ),
        ∑ s : Fin m → Ω, w s * φ (s j) = ∑ ω : Ω, p ω * φ ω := by
      intro φ
      have h1 : ∀ s : Fin m → Ω,
          w s * φ (s j) = ∏ k : Fin m, (if k = j then p (s k) * φ (s k) else p (s k)) := by
        intro s
        simp only [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => p (s k)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ
              (fun k => if k = j then p (s k) * φ (s k) else p (s k)) (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have heq : ∏ k ∈ Finset.univ.erase j,
            (if k = j then p (s k) * φ (s k) else p (s k)) =
            ∏ k ∈ Finset.univ.erase j, p (s k) :=
          Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
        rw [heq]; ring
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (k : Fin m) (ω : Ω) =>
        if k = j then p ω * φ ω else p ω)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      have hrest : ∏ k ∈ Finset.univ.erase j,
          ∑ ω : Ω, (if k = j then p ω * φ ω else p ω) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        simp [(Finset.mem_erase.mp hk).1, hp_sum]
      rw [hrest, mul_one]
    exact hfactor (fun ω => ‖d ω‖ ^ 2)
  have hoff : ∀ j k : Fin m, j ≠ k →
      ∑ s : Fin m → Ω, w s * ⟪d (s j), d (s k)⟫ = 0 := by
    intro j k hjk
    have hswap : ∀ ω : Ω,
        ∑ s : Fin m → Ω, w s * (if s j = ω then ⟪d ω, d (s k)⟫ else 0) =
          p ω * ⟪d ω, ∑ ω' : Ω, p ω' • d ω'⟫ := by
      intro ω
      have h1 : ∀ s : Fin m → Ω,
          w s * (if s j = ω then ⟪d ω, d (s k)⟫ else 0) =
            ∏ r : Fin m, (if r = j then (if s r = ω then p ω else 0)
                          else if r = k then p (s r) * ⟪d ω, d (s r)⟫
                          else p (s r)) := by
        intro s
        simp only [w]
        have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun r => p (s r)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) (fun r => p (s r)) hmem,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem]
        simp only [↓reduceIte, hjk.symm]
        have hrest : ∏ r ∈ (Finset.univ.erase j).erase k,
            (if r = j then (if s r = ω then p ω else 0)
             else if r = k then p (s r) * ⟪d ω, d (s r)⟫
             else p (s r)) =
            ∏ r ∈ (Finset.univ.erase j).erase k, p (s r) :=
          Finset.prod_congr rfl fun r hr => by
            have hne_k : r ≠ k := (Finset.mem_erase.mp hr).1
            have hne_j : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [hne_j, hne_k]
        rw [hrest]
        by_cases h : s j = ω
        · simp [h]; ring
        · simp [h]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (r : Fin m) (a : Ω) =>
        if r = j then (if a = ω then p ω else 0)
        else if r = k then p a * ⟪d ω, d a⟫
        else p a)]
      have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem]
      simp only [↓reduceIte, hjk.symm, Finset.sum_ite_eq', Finset.mem_univ]
      have hrest : ∏ r ∈ (Finset.univ.erase j).erase k,
          ∑ a : Ω, (if r = j then (if a = ω then p ω else 0)
                    else if r = k then p a * ⟪d ω, d a⟫
                    else p a) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hne_k : r ≠ k := (Finset.mem_erase.mp hr).1
        have hne_j : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hne_j, hne_k, hp_sum]
      rw [hrest, mul_one, inner_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => (real_inner_smul_right _ _ _).symm
    calc ∑ s : Fin m → Ω, w s * ⟪d (s j), d (s k)⟫
        = ∑ s : Fin m → Ω, ∑ ω : Ω, w s * (if s j = ω then ⟪d ω, d (s k)⟫ else 0) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp
      _ = ∑ ω : Ω, ∑ s : Fin m → Ω, w s * (if s j = ω then ⟪d ω, d (s k)⟫ else 0) :=
            Finset.sum_comm
      _ = ∑ ω : Ω, p ω * ⟪d ω, ∑ ω' : Ω, p ω' • d ω'⟫ :=
            Finset.sum_congr rfl fun ω _ => hswap ω
      _ = 0 := by simp [hd_mean]
  have hvar_eq :
      ∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 =
        (1 / (m : ℝ)) * ((∑ ω : Ω, p ω * ‖g ω‖ ^ 2) - ‖f‖ ^ 2) := by
    have havg_sub : ∀ s : Fin m → Ω, avg s - f = (1 / (m : ℝ)) • ∑ j : Fin m, d (s j) := by
      intro s
      simp only [avg, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, smul_sub]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ m f, smul_smul, one_div_mul_cancel hmpos.ne', one_smul]
    have hnorm : ∀ s : Fin m → Ω,
        ‖avg s - f‖ ^ 2 = (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ k : Fin m, ⟪d (s j), d (s k)⟫ := by
      intro s
      rw [havg_sub s, norm_smul, Real.norm_of_nonneg (div_pos one_pos hmpos).le, mul_pow,
          ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
      ring
    calc ∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2
        = (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ k : Fin m,
            ∑ s : Fin m → Ω, w s * ⟪d (s j), d (s k)⟫ := by
            simp_rw [hnorm, mul_left_comm (w _) (1 / (m : ℝ) ^ 2), ← Finset.mul_sum]
            congr 1
            calc ∑ s : Fin m → Ω, w s * ∑ j : Fin m, ∑ k : Fin m, ⟪d (s j), d (s k)⟫
                = ∑ s : Fin m → Ω, ∑ j : Fin m, ∑ k : Fin m, w s * ⟪d (s j), d (s k)⟫ := by
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
              _ = ∑ j : Fin m, ∑ s : Fin m → Ω, ∑ k : Fin m, w s * ⟪d (s j), d (s k)⟫ :=
                    Finset.sum_comm
              _ = ∑ j : Fin m, ∑ k : Fin m, ∑ s : Fin m → Ω, w s * ⟪d (s j), d (s k)⟫ :=
                    Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ s : Fin m → Ω, w s * ‖d (s j)‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; exact hoff j k hkj.symm
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = (1 / (m : ℝ) ^ 2) * ((m : ℝ) * ∑ ω : Ω, p ω * ‖d ω‖ ^ 2) := by
            simp_rw [hdiag]; simp
      _ = (1 / (m : ℝ)) * ((∑ ω : Ω, p ω * ‖g ω‖ ^ 2) - ‖f‖ ^ 2) := by
            rw [hd_var]; field_simp [hmpos.ne']
  have hsum_le : ∑ ω : Ω, p ω * ‖g ω‖ ^ 2 ≤ B ^ 2 := by
    calc ∑ ω : Ω, p ω * ‖g ω‖ ^ 2
        ≤ ∑ ω : Ω, p ω * B ^ 2 := Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left
              (by nlinarith [hg_bdd ω, norm_nonneg (g ω)]) (hp_nn ω)
      _ = B ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
  have hvar_le : ∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) := by
    rw [hvar_eq]
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hsum_le (‖f‖ ^ 2))
      (div_pos one_pos hmpos).le
    linarith [show (1 / (m : ℝ)) * (B ^ 2 - ‖f‖ ^ 2) = (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) by ring]
  refine ⟨hvar_eq, hvar_le, ?_⟩
  by_contra hall
  push_neg at hall
  have hstrict : ∀ s : Fin m → Ω, (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) < ‖avg s - f‖ ^ 2 := fun s => by
    by_cases h1 : (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) < ‖avg s - f‖ ^ 2
    · exact h1
    · exfalso
      have hle1 : ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) := not_lt.mp h1
      have hle2 : ‖avg s - f‖ ^ 2 ≤ B ^ 2 / (m : ℝ) :=
        le_trans hle1 (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖f‖]) hmpos.le)
      linarith [hall s hle1, hle2]
  have hpos_one : ∃ s₀ : Fin m → Ω, 0 < w s₀ := by
    by_contra hno; push_neg at hno
    have : ∑ s : Fin m → Ω, w s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hno s) (hw_nn s)
    linarith
  obtain ⟨s₀, hs₀⟩ := hpos_one
  have hlt_sum : ∑ s : Fin m → Ω, w s * ((B ^ 2 - ‖f‖ ^ 2) / (m : ℝ)) <
      ∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hstrict s).le (hw_nn s))
      ⟨s₀, Finset.mem_univ s₀, mul_lt_mul_of_pos_left (hstrict s₀) hs₀⟩
  rw [← Finset.sum_mul, hw_sum, one_mul] at hlt_sum
  linarith

private lemma kolmogorov_width_core {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N m : ℕ} (_hN : 1 ≤ N) (hm : m < N)
    (e : Fin N → E) (he : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0)
    (v : Fin m → E) (hv : ∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0) :
    let proj : E → E := fun x => ∑ r : Fin m, ⟪v r, x⟫ • v r
    (N : ℝ) - (m : ℝ) ≤ ∑ i : Fin N, ‖e i - proj (e i)‖ ^ 2 ∧
    ∃ i : Fin N, ∀ c : Fin m → ℝ,
      1 - (m : ℝ) / (N : ℝ) ≤ ‖e i - ∑ r : Fin m, c r • v r‖ ^ 2 := by
  intro proj
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hpyth : ∀ i : Fin N,
      ‖e i - proj (e i)‖ ^ 2 = 1 - ∑ r : Fin m, ⟪v r, e i⟫ ^ 2 := by
    intro i
    have hcross : ⟪e i, proj (e i)⟫ = ∑ r : Fin m, ⟪v r, e i⟫ ^ 2 := by
      simp only [proj, inner_sum, real_inner_smul_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_comm (v r) (e i)]; ring
    have hpp : ⟪proj (e i), proj (e i)⟫ = ∑ r : Fin m, ⟪v r, e i⟫ ^ 2 := by
      simp only [proj, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hv]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp; ring
      · intro s _ hsr; simp [hsr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have he1 : ‖e i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he i i]; simp
    rw [norm_sub_sq_real, he1, hcross, ← real_inner_self_eq_norm_sq (proj (e i)), hpp]
    ring
  have htrace : (N : ℝ) - (m : ℝ) ≤ ∑ i : Fin N, ‖e i - proj (e i)‖ ^ 2 := by
    simp_rw [hpyth, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm]
    have hbessel_sum : ∑ r : Fin m, ∑ i : Fin N, ⟪v r, e i⟫ ^ 2 ≤ (m : ℝ) := by
      calc ∑ r : Fin m, ∑ i : Fin N, ⟪v r, e i⟫ ^ 2
          ≤ ∑ _r : Fin m, ‖v _r‖ ^ 2 :=
              Finset.sum_le_sum fun r _ => bessel_fin e he (v r)
        _ = ∑ _r : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun r _ => by
              rw [← real_inner_self_eq_norm_sq, hv r r]; simp
        _ = (m : ℝ) := by simp
    linarith
  refine ⟨htrace, ?_⟩
  have hex : ∃ i : Fin N, 1 - (m : ℝ) / (N : ℝ) ≤ ‖e i - proj (e i)‖ ^ 2 := by
    by_contra hall; push_neg at hall
    have hlt : ∑ i : Fin N, ‖e i - proj (e i)‖ ^ 2 < ∑ _i : Fin N, (1 - (m : ℝ) / (N : ℝ)) :=
      Finset.sum_lt_sum (fun i _ => (hall i).le)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, hall ⟨0, by omega⟩⟩
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlt
    have heq : (N : ℝ) * (1 - (m : ℝ) / (N : ℝ)) = (N : ℝ) - (m : ℝ) := by
      field_simp [hNpos.ne']
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun c => ?_⟩
  have hbest : ‖e i - proj (e i)‖ ^ 2 ≤ ‖e i - ∑ r : Fin m, c r • v r‖ ^ 2 := by
    have hrew : e i - ∑ r : Fin m, c r • v r =
        (e i - proj (e i)) + (proj (e i) - ∑ r : Fin m, c r • v r) := by abel
    have horth_diff : ⟪e i - proj (e i), proj (e i) - ∑ r : Fin m, c r • v r⟫ = 0 := by
      have hv_orth : ∀ s : Fin m, ⟪e i - proj (e i), v s⟫ = 0 := by
        intro s
        simp only [proj, inner_sub_left, sum_inner, real_inner_smul_left, hv]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [real_inner_comm (v s) (e i), sub_self]
      have hdiff_eq : proj (e i) - ∑ r : Fin m, c r • v r =
          ∑ r : Fin m, (⟪v r, e i⟫ - c r) • v r := by
        simp only [proj, ← Finset.sum_sub_distrib, sub_smul]
      rw [hdiff_eq, inner_sum]
      exact Finset.sum_eq_zero fun r _ => by rw [real_inner_smul_right, hv_orth r, mul_zero]
    rw [hrew, norm_add_sq_real, horth_diff]
    nlinarith [sq_nonneg ‖proj (e i) - ∑ r : Fin m, c r • v r‖]
  exact le_trans hi hbest

/-- **Theorem 1 (`A-11`)**: Exact finite-alphabet Maurey–Barron variance identity & dimension-free
`O(1/m)` approximation rate, Rahimi–Recht kernel Monte Carlo corollary, exact Kolmogorov `m`-width
lower bound in any real inner product space `E`, and concrete `2^d` Walsh–parity separation! -/
theorem maurey_barron_and_kolmogorov_width :
    -- (1) Exact Maurey–Barron variance identity & dimension-free O(1/m) existence
    (∀ {Ω E : Type u} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (p : Ω → ℝ) (_hp_nn : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω : Ω, p ω = 1)
      (g : Ω → E) (B : ℝ) (_hB : 0 ≤ B) (_hg_bdd : ∀ ω, ‖g ω‖ ≤ B)
      (m : ℕ) (_hm : 1 ≤ m),
      let f : E := ∑ ω : Ω, p ω • g ω
      let w : (Fin m → Ω) → ℝ := fun s => ∏ j : Fin m, p (s j)
      let avg : (Fin m → Ω) → E := fun s => (1 / (m : ℝ)) • ∑ j : Fin m, g (s j)
      (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 =
          (1 / (m : ℝ)) * ((∑ ω : Ω, p ω * ‖g ω‖ ^ 2) - ‖f‖ ^ 2)) ∧
      (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ)) ∧
      (∃ s : Fin m → Ω, ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) ∧
        ‖avg s - f‖ ^ 2 ≤ B ^ 2 / (m : ℝ))) ∧
    -- (2) Rahimi–Recht random-feature kernel Monte Carlo bound
    (∀ {Ω : Type u} [Fintype Ω]
      (p : Ω → ℝ) (_hp_nn : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω : Ω, p ω = 1)
      (k : Ω → ℝ) (B : ℝ) (_hB : 0 ≤ B) (_hk_bdd : ∀ ω, |k ω| ≤ B ^ 2)
      (m : ℕ) (_hm : 1 ≤ m),
      let K : ℝ := ∑ ω : Ω, p ω * k ω
      let w : (Fin m → Ω) → ℝ := fun s => ∏ j : Fin m, p (s j)
      ∑ s : Fin m → Ω, w s * ((1 / (m : ℝ)) * (∑ j : Fin m, k (s j)) - K) ^ 2 ≤
        (B ^ 4 - K ^ 2) / (m : ℝ)) ∧
    -- (3) Exact Kolmogorov m-width lower bound in ANY real inner product space E
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {N m : ℕ} (_hN : 1 ≤ N) (_hm : m < N)
      (e : Fin N → E) (_he : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0)
      (v : Fin m → E) (_hv : ∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0),
      let proj : E → E := fun x => ∑ r : Fin m, ⟪v r, x⟫ • v r
      (N : ℝ) - (m : ℝ) ≤ ∑ i : Fin N, ‖e i - proj (e i)‖ ^ 2 ∧
      ∃ i : Fin N, ∀ c : Fin m → ℝ,
        1 - (m : ℝ) / (N : ℝ) ≤ ‖e i - ∑ r : Fin m, c r • v r‖ ^ 2) ∧
    -- (4) Concrete 2^d Walsh–parity curse-of-dimensionality lower bound
    (∀ (d m : ℕ) (_hm : m < 2 ^ d)
      (v : Fin m → EuclideanSpace ℝ (Fin d → Bool))
      (_hv : ∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0),
      ∃ S : Fin d → Bool, ∀ c : Fin m → ℝ,
        1 - (m : ℝ) / (2 : ℝ) ^ d ≤ ‖walshBasis d S - ∑ r : Fin m, c r • v r‖ ^ 2) := by
  refine ⟨fun p hp_nn hp_sum g B hB hg_bdd m hm =>
      maurey_barron_core p hp_nn hp_sum g B hB hg_bdd m hm, ?_,
    fun hN hm e he v hv => kolmogorov_width_core hN hm e he v hv, ?_⟩
  · intro Ω _ p hp_nn hp_sum k B _hB hk_bdd m hm K w
    have h := (maurey_barron_core.{u, 0} (E := ℝ) p hp_nn hp_sum k (B ^ 2)
      (sq_nonneg B) (fun ω => by simpa [Real.norm_eq_abs] using hk_bdd ω) m hm).2.1
    have hrew : ∀ s : Fin m → Ω,
        ‖(1 / (m : ℝ)) • ∑ j : Fin m, k (s j) - ∑ ω : Ω, p ω • k ω‖ ^ 2 =
          ((1 / (m : ℝ)) * ∑ j : Fin m, k (s j) - K) ^ 2 := by
      intro s; simp [K, smul_eq_mul, Real.norm_eq_abs]
    simp_rw [hrew] at h
    have hKeq : ‖∑ ω : Ω, p ω • k ω‖ ^ 2 = K ^ 2 := by simp [K, smul_eq_mul, Real.norm_eq_abs]
    rw [hKeq] at h
    simpa [show (B ^ 2) ^ 2 = B ^ 4 by ring] using h
  · intro d m hm v hv
    let eqv : Fin (2 ^ d) ≃ (Fin d → Bool) := Fintype.equivFinOfCardEq (by simp) |>.symm
    have h := (kolmogorov_width_core
      (E := EuclideanSpace ℝ (Fin d → Bool)) (N := 2 ^ d) (m := m)
      (Nat.one_le_pow d 2 (by omega)) hm
      (fun i => walshBasis d (eqv i))
      (fun i j => by rw [walshBasis_orthonormal]; simp [eqv.injective.eq_iff])
      v hv).2
    obtain ⟨i, hi⟩ := h
    refine ⟨eqv i, fun c => ?_⟩
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hi c

/-! ### Part 2: Yarotsky (2017) Exponential-Depth `x²` Approximation & Shallow Width Lower Bound -/

def relu (x : ℝ) : ℝ := max x 0

/-- Exact 3-ReLU tent function on `[0, 1]`: `g(x) = 2x` on `[0, 1/2]`, `2 - 2x` on `[1/2, 1]`. -/
def tent (x : ℝ) : ℝ := 2 * relu x - 4 * relu (x - 1 / 2) + 2 * relu (x - 1)

/-- Yarotsky `K`-iteration ReLU approximation of `x²` on `[0, 1]` (only `3K` ReLU units!). -/
def yarotskySq (K : ℕ) (x : ℝ) : ℝ :=
  x - ∑ k ∈ Finset.range K, (tent^[k + 1] x) / (4 : ℝ) ^ (k + 1)

/-- Yarotsky `K`-iteration ReLU multiplication primitive on `[-1, 1]²`. -/
def yarotskyMul (K : ℕ) (x y : ℝ) : ℝ :=
  yarotskySq K |(x + y) / 2| - yarotskySq K |(x - y) / 2|

private lemma tent_eq_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = if x ≤ 1 / 2 then 2 * x else 2 - 2 * x := by
  unfold tent relu
  have h1 : max x 0 = x := max_eq_left hx0
  have h3 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
  rw [h1, h3]
  split_ifs with h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

private lemma tent_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ tent x ∧ tent x ≤ 1 := by
  rw [tent_eq_on_Icc hx0 hx1]
  split_ifs <;> constructor <;> linarith

private lemma yarotskySq_err_rec (K : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    yarotskySq (K + 1) x - x ^ 2 = (1 / 4 : ℝ) * (yarotskySq K (tent x) - (tent x) ^ 2) := by
  have hsum : ∑ k ∈ Finset.range (K + 1), (tent^[k + 1] x) / (4 : ℝ) ^ (k + 1) =
      tent x / 4 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, (tent^[k + 1] (tent x)) / (4 : ℝ) ^ (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, Function.iterate_one, pow_one, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    ring
  have hstep : yarotskySq (K + 1) x = x - tent x / 2 + (1 / 4 : ℝ) * yarotskySq K (tent x) := by
    unfold yarotskySq
    rw [hsum]
    ring
  rw [hstep, tent_eq_on_Icc hx0 hx1]
  split_ifs <;> ring

/-- Pigeonhole gap lemma: removing `|S|` knots from `[a, b]` leaves an open gap of length
at least `(b - a) / (|S| + 1)` containing no knot of `S`. -/
private lemma exists_large_gap (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b →
      ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
        (∀ s ∈ S, s ∉ Set.Ioo u v) ∧
        (b - a) / ((S.card : ℝ) + 1) ≤ v - u := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro a b hab
    by_cases hS : S = ∅
    · subst hS
      refine ⟨a, b, le_rfl, hab, le_rfl, by simp, ?_⟩
      rw [← hn]; simp
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      by_cases houtside : c ≤ a ∨ b ≤ c
      · have hcard : (S.erase c).card < k := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hc
        obtain ⟨u, v, hau, huv, hvb, havoid, hlen⟩ := ih _ hcard (S.erase c) rfl hab
        refine ⟨u, v, hau, huv, hvb, fun s hs hmem => ?_, ?_⟩
        · by_cases hsc : s = c
          · subst hsc; rcases houtside with h1 | h2 <;> linarith [hmem.1, hmem.2]
          · exact havoid s (Finset.mem_erase.mpr ⟨hsc, hs⟩) hmem
        · have hle : ((S.erase c).card : ℝ) + 1 ≤ (S.card : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Finset.card_erase_le (s := S) (a := c)) 1
          rw [← hn]
          exact le_trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hle) hlen
      · push_neg at houtside
        let SL : Finset ℝ := S.filter (fun s => s < c)
        let SR : Finset ℝ := S.filter (fun s => c < s)
        have hSL_sub : SL ⊆ S.erase c := fun s hs =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.ne, (Finset.mem_filter.mp hs).1⟩
        have hSR_sub : SR ⊆ S.erase c := fun s hs =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.ne', (Finset.mem_filter.mp hs).1⟩
        have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun s h1 h2 =>
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hcard_sum : SL.card + SR.card + 1 ≤ S.card := by
          have h1 : (SL ∪ SR).card ≤ (S.erase c).card :=
            Finset.card_le_card (Finset.union_subset hSL_sub hSR_sub)
          rw [Finset.card_union_of_disjoint hdisj] at h1
          have h2 := Finset.card_erase_add_one hc
          omega
        have hSL_lt : SL.card < k := by rw [← hn]; omega
        have hSR_lt : SR.card < k := by rw [← hn]; omega
        set r : ℝ := (b - a) / ((S.card : ℝ) + 1)
        by_cases hleft : r ≤ (c - a) / ((SL.card : ℝ) + 1)
        · obtain ⟨u, v, hau, huv, hvc, havoid, hlen⟩ := ih _ hSL_lt SL rfl houtside.1.le
          refine ⟨u, v, hau, huv, le_trans hvc houtside.2.le, fun s hs hmem => ?_, ?_⟩
          · have hlt : s < c := lt_of_lt_of_le hmem.2 hvc
            exact havoid s (Finset.mem_filter.mpr ⟨hs, hlt⟩) hmem
          · rw [← hn]; exact le_trans hleft hlen
        · have hright : r ≤ (b - c) / ((SR.card : ℝ) + 1) := by
            push_neg at hleft
            have h1 : c - a < r * ((SL.card : ℝ) + 1) :=
              (div_lt_iff₀ (by positivity)).mp hleft
            have h2 : r * ((S.card : ℝ) + 1) = b - a := by
              simp only [r]; field_simp [show (S.card : ℝ) + 1 ≠ 0 by positivity]
            have hcs : (SL.card : ℝ) + (SR.card : ℝ) + 2 ≤ (S.card : ℝ) + 1 := by
              exact_mod_cast (by omega : SL.card + SR.card + 2 ≤ S.card + 1)
            have hr_nn : 0 ≤ r := div_nonneg (by linarith) (by positivity)
            exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
          obtain ⟨u, v, hcu, huv, hvb, havoid, hlen⟩ := ih _ hSR_lt SR rfl houtside.2.le
          refine ⟨u, v, le_trans houtside.1.le hcu, huv, hvb, fun s hs hmem => ?_, ?_⟩
          · have hgt : c < s := lt_of_le_of_lt hcu hmem.1
            exact havoid s (Finset.mem_filter.mpr ⟨hs, hgt⟩) hmem
          · rw [← hn]; exact le_trans hright hlen

/-- Exact Chebyshev 3-point equioscillation lower bound for affine approximation of `x²` on `[u, v]`. -/
private lemma affine_sq_error_ge {u v p q : ℝ} (huv : u ≤ v) :
    ∃ x ∈ Set.Icc u v, (v - u) ^ 2 / 8 ≤ |(p * x + q) - x ^ 2| := by
  let m : ℝ := (u + v) / 2
  let e : ℝ → ℝ := fun x => (p * x + q) - x ^ 2
  have h2diff : 2 * e m - e u - e v = (v - u) ^ 2 / 2 := by
    simp only [e, m]; ring
  have htri : (v - u) ^ 2 / 2 ≤ 2 * |e m| + |e u| + |e v| := by
    have h1 : 2 * e m - e u - e v ≤ 2 * |e m| + |e u| + |e v| := by
      linarith [le_abs_self (e m), neg_le_abs (e u), neg_le_abs (e v)]
    linarith
  by_cases hm : (v - u) ^ 2 / 8 ≤ |e m|
  · exact ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩, hm⟩
  · by_cases hu : (v - u) ^ 2 / 8 ≤ |e u|
    · exact ⟨u, ⟨le_rfl, huv⟩, hu⟩
    · refine ⟨v, ⟨huv, le_rfl⟩, ?_⟩
      linarith

/-- **Theorem 2 (`A-11`)**: Yarotsky (2017) exponential-depth `4^{-(K+1)}` ReLU approximation of
`x²` and multiplication on `[-1, 1]²`, exact shallow 1-hidden-layer ReLU `1/(8(m+1)²)` lower bound,
and exact telescoping 1-hidden-layer ReLU representation of piecewise-linear functions! -/
theorem yarotsky_exponential_depth_and_shallow_lower_bound :
    -- (1) Exact Yarotsky error bound 0 ≤ f_K(x) - x² ≤ 1/4^(K+1) on [0, 1] (only 3K ReLU units!)
    (∀ (K : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ yarotskySq K x - x ^ 2 ∧ yarotskySq K x - x ^ 2 ≤ 1 / (4 : ℝ) ^ (K + 1)) ∧
    -- (2) Exact attainment of max error 1/4^(K+1) at x = 1/2^(K+1) & exactness on dyadic grid j/2^K
    (∀ (K : ℕ),
      yarotskySq K (1 / (2 : ℝ) ^ (K + 1)) - (1 / (2 : ℝ) ^ (K + 1)) ^ 2 = 1 / (4 : ℝ) ^ (K + 1) ∧
      ∀ (j : ℕ), j ≤ 2 ^ K →
        yarotskySq K ((j : ℝ) / (2 : ℝ) ^ K) = ((j : ℝ) / (2 : ℝ) ^ K) ^ 2) ∧
    -- (3) Exact Yarotsky multiplication primitive on [-1, 1]² with error ≤ 1/4^(K+1)
    (∀ (K : ℕ) (x y : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 →
      |yarotskyMul K x y - x * y| ≤ 1 / (4 : ℝ) ^ (K + 1)) ∧
    -- (4) Exact shallow 1-hidden-layer ReLU lower bound: ANY m-unit ReLU net has err ≥ 1/(8(m+1)²)
    (∀ (m : ℕ) (c w₀ : ℝ) (a b : Fin m → ℝ),
      let h : ℝ → ℝ := fun x => c + w₀ * x + ∑ r : Fin m, a r * relu (x - b r)
      ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 / (8 * ((m : ℝ) + 1) ^ 2) ≤ |h x - x ^ 2|) ∧
    -- (5) Exact 1-hidden-layer ReLU telescoping representation of continuous piecewise-linear maps
    (∀ (M : ℕ) (t : Fin (M + 2) → ℝ) (y₀ : ℝ) (s : Fin (M + 1) → ℝ),
      StrictMono t →
      let f : ℝ → ℝ := fun x =>
        y₀ + s 0 * (x - t 0) +
          ∑ j : Fin M, (s j.succ - s j.castSucc) * relu (x - t j.succ.castSucc)
      f (t 0) = y₀ ∧
      ∀ (k : Fin (M + 1)) (x : ℝ), t k.castSucc ≤ x → x ≤ t k.succ →
        f x = f (t k.castSucc) + s k * (x - t k.castSucc)) := by
  have herr : ∀ (K : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ yarotskySq K x - x ^ 2 ∧ yarotskySq K x - x ^ 2 ≤ 1 / (4 : ℝ) ^ (K + 1) := by
    intro K
    induction K with
    | zero =>
      intro x ⟨hx0, hx1⟩
      simp only [yarotskySq, Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, pow_one]
      constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
    | succ k ih =>
      intro x ⟨hx0, hx1⟩
      rw [yarotskySq_err_rec k hx0 hx1]
      have ⟨h0, h1⟩ := ih (tent x) (tent_mem_Icc hx0 hx1)
      constructor
      · linarith
      · have heq : (1 / 4 : ℝ) * (1 / (4 : ℝ) ^ (k + 1)) = 1 / (4 : ℝ) ^ (k + 2) := by
          rw [pow_succ]; ring
        linarith
  refine ⟨herr, ?_, ?_, ?_, ?_⟩
  · intro K
    constructor
    · induction K with
      | zero => simp [yarotskySq]; norm_num
      | succ k ih =>
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
        have hx0 : 0 ≤ 1 / (2 : ℝ) ^ (k + 2) := by positivity
        have hx1 : 1 / (2 : ℝ) ^ (k + 2) ≤ 1 :=
          (div_le_one hpos).mpr (by
            have : (1 : ℕ) ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
            exact_mod_cast this)
        rw [yarotskySq_err_rec k hx0 hx1]
        have hhalf : 1 / (2 : ℝ) ^ (k + 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
            have : (2 : ℕ) ≤ 2 ^ (k + 2) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast this)
        have htent : tent (1 / (2 : ℝ) ^ (k + 2)) = 1 / (2 : ℝ) ^ (k + 1) := by
          rw [tent_eq_on_Icc hx0 hx1, if_pos hhalf, pow_succ]
          field_simp [show (2 : ℝ) ^ (k + 1) ≠ 0 by positivity]
        rw [htent, ih, pow_succ]; ring
    · induction K with
      | zero =>
        intro j hj
        simp only [yarotskySq, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
        interval_cases j <;> norm_num
      | succ k ih =>
        intro j hj
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have hx0 : 0 ≤ (j : ℝ) / (2 : ℝ) ^ (k + 1) := by positivity
        have hx1 : (j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 :=
          (div_le_one hpos).mpr (by exact_mod_cast hj)
        have hrec := yarotskySq_err_rec k hx0 hx1
        have hzero : yarotskySq k (tent ((j : ℝ) / (2 : ℝ) ^ (k + 1))) -
            (tent ((j : ℝ) / (2 : ℝ) ^ (k + 1))) ^ 2 = 0 := by
          rw [tent_eq_on_Icc hx0 hx1]
          split_ifs with hhalf
          · have hle : j ≤ 2 ^ k := by
              have h1 : (j : ℝ) ≤ (2 : ℝ) ^ (k + 1) / 2 := by
                have := (div_le_iff₀ hpos).mp hhalf; linarith
              have h2 : (2 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ k := by rw [pow_succ]; ring
              rw [h2] at h1; exact_mod_cast h1
            have heq : 2 * ((j : ℝ) / (2 : ℝ) ^ (k + 1)) = (j : ℝ) / (2 : ℝ) ^ k := by
              rw [pow_succ]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
            rw [heq, ih j hle, sub_self]
          · push_neg at hhalf
            have hgt : 2 ^ k ≤ j := by
              have h1 : (2 : ℝ) ^ (k + 1) / 2 < (j : ℝ) := by
                have := (lt_div_iff₀ hpos).mp hhalf; linarith
              have h2 : (2 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ k := by rw [pow_succ]; ring
              rw [h2] at h1
              have : (2 : ℝ) ^ k ≤ (j : ℝ) := h1.le
              exact_mod_cast this
            have hle : 2 ^ (k + 1) - j ≤ 2 ^ k := by omega
            have heq : 2 - 2 * ((j : ℝ) / (2 : ℝ) ^ (k + 1)) =
                ((2 ^ (k + 1) - j : ℕ) : ℝ) / (2 : ℝ) ^ k := by
              rw [Nat.cast_sub hj, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
              field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
            rw [heq, ih (2 ^ (k + 1) - j) hle, sub_self]
        linarith
  · intro K x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    have hu : |(x + y) / 2| ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hv : |(x - y) / 2| ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have ⟨h1l, h1u⟩ := herr K |(x + y) / 2| hu
    have ⟨h2l, h2u⟩ := herr K |(x - y) / 2| hv
    rw [sq_abs] at h1l h1u h2l h2u
    have hxy : ((x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 = x * y := by ring
    unfold yarotskyMul
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro m c w₀ a b h
    let S : Finset ℝ := Finset.univ.image b
    have hcard : S.card ≤ m := le_trans Finset.card_image_le (by simp)
    obtain ⟨u, v, hu0, huv, hv1, havoid, hlen⟩ := exists_large_gap S (zero_le_one : (0 : ℝ) ≤ 1)
    have hgap : 1 / ((m : ℝ) + 1) ≤ v - u := by
      have hle : (S.card : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hcard 1
      have h1 : 1 / ((m : ℝ) + 1) ≤ (1 - 0) / ((S.card : ℝ) + 1) := by
        rw [sub_zero]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
      exact le_trans h1 hlen
    let p : ℝ := w₀ + ∑ r : Fin m, if b r ≤ u then a r else 0
    let q : ℝ := c + ∑ r : Fin m, if b r ≤ u then -a r * b r else 0
    have haff : ∀ x ∈ Set.Icc u v, h x = p * x + q := by
      intro x ⟨hux, hxv⟩
      have hterm : ∀ r : Fin m,
          a r * relu (x - b r) =
            (if b r ≤ u then a r else 0) * x + (if b r ≤ u then -a r * b r else 0) := by
        intro r
        by_cases hbu : b r ≤ u
        · simp only [hbu, ↓reduceIte, relu, max_eq_left (by linarith : 0 ≤ x - b r)]; ring
        · push_neg at hbu
          have hvb : v ≤ b r := by
            by_contra hlt; push_neg at hlt
            exact havoid (b r) (Finset.mem_image_of_mem b (Finset.mem_univ r)) ⟨hbu, hlt⟩
          simp only [not_le.mpr hbu, ↓reduceIte, relu, max_eq_right (by linarith : x - b r ≤ 0)]
          ring
      simp only [h, p, q, hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    obtain ⟨x, hx, herr_x⟩ := affine_sq_error_ge (p := p) (q := q) huv
    refine ⟨x, ⟨le_trans hu0 hx.1, le_trans hx.2 hv1⟩, ?_⟩
    rw [haff x hx]
    have hsq : 1 / ((m : ℝ) + 1) ^ 2 ≤ (v - u) ^ 2 := by
      have hm := mul_self_le_mul_self (by positivity : 0 ≤ 1 / ((m : ℝ) + 1)) hgap
      have hmpos : (m : ℝ) + 1 ≠ 0 := by positivity
      have hl : (1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) ^ 2 := by
        field_simp [hmpos]
      have hr : (v - u) * (v - u) = (v - u) ^ 2 := by ring
      linarith
    have hdiv : 1 / (8 * ((m : ℝ) + 1) ^ 2) ≤ (v - u) ^ 2 / 8 := by
      have hmpos : (m : ℝ) + 1 ≠ 0 := by positivity
      have he : 1 / (8 * ((m : ℝ) + 1) ^ 2) = (1 / ((m : ℝ) + 1) ^ 2) / 8 := by
        field_simp [hmpos]
      linarith
    exact le_trans hdiv herr_x
  · intro M t y₀ s ht f
    constructor
    · simp only [f, sub_self, mul_zero, add_zero]
      have hz : ∑ j : Fin M, (s j.succ - s j.castSucc) * relu (t 0 - t j.succ.castSucc) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hlt : t 0 < t j.succ.castSucc := ht (show (0 : Fin (M + 2)) < j.succ.castSucc by
            change 0 < j.val + 1; omega)
          simp only [relu, max_eq_right (by linarith : t 0 - t j.succ.castSucc ≤ 0), mul_zero]
      rw [hz, add_zero]
    · intro k x htk hxk
      have hterm : ∀ j : Fin M,
          (s j.succ - s j.castSucc) * (relu (x - t j.succ.castSucc) -
            relu (t k.castSucc - t j.succ.castSucc)) =
          if j.val < k.val then (s j.succ - s j.castSucc) * (x - t k.castSucc) else 0 := by
        intro j
        by_cases hjk : j.val < k.val
        · have hle1 : t j.succ.castSucc ≤ t k.castSucc := ht.monotone (by
            change j.val + 1 ≤ k.val; omega)
          have hle2 : t j.succ.castSucc ≤ x := le_trans hle1 htk
          simp only [hjk, ↓reduceIte, relu, max_eq_left (by linarith : 0 ≤ x - t j.succ.castSucc),
            max_eq_left (by linarith : 0 ≤ t k.castSucc - t j.succ.castSucc)]
          ring
        · have hge1 : t k.succ ≤ t j.succ.castSucc := ht.monotone (by
            change k.val + 1 ≤ j.val + 1; omega)
          have hge2 : t k.castSucc ≤ t j.succ.castSucc := le_trans (ht.monotone (by
            change k.val ≤ k.val + 1; omega)) hge1
          simp only [hjk, ↓reduceIte, relu,
            max_eq_right (by linarith : x - t j.succ.castSucc ≤ 0),
            max_eq_right (by linarith : t k.castSucc - t j.succ.castSucc ≤ 0)]
          ring
      have hdiff : f x - f (t k.castSucc) =
          (s 0 + ∑ j : Fin M, if j.val < k.val then s j.succ - s j.castSucc else 0) *
            (x - t k.castSucc) := by
        simp only [f]
        have hsub :
            (y₀ + s 0 * (x - t 0) +
                ∑ j : Fin M, (s j.succ - s j.castSucc) * relu (x - t j.succ.castSucc)) -
              (y₀ + s 0 * (t k.castSucc - t 0) +
                ∑ j : Fin M, (s j.succ - s j.castSucc) * relu (t k.castSucc - t j.succ.castSucc)) =
              s 0 * (x - t k.castSucc) +
                ∑ j : Fin M, (s j.succ - s j.castSucc) *
                  (relu (x - t j.succ.castSucc) - relu (t k.castSucc - t j.succ.castSucc)) := by
          rw [show ∑ j : Fin M, (s j.succ - s j.castSucc) *
              (relu (x - t j.succ.castSucc) - relu (t k.castSucc - t j.succ.castSucc)) =
              (∑ j : Fin M, (s j.succ - s j.castSucc) * relu (x - t j.succ.castSucc)) -
              (∑ j : Fin M, (s j.succ - s j.castSucc) * relu (t k.castSucc - t j.succ.castSucc))
            by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]
          ring
        rw [hsub]
        simp_rw [hterm]
        rw [add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have htelescope : ∀ (r : ℕ) (hr : r ≤ M),
          s 0 + ∑ j : Fin M, (if j.val < r then s j.succ - s j.castSucc else 0) = s ⟨r, by omega⟩ := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hsplit :
              ∑ j : Fin M, (if j.val < m + 1 then s j.succ - s j.castSucc else 0) =
                (∑ j : Fin M, (if j.val < m then s j.succ - s j.castSucc else 0)) +
                  (s ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩) := by
            have hpt : ∀ j : Fin M,
                (if j.val < m + 1 then s j.succ - s j.castSucc else 0) =
                  (if j.val < m then s j.succ - s j.castSucc else 0) +
                  (if j = ⟨m, by omega⟩ then s ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩ else 0) := by
              intro j
              by_cases h1 : j.val < m
              · have hne : j ≠ ⟨m, by omega⟩ := fun he => by
                  have := congrArg Fin.val he; dsimp at this; omega
                have h2 : j.val < m + 1 := by omega
                simp [h1, h2, hne]
              · by_cases h2 : j.val = m
                · have heq : j = ⟨m, by omega⟩ := Fin.ext h2
                  rw [heq]; simp
                · have h3 : ¬j.val < m + 1 := by omega
                  have hne : j ≠ ⟨m, by omega⟩ := fun he => h2 (congrArg Fin.val he)
                  simp [h1, h3, hne]
            simp_rw [hpt, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsplit, ← add_assoc, ih (by omega)]
          ring
      have hs := htelescope k.val (by omega)
      have hkf : (⟨k.val, by omega⟩ : Fin (M + 1)) = k := Fin.ext rfl
      rw [hkf] at hs
      rw [hs] at hdiff
      linarith

/-! ### Part 3: Bernstein Quantitative Weierstrass Rates & Chebyshev Polynomial Obstruction -/

def bernstein (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    f ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)

/-- Chebyshev polynomials of the first kind `T_n` defined directly via the 3-term recurrence. -/
def chebPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * chebPoly (n + 1) - chebPoly n

private lemma chebPoly_eval_cos (n : ℕ) (θ : ℝ) :
    (chebPoly n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebPoly]
    | 1 => simp [chebPoly]
    | k + 2 =>
      simp only [chebPoly, eval_sub, eval_mul, eval_ofNat, eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

private lemma chebPoly_degree_and_lc :
    ∀ n : ℕ, 1 ≤ n →
      (chebPoly n).natDegree = n ∧ (chebPoly n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [chebPoly]
    | 2 =>
      have hdef : chebPoly 2 = C (2 : ℝ) * X ^ 2 - 1 := by
        simp [chebPoly, sq, mul_assoc, ← C_ofNat]
      rw [hdef]
      constructor
      · rw [natDegree_sub_eq_left_of_natDegree_lt]
        · rw [natDegree_C_mul_X_pow 2 2 (by norm_num)]
        · rw [natDegree_C_mul_X_pow 2 2 (by norm_num), natDegree_one]; omega
      · rw [sub_eq_neg_add, leadingCoeff_add_of_degree_lt]
        · rw [leadingCoeff_C_mul_X_pow]; norm_num
        · rw [degree_neg, degree_C_mul_X_pow 2 (by norm_num : (2 : ℝ) ≠ 0), degree_one]; norm_num
    | k + 3 =>
      have ⟨hd1, hlc1⟩ := ih (k + 2) (by omega) (by omega)
      have ⟨hd0, _⟩ := ih (k + 1) (by omega) (by omega)
      have hne1 : chebPoly (k + 2) ≠ 0 := fun h0 => by
        rw [h0, leadingCoeff_zero] at hlc1
        exact absurd hlc1.symm (by positivity)
      have h2X_eq : (2 * X : Polynomial ℝ) = C (2 : ℝ) * X ^ 1 := by simp [← C_ofNat]
      have hdeg_left : (2 * X * chebPoly (k + 2)).natDegree = k + 3 := by
        have h2X : (2 * X : Polynomial ℝ) ≠ 0 := by
          intro h0; have := congrArg (eval 1) h0; norm_num at this
        rw [natDegree_mul h2X hne1, hd1, h2X_eq, natDegree_C_mul_X_pow 1 2 (by norm_num)]
        omega
      have hlc_left : (2 * X * chebPoly (k + 2)).leadingCoeff = (2 : ℝ) ^ (k + 2) := by
        rw [leadingCoeff_mul, hlc1, h2X_eq, leadingCoeff_C_mul_X_pow]
        have he : k + 2 - 1 = k + 1 := by omega
        rw [he, pow_succ]; ring
      have hlt : (chebPoly (k + 1)).degree < (2 * X * chebPoly (k + 2)).degree := by
        have hne_l : 2 * X * chebPoly (k + 2) ≠ 0 := fun h0 => by
          rw [h0, leadingCoeff_zero] at hlc_left
          exact absurd hlc_left.symm (by positivity)
        rw [degree_eq_natDegree hne_l, hdeg_left]
        by_cases h0 : chebPoly (k + 1) = 0
        · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree h0, hd0]; exact_mod_cast (by omega : k + 1 < k + 3)
      change (2 * X * chebPoly (k + 2) - chebPoly (k + 1)).natDegree = k + 3 ∧
        (2 * X * chebPoly (k + 2) - chebPoly (k + 1)).leadingCoeff = (2 : ℝ) ^ (k + 2)
      constructor
      · rw [natDegree_sub_eq_left_of_natDegree_lt (by
          have h1 : (chebPoly (k + 1)).natDegree = k + 1 := hd0; omega), hdeg_left]
      · rw [sub_eq_neg_add, leadingCoeff_add_of_degree_lt (by rwa [degree_neg]), hlc_left]

private lemma bernstein_moments (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    bernstein n (fun _ => 1) x = 1 ∧
    bernstein n id x = x ∧
    bernstein n (fun t => (t - x) ^ 2) x = x * (1 - x) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have h0 : ∀ m : ℕ, bernstein m (fun _ => 1) x = 1 := by
    intro m
    unfold bernstein
    have hbin := add_pow x (1 - x) m
    rw [show x + (1 - x) = 1 by ring, one_pow] at hbin
    calc ∑ k ∈ Finset.range (m + 1), (1 : ℝ) * (Nat.choose m k : ℝ) * x ^ k * (1 - x) ^ (m - k)
        = ∑ k ∈ Finset.range (m + 1), x ^ k * (1 - x) ^ (m - k) * (Nat.choose m k : ℝ) :=
            Finset.sum_congr rfl fun k _ => by ring
      _ = 1 := hbin.symm
  have h1 : ∀ m : ℕ, 1 ≤ m → bernstein m id x = x := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    unfold bernstein
    rw [Finset.sum_range_succ']
    simp only [id, Nat.cast_zero, zero_div, zero_mul, add_zero]
    have hrew : ∑ k ∈ Finset.range (r + 1),
        ((k + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ) *
          x ^ (k + 1) * (1 - x) ^ (r + 1 - (k + 1)) =
        x * ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) * x ^ k * (1 - x) ^ (r - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hch : (r + 1) * Nat.choose r k = (k + 1) * Nat.choose (r + 1) (k + 1) := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq r k)
      have hchR : ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ) := by exact_mod_cast hch
      have hd : ((k + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ) =
          (Nat.choose r k : ℝ) := by
        field_simp [show ((r + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        linarith
      rw [hd, pow_succ, Nat.succ_sub_succ]; ring
    rw [hrew]
    have hbin := h0 r
    unfold bernstein at hbin
    simp only [one_mul] at hbin
    rw [hbin, mul_one]
  have h2 : bernstein n (fun t => t ^ 2) x = x ^ 2 + x * (1 - x) / (n : ℝ) := by
    by_cases hn1 : n = 1
    · subst hn1
      unfold bernstein
      simp [Finset.sum_range_succ]; ring
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [show 2 + r = r + 2 by omega]
      have hsplit : bernstein (r + 2) (fun t => t ^ 2) x =
          (1 / ((r + 2 : ℕ) : ℝ)) * bernstein (r + 2) id x +
            (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) * x ^ 2 := by
        have hfall : ∑ k ∈ Finset.range (r + 3),
            ((k : ℝ) * ((k : ℝ) - 1)) * (Nat.choose (r + 2) k : ℝ) *
              x ^ k * (1 - x) ^ (r + 2 - k) =
            ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * x ^ 2 := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hz0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * (Nat.choose (r + 2) 0 : ℝ) *
              x ^ 0 * (1 - x) ^ (r + 2 - 0) = 0 := by norm_num
          have hz1 : (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) *
              (Nat.choose (r + 2) (0 + 1) : ℝ) * x ^ (0 + 1) * (1 - x) ^ (r + 2 - (0 + 1)) = 0 := by
            norm_num
          rw [hz0, hz1, add_zero, add_zero]
          have hrew : ∑ k ∈ Finset.range (r + 1),
              (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) * (Nat.choose (r + 2) (k + 2) : ℝ) *
                x ^ (k + 2) * (1 - x) ^ (r + 2 - (k + 2)) =
              ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * x ^ 2 *
                ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) * x ^ k * (1 - x) ^ (r - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1c : ((k + 2 : ℕ) : ℝ) * (Nat.choose (r + 2) (k + 2) : ℝ) =
                ((r + 2 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ) := by
              have hc : (k + 2) * Nat.choose (r + 2) (k + 2) = (r + 2) * Nat.choose (r + 1) (k + 1) := by
                linarith [Nat.add_one_mul_choose_eq (r + 1) (k + 1)]
              exact_mod_cast hc
            have h2c : ((k + 1 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ) =
                ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) := by
              have hc : (k + 1) * Nat.choose (r + 1) (k + 1) = (r + 1) * Nat.choose r k := by
                linarith [Nat.add_one_mul_choose_eq r k]
              exact_mod_cast hc
            have hsub1 : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hsub1, show ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose (r + 2) (k + 2) : ℝ) =
                ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * (Nat.choose (r + 2) (k + 2) : ℝ)) by ring,
                h1c, show ((k + 1 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ)) =
                ((r + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (Nat.choose (r + 1) (k + 1) : ℝ)) by ring,
                h2c, pow_add, show r + 2 - (k + 2) = r - k by omega]
            ring
          rw [hrew]
          have hbin := h0 r
          unfold bernstein at hbin
          simp only [one_mul] at hbin
          rw [hbin, mul_one]
        unfold bernstein
        have hpt : ∀ k ∈ Finset.range (r + 3),
            ((k : ℝ) / ((r + 2 : ℕ) : ℝ)) ^ 2 * (Nat.choose (r + 2) k : ℝ) *
              x ^ k * (1 - x) ^ (r + 2 - k) =
            (1 / ((r + 2 : ℕ) : ℝ)) *
              (id ((k : ℝ) / ((r + 2 : ℕ) : ℝ)) * (Nat.choose (r + 2) k : ℝ) *
                x ^ k * (1 - x) ^ (r + 2 - k)) +
            (1 / ((r + 2 : ℕ) : ℝ) ^ 2) *
              (((k : ℝ) * ((k : ℝ) - 1)) * (Nat.choose (r + 2) k : ℝ) *
                x ^ k * (1 - x) ^ (r + 2 - k)) := by
          intro k _; simp only [id]; field_simp [show ((r + 2 : ℕ) : ℝ) ≠ 0 by positivity]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfall]
        field_simp [show ((r + 2 : ℕ) : ℝ) ≠ 0 by positivity]
      rw [hsplit, h1 (r + 2) (by omega)]
      have heq : ((r + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [heq]; field_simp [show ((r + 2 : ℕ) : ℝ) ≠ 0 by positivity]; ring
  refine ⟨h0 n, h1 n hn, ?_⟩
  have hexp : bernstein n (fun t => (t - x) ^ 2) x =
      bernstein n (fun t => t ^ 2) x - 2 * x * bernstein n id x + x ^ 2 * bernstein n (fun _ => 1) x := by
    unfold bernstein
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [id]; ring
  rw [hexp, h2, h1 n hn, h0 n]
  ring

private lemma cheb_alt_lower_bound (D : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ D) :
    ∃ j : Fin (D + 2),
      1 ≤ |p.eval (Real.cos ((j : ℝ) * Real.pi / ((D : ℝ) + 1))) - Real.cos ((j : ℝ) * Real.pi)| := by
  by_contra hall
  push_neg at hall
  let pts : Fin (D + 2) → ℝ := fun j => Real.cos ((j : ℝ) * Real.pi / ((D : ℝ) + 1))
  have hpts_anti : StrictAnti pts := by
    intro i j hij
    apply Real.strictAntiOn_cos
    · refine ⟨by positivity, ?_⟩
      have hle : (i : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast (show i.val ≤ D + 1 by omega)
      exact (div_le_iff₀ (by positivity : 0 < (D : ℝ) + 1)).mpr (by nlinarith [Real.pi_pos])
    · refine ⟨by positivity, ?_⟩
      have hle : (j : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast (show j.val ≤ D + 1 by omega)
      exact (div_le_iff₀ (by positivity : 0 < (D : ℝ) + 1)).mpr (by nlinarith [Real.pi_pos])
    · exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos) (by positivity)
  have hsign : ∀ j : Fin (D + 2), 0 < (-1 : ℝ) ^ j.val * p.eval (pts j) := by
    intro j
    have hcos : Real.cos ((j : ℝ) * Real.pi) = (-1 : ℝ) ^ j.val := Real.cos_nat_mul_pi j.val
    have hlt := hall j
    rw [hcos] at hlt
    have hsq : ((-1 : ℝ) ^ j.val) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmul : |(-1 : ℝ) ^ j.val * p.eval (pts j) - 1| < 1 := by
      have : (-1 : ℝ) ^ j.val * p.eval (pts j) - 1 =
          (-1 : ℝ) ^ j.val * (p.eval (pts j) - (-1 : ℝ) ^ j.val) := by
        nlinarith
      rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hlt
    linarith [(abs_lt.mp hmul).1]
  have hroots : ∀ j : Fin (D + 1), ∃ r ∈ Set.Ioo (pts j.succ) (pts j.castSucc), p.eval r = 0 := by
    intro j
    have hlt : pts j.succ < pts j.castSucc := hpts_anti j.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (pts j.succ) (pts j.castSucc)) :=
      p.continuous.continuousOn
    have h0 : p.eval (pts j.castSucc) * p.eval (pts j.succ) < 0 := by
      have hs1 := hsign j.castSucc
      have hs2 := hsign j.succ
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ] at hs1 hs2
      have hsq : ((-1 : ℝ) ^ j.val) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    by_cases hp1 : 0 < p.eval (pts j.castSucc)
    · have hp2 : p.eval (pts j.succ) < 0 := by nlinarith
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hlt.le hcont ⟨hp2.le, hp1.le⟩
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun he => by subst he; linarith,
        lt_of_le_of_ne hr.2 fun he => by subst he; linarith⟩, hfr⟩
    · have hp1' : p.eval (pts j.castSucc) < 0 := lt_of_le_of_ne (not_lt.mp hp1) fun he => by
        rw [he, zero_mul] at h0; exact lt_irrefl 0 h0
      have hp2 : 0 < p.eval (pts j.succ) := by nlinarith
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hlt.le hcont ⟨hp1'.le, hp2.le⟩
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun he => by subst he; linarith,
        lt_of_le_of_ne hr.2 fun he => by subst he; linarith⟩, hfr⟩
  choose r hr_mem hr_zero using hroots
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1' : pts j.castSucc ≤ pts i.succ := hpts_anti.antitone (by
        change i.val + 1 ≤ j.val; omega)
      linarith [(hr_mem i).1, (hr_mem j).2, hij]
    · have h1' : pts i.castSucc ≤ pts j.succ := hpts_anti.antitone (by
        change j.val + 1 ≤ i.val; omega)
      linarith [(hr_mem j).1, (hr_mem i).2, hij]
  have hp_ne : p ≠ 0 := fun h0 => by
    have := hsign 0; simp [h0] at this
  have hsub : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def]
    exact hr_zero j
  have hcard_ge : D + 1 ≤ p.roots.card := by
    calc D + 1 = (Finset.univ.image r).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have hcard_le : p.roots.card ≤ p.natDegree := card_roots' p
  omega

/-- **Theorem 3 (`A-11`)**: Exact Bernstein moments, Popoviciu Lipschitz `L/(2√n)` and `C²` `M/(8n)`
rates, Chebyshev minimal-deviation `≥ 1/2^D` theorem (with exact attainment), and width-independent
polynomial-activation impossibility! -/
theorem bernstein_rate_and_chebyshev_polynomial_obstruction :
    -- (1) Exact Bernstein moments & quantitative Lipschitz / C² rates
    (∀ (n : ℕ) (_hn : 1 ≤ n) (x : ℝ),
      bernstein n (fun _ => 1) x = 1 ∧
      bernstein n id x = x ∧
      bernstein n (fun t => (t - x) ^ 2) x = x * (1 - x) / (n : ℝ)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (f : ℝ → ℝ) (L : ℝ) (_hL : 0 ≤ L)
      (_hlip : ∀ s t, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → |f s - f t| ≤ L * |s - t|)
      (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |bernstein n f x - f x| ≤ L * Real.sqrt (x * (1 - x) / (n : ℝ)) ∧
      |bernstein n f x - f x| ≤ L / (2 * Real.sqrt n)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (f : ℝ → ℝ) (x g M : ℝ) (_hM : 0 ≤ M)
      (_htay : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - f x - g * (t - x)| ≤ (M / 2) * (t - x) ^ 2),
      x ∈ Set.Icc (0 : ℝ) 1 →
      |bernstein n f x - f x| ≤ M / (8 * (n : ℝ))) ∧
    -- (2) Chebyshev alternating-point & monic minimal-deviation theorem (all D)
    (∀ (D : ℕ) (p : Polynomial ℝ), p.natDegree ≤ D →
      ∃ j : Fin (D + 2),
        1 ≤ |p.eval (Real.cos ((j : ℝ) * Real.pi / ((D : ℝ) + 1))) - Real.cos ((j : ℝ) * Real.pi)|) ∧
    (∀ (D : ℕ),
      (∀ q : Polynomial ℝ, q.natDegree ≤ D →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / (2 : ℝ) ^ D ≤ |x ^ (D + 1) - q.eval x|) ∧
      ∃ qstar : Polynomial ℝ, qstar.natDegree ≤ D ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x ^ (D + 1) - qstar.eval x| ≤ 1 / (2 : ℝ) ^ D) ∧
    -- (3) Width-independent polynomial-activation impossibility (degree ≤ D, ANY width m)
    (∀ (D m : ℕ) (c : ℝ) (a w b : Fin m → ℝ) (deg : Fin m → ℕ),
      (∀ r : Fin m, deg r ≤ D) →
      let net : ℝ → ℝ := fun x => c + ∑ r : Fin m, a r * (w r * x + b r) ^ deg r
      ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ |net x - (chebPoly (D + 1)).eval x|) := by
  refine ⟨bernstein_moments, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn f L hL hlip x ⟨hx0, hx1⟩
    have ⟨hm0, _, hm2⟩ := bernstein_moments n hn x
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    let wt : ℕ → ℝ := fun k => (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)
    have h1mx : 0 ≤ 1 - x := by linarith
    have hwt_nn : ∀ k, 0 ≤ wt k := fun k => by
      dsimp [wt]; positivity
    have hwt_sum : ∑ k ∈ Finset.range (n + 1), wt k = 1 := by
      simpa [bernstein, wt, one_mul] using hm0
    have hdiff : bernstein n f x - f x =
        ∑ k ∈ Finset.range (n + 1), wt k * (f ((k : ℝ) / n) - f x) := by
      have hfx : f x = ∑ k ∈ Finset.range (n + 1), wt k * f x := by
        rw [← Finset.sum_mul, hwt_sum, one_mul]
      unfold bernstein
      calc ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / ↑n) * ↑(n.choose k) * x ^ k * (1 - x) ^ (n - k) - f x
          = ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / ↑n) * ↑(n.choose k) * x ^ k * (1 - x) ^ (n - k) -
              ∑ k ∈ Finset.range (n + 1), wt k * f x := by rw [← hfx]
        _ = ∑ k ∈ Finset.range (n + 1), wt k * (f ((k : ℝ) / n) - f x) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => by dsimp only [wt]; ring
    have hbound1 : |bernstein n f x - f x| ≤
        L * ∑ k ∈ Finset.range (n + 1), wt k * |(k : ℝ) / n - x| := by
      rw [hdiff]
      calc |∑ k ∈ Finset.range (n + 1), wt k * (f ((k : ℝ) / n) - f x)|
          ≤ ∑ k ∈ Finset.range (n + 1), |wt k * (f ((k : ℝ) / n) - f x)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (n + 1), wt k * |f ((k : ℝ) / n) - f x| :=
              Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hwt_nn k)]
        _ ≤ ∑ k ∈ Finset.range (n + 1), wt k * (L * |(k : ℝ) / n - x|) := by
              refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hwt_nn k)
              have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hmem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨by positivity, (div_le_one hnpos).mpr (by exact_mod_cast hk_le)⟩
              exact hlip _ x hmem ⟨hx0, hx1⟩
        _ = L * ∑ k ∈ Finset.range (n + 1), wt k * |(k : ℝ) / n - x| := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have hcs : (∑ k ∈ Finset.range (n + 1), wt k * |(k : ℝ) / n - x|) ^ 2 ≤
        x * (1 - x) / (n : ℝ) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
        (fun k => Real.sqrt (wt k))
        (fun k => Real.sqrt (wt k) * |(k : ℝ) / n - x|)
      have hL : ∑ k ∈ Finset.range (n + 1),
          Real.sqrt (wt k) * (Real.sqrt (wt k) * |(k : ℝ) / n - x|) =
          ∑ k ∈ Finset.range (n + 1), wt k * |(k : ℝ) / n - x| :=
        Finset.sum_congr rfl fun k _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn k)]
      have hR1 : ∑ k ∈ Finset.range (n + 1), Real.sqrt (wt k) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hwt_nn k), hwt_sum]
      have hR2 : ∑ k ∈ Finset.range (n + 1), (Real.sqrt (wt k) * |(k : ℝ) / n - x|) ^ 2 =
          x * (1 - x) / (n : ℝ) := by
        rw [← hm2]; unfold bernstein
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hwt_nn k), sq_abs]; simp only [wt]; ring
      rw [hL, hR1, hR2, one_mul] at h1; exact h1
    have hsqrt_le : ∑ k ∈ Finset.range (n + 1), wt k * |(k : ℝ) / n - x| ≤
        Real.sqrt (x * (1 - x) / (n : ℝ)) := by
      have hnn : 0 ≤ ∑ k ∈ Finset.range (n + 1), wt k * |(k : ℝ) / n - x| :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hwt_nn k) (abs_nonneg _)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hcs) (Real.sqrt_nonneg _)
    have hres1 : |bernstein n f x - f x| ≤ L * Real.sqrt (x * (1 - x) / (n : ℝ)) :=
      le_trans hbound1 (mul_le_mul_of_nonneg_left hsqrt_le hL)
    refine ⟨hres1, ?_⟩
    have hmax : Real.sqrt (x * (1 - x) / (n : ℝ)) ≤ 1 / (2 * Real.sqrt n) := by
      have h1 : x * (1 - x) / (n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x - 1 / 2)]) hnpos.le
      have h2 : (1 / (2 * Real.sqrt n)) ^ 2 = (1 / 4 : ℝ) / (n : ℝ) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hnpos.le]; ring
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity), h2]; exact h1) (by positivity)
    exact le_trans hres1 (by
      have := mul_le_mul_of_nonneg_left hmax hL
      linarith [show L * (1 / (2 * Real.sqrt n)) = L / (2 * Real.sqrt n) by ring])
  · intro n hn f x g M hM htay ⟨hx0, hx1⟩
    have ⟨hm0, hm1, hm2⟩ := bernstein_moments n hn x
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    let wt : ℕ → ℝ := fun k => (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)
    have h1mx : 0 ≤ 1 - x := by linarith
    have hwt_nn : ∀ k, 0 ≤ wt k := fun k => by dsimp [wt]; positivity
    have hwt_sum : ∑ k ∈ Finset.range (n + 1), wt k = 1 := by
      simpa [bernstein, wt, one_mul] using hm0
    have hlin0 : ∑ k ∈ Finset.range (n + 1), wt k * ((k : ℝ) / n - x) = 0 := by
      have h := hm1; unfold bernstein at h
      simp only [id] at h
      rw [show ∑ k ∈ Finset.range (n + 1), wt k * ((k : ℝ) / n - x) =
          (∑ k ∈ Finset.range (n + 1), wt k * ((k : ℝ) / n)) -
            (∑ k ∈ Finset.range (n + 1), wt k) * x by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring]
      rw [hwt_sum, one_mul]
      have hsum : ∑ k ∈ Finset.range (n + 1), wt k * ((k : ℝ) / n) = x := by
        rw [← h]; exact Finset.sum_congr rfl fun k _ => by simp only [wt]; ring
      rw [hsum, sub_self]
    have hdiff : bernstein n f x - f x =
        ∑ k ∈ Finset.range (n + 1), wt k * (f ((k : ℝ) / n) - f x - g * ((k : ℝ) / n - x)) := by
      have h1 : ∑ k ∈ Finset.range (n + 1), wt k * f x = f x := by
        rw [← Finset.sum_mul, hwt_sum, one_mul]
      have h2 : ∑ k ∈ Finset.range (n + 1), wt k * (g * ((k : ℝ) / n - x)) = 0 := by
        rw [show ∑ k ∈ Finset.range (n + 1), wt k * (g * ((k : ℝ) / n - x)) =
            g * ∑ k ∈ Finset.range (n + 1), wt k * ((k : ℝ) / n - x) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
        rw [hlin0, mul_zero]
      unfold bernstein
      rw [show ∑ k ∈ Finset.range (n + 1), wt k * (f ((k : ℝ) / n) - f x - g * ((k : ℝ) / n - x)) =
          (∑ k ∈ Finset.range (n + 1), wt k * f ((k : ℝ) / n)) -
          (∑ k ∈ Finset.range (n + 1), wt k * f x) -
          (∑ k ∈ Finset.range (n + 1), wt k * (g * ((k : ℝ) / n - x))) by
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring]
      rw [h1, h2, sub_zero]
      congr 1; exact Finset.sum_congr rfl fun k _ => by simp only [wt]; ring
    calc |bernstein n f x - f x|
        ≤ ∑ k ∈ Finset.range (n + 1), wt k * |f ((k : ℝ) / n) - f x - g * ((k : ℝ) / n - x)| := by
            rw [hdiff]
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun k _ => by rw [abs_mul, abs_of_nonneg (hwt_nn k)])
      _ ≤ ∑ k ∈ Finset.range (n + 1), wt k * ((M / 2) * ((k : ℝ) / n - x) ^ 2) := by
            refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hwt_nn k)
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact htay _ ⟨by positivity, (div_le_one hnpos).mpr (by exact_mod_cast hk_le)⟩
      _ = (M / 2) * (x * (1 - x) / (n : ℝ)) := by
            rw [← hm2]; unfold bernstein; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by simp only [wt]; ring
      _ ≤ M / (8 * (n : ℝ)) := by
            have h1 : x * (1 - x) / (n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x - 1 / 2)]) hnpos.le
            have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ M / 2)
            linarith [show (M / 2) * ((1 / 4 : ℝ) / (n : ℝ)) = M / (8 * (n : ℝ)) by ring]
  · exact cheb_alt_lower_bound
  · intro D
    have ⟨hdeg, hlc⟩ := chebPoly_degree_and_lc (D + 1) (by omega)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
    let qstar : Polynomial ℝ := X ^ (D + 1) - C (1 / (2 : ℝ) ^ D) * chebPoly (D + 1)
    have hqstar_deg : qstar.natDegree ≤ D := by
      have hterm_deg : (C (1 / (2 : ℝ) ^ D) * chebPoly (D + 1)).natDegree = D + 1 := by
        rw [natDegree_C_mul (by positivity : (1 / (2 : ℝ) ^ D) ≠ 0), hdeg]
      have hterm_lc : (C (1 / (2 : ℝ) ^ D) * chebPoly (D + 1)).leadingCoeff = 1 := by
        rw [leadingCoeff_mul, leadingCoeff_C, hlc]
        simp only [Nat.add_sub_cancel]
        field_simp [h2pos.ne']
      have hlt_deg : ∀ (a b : Polynomial ℝ), a.natDegree = D + 1 → b.natDegree = D + 1 →
          a.leadingCoeff = 1 → b.leadingCoeff = 1 → (a - b).natDegree ≤ D := by
        intro a b ha hb hla hlb
        refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [coeff_sub]
        by_cases hk1 : k = D + 1
        · subst hk1
          have hca : a.coeff (D + 1) = 1 := by rw [← ha]; exact hla
          have hcb : b.coeff (D + 1) = 1 := by rw [← hb]; exact hlb
          rw [hca, hcb, sub_self]
        · have hgt : D + 1 < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
            sub_self]
      exact hlt_deg (X ^ (D + 1)) (C (1 / (2 : ℝ) ^ D) * chebPoly (D + 1))
        (natDegree_X_pow (D + 1)) hterm_deg (leadingCoeff_X_pow (D + 1)) hterm_lc
    constructor
    · intro q hq
      let p : Polynomial ℝ := C ((2 : ℝ) ^ D) * (q - qstar)
      have hp_deg : p.natDegree ≤ D :=
        le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_sub_le _ _) (max_le hq hqstar_deg))
      obtain ⟨j, hj⟩ := cheb_alt_lower_bound D p hp_deg
      let x : ℝ := Real.cos ((j : ℝ) * Real.pi / ((D : ℝ) + 1))
      refine ⟨x, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ?_⟩
      have hcheb : (chebPoly (D + 1)).eval x = Real.cos ((j : ℝ) * Real.pi) := by
        rw [chebPoly_eval_cos]
        congr 1; push_cast; field_simp [show (D : ℝ) + 1 ≠ 0 by positivity]
      have hpeval : p.eval x - Real.cos ((j : ℝ) * Real.pi) =
          (2 : ℝ) ^ D * (q.eval x - x ^ (D + 1)) := by
        simp only [p, qstar, eval_mul, eval_C, eval_sub, eval_pow, eval_X, ← hcheb]
        field_simp [h2pos.ne']; ring
      rw [hpeval, abs_mul, abs_of_pos h2pos, abs_sub_comm] at hj
      exact (div_le_iff₀ h2pos).mpr (by linarith)
    · refine ⟨qstar, hqstar_deg, fun x ⟨hx0, hx1⟩ => ?_⟩
      have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx0 hx1
      have hcheb : (chebPoly (D + 1)).eval x = Real.cos (((D + 1 : ℕ) : ℝ) * Real.arccos x) := by
        conv_lhs => rw [← hcos]
        exact chebPoly_eval_cos (D + 1) (Real.arccos x)
      have heval : x ^ (D + 1) - qstar.eval x =
          (1 / (2 : ℝ) ^ D) * (chebPoly (D + 1)).eval x := by
        simp only [qstar, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; ring
      rw [heval, abs_mul, abs_of_pos (div_pos one_pos h2pos), hcheb]
      have hb : |Real.cos (((D + 1 : ℕ) : ℝ) * Real.arccos x)| ≤ 1 := Real.abs_cos_le_one _
      calc (1 / (2 : ℝ) ^ D) * |Real.cos (((D + 1 : ℕ) : ℝ) * Real.arccos x)|
          ≤ (1 / (2 : ℝ) ^ D) * 1 := mul_le_mul_of_nonneg_left hb (div_pos one_pos h2pos).le
        _ = 1 / (2 : ℝ) ^ D := mul_one _
  · intro D m c a w b deg hdeg net
    let p : Polynomial ℝ := C c + ∑ r : Fin m, C (a r) * (C (w r) * X + C (b r)) ^ deg r
    have hp_deg : p.natDegree ≤ D := by
      refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
      refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun r _ => ?_)
      refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_pow_le) ?_)
      have hlin : (C (w r) * X + C (b r)).natDegree ≤ 1 :=
        le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) (by simp)) (by simp))
      calc deg r * (C (w r) * X + C (b r)).natDegree
          ≤ deg r * 1 := Nat.mul_le_mul_left _ hlin
        _ = deg r := mul_one _
        _ ≤ D := hdeg r
    obtain ⟨j, hj⟩ := cheb_alt_lower_bound D p hp_deg
    let x : ℝ := Real.cos ((j : ℝ) * Real.pi / ((D : ℝ) + 1))
    refine ⟨x, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ?_⟩
    have hnet : p.eval x = net x := by
      simp [p, net, eval_finset_sum]
    have hcheb : (chebPoly (D + 1)).eval x = Real.cos ((j : ℝ) * Real.pi) := by
      rw [chebPoly_eval_cos]
      congr 1; push_cast; field_simp [show (D : ℝ) + 1 ≠ 0 by positivity]
    rwa [hnet, ← hcheb] at hj

/-! ### Part 4: Concrete Numerical Witnesses -/

/-- **Theorem 4 (`A-11`)**: Concrete witnesses for Maurey–Barron (`1/4`), `d = 2` Walsh
Kolmogorov width (`3/4`), Yarotsky `K = 3` (`≤ 1/256`, exact `= 1/256` at `1/16`), shallow `m = 3`
ReLU lower bound (`≥ 1/128`), Bernstein `n = 4` on `x²` (`= 1/16`), and Chebyshev `D = 2` (`≥ 1/4`,
exact attainment at `(3/4) X`). -/
theorem approx_barron_yarotsky_a45_witness :
    -- (1) Maurey–Barron witness (Ω = Fin 2, g = ±1, p = 1/2, m = 4): var = 1/4
    ((∑ s : Fin 4 → Fin 2, (∏ _j : Fin 4, (1 / 2 : ℝ)) *
        ((1 / 4 : ℝ) * ∑ j : Fin 4, (if s j = 0 then (1 : ℝ) else -1) - 0) ^ 2) = 1 / 4) ∧
    -- (2) d = 2 Walsh Kolmogorov width (m = 1): some parity has error ≥ 3/4
    (∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2 → Bool)),
      (∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0) →
      ∃ S : Fin 2 → Bool, ∀ c : Fin 1 → ℝ,
        3 / 4 ≤ ‖walshBasis 2 S - ∑ r : Fin 1, c r • v r‖ ^ 2) ∧
    -- (3) Yarotsky K = 3: error ≤ 1/256 everywhere, exact = 1/256 at 1/16, exact 1/4 at 1/2
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ yarotskySq 3 x - x ^ 2 ∧ yarotskySq 3 x - x ^ 2 ≤ 1 / 256) ∧
      yarotskySq 3 (1 / 16) - (1 / 16 : ℝ) ^ 2 = 1 / 256 ∧
      yarotskySq 3 (1 / 2) = 1 / 4) ∧
    -- (4) Shallow m = 3 ReLU lower bound: error ≥ 1/128 (already 2× worse than Yarotsky K = 3!)
    (∀ (c w₀ : ℝ) (a b : Fin 3 → ℝ),
      ∃ x ∈ Set.Icc (0 : ℝ) 1,
        1 / 128 ≤ |(c + w₀ * x + ∑ r : Fin 3, a r * relu (x - b r)) - x ^ 2|) ∧
    -- (5) Bernstein n = 4 on f(x) = x² at x = 1/2: exact attainment = 1/16
    (bernstein 4 (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2 = 1 / 16) ∧
    -- (6) Chebyshev D = 2: deviation ≥ 1/4, exact equality attained by q* = (3/4) X
    ((∀ q : Polynomial ℝ, q.natDegree ≤ 2 →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / 4 ≤ |x ^ 3 - q.eval x|) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x ^ 3 - (3 / 4 : ℝ) * x| ≤ 1 / 4) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · have h := (maurey_barron_and_kolmogorov_width.{0}.1 (Ω := Fin 2) (E := ℝ)
      (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)
      (fun i => if i = 0 then (1 : ℝ) else -1) 1 (by norm_num)
      (fun i => by fin_cases i <;> norm_num) 4 (by norm_num)).1
    have hmean : ∑ ω : Fin 2, (1 / 2 : ℝ) • (if ω = 0 then (1 : ℝ) else -1) = 0 := by
      simp [Fin.sum_univ_two]
    have hsq : ∑ ω : Fin 2, (1 / 2 : ℝ) * ‖if ω = 0 then (1 : ℝ) else -1‖ ^ 2 = 1 := by
      simp
    rw [hmean, hsq] at h
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h ⊢
    norm_num at h ⊢
    exact h
  · intro v hv
    have h := maurey_barron_and_kolmogorov_width.{0}.2.2.2 2 1 (by norm_num) v hv
    norm_num at h ⊢; exact h
  · intro x hx
    have h := yarotsky_exponential_depth_and_shallow_lower_bound.1 3 x hx
    norm_num at h ⊢; exact h
  · have h := (yarotsky_exponential_depth_and_shallow_lower_bound.2.1 3).1
    norm_num at h ⊢; exact h
  · have h := (yarotsky_exponential_depth_and_shallow_lower_bound.2.1 3).2 4 (by norm_num)
    norm_num at h ⊢; exact h
  · intro c w₀ a b
    have h := yarotsky_exponential_depth_and_shallow_lower_bound.2.2.2.1 3 c w₀ a b
    norm_num at h ⊢; exact h
  · unfold bernstein
    simp [Finset.sum_range_succ, Nat.choose]
    norm_num
  · intro q hq
    have h := (bernstein_rate_and_chebyshev_polynomial_obstruction.2.2.2.2.1 2).1 q hq
    norm_num at h ⊢; exact h
  · intro x ⟨hx0, hx1⟩
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx0 hx1
    have h3 : (chebPoly 3).eval x = 4 * x ^ 3 - 3 * x := by
      simp only [chebPoly, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]; ring
    have hev : (chebPoly 3).eval x = Real.cos (3 * Real.arccos x) := by
      conv_lhs => rw [← hcos]
      simpa using chebPoly_eval_cos 3 (Real.arccos x)
    have hrew : x ^ 3 - (3 / 4 : ℝ) * x = (1 / 4 : ℝ) * Real.cos (3 * Real.arccos x) := by
      linarith
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [Real.abs_cos_le_one (3 * Real.arccos x)]

end

end TheoryLab.NNSubRiemannian.A45
