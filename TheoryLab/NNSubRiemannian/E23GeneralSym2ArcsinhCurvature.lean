import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.E16MatrixArcsinh
import TheoryLab.NNSubRiemannian.E21ConeCurvatureAndArcsinh
import TheoryLab.NNSubRiemannian.E22ArcsinhCurvatureAndScalarLimit

/-!
# E23: Complete All-`Sym(2)` Unbalanced `L = 2` Arcsinh Riemann Tensor, Global Non-Scalar Negative Curvature Theorem (`K ≥ 0 ⇔ P = λ I₂`) & 3-Regime Rich-Limit Cone Trichotomy

1. **Generalized Diagonal-Inverse Normal-Frame Riemann Formula (`riemannDown_of_diag_inv`)**:
   - Extends `E22.riemannDown_of_scalar_inv` to arbitrary invertible diagonal frames
     `g x₀ = diag(d⁻¹)`, `gInv x₀ = diag(d)`.
2. **Exact All-`Sym(2)` Riemann Tensor at Arbitrary `P = diag(a, b)` (`a, b ∈ ℝ, c > 0`)**:
   - With `s_a = √(4a² + c²)`, `s_b = √(4b² + c²)`, `S = s_a + s_b`:
     - `R_{0110} = 0` (`K(E₀, E₁) = 0`),
     - `K(E₀, E₂) = ((c² + s_a s_b) S + 4 s_a b (2a - b)) / (s_a² S²)`,
     - `K(E₁, E₂) = ((c² + s_a s_b) S + 4 s_b a (2b - a)) / (s_b² S²)`,
     - `R_{0221} = R_{1220} = -4 (c² + s_a s_b + 2ab) / (s_a s_b S³)`,
       `K_off = -2 (c² + s_a s_b + 2ab) / (√(s_a s_b) S²)`.
   - At scalar points `a = b`, ALL 81 components obey `R_{ijkl} = -((3a² + c²)/s⁵) ω(i,j) ω(k,l)`
     where `ω = (dx₀ - dx₁) ∧ dx₂` (verified via pure-integer tensor identities).
3. **The Jewel Identity & Global Non-Scalar Negative Curvature `iff`**:
   - Proves `K₀₂ K₁₂ - K_off² = -8 c² (a - b)² (c² + s_a s_b - 4ab) / (s_a² s_b² S⁴)`,
   - Proves `(s_a s_b)² - (4ab + c²)² = 4 c² (a - b)² ≥ 0 ⇒ c² + s_a s_b - 4ab ≥ 2c² > 0`,
   - Proves `(∀ u v, 0 ≤ K(u, v)) ↔ a = b` on diagonal matrices — and via full `O(2)`
     equivariance, `(∀ u v, 0 ≤ K(u, v)) ↔ ∃ λ, sym2Mat z = λ • I₂` on ALL of `Sym(2)`!
     Thus Bures-Wasserstein's `K ≥ 0` law breaks immediately for ANY `c > 0` and ANY
     non-scalar `P ∈ Sym(2)`, **even strictly inside `SPD(2)`**!
4. **Rank-1 Boundary Singularity, 3-Regime Rich Limit (`c → 0⁺`) & Lazy Limit (`c → ∞`)**:
   - Rank-1 `b = 0`: `K₀₂ = c/s_a² → 0`, `K₁₂ = 2/(s_a+c)`, `det = -2c(s_a-c)/(s_a²(s_a+c)²)`,
     and finite limit `R_scal(a, 0) → 2/|a|` (`a ≠ 0`).
   - Same-sign `a b > 0` (`c → 0⁺`): `R_scal → +3/(|a|+|b|)` (positive Takatsu/BW cone), `det → 0⁻`.
   - Indefinite `a b < 0` (`c → 0⁺`): `R_scal → -1/(|a|+|b|)` (anti-Wasserstein cone, `-1/3` ratio!), `det → 0⁻`.
   - Lazy `c → ∞`: `c⁴ · det → -(a-b)²`, `c · R_scal → 4`.
5. **Exact Concrete Witnesses**:
   - Strictly SPD negative curvature `(c = 1, a = 2, b = 1)`;
   - Rank-1 pure rational `(c = 3, a = 2, b = 0)`: `3/25`, `1/4`, `37/50`, `-3/400`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Local Calculus Helpers & Diagonal-Inverse Normal-Frame Riemann Formula -/

private def e23BasisVec {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

private lemma e23_update_eq_add_smul {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Function.update x i t = x + (t - x i) • e23BasisVec i := by
  ext j
  by_cases h : j = i
  · subst h; simp [e23BasisVec]
  · simp [Function.update_of_ne h, e23BasisVec, Pi.single_eq_of_ne h]

private lemma e23_line_cont {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (fun t : ℝ => Function.update x i t) := by
  have heq : (fun t : ℝ => Function.update x i t) = fun t => x + (t - x i) • e23BasisVec i :=
    funext (e23_update_eq_add_smul x i)
  rw [heq]
  exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

private lemma e23_line_eventually {n : ℕ} {P : (Fin n → ℝ) → Prop} {x : Fin n → ℝ} (i : Fin n)
    (h : ∀ᶠ y in nhds x, P y) : ∀ᶠ t in nhds (x i), P (Function.update x i t) := by
  have hc : Filter.Tendsto (fun t : ℝ => Function.update x i t) (nhds (x i)) (nhds x) := by
    simpa [Function.update_eq_self] using ((e23_line_cont x i).continuousAt (x := x i)).tendsto
  exact hc.eventually h

private lemma e23_line_hasDerivAt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t) (e23BasisVec i) (x i) := by
  have heq : (fun t : ℝ => Function.update x i t) = fun t => x + (t - x i) • e23BasisVec i :=
    funext (e23_update_eq_add_smul x i)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => t - x i) 1 (x i) := (hasDerivAt_id (x i)).sub_const (x i)
  simpa using (h1.smul_const (e23BasisVec i)).const_add x

private lemma e23_partDeriv_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    partDeriv i f x = fderiv ℝ f x (e23BasisVec i) := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) (e23_line_hasDerivAt x i)).deriv

private lemma e23_line_hasDerivAt_f {n : ℕ} {f : (Fin n → ℝ) → ℝ} (i : Fin n) {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (partDeriv i f x) (x i) := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  rw [e23_partDeriv_eq_fderiv i hf]
  exact hfd.comp_hasDerivAt (x i) (e23_line_hasDerivAt x i)

private lemma e23_partDeriv_diff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (i : Fin n) (hf : ContDiffAt ℝ 2 f x₀) :
    DifferentiableAt ℝ (partDeriv i f) x₀ := by
  have hev : partDeriv i f =ᶠ[nhds x₀] fun x => fderiv ℝ f x (e23BasisVec i) :=
    Filter.Eventually.mono (hf.eventually (by norm_num)) fun x hx =>
      e23_partDeriv_eq_fderiv i (hx.differentiableAt (by norm_num))
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ (e23BasisVec i)).hasFDerivAt.comp x₀
    hfd_diff.hasFDerivAt).differentiableAt.congr_of_eventuallyEq hev

/-- **Diagonal-Inverse Normal-Frame Riemann Formula**:
Whenever `g` and `gInv` are `C²` at `x₀`, mutually inverse near `x₀`, and `g x₀ = diag(d⁻¹)`,
`gInv x₀ = diag(d)` (`∀ i, d i ≠ 0`), computes exact `∂_i g(x₀)`, `∂_i ∂_j g(x₀)`, `Γ^k_{ij}(x₀)`,
and `R_{ijkl}(x₀)` purely from `d`, `∂_i gInv(x₀)`, and `∂_i ∂_j gInv(x₀)`. -/
theorem riemannDown_of_diag_inv {n : ℕ}
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {d : Fin n → ℝ}
    (hd : ∀ i, d i ≠ 0)
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x₀)
    (hK_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => gInv y a b) x₀)
    (hinv_ev : ∀ᶠ y in nhds x₀, g y * gInv y = 1 ∧ gInv y * g y = 1)
    (hg0 : g x₀ = Matrix.diagonal (fun i => (d i)⁻¹))
    (hK0 : gInv x₀ = Matrix.diagonal d) :
    let d1g : Fin n → Fin n → Fin n → ℝ := fun i r q =>
      -((d r)⁻¹ * partDeriv i (fun y => gInv y r q) x₀ * (d q)⁻¹)
    let d2g : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j r q =>
      -((d r)⁻¹ * partDeriv i (partDeriv j (fun y => gInv y r q)) x₀ * (d q)⁻¹) +
      (d r)⁻¹ * (d q)⁻¹ * ∑ p : Fin n, (d p)⁻¹ *
        (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
         partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀)
    let Gam : Fin n → Fin n → Fin n → ℝ := fun k i j =>
      (1 / 2 : ℝ) * d k * (d1g i j k + d1g j i k - d1g k i j)
    (∀ i r q, partDeriv i (fun y => g y r q) x₀ = d1g i r q) ∧
    (∀ i j r q, partDeriv i (partDeriv j (fun y => g y r q)) x₀ = d2g i j r q) ∧
    (∀ k i j, christoffel g gInv k i j x₀ = Gam k i j) ∧
    (∀ i j k l,
      riemannDown g gInv i j k l x₀ =
        (1 / 2 : ℝ) * (d2g i j k l + d2g i k j l - d2g i l j k -
          d2g j i k l - d2g j k i l + d2g j l i k) +
        (1 / 2 : ℝ) * (d l)⁻¹ * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k) -
           partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) +
        (d l)⁻¹ * ∑ p : Fin n, (Gam p j k * Gam l i p - Gam p i k * Gam l j p)) := by
  intro d1g d2g Gam
  have hg0_ent : ∀ r q, g x₀ r q = if r = q then (d r)⁻¹ else 0 := fun r q => by
    rw [hg0]; simp [Matrix.diagonal]
  have hK0_ent : ∀ r q, gInv x₀ r q = if r = q then d r else 0 := fun r q => by
    rw [hK0]; simp [Matrix.diagonal]
  have hg_ev : ∀ r q, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => g z r q) y := fun r q =>
    ((hg_c2 r q).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hK_ev : ∀ r q, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => gInv z r q) y := fun r q =>
    ((hK_c2 r q).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd1_prod_ev' : ∀ (j r q : Fin n), ∀ᶠ y in nhds x₀,
      ∑ p : Fin n, (partDeriv j (fun z => g z r p) y * gInv y p q +
        g y r p * partDeriv j (fun z => gInv z p q) y) = 0 := by
    intro j r q
    have hall : ∀ᶠ y in nhds x₀, ∀ a b : Fin n,
        DifferentiableAt ℝ (fun z => g z a b) y ∧ DifferentiableAt ℝ (fun z => gInv z a b) y :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
        (hg_ev a b).and (hK_ev a b)
    have hinv_nhds : ∀ᶠ y in nhds x₀, ∀ᶠ z in nhds y, g z * gInv z = 1 ∧ gInv z * g z = 1 :=
      eventually_eventually_nhds.mpr hinv_ev
    filter_upwards [hall, hinv_nhds] with y hy hiy
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      (e23_line_hasDerivAt_f j (hy r p).1).mul (e23_line_hasDerivAt_f j (hy p q).2)
    have hconst : (fun t => ∑ p : Fin n, g (Function.update y j t) r p *
        gInv (Function.update y j t) p q) =ᶠ[nhds (y j)] fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) r q :=
      Filter.Eventually.mono (e23_line_eventually j hiy) fun t ht => by
        simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M r q) ht.1
    simpa [Function.update_eq_self] using
      (hsum.congr_of_eventuallyEq (hconst.mono fun t ht => ht.symm)).unique
        (hasDerivAt_const (y j) ((1 : Matrix (Fin n) (Fin n) ℝ) r q))
  have hd1 : ∀ j r q, partDeriv j (fun y => g y r q) x₀ = d1g j r q := by
    intro j r q
    have h0 := (hd1_prod_ev' j r q).self_of_nhds
    simp only [hK0_ent, hg0_ent, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    dsimp only [d1g]; field_simp [hd r, hd q] at h0 ⊢; linarith
  have hd2 : ∀ i j r q, partDeriv i (partDeriv j (fun y => g y r q)) x₀ = d2g i j r q := by
    intro i j r q
    have hterm : ∀ p : Fin n,
        HasDerivAt (fun t =>
            partDeriv j (fun z => g z r p) (Function.update x₀ i t) * gInv (Function.update x₀ i t) p q +
            g (Function.update x₀ i t) r p * partDeriv j (fun z => gInv z p q) (Function.update x₀ i t))
          (partDeriv i (partDeriv j (fun z => g z r p)) x₀ * gInv x₀ p q +
           partDeriv j (fun z => g z r p) x₀ * partDeriv i (fun z => gInv z p q) x₀ +
           (partDeriv i (fun z => g z r p) x₀ * partDeriv j (fun z => gInv z p q) x₀ +
            g x₀ r p * partDeriv i (partDeriv j (fun z => gInv z p q)) x₀)) (x₀ i) := fun p => by
      have ha := (e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hg_c2 r p))).mul
        (e23_line_hasDerivAt_f i ((hK_c2 p q).differentiableAt (by norm_num)))
      have hb := (e23_line_hasDerivAt_f i ((hg_c2 r p).differentiableAt (by norm_num))).mul
        (e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hK_c2 p q)))
      simpa [Function.update_eq_self] using ha.add hb
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => hterm p
    have hline0 : (fun t => ∑ p : Fin n,
        (partDeriv j (fun z => g z r p) (Function.update x₀ i t) * gInv (Function.update x₀ i t) p q +
         g (Function.update x₀ i t) r p * partDeriv j (fun z => gInv z p q) (Function.update x₀ i t)))
        =ᶠ[nhds (x₀ i)] fun _ => (0 : ℝ) := e23_line_eventually i (hd1_prod_ev' j r q)
    have h0 := (hsum.congr_of_eventuallyEq (hline0.mono fun t ht => by
      simpa [Finset.sum_apply] using ht.symm)).unique (hasDerivAt_const (x₀ i) 0)
    simp only [hK0_ent, hg0_ent, hd1, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    have hsum_eq : ∑ p : Fin n,
          d1g j r p * partDeriv i (fun z => gInv z p q) x₀ +
        ∑ p : Fin n,
          d1g i r p * partDeriv j (fun z => gInv z p q) x₀ =
        -((d r)⁻¹ * ∑ p : Fin n, (d p)⁻¹ *
          (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
           partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [d1g]; ring
    have h0' : partDeriv i (partDeriv j (fun z => g z r q)) x₀ * d q +
        -((d r)⁻¹ * ∑ p : Fin n, (d p)⁻¹ *
          (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
           partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀)) +
        (d r)⁻¹ * partDeriv i (partDeriv j (fun z => gInv z r q)) x₀ = 0 := by
      linarith [h0, hsum_eq]
    dsimp only [d2g]; field_simp [hd r, hd q] at h0' ⊢; linarith
  have hGam0 : ∀ k i j, christoffel g gInv k i j x₀ = Gam k i j := fun k i j => by
    unfold christoffel
    simp only [hK0_ent, hd1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Gam]
    ring
  have hpd_Gam : ∀ i p j k,
      partDeriv i (christoffel g gInv p j k) x₀ =
        (1 / 2 : ℝ) * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y p q) x₀ * (d1g j k q + d1g k j q - d1g q j k)) +
        (1 / 2 : ℝ) * d p * (d2g i j k p + d2g i k j p - d2g i p j k) := by
    intro i p j k
    have hterm : ∀ q : Fin n,
        HasDerivAt (fun t => gInv (Function.update x₀ i t) p q *
            (partDeriv j (fun y => g y k q) (Function.update x₀ i t) +
             partDeriv k (fun y => g y j q) (Function.update x₀ i t) -
             partDeriv q (fun y => g y j k) (Function.update x₀ i t)))
          (partDeriv i (fun y => gInv y p q) x₀ * (d1g j k q + d1g k j q - d1g q j k) +
           gInv x₀ p q * (d2g i j k q + d2g i k j q - d2g i q j k)) (x₀ i) := fun q => by
      have h1 := e23_line_hasDerivAt_f i ((hK_c2 p q).differentiableAt (by norm_num))
      have h2 := ((e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hg_c2 k q))).add
        (e23_line_hasDerivAt_f i (e23_partDeriv_diff k (hg_c2 j q)))).sub
        (e23_line_hasDerivAt_f i (e23_partDeriv_diff q (hg_c2 j k)))
      simpa [Function.update_eq_self, hd1, hd2] using h1.mul h2
    have hsum := ((HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hterm q).const_mul (1 / 2 : ℝ)).deriv
    change deriv (fun t => (1 / 2 : ℝ) * ∑ q : Fin n,
      gInv (Function.update x₀ i t) p q * _) (x₀ i) = _
    rw [hsum]
    simp only [Finset.sum_add_distrib, hK0_ent, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨hd1, hd2, hGam0, fun i j k l => ?_⟩
  unfold riemannDown riemannUp
  simp only [hg0_ent, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    hpd_Gam, hGam0]
  have hdl := hd l
  have hc : ∀ x : ℝ, (d l)⁻¹ * ((1 / 2 : ℝ) * d l * x) = (1 / 2 : ℝ) * x := fun x => by
    field_simp [hdl]
  have hsum_q :
      (d l)⁻¹ * ((1 / 2 : ℝ) * ∑ q : Fin n,
          partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k)) -
      (d l)⁻¹ * ((1 / 2 : ℝ) * ∑ q : Fin n,
          partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) =
      (1 / 2 : ℝ) * (d l)⁻¹ * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k) -
           partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [mul_add, mul_sub, mul_add, mul_add, hc, hc, ← hsum_q]
  ring

/-! ### 2. `arcsinhK` / `arcsinhG` Derivatives Along Arbitrary Diagonal `P = diag(a, b)` -/

private noncomputable def e23DiagA (c : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4 * y 0 ^ 2 + 2 * y 2 ^ 2 + c ^ 2, 2 * Real.sqrt 2 * y 2 * (y 0 + y 1)],
              ![2 * Real.sqrt 2 * y 2 * (y 0 + y 1), 4 * y 1 ^ 2 + 2 * y 2 ^ 2 + c ^ 2]]

private noncomputable def e23DiagM (c : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  arcsinhM c (WithLp.toLp 2 y)

private lemma e23_sym2Mat_sqShift2 (c : ℝ) (y : Fin 3 → ℝ) :
    sym2Mat (sqShift2 c (WithLp.toLp 2 y)) = e23DiagA c y := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [sym2Mat_sqShift2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [e23DiagA, sym2Mat] <;>
    (field_simp [hs2]; rw [hs2_sq]; ring)

private lemma e23_arcsinhK_entry {c : ℝ} (hc : 0 < c) (y : Fin 3 → ℝ) (r s : Fin 3) :
    arcsinhK c (WithLp.toLp 2 y) r s =
      match r.val, s.val with
      | 0, 0 => e23DiagM c y 0 0 | 1, 1 => e23DiagM c y 1 1
      | 0, 2 => e23DiagM c y 0 1 / Real.sqrt 2 | 2, 0 => e23DiagM c y 0 1 / Real.sqrt 2
      | 1, 2 => e23DiagM c y 0 1 / Real.sqrt 2 | 2, 1 => e23DiagM c y 0 1 / Real.sqrt 2
      | 2, 2 => (e23DiagM c y 0 0 + e23DiagM c y 1 1) / 2 | _, _ => 0 := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hMsym : e23DiagM c y 1 0 = e23DiagM c y 0 1 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) (arcsinhM_spec hc (WithLp.toLp 2 y)).1.1
    simpa [e23DiagM, Matrix.transpose_apply] using this
  change arcsinhFormN (e23DiagM c y) (sym2Mat (stdE r)) (sym2Mat (stdE s)) = _
  have hE0 : sym2Mat (stdE (0 : Fin 3)) = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
  have hE1 : sym2Mat (stdE (1 : Fin 3)) = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
  have hE2 : sym2Mat (stdE (2 : Fin 3)) =
      Matrix.of ![![0, (Real.sqrt 2)⁻¹], ![(Real.sqrt 2)⁻¹, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE, one_div]
  have htrace : ∀ U V : Matrix (Fin 2) (Fin 2) ℝ,
      arcsinhFormN (e23DiagM c y) U V = (2⁻¹ : ℝ) *
        (U 0 0 * (e23DiagM c y 0 0 * V 0 0 + e23DiagM c y 0 1 * V 1 0 + (V 0 0 * e23DiagM c y 0 0 + V 0 1 * e23DiagM c y 1 0)) +
         U 1 0 * (e23DiagM c y 1 0 * V 0 0 + e23DiagM c y 1 1 * V 1 0 + (V 1 0 * e23DiagM c y 0 0 + V 1 1 * e23DiagM c y 1 0)) +
         U 0 1 * (e23DiagM c y 0 0 * V 0 1 + e23DiagM c y 0 1 * V 1 1 + (V 0 0 * e23DiagM c y 0 1 + V 0 1 * e23DiagM c y 1 1)) +
         U 1 1 * (e23DiagM c y 1 0 * V 0 1 + e23DiagM c y 1 1 * V 1 1 + (V 1 0 * e23DiagM c y 0 1 + V 1 1 * e23DiagM c y 1 1))) := by
    intro U V; unfold arcsinhFormN frobInnerN
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]; ring
  rw [htrace]
  fin_cases r <;> fin_cases s <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change _ = e23DiagM c y 0 0; rw [hE0]; simp [hMsym]; ring
  · change _ = 0; rw [hE0, hE1]; simp
  · change _ = e23DiagM c y 0 1 / Real.sqrt 2; rw [hE0, hE2]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = 0; rw [hE1, hE0]; simp
  · change _ = e23DiagM c y 1 1; rw [hE1]; simp [hMsym]; ring
  · change _ = e23DiagM c y 0 1 / Real.sqrt 2; rw [hE1, hE2]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = e23DiagM c y 0 1 / Real.sqrt 2; rw [hE2, hE0]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = e23DiagM c y 0 1 / Real.sqrt 2; rw [hE2, hE1]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = (e23DiagM c y 0 0 + e23DiagM c y 1 1) / 2; rw [hE2]; simp [hMsym]; field_simp [hs2]; rw [hs2_sq]; ring

private lemma e23_diagM_c2_and_d1_d2 {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let x₀ : Fin 3 → ℝ := ![a, b, 0]
    let μ : Fin 2 → ℝ := ![arcsinhScale c a, arcsinhScale c b]
    (∀ p q, ContDiffAt ℝ 2 (fun y => e23DiagM c y p q) x₀) ∧
    e23DiagM c x₀ = Matrix.diagonal μ ∧
    (∀ i p q, partDeriv i (fun y => e23DiagM c y p q) x₀ =
      (μ p + μ q)⁻¹ * partDeriv i (fun y => e23DiagA c y p q) x₀) ∧
    (∀ i j p q, partDeriv i (partDeriv j (fun y => e23DiagM c y p q)) x₀ =
      (μ p + μ q)⁻¹ * (partDeriv i (partDeriv j (fun y => e23DiagA c y p q)) x₀ -
        ∑ r : Fin 2,
          (partDeriv i (fun y => e23DiagM c y p r) x₀ * partDeriv j (fun y => e23DiagM c y r q) x₀ +
           partDeriv j (fun y => e23DiagM c y p r) x₀ * partDeriv i (fun y => e23DiagM c y r q) x₀))) := by
  intro x₀ μ
  have hsa_pos : 0 < arcsinhScale c a := arcsinhScale_pos hc a
  have hsb_pos : 0 < arcsinhScale c b := arcsinhScale_pos hc b
  have hsa_sq : arcsinhScale c a ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
  have hsb_sq : arcsinhScale c b ^ 2 = 4 * b ^ 2 + c ^ 2 := arcsinhScale_sq c b
  have hμ_pos : ∀ p : Fin 2, 0 < μ p := fun p => by fin_cases p <;> assumption
  have hμ_sum_ne : ∀ p q : Fin 2, μ p + μ q ≠ 0 := fun p q => ne_of_gt (add_pos (hμ_pos p) (hμ_pos q))
  set A00 : (Fin 3 → ℝ) → ℝ := fun y => 4 * y 0 ^ 2 + 2 * y 2 ^ 2 + c ^ 2
  set A11 : (Fin 3 → ℝ) → ℝ := fun y => 4 * y 1 ^ 2 + 2 * y 2 ^ 2 + c ^ 2
  set A01 : (Fin 3 → ℝ) → ℝ := fun y => 2 * Real.sqrt 2 * y 2 * (y 0 + y 1)
  set detF : (Fin 3 → ℝ) → ℝ := fun y => A00 y * A11 y - A01 y ^ 2
  set trF : (Fin 3 → ℝ) → ℝ := fun y => A00 y + A11 y + 2 * Real.sqrt (detF y)
  have hA00_x0 : A00 x₀ = arcsinhScale c a ^ 2 := by simp [A00, x₀, hsa_sq]
  have hA11_x0 : A11 x₀ = arcsinhScale c b ^ 2 := by simp [A11, x₀, hsb_sq]
  have hA01_x0 : A01 x₀ = 0 := by simp [A01, x₀]
  have hdet_pos : 0 < detF x₀ := by simp only [detF, hA00_x0, hA11_x0, hA01_x0]; nlinarith [sq_pos_of_pos hsa_pos, sq_pos_of_pos hsb_pos]
  have htr_pos : 0 < trF x₀ := by
    have hD0 : 0 ≤ Real.sqrt (detF x₀) := Real.sqrt_nonneg _
    simp only [trF, hA00_x0, hA11_x0]; linarith [sq_pos_of_pos hsa_pos, sq_pos_of_pos hsb_pos]
  have hM_c2 : ∀ p q, ContDiffAt ℝ 2 (fun y => e23DiagM c y p q) x₀ := by
    have hp : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => y i) x₀ := fun i =>
      (contDiff_apply ℝ ℝ i).contDiffAt
    have h00 : ContDiffAt ℝ 2 A00 x₀ :=
      ((contDiffAt_const.mul ((hp 0).pow 2)).add (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
    have h11 : ContDiffAt ℝ 2 A11 x₀ :=
      ((contDiffAt_const.mul ((hp 1).pow 2)).add (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
    have h01c : ContDiffAt ℝ 2 A01 x₀ := (contDiffAt_const.mul (hp 2)).mul ((hp 0).add (hp 1))
    have hdet : ContDiffAt ℝ 2 detF x₀ := (h00.mul h11).sub (h01c.pow 2)
    have hD : ContDiffAt ℝ 2 (fun y => Real.sqrt (detF y)) x₀ :=
      (Real.contDiffAt_sqrt (ne_of_gt hdet_pos)).comp x₀ hdet
    have htr : ContDiffAt ℝ 2 trF x₀ := (h00.add h11).add (contDiffAt_const.mul hD)
    have hSinv : ContDiffAt ℝ 2 (fun y => (Real.sqrt (trF y))⁻¹) x₀ :=
      ((Real.contDiffAt_sqrt (ne_of_gt htr_pos)).comp x₀ htr).inv
        (ne_of_gt (Real.sqrt_pos.mpr htr_pos))
    have hCH : ∀ y, e23DiagM c y = (Real.sqrt (trF y))⁻¹ •
        (e23DiagA c y + Real.sqrt (detF y) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun y => by
      have h := (arcsinhM_cayley_hamilton hc (WithLp.toLp 2 y)).2.2
      rw [e23_sym2Mat_sqShift2] at h; exact h
    intro p q; fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have : (fun y => e23DiagM c y 0 0) = fun y => (Real.sqrt (trF y))⁻¹ * (A00 y + Real.sqrt (detF y)) :=
        funext fun y => by rw [hCH y]; simp [e23DiagA, A00, Matrix.smul_apply]
      rw [this]; exact hSinv.mul (h00.add hD)
    · have : (fun y => e23DiagM c y 0 1) = fun y => (Real.sqrt (trF y))⁻¹ * A01 y :=
        funext fun y => by rw [hCH y]; simp [e23DiagA, A01, Matrix.smul_apply]
      rw [this]; exact hSinv.mul h01c
    · have : (fun y => e23DiagM c y 1 0) = fun y => (Real.sqrt (trF y))⁻¹ * A01 y :=
        funext fun y => by rw [hCH y]; simp [e23DiagA, A01, Matrix.smul_apply]
      rw [this]; exact hSinv.mul h01c
    · have : (fun y => e23DiagM c y 1 1) = fun y => (Real.sqrt (trF y))⁻¹ * (A11 y + Real.sqrt (detF y)) :=
        funext fun y => by rw [hCH y]; simp [e23DiagA, A11, Matrix.smul_apply]
      rw [this]; exact hSinv.mul (h11.add hD)
  have hM0 : e23DiagM c x₀ = Matrix.diagonal μ := by
    have h := (arcsinhM_cayley_hamilton hc (WithLp.toLp 2 x₀)).2.2
    rw [e23_sym2Mat_sqShift2] at h
    have hA0 : e23DiagA c x₀ = Matrix.of ![![arcsinhScale c a ^ 2, 0], ![0, arcsinhScale c b ^ 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e23DiagA, x₀, hsa_sq, hsb_sq]
    change e23DiagM c x₀ = _ at h; rw [h, hA0]
    have hD0 : Real.sqrt (arcsinhScale c a ^ 2 * arcsinhScale c b ^ 2 - 0 ^ 2) =
        arcsinhScale c a * arcsinhScale c b := by
      rw [show arcsinhScale c a ^ 2 * arcsinhScale c b ^ 2 - 0 ^ 2 =
        (arcsinhScale c a * arcsinhScale c b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hS0 : Real.sqrt (arcsinhScale c a ^ 2 + arcsinhScale c b ^ 2 +
        2 * (arcsinhScale c a * arcsinhScale c b)) = arcsinhScale c a + arcsinhScale c b := by
      rw [show arcsinhScale c a ^ 2 + arcsinhScale c b ^ 2 +
        2 * (arcsinhScale c a * arcsinhScale c b) = (arcsinhScale c a + arcsinhScale c b) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, hS0]
    have hSne : arcsinhScale c a + arcsinhScale c b ≠ 0 := ne_of_gt (add_pos hsa_pos hsb_pos)
    ext i j; fin_cases i <;> fin_cases j <;> simp [μ, Matrix.smul_apply, Matrix.diagonal]
    · rw [inv_mul_eq_iff_eq_mul₀ hSne]; ring
    · rw [inv_mul_eq_iff_eq_mul₀ hSne]; ring
  have hM0_ent : ∀ p q : Fin 2, e23DiagM c x₀ p q = if p = q then μ p else 0 := fun p q => by
    rw [hM0]; simp [Matrix.diagonal]
  have hMsq : ∀ y, e23DiagM c y * e23DiagM c y = e23DiagA c y := fun y => by
    have h := (arcsinhM_spec hc (WithLp.toLp 2 y)).2
    rw [← sym2Mat_sqShift2, e23_sym2Mat_sqShift2] at h; exact h
  have hA_c2 : ∀ y p q, ContDiffAt ℝ 2 (fun z => e23DiagA c z p q) y := by
    have hp : ∀ y (i : Fin 3), ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ => z i) y := fun y i =>
      (contDiff_apply ℝ ℝ i).contDiffAt
    intro y p q; fin_cases p <;> fin_cases q <;> dsimp only [e23DiagA, Matrix.of_apply]
    · exact ((contDiffAt_const.mul ((hp y 0).pow 2)).add (contDiffAt_const.mul ((hp y 2).pow 2))).add contDiffAt_const
    · exact (contDiffAt_const.mul (hp y 2)).mul ((hp y 0).add (hp y 1))
    · exact (contDiffAt_const.mul (hp y 2)).mul ((hp y 0).add (hp y 1))
    · exact ((contDiffAt_const.mul ((hp y 1).pow 2)).add (contDiffAt_const.mul ((hp y 2).pow 2))).add contDiffAt_const
  have hM_ev : ∀ p q, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => e23DiagM c z p q) y := fun p q =>
    ((hM_c2 p q).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd1_sq_ev : ∀ (j : Fin 3) (p q : Fin 2), ∀ᶠ y in nhds x₀,
      ∑ r : Fin 2, (partDeriv j (fun z => e23DiagM c z p r) y * e23DiagM c y r q +
        e23DiagM c y p r * partDeriv j (fun z => e23DiagM c z r q) y) =
      partDeriv j (fun z => e23DiagA c z p q) y := by
    intro j p q
    have hall : ∀ᶠ y in nhds x₀, ∀ u v : Fin 2, DifferentiableAt ℝ (fun z => e23DiagM c z u v) y :=
      Filter.eventually_all.mpr fun u => Filter.eventually_all.mpr fun v => hM_ev u v
    filter_upwards [hall] with y hy
    have hl := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
      (e23_line_hasDerivAt_f j (hy p r)).mul (e23_line_hasDerivAt_f j (hy r q))
    have hr := e23_line_hasDerivAt_f j ((hA_c2 y p q).differentiableAt (by norm_num))
    have heq : (fun t => ∑ r : Fin 2,
        e23DiagM c (Function.update y j t) p r * e23DiagM c (Function.update y j t) r q) =
        (fun t => e23DiagA c (Function.update y j t) p q) := funext fun t => by
      simpa [Matrix.mul_apply] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X p q) (hMsq (Function.update y j t))
    simpa [Function.update_eq_self] using
      (hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => congrFun heq.symm t)).unique hr
  have hd1 : ∀ i p q, partDeriv i (fun y => e23DiagM c y p q) x₀ =
      (μ p + μ q)⁻¹ * partDeriv i (fun y => e23DiagA c y p q) x₀ := by
    intro i p q
    have h0 := (hd1_sq_ev i p q).self_of_nhds
    simp only [hM0_ent, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    field_simp [hμ_sum_ne p q] at h0 ⊢; linarith
  have hd2 : ∀ i j p q, partDeriv i (partDeriv j (fun y => e23DiagM c y p q)) x₀ =
      (μ p + μ q)⁻¹ * (partDeriv i (partDeriv j (fun y => e23DiagA c y p q)) x₀ -
        ∑ r : Fin 2,
          (partDeriv i (fun y => e23DiagM c y p r) x₀ * partDeriv j (fun y => e23DiagM c y r q) x₀ +
           partDeriv j (fun y => e23DiagM c y p r) x₀ * partDeriv i (fun y => e23DiagM c y r q) x₀)) := by
    intro i j p q
    have ht : ∀ r : Fin 2, HasDerivAt
        (fun t => partDeriv j (fun z => e23DiagM c z p r) (Function.update x₀ i t) *
            e23DiagM c (Function.update x₀ i t) r q +
          e23DiagM c (Function.update x₀ i t) p r *
            partDeriv j (fun z => e23DiagM c z r q) (Function.update x₀ i t))
        (partDeriv i (partDeriv j (fun z => e23DiagM c z p r)) x₀ * e23DiagM c x₀ r q +
         partDeriv j (fun z => e23DiagM c z p r) x₀ * partDeriv i (fun z => e23DiagM c z r q) x₀ +
         (partDeriv i (fun z => e23DiagM c z p r) x₀ * partDeriv j (fun z => e23DiagM c z r q) x₀ +
          e23DiagM c x₀ p r * partDeriv i (partDeriv j (fun z => e23DiagM c z r q)) x₀)) (x₀ i) :=
      fun r => by
        have ha := (e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hM_c2 p r))).mul
          (e23_line_hasDerivAt_f i ((hM_c2 r q).differentiableAt (by norm_num)))
        have hb := (e23_line_hasDerivAt_f i ((hM_c2 p r).differentiableAt (by norm_num))).mul
          (e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hM_c2 r q)))
        simpa [Function.update_eq_self] using ha.add hb
    have hl := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => ht r
    have hr := e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hA_c2 x₀ p q))
    have hline_ev := e23_line_eventually i (hd1_sq_ev j p q)
    have h0 := (hl.congr_of_eventuallyEq (hline_ev.mono fun t ht => by
      simpa [Finset.sum_apply] using ht.symm)).unique hr
    simp only [hM0_ent, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two] at h0 ⊢
    field_simp [hμ_sum_ne p q] at h0 ⊢; linarith
  exact ⟨hM_c2, hM0, hd1, hd2⟩

private lemma e23_diagA_d1 (c : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) (p q : Fin 2) :
    partDeriv i (fun z => e23DiagA c z p q) y =
      match i.val, p.val, q.val with
      | 0, 0, 0 => 8 * y 0 | 0, 0, 1 => 2 * Real.sqrt 2 * y 2 | 0, 1, 0 => 2 * Real.sqrt 2 * y 2
      | 1, 1, 1 => 8 * y 1 | 1, 0, 1 => 2 * Real.sqrt 2 * y 2 | 1, 1, 0 => 2 * Real.sqrt 2 * y 2
      | 2, 0, 0 => 4 * y 2 | 2, 1, 1 => 4 * y 2
      | 2, 0, 1 => 2 * Real.sqrt 2 * (y 0 + y 1) | 2, 1, 0 => 2 * Real.sqrt 2 * (y 0 + y 1)
      | _, _, _ => 0 := by
  have hd_sq : ∀ (k : ℝ) (x : ℝ), HasDerivAt (fun t : ℝ => k * t ^ 2) (2 * k * x) x := fun k x =>
    ((hasDerivAt_pow 2 x).const_mul k).congr_deriv (by ring)
  have hd_lin : ∀ (k b x : ℝ), HasDerivAt (fun t : ℝ => k * (t + b)) k x := fun k b x =>
    (((hasDerivAt_id x).add_const b).const_mul k).congr_deriv (by ring)
  have hd_lin' : ∀ (k b x : ℝ), HasDerivAt (fun t : ℝ => k * (b + t)) k x := fun k b x =>
    (((hasDerivAt_id x).const_add b).const_mul k).congr_deriv (by ring)
  have hd_mul : ∀ (k b x : ℝ), HasDerivAt (fun t : ℝ => k * t * b) (k * b) x := fun k b x =>
    (((hasDerivAt_id x).const_mul k).mul_const b).congr_deriv (by ring)
  unfold partDeriv e23DiagA
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  · exact (((hd_sq 4 (y 0)).add_const _).add_const _).deriv.trans (by ring)
  · exact (hd_lin (2 * Real.sqrt 2 * y 2) (y 1) (y 0)).deriv
  · exact (hd_lin (2 * Real.sqrt 2 * y 2) (y 1) (y 0)).deriv
  · simp
  · simp
  · exact (hd_lin' (2 * Real.sqrt 2 * y 2) (y 0) (y 1)).deriv
  · exact (hd_lin' (2 * Real.sqrt 2 * y 2) (y 0) (y 1)).deriv
  · exact (((hd_sq 4 (y 1)).add_const _).add_const _).deriv.trans (by ring)
  · exact (((hd_sq 2 (y 2)).const_add _).add_const _).deriv.trans (by ring)
  · exact (hd_mul (2 * Real.sqrt 2) (y 0 + y 1) (y 2)).deriv
  · exact (hd_mul (2 * Real.sqrt 2) (y 0 + y 1) (y 2)).deriv
  · exact (((hd_sq 2 (y 2)).const_add _).add_const _).deriv.trans (by ring)

private lemma e23_diagA_d2 (c : ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) (p q : Fin 2) :
    partDeriv i (partDeriv j (fun z => e23DiagA c z p q)) y =
      match i.val, j.val, p.val, q.val with
      | 0, 0, 0, 0 => 8 | 1, 1, 1, 1 => 8 | 2, 2, 0, 0 => 4 | 2, 2, 1, 1 => 4
      | 0, 2, 0, 1 => 2 * Real.sqrt 2 | 2, 0, 0, 1 => 2 * Real.sqrt 2
      | 0, 2, 1, 0 => 2 * Real.sqrt 2 | 2, 0, 1, 0 => 2 * Real.sqrt 2
      | 1, 2, 0, 1 => 2 * Real.sqrt 2 | 2, 1, 0, 1 => 2 * Real.sqrt 2
      | 1, 2, 1, 0 => 2 * Real.sqrt 2 | 2, 1, 1, 0 => 2 * Real.sqrt 2
      | _, _, _, _ => 0 := by
  have heq : partDeriv j (fun z => e23DiagA c z p q) = fun z =>
      match j.val, p.val, q.val with
      | 0, 0, 0 => 8 * z 0 | 0, 0, 1 => 2 * Real.sqrt 2 * z 2 | 0, 1, 0 => 2 * Real.sqrt 2 * z 2
      | 1, 1, 1 => 8 * z 1 | 1, 0, 1 => 2 * Real.sqrt 2 * z 2 | 1, 1, 0 => 2 * Real.sqrt 2 * z 2
      | 2, 0, 0 => 4 * z 2 | 2, 1, 1 => 4 * z 2
      | 2, 0, 1 => 2 * Real.sqrt 2 * (z 0 + z 1) | 2, 1, 0 => 2 * Real.sqrt 2 * (z 0 + z 1)
      | _, _, _ => 0 := funext fun z => e23_diagA_d1 c z j p q
  have hd_cmul : ∀ (k x : ℝ), deriv (fun t : ℝ => k * t) x = k := fun k x =>
    (((hasDerivAt_id x).const_mul k).congr_deriv (mul_one k)).deriv
  have hd_madd : ∀ (k b x : ℝ), deriv (fun t : ℝ => k * (t + b)) x = k := fun k b x =>
    ((((hasDerivAt_id x).add_const b).const_mul k).congr_deriv (mul_one k)).deriv
  have hd_amul : ∀ (k b x : ℝ), deriv (fun t : ℝ => k * (b + t)) x = k := fun k b x =>
    ((((hasDerivAt_id x).const_add b).const_mul k).congr_deriv (mul_one k)).deriv
  rw [heq]; unfold partDeriv
  fin_cases j <;> fin_cases p <;> fin_cases q <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] <;>
    first
    | exact deriv_const _ _
    | exact hd_cmul _ _
    | exact hd_madd _ _ _
    | exact hd_amul _ _ _

set_option maxHeartbeats 800000 in
private lemma e23_diagK_c2_and_d1_d2 {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let x₀ : Fin 3 → ℝ := ![a, b, 0]
    let sa := arcsinhScale c a
    let sb := arcsinhScale c b
    let S := sa + sb
    let w := 2 * (a + b) / S
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let d : Fin 3 → ℝ := ![sa, sb, S / 2]
    let d1K : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i r q =>
      match i.val, r.val, q.val with
      | 0, 0, 0 => 4 * a / sa | 0, 2, 2 => 2 * a / sa
      | 1, 1, 1 => 4 * b / sb | 1, 2, 2 => 2 * b / sb
      | 2, 0, 2 => w | 2, 2, 0 => w | 2, 1, 2 => w | 2, 2, 1 => w
      | _, _, _ => 0
    let d2K : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j r q =>
      match i.val, j.val, r.val, q.val with
      | 0, 0, 0, 0 => 4 * c ^ 2 / sa ^ 3 | 0, 0, 2, 2 => 2 * c ^ 2 / sa ^ 3
      | 1, 1, 1, 1 => 4 * c ^ 2 / sb ^ 3 | 1, 1, 2, 2 => 2 * c ^ 2 / sb ^ 3
      | 2, 2, 0, 0 => (2 - 2 * w ^ 2) / sa | 2, 2, 1, 1 => (2 - 2 * w ^ 2) / sb
      | 2, 2, 2, 2 => (1 - w ^ 2) * (sa⁻¹ + sb⁻¹)
      | 0, 2, 0, 2 => (2 - 4 * a * w / sa) / S | 2, 0, 0, 2 => (2 - 4 * a * w / sa) / S
      | 0, 2, 2, 0 => (2 - 4 * a * w / sa) / S | 2, 0, 2, 0 => (2 - 4 * a * w / sa) / S
      | 0, 2, 1, 2 => (2 - 4 * a * w / sa) / S | 2, 0, 1, 2 => (2 - 4 * a * w / sa) / S
      | 0, 2, 2, 1 => (2 - 4 * a * w / sa) / S | 2, 0, 2, 1 => (2 - 4 * a * w / sa) / S
      | 1, 2, 0, 2 => (2 - 4 * b * w / sb) / S | 2, 1, 0, 2 => (2 - 4 * b * w / sb) / S
      | 1, 2, 2, 0 => (2 - 4 * b * w / sb) / S | 2, 1, 2, 0 => (2 - 4 * b * w / sb) / S
      | 1, 2, 1, 2 => (2 - 4 * b * w / sb) / S | 2, 1, 1, 2 => (2 - 4 * b * w / sb) / S
      | 1, 2, 2, 1 => (2 - 4 * b * w / sb) / S | 2, 1, 2, 1 => (2 - 4 * b * w / sb) / S
      | _, _, _, _ => 0
    (∀ r q, ContDiffAt ℝ 2 (fun y => g y r q) x₀) ∧
    (∀ r q, ContDiffAt ℝ 2 (fun y => K y r q) x₀) ∧
    g x₀ = Matrix.diagonal (fun i => (d i)⁻¹) ∧
    K x₀ = Matrix.diagonal d ∧
    (∀ i r q, partDeriv i (fun y => K y r q) x₀ = d1K i r q) ∧
    (∀ i j r q, partDeriv i (partDeriv j (fun y => K y r q)) x₀ = d2K i j r q) := by
  intro x₀ sa sb S w g K d d1K d2K
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsa_pos : 0 < sa := arcsinhScale_pos hc a
  have hsb_pos : 0 < sb := arcsinhScale_pos hc b
  have hsa_ne : sa ≠ 0 := ne_of_gt hsa_pos
  have hsb_ne : sb ≠ 0 := ne_of_gt hsb_pos
  have hS_ne : S ≠ 0 := ne_of_gt (add_pos hsa_pos hsb_pos)
  have hsa_sq : sa ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
  have hsb_sq : sb ^ 2 = 4 * b ^ 2 + c ^ 2 := arcsinhScale_sq c b
  rcases e23_diagM_c2_and_d1_d2 hc a b with ⟨hM_c2, _, hd1M, hd2M⟩
  have hK_c2 : ∀ r q, ContDiffAt ℝ 2 (fun y => K y r q) x₀ := fun r q => by
    have heq : (fun y => K y r q) = fun y =>
        match r.val, q.val with
        | 0, 0 => e23DiagM c y 0 0 | 1, 1 => e23DiagM c y 1 1
        | 0, 2 => e23DiagM c y 0 1 / Real.sqrt 2 | 2, 0 => e23DiagM c y 0 1 / Real.sqrt 2
        | 1, 2 => e23DiagM c y 0 1 / Real.sqrt 2 | 2, 1 => e23DiagM c y 0 1 / Real.sqrt 2
        | 2, 2 => (e23DiagM c y 0 0 + e23DiagM c y 1 1) / 2 | _, _ => 0 :=
      funext fun y => e23_arcsinhK_entry hc y r q
    rw [heq]; fin_cases r <;> fin_cases q <;> dsimp only
    · exact hM_c2 0 0
    · exact contDiffAt_const
    · exact (hM_c2 0 1).div_const _
    · exact contDiffAt_const
    · exact hM_c2 1 1
    · exact (hM_c2 0 1).div_const _
    · exact (hM_c2 0 1).div_const _
    · exact (hM_c2 0 1).div_const _
    · exact ((hM_c2 0 0).add (hM_c2 1 1)).div_const _
  have hK0 : K x₀ = Matrix.diagonal d := by
    change arcsinhK c (WithLp.toLp 2 ![a, b, 0]) = Matrix.diagonal ![sa, sb, S / 2]
    rw [arcsinhK_diag_eq]
    ext r q; fin_cases r <;> fin_cases q <;> simp [d, S, sa, sb, Matrix.diagonal]
  have hg0 : g x₀ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    change arcsinhG c (WithLp.toLp 2 ![a, b, 0]) = Matrix.diagonal (fun i => (d i)⁻¹)
    rw [arcsinhG_diag_eq hc]
    ext r q; fin_cases r <;> fin_cases q <;> simp [d, S, sa, sb, Matrix.diagonal, one_div]
  have hg_c2 : ∀ r q, ContDiffAt ℝ 2 (fun y => g y r q) x₀ := by
    have hdet_c2 : ContDiffAt ℝ 2 (fun y => det3 (K y)) x₀ := by
      unfold det3
      exact (((hK_c2 0 0).mul (((hK_c2 1 1).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 1)))).sub
        ((hK_c2 0 1).mul (((hK_c2 1 0).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 0))))).add
        ((hK_c2 0 2).mul (((hK_c2 1 0).mul (hK_c2 2 1)).sub ((hK_c2 1 1).mul (hK_c2 2 0))))
    have hdet_ne : det3 (K x₀) ≠ 0 := by
      rw [hK0]; simp [det3, d]
      exact ⟨hsa_ne, hsb_ne, hS_ne⟩
    have hinv_det : ContDiffAt ℝ 2 (fun y => (det3 (K y))⁻¹) x₀ := hdet_c2.inv hdet_ne
    intro r q
    have heq : (fun y => g y r q) = fun y => (det3 (K y))⁻¹ * adj3 (K y) r q :=
      funext fun y => rfl
    rw [heq]; refine hinv_det.mul ?_
    fin_cases r <;> fin_cases q <;> dsimp only [adj3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact ((hK_c2 1 1).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 1))
    · exact (((hK_c2 0 1).mul (hK_c2 2 2)).sub ((hK_c2 0 2).mul (hK_c2 2 1))).neg
    · exact ((hK_c2 0 1).mul (hK_c2 1 2)).sub ((hK_c2 0 2).mul (hK_c2 1 1))
    · exact (((hK_c2 1 0).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 0))).neg
    · exact ((hK_c2 0 0).mul (hK_c2 2 2)).sub ((hK_c2 0 2).mul (hK_c2 2 0))
    · exact (((hK_c2 0 0).mul (hK_c2 1 2)).sub ((hK_c2 0 2).mul (hK_c2 1 0))).neg
    · exact ((hK_c2 1 0).mul (hK_c2 2 1)).sub ((hK_c2 1 1).mul (hK_c2 2 0))
    · exact (((hK_c2 0 0).mul (hK_c2 2 1)).sub ((hK_c2 0 1).mul (hK_c2 2 0))).neg
    · exact ((hK_c2 0 0).mul (hK_c2 1 1)).sub ((hK_c2 0 1).mul (hK_c2 1 0))
  have hM1_val : ∀ i (p q : Fin 2), partDeriv i (fun y => e23DiagM c y p q) x₀ =
      match i.val, p.val, q.val with
      | 0, 0, 0 => 4 * a / sa | 1, 1, 1 => 4 * b / sb
      | 2, 0, 1 => Real.sqrt 2 * w | 2, 1, 0 => Real.sqrt 2 * w
      | _, _, _ => 0 := by
    intro i p q; rw [hd1M, e23_diagA_d1]
    have hsa_ne' : arcsinhScale c a ≠ 0 := hsa_ne
    have hsb_ne' : arcsinhScale c b ≠ 0 := hsb_ne
    have hS_ne' : arcsinhScale c a + arcsinhScale c b ≠ 0 := hS_ne
    have hS_ne'' : arcsinhScale c b + arcsinhScale c a ≠ 0 := by rw [add_comm]; exact hS_ne
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      simp [x₀, sa, sb, S, w, div_eq_mul_inv] <;>
      first
      | ring
      | (field_simp [hsa_ne', hsb_ne', hS_ne', hS_ne'']; ring)
  have hM2_val : ∀ i j (p q : Fin 2), partDeriv i (partDeriv j (fun y => e23DiagM c y p q)) x₀ =
      match i.val, j.val, p.val, q.val with
      | 0, 0, 0, 0 => 4 * c ^ 2 / sa ^ 3 | 1, 1, 1, 1 => 4 * c ^ 2 / sb ^ 3
      | 2, 2, 0, 0 => (2 - 2 * w ^ 2) / sa | 2, 2, 1, 1 => (2 - 2 * w ^ 2) / sb
      | 0, 2, 0, 1 => Real.sqrt 2 * (2 - 4 * a * w / sa) / S
      | 2, 0, 0, 1 => Real.sqrt 2 * (2 - 4 * a * w / sa) / S
      | 0, 2, 1, 0 => Real.sqrt 2 * (2 - 4 * a * w / sa) / S
      | 2, 0, 1, 0 => Real.sqrt 2 * (2 - 4 * a * w / sa) / S
      | 1, 2, 0, 1 => Real.sqrt 2 * (2 - 4 * b * w / sb) / S
      | 2, 1, 0, 1 => Real.sqrt 2 * (2 - 4 * b * w / sb) / S
      | 1, 2, 1, 0 => Real.sqrt 2 * (2 - 4 * b * w / sb) / S
      | 2, 1, 1, 0 => Real.sqrt 2 * (2 - 4 * b * w / sb) / S
      | _, _, _, _ => 0 := by
    intro i j p q; rw [hd2M, e23_diagA_d2, Fin.sum_univ_two]
    simp_rw [show ∀ (k : Fin 3) (u v : Fin 2),
        partDeriv k (fun y => e23DiagM c y u v) ![a, b, 0] =
        match k.val, u.val, v.val with
        | 0, 0, 0 => 4 * a / sa | 1, 1, 1 => 4 * b / sb
        | 2, 0, 1 => Real.sqrt 2 * w | 2, 1, 0 => Real.sqrt 2 * w
        | _, _, _ => 0 from hM1_val]
    have h00_2 : (sa + sa)⁻¹ * (8 - (4 * a / sa * (4 * a / sa) + 4 * a / sa * (4 * a / sa))) =
        4 * c ^ 2 / sa ^ 3 := by
      field_simp [hsa_ne]; rw [hsa_sq]; ring
    have h11_2 : (sb + sb)⁻¹ * (8 - (4 * b / sb * (4 * b / sb) + 4 * b / sb * (4 * b / sb))) =
        4 * c ^ 2 / sb ^ 3 := by
      field_simp [hsb_ne]; rw [hsb_sq]; ring
    have h22_0 : (sa + sa)⁻¹ * (4 - (Real.sqrt 2 * w * (Real.sqrt 2 * w) +
        Real.sqrt 2 * w * (Real.sqrt 2 * w))) = (2 - 2 * w ^ 2) / sa := by
      field_simp [hsa_ne]; nlinarith [hs2_sq]
    have h22_1 : (sb + sb)⁻¹ * (4 - (Real.sqrt 2 * w * (Real.sqrt 2 * w) +
        Real.sqrt 2 * w * (Real.sqrt 2 * w))) = (2 - 2 * w ^ 2) / sb := by
      field_simp [hsb_ne]; nlinarith [hs2_sq]
    have h02_p : (sa + sb)⁻¹ * (2 * Real.sqrt 2 - 4 * a / sa * (Real.sqrt 2 * w)) =
        Real.sqrt 2 * (2 - 4 * a * w / sa) / S := by
      field_simp [hsa_ne, hS_ne]; ring
    have h12_p : (sa + sb)⁻¹ * (2 * Real.sqrt 2 - 4 * b / sb * (Real.sqrt 2 * w)) =
        Real.sqrt 2 * (2 - 4 * b * w / sb) / S := by
      field_simp [hsb_ne, hS_ne]; ring
    fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    all_goals first
      | (ring)
      | (simpa [sa, sb] using h00_2)
      | (simpa [sa, sb] using h11_2)
      | (simpa [sa, sb, add_zero, zero_add, mul_zero, zero_mul] using h22_0)
      | (simpa [sa, sb, add_zero, zero_add, mul_zero, zero_mul] using h22_1)
      | (simpa [sa, sb, S, add_zero, zero_add, mul_zero, zero_mul, sub_zero] using h02_p)
      | (simpa [sa, sb, S, add_zero, zero_add, mul_zero, zero_mul, sub_zero] using h12_p)
      | (rw [add_comm (arcsinhScale c b) (arcsinhScale c a)];
         simpa [sa, sb, S, add_zero, zero_add, mul_zero, zero_mul, sub_zero] using h02_p)
      | (rw [add_comm (arcsinhScale c b) (arcsinhScale c a)];
         simpa [sa, sb, S, add_zero, zero_add, mul_zero, zero_mul, sub_zero] using h12_p)
      | (have ha_ne : arcsinhScale c a ≠ 0 := hsa_ne
         have hb_ne : arcsinhScale c b ≠ 0 := hsb_ne
         have hab_ne : arcsinhScale c a + arcsinhScale c b ≠ 0 := hS_ne
         have hba_ne : arcsinhScale c b + arcsinhScale c a ≠ 0 := by rw [add_comm]; exact hS_ne
         have ha_sq : arcsinhScale c a ^ 2 = 4 * a ^ 2 + c ^ 2 := hsa_sq
         have hb_sq : arcsinhScale c b ^ 2 = 4 * b ^ 2 + c ^ 2 := hsb_sq
         have ha_cu : arcsinhScale c a ^ 3 = (4 * a ^ 2 + c ^ 2) * arcsinhScale c a := by rw [pow_succ, ha_sq]
         have hb_cu : arcsinhScale c b ^ 3 = (4 * b ^ 2 + c ^ 2) * arcsinhScale c b := by rw [pow_succ, hb_sq]
         dsimp only [sa, sb, S]
         field_simp [ha_ne, hb_ne, hab_ne, hba_ne]
         simp only [hs2_sq, ha_cu, hb_cu, ha_sq, hb_sq]; ring)
  have hM_ev : ∀ p q, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => e23DiagM c z p q) y := fun p q =>
    ((hM_c2 p q).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hpd_K : ∀ i r q, ∀ᶠ y in nhds x₀,
      partDeriv i (fun z => K z r q) y =
        match r.val, q.val with
        | 0, 0 => partDeriv i (fun z => e23DiagM c z 0 0) y
        | 1, 1 => partDeriv i (fun z => e23DiagM c z 1 1) y
        | 0, 2 => partDeriv i (fun z => e23DiagM c z 0 1) y / Real.sqrt 2
        | 2, 0 => partDeriv i (fun z => e23DiagM c z 0 1) y / Real.sqrt 2
        | 1, 2 => partDeriv i (fun z => e23DiagM c z 0 1) y / Real.sqrt 2
        | 2, 1 => partDeriv i (fun z => e23DiagM c z 0 1) y / Real.sqrt 2
        | 2, 2 => (partDeriv i (fun z => e23DiagM c z 0 0) y + partDeriv i (fun z => e23DiagM c z 1 1) y) / 2
        | _, _ => 0 := by
    intro i r q
    have hall : ∀ᶠ y in nhds x₀, ∀ p s : Fin 2, DifferentiableAt ℝ (fun z => e23DiagM c z p s) y :=
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun s => hM_ev p s
    filter_upwards [hall] with y hy
    have heq : (fun z => K z r q) = fun z =>
        match r.val, q.val with
        | 0, 0 => e23DiagM c z 0 0 | 1, 1 => e23DiagM c z 1 1
        | 0, 2 => e23DiagM c z 0 1 / Real.sqrt 2 | 2, 0 => e23DiagM c z 0 1 / Real.sqrt 2
        | 1, 2 => e23DiagM c z 0 1 / Real.sqrt 2 | 2, 1 => e23DiagM c z 0 1 / Real.sqrt 2
        | 2, 2 => (e23DiagM c z 0 0 + e23DiagM c z 1 1) / 2 | _, _ => 0 :=
      funext fun z => e23_arcsinhK_entry hc z r q
    rw [heq]; unfold partDeriv
    fin_cases r <;> fin_cases q <;> dsimp only <;>
      first
      | exact ((e23_line_hasDerivAt_f i (hy 0 1)).div_const _).deriv
      | exact (((e23_line_hasDerivAt_f i (hy 0 0)).add (e23_line_hasDerivAt_f i (hy 1 1))).div_const 2).deriv
      | rfl
      | simp
  refine ⟨hg_c2, hK_c2, hg0, hK0, fun i r q => ?_, fun i j r q => ?_⟩
  · have h := (hpd_K i r q).self_of_nhds
    rw [h]; fin_cases i <;> fin_cases r <;> fin_cases q <;>
      simp [hM1_val, d1K] <;> field_simp [hs2, hsa_ne, hsb_ne] <;> ring
  · have hline := e23_line_eventually i (hpd_K j r q)
    change deriv (fun t => partDeriv j (fun z => K z r q) (Function.update x₀ i t)) (x₀ i) = _
    rw [Filter.EventuallyEq.deriv_eq hline]
    have h00 := e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hM_c2 0 0))
    have h11 := e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hM_c2 1 1))
    have h01 := e23_line_hasDerivAt_f i (e23_partDeriv_diff j (hM_c2 0 1))
    have hs2_c : ∀ x y : ℝ, Real.sqrt 2 * x / y / Real.sqrt 2 = x / y := fun x y => by
      rw [div_right_comm, mul_div_cancel_left₀ x hs2]
    fin_cases r <;> fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    · rw [h00.deriv, hM2_val]; fin_cases i <;> fin_cases j <;> simp [d2K]
    · rw [deriv_const]; fin_cases i <;> fin_cases j <;> simp [d2K]
    · rw [(h01.div_const _).deriv, hM2_val]; fin_cases i <;> fin_cases j <;> simp [d2K] <;>
        exact hs2_c _ _
    · rw [deriv_const]; fin_cases i <;> fin_cases j <;> simp [d2K]
    · rw [h11.deriv, hM2_val]; fin_cases i <;> fin_cases j <;> simp [d2K]
    · rw [(h01.div_const _).deriv, hM2_val]; fin_cases i <;> fin_cases j <;> simp [d2K] <;>
        exact hs2_c _ _
    · rw [(h01.div_const _).deriv, hM2_val]; fin_cases i <;> fin_cases j <;> simp [d2K] <;>
        exact hs2_c _ _
    · rw [(h01.div_const _).deriv, hM2_val]; fin_cases i <;> fin_cases j <;> simp [d2K] <;>
        exact hs2_c _ _
    · rw [((h00.fun_add h11).div_const 2).deriv, hM2_val, hM2_val]
      fin_cases i <;> fin_cases j <;> simp [d2K] <;>
        (simp only [div_eq_mul_inv]; ring)

/-! ### 3. Exact All-`Sym(2)` Curvature Tensor at Arbitrary `P = diag(a, b)` -/

set_option maxHeartbeats 800000 in
/-- **Exact Curvature Components of Unbalanced `L = 2` `Sym(2)` Arcsinh at Arbitrary `P = diag(a, b)`**:
For ALL `c > 0` and ALL `a, b ∈ ℝ` (`s_a = √(4a²+c²)`, `s_b = √(4b²+c²)`, `S = s_a + s_b`):
1. `R_{0110} = 0` and `K(E₀, E₁) = 0`,
2. `K(E₀, E₂) = ((c² + s_a s_b) S + 4 s_a b (2a - b)) / (s_a² S²)`,
3. `K(E₁, E₂) = ((c² + s_a s_b) S + 4 s_b a (2b - a)) / (s_b² S²)`,
4. `R_{0221} = R_{1220} = -4 (c² + s_a s_b + 2ab) / (s_a s_b S³)`. -/
theorem arcsinhG_general_diag_curvature {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, b, 0]
    let sa := arcsinhScale c a
    let sb := arcsinhScale c b
    let S := sa + sb
    riemannDown g K 0 1 1 0 x = 0 ∧
    secCurvCoord g K 0 1 x = 0 ∧
    secCurvCoord g K 0 2 x = ((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) / (sa ^ 2 * S ^ 2) ∧
    secCurvCoord g K 1 2 x = ((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a)) / (sb ^ 2 * S ^ 2) ∧
    riemannDown g K 0 2 2 1 x = -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * S ^ 3) ∧
    riemannDown g K 1 2 2 0 x = -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * S ^ 3) := by
  intro g K x sa sb S
  have hsa_pos : 0 < sa := arcsinhScale_pos hc a
  have hsb_pos : 0 < sb := arcsinhScale_pos hc b
  have hsa_ne : sa ≠ 0 := ne_of_gt hsa_pos
  have hsb_ne : sb ≠ 0 := ne_of_gt hsb_pos
  have hS_ne : S ≠ 0 := ne_of_gt (add_pos hsa_pos hsb_pos)
  have hsa_sq : sa ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
  have hsb_sq : sb ^ 2 = 4 * b ^ 2 + c ^ 2 := arcsinhScale_sq c b
  let d : Fin 3 → ℝ := ![sa, sb, S / 2]
  have hd_ne : ∀ i : Fin 3, d i ≠ 0 := fun i => by
    fin_cases i
    · exact hsa_ne
    · exact hsb_ne
    · exact div_ne_zero hS_ne (by norm_num)
  rcases e23_diagK_c2_and_d1_d2 hc a b with ⟨hg_c2, hK_c2, hg0, hK0, hd1K, hd2K⟩
  have hinv_ev : ∀ᶠ y in nhds x, g y * K y = 1 ∧ K y * g y = 1 :=
    Filter.Eventually.of_forall fun y =>
      ⟨arcsinhG_mul_arcsinhK hc (WithLp.toLp 2 y), arcsinhK_mul_arcsinhG hc (WithLp.toLp 2 y)⟩
  rcases riemannDown_of_diag_inv hd_ne hg_c2 hK_c2 hinv_ev hg0 hK0 with ⟨_, _, _, hR⟩
  have hR0110 : riemannDown g K 0 1 1 0 x = 0 := by
    rw [hR 0 1 1 0]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp [d]
  have hK01 : secCurvCoord g K 0 1 x = 0 := by
    unfold secCurvCoord; rw [hR0110, zero_div]
  have hS_add : sa + sb ≠ 0 := hS_ne
  have hS_add' : sb + sa ≠ 0 := by rw [add_comm]; exact hS_ne
  have hP3 : sa ^ 3 = (4 * a ^ 2 + c ^ 2) * sa := by rw [pow_succ, hsa_sq]
  have hP4 : sa ^ 4 = (4 * a ^ 2 + c ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsa_sq]
  have hQ3 : sb ^ 3 = (4 * b ^ 2 + c ^ 2) * sb := by rw [pow_succ, hsb_sq]
  have hQ4 : sb ^ 4 = (4 * b ^ 2 + c ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsb_sq]
  have hsa_eq : arcsinhScale c a = sa := rfl
  have hsb_eq : arcsinhScale c b = sb := rfl
  let d1g_e : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i r q =>
    -((d r)⁻¹ * partDeriv i (fun y => K y r q) x * (d q)⁻¹)
  let d2g_e : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j r q =>
    -((d r)⁻¹ * partDeriv i (partDeriv j (fun y => K y r q)) x * (d q)⁻¹) +
    (d r)⁻¹ * (d q)⁻¹ * ∑ p : Fin 3, (d p)⁻¹ *
      (partDeriv i (fun y => K y r p) x * partDeriv j (fun y => K y p q) x +
       partDeriv j (fun y => K y r p) x * partDeriv i (fun y => K y p q) x)
  let Gam_e : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k i j =>
    (1 / 2 : ℝ) * d k * (d1g_e i j k + d1g_e j i k - d1g_e k i j)
  have hd2g_0022 : d2g_e 0 0 2 2 = (-8 * c ^ 2 * S + 64 * a ^ 2 * sa) / (sa ^ 3 * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']; ring
  have hd2g_0220 : d2g_e 0 2 2 0 =
      (-4 * c ^ 2 * S + 16 * a * b * sb + 48 * a * b * sa + 32 * a ^ 2 * sa) / (sa ^ 3 * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hd2g_2020 : d2g_e 2 0 2 0 = d2g_e 0 2 2 0 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hd2g_2002 : d2g_e 2 0 0 2 = d2g_e 0 2 2 0 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hd2g_2200 : d2g_e 2 2 0 0 =
      (-8 * c ^ 2 * S + 16 * a * b * sb + 48 * a * b * sa - 16 * a ^ 2 * sb + 16 * a ^ 2 * sa) /
        (sa ^ 3 * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hd2g_1122 : d2g_e 1 1 2 2 = (-8 * c ^ 2 * S + 64 * b ^ 2 * sb) / (sb ^ 3 * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']; ring
  have hd2g_1221 : d2g_e 1 2 2 1 =
      (-4 * c ^ 2 * S + 32 * b ^ 2 * sb + 48 * a * b * sb + 16 * a * b * sa) / (sb ^ 3 * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hd2g_2121 : d2g_e 2 1 2 1 = d2g_e 1 2 2 1 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hd2g_2112 : d2g_e 2 1 1 2 = d2g_e 1 2 2 1 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hd2g_2211 : d2g_e 2 2 1 1 =
      (-8 * c ^ 2 * S + 16 * b ^ 2 * sb - 16 * b ^ 2 * sa + 48 * a * b * sb + 16 * a * b * sa) /
        (sb ^ 3 * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hd2g_0221 : d2g_e 0 2 2 1 =
      (-4 * sa * sb - 4 * c ^ 2 + 32 * a * b + 16 * a ^ 2) / (sa * sb * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hd2g_2021 : d2g_e 2 0 2 1 = d2g_e 0 2 2 1 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hd2g_1220 : d2g_e 1 2 2 0 =
      (-4 * sa * sb - 4 * c ^ 2 + 16 * b ^ 2 + 32 * a * b) / (sa * sb * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hd2g_2102 : d2g_e 2 1 0 2 = d2g_e 1 2 2 0 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hd2g_0122 : d2g_e 0 1 2 2 = 64 * a * b / (sa * sb * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']; ring
  have hd2g_1022 : d2g_e 1 0 2 2 = d2g_e 0 1 2 2 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hd2g_2201 : d2g_e 2 2 0 1 = 16 * (a + b) ^ 2 / (sa * sb * S ^ 3) := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]
    dsimp only [S]; field_simp [hsa_ne, hsb_ne, hS_add, hS_add']; ring
  have hd2g_2210 : d2g_e 2 2 1 0 = d2g_e 2 2 0 1 := by
    dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
    simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
  have hR0220 : riemannDown g K 0 2 2 0 x =
      2 * ((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) / (sa ^ 3 * S ^ 3) := by
    have h0 : riemannDown g K 0 2 2 0 x =
        (1 / 2 : ℝ) * (d2g_e 0 2 2 0 + d2g_e 0 2 2 0 - d2g_e 0 0 2 2 -
          d2g_e 2 0 2 0 - d2g_e 2 2 0 0 + d2g_e 2 0 0 2) +
        (1 / 2 : ℝ) * (d 0)⁻¹ * ∑ q : Fin 3,
          (partDeriv 0 (fun y => K y 0 q) x * (d1g_e 2 2 q + d1g_e 2 2 q - d1g_e q 2 2) -
           partDeriv 2 (fun y => K y 0 q) x * (d1g_e 0 2 q + d1g_e 2 0 q - d1g_e q 0 2)) +
        (d 0)⁻¹ * ∑ p : Fin 3, (Gam_e p 2 2 * Gam_e 0 0 p - Gam_e p 0 2 * Gam_e 0 2 p) := hR 0 2 2 0
    rw [h0, hd2g_2020, hd2g_2002, hd2g_0220, hd2g_0022, hd2g_2200]
    simp only [Fin.sum_univ_three, Gam_e, d1g_e, hd1K, d, hsa_eq, hsb_eq,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul, neg_zero, sub_self]
    change _ = 2 * ((c ^ 2 + sa * sb) * (sa + sb) + 4 * sa * b * (2 * a - b)) / (sa ^ 3 * (sa + sb) ^ 3)
    dsimp only [S]
    field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hR1221 : riemannDown g K 1 2 2 1 x =
      2 * ((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a)) / (sb ^ 3 * S ^ 3) := by
    have h0 : riemannDown g K 1 2 2 1 x =
        (1 / 2 : ℝ) * (d2g_e 1 2 2 1 + d2g_e 1 2 2 1 - d2g_e 1 1 2 2 -
          d2g_e 2 1 2 1 - d2g_e 2 2 1 1 + d2g_e 2 1 1 2) +
        (1 / 2 : ℝ) * (d 1)⁻¹ * ∑ q : Fin 3,
          (partDeriv 1 (fun y => K y 1 q) x * (d1g_e 2 2 q + d1g_e 2 2 q - d1g_e q 2 2) -
           partDeriv 2 (fun y => K y 1 q) x * (d1g_e 1 2 q + d1g_e 2 1 q - d1g_e q 1 2)) +
        (d 1)⁻¹ * ∑ p : Fin 3, (Gam_e p 2 2 * Gam_e 1 1 p - Gam_e p 1 2 * Gam_e 1 2 p) := hR 1 2 2 1
    rw [h0, hd2g_2121, hd2g_2112, hd2g_1221, hd2g_1122, hd2g_2211]
    simp only [Fin.sum_univ_three, Gam_e, d1g_e, hd1K, d, hsa_eq, hsb_eq,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul, neg_zero, sub_self]
    change _ = 2 * ((c ^ 2 + sa * sb) * (sa + sb) + 4 * sb * a * (2 * b - a)) / (sb ^ 3 * (sa + sb) ^ 3)
    dsimp only [S]
    field_simp [hsa_ne, hsb_ne, hS_add, hS_add']
    ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
  have hR0221 : riemannDown g K 0 2 2 1 x =
      -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * S ^ 3) := by
    have h0 : riemannDown g K 0 2 2 1 x =
        (1 / 2 : ℝ) * (d2g_e 0 2 2 1 + d2g_e 0 2 2 1 - d2g_e 0 1 2 2 -
          d2g_e 2 0 2 1 - d2g_e 2 2 0 1 + d2g_e 2 1 0 2) +
        (1 / 2 : ℝ) * (d 1)⁻¹ * ∑ q : Fin 3,
          (partDeriv 0 (fun y => K y 1 q) x * (d1g_e 2 2 q + d1g_e 2 2 q - d1g_e q 2 2) -
           partDeriv 2 (fun y => K y 1 q) x * (d1g_e 0 2 q + d1g_e 2 0 q - d1g_e q 0 2)) +
        (d 1)⁻¹ * ∑ p : Fin 3, (Gam_e p 2 2 * Gam_e 1 0 p - Gam_e p 0 2 * Gam_e 1 2 p) := hR 0 2 2 1
    rw [h0, hd2g_2021, hd2g_2102, hd2g_0221, hd2g_0122, hd2g_2201, hd2g_1220]
    simp only [Fin.sum_univ_three, Gam_e, d1g_e, hd1K, d, hsa_eq, hsb_eq,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul, neg_zero, sub_self]
    change _ = -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * (sa + sb) ^ 3)
    dsimp only [S]
    field_simp [hsa_ne, hsb_ne, hS_add, hS_add']; ring
  have hR1220 : riemannDown g K 1 2 2 0 x =
      -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * S ^ 3) := by
    have h0 : riemannDown g K 1 2 2 0 x =
        (1 / 2 : ℝ) * (d2g_e 1 2 2 0 + d2g_e 1 2 2 0 - d2g_e 1 0 2 2 -
          d2g_e 2 1 2 0 - d2g_e 2 2 1 0 + d2g_e 2 0 1 2) +
        (1 / 2 : ℝ) * (d 0)⁻¹ * ∑ q : Fin 3,
          (partDeriv 1 (fun y => K y 0 q) x * (d1g_e 2 2 q + d1g_e 2 2 q - d1g_e q 2 2) -
           partDeriv 2 (fun y => K y 0 q) x * (d1g_e 1 2 q + d1g_e 2 1 q - d1g_e q 1 2)) +
        (d 0)⁻¹ * ∑ p : Fin 3, (Gam_e p 2 2 * Gam_e 0 1 p - Gam_e p 1 2 * Gam_e 0 2 p) := hR 1 2 2 0
    have hd2g_2120 : d2g_e 2 1 2 0 = d2g_e 1 2 2 0 := by
      dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
      simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
    have hd2g_2012 : d2g_e 2 0 1 2 = d2g_e 0 2 2 1 := by
      dsimp only [d2g_e]; simp only [Fin.sum_univ_three, hd1K, hd2K]
      simp only [d, hsa_eq, hsb_eq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, mul_zero, zero_mul]; ring
    rw [h0, hd2g_2120, hd2g_2012, hd2g_1022, hd2g_2210, hd2g_1220, hd2g_0122, hd2g_2201, hd2g_0221]
    simp only [Fin.sum_univ_three, Gam_e, d1g_e, hd1K, d, hsa_eq, hsb_eq,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul, neg_zero, sub_self]
    change _ = -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * (sa + sb) ^ 3)
    dsimp only [S]
    field_simp [hsa_ne, hsb_ne, hS_add, hS_add']; ring
  have hg0' : arcsinhG c (WithLp.toLp 2 ![a, b, 0]) = Matrix.diagonal (fun i => (d i)⁻¹) := hg0
  have hK02 : secCurvCoord g K 0 2 x =
      ((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) / (sa ^ 2 * S ^ 2) := by
    unfold secCurvCoord; rw [hR0220]; dsimp only [g, x]; rw [hg0']; simp [d, Matrix.diagonal]
    field_simp [hsa_ne, hS_ne]
  have hK12 : secCurvCoord g K 1 2 x =
      ((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a)) / (sb ^ 2 * S ^ 2) := by
    unfold secCurvCoord; rw [hR1221]; dsimp only [g, x]; rw [hg0']; simp [d, Matrix.diagonal]
    field_simp [hsb_ne, hS_ne]
  exact ⟨hR0110, hK01, hK02, hK12, hR0221, hR1220⟩

/-! ### 4. All-81 Scalar Riemann Formula, The Jewel Determinant Identity & Global `K ≥ 0 ⇔ P = λ I₂` -/

private def e23C1 (i r q : Fin 3) : ℤ :=
  match i.val, r.val, q.val with
  | 0, 0, 0 => 2 | 0, 2, 2 => 1
  | 1, 1, 1 => 2 | 1, 2, 2 => 1
  | 2, 0, 2 => 1 | 2, 2, 0 => 1 | 2, 1, 2 => 1 | 2, 2, 1 => 1
  | _, _, _ => 0

private def e23C2 (i j r q : Fin 3) : ℤ :=
  match i.val, j.val, r.val, q.val with
  | 0, 0, 0, 0 => 4 | 1, 1, 1, 1 => 4
  | 0, 0, 2, 2 => 2 | 1, 1, 2, 2 => 2
  | 2, 2, 0, 0 => 2 | 2, 2, 1, 1 => 2 | 2, 2, 2, 2 => 2
  | 0, 2, 0, 2 => 1 | 2, 0, 0, 2 => 1 | 0, 2, 2, 0 => 1 | 2, 0, 2, 0 => 1
  | 0, 2, 1, 2 => 1 | 2, 0, 1, 2 => 1 | 0, 2, 2, 1 => 1 | 2, 0, 2, 1 => 1
  | 1, 2, 0, 2 => 1 | 2, 1, 0, 2 => 1 | 1, 2, 2, 0 => 1 | 2, 1, 2, 0 => 1
  | 1, 2, 1, 2 => 1 | 2, 1, 1, 2 => 1 | 1, 2, 2, 1 => 1 | 2, 1, 2, 1 => 1
  | _, _, _, _ => 0

private def e23Omega (i j : Fin 3) : ℤ :=
  (match i.val with | 0 => 1 | 1 => -1 | _ => 0) * (if j.val = 2 then 1 else 0) -
  (match j.val with | 0 => 1 | 1 => -1 | _ => 0) * (if i.val = 2 then 1 else 0)

private lemma e23_scalar_tensor_q (i j k l : Fin 3) :
    -(e23C2 i j k l + e23C2 i k j l - e23C2 i l j k -
      e23C2 j i k l - e23C2 j k i l + e23C2 j l i k) =
      -2 * (e23Omega i j * e23Omega k l) := by
  decide +revert

private def e23D1 (i j r q : Fin 3) : ℤ :=
  ∑ m : Fin 3, (e23C1 i r m * e23C1 j m q + e23C1 j r m * e23C1 i m q)

private def e23G1 (k i j : Fin 3) : ℤ :=
  e23C1 i j k + e23C1 j i k - e23C1 k i j

private lemma e23_scalar_tensor_p (i j k l : Fin 3) :
    2 * (e23D1 i j k l + e23D1 i k j l - e23D1 i l j k -
      e23D1 j i k l - e23D1 j k i l + e23D1 j l i k) -
    2 * ∑ q : Fin 3, (e23C1 i l q * e23G1 q j k - e23C1 j l q * e23G1 q i k) +
    ∑ m : Fin 3, (e23G1 m j k * e23G1 l i m - e23G1 m i k * e23G1 l j m) =
      -3 * (e23Omega i j * e23Omega k l) := by
  simp only [e23D1, Fin.sum_univ_three]
  decide +revert

set_option maxHeartbeats 800000 in
/-- At every scalar matrix `P = a I₂` (`c > 0, a ∈ ℝ`), ALL 81 components of `riemannDown`
equal `-((3a² + c²)/s⁵) * ω(i,j) * ω(k,l)` (`ω = (dx₀ - dx₁) ∧ dx₂`), hence EVERY 2-plane
has non-negative sectional curvature `K(u, v) ≥ 0`! -/
theorem arcsinhG_scalar_nonneg_all_planes {c : ℝ} (hc : 0 < c) (a : ℝ) (u v : Fin 3 → ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let s := arcsinhScale c a
    (∀ i j k l : Fin 3,
      riemannDown g K i j k l ![a, a, 0] =
        -((3 * a ^ 2 + c ^ 2) / s ^ 5) * ((e23Omega i j * e23Omega k l : ℤ) : ℝ)) ∧
    0 ≤ secCurvPlane g K u v ![a, a, 0] := by
  intro g K s
  have hs_pos : 0 < s := arcsinhScale_pos hc a
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
  rcases e23_diagK_c2_and_d1_d2 hc a a with ⟨hg_c2, hK_c2, hg0, hK0, hd1K, hd2K⟩
  have hg0' : g ![a, a, 0] = s⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h0 : g ![a, a, 0] = Matrix.diagonal (fun i => (![s, s, (s + s) / 2] i)⁻¹) := hg0
    rw [h0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, Matrix.smul_apply, Matrix.one_apply] <;> field_simp [hs_ne] <;> ring
  have hK0' : K ![a, a, 0] = s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h0 : K ![a, a, 0] = Matrix.diagonal ![s, s, (s + s) / 2] := hK0
    rw [h0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have hinv_ev : ∀ᶠ y in nhds ![a, a, 0], g y * K y = 1 ∧ K y * g y = 1 :=
    Filter.Eventually.of_forall fun y =>
      ⟨arcsinhG_mul_arcsinhK hc (WithLp.toLp 2 y), arcsinhK_mul_arcsinhG hc (WithLp.toLp 2 y)⟩
  rcases riemannDown_of_scalar_inv hs_ne hg_c2 hK_c2 hinv_ev hg0' hK0' with ⟨_, _, _, hR⟩
  have hC1 : ∀ i r q : Fin 3,
      partDeriv i (fun y => arcsinhK c (WithLp.toLp 2 y) r q) ![a, a, 0] =
        (2 * a / s) * (e23C1 i r q : ℝ) := by
    intro i r q; rw [hd1K]
    fin_cases i <;> fin_cases r <;> fin_cases q <;> simp [e23C1, s] <;> try ring
  have hC2 : ∀ i j r q : Fin 3,
      partDeriv i (partDeriv j (fun y => arcsinhK c (WithLp.toLp 2 y) r q)) ![a, a, 0] =
        (c ^ 2 / s ^ 3) * (e23C2 i j r q : ℝ) := by
    intro i j r q; rw [hd2K]
    have hs_eq : arcsinhScale c a = s := rfl
    have hs2_ne : s + s ≠ 0 := ne_of_gt (add_pos hs_pos hs_pos)
    have hw : 2 * (a + a) / (s + s) = 2 * a / s := by field_simp [hs_ne, hs2_ne]; ring
    have h2w : 2 - 2 * (2 * a / s) ^ 2 = 2 * c ^ 2 / s ^ 2 := by
      field_simp [hs_ne]; nlinarith [hs_sq]
    have h1w : (1 - (2 * a / s) ^ 2) * (s⁻¹ + s⁻¹) = 2 * c ^ 2 / s ^ 3 := by
      field_simp [hs_ne]; nlinarith [hs_sq]
    have h4w : (2 - 4 * a * (2 * a / s) / s) / (s + s) = c ^ 2 / s ^ 3 := by
      field_simp [hs_ne, hs2_ne]; nlinarith [hs_sq]
    simp only [hs_eq]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        e23C2] <;>
      simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_zero, mul_one]
    all_goals first
      | rfl
      | (ring)
      | (rw [hw, h2w]; ring)
      | (rw [hw, h1w])
      | (rw [hw, h4w])
      | (simp only [hw]; field_simp [hs_ne, hs2_ne]; nlinarith [hs_sq])
  have hR_all : ∀ i j k l : Fin 3,
      riemannDown g K i j k l ![a, a, 0] =
        -((3 * a ^ 2 + c ^ 2) / s ^ 5) * ((e23Omega i j * e23Omega k l : ℤ) : ℝ) := by
    intro i j k l
    rw [hR i j k l]
    have hD_cast : ∀ a' b' r' q' : Fin 3,
        ∑ p : Fin 3, (partDeriv a' (fun y => arcsinhK c (WithLp.toLp 2 y) r' p) ![a, a, 0] *
            partDeriv b' (fun y => arcsinhK c (WithLp.toLp 2 y) p q') ![a, a, 0] +
          partDeriv b' (fun y => arcsinhK c (WithLp.toLp 2 y) r' p) ![a, a, 0] *
            partDeriv a' (fun y => arcsinhK c (WithLp.toLp 2 y) p q') ![a, a, 0]) =
        (2 * a / s) ^ 2 * (e23D1 a' b' r' q' : ℝ) := fun a' b' r' q' => by
      simp only [hC1, e23D1, Int.cast_sum, Int.cast_add, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hG_cast : ∀ r' a' b' : Fin 3,
        -s⁻¹ ^ 2 * partDeriv a' (fun y => arcsinhK c (WithLp.toLp 2 y) b' r') ![a, a, 0] +
          -s⁻¹ ^ 2 * partDeriv b' (fun y => arcsinhK c (WithLp.toLp 2 y) a' r') ![a, a, 0] -
          -s⁻¹ ^ 2 * partDeriv r' (fun y => arcsinhK c (WithLp.toLp 2 y) a' b') ![a, a, 0] =
        -(s⁻¹ ^ 2 * (2 * a / s)) * (e23G1 r' a' b' : ℝ) := fun r' a' b' => by
      simp only [hC1, e23G1, Int.cast_sub, Int.cast_add]; ring
    have hq_id : (-(e23C2 i j k l + e23C2 i k j l - e23C2 i l j k -
        e23C2 j i k l - e23C2 j k i l + e23C2 j l i k : ℤ) : ℝ) =
        -2 * ((e23Omega i j * e23Omega k l : ℤ) : ℝ) := by
      exact_mod_cast e23_scalar_tensor_q i j k l
    have hp_id : ((2 * (e23D1 i j k l + e23D1 i k j l - e23D1 i l j k -
        e23D1 j i k l - e23D1 j k i l + e23D1 j l i k) -
        2 * ∑ q : Fin 3, (e23C1 i l q * e23G1 q j k - e23C1 j l q * e23G1 q i k) +
        ∑ p : Fin 3, (e23G1 p j k * e23G1 l i p - e23G1 p i k * e23G1 l j p) : ℤ) : ℝ) =
        -3 * ((e23Omega i j * e23Omega k l : ℤ) : ℝ) := by
      exact_mod_cast e23_scalar_tensor_p i j k l
    have hsum1 : ∑ q : Fin 3,
        (partDeriv i (fun y => arcsinhK c (WithLp.toLp 2 y) l q) ![a, a, 0] *
            (-s⁻¹ ^ 2 * partDeriv j (fun y => arcsinhK c (WithLp.toLp 2 y) k q) ![a, a, 0] +
             -s⁻¹ ^ 2 * partDeriv k (fun y => arcsinhK c (WithLp.toLp 2 y) j q) ![a, a, 0] -
             -s⁻¹ ^ 2 * partDeriv q (fun y => arcsinhK c (WithLp.toLp 2 y) j k) ![a, a, 0]) -
         partDeriv j (fun y => arcsinhK c (WithLp.toLp 2 y) l q) ![a, a, 0] *
            (-s⁻¹ ^ 2 * partDeriv i (fun y => arcsinhK c (WithLp.toLp 2 y) k q) ![a, a, 0] +
             -s⁻¹ ^ 2 * partDeriv k (fun y => arcsinhK c (WithLp.toLp 2 y) i q) ![a, a, 0] -
             -s⁻¹ ^ 2 * partDeriv q (fun y => arcsinhK c (WithLp.toLp 2 y) i k) ![a, a, 0])) =
        -(s⁻¹ ^ 2 * (2 * a / s) ^ 2) *
          ((∑ q : Fin 3, (e23C1 i l q * e23G1 q j k - e23C1 j l q * e23G1 q i k) : ℤ) : ℝ) := by
      simp only [hG_cast, hC1, Int.cast_sum, Int.cast_sub, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by field_simp [hs_ne]; ring
    have hsum2 : ∑ p : Fin 3,
        (1 / 2 * s *
            (-s⁻¹ ^ 2 * partDeriv j (fun y => arcsinhK c (WithLp.toLp 2 y) k p) ![a, a, 0] +
             -s⁻¹ ^ 2 * partDeriv k (fun y => arcsinhK c (WithLp.toLp 2 y) j p) ![a, a, 0] -
             -s⁻¹ ^ 2 * partDeriv p (fun y => arcsinhK c (WithLp.toLp 2 y) j k) ![a, a, 0]) *
          (1 / 2 * s *
            (-s⁻¹ ^ 2 * partDeriv i (fun y => arcsinhK c (WithLp.toLp 2 y) p l) ![a, a, 0] +
             -s⁻¹ ^ 2 * partDeriv p (fun y => arcsinhK c (WithLp.toLp 2 y) i l) ![a, a, 0] -
             -s⁻¹ ^ 2 * partDeriv l (fun y => arcsinhK c (WithLp.toLp 2 y) i p) ![a, a, 0])) -
         1 / 2 * s *
            (-s⁻¹ ^ 2 * partDeriv i (fun y => arcsinhK c (WithLp.toLp 2 y) k p) ![a, a, 0] +
             -s⁻¹ ^ 2 * partDeriv k (fun y => arcsinhK c (WithLp.toLp 2 y) i p) ![a, a, 0] -
             -s⁻¹ ^ 2 * partDeriv p (fun y => arcsinhK c (WithLp.toLp 2 y) i k) ![a, a, 0]) *
          (1 / 2 * s *
            (-s⁻¹ ^ 2 * partDeriv j (fun y => arcsinhK c (WithLp.toLp 2 y) p l) ![a, a, 0] +
             -s⁻¹ ^ 2 * partDeriv p (fun y => arcsinhK c (WithLp.toLp 2 y) j l) ![a, a, 0] -
             -s⁻¹ ^ 2 * partDeriv l (fun y => arcsinhK c (WithLp.toLp 2 y) j p) ![a, a, 0]))) =
        (1 / 4 : ℝ) * s⁻¹ ^ 2 * (2 * a / s) ^ 2 *
          ((∑ p : Fin 3, (e23G1 p j k * e23G1 l i p - e23G1 p i k * e23G1 l j p) : ℤ) : ℝ) := by
      simp only [hG_cast, Int.cast_sum, Int.cast_sub, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by field_simp [hs_ne]; ring
    simp only [hsum1, hsum2, hD_cast, hC2]
    have hsplit :
        (1 / 2 : ℝ) *
            (-s⁻¹ ^ 2 * (c ^ 2 / s ^ 3 * (e23C2 i j k l : ℝ)) +
              s⁻¹ ^ 3 * ((2 * a / s) ^ 2 * (e23D1 i j k l : ℝ)) +
              (-s⁻¹ ^ 2 * (c ^ 2 / s ^ 3 * (e23C2 i k j l : ℝ)) +
                s⁻¹ ^ 3 * ((2 * a / s) ^ 2 * (e23D1 i k j l : ℝ))) -
              (-s⁻¹ ^ 2 * (c ^ 2 / s ^ 3 * (e23C2 i l j k : ℝ)) +
                s⁻¹ ^ 3 * ((2 * a / s) ^ 2 * (e23D1 i l j k : ℝ))) -
              (-s⁻¹ ^ 2 * (c ^ 2 / s ^ 3 * (e23C2 j i k l : ℝ)) +
                s⁻¹ ^ 3 * ((2 * a / s) ^ 2 * (e23D1 j i k l : ℝ))) -
              (-s⁻¹ ^ 2 * (c ^ 2 / s ^ 3 * (e23C2 j k i l : ℝ)) +
                s⁻¹ ^ 3 * ((2 * a / s) ^ 2 * (e23D1 j k i l : ℝ))) +
              (-s⁻¹ ^ 2 * (c ^ 2 / s ^ 3 * (e23C2 j l i k : ℝ)) +
                s⁻¹ ^ 3 * ((2 * a / s) ^ 2 * (e23D1 j l i k : ℝ)))) +
          (1 / 2 : ℝ) * s⁻¹ *
            (-(s⁻¹ ^ 2 * (2 * a / s) ^ 2) *
              ((∑ q : Fin 3, (e23C1 i l q * e23G1 q j k - e23C1 j l q * e23G1 q i k) : ℤ) : ℝ)) +
          s⁻¹ *
            ((1 / 4 : ℝ) * s⁻¹ ^ 2 * (2 * a / s) ^ 2 *
              ((∑ p : Fin 3, (e23G1 p j k * e23G1 l i p - e23G1 p i k * e23G1 l j p) : ℤ) : ℝ)) =
        (1 / 2 : ℝ) * (c ^ 2 / s ^ 5) *
          (-(e23C2 i j k l + e23C2 i k j l - e23C2 i l j k -
            e23C2 j i k l - e23C2 j k i l + e23C2 j l i k : ℤ) : ℝ) +
        (1 / 4 : ℝ) * (s⁻¹ ^ 3 * (2 * a / s) ^ 2) *
          ((2 * (e23D1 i j k l + e23D1 i k j l - e23D1 i l j k -
            e23D1 j i k l - e23D1 j k i l + e23D1 j l i k) -
            2 * ∑ q : Fin 3, (e23C1 i l q * e23G1 q j k - e23C1 j l q * e23G1 q i k) +
            ∑ p : Fin 3, (e23G1 p j k * e23G1 l i p - e23G1 p i k * e23G1 l j p) : ℤ) : ℝ) := by
      simp only [Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      field_simp [hs_ne]; ring
    rw [hsplit, hq_id, hp_id]
    push_cast; field_simp [hs_ne]; ring
  have hnonneg : 0 ≤ secCurvPlane g K u v ![a, a, 0] := by
    unfold secCurvPlane
    have hnum : riemannDownForm g K u v v u ![a, a, 0] =
        (3 * a ^ 2 + c ^ 2) / s ^ 5 * ((u 0 - u 1) * v 2 - (v 0 - v 1) * u 2) ^ 2 := by
      unfold riemannDownForm
      simp only [hR_all, Int.cast_mul]
      have hfac :
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            u i * v j * v k * u l *
              (-((3 * a ^ 2 + c ^ 2) / s ^ 5) * ((e23Omega i j : ℝ) * (e23Omega k l : ℝ))) =
          -((3 * a ^ 2 + c ^ 2) / s ^ 5) *
            (∑ i : Fin 3, ∑ j : Fin 3, u i * v j * (e23Omega i j : ℝ)) *
            (∑ k : Fin 3, ∑ l : Fin 3, v k * u l * (e23Omega k l : ℝ)) := by
        rw [mul_assoc]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hfac]
      have h1 : ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * (e23Omega i j : ℝ) =
          (u 0 - u 1) * v 2 - (v 0 - v 1) * u 2 := by
        simp [Fin.sum_univ_three, e23Omega]; ring
      have h2 : ∑ k : Fin 3, ∑ l : Fin 3, v k * u l * (e23Omega k l : ℝ) =
          -((u 0 - u 1) * v 2 - (v 0 - v 1) * u 2) := by
        simp [Fin.sum_univ_three, e23Omega]; ring
      rw [h1, h2]; ring
    have hden_nn : 0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, u i * u j * g ![a, a, 0] i j) *
        (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * g ![a, a, 0] i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, u i * v j * g ![a, a, 0] i j) ^ 2 := by
      simp only [hg0', Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, mul_zero, mul_one, add_zero, zero_add]
      have hcs : ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 : ℝ) ≤
          (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
          sq_nonneg (u 1 * v 2 - u 2 * v 1)]
      have hscaled := mul_le_mul_of_nonneg_left hcs (sq_nonneg s⁻¹)
      have heq_l :
          (u 0 * u 0 * s⁻¹ + u 1 * u 1 * s⁻¹ + u 2 * u 2 * s⁻¹) *
            (v 0 * v 0 * s⁻¹ + v 1 * v 1 * s⁻¹ + v 2 * v 2 * s⁻¹) -
            (u 0 * v 0 * s⁻¹ + u 1 * v 1 * s⁻¹ + u 2 * v 2 * s⁻¹) ^ 2 =
          s⁻¹ ^ 2 * ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) -
            s⁻¹ ^ 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by ring
      rw [heq_l]; linarith
    rw [hnum]
    exact div_nonneg (by positivity) hden_nn
  exact ⟨hR_all, hnonneg⟩

/-- **The Jewel Determinant Identity & Global Non-Scalar Negative Curvature `iff` (Diagonal)**:
For ALL `c > 0` and ALL `a, b ∈ ℝ` — **even strictly inside `SPD(2)` (`a > 0, b > 0`)**:
1. `K₀₂ K₁₂ - K_off² = -8 c² (a - b)² (c² + s_a s_b - 4ab) / (s_a² s_b² (s_a + s_b)⁴)`,
2. `(s_a s_b)² - (4ab + c²)² = 4 c² (a - b)² ≥ 0` and `2 c² ≤ c² + s_a s_b - 4ab`,
3. `a ≠ b → K₀₂ K₁₂ - K_off² < 0 ∧ ∃ w, secCurvPlane g K w ![0, 0, 1] ![a, b, 0] < 0`,
4. **`(∀ u v, 0 ≤ secCurvPlane g K u v ![a, b, 0]) ↔ a = b`**! -/
private lemma e23_neg_plane_exists {k02 k12 koff sa sb : ℝ}
    (hsa : 0 < sa) (hsb : 0 < sb) (hdet : k02 * k12 - koff ^ 2 < 0) :
    ∃ α β : ℝ,
      ((α / Real.sqrt sa) ^ 2 * k02 +
       2 * (α / Real.sqrt sa) * (β / Real.sqrt sb) * koff +
       (β / Real.sqrt sb) ^ 2 * k12) /
      ((α / Real.sqrt sa) ^ 2 + (β / Real.sqrt sb) ^ 2) < 0 := by
  have hsra_ne : Real.sqrt sa ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsa)
  have hsrb_ne : Real.sqrt sb ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsb)
  by_cases hpos : 0 < k02
  · refine ⟨-koff * Real.sqrt sa, k02 * Real.sqrt sb, ?_⟩
    simp only [mul_div_cancel_right₀ _ hsra_ne, mul_div_cancel_right₀ _ hsrb_ne]
    exact div_neg_of_neg_of_pos (by nlinarith [hdet, hpos]) (by nlinarith [sq_nonneg koff, sq_pos_of_pos hpos])
  · push_neg at hpos
    by_cases hneg : k02 < 0
    · refine ⟨Real.sqrt sa, 0, ?_⟩
      simp only [div_self hsra_ne, zero_div]; linarith
    · have h0 : k02 = 0 := le_antisymm hpos (not_lt.mp hneg)
      have hkne : koff ≠ 0 := fun hk => by rw [h0, hk] at hdet; norm_num at hdet
      let t := -(k12 + 1) / (2 * koff)
      refine ⟨t * Real.sqrt sa, Real.sqrt sb, ?_⟩
      simp only [mul_div_cancel_right₀ _ hsra_ne, div_self hsrb_ne, h0]
      have hnum : t ^ 2 * 0 + 2 * t * 1 * koff + 1 ^ 2 * k12 = -1 := by
        dsimp only [t]; field_simp [hkne]; ring
      rw [hnum]
      exact div_neg_of_neg_of_pos (by norm_num) (by nlinarith [sq_nonneg t])

set_option maxHeartbeats 800000 in
theorem arcsinhG_det_identity_and_neg_curv_iff_diag {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, b, 0]
    let sa := arcsinhScale c a
    let sb := arcsinhScale c b
    let S := sa + sb
    let K02 := secCurvCoord g K 0 2 x
    let K12 := secCurvCoord g K 1 2 x
    let Koff := -2 * (c ^ 2 + sa * sb + 2 * a * b) / (Real.sqrt (sa * sb) * S ^ 2)
    K02 * K12 - Koff ^ 2 =
      -8 * c ^ 2 * (a - b) ^ 2 * (c ^ 2 + sa * sb - 4 * a * b) / (sa ^ 2 * sb ^ 2 * S ^ 4) ∧
    (sa * sb) ^ 2 - (4 * a * b + c ^ 2) ^ 2 = 4 * c ^ 2 * (a - b) ^ 2 ∧
    2 * c ^ 2 ≤ c ^ 2 + sa * sb - 4 * a * b ∧
    (a ≠ b → K02 * K12 - Koff ^ 2 < 0 ∧
      ∃ w : Fin 3 → ℝ, secCurvPlane g K w ![0, 0, 1] x < 0) ∧
    ((∀ u v : Fin 3 → ℝ, 0 ≤ secCurvPlane g K u v x) ↔ a = b) := by
  intro g K x sa sb S K02 K12 Koff
  have hsa_pos : 0 < sa := arcsinhScale_pos hc a
  have hsb_pos : 0 < sb := arcsinhScale_pos hc b
  have hsa_ne : sa ≠ 0 := ne_of_gt hsa_pos
  have hsb_ne : sb ≠ 0 := ne_of_gt hsb_pos
  have hS_pos : 0 < S := add_pos hsa_pos hsb_pos
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hsa_sq : sa ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
  have hsb_sq : sb ^ 2 = 4 * b ^ 2 + c ^ 2 := arcsinhScale_sq c b
  rcases arcsinhG_general_diag_curvature hc a b with ⟨_, _, hK02, hK12, hR0221, hR1220⟩
  have hcs_sq : (sa * sb) ^ 2 - (4 * a * b + c ^ 2) ^ 2 = 4 * c ^ 2 * (a - b) ^ 2 := by
    rw [mul_pow, hsa_sq, hsb_sq]; ring
  have hcs : 2 * c ^ 2 ≤ c ^ 2 + sa * sb - 4 * a * b := by
    have hnn : 0 ≤ sa * sb := mul_nonneg (le_of_lt hsa_pos) (le_of_lt hsb_pos)
    have hle : (4 * a * b + c ^ 2) ^ 2 ≤ (sa * sb) ^ 2 := by nlinarith [hcs_sq, sq_nonneg (c * (a - b))]
    have : 4 * a * b + c ^ 2 ≤ sa * sb := by nlinarith
    linarith
  have hdet : K02 * K12 - Koff ^ 2 =
      -8 * c ^ 2 * (a - b) ^ 2 * (c ^ 2 + sa * sb - 4 * a * b) / (sa ^ 2 * sb ^ 2 * S ^ 4) := by
    change secCurvCoord g K 0 2 x * secCurvCoord g K 1 2 x - Koff ^ 2 = _
    rw [hK02, hK12]
    dsimp only [Koff, sa, sb, S]
    have hsqrt_sq : Real.sqrt (arcsinhScale c a * arcsinhScale c b) ^ 2 = arcsinhScale c a * arcsinhScale c b :=
      Real.sq_sqrt (by positivity)
    simp only [div_pow, mul_pow, hsqrt_sq]
    have hred : ((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) *
        ((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a)) -
        4 * sa * sb * (c ^ 2 + sa * sb + 2 * a * b) ^ 2 =
        -8 * c ^ 2 * (a - b) ^ 2 * (c ^ 2 + sa * sb - 4 * a * b) := by
      dsimp only [S]
      have hP3 : sa ^ 3 = (4 * a ^ 2 + c ^ 2) * sa := by rw [pow_succ, hsa_sq]
      have hP4 : sa ^ 4 = (4 * a ^ 2 + c ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsa_sq]
      have hQ3 : sb ^ 3 = (4 * b ^ 2 + c ^ 2) * sb := by rw [pow_succ, hsb_sq]
      have hQ4 : sb ^ 4 = (4 * b ^ 2 + c ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsb_sq]
      ring_nf; simp only [hP4, hP3, hsa_sq, hQ4, hQ3, hsb_sq]; ring
    have hf1 :
        ((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) / (sa ^ 2 * S ^ 2) *
          (((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a)) / (sb ^ 2 * S ^ 2)) =
        (((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) *
          ((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a))) / (sa ^ 2 * sb ^ 2 * S ^ 4) := by
      rw [div_mul_div_comm]; congr 1; ring
    have hf2 :
        (-2 : ℝ) ^ 2 * (c ^ 2 + sa * sb + 2 * a * b) ^ 2 / (sa * sb * (S ^ 2) ^ 2) =
        (4 * sa * sb * (c ^ 2 + sa * sb + 2 * a * b) ^ 2) / (sa ^ 2 * sb ^ 2 * S ^ 4) := by
      field_simp [hsa_ne, hsb_ne, hS_ne]; ring
    change ((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) / (sa ^ 2 * S ^ 2) *
        (((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a)) / (sb ^ 2 * S ^ 2)) -
        (-2 : ℝ) ^ 2 * (c ^ 2 + sa * sb + 2 * a * b) ^ 2 / (sa * sb * (S ^ 2) ^ 2) =
        -8 * c ^ 2 * (a - b) ^ 2 * (c ^ 2 + sa * sb - 4 * a * b) / (sa ^ 2 * sb ^ 2 * S ^ 4)
    rw [hf1, hf2, ← sub_div, hred]
  have hneg_of_ne : a ≠ b → K02 * K12 - Koff ^ 2 < 0 ∧
      ∃ w : Fin 3 → ℝ, secCurvPlane g K w ![0, 0, 1] x < 0 := fun hab => by
    have hdet_neg : K02 * K12 - Koff ^ 2 < 0 := by
      rw [hdet]
      have hnum : -8 * c ^ 2 * (a - b) ^ 2 * (c ^ 2 + sa * sb - 4 * a * b) < 0 := by
        have hpos1 : 0 < c ^ 2 := sq_pos_of_pos hc
        have hpos2 : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
        have hpos3 : 0 < c ^ 2 + sa * sb - 4 * a * b := by linarith [hcs, hpos1]
        nlinarith [mul_pos (mul_pos hpos1 hpos2) hpos3]
      exact div_neg_of_neg_of_pos hnum (by positivity)
    have hplane_eq : ∀ α β : ℝ,
        secCurvPlane g K ![α, β, 0] ![0, 0, 1] x =
          ((α / Real.sqrt sa) ^ 2 * K02 +
           2 * (α / Real.sqrt sa) * (β / Real.sqrt sb) * Koff +
           (β / Real.sqrt sb) ^ 2 * K12) /
          ((α / Real.sqrt sa) ^ 2 + (β / Real.sqrt sb) ^ 2) := by
      intro α β
      have hg_x := arcsinhG_diag_eq hc a b
      have hsqa : Real.sqrt sa ^ 2 = sa := Real.sq_sqrt (le_of_lt hsa_pos)
      have hsqb : Real.sqrt sb ^ 2 = sb := Real.sq_sqrt (le_of_lt hsb_pos)
      have hsra_ne : Real.sqrt sa ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsa_pos)
      have hsrb_ne : Real.sqrt sb ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsb_pos)
      have hR0220 : riemannDown g K 0 2 2 0 x = K02 * (2 / (sa * S)) := by
        have h : riemannDown g K 0 2 2 0 x / (g x 0 0 * g x 2 2 - g x 0 2 ^ 2) = K02 := rfl
        have hgd : g x 0 0 * g x 2 2 - g x 0 2 ^ 2 = 2 / (sa * S) := by
          change arcsinhG c (WithLp.toLp 2 ![a, b, 0]) 0 0 * arcsinhG c (WithLp.toLp 2 ![a, b, 0]) 2 2 -
            arcsinhG c (WithLp.toLp 2 ![a, b, 0]) 0 2 ^ 2 = _
          rw [hg_x]; simp [sa, sb, S]; field_simp [hsa_ne, hsb_ne, hS_ne]
        rw [hgd] at h
        exact (div_eq_iff (by positivity : (2 / (sa * S) : ℝ) ≠ 0)).mp h
      have hR1221 : riemannDown g K 1 2 2 1 x = K12 * (2 / (sb * S)) := by
        have h : riemannDown g K 1 2 2 1 x / (g x 1 1 * g x 2 2 - g x 1 2 ^ 2) = K12 := rfl
        have hgd : g x 1 1 * g x 2 2 - g x 1 2 ^ 2 = 2 / (sb * S) := by
          change arcsinhG c (WithLp.toLp 2 ![a, b, 0]) 1 1 * arcsinhG c (WithLp.toLp 2 ![a, b, 0]) 2 2 -
            arcsinhG c (WithLp.toLp 2 ![a, b, 0]) 1 2 ^ 2 = _
          rw [hg_x]; simp [sa, sb, S]; field_simp [hsa_ne, hsb_ne, hS_ne]
        rw [hgd] at h
        exact (div_eq_iff (by positivity : (2 / (sb * S) : ℝ) ≠ 0)).mp h
      have hRoff : riemannDown g K 0 2 2 1 x = Koff * (2 / (Real.sqrt (sa * sb) * S)) := by
        rw [hR0221]; dsimp only [Koff]
        have hsq_ab : Real.sqrt (sa * sb) * Real.sqrt (sa * sb) = sa * sb :=
          Real.mul_self_sqrt (le_of_lt (mul_pos hsa_pos hsb_pos))
        have hden : Real.sqrt (sa * sb) * S ^ 2 * (Real.sqrt (sa * sb) * S) = sa * sb * S ^ 3 := by
          calc Real.sqrt (sa * sb) * S ^ 2 * (Real.sqrt (sa * sb) * S)
              = (Real.sqrt (sa * sb) * Real.sqrt (sa * sb)) * S ^ 3 := by ring
            _ = sa * sb * S ^ 3 := by rw [hsq_ab]
        rw [div_mul_div_comm, hden]; ring
      unfold secCurvPlane riemannDownForm
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      have hRoff2 : riemannDown g K 1 2 2 0 x = Koff * (2 / (Real.sqrt (sa * sb) * S)) := by
        rw [hR1220, ← hR0221, hRoff]
      have hg_ent : g x 0 0 = sa⁻¹ ∧ g x 1 1 = sb⁻¹ ∧ g x 2 2 = 2 / S ∧
          g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 0 2 = 0 ∧ g x 1 2 = 0 := by
        dsimp only [g, x]
        rw [hg_x]; simp [sa, sb, S]
      rcases hg_ent with ⟨hg00, hg11, hg22, hg01, hg10, hg02, hg12⟩
      rw [hR0220, hR1221, hRoff, hRoff2, hg00, hg11, hg22, hg01, hg10, hg02, hg12]
      have hsq_mul : Real.sqrt (sa * sb) = Real.sqrt sa * Real.sqrt sb := Real.sqrt_mul (le_of_lt hsa_pos) sb
      rw [hsq_mul]
      field_simp [hsa_ne, hsb_ne, hS_ne, hsra_ne, hsrb_ne]
      rw [show α ^ 2 * sb * 2 + sa * β ^ 2 * 2 = 2 * (α ^ 2 * sb + sa * β ^ 2) by ring,
        mul_inv, show Real.sqrt sb ^ 3 = Real.sqrt sb ^ 2 * Real.sqrt sb by ring, hsqa, hsqb]
      ring
    rcases e23_neg_plane_exists hsa_pos hsb_pos hdet_neg with ⟨α, β, hneg_p⟩
    exact ⟨hdet_neg, ![α, β, 0], (hplane_eq α β).symm ▸ hneg_p⟩
  have hiff : (∀ u v : Fin 3 → ℝ, 0 ≤ secCurvPlane g K u v x) ↔ a = b := by
    constructor
    · intro hall
      by_contra hab
      rcases (hneg_of_ne hab).2 with ⟨w, hw⟩
      linarith [hall w ![0, 0, 1]]
    · intro hab; subst hab
      exact fun u v => (arcsinhG_scalar_nonneg_all_planes hc a u v).2
  exact ⟨hdet, hcs_sq, hcs, hneg_of_ne, hiff⟩

/-! ### 5. Full `O(2)`-Equivariant `Sym(2)` Dichotomy: `K ≥ 0 ⇔ P = λ I₂` -/

private lemma e23_partDeriv_comp_mat {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (R.mulVec x)) (i : Fin n) :
    partDeriv i (fun y => f (R.mulVec y)) x =
      ∑ a : Fin n, R a i * partDeriv a f (R.mulVec x) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecLin R).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y => f (L y)) ((fderiv ℝ f (L x)).comp L) x :=
    hf.hasFDerivAt.comp x L.hasFDerivAt
  change partDeriv i (fun y => f (L y)) x = _
  rw [e23_partDeriv_eq_fderiv i hcomp.differentiableAt, hcomp.fderiv]
  have hLe : L (e23BasisVec i) = ∑ a : Fin n, R a i • e23BasisVec a := by
    ext a; simp [L, e23BasisVec, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  change (fderiv ℝ f (L x)) (L (e23BasisVec i)) = _
  rw [hLe, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  change R a i * fderiv ℝ f (R.mulVec x) (e23BasisVec a) = _
  rw [← e23_partDeriv_eq_fderiv a hf]

set_option maxHeartbeats 800000 in
private lemma e23_secCurvPlane_comp_orth {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR1 : R * Rᵀ = 1) (hR2 : Rᵀ * R = 1)
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (R.mulVec x))
    (hK_diff : ∀ a b, DifferentiableAt ℝ (fun y => gInv y a b) (R.mulVec x))
    (u v : Fin n → ℝ) :
    let gT : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y => Rᵀ * g (R.mulVec y) * R
    let KT : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y => Rᵀ * gInv (R.mulVec y) * R
    secCurvPlane gT KT u v x = secCurvPlane g gInv (R.mulVec u) (R.mulVec v) (R.mulVec x) := by
  intro gT KT
  have hR_orth : ∀ p q : Fin n, ∑ a : Fin n, R p a * R q a = if p = q then 1 else 0 := fun p q => by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M p q) hR1
  have hRT_orth : ∀ p q : Fin n, ∑ a : Fin n, R a p * R a q = if p = q then 1 else 0 := fun p q => by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M p q) hR2
  have hgT_ent : ∀ y a b, gT y a b = ∑ p, ∑ q, R p a * g (R.mulVec y) p q * R q b := fun y a b => by
    simp only [gT, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hKT_ent : ∀ y a b, KT y a b = ∑ p, ∑ q, R p a * gInv (R.mulVec y) p q * R q b := fun y a b => by
    simp only [KT, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hL_cont : Continuous (fun y : Fin n → ℝ => R.mulVec y) :=
    (Matrix.mulVecLin R).toContinuousLinearMap.continuous
  have hg_ev : ∀ᶠ y in nhds x, ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (R.mulVec y) :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hL_cont.continuousAt.tendsto.eventually ((hg_c2 a b).eventually (by norm_num))).mono
        fun y hy => hy.differentiableAt (by norm_num)
  have hGam_ev : ∀ᶠ y in nhds x, ∀ r a b : Fin n,
      christoffel gT KT r a b y =
        ∑ p, ∑ α, ∑ β, R p r * R α a * R β b * christoffel g gInv p α β (R.mulVec y) := by
    filter_upwards [hg_ev] with y hy r a b
    have hpd_gT : ∀ c d e : Fin n,
        partDeriv c (fun z => gT z d e) y =
          ∑ γ, ∑ α, ∑ β, R γ c * R α d * R β e * partDeriv γ (fun z => g z α β) (R.mulVec y) :=
      fun c d e => by
        rw [show (fun z => gT z d e) = fun z => ∑ p, ∑ q, R p d * g (R.mulVec z) p q * R q e from
          funext fun z => hgT_ent z d e]
        let L := (Matrix.mulVecLin R).toContinuousLinearMap
        have hlin : partDeriv c (fun z => ∑ p, ∑ q, R p d * g (R.mulVec z) p q * R q e) y =
            ∑ p, ∑ q, R p d * R q e * partDeriv c (fun z => g (R.mulVec z) p q) y :=
          (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
            (((e23_line_hasDerivAt_f c (f := fun z => g (R.mulVec z) p q)
              ((hy p q).comp y L.differentiableAt)).const_mul (R p d)).mul_const (R q e)).congr_deriv
              (by ring)).deriv
        rw [hlin]
        simp_rw [e23_partDeriv_comp_mat (hy _ _), Finset.mul_sum]
        calc ∑ p, ∑ q, ∑ γ, R p d * R q e * (R γ c * partDeriv γ (fun z => g z p q) (R.mulVec y))
            = ∑ p, ∑ γ, ∑ q, R γ c * R p d * R q e * partDeriv γ (fun z => g z p q) (R.mulVec y) :=
              Finset.sum_congr rfl fun p _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ =>
                  Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ γ, ∑ p, ∑ q, R γ c * R p d * R q e * partDeriv γ (fun z => g z p q) (R.mulVec y) :=
              Finset.sum_comm
    unfold christoffel
    have hbracket : ∀ l : Fin n,
        partDeriv a (fun z => gT z b l) y + partDeriv b (fun z => gT z a l) y -
          partDeriv l (fun z => gT z a b) y =
        ∑ γ, ∑ α, ∑ β, R α a * R β b * R γ l *
          (partDeriv α (fun z => g z β γ) (R.mulVec y) +
           partDeriv β (fun z => g z α γ) (R.mulVec y) -
           partDeriv γ (fun z => g z α β) (R.mulVec y)) := fun l => by
      rw [hpd_gT a b l, hpd_gT b a l, hpd_gT l a b]
      have h1 : ∑ γ, ∑ α, ∑ β, R γ a * R α b * R β l * partDeriv γ (fun z => g z α β) (R.mulVec y) =
          ∑ γ, ∑ α, ∑ β, R α a * R β b * R γ l * partDeriv α (fun z => g z β γ) (R.mulVec y) := by
        calc _ = ∑ α, ∑ β, ∑ γ, R α a * R β b * R γ l * partDeriv α (fun z => g z β γ) (R.mulVec y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ α, ∑ γ, ∑ β, R α a * R β b * R γ l * partDeriv α (fun z => g z β γ) (R.mulVec y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ γ, ∑ α, ∑ β, R α a * R β b * R γ l * partDeriv α (fun z => g z β γ) (R.mulVec y) :=
              Finset.sum_comm
      have h2 : ∑ γ, ∑ α, ∑ β, R γ b * R α a * R β l * partDeriv γ (fun z => g z α β) (R.mulVec y) =
          ∑ γ, ∑ α, ∑ β, R α a * R β b * R γ l * partDeriv β (fun z => g z α γ) (R.mulVec y) := by
        calc _ = ∑ β, ∑ α, ∑ γ, R α a * R β b * R γ l * partDeriv β (fun z => g z α γ) (R.mulVec y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ α, ∑ β, ∑ γ, R α a * R β b * R γ l * partDeriv β (fun z => g z α γ) (R.mulVec y) :=
              Finset.sum_comm
          _ = ∑ α, ∑ γ, ∑ β, R α a * R β b * R γ l * partDeriv β (fun z => g z α γ) (R.mulVec y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ γ, ∑ α, ∑ β, R α a * R β b * R γ l * partDeriv β (fun z => g z α γ) (R.mulVec y) :=
              Finset.sum_comm
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hbracket, hKT_ent]
    have hsum_l :
        ∑ l, (∑ p, ∑ q, R p r * gInv (R.mulVec y) p q * R q l) *
          (∑ γ, ∑ α, ∑ β, R α a * R β b * R γ l *
            (partDeriv α (fun z => g z β γ) (R.mulVec y) +
             partDeriv β (fun z => g z α γ) (R.mulVec y) -
             partDeriv γ (fun z => g z α β) (R.mulVec y))) =
        ∑ p, ∑ α, ∑ β, R p r * R α a * R β b *
          ∑ q, gInv (R.mulVec y) p q *
            (partDeriv α (fun z => g z β q) (R.mulVec y) +
             partDeriv β (fun z => g z α q) (R.mulVec y) -
             partDeriv q (fun z => g z α β) (R.mulVec y)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc _ = ∑ p, ∑ q, ∑ γ, ∑ α, ∑ β,
              (∑ l, R q l * R γ l) * (R p r * R α a * R β b * gInv (R.mulVec y) p q *
                (partDeriv α (fun z => g z β γ) (R.mulVec y) +
                 partDeriv β (fun z => g z α γ) (R.mulVec y) -
                 partDeriv γ (fun z => g z α β) (R.mulVec y))) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ p, ∑ q, ∑ α, ∑ β, R p r * R α a * R β b * gInv (R.mulVec y) p q *
              (partDeriv α (fun z => g z β q) (R.mulVec y) +
               partDeriv β (fun z => g z α q) (R.mulVec y) -
               partDeriv q (fun z => g z α β) (R.mulVec y)) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            simp_rw [hR_orth q, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun q _ => by ring
    rw [hsum_l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
  have hGam_diff : ∀ p α β, DifferentiableAt ℝ (christoffel g gInv p α β) (R.mulVec x) := by
    intro p α β; unfold christoffel
    refine (DifferentiableAt.fun_sum fun q _ => ?_).const_mul _
    exact (hK_diff p q).mul (((e23_partDeriv_diff α (hg_c2 β q)).add
      (e23_partDeriv_diff β (hg_c2 α q))).sub (e23_partDeriv_diff q (hg_c2 α β)))
  have hR_ent : ∀ i j k l : Fin n,
      riemannDown gT KT i j k l x =
        ∑ α, ∑ β, ∑ γ, ∑ δ, R α i * R β j * R γ k * R δ l * riemannDown g gInv α β γ δ (R.mulVec x) := by
    intro i j k l
    have hGam0 := hGam_ev.self_of_nhds
    have hpd_Gam : ∀ r c a b : Fin n,
        partDeriv c (christoffel gT KT r a b) x =
          ∑ p, ∑ α, ∑ β, ∑ γ, R p r * R α c * R β a * R γ b *
            partDeriv α (christoffel g gInv p β γ) (R.mulVec x) := fun r c a b => by
      change deriv (fun t : ℝ => christoffel gT KT r a b (Function.update x c t)) (x c) = _
      have hev_g := e23_line_eventually c (hGam_ev.mono fun y hy => hy r a b)
      rw [Filter.EventuallyEq.deriv_eq hev_g]
      let L := (Matrix.mulVecLin R).toContinuousLinearMap
      have hlin := (HasDerivAt.fun_sum (u := Finset.univ) fun p (_ : p ∈ Finset.univ) =>
        HasDerivAt.fun_sum (u := Finset.univ) fun β (_ : β ∈ Finset.univ) =>
        HasDerivAt.fun_sum (u := Finset.univ) fun γ (_ : γ ∈ Finset.univ) =>
          (e23_line_hasDerivAt_f c (f := fun z => christoffel g gInv p β γ (R.mulVec z))
            ((hGam_diff p β γ).comp x L.differentiableAt)).const_mul (R p r * R β a * R γ b)).deriv
      rw [hlin]
      simp_rw [e23_partDeriv_comp_mat (hGam_diff _ _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      calc ∑ β, ∑ γ, ∑ α, R p r * R β a * R γ b * (R α c * partDeriv α (christoffel g gInv p β γ) (R.mulVec x))
          = ∑ β, ∑ α, ∑ γ, R p r * R α c * R β a * R γ b * partDeriv α (christoffel g gInv p β γ) (R.mulVec x) :=
            Finset.sum_congr rfl fun β _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun γ _ => by ring
        _ = ∑ α, ∑ β, ∑ γ, R p r * R α c * R β a * R γ b * partDeriv α (christoffel g gInv p β γ) (R.mulVec x) :=
            Finset.sum_comm
    have hRup : ∀ r : Fin n, riemannUp gT KT r i j k x =
        ∑ p, ∑ α, ∑ β, ∑ γ, R p r * R α i * R β j * R γ k * riemannUp g gInv p α β γ (R.mulVec x) := by
      intro r; unfold riemannUp
      rw [hpd_Gam r i j k, hpd_Gam r j i k]
      have hswap : ∑ p, ∑ β, ∑ α, ∑ γ, R p r * R β j * R α i * R γ k *
          partDeriv β (christoffel g gInv p α γ) (R.mulVec x) =
          ∑ p, ∑ α, ∑ β, ∑ γ, R p r * R α i * R β j * R γ k *
            partDeriv β (christoffel g gInv p α γ) (R.mulVec x) :=
        Finset.sum_congr rfl fun p _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
      have hprod : ∀ (i1 i2 : Fin n),
          ∑ s, christoffel gT KT s i2 k x * christoffel gT KT r i1 s x =
          ∑ p, ∑ α, ∑ β, ∑ γ, R p r * R α i1 * R β i2 * R γ k *
            ∑ q, christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x) :=
        fun i1 i2 => by
          calc ∑ s, christoffel gT KT s i2 k x * christoffel gT KT r i1 s x
              = ∑ s, ∑ q, ∑ β, ∑ γ, ∑ p, ∑ α, ∑ σ,
                  (R q s * R β i2 * R γ k * christoffel g gInv q β γ (R.mulVec x)) *
                  (R p r * R α i1 * R σ s * christoffel g gInv p α σ (R.mulVec x)) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [hGam0 s i2 k, hGam0 r i1 s]
                simp_rw [Finset.sum_mul, Finset.mul_sum]
            _ = ∑ q, ∑ β, ∑ γ, ∑ p, ∑ α, ∑ σ,
                  (∑ s, R q s * R σ s) * (R p r * R α i1 * R β i2 * R γ k *
                    (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α σ (R.mulVec x))) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
            _ = ∑ q, ∑ β, ∑ γ, ∑ p, ∑ α, R p r * R α i1 * R β i2 * R γ k *
                  (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x)) := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun β _ =>
                  Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun p _ =>
                  Finset.sum_congr rfl fun α _ => by
                    simp_rw [hR_orth q, ite_mul, one_mul, zero_mul]
                    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            _ = ∑ β, ∑ γ, ∑ p, ∑ α, ∑ q, R p r * R α i1 * R β i2 * R γ k *
                  (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x)) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ p, ∑ β, ∑ γ, ∑ α, ∑ q, R p r * R α i1 * R β i2 * R γ k *
                  (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x)) := by
                calc _ = ∑ β, ∑ p, ∑ γ, ∑ α, ∑ q, R p r * R α i1 * R β i2 * R γ k *
                        (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x)) :=
                      Finset.sum_congr rfl fun β _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
            _ = ∑ p, ∑ α, ∑ β, ∑ γ, ∑ q, R p r * R α i1 * R β i2 * R γ k *
                  (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x)) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                calc _ = ∑ β, ∑ α, ∑ γ, ∑ q, R p r * R α i1 * R β i2 * R γ k *
                        (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x)) :=
                      Finset.sum_congr rfl fun β _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => (Finset.mul_sum _ _ _).symm
      have hsub : ∑ s, (christoffel gT KT s j k x * christoffel gT KT r i s x -
          christoffel gT KT s i k x * christoffel gT KT r j s x) =
          ∑ p, ∑ α, ∑ β, ∑ γ, R p r * R α i * R β j * R γ k *
            ∑ q, (christoffel g gInv q β γ (R.mulVec x) * christoffel g gInv p α q (R.mulVec x) -
              christoffel g gInv q α γ (R.mulVec x) * christoffel g gInv p β q (R.mulVec x)) := by
        rw [Finset.sum_sub_distrib, hprod i j, hprod j i]
        have hswap2 : ∑ p, ∑ β, ∑ α, ∑ γ, R p r * R β j * R α i * R γ k *
            ∑ q, christoffel g gInv q α γ (R.mulVec x) * christoffel g gInv p β q (R.mulVec x) =
            ∑ p, ∑ α, ∑ β, ∑ γ, R p r * R α i * R β j * R γ k *
              ∑ q, christoffel g gInv q α γ (R.mulVec x) * christoffel g gInv p β q (R.mulVec x) :=
          Finset.sum_congr rfl fun p _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
        rw [hswap2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun α _ => by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun β _ => by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun γ _ => by
                rw [Finset.sum_sub_distrib]; ring
      rw [hswap, hsub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun γ _ => by ring
    unfold riemannDown
    simp_rw [hgT_ent x l, hRup]
    calc _ = ∑ δ, ∑ q, ∑ p, ∑ α, ∑ β, ∑ γ,
            (∑ r, R q r * R p r) * (R α i * R β j * R γ k * R δ l *
              (g (R.mulVec x) δ q * riemannUp g gInv p α β γ (R.mulVec x))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ =>
            Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ δ, ∑ q, ∑ α, ∑ β, ∑ γ, R α i * R β j * R γ k * R δ l *
            (g (R.mulVec x) δ q * riemannUp g gInv q α β γ (R.mulVec x)) := by
          refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [hR_orth q, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ δ, ∑ α, ∑ β, ∑ γ, ∑ q, R α i * R β j * R γ k * R δ l *
            (g (R.mulVec x) δ q * riemannUp g gInv q α β γ (R.mulVec x)) := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ q, R α i * R β j * R γ k * R δ l *
            (g (R.mulVec x) δ q * riemannUp g gInv q α β γ (R.mulVec x)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => (Finset.mul_sum _ _ _).symm
  have hdot : ∀ (w : Fin n → ℝ) (f : Fin n → ℝ),
      ∑ i, w i * ∑ α, R α i * f α = ∑ α, R.mulVec w α * f α := fun w f => by
    simp_rw [Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
  have hnum : riemannDownForm gT KT u v v u x =
      riemannDownForm g gInv (R.mulVec u) (R.mulVec v) (R.mulVec v) (R.mulVec u) (R.mulVec x) := by
    unfold riemannDownForm
    simp_rw [hR_ent]
    have hre1 : ∀ i j k l,
        u i * v j * v k * u l * ∑ α, ∑ β, ∑ γ, ∑ δ,
            R α i * R β j * R γ k * R δ l * riemannDown g gInv α β γ δ (R.mulVec x) =
        ∑ α, ∑ β, ∑ γ, ∑ δ,
          (u i * R α i) * (v j * R β j) * (v k * R γ k) * (u l * R δ l) *
            riemannDown g gInv α β γ δ (R.mulVec x) := fun i j k l => by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hre1]
    have hswap8 :
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ α, ∑ β, ∑ γ, ∑ δ,
          (u i * R α i) * (v j * R β j) * (v k * R γ k) * (u l * R δ l) *
            riemannDown g gInv α β γ δ (R.mulVec x) =
        ∑ α, ∑ β, ∑ γ, ∑ δ,
          (∑ i, R α i * u i) * (∑ j, R β j * v j) * (∑ k, R γ k * v k) * (∑ l, R δ l * u l) *
            riemannDown g gInv α β γ δ (R.mulVec x) := by
      let F := fun i j k l α β γ δ =>
        (u i * R α i) * (v j * R β j) * (v k * R γ k) * (u l * R δ l) *
          riemannDown g gInv α β γ δ (R.mulVec x)
      change ∑ i, ∑ j, ∑ k, ∑ l, ∑ α, ∑ β, ∑ γ, ∑ δ, F i j k l α β γ δ = _
      -- Move (α, β, γ, δ) outside (i, j, k, l) using Fintype.sum_equiv on Prod
      have hLHS : ∑ i, ∑ j, ∑ k, ∑ l, ∑ α, ∑ β, ∑ γ, ∑ δ, F i j k l α β γ δ =
          ∑ p : (Fin n × Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n × Fin n),
            F p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
        simp [Fintype.sum_prod_type]
      have hRHS : ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l α β γ δ =
          ∑ p : (Fin n × Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n × Fin n),
            F p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
        rw [Fintype.sum_prod_type_right]
        simp [Fintype.sum_prod_type]
      rw [hLHS, ← hRHS]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
      simp only [F, mul_assoc]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hswap8]
    simp only [Matrix.mulVec, dotProduct]
  have hbil : ∀ w1 w2 : Fin n → ℝ,
      ∑ i, ∑ j, w1 i * w2 j * gT x i j =
        ∑ p, ∑ q, (R.mulVec w1) p * (R.mulVec w2) q * g (R.mulVec x) p q := fun w1 w2 => by
    have hL : ∑ i, ∑ j, w1 i * w2 j * gT x i j =
        ∑ i, ∑ j, ∑ p, ∑ q, w1 i * w2 j * (R p i * g (R.mulVec x) p q * R q j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hgT_ent x i j]; simp_rw [Finset.mul_sum]
    have hR : ∑ p, ∑ q, (R.mulVec w1) p * (R.mulVec w2) q * g (R.mulVec x) p q =
        ∑ p, ∑ q, ∑ i, ∑ j, w1 i * w2 j * (R p i * g (R.mulVec x) p q * R q j) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [Matrix.mulVec, dotProduct, mul_assoc]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hL, hR]
    calc _ = ∑ i, ∑ p, ∑ j, ∑ q, w1 i * w2 j * (R p i * g (R.mulVec x) p q * R q j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ j, ∑ q, w1 i * w2 j * (R p i * g (R.mulVec x) p q * R q j) := Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ q, ∑ j, w1 i * w2 j * (R p i * g (R.mulVec x) p q * R q j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ i, ∑ j, w1 i * w2 j * (R p i * g (R.mulVec x) p q * R q j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  unfold secCurvPlane
  rw [hnum, hbil u u, hbil v v, hbil u v]

private lemma e23_orthRep2_orth {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    orthRep2 Q * (orthRep2 Q)ᵀ = 1 ∧ (orthRep2 Q)ᵀ * orthRep2 Q = 1 := by
  have hmul : ∀ u v : EuclideanSpace ℝ (Fin 3),
      inner ℝ (conjSym2CLM Q u) (conjSym2CLM Q v) = inner ℝ u v := fun u v => by
    rw [← sym2Mat_frobInner, ← sym2Mat_frobInner]
    change frobInnerN (sym2Mat (sym2ToVec (Q * sym2Mat u * Qᵀ)))
      (sym2Mat (sym2ToVec (Q * sym2Mat v * Qᵀ))) = _
    have hsym_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, Mᵀ = M → sym2Mat (sym2ToVec M) = M := fun M hM => by
      have h10 : M 1 0 = M 0 1 := by
        simpa [Matrix.transpose_apply] using (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) hM).symm
      have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, sym2ToVec, h10, hs2]
    have hQu : (Q * sym2Mat u * Qᵀ)ᵀ = Q * sym2Mat u * Qᵀ := by
      simp [Matrix.transpose_mul, sym2Mat_transpose, Matrix.mul_assoc]
    have hQv : (Q * sym2Mat v * Qᵀ)ᵀ = Q * sym2Mat v * Qᵀ := by
      simp [Matrix.transpose_mul, sym2Mat_transpose, Matrix.mul_assoc]
    rw [hsym_inv _ hQu, hsym_inv _ hQv]
    unfold frobInnerN
    calc Matrix.trace ((Q * sym2Mat u * Qᵀ)ᵀ * (Q * sym2Mat v * Qᵀ))
        = Matrix.trace (Q * ((sym2Mat u)ᵀ * ((Qᵀ * Q) * sym2Mat v)) * Qᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.trace ((sym2Mat u)ᵀ * sym2Mat v * (Qᵀ * Q)) := by
            rw [hQ2, Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.trace ((sym2Mat u)ᵀ * sym2Mat v) := by rw [hQ2, Matrix.mul_one]
  have hvec : ∀ u : EuclideanSpace ℝ (Fin 3),
      conjSym2CLM Q u = WithLp.toLp 2 ((orthRep2 Q).mulVec u) := fun u => by
    have hu : u = ∑ s : Fin 3, u s • stdE s := by
      ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
    ext r; conv_lhs => rw [hu, Fin.sum_univ_three]
    simp only [map_add, map_smul, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
      inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hR2 : (orthRep2 Q)ᵀ * orthRep2 Q = 1 := by
    ext r s
    have h := hmul (stdE s) (stdE r)
    rw [hvec, hvec] at h
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, PiLp.inner_apply,
      RCLike.inner_apply, stdE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, eq_comm] using h
  have hR1 : orthRep2 Q * (orthRep2 Q)ᵀ = 1 := Matrix.mul_eq_one_comm.mp hR2
  exact ⟨hR1, hR2⟩

/-- **Global `Sym(2)` Dichotomy (`O(2)`-Equivariant)**:
For ALL `c > 0` and ALL `z ∈ Sym(2)`, the unbalanced `L = 2` arcsinh metric has everywhere
non-negative sectional curvature at `z` **if and only if** `sym2Mat z` is a scalar matrix `λ I₂`! -/
theorem arcsinhG_nonneg_curv_iff_scalar_sym2 {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    (∀ u v : Fin 3 → ℝ, 0 ≤ secCurvPlane g K u v z.ofLp) ↔
      ∃ lam : ℝ, sym2Mat z = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro g K
  rcases real_symm_spectral (sym2Mat_transpose z) with ⟨Q, μ, hQ1, hQ2, hspec⟩
  let Qt := Qᵀ
  have hQt1 : Qt * Qtᵀ = 1 := by simpa [Qt] using hQ2
  have hQt2 : Qtᵀ * Qt = 1 := by simpa [Qt] using hQ1
  let R := orthRep2 Qt
  rcases e23_orthRep2_orth hQt1 hQt2 with ⟨hR1, hR2⟩
  have hRvec : ∀ u : EuclideanSpace ℝ (Fin 3),
      conjSym2CLM Qt u = WithLp.toLp 2 (R.mulVec u.ofLp) := fun u => by
    have hu : u = ∑ s : Fin 3, u s • stdE s := by
      ext i; fin_cases i <;> simp [stdE, Fin.sum_univ_three]
    ext r; conv_lhs => rw [hu, Fin.sum_univ_three]
    simp only [map_add, map_smul, R, orthRep2, Matrix.mulVec, dotProduct, Matrix.of_apply,
      inner_stdE_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hRz : R.mulVec z.ofLp = ![μ 0, μ 1, 0] := by
    have hc0 : conjSym2CLM Qt z = WithLp.toLp 2 ![μ 0, μ 1, 0] := by
      change sym2ToVec (Qᵀ * sym2Mat z * (Qᵀ)ᵀ) = _
      rw [Matrix.transpose_transpose, hspec]
      have hdiag : Qᵀ * (Q * Matrix.diagonal μ * Qᵀ) * Q = Matrix.diagonal μ := by
        calc Qᵀ * (Q * Matrix.diagonal μ * Qᵀ) * Q
            = (Qᵀ * Q) * Matrix.diagonal μ * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal μ := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
      rw [hdiag]; ext i; fin_cases i <;> simp [sym2ToVec, Matrix.diagonal]
    have := congrArg WithLp.ofLp ((hRvec z).symm.trans hc0)
    exact this
  rcases e23_diagK_c2_and_d1_d2 hc (μ 0) (μ 1) with ⟨hg_c2, hK_c2, _, _, _, _⟩
  rw [← hRz] at hg_c2 hK_c2
  have hgT_eq : (fun y : Fin 3 → ℝ => Rᵀ * g (R.mulVec y) * R) = g := funext fun y => by
    have h := arcsinhG_conj_orth hc hQt1 hQt2 (WithLp.toLp 2 y)
    rw [hRvec] at h
    have h' : arcsinhG c (WithLp.toLp 2 (R.mulVec y)) = R * arcsinhG c (WithLp.toLp 2 y) * Rᵀ := h
    calc Rᵀ * arcsinhG c (WithLp.toLp 2 (R.mulVec y)) * R
        = (Rᵀ * R) * arcsinhG c (WithLp.toLp 2 y) * (Rᵀ * R) := by rw [h']; simp only [Matrix.mul_assoc]
      _ = g y := by rw [hR2, Matrix.one_mul, Matrix.mul_one]
  have hKT_eq : (fun y : Fin 3 → ℝ => Rᵀ * K (R.mulVec y) * R) = K := funext fun y => by
    have h := arcsinhK_conj_orth hc hQt1 hQt2 (WithLp.toLp 2 y)
    rw [hRvec] at h
    have h' : arcsinhK c (WithLp.toLp 2 (R.mulVec y)) = R * arcsinhK c (WithLp.toLp 2 y) * Rᵀ := h
    calc Rᵀ * arcsinhK c (WithLp.toLp 2 (R.mulVec y)) * R
        = (Rᵀ * R) * arcsinhK c (WithLp.toLp 2 y) * (Rᵀ * R) := by rw [h']; simp only [Matrix.mul_assoc]
      _ = K y := by rw [hR2, Matrix.one_mul, Matrix.mul_one]
  have hsec_eq : ∀ u v : Fin 3 → ℝ,
      secCurvPlane g K u v z.ofLp = secCurvPlane g K (R.mulVec u) (R.mulVec v) ![μ 0, μ 1, 0] :=
    fun u v => by
      have h := e23_secCurvPlane_comp_orth hR1 hR2 hg_c2
        (fun a b => (hK_c2 a b).differentiableAt (by norm_num)) u v
      dsimp only at h
      rw [hgT_eq, hKT_eq, hRz] at h
      exact h
  have hscalar_iff : (μ 0 = μ 1) ↔ ∃ lam : ℝ, sym2Mat z = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    constructor
    · intro hμ; refine ⟨μ 0, ?_⟩
      rw [hspec]
      have hd : Matrix.diagonal μ = μ 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hμ]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
    · rintro ⟨lam, hlam⟩
      have hd : Matrix.diagonal μ = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc Matrix.diagonal μ = (Qᵀ * Q) * Matrix.diagonal μ * (Qᵀ * Q) := by
              rw [hQ2, Matrix.one_mul, Matrix.mul_one]
          _ = Qᵀ * sym2Mat z * Q := by rw [hspec]; simp only [Matrix.mul_assoc]
          _ = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
              rw [hlam, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2]
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hd
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hd
      simp [Matrix.diagonal] at h0 h1; linarith
  rw [← hscalar_iff, ← (arcsinhG_det_identity_and_neg_curv_iff_diag hc (μ 0) (μ 1)).2.2.2.2]
  constructor
  · intro hall u' v'
    have h := hall (Rᵀ.mulVec u') (Rᵀ.mulVec v')
    rw [hsec_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hR1, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact h
  · intro hall u v; rw [hsec_eq]; exact hall _ _

/-! ### 6. Rank-1 Boundary Singularity, 3-Regime Rich Limit (`c → 0⁺`) & Lazy Limit (`c → ∞`) -/

/-- **Rank-1 Boundary Singularity, 3-Regime Rich-Limit (`c → 0⁺`) Trichotomy & Lazy Limit (`c → ∞`)**:
1. **Rank-1 boundary `b = 0`**: `K₀₂ = c/s_a² → 0`, `K₁₂ = 2/(s_a+c)`, `det = -2c(s_a-c)/(s_a²(s_a+c)²)`,
   and exact finite limit **`R_scal(a, 0) → 2/|a|`** (`a ≠ 0`).
2. **Same-sign / SPD quadrant `a·b > 0`** (`c → 0⁺`): `R_scal → +3/(|a|+|b|)` (Takatsu/BW), `det → 0`.
3. **Indefinite quadrant `a·b < 0`** (`c → 0⁺`): `R_scal → -1/(|a|+|b|)` (anti-Wasserstein, `-1/3` ratio!), `det → 0`.
4. **Lazy limit `c → ∞`**: `c⁴ · det → -(a-b)²` and `c · R_scal → 4`. -/
private noncomputable def e23K02 (a b c : ℝ) : ℝ :=
  ((c ^ 2 + arcsinhScale c a * arcsinhScale c b) * (arcsinhScale c a + arcsinhScale c b) +
    4 * arcsinhScale c a * b * (2 * a - b)) /
  (arcsinhScale c a ^ 2 * (arcsinhScale c a + arcsinhScale c b) ^ 2)

private noncomputable def e23K12 (a b c : ℝ) : ℝ :=
  ((c ^ 2 + arcsinhScale c a * arcsinhScale c b) * (arcsinhScale c a + arcsinhScale c b) +
    4 * arcsinhScale c b * a * (2 * b - a)) /
  (arcsinhScale c b ^ 2 * (arcsinhScale c a + arcsinhScale c b) ^ 2)

private noncomputable def e23Koff (a b c : ℝ) : ℝ :=
  -2 * (c ^ 2 + arcsinhScale c a * arcsinhScale c b + 2 * a * b) /
  (Real.sqrt (arcsinhScale c a * arcsinhScale c b) * (arcsinhScale c a + arcsinhScale c b) ^ 2)

private noncomputable def e23DetC (a b c : ℝ) : ℝ :=
  -8 * c ^ 2 * (a - b) ^ 2 * (c ^ 2 + arcsinhScale c a * arcsinhScale c b - 4 * a * b) /
  (arcsinhScale c a ^ 2 * arcsinhScale c b ^ 2 * (arcsinhScale c a + arcsinhScale c b) ^ 4)

theorem arcsinhG_rank1_and_rich_lazy_limits (a b : ℝ) :
    let K02 := e23K02 a b
    let K12 := e23K12 a b
    let Koff := e23Koff a b
    let detC := e23DetC a b
    let Rscal : ℝ → ℝ := fun c => 2 * (K02 c + K12 c)
    -- (1) Rank-1 boundary b = 0 (finite scalar curvature limit 2/|a|!)
    (∀ c : ℝ, 0 < c → b = 0 →
      K02 c = c / arcsinhScale c a ^ 2 ∧
      K12 c = 2 / (arcsinhScale c a + c) ∧
      detC c = -2 * c * (arcsinhScale c a - c) / (arcsinhScale c a ^ 2 * (arcsinhScale c a + c) ^ 2)) ∧
    (a ≠ 0 → b = 0 →
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / |a|)) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / |a|))) ∧
    -- (2) Same-sign / SPD rich limit c → 0⁺
    (0 < a * b →
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 * |b| / (2 * (|a| + |b|) ^ 2))) ∧
      Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 * |a| / (2 * (|a| + |b|) ^ 2))) ∧
      Filter.Tendsto Koff (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(3 * Real.sqrt (a * b)) / (2 * (|a| + |b|) ^ 2))) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / (|a| + |b|))) ∧
      Filter.Tendsto detC (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    -- (3) Indefinite rich limit c → 0⁺
    (a * b < 0 →
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(|b| / (2 * (|a| + |b|) ^ 2)))) ∧
      Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(|a| / (2 * (|a| + |b|) ^ 2)))) ∧
      Filter.Tendsto Koff (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.sqrt (-(a * b)) / (2 * (|a| + |b|) ^ 2)))) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (|a| + |b|)))) ∧
      Filter.Tendsto detC (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    -- (4) Lazy limit c → ∞
    (Filter.Tendsto (fun c => c ^ 4 * detC c) Filter.atTop (nhds (-((a - b) ^ 2))) ∧
     Filter.Tendsto (fun c => c * Rscal c) Filter.atTop (nhds 4)) := by
  intro K02 K12 Koff detC Rscal
  have hsc_lim : ∀ u : ℝ,
      Filter.Tendsto (fun c : ℝ => arcsinhScale c u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * |u|)) :=
    fun u => by
      have hc0 : Continuous (fun c : ℝ => Real.sqrt (4 * u ^ 2 + c ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
      have h := (hc0.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hv : Real.sqrt (4 * u ^ 2 + (0 : ℝ) ^ 2) = 2 * |u| := by
        rw [show 4 * u ^ 2 + (0 : ℝ) ^ 2 = (2 * |u|) ^ 2 by nlinarith [sq_abs u],
          Real.sqrt_sq (by positivity)]
      exact hv ▸ h
  have hsc_div : ∀ u : ℝ,
      Filter.Tendsto (fun c : ℝ => arcsinhScale c u / c) Filter.atTop (nhds 1) := fun u => by
    have heq : (fun c : ℝ => arcsinhScale c u / c) =ᶠ[Filter.atTop]
        fun c => Real.sqrt (4 * u ^ 2 / c ^ 2 + 1) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
      unfold arcsinhScale
      rw [show 4 * u ^ 2 / c ^ 2 + 1 = (4 * u ^ 2 + c ^ 2) / c ^ 2 by field_simp [ne_of_gt hc]]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hc)]
    have h0 : Filter.Tendsto (fun c : ℝ => 4 * u ^ 2 / c ^ 2 + 1) Filter.atTop (nhds 1) := by
      have hden : Filter.Tendsto (fun c : ℝ => c ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa using ((tendsto_const_nhds (x := 4 * u ^ 2)).div_atTop hden).add tendsto_const_nhds
    exact Filter.Tendsto.congr' heq.symm (by simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0))
  have hc_zero : Filter.Tendsto (fun c : ℝ => c) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hS_lim : Filter.Tendsto (fun c : ℝ => arcsinhScale c a + arcsinhScale c b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (|a| + |b|))) := by
    simpa [mul_add] using (hsc_lim a).add (hsc_lim b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Exact rank-1 formulas
    intro c hc hb; subst hb
    have hsb : arcsinhScale c 0 = c := by
      unfold arcsinhScale; rw [show 4 * (0 : ℝ) ^ 2 + c ^ 2 = c ^ 2 by ring, Real.sqrt_sq (le_of_lt hc)]
    have hsa_pos : 0 < arcsinhScale c a := arcsinhScale_pos hc a
    have hsa_ne : arcsinhScale c a ≠ 0 := ne_of_gt hsa_pos
    have hsa_sq : arcsinhScale c a ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
    have hSp_ne : arcsinhScale c a + c ≠ 0 := ne_of_gt (add_pos hsa_pos hc)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [K02, e23K02]; rw [hsb]; field_simp [hsa_ne, hSp_ne]; ring
    · dsimp only [K12, e23K12]; rw [hsb]; field_simp [ne_of_gt hc, hSp_ne]; nlinarith [hsa_sq]
    · dsimp only [detC, e23DetC]; rw [hsb]; field_simp [ne_of_gt hc, hsa_ne, hSp_ne]; nlinarith [hsa_sq]
  · -- (1b) Rank-1 c → 0⁺ finite limit (K₀₂ → 0, K₁₂ → 1/|a|, R_scal → 2/|a|)
    intro ha hb; subst hb
    have hsb : ∀ᶠ c : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < c := self_mem_nhdsWithin
    have hK02_eq : K02 =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun c => c / arcsinhScale c a ^ 2 := by
      filter_upwards [hsb] with c hc
      have hsb0 : arcsinhScale c 0 = c := by
        unfold arcsinhScale; rw [show 4 * (0 : ℝ) ^ 2 + c ^ 2 = c ^ 2 by ring, Real.sqrt_sq (le_of_lt hc)]
      have hsa_ne := ne_of_gt (arcsinhScale_pos hc a)
      have hSp_ne := ne_of_gt (add_pos (arcsinhScale_pos hc a) hc)
      dsimp only [K02, e23K02]; rw [hsb0]; field_simp [hsa_ne, hSp_ne]; ring
    have hK12_eq : K12 =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun c => 2 / (arcsinhScale c a + c) := by
      filter_upwards [hsb] with c hc
      have hsb0 : arcsinhScale c 0 = c := by
        unfold arcsinhScale; rw [show 4 * (0 : ℝ) ^ 2 + c ^ 2 = c ^ 2 by ring, Real.sqrt_sq (le_of_lt hc)]
      have hSp_ne := ne_of_gt (add_pos (arcsinhScale_pos hc a) hc)
      have hsa_sq := arcsinhScale_sq c a
      dsimp only [K12, e23K12]; rw [hsb0]; field_simp [ne_of_gt hc, hSp_ne]; nlinarith [hsa_sq]
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hK02_t : Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Filter.Tendsto.congr' hK02_eq.symm
        (by simpa using hc_zero.div ((hsc_lim a).pow 2) (by positivity))
    have hK12_t : Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / |a|)) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).div ((hsc_lim a).add hc_zero) (by positivity)
      have hv : 2 / (2 * |a| + 0) = 1 / |a| := by field_simp [ne_of_gt ha_pos]; ring
      exact Filter.Tendsto.congr' hK12_eq.symm (hv ▸ h)
    have hR_t : Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / |a|)) := by
      have hv : 2 * (0 + 1 / |a|) = 2 / |a| := by ring
      exact hv ▸ (hK02_t.add hK12_t).const_mul 2
    exact ⟨hK02_t, hK12_t, hR_t⟩
  · -- (2) Same-sign a * b > 0
    intro hab
    have ha_ne : a ≠ 0 := fun h => by subst h; simp at hab
    have hb_ne : b ≠ 0 := fun h => by subst h; simp at hab
    have ha_abs : 0 < |a| := abs_pos.mpr ha_ne
    have hb_abs : 0 < |b| := abs_pos.mpr hb_ne
    have hab_eq : |a| * |b| = a * b := by rw [← abs_mul, abs_of_pos hab]
    have hK02_l : Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0))
        (nhds (3 * |b| / (2 * (|a| + |b|) ^ 2))) := by
      have hnum : Filter.Tendsto (fun c => (c ^ 2 + arcsinhScale c a * arcsinhScale c b) *
          (arcsinhScale c a + arcsinhScale c b) + 4 * arcsinhScale c a * b * (2 * a - b))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |a|) * b * (2 * a - b))) :=
        (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).mul hS_lim).add
          ((((hsc_lim a).const_mul 4).mul_const b).mul_const (2 * a - b))
      have hden := ((hsc_lim a).pow 2).mul (hS_lim.pow 2)
      have h := hnum.div hden (by positivity)
      have hv : (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |a|) * b * (2 * a - b)) /
          ((2 * |a|) ^ 2 * (2 * (|a| + |b|)) ^ 2) = 3 * |b| / (2 * (|a| + |b|) ^ 2) := by
        have hba : b * (2 * a - b) = 2 * |a| * |b| - |b| ^ 2 := by nlinarith [hab_eq, sq_abs b]
        have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
        calc _ = (8 * |a| * |b| * (|a| + |b|) + 8 * |a| * (2 * |a| * |b| - |b| ^ 2)) /
              (16 * |a| ^ 2 * (|a| + |b|) ^ 2) := by rw [mul_assoc (4 * (2 * |a|)), hba]; ring
          _ = 3 * |b| / (2 * (|a| + |b|) ^ 2) := by field_simp [ne_of_gt ha_abs, hsum_ne]; ring
      exact hv ▸ h
    have hK12_l : Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0))
        (nhds (3 * |a| / (2 * (|a| + |b|) ^ 2))) := by
      have hnum : Filter.Tendsto (fun c => (c ^ 2 + arcsinhScale c a * arcsinhScale c b) *
          (arcsinhScale c a + arcsinhScale c b) + 4 * arcsinhScale c b * a * (2 * b - a))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |b|) * a * (2 * b - a))) :=
        (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).mul hS_lim).add
          ((((hsc_lim b).const_mul 4).mul_const a).mul_const (2 * b - a))
      have hden := ((hsc_lim b).pow 2).mul (hS_lim.pow 2)
      have h := hnum.div hden (by positivity)
      have hv : (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |b|) * a * (2 * b - a)) /
          ((2 * |b|) ^ 2 * (2 * (|a| + |b|)) ^ 2) = 3 * |a| / (2 * (|a| + |b|) ^ 2) := by
        have hab' : a * (2 * b - a) = 2 * |a| * |b| - |a| ^ 2 := by nlinarith [hab_eq, sq_abs a]
        have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
        calc _ = (8 * |a| * |b| * (|a| + |b|) + 8 * |b| * (2 * |a| * |b| - |a| ^ 2)) /
              (16 * |b| ^ 2 * (|a| + |b|) ^ 2) := by rw [mul_assoc (4 * (2 * |b|)), hab']; ring
          _ = 3 * |a| / (2 * (|a| + |b|) ^ 2) := by field_simp [ne_of_gt hb_abs, hsum_ne]; ring
      exact hv ▸ h
    have hKoff_l : Filter.Tendsto Koff (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(3 * Real.sqrt (a * b)) / (2 * (|a| + |b|) ^ 2))) := by
      have hnum : Filter.Tendsto (fun c => -2 * (c ^ 2 + arcsinhScale c a * arcsinhScale c b + 2 * a * b))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * ((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|) + 2 * a * b))) :=
        (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).add_const (2 * a * b)).const_mul (-2)
      have hden := (Real.continuous_sqrt.continuousAt.tendsto.comp ((hsc_lim a).mul (hsc_lim b))).mul
        (hS_lim.pow 2)
      have h := hnum.div hden (by positivity)
      have hsq_lim : Real.sqrt (2 * |a| * (2 * |b|)) = 2 * Real.sqrt (a * b) := by
        rw [show 2 * |a| * (2 * |b|) = 2 ^ 2 * (a * b) by nlinarith [hab_eq],
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
      have hv : (-2 * ((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|) + 2 * a * b)) /
          (Real.sqrt (2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) ^ 2) =
          -(3 * Real.sqrt (a * b)) / (2 * (|a| + |b|) ^ 2) := by
        rw [hsq_lim, show 2 * |a| * (2 * |b|) = 4 * (|a| * |b|) by ring, hab_eq]
        have hsr_ne : Real.sqrt (a * b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hab)
        field_simp [hsr_ne, hsum_ne]; rw [Real.sq_sqrt (le_of_lt hab)]; ring
      exact hv ▸ h
    have hR_l : Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / (|a| + |b|))) := by
      have h := (hK02_l.add hK12_l).const_mul 2
      have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
      have hv : 2 * (3 * |b| / (2 * (|a| + |b|) ^ 2) + 3 * |a| / (2 * (|a| + |b|) ^ 2)) =
          3 / (|a| + |b|) := by field_simp [hsum_ne]; ring
      exact hv ▸ h
    have hdet_l : Filter.Tendsto detC (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hnum : Filter.Tendsto (fun c => -8 * c ^ 2 * (a - b) ^ 2 *
          (c ^ 2 + arcsinhScale c a * arcsinhScale c b - 4 * a * b))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((((hc_zero.pow 2).const_mul (-8)).mul_const ((a - b) ^ 2)).mul
          (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).sub_const (4 * a * b)))
      have hden := (((hsc_lim a).pow 2).mul ((hsc_lim b).pow 2)).mul (hS_lim.pow 4)
      have hd := hnum.div hden (ne_of_gt (by positivity))
      simpa only [detC, e23DetC, zero_div] using hd
    exact ⟨hK02_l, hK12_l, hKoff_l, hR_l, hdet_l⟩
  · -- (3) Indefinite a * b < 0
    intro hab
    have ha_ne : a ≠ 0 := fun h => by subst h; simp at hab
    have hb_ne : b ≠ 0 := fun h => by subst h; simp at hab
    have ha_abs : 0 < |a| := abs_pos.mpr ha_ne
    have hb_abs : 0 < |b| := abs_pos.mpr hb_ne
    have hab_eq : |a| * |b| = -(a * b) := by rw [← abs_mul, abs_of_neg hab]
    have hK02_l : Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(|b| / (2 * (|a| + |b|) ^ 2)))) := by
      have hnum : Filter.Tendsto (fun c => (c ^ 2 + arcsinhScale c a * arcsinhScale c b) *
          (arcsinhScale c a + arcsinhScale c b) + 4 * arcsinhScale c a * b * (2 * a - b))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |a|) * b * (2 * a - b))) :=
        (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).mul hS_lim).add
          ((((hsc_lim a).const_mul 4).mul_const b).mul_const (2 * a - b))
      have hden := ((hsc_lim a).pow 2).mul (hS_lim.pow 2)
      have h := hnum.div hden (by positivity)
      have hv : (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |a|) * b * (2 * a - b)) /
          ((2 * |a|) ^ 2 * (2 * (|a| + |b|)) ^ 2) = -(|b| / (2 * (|a| + |b|) ^ 2)) := by
        have hba : b * (2 * a - b) = -(2 * |a| * |b|) - |b| ^ 2 := by nlinarith [hab_eq, sq_abs b]
        have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
        calc _ = (8 * |a| * |b| * (|a| + |b|) + 8 * |a| * (-(2 * |a| * |b|) - |b| ^ 2)) /
              (16 * |a| ^ 2 * (|a| + |b|) ^ 2) := by rw [mul_assoc (4 * (2 * |a|)), hba]; ring
          _ = -(|b| / (2 * (|a| + |b|) ^ 2)) := by field_simp [ne_of_gt ha_abs, hsum_ne]; ring
      exact hv ▸ h
    have hK12_l : Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(|a| / (2 * (|a| + |b|) ^ 2)))) := by
      have hnum : Filter.Tendsto (fun c => (c ^ 2 + arcsinhScale c a * arcsinhScale c b) *
          (arcsinhScale c a + arcsinhScale c b) + 4 * arcsinhScale c b * a * (2 * b - a))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |b|) * a * (2 * b - a))) :=
        (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).mul hS_lim).add
          ((((hsc_lim b).const_mul 4).mul_const a).mul_const (2 * b - a))
      have hden := ((hsc_lim b).pow 2).mul (hS_lim.pow 2)
      have h := hnum.div hden (by positivity)
      have hv : (((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) + 4 * (2 * |b|) * a * (2 * b - a)) /
          ((2 * |b|) ^ 2 * (2 * (|a| + |b|)) ^ 2) = -(|a| / (2 * (|a| + |b|) ^ 2)) := by
        have hab' : a * (2 * b - a) = -(2 * |a| * |b|) - |a| ^ 2 := by nlinarith [hab_eq, sq_abs a]
        have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
        calc _ = (8 * |a| * |b| * (|a| + |b|) + 8 * |b| * (-(2 * |a| * |b|) - |a| ^ 2)) /
              (16 * |b| ^ 2 * (|a| + |b|) ^ 2) := by rw [mul_assoc (4 * (2 * |b|)), hab']; ring
          _ = -(|a| / (2 * (|a| + |b|) ^ 2)) := by field_simp [ne_of_gt hb_abs, hsum_ne]; ring
      exact hv ▸ h
    have hKoff_l : Filter.Tendsto Koff (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(Real.sqrt (-(a * b)) / (2 * (|a| + |b|) ^ 2)))) := by
      have hnum : Filter.Tendsto (fun c => -2 * (c ^ 2 + arcsinhScale c a * arcsinhScale c b + 2 * a * b))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * ((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|) + 2 * a * b))) :=
        (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).add_const (2 * a * b)).const_mul (-2)
      have hden := (Real.continuous_sqrt.continuousAt.tendsto.comp ((hsc_lim a).mul (hsc_lim b))).mul
        (hS_lim.pow 2)
      have h := hnum.div hden (by positivity)
      have hsq_lim : Real.sqrt (2 * |a| * (2 * |b|)) = 2 * Real.sqrt (-(a * b)) := by
        rw [show 2 * |a| * (2 * |b|) = 2 ^ 2 * (-(a * b)) by nlinarith [hab_eq],
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
      have hv : (-2 * ((0 : ℝ) ^ 2 + 2 * |a| * (2 * |b|) + 2 * a * b)) /
          (Real.sqrt (2 * |a| * (2 * |b|)) * (2 * (|a| + |b|)) ^ 2) =
          -(Real.sqrt (-(a * b)) / (2 * (|a| + |b|) ^ 2)) := by
        rw [hsq_lim, show 2 * |a| * (2 * |b|) = 4 * (|a| * |b|) by ring, hab_eq]
        have hsr_ne : Real.sqrt (-(a * b)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
        field_simp [hsr_ne, hsum_ne]; rw [Real.sq_sqrt (by linarith)]; ring
      exact hv ▸ h
    have hR_l : Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (|a| + |b|)))) := by
      have h := (hK02_l.add hK12_l).const_mul 2
      have hsum_ne : |a| + |b| ≠ 0 := ne_of_gt (add_pos ha_abs hb_abs)
      have hv : 2 * (-(|b| / (2 * (|a| + |b|) ^ 2)) + -(|a| / (2 * (|a| + |b|) ^ 2))) =
          -(1 / (|a| + |b|)) := by field_simp [hsum_ne]; ring
      exact hv ▸ h
    have hdet_l : Filter.Tendsto detC (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hnum : Filter.Tendsto (fun c => -8 * c ^ 2 * (a - b) ^ 2 *
          (c ^ 2 + arcsinhScale c a * arcsinhScale c b - 4 * a * b))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((((hc_zero.pow 2).const_mul (-8)).mul_const ((a - b) ^ 2)).mul
          (((hc_zero.pow 2).add ((hsc_lim a).mul (hsc_lim b))).sub_const (4 * a * b)))
      have hden := (((hsc_lim a).pow 2).mul ((hsc_lim b).pow 2)).mul (hS_lim.pow 4)
      have hd := hnum.div hden (ne_of_gt (by positivity))
      simpa only [detC, e23DetC, zero_div] using hd
    exact ⟨hK02_l, hK12_l, hKoff_l, hR_l, hdet_l⟩
  · -- (4) Lazy limit c → ∞
    have hinv_c : Filter.Tendsto (fun c : ℝ => c⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    have hinv_c2 : Filter.Tendsto (fun c : ℝ => c⁻¹ ^ 2) Filter.atTop (nhds 0) := by
      simpa using hinv_c.pow 2
    have hsa' := hsc_div a
    have hsb' := hsc_div b
    have hS' : Filter.Tendsto (fun c : ℝ => arcsinhScale c a / c + arcsinhScale c b / c)
        Filter.atTop (nhds 2) := by rw [show (2 : ℝ) = 1 + 1 by norm_num]; exact hsa'.add hsb'
    constructor
    · have heq : (fun c => c ^ 4 * detC c) =ᶠ[Filter.atTop]
          fun c => -8 * (a - b) ^ 2 * (1 + (arcsinhScale c a / c) * (arcsinhScale c b / c) - 4 * a * b * c⁻¹ ^ 2) /
            ((arcsinhScale c a / c) ^ 2 * (arcsinhScale c b / c) ^ 2 *
              (arcsinhScale c a / c + arcsinhScale c b / c) ^ 4) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
        have hcn : c ≠ 0 := ne_of_gt hc
        have hsa_ne := ne_of_gt (arcsinhScale_pos hc a)
        have hsb_ne := ne_of_gt (arcsinhScale_pos hc b)
        have hS_ne := ne_of_gt (add_pos (arcsinhScale_pos hc a) (arcsinhScale_pos hc b))
        dsimp only [detC, e23DetC]; field_simp [hcn, hsa_ne, hsb_ne, hS_ne]
      have h := ((((tendsto_const_nhds (x := (1 : ℝ))).add (hsa'.mul hsb')).sub (hinv_c2.const_mul (4 * a * b))).const_mul
        (-8 * (a - b) ^ 2)).div (((hsa'.pow 2).mul (hsb'.pow 2)).mul (hS'.pow 4)) (by norm_num)
      have hv : -8 * (a - b) ^ 2 * (1 + 1 * 1 - 4 * a * b * 0) / (1 ^ 2 * 1 ^ 2 * 2 ^ 4) =
          -((a - b) ^ 2) := by ring
      exact Filter.Tendsto.congr' heq.symm (hv ▸ h)
    · have hK_lim : ∀ (u v : ℝ),
          Filter.Tendsto (fun c : ℝ =>
            ((1 + (arcsinhScale c u / c) * (arcsinhScale c v / c)) *
              (arcsinhScale c u / c + arcsinhScale c v / c) +
             4 * (arcsinhScale c u / c) * v * (2 * u - v) * c⁻¹ ^ 2) /
            ((arcsinhScale c u / c) ^ 2 * (arcsinhScale c u / c + arcsinhScale c v / c) ^ 2))
            Filter.atTop (nhds 1) := fun u v => by
        have hSu := hsc_div u; have hSv := hsc_div v
        have hSum : Filter.Tendsto (fun c : ℝ => arcsinhScale c u / c + arcsinhScale c v / c)
            Filter.atTop (nhds 2) := by rw [show (2 : ℝ) = 1 + 1 by norm_num]; exact hSu.add hSv
        have h := ((((tendsto_const_nhds (x := (1 : ℝ))).add (hSu.mul hSv)).mul hSum).add
          (((hSu.const_mul 4).mul_const (v * (2 * u - v))).mul hinv_c2)).div
          ((hSu.pow 2).mul (hSum.pow 2)) (by norm_num)
        have hv : ((1 + 1 * 1) * 2 + 4 * 1 * (v * (2 * u - v)) * 0) / (1 ^ 2 * 2 ^ 2) = 1 := by norm_num
        exact (h.mono_right (by rw [hv])).congr fun c => by ring
      have heq : (fun c => c * Rscal c) =ᶠ[Filter.atTop] fun c =>
          2 * (((1 + (arcsinhScale c a / c) * (arcsinhScale c b / c)) *
                (arcsinhScale c a / c + arcsinhScale c b / c) +
               4 * (arcsinhScale c a / c) * b * (2 * a - b) * c⁻¹ ^ 2) /
              ((arcsinhScale c a / c) ^ 2 * (arcsinhScale c a / c + arcsinhScale c b / c) ^ 2) +
              ((1 + (arcsinhScale c b / c) * (arcsinhScale c a / c)) *
                (arcsinhScale c b / c + arcsinhScale c a / c) +
               4 * (arcsinhScale c b / c) * a * (2 * b - a) * c⁻¹ ^ 2) /
              ((arcsinhScale c b / c) ^ 2 * (arcsinhScale c b / c + arcsinhScale c a / c) ^ 2)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
        have hcn : c ≠ 0 := ne_of_gt hc
        have hsa_ne := ne_of_gt (arcsinhScale_pos hc a)
        have hsb_ne := ne_of_gt (arcsinhScale_pos hc b)
        have hS_ne := ne_of_gt (add_pos (arcsinhScale_pos hc a) (arcsinhScale_pos hc b))
        have hS_ne' : arcsinhScale c b + arcsinhScale c a ≠ 0 := by rwa [add_comm]
        dsimp only [Rscal, K02, K12, e23K02, e23K12]; field_simp [hcn, hsa_ne, hsb_ne, hS_ne, hS_ne']; ring
      have h := ((hK_lim a b).add (hK_lim b a)).const_mul 2
      have hv : (2 : ℝ) * (1 + 1) = 4 := by norm_num
      exact Filter.Tendsto.congr' heq.symm (hv ▸ h)

/-! ### 7. Exact Concrete Witnesses -/

/-- Exact concrete witnesses for E23:
1. **Strictly `SPD(2)` negative curvature** at `(c = 1, a = 2, b = 1)`: `0 < 2`, `0 < 1`, `det < 0`,
   and there exists an explicit tangent 2-plane `span(w, E₂)` with `secCurvPlane < 0`!
2. **Exact rational rank-1 witness** at `(c = 3, a = 2, b = 0)`:
   `K₀₂ = 3/25`, `K₁₂ = 1/4`, `R_scal = 37/50`, `det = -3/400`. -/
theorem arcsinhG_e23_witnesses :
    (let g := fun y : Fin 3 → ℝ => arcsinhG 1 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 1 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![2, 1, 0]
     (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
     ∃ w : Fin 3 → ℝ, secCurvPlane g K w ![0, 0, 1] x < 0) ∧
    (let g := fun y : Fin 3 → ℝ => arcsinhG 3 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 3 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![2, 0, 0]
     let sa := arcsinhScale 3 2
     let sb := arcsinhScale 3 0
     let S := sa + sb
     let Koff := -2 * ((3 : ℝ) ^ 2 + sa * sb + 2 * 2 * 0) / (Real.sqrt (sa * sb) * S ^ 2)
     secCurvCoord g K 0 2 x = (3 / 25 : ℝ) ∧
     secCurvCoord g K 1 2 x = (1 / 4 : ℝ) ∧
     2 * (secCurvCoord g K 0 1 x + secCurvCoord g K 0 2 x + secCurvCoord g K 1 2 x) = (37 / 50 : ℝ) ∧
     secCurvCoord g K 0 2 x * secCurvCoord g K 1 2 x - Koff ^ 2 = -(3 / 400 : ℝ)) := by
  constructor
  · exact ⟨by norm_num, by norm_num,
      ((arcsinhG_det_identity_and_neg_curv_iff_diag (c := 1) (by norm_num) 2 1).2.2.2.1 (by norm_num)).2⟩
  · rcases arcsinhG_general_diag_curvature (c := 3) (by norm_num) 2 0 with ⟨_, hK01, hK02, hK12, _, _⟩
    have hdet := (arcsinhG_det_identity_and_neg_curv_iff_diag (c := 3) (by norm_num) 2 0).1
    have hsa : arcsinhScale 3 2 = 5 := by
      unfold arcsinhScale; rw [show (4 : ℝ) * 2 ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsb : arcsinhScale 3 0 = 3 := by
      unfold arcsinhScale; rw [show (4 : ℝ) * 0 ^ 2 + 3 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h02 : secCurvCoord (fun y => arcsinhG 3 (WithLp.toLp 2 y))
        (fun y => arcsinhK 3 (WithLp.toLp 2 y)) 0 2 ![2, 0, 0] = (3 / 25 : ℝ) := by
      rw [hK02, hsa, hsb]; norm_num
    have h12 : secCurvCoord (fun y => arcsinhG 3 (WithLp.toLp 2 y))
        (fun y => arcsinhK 3 (WithLp.toLp 2 y)) 1 2 ![2, 0, 0] = (1 / 4 : ℝ) := by
      rw [hK12, hsa, hsb]; norm_num
    refine ⟨h02, h12, ?_, ?_⟩
    · rw [hK01, h02, h12]; norm_num
    · rw [hdet, hsa, hsb]; norm_num

end TheoryLab.NNSubRiemannian
