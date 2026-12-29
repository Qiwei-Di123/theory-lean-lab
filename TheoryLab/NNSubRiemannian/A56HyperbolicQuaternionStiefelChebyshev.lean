import Mathlib
import TheoryLab.NNSubRiemannian.A55SheafCayleyQRTensorAndFrames

/-!
# A56 (`A-20` | NEW Level-2 Frontier: Hyperbolic / Poincaré Ball & Gromov `2 log 2`-Hyperbolicity, Converse Cayley `O(n) \ {-1} → so(n)` [Closing `A55` Gap!] + Rodrigues & Quaternion `S³ → SO(3)` Double Cover, Stiefel & Grassmannian Manifold Geometry, and Chebyshev Monic Minimax + Christoffel–Darboux Orthogonal Polynomials)

Opens brand-new Level-2 frontier **`A-20`** (**248th Lean file**!), uniting four deeply grounded
geometric and polynomial-approximation primitives for modern machine learning:

1. **Hyperbolic Geometry (`ℍ^d`), Poincaré Ball Isometry (`𝔹^d`), Ptolemy & Gromov Hyperbolicity
   (`hyperbolic_lorentz_poincare_and_gromov`)**:
   - Minkowski form `lorentzInner`, upper-sheet hyperboloid `ℍ^d`, reversed Cauchy–Schwarz
     (`lorentzInner u v ≤ -1`, equality `↔ u = v`), explicit Minkowski reflection boost `R_w`
     sending any `w ∈ ℍ^d` to `e₀`, and full metric axioms (incl. triangle inequality) for `hypDist`.
   - Exact stereographic isometry `ℍ^d ↔ 𝔹^d` recovering the Poincaré ball distance
     `arcosh(1 + 2 ‖x - y‖² / ((1 - ‖x‖²)(1 - ‖y‖²)))`.
   - Exact hyperbolic Ptolemy inequality on `ℍ^d` via Euclidean inversion in `𝔹^d`.
   - **Gromov `2 log 2`-hyperbolicity of `ℍ^d` for ALL `d : ℕ`** via the 4-pair `S^d` lift of the
     Beltrami–Klein semimetric `√(1 - k(u)·k(v))`, contrasted with `0`-hyperbolicity of arbitrary
     weighted star trees and impossibility of `δ`-hyperbolicity for Euclidean `ℝ²` for ALL `δ ≥ 0`!

2. **Converse Cayley `O(n) \ {-1} → so(n)` (Closing `A55` Gap!), Rodrigues' `SO(3)` & Quaternion
   `S³ → SO(3)` Double Cover (`converse_cayley_rodrigues_and_quaternion_so3`)**:
   - Reuses `A55.cayley` directly: for any `Q ∈ O(n)` with `IsUnit (1 + Q)`, `A := A55.cayley Q`
     satisfies `Aᵀ = -A`, `IsUnit (1 + A)`, `A55.cayley A = Q`, and `Q.det = 1`, establishing the
     exact bijection `so(n) ↔ {Q ∈ O(n) | IsUnit (1 + Q)}`.
   - Exact Lie-algebra isomorphism `(ℝ³, ×) ≃ (so(3), [·, ·])` via `hat3`.
   - Rodrigues' rotation formula on `SO(3)` (action, `Rᵀ R = 1`, `det R = 1`, 1-parameter group
     law, fixed axis, exact trace-angle identity `tr R = 1 + 2 cos θ`).
   - Unit quaternion `S³ → SO(3)` double cover (multiplicative homomorphism, `SO(3)` image,
     exact kernel `{±1}`, and exact Rodrigues surjectivity bridge `cos(θ/2) + sin(θ/2) u`).

3. **Stiefel & Grassmannian Manifold Geometry (`stiefel_and_grassmannian_geometry`)**:
   - Stiefel manifold `St(n, p)`: tangent space `T_U St`, canonical Frobenius orthogonal
     projection `P_U(G) = G - U sym(Uᵀ G)` (idempotence, self-adjointness, orthogonality to
     normal space, Pythagorean drop, exact Riemannian gradient identity).
   - Rectangular **Stiefel Polar / Procrustes optimality** for ALL `n, p` (unique when `S` SPD).
   - Grassmannian `Gr(n, p)`: exact `O(p)` gauge equivalence `U Uᵀ = V Vᵀ ↔ ∃ R ∈ O(p), V = U R`,
     projection-Frobenius (chordal) metric `d_Gr² = ½ ‖U Uᵀ - V Vᵀ‖_F² = p - ‖Uᵀ V‖_F² ∈ [0, p]`
     with full triangle inequality, and cross-pillar **`A56 × C01`** vertical-horizontal splitting
     `T_U St = V_U ⊕ H_U`.

4. **Chebyshev Monic Minimax Theorem, Exterior Growth & Christoffel–Darboux Orthogonal Polynomials
   (`chebyshev_minimax_and_christoffel_darboux`)**:
   - `chebT n (cos θ) = cos (n θ)`, `chebT n (cosh t) = cosh (n t)`, degree `n`, leading coeff
     `2^{n-1}`, and equioscillation `T_n(cos(kπ/n)) = (-1)^k`.
   - Full **Chebyshev monic minimax theorem & strict uniqueness** for ALL `n ≥ 1`
     (`∃ x ∈ [-1, 1], 2^{1-n} ≤ |p(x)|`, equality only for `2^{1-n} T_n`).
   - **Exterior growth extremality**: `deg p ≤ n, |p| ≤ 1` on `[-1, 1]` ⇒ `|p(y)| ≤ |T_n(y)|`
     for ALL `|y| ≥ 1` (sharp Krylov/CG optimality foundation).
   - Exact **Christoffel–Darboux** telescoping & confluent `HasDerivAt` identities (zero common
     roots, all real roots of `p_{n+1}` simple!), plus discrete **Chebyshev–Gauss orthogonality**
     at nodes `cos((2k+1)π/(2N))` for ALL `N ≥ 1` and `i, j < N`!
-/

namespace TheoryLab.NNSubRiemannian.A56

open scoped Matrix

/-! ### Section 1: Hyperbolic Geometry (`ℍ^d`), Poincaré Ball (`𝔹^d`), Ptolemy & Gromov -/

/-- Self-contained `arcosh(x) = log(x + √(x² - 1))`. -/
noncomputable def arcoshR (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

private lemma arcoshR_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ arcoshR x := by
  unfold arcoshR
  exact Real.log_nonneg (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)])

private lemma arcoshR_one : arcoshR 1 = 0 := by
  simp [arcoshR]

private lemma arcoshR_arg_pos {x : ℝ} (hx : 1 ≤ x) : 0 < x + Real.sqrt (x ^ 2 - 1) := by
  linarith [Real.sqrt_nonneg (x ^ 2 - 1)]

private lemma arcoshR_arg_inv {x : ℝ} (hx : 1 ≤ x) :
    (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
  have hsq : (Real.sqrt (x ^ 2 - 1)) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    nlinarith [hsq]
  exact inv_eq_of_mul_eq_one_right hprod

private lemma cosh_arcoshR {x : ℝ} (hx : 1 ≤ x) : Real.cosh (arcoshR x) = x := by
  rw [Real.cosh_eq, arcoshR, Real.exp_log (arcoshR_arg_pos hx), Real.exp_neg,
      Real.exp_log (arcoshR_arg_pos hx), arcoshR_arg_inv hx]
  ring

private lemma sinh_arcoshR {x : ℝ} (hx : 1 ≤ x) :
    Real.sinh (arcoshR x) = Real.sqrt (x ^ 2 - 1) := by
  rw [Real.sinh_eq, arcoshR, Real.exp_log (arcoshR_arg_pos hx), Real.exp_neg,
      Real.exp_log (arcoshR_arg_pos hx), arcoshR_arg_inv hx]
  ring

private lemma arcoshR_cosh {t : ℝ} (ht : 0 ≤ t) : arcoshR (Real.cosh t) = t := by
  have hge : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hsinh_nn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
  have hsq : (Real.cosh t) ^ 2 - 1 = (Real.sinh t) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [arcoshR, hsq, Real.sqrt_sq hsinh_nn, Real.cosh_add_sinh, Real.log_exp]

private lemma arcoshR_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    arcoshR x ≤ arcoshR y := by
  unfold arcoshR
  apply Real.log_le_log (arcoshR_arg_pos hx)
  have hsq : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
  linarith [Real.sqrt_le_sqrt hsq]

private lemma arcoshR_eq_zero_iff {x : ℝ} (hx : 1 ≤ x) : arcoshR x = 0 ↔ x = 1 := by
  constructor
  · intro h
    have hc := cosh_arcoshR hx
    rw [h, Real.cosh_zero] at hc
    exact hc.symm
  · rintro rfl; exact arcoshR_one

/-- Minkowski bilinear form on `ℝ^{d+1}` with signature `(-, +, …, +)`. -/
def lorentzInner {d : ℕ} (u v : Fin (d + 1) → ℝ) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin d, u i.succ * v i.succ

/-- Upper sheet of the `d`-dimensional hyperboloid model `ℍ^d`. -/
def IsHyperboloid {d : ℕ} (u : Fin (d + 1) → ℝ) : Prop :=
  lorentzInner u u = -1 ∧ 0 < u 0

/-- Hyperboloid geodesic distance `d_ℍ(u, v) = arcosh(-⟪u, v⟫_L)`. -/
noncomputable def hypDist {d : ℕ} (u v : Fin (d + 1) → ℝ) : ℝ :=
  arcoshR (-lorentzInner u v)

/-- Stereographic projection `ℍ^d → 𝔹^d` onto the Poincaré ball. -/
noncomputable def lorentzToPoincare {d : ℕ} (u : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i => u i.succ / (1 + u 0)

/-- Inverse stereographic projection `𝔹^d → ℍ^d`. -/
noncomputable def poincareToLorentz {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons ((1 + ∑ i : Fin d, x i ^ 2) / (1 - ∑ i : Fin d, x i ^ 2))
    (fun i => 2 * x i / (1 - ∑ i : Fin d, x i ^ 2))

/-- Poincaré ball hyperbolic distance formula. -/
noncomputable def poincareDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  arcoshR (1 + 2 * (∑ i : Fin d, (x i - y i) ^ 2) /
    ((1 - ∑ i : Fin d, x i ^ 2) * (1 - ∑ i : Fin d, y i ^ 2)))

/-- Gromov 4-point `δ`-hyperbolicity condition. -/
def IsGromovHyperbolic {α : Type*} (dist : α → α → ℝ) (δ : ℝ) : Prop :=
  ∀ x y z w : α,
    dist x z + dist y w ≤ max (dist x y + dist z w) (dist x w + dist y z) + 2 * δ

/-- Euclidean distance on `ℝ²`. -/
noncomputable def eucDist2 (p q : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)

/-- Weighted star-tree metric centered at `0` with nonnegative leaf lengths `w`. -/
def starDist {k : ℕ} (w : Fin k → ℝ) (a b : Option (Fin k)) : ℝ :=
  match a, b with
  | none, none => 0
  | none, some j => w j
  | some i, none => w i
  | some i, some j => if i = j then 0 else w i + w j

private lemma lorentzInner_comm {d : ℕ} (u v : Fin (d + 1) → ℝ) :
    lorentzInner u v = lorentzInner v u := by
  unfold lorentzInner
  rw [mul_comm (u 0) (v 0)]
  congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma lorentzInner_sub_left {d : ℕ} (u v w : Fin (d + 1) → ℝ) :
    lorentzInner (u - v) w = lorentzInner u w - lorentzInner v w := by
  unfold lorentzInner
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma lorentzInner_smul_left {d : ℕ} (c : ℝ) (u v : Fin (d + 1) → ℝ) :
    lorentzInner (c • u) v = c * lorentzInner u v := by
  unfold lorentzInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma lorentz_rev_cs {d : ℕ} {u v : Fin (d + 1) → ℝ}
    (hu : IsHyperboloid u) (hv : IsHyperboloid v) :
    lorentzInner u v ≤ -1 ∧ (lorentzInner u v = -1 ↔ u = v) ∧ 1 ≤ u 0 := by
  set Su := ∑ i : Fin d, u i.succ ^ 2
  set Sv := ∑ i : Fin d, v i.succ ^ 2
  set Suv := ∑ i : Fin d, u i.succ * v i.succ
  have hu0_sq : u 0 ^ 2 = 1 + Su := by
    have := hu.1; unfold lorentzInner at this
    have : ∑ i : Fin d, u i.succ * u i.succ = Su := Finset.sum_congr rfl fun _ _ => (sq _).symm
    linarith
  have hv0_sq : v 0 ^ 2 = 1 + Sv := by
    have := hv.1; unfold lorentzInner at this
    have : ∑ i : Fin d, v i.succ * v i.succ = Sv := Finset.sum_congr rfl fun _ _ => (sq _).symm
    linarith
  have hSu_nn : 0 ≤ Su := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu0_ge1 : 1 ≤ u 0 := by nlinarith [hu.2, hu0_sq, hSu_nn]
  have hcs : Suv ^ 2 ≤ Su * Sv := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hdiff : ∑ i : Fin d, (u i.succ - v i.succ) ^ 2 = Su - 2 * Suv + Sv := by
    calc ∑ i : Fin d, (u i.succ - v i.succ) ^ 2
        = ∑ i : Fin d, (u i.succ ^ 2 - 2 * (u i.succ * v i.succ) + v i.succ ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = Su - 2 * Suv + Sv := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hdiff_nn : 0 ≤ ∑ i : Fin d, (u i.succ - v i.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmain : (1 + Suv) ^ 2 ≤ (u 0 * v 0) ^ 2 := by nlinarith [hu0_sq, hv0_sq, hcs, hdiff, hdiff_nn]
  have huv_pos : 0 < u 0 * v 0 := mul_pos hu.2 hv.2
  have h1 : 1 + Suv ≤ u 0 * v 0 := by nlinarith [hmain, huv_pos]
  have hle : lorentzInner u v ≤ -1 := by unfold lorentzInner; linarith
  refine ⟨hle, ⟨?_, ?_⟩, hu0_ge1⟩
  · intro heq
    have hEq2 : 1 + Suv = u 0 * v 0 := by unfold lorentzInner at heq; linarith
    have hdiff0 : ∑ i : Fin d, (u i.succ - v i.succ) ^ 2 = 0 := by
      nlinarith [hu0_sq, hv0_sq, hcs, hdiff, hEq2, hdiff_nn]
    have hsucc : ∀ i : Fin d, u i.succ = v i.succ := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j.succ - v j.succ))).mp
        hdiff0 i (Finset.mem_univ i)
      nlinarith
    have hSu_eq : Su = Sv := Finset.sum_congr rfl fun i _ => by rw [hsucc i]
    have h0 : u 0 = v 0 := by nlinarith [hu0_sq, hv0_sq, hSu_eq, hu.2, hv.2]
    funext k
    refine Fin.cases h0 hsucc k
  · rintro rfl; exact hu.1

/-- Explicit Minkowski reflection sending `w ∈ ℍ^d` to `e₀ = (1, 0, …, 0)`. -/
private noncomputable def lorentzBoost {d : ℕ} (w : Fin (d + 1) → ℝ) (u : Fin (d + 1) → ℝ) :
    Fin (d + 1) → ℝ :=
  let e0 : Fin (d + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  if w 0 = 1 then u
  else
    let r := w - e0
    u - ((2 * lorentzInner u r) / lorentzInner r r) • r

private lemma lorentzBoost_spec {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : IsHyperboloid w) :
    (∀ u v, lorentzInner (lorentzBoost w u) (lorentzBoost w v) = lorentzInner u v) ∧
    lorentzBoost w w = Fin.cons 1 (fun _ => 0) ∧
    (∀ u, IsHyperboloid u → IsHyperboloid (lorentzBoost w u)) := by
  let e0 : Fin (d + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have he0_self : lorentzInner e0 e0 = -1 := by simp [lorentzInner, e0]
  have he0_w : lorentzInner w e0 = -w 0 := by simp [lorentzInner, e0]
  have hge1 : 1 ≤ w 0 := (lorentz_rev_cs hw hw).2.2
  have hisom : ∀ u v, lorentzInner (lorentzBoost w u) (lorentzBoost w v) = lorentzInner u v := by
    intro u v
    by_cases h1 : w 0 = 1
    · simp [lorentzBoost, h1]
    · have hbu : lorentzBoost w u = u - ((2 * lorentzInner u (w - e0)) / lorentzInner (w - e0) (w - e0)) • (w - e0) := by
        unfold lorentzBoost; rw [if_neg h1]
      have hbv : lorentzBoost w v = v - ((2 * lorentzInner v (w - e0)) / lorentzInner (w - e0) (w - e0)) • (w - e0) := by
        unfold lorentzBoost; rw [if_neg h1]
      rw [hbu, hbv]
      set r := w - e0
      have hrr : lorentzInner r r = 2 * (w 0 - 1) := by
        rw [lorentzInner_sub_left, lorentzInner_comm w r, lorentzInner_comm e0 r,
            lorentzInner_sub_left, lorentzInner_sub_left, hw.1, he0_self, he0_w,
            lorentzInner_comm e0 w, he0_w]
        ring
      have hrr_ne : lorentzInner r r ≠ 0 := by
        rw [hrr]; linarith [lt_of_le_of_ne hge1 (Ne.symm h1)]
      set cu := 2 * lorentzInner u r / lorentzInner r r
      set cv := 2 * lorentzInner v r / lorentzInner r r
      rw [lorentzInner_sub_left, lorentzInner_smul_left,
          lorentzInner_comm u (v - cv • r), lorentzInner_comm r (v - cv • r),
          lorentzInner_sub_left, lorentzInner_sub_left,
          lorentzInner_smul_left, lorentzInner_smul_left,
          lorentzInner_comm r u, lorentzInner_comm v r, lorentzInner_comm v u]
      dsimp only [cu, cv]; field_simp [hrr_ne]; rw [lorentzInner_comm r v]; ring
  have hbw : lorentzBoost w w = e0 := by
    unfold lorentzBoost
    by_cases h1 : w 0 = 1
    · simp only [h1, ↓reduceIte]
      have hSw : ∑ i : Fin d, w i.succ ^ 2 = 0 := by
        have := hw.1; unfold lorentzInner at this
        have hsum : ∑ i : Fin d, w i.succ * w i.succ = ∑ i : Fin d, w i.succ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => (sq _).symm
        nlinarith [h1, hsum]
      funext k
      refine Fin.cases (by simp [e0, h1]) (fun i => ?_) k
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j.succ))).mp
        hSw i (Finset.mem_univ i)
      simp only [e0, Fin.cons_succ]; nlinarith
    · simp only [h1, ↓reduceIte]
      set r := w - e0
      have hrr : lorentzInner r r = 2 * (w 0 - 1) := by
        rw [lorentzInner_sub_left, lorentzInner_comm w r, lorentzInner_comm e0 r,
            lorentzInner_sub_left, lorentzInner_sub_left, hw.1, he0_self, he0_w,
            lorentzInner_comm e0 w, he0_w]
        ring
      have hwr : lorentzInner w r = w 0 - 1 := by
        rw [lorentzInner_comm, lorentzInner_sub_left, hw.1, lorentzInner_comm e0 w, he0_w]; ring
      have hne : w 0 - 1 ≠ 0 := sub_ne_zero.mpr h1
      have hc : 2 * lorentzInner w r / lorentzInner r r = 1 := by
        rw [hwr, hrr]; field_simp [hne]
      rw [hc, one_smul]; dsimp only [r]; abel
  refine ⟨hisom, hbw, fun u hu => ?_⟩
  refine ⟨by rw [hisom u u, hu.1], ?_⟩
  have hinner : lorentzInner (lorentzBoost w u) e0 = lorentzInner u w := by
    rw [← hbw, hisom u w]
  have h0eq : (lorentzBoost w u) 0 = -lorentzInner u w := by
    have : lorentzInner (lorentzBoost w u) e0 = -(lorentzBoost w u) 0 := by
      simp [lorentzInner, e0]
    linarith
  linarith [(lorentz_rev_cs hu hw).1]

set_option maxHeartbeats 800000 in
/-- 4-pair `S^d` lift proving `√(1 - a · c) ≤ √(1 - a · b) + √(1 - b · c)` on the closed unit ball. -/
private lemma klein_sqrt_triangle {d : ℕ} (a b c : Fin d → ℝ)
    (ha : ∑ i : Fin d, a i ^ 2 ≤ 1) (hb : ∑ i : Fin d, b i ^ 2 ≤ 1)
    (hc : ∑ i : Fin d, c i ^ 2 ≤ 1) :
    Real.sqrt (1 - ∑ i : Fin d, a i * c i) ≤
      Real.sqrt (1 - ∑ i : Fin d, a i * b i) + Real.sqrt (1 - ∑ i : Fin d, b i * c i) := by
  let s : (Fin d → ℝ) → ℝ := fun x => Real.sqrt (1 - ∑ i : Fin d, x i ^ 2)
  let dSq : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ → ℝ :=
    fun x sx y sy => (∑ i : Fin d, (x i - y i) ^ 2) + (sx - sy) ^ 2
  have hdSq_eq : ∀ x sx y sy, (∑ i : Fin d, x i ^ 2) + sx ^ 2 = 1 →
      (∑ i : Fin d, y i ^ 2) + sy ^ 2 = 1 →
      dSq x sx y sy = 2 - 2 * (∑ i : Fin d, x i * y i) - 2 * sx * sy := by
    intro x sx y sy hx hy; unfold dSq
    have hexp : ∑ i : Fin d, (x i - y i) ^ 2 =
        (∑ i : Fin d, x i ^ 2) - 2 * (∑ i : Fin d, x i * y i) + (∑ i : Fin d, y i ^ 2) := by
      calc ∑ i : Fin d, (x i - y i) ^ 2
          = ∑ i : Fin d, (x i ^ 2 - 2 * (x i * y i) + y i ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp]; linarith
  have hsa : (∑ i : Fin d, a i ^ 2) + (s a) ^ 2 = 1 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - ∑ i, a i ^ 2 by linarith); dsimp [s]; linarith
  have hsb : (∑ i : Fin d, b i ^ 2) + (s b) ^ 2 = 1 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - ∑ i, b i ^ 2 by linarith); dsimp [s]; linarith
  have hsc : (∑ i : Fin d, c i ^ 2) + (s c) ^ 2 = 1 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - ∑ i, c i ^ 2 by linarith); dsimp [s]; linarith
  have htri : ∀ x sx y sy z sz,
      Real.sqrt (dSq x sx z sz) ≤ Real.sqrt (dSq x sx y sy) + Real.sqrt (dSq y sy z sz) := by
    intro x sx y sy z sz
    have hnn : ∀ p sp q sq, 0 ≤ dSq p sp q sq := fun p sp q sq =>
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin d => x i - y i) (fun i : Fin d => y i - z i)
    set A := ∑ i : Fin d, (x i - y i) ^ 2
    set B := ∑ i : Fin d, (y i - z i) ^ 2
    set C := ∑ i : Fin d, (x i - y i) * (y i - z i)
    have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs' : (C + (sx - sy) * (sy - sz)) ^ 2 ≤ dSq x sx y sy * dSq y sy z sz := by
      dsimp only [dSq]
      have hcross : 2 * C * ((sx - sy) * (sy - sz)) ≤ A * (sy - sz) ^ 2 + B * (sx - sy) ^ 2 := by
        have hsq_diff : 0 ≤ (A * (sy - sz) ^ 2 - B * (sx - sy) ^ 2) ^ 2 +
            4 * (A * B - C ^ 2) * (sy - sz) ^ 2 * (sx - sy) ^ 2 := by
          have hAB : 0 ≤ A * B - C ^ 2 := by linarith [hcs]
          positivity
        have hsum_nn : 0 ≤ A * (sy - sz) ^ 2 + B * (sx - sy) ^ 2 := by positivity
        nlinarith [hsq_diff, hsum_nn]
      nlinarith [hcs, hcross]
    have hdot : dSq x sx z sz = dSq x sx y sy + dSq y sy z sz + 2 * (C + (sx - sy) * (sy - sz)) := by
      unfold dSq
      have : ∑ i : Fin d, (x i - z i) ^ 2 = A + B + 2 * C := by
        calc ∑ i : Fin d, (x i - z i) ^ 2
            = ∑ i : Fin d, ((x i - y i) ^ 2 + (y i - z i) ^ 2 + 2 * ((x i - y i) * (y i - z i))) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = A + B + 2 * C := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      linarith
    have hprod_nn : 0 ≤ dSq x sx y sy * dSq y sy z sz := mul_nonneg (hnn ..) (hnn ..)
    have hsqrt_sq := Real.sq_sqrt hprod_nn
    have hle_prod : C + (sx - sy) * (sy - sz) ≤ Real.sqrt (dSq x sx y sy) * Real.sqrt (dSq y sy z sz) := by
      rw [← Real.sqrt_mul (hnn ..)]
      nlinarith [hcs', hsqrt_sq, Real.sqrt_nonneg (dSq x sx y sy * dSq y sy z sz)]
    have hsq_le : dSq x sx z sz ≤ (Real.sqrt (dSq x sx y sy) + Real.sqrt (dSq y sy z sz)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (hnn ..), Real.sq_sqrt (hnn ..)]; linarith [hdot, hle_prod]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  have t0 := htri a (s a) b (s b) c (s c)
  have t1 := htri a (s a) b (-s b) c (-s c)
  have t2 := htri a (-s a) b (-s b) c (s c)
  have t3 := htri a (-s a) b (s b) c (-s c)
  let P : Fin 4 → ℝ :=
    ![Real.sqrt (dSq a (s a) b (s b)), Real.sqrt (dSq a (s a) b (-s b)),
      Real.sqrt (dSq a (-s a) b (-s b)), Real.sqrt (dSq a (-s a) b (s b))]
  let Q : Fin 4 → ℝ :=
    ![Real.sqrt (dSq b (s b) c (s c)), Real.sqrt (dSq b (-s b) c (-s c)),
      Real.sqrt (dSq b (-s b) c (s c)), Real.sqrt (dSq b (s b) c (-s c))]
  have hnn : ∀ p sp q sq, 0 ≤ dSq p sp q sq := fun p sp q sq =>
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hP2 : ∑ k : Fin 4, P k ^ 2 = 8 * (1 - ∑ i, a i * b i) := by
    simp only [Fin.sum_univ_four, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sq_sqrt (hnn a (s a) b (s b)), Real.sq_sqrt (hnn a (s a) b (-s b)),
        Real.sq_sqrt (hnn a (-s a) b (-s b)), Real.sq_sqrt (hnn a (-s a) b (s b))]
    have hsa' : (∑ i : Fin d, a i ^ 2) + (-s a) ^ 2 = 1 := by rw [neg_sq]; exact hsa
    have hsb' : (∑ i : Fin d, b i ^ 2) + (-s b) ^ 2 = 1 := by rw [neg_sq]; exact hsb
    rw [hdSq_eq _ _ _ _ hsa hsb, hdSq_eq _ _ _ _ hsa hsb',
        hdSq_eq _ _ _ _ hsa' hsb', hdSq_eq _ _ _ _ hsa' hsb]; ring
  have hQ2 : ∑ k : Fin 4, Q k ^ 2 = 8 * (1 - ∑ i, b i * c i) := by
    have hsb' : (∑ i : Fin d, b i ^ 2) + (-s b) ^ 2 = 1 := by rw [neg_sq]; exact hsb
    have hsc' : (∑ i : Fin d, c i ^ 2) + (-s c) ^ 2 = 1 := by rw [neg_sq]; exact hsc
    simp only [Fin.sum_univ_four, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sq_sqrt (hnn b (s b) c (s c)), Real.sq_sqrt (hnn b (-s b) c (-s c)),
        Real.sq_sqrt (hnn b (-s b) c (s c)), Real.sq_sqrt (hnn b (s b) c (-s c))]
    rw [hdSq_eq _ _ _ _ hsb hsc, hdSq_eq _ _ _ _ hsb' hsc',
        hdSq_eq _ _ _ _ hsb' hsc, hdSq_eq _ _ _ _ hsb hsc']; ring
  have hU2 : dSq a (s a) c (s c) + dSq a (s a) c (-s c) +
      dSq a (-s a) c (s c) + dSq a (-s a) c (-s c) = 8 * (1 - ∑ i, a i * c i) := by
    have hsa' : (∑ i : Fin d, a i ^ 2) + (-s a) ^ 2 = 1 := by rw [neg_sq]; exact hsa
    have hsc' : (∑ i : Fin d, c i ^ 2) + (-s c) ^ 2 = 1 := by rw [neg_sq]; exact hsc
    rw [hdSq_eq _ _ _ _ hsa hsc, hdSq_eq _ _ _ _ hsa hsc',
        hdSq_eq _ _ _ _ hsa' hsc, hdSq_eq _ _ _ _ hsa' hsc']
    ring
  have hPQ_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P Q
  have h1_ac : 0 ≤ 1 - ∑ i, a i * c i := by
    have := Real.sq_sqrt (show 0 ≤ dSq a (s a) c (s c) from hnn ..); nlinarith [hU2, hnn a (s a) c (s c),
      hnn a (s a) c (-s c), hnn a (-s a) c (s c), hnn a (-s a) c (-s c)]
  have h1_ab : 0 ≤ 1 - ∑ i, a i * b i := by nlinarith [hP2, Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (P k))]
  have h1_bc : 0 ≤ 1 - ∑ i, b i * c i := by nlinarith [hQ2, Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (Q k))]
  have hsum_le : ∑ k : Fin 4, (P k + Q k) ^ 2 ≤
      (Real.sqrt (∑ k : Fin 4, P k ^ 2) + Real.sqrt (∑ k : Fin 4, Q k ^ 2)) ^ 2 := by
    have hPnn : 0 ≤ ∑ k : Fin 4, P k ^ 2 := by linarith [hP2, h1_ab]
    have hQnn : 0 ≤ ∑ k : Fin 4, Q k ^ 2 := by linarith [hQ2, h1_bc]
    have hexp : ∑ k : Fin 4, (P k + Q k) ^ 2 =
        (∑ k : Fin 4, P k ^ 2) + (∑ k : Fin 4, Q k ^ 2) + 2 * ∑ k : Fin 4, P k * Q k := by
      calc ∑ k : Fin 4, (P k + Q k) ^ 2
          = ∑ k : Fin 4, (P k ^ 2 + Q k ^ 2 + 2 * (P k * Q k)) := Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hprod_le : ∑ k : Fin 4, P k * Q k ≤
        Real.sqrt (∑ k : Fin 4, P k ^ 2) * Real.sqrt (∑ k : Fin 4, Q k ^ 2) := by
      rw [← Real.sqrt_mul hPnn]
      nlinarith [hPQ_cs, Real.sq_sqrt (mul_nonneg hPnn hQnn),
        Real.sqrt_nonneg ((∑ k, P k ^ 2) * (∑ k, Q k ^ 2))]
    rw [add_sq, Real.sq_sqrt hPnn, Real.sq_sqrt hQnn]; linarith [hexp, hprod_le]
  have hu_le : 8 * (1 - ∑ i, a i * c i) ≤ ∑ k : Fin 4, (P k + Q k) ^ 2 := by
    rw [← hU2]; simp only [Fin.sum_univ_four, P, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have sq_of_le : ∀ {x y : ℝ}, 0 ≤ x → Real.sqrt x ≤ y → x ≤ y ^ 2 := fun hx h => by
      have := mul_le_mul h h (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) h)
      rwa [← sq, ← sq, Real.sq_sqrt hx] at this
    have s0 := sq_of_le (hnn a (s a) c (s c)) t0
    have s1 := sq_of_le (hnn a (s a) c (-s c)) t1
    have s2 := sq_of_le (hnn a (-s a) c (s c)) t2
    have s3 := sq_of_le (hnn a (-s a) c (-s c)) t3
    linarith [s0, s1, s2, s3]
  have h8 : 8 * (1 - ∑ i, a i * c i) ≤
      (Real.sqrt (8 * (1 - ∑ i, a i * b i)) + Real.sqrt (8 * (1 - ∑ i, b i * c i))) ^ 2 := by
    rw [← hP2, ← hQ2]; linarith [hu_le, hsum_le]
  have hsqrt8 := Real.sqrt_le_iff.mpr ⟨by positivity, h8⟩
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_add] at hsqrt8
  exact le_of_mul_le_mul_left hsqrt8 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8))

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (`A56` / `A-20`): Hyperbolic Geometry (`ℍ^d`), Poincaré Ball Isometry (`𝔹^d`),
Hyperbolic Ptolemy Inequality, and Gromov `2 log 2`-Hyperbolicity vs. Star Trees & `ℝ²`**. -/
theorem hyperbolic_lorentz_poincare_and_gromov :
    -- (1) Metric axioms (incl. reversed CS & full triangle inequality) on ℍ^d for ALL d : ℕ
    (∀ {d : ℕ} (u v w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid w →
      lorentzInner u v ≤ -1 ∧
      0 ≤ hypDist u v ∧ (hypDist u v = 0 ↔ u = v) ∧
      hypDist u v = hypDist v u ∧
      hypDist u w ≤ hypDist u v + hypDist v w) ∧
    -- (2) Exact stereographic isometry ℍ^d ↔ 𝔹^d recovering the Poincaré ball distance
    (∀ {d : ℕ} (u : Fin (d + 1) → ℝ), IsHyperboloid u →
      ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 < 1 ∧
      poincareToLorentz (lorentzToPoincare u) = u) ∧
    (∀ {d : ℕ} (x y : Fin d → ℝ),
      ∑ i : Fin d, x i ^ 2 < 1 → ∑ i : Fin d, y i ^ 2 < 1 →
      IsHyperboloid (poincareToLorentz x) ∧
      lorentzToPoincare (poincareToLorentz x) = x ∧
      hypDist (poincareToLorentz x) (poincareToLorentz y) = poincareDist x y) ∧
    -- (3) Exact Hyperbolic Ptolemy inequality on ℍ^d for ALL d : ℕ
    (∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      Real.sinh (hypDist u z / 2) * Real.sinh (hypDist v w / 2) ≤
        Real.sinh (hypDist u v / 2) * Real.sinh (hypDist z w / 2) +
        Real.sinh (hypDist u w / 2) * Real.sinh (hypDist v z / 2)) ∧
    -- (4) Gromov 2 log 2-hyperbolicity of ℍ^d vs. 0-hyperbolicity of star trees vs. ℝ² impossibility
    (∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      hypDist u z + hypDist v w ≤
        max (hypDist u v + hypDist z w) (hypDist u w + hypDist z v) + 4 * Real.log 2) ∧
    (∀ {k : ℕ} (w : Fin k → ℝ), (∀ i, 0 ≤ w i) → IsGromovHyperbolic (starDist w) 0) ∧
    (∀ δ : ℝ, 0 ≤ δ → ¬ IsGromovHyperbolic eucDist2 δ) := by
  have hmetric : ∀ {d : ℕ} (u v w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid w →
      lorentzInner u v ≤ -1 ∧ 0 ≤ hypDist u v ∧ (hypDist u v = 0 ↔ u = v) ∧
      hypDist u v = hypDist v u ∧ hypDist u w ≤ hypDist u v + hypDist v w := by
    intro d u v w hu hv hw
    obtain ⟨hle, heq_iff, _⟩ := lorentz_rev_cs hu hv
    have hge1 : 1 ≤ -lorentzInner u v := by linarith
    refine ⟨hle, arcoshR_nonneg hge1, ?_, by simp [hypDist, lorentzInner_comm], ?_⟩
    · rw [hypDist, arcoshR_eq_zero_iff hge1, show (-lorentzInner u v = 1 ↔ lorentzInner u v = -1)
        by constructor <;> intro h <;> linarith, heq_iff]
    · set a := -lorentzInner u v
      set b := -lorentzInner v w
      set c := -lorentzInner u w
      have ha1 : 1 ≤ a := by linarith
      have hb1 : 1 ≤ b := by linarith [(lorentz_rev_cs hv hw).1]
      have hc1 : 1 ≤ c := by linarith [(lorentz_rev_cs hu hw).1]
      let p := u - a • v
      let q := w - b • v
      have hpv : lorentzInner p v = 0 := by
        rw [lorentzInner_sub_left, lorentzInner_smul_left, hv.1]; dsimp [a]; ring
      have hqv : lorentzInner q v = 0 := by
        rw [lorentzInner_sub_left, lorentzInner_smul_left, hv.1, lorentzInner_comm w v]; dsimp [b]; ring
      have hpp : lorentzInner p p = a ^ 2 - 1 := by
        rw [lorentzInner_sub_left, lorentzInner_smul_left, lorentzInner_comm u p,
            lorentzInner_comm v p, lorentzInner_sub_left, lorentzInner_smul_left,
            lorentzInner_sub_left, lorentzInner_smul_left, hu.1, hv.1, lorentzInner_comm v u]
        dsimp [a]; ring
      have hqq : lorentzInner q q = b ^ 2 - 1 := by
        rw [lorentzInner_sub_left, lorentzInner_smul_left, lorentzInner_comm w q,
            lorentzInner_comm v q, lorentzInner_sub_left, lorentzInner_smul_left,
            lorentzInner_sub_left, lorentzInner_smul_left, hw.1, hv.1, lorentzInner_comm w v]
        dsimp [b]; ring
      have hpq : lorentzInner p q = a * b - c := by
        rw [lorentzInner_sub_left, lorentzInner_smul_left, lorentzInner_comm u q,
            lorentzInner_comm v q, lorentzInner_sub_left, lorentzInner_smul_left,
            lorentzInner_sub_left, lorentzInner_smul_left, hv.1, lorentzInner_comm w v,
            lorentzInner_comm w u, lorentzInner_comm v u]
        dsimp [a, b, c]; ring
      obtain ⟨hisom, hbv, _⟩ := lorentzBoost_spec hv
      have hp0 : (lorentzBoost v p) 0 = 0 := by
        have : lorentzInner (lorentzBoost v p) (Fin.cons 1 (fun _ => 0)) = 0 := by
          rw [← hbv, hisom p v, hpv]
        simp only [lorentzInner, Fin.cons_zero, Fin.cons_succ, mul_zero,
          Finset.sum_const_zero, add_zero, mul_one] at this; linarith
      have hq0 : (lorentzBoost v q) 0 = 0 := by
        have : lorentzInner (lorentzBoost v q) (Fin.cons 1 (fun _ => 0)) = 0 := by
          rw [← hbv, hisom q v, hqv]
        simp only [lorentzInner, Fin.cons_zero, Fin.cons_succ, mul_zero,
          Finset.sum_const_zero, add_zero, mul_one] at this; linarith
      have hcs : (lorentzInner p q) ^ 2 ≤ lorentzInner p p * lorentzInner q q := by
        rw [← hisom p q, ← hisom p p, ← hisom q q]
        simp only [lorentzInner, hp0, hq0, mul_zero, neg_zero, zero_add]
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin d => (lorentzBoost v p) i.succ)
          (fun i : Fin d => (lorentzBoost v q) i.succ)
        have h1 : ∑ i : Fin d, (lorentzBoost v p) i.succ * (lorentzBoost v p) i.succ =
            ∑ i : Fin d, (lorentzBoost v p) i.succ ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
        have h2 : ∑ i : Fin d, (lorentzBoost v q) i.succ * (lorentzBoost v q) i.succ =
            ∑ i : Fin d, (lorentzBoost v q) i.succ ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
        rw [h1, h2]; exact h
      rw [hpp, hqq, hpq] at hcs
      have hbound : c ≤ a * b + Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) := by
        have hnn : 0 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := mul_nonneg (by nlinarith) (by nlinarith)
        rw [← Real.sqrt_mul (by nlinarith : 0 ≤ a ^ 2 - 1)]
        nlinarith [hcs, Real.sq_sqrt hnn, Real.sqrt_nonneg ((a ^ 2 - 1) * (b ^ 2 - 1))]
      have hcosh_add : Real.cosh (hypDist u v + hypDist v w) =
          a * b + Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) := by
        rw [Real.cosh_add, hypDist, hypDist, cosh_arcoshR ha1, cosh_arcoshR hb1,
            sinh_arcoshR ha1, sinh_arcoshR hb1]
      rw [← hcosh_add] at hbound
      have hmono := arcoshR_mono hc1 hbound
      have hnn_sum : 0 ≤ hypDist u v + hypDist v w := add_nonneg (arcoshR_nonneg ha1) (arcoshR_nonneg hb1)
      rw [arcoshR_cosh hnn_sum] at hmono
      exact hmono
  have hl2p : ∀ {d : ℕ} (u : Fin (d + 1) → ℝ), IsHyperboloid u →
      ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 < 1 ∧
      poincareToLorentz (lorentzToPoincare u) = u := by
    intro d u hu
    have hu0 : 1 ≤ u 0 := (lorentz_rev_cs hu hu).2.2
    have hden_pos : 0 < 1 + u 0 := by linarith
    have hSu : ∑ i : Fin d, u i.succ ^ 2 = u 0 ^ 2 - 1 := by
      have := hu.1; unfold lorentzInner at this
      have : ∑ i : Fin d, u i.succ * u i.succ = ∑ i : Fin d, u i.succ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => (sq _).symm
      linarith
    have hnorm : ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 = (u 0 - 1) / (u 0 + 1) := by
      calc ∑ i : Fin d, (u i.succ / (1 + u 0)) ^ 2
          = (∑ i : Fin d, u i.succ ^ 2) / (1 + u 0) ^ 2 := by
            simp only [div_pow, ← Finset.sum_div]
        _ = (u 0 - 1) / (u 0 + 1) := by rw [hSu]; field_simp [hden_pos.ne']; ring
    have hlt : ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 < 1 := by
      rw [hnorm, div_lt_one (by linarith)]; linarith
    refine ⟨hlt, funext fun k => ?_⟩
    have h1m : 1 - ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 = 2 / (u 0 + 1) := by
      rw [hnorm]; field_simp [(by linarith : u 0 + 1 ≠ 0)]; ring
    have h1p : 1 + ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 = 2 * u 0 / (u 0 + 1) := by
      rw [hnorm]; field_simp [(by linarith : u 0 + 1 ≠ 0)]; ring
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [poincareToLorentz, Fin.cons_zero, h1p, h1m]
      field_simp [(by linarith : u 0 + 1 ≠ 0)]
    · rw [poincareToLorentz, Fin.cons_succ, h1m]; dsimp only [lorentzToPoincare]
      have hne1 : u 0 + 1 ≠ 0 := by linarith
      have hne2 : 1 + u 0 ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
  have hp2l : ∀ {d : ℕ} (x y : Fin d → ℝ),
      ∑ i : Fin d, x i ^ 2 < 1 → ∑ i : Fin d, y i ^ 2 < 1 →
      IsHyperboloid (poincareToLorentz x) ∧
      lorentzToPoincare (poincareToLorentz x) = x ∧
      hypDist (poincareToLorentz x) (poincareToLorentz y) = poincareDist x y := by
    intro d x y hx hy
    set rx := ∑ i : Fin d, x i ^ 2
    set ry := ∑ i : Fin d, y i ^ 2
    have hdx : 0 < 1 - rx := by linarith
    have hdy : 0 < 1 - ry := by linarith
    have hrx_nn : 0 ≤ rx := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hhyp : IsHyperboloid (poincareToLorentz x) := by
      refine ⟨?_, by simp only [poincareToLorentz, Fin.cons_zero]; exact div_pos (by linarith) hdx⟩
      simp only [lorentzInner, poincareToLorentz, Fin.cons_zero, Fin.cons_succ]
      have hsum : ∑ i : Fin d, (2 * x i / (1 - rx)) * (2 * x i / (1 - rx)) =
          4 * rx / (1 - rx) ^ 2 := by
        change ∑ i : Fin d, (2 * x i / (1 - rx)) * (2 * x i / (1 - rx)) =
          4 * (∑ i : Fin d, x i ^ 2) / (1 - rx) ^ 2
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hdx.ne']; ring
      rw [show (∑ i : Fin d, x i ^ 2) = rx from rfl] at *
      rw [hsum]; field_simp [hdx.ne']; ring
    have hinv : lorentzToPoincare (poincareToLorentz x) = x := by
      funext i; simp only [lorentzToPoincare, poincareToLorentz, Fin.cons_zero, Fin.cons_succ]
      change 2 * x i / (1 - rx) / (1 + (1 + rx) / (1 - rx)) = x i
      field_simp [hdx.ne']; ring
    have hdist : hypDist (poincareToLorentz x) (poincareToLorentz y) = poincareDist x y := by
      unfold hypDist poincareDist; congr 1
      simp only [lorentzInner, poincareToLorentz, Fin.cons_zero, Fin.cons_succ]
      have hxy : ∑ i : Fin d, (2 * x i / (1 - rx)) * (2 * y i / (1 - ry)) =
          4 * (∑ i : Fin d, x i * y i) / ((1 - rx) * (1 - ry)) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hdx.ne', hdy.ne']; ring
      have hdiff : ∑ i : Fin d, (x i - y i) ^ 2 = rx + ry - 2 * ∑ i : Fin d, x i * y i := by
        calc ∑ i : Fin d, (x i - y i) ^ 2
            = ∑ i : Fin d, (x i ^ 2 + y i ^ 2 - 2 * (x i * y i)) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = rx + ry - 2 * ∑ i : Fin d, x i * y i := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      rw [hxy, hdiff]
      change -(-((1 + rx) / (1 - rx) * ((1 + ry) / (1 - ry))) +
          4 * (∑ i : Fin d, x i * y i) / ((1 - rx) * (1 - ry))) =
        1 + 2 * (rx + ry - 2 * ∑ i : Fin d, x i * y i) / ((1 - rx) * (1 - ry))
      field_simp [hdx.ne', hdy.ne']; ring
    exact ⟨hhyp, hinv, hdist⟩
  have hsinh_half : ∀ {d : ℕ} (x y : Fin d → ℝ),
      ∑ i : Fin d, x i ^ 2 < 1 → ∑ i : Fin d, y i ^ 2 < 1 →
      Real.sinh (poincareDist x y / 2) =
        Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2) /
          Real.sqrt ((1 - ∑ i : Fin d, x i ^ 2) * (1 - ∑ i : Fin d, y i ^ 2)) := by
    intro d x y hx hy
    set A := (∑ i : Fin d, (x i - y i) ^ 2) /
      ((1 - ∑ i : Fin d, x i ^ 2) * (1 - ∑ i : Fin d, y i ^ 2))
    have hAnn : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by linarith) (by linarith))
    have hcosh : Real.cosh (poincareDist x y) = 1 + 2 * A := by
      unfold poincareDist
      have hge : 1 ≤ 1 + 2 * (∑ i : Fin d, (x i - y i) ^ 2) /
          ((1 - ∑ i : Fin d, x i ^ 2) * (1 - ∑ i : Fin d, y i ^ 2)) := by
        have hEqA : 2 * (∑ i : Fin d, (x i - y i) ^ 2) /
            ((1 - ∑ i : Fin d, x i ^ 2) * (1 - ∑ i : Fin d, y i ^ 2)) = 2 * A := by
          dsimp [A]; ring
        linarith [hAnn]
      rw [cosh_arcoshR hge]; dsimp [A]; ring
    have hhalf_sq : Real.sinh (poincareDist x y / 2) ^ 2 = A := by
      have hid : Real.cosh (2 * (poincareDist x y / 2)) = 1 + 2 * Real.sinh (poincareDist x y / 2) ^ 2 := by
        rw [show 2 * (poincareDist x y / 2) = poincareDist x y / 2 + poincareDist x y / 2 by ring,
            Real.cosh_add]
        linarith [Real.cosh_sq_sub_sinh_sq (poincareDist x y / 2)]
      rw [show 2 * (poincareDist x y / 2) = poincareDist x y by ring, hcosh] at hid
      linarith
    have hsnn : 0 ≤ Real.sinh (poincareDist x y / 2) :=
      Real.sinh_nonneg_iff.mpr (div_nonneg (arcoshR_nonneg (show 1 ≤ 1 + 2 * A by linarith) |> fun h => by dsimp [A] at h; rwa [show 1 + 2 * ((∑ i, (x i - y i) ^ 2) / ((1 - ∑ i, x i ^ 2) * (1 - ∑ i, y i ^ 2))) = 1 + 2 * (∑ i, (x i - y i) ^ 2) / ((1 - ∑ i, x i ^ 2) * (1 - ∑ i, y i ^ 2)) by ring] at h) (by norm_num))
    rw [← Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact ((Real.sqrt_eq_iff_eq_sq hAnn hsnn).mpr hhalf_sq.symm).symm
  have hptolemy : ∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      Real.sinh (hypDist u z / 2) * Real.sinh (hypDist v w / 2) ≤
        Real.sinh (hypDist u v / 2) * Real.sinh (hypDist z w / 2) +
        Real.sinh (hypDist u w / 2) * Real.sinh (hypDist v z / 2) := by
    intro d u v z w hu hv hz hw
    set x := lorentzToPoincare u; set y := lorentzToPoincare v
    set s := lorentzToPoincare z; set t := lorentzToPoincare w
    have hx := (hl2p u hu).1; have hy := (hl2p v hv).1
    have hs := (hl2p z hz).1; have ht := (hl2p w hw).1
    have hd_eq : ∀ (a b : Fin (d + 1) → ℝ), IsHyperboloid a → IsHyperboloid b →
        hypDist a b = poincareDist (lorentzToPoincare a) (lorentzToPoincare b) := fun a b ha hb =>
      let h1 := (hp2l (lorentzToPoincare a) (lorentzToPoincare b) (hl2p a ha).1 (hl2p b hb).1).2.2
      ((congrArg₂ hypDist (hl2p a ha).2 (hl2p b hb).2).symm).trans h1
    rw [hd_eq u z hu hz, hd_eq v w hv hw, hd_eq u v hu hv, hd_eq z w hz hw,
        hd_eq u w hu hw, hd_eq v z hv hz,
        hsinh_half x s hx hs, hsinh_half y t hy ht,
        hsinh_half x y hx hy, hsinh_half s t hs ht,
        hsinh_half x t hx ht, hsinh_half y s hy hs]
    let eN : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun p q => Real.sqrt (∑ i : Fin d, (p i - q i) ^ 2)
    have hpt_euc : eN x s * eN y t ≤ eN x y * eN s t + eN x t * eN y s := by
      -- Proof via inversion at t (degenerate if x=t, y=t, or s=t)
      have hsq_nn : ∀ (p q : Fin d → ℝ), 0 ≤ ∑ i : Fin d, (p i - q i) ^ 2 := fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have heN_nn : ∀ p q, 0 ≤ eN p q := fun _ _ => Real.sqrt_nonneg _
      have heN_self : ∀ p, eN p p = 0 := fun p => by simp [eN]
      have heN_symm : ∀ p q, eN p q = eN q p := fun p q => by
        dsimp only [eN]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      have heN_zero : ∀ p q, eN p q = 0 → p = q := fun p q h0 => by
        have hs0 : ∑ i : Fin d, (p i - q i) ^ 2 = 0 := by
          have := Real.sq_sqrt (hsq_nn p q); dsimp [eN] at h0; nlinarith
        funext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j - q j))).mp
          hs0 i (Finset.mem_univ i)
        nlinarith
      by_cases hxt : eN x t = 0
      · rw [heN_zero x t hxt, heN_self t, zero_mul, add_zero, heN_symm t s, heN_symm t y]
        exact le_of_eq (mul_comm _ _)
      by_cases hyt : eN y t = 0
      · rw [hyt, mul_zero]; positivity
      by_cases hst : eN s t = 0
      · rw [heN_zero s t hst, heN_self t, mul_zero, zero_add]; exact le_rfl
      let inv : (Fin d → ℝ) → (Fin d → ℝ) := fun p i => (p i - t i) / (∑ j : Fin d, (p j - t j) ^ 2)
      have hinv_dist : ∀ p q, eN p t ≠ 0 → eN q t ≠ 0 →
          eN (inv p) (inv q) = eN p q / (eN p t * eN q t) := by
        intro p q hp hq
        set dp := ∑ j : Fin d, (p j - t j) ^ 2
        set dq := ∑ j : Fin d, (q j - t j) ^ 2
        have hdp : 0 < dp := lt_of_le_of_ne (hsq_nn p t) (Ne.symm fun h => hp (by
          dsimp only [eN]; rw [show ∑ i : Fin d, (p i - t i) ^ 2 = dp from rfl, h, Real.sqrt_zero]))
        have hdq : 0 < dq := lt_of_le_of_ne (hsq_nn q t) (Ne.symm fun h => hq (by
          dsimp only [eN]; rw [show ∑ i : Fin d, (q i - t i) ^ 2 = dq from rfl, h, Real.sqrt_zero]))
        have hdpq : ∑ i : Fin d, (p i - q i) ^ 2 =
            dp + dq - 2 * ∑ i : Fin d, (p i - t i) * (q i - t i) := by
          calc ∑ i : Fin d, (p i - q i) ^ 2
              = ∑ i : Fin d, ((p i - t i) ^ 2 + (q i - t i) ^ 2 - 2 * ((p i - t i) * (q i - t i))) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        have hsum_inv : ∑ i : Fin d, (inv p i - inv q i) ^ 2 =
            (∑ i : Fin d, (p i - q i) ^ 2) / (dp * dq) := by
          have hexp : ∑ i : Fin d, (inv p i - inv q i) ^ 2 =
              dp / dp ^ 2 + dq / dq ^ 2 - 2 * (∑ i : Fin d, (p i - t i) * (q i - t i)) / (dp * dq) := by
            calc ∑ i : Fin d, ((p i - t i) / dp - (q i - t i) / dq) ^ 2
                = ∑ i : Fin d, ((p i - t i) ^ 2 / dp ^ 2 + (q i - t i) ^ 2 / dq ^ 2 -
                    2 * ((p i - t i) * (q i - t i)) / (dp * dq)) :=
                  Finset.sum_congr rfl fun _ _ => by field_simp [hdp.ne', hdq.ne']; ring
              _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                  ← Finset.sum_div, ← Finset.mul_sum]; rfl
          rw [hexp, hdpq]; field_simp [hdp.ne', hdq.ne']; ring
        dsimp only [eN]
        rw [hsum_inv, Real.sqrt_div (hsq_nn p q), Real.sqrt_mul hdp.le]
      have htri_eN : ∀ p q r, eN p r ≤ eN p q + eN q r := fun p q r => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin d => p i - q i) (fun i : Fin d => q i - r i)
        have hsplit : ∑ i : Fin d, (p i - r i) ^ 2 =
            (∑ i : Fin d, (p i - q i) ^ 2) + (∑ i : Fin d, (q i - r i) ^ 2) +
            2 * ∑ i : Fin d, (p i - q i) * (q i - r i) := by
          calc ∑ i : Fin d, (p i - r i) ^ 2
              = ∑ i : Fin d, ((p i - q i) ^ 2 + (q i - r i) ^ 2 + 2 * ((p i - q i) * (q i - r i))) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hpr := Real.sqrt_mul (hsq_nn p q) (∑ i : Fin d, (q i - r i) ^ 2)
        have hdot : ∑ i : Fin d, (p i - q i) * (q i - r i) ≤ eN p q * eN q r := by
          dsimp [eN]; rw [← hpr]
          nlinarith [hcs, Real.sq_sqrt (mul_nonneg (hsq_nn p q) (hsq_nn q r)),
            Real.sqrt_nonneg ((∑ i, (p i - q i) ^ 2) * (∑ i, (q i - r i) ^ 2))]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [add_sq, Real.sq_sqrt (hsq_nn p q), Real.sq_sqrt (hsq_nn q r)]; linarith [hsplit, hdot]⟩
      have htri := htri_eN (inv x) (inv y) (inv s)
      rw [hinv_dist x s hxt hst, hinv_dist x y hxt hyt, hinv_dist y s hyt hst] at htri
      have hpos : 0 < eN x t * eN y t * eN s t := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right htri hpos.le
      have hxne : eN x t ≠ 0 := hxt; have hyne : eN y t ≠ 0 := hyt; have hsne : eN s t ≠ 0 := hst
      have hlhs : eN x s / (eN x t * eN s t) * (eN x t * eN y t * eN s t) = eN x s * eN y t := by
        field_simp [hxne, hsne]
      have hrhs : (eN x y / (eN x t * eN y t) + eN y s / (eN y t * eN s t)) *
          (eN x t * eN y t * eN s t) = eN x y * eN s t + eN x t * eN y s := by
        field_simp [hxne, hyne, hsne]
      linarith
    have hD1 : 0 < Real.sqrt (1 - ∑ i : Fin d, x i ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hD2 : 0 < Real.sqrt (1 - ∑ i : Fin d, y i ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hD3 : 0 < Real.sqrt (1 - ∑ i : Fin d, s i ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hD4 : 0 < Real.sqrt (1 - ∑ i : Fin d, t i ^ 2) := Real.sqrt_pos.mpr (by linarith)
    rw [Real.sqrt_mul (by linarith : 0 ≤ 1 - ∑ i, x i ^ 2),
        Real.sqrt_mul (by linarith : 0 ≤ 1 - ∑ i, y i ^ 2),
        Real.sqrt_mul (by linarith : 0 ≤ 1 - ∑ i, x i ^ 2),
        Real.sqrt_mul (by linarith : 0 ≤ 1 - ∑ i, s i ^ 2),
        Real.sqrt_mul (by linarith : 0 ≤ 1 - ∑ i, x i ^ 2),
        Real.sqrt_mul (by linarith : 0 ≤ 1 - ∑ i, y i ^ 2)]
    set D := Real.sqrt (1 - ∑ i, x i ^ 2) * Real.sqrt (1 - ∑ i, y i ^ 2) *
      Real.sqrt (1 - ∑ i, s i ^ 2) * Real.sqrt (1 - ∑ i, t i ^ 2)
    have hDpos : 0 < D := by positivity
    rw [show eN x s / (Real.sqrt (1 - ∑ i, x i ^ 2) * Real.sqrt (1 - ∑ i, s i ^ 2)) *
          (eN y t / (Real.sqrt (1 - ∑ i, y i ^ 2) * Real.sqrt (1 - ∑ i, t i ^ 2))) =
          eN x s * eN y t / D by dsimp only [D]; field_simp [hD1.ne', hD2.ne', hD3.ne', hD4.ne'],
        show eN x y / (Real.sqrt (1 - ∑ i, x i ^ 2) * Real.sqrt (1 - ∑ i, y i ^ 2)) *
          (eN s t / (Real.sqrt (1 - ∑ i, s i ^ 2) * Real.sqrt (1 - ∑ i, t i ^ 2))) =
          eN x y * eN s t / D by dsimp only [D]; field_simp [hD1.ne', hD2.ne', hD3.ne', hD4.ne'],
        show eN x t / (Real.sqrt (1 - ∑ i, x i ^ 2) * Real.sqrt (1 - ∑ i, t i ^ 2)) *
          (eN y s / (Real.sqrt (1 - ∑ i, y i ^ 2) * Real.sqrt (1 - ∑ i, s i ^ 2))) =
          eN x t * eN y s / D by dsimp only [D]; field_simp [hD1.ne', hD2.ne', hD3.ne', hD4.ne'],
        ← add_div]
    exact div_le_div_of_nonneg_right hpt_euc hDpos.le
  have hgromov : ∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      hypDist u z + hypDist v w ≤
        max (hypDist u v + hypDist z w) (hypDist u w + hypDist z v) + 4 * Real.log 2 := by
    intro d u v z w hu hv hz hw
    obtain ⟨hisom, hbw, hpres⟩ := lorentzBoost_spec hw
    let u' := lorentzBoost w u; let v' := lorentzBoost w v; let z' := lorentzBoost w z
    have hu' := hpres u hu; have hv' := hpres v hv; have hz' := hpres z hz
    have hd_eq : ∀ a b, hypDist (lorentzBoost w a) (lorentzBoost w b) = hypDist a b := fun a b => by
      simp [hypDist, hisom]
    have hd0 : ∀ a : Fin (d + 1) → ℝ, -lorentzInner a (Fin.cons 1 (fun _ => 0)) = a 0 := fun a => by
      simp [lorentzInner]
    have hklein : ∀ a, IsHyperboloid a → ∑ i : Fin d, (a i.succ / a 0) ^ 2 ≤ 1 := fun a ha => by
      have ha0 : 0 < a 0 := ha.2
      have hsum : ∑ i : Fin d, a i.succ ^ 2 = a 0 ^ 2 - 1 := by
        have := ha.1; unfold lorentzInner at this
        have : ∑ i : Fin d, a i.succ * a i.succ = ∑ i : Fin d, a i.succ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => (sq _).symm
        linarith
      calc ∑ i : Fin d, (a i.succ / a 0) ^ 2
          = (∑ i : Fin d, a i.succ ^ 2) / a 0 ^ 2 := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (a 0 ^ 2 - 1) / a 0 ^ 2 := by rw [hsum]
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hk_id : ∀ a b, IsHyperboloid a → IsHyperboloid b →
        1 - ∑ i : Fin d, (a i.succ / a 0) * (b i.succ / b 0) =
          Real.cosh (hypDist a b) / (a 0 * b 0) := fun a b ha hb => by
      rw [hypDist, cosh_arcoshR (by linarith [(lorentz_rev_cs ha hb).1])]
      unfold lorentzInner
      have : ∑ i : Fin d, (a i.succ / a 0) * (b i.succ / b 0) =
          (∑ i : Fin d, a i.succ * b i.succ) / (a 0 * b 0) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; field_simp [ha.2.ne', hb.2.ne']; ring
    have htri := klein_sqrt_triangle
      (fun i => u' i.succ / u' 0) (fun i => v' i.succ / v' 0) (fun i => z' i.succ / z' 0)
      (hklein u' hu') (hklein v' hv') (hklein z' hz')
    rw [hk_id u' z' hu' hz', hk_id u' v' hu' hv', hk_id v' z' hv' hz'] at htri
    have hmul := mul_le_mul_of_nonneg_right htri
      (Real.sqrt_nonneg (u' 0 * v' 0 * z' 0))
    have hc_prod : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∀ x : ℝ, 0 ≤ x →
        Real.sqrt (x / (a * c)) * Real.sqrt (a * b * c) = Real.sqrt (x * b) := by
      intro a b c ha hb hc x hx
      rw [← Real.sqrt_mul (div_nonneg hx (mul_nonneg ha.le hc.le))]
      congr 1; field_simp [ha.ne', hc.ne']
    rw [add_mul,
        hc_prod (u' 0) (v' 0) (z' 0) hu'.2 hv'.2 hz'.2 _ (Real.cosh_pos _).le,
        show u' 0 * v' 0 * z' 0 = u' 0 * z' 0 * v' 0 by ring,
        hc_prod (u' 0) (z' 0) (v' 0) hu'.2 hz'.2 hv'.2 _ (Real.cosh_pos _).le,
        show u' 0 * z' 0 * v' 0 = v' 0 * u' 0 * z' 0 by ring,
        hc_prod (v' 0) (u' 0) (z' 0) hv'.2 hu'.2 hz'.2 _ (Real.cosh_pos _).le] at hmul
    have hu0 : u' 0 = Real.cosh (hypDist u w) := by
      rw [← hd0 u', ← hbw, hisom u w, hypDist, cosh_arcoshR (by linarith [(lorentz_rev_cs hu hw).1])]
    have hv0 : v' 0 = Real.cosh (hypDist v w) := by
      rw [← hd0 v', ← hbw, hisom v w, hypDist, cosh_arcoshR (by linarith [(lorentz_rev_cs hv hw).1])]
    have hz0 : z' 0 = Real.cosh (hypDist z w) := by
      rw [← hd0 z', ← hbw, hisom z w, hypDist, cosh_arcoshR (by linarith [(lorentz_rev_cs hz hw).1])]
    rw [hd_eq u z, hd_eq u v, hd_eq v z, hu0, hv0, hz0,
        show hypDist v z = hypDist z v by simp [hypDist, lorentzInner_comm]] at hmul
    have hcosh_lo : ∀ t : ℝ, Real.exp t / 2 ≤ Real.cosh t := fun t => by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have hcosh_hi : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp t := fun t ht => by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    have hd_nn : ∀ a b, IsHyperboloid a → IsHyperboloid b → 0 ≤ hypDist a b := fun a b ha hb =>
      (hmetric a b a ha hb ha).2.1
    have hL : Real.exp ((hypDist u z + hypDist v w) / 2) / 2 ≤
        Real.sqrt (Real.cosh (hypDist u z) * Real.cosh (hypDist v w)) := by
      rw [show Real.exp ((hypDist u z + hypDist v w) / 2) / 2 =
            Real.sqrt ((Real.exp (hypDist u z) / 2) * (Real.exp (hypDist v w) / 2)) by
          rw [show (Real.exp (hypDist u z) / 2) * (Real.exp (hypDist v w) / 2) =
                (Real.exp ((hypDist u z + hypDist v w) / 2) / 2) ^ 2 by
              rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * ((hypDist u z + hypDist v w) / 2) =
                hypDist u z + hypDist v w by push_cast; ring, Real.exp_add]; ring,
              Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (mul_le_mul (hcosh_lo _) (hcosh_lo _) (by positivity) (Real.cosh_pos _).le)
    have hR1 : Real.sqrt (Real.cosh (hypDist u v) * Real.cosh (hypDist z w)) ≤
        Real.exp ((hypDist u v + hypDist z w) / 2) := by
      rw [show Real.exp ((hypDist u v + hypDist z w) / 2) =
            Real.sqrt (Real.exp (hypDist u v) * Real.exp (hypDist z w)) by
          rw [← Real.exp_add, show hypDist u v + hypDist z w =
                2 * ((hypDist u v + hypDist z w) / 2) by ring,
              show (2 : ℝ) * ((hypDist u v + hypDist z w) / 2) =
                ((hypDist u v + hypDist z w) / 2) + ((hypDist u v + hypDist z w) / 2) by ring,
              Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]]
      exact Real.sqrt_le_sqrt (mul_le_mul (hcosh_hi _ (hd_nn u v hu hv)) (hcosh_hi _ (hd_nn z w hz hw))
        (Real.cosh_pos _).le (Real.exp_pos _).le)
    have hR2 : Real.sqrt (Real.cosh (hypDist z v) * Real.cosh (hypDist u w)) ≤
        Real.exp ((hypDist u w + hypDist z v) / 2) := by
      rw [show Real.exp ((hypDist u w + hypDist z v) / 2) =
            Real.sqrt (Real.exp (hypDist z v) * Real.exp (hypDist u w)) by
          rw [← Real.exp_add, show hypDist z v + hypDist u w =
                ((hypDist u w + hypDist z v) / 2) + ((hypDist u w + hypDist z v) / 2) by ring,
              Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]]
      exact Real.sqrt_le_sqrt (mul_le_mul (hcosh_hi _ (hd_nn z v hz hv)) (hcosh_hi _ (hd_nn u w hu hw))
        (Real.cosh_pos _).le (Real.exp_pos _).le)
    set M := max (hypDist u v + hypDist z w) (hypDist u w + hypDist z v)
    have hexp_le : Real.exp ((hypDist u z + hypDist v w) / 2) ≤
        Real.exp (M / 2 + 2 * Real.log 2) := by
      rw [Real.exp_add, show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (by norm_num : (0 : ℝ) < 2 ^ 2)]
      have hm1 : Real.exp ((hypDist u v + hypDist z w) / 2) ≤ Real.exp (M / 2) :=
        Real.exp_le_exp.mpr (by linarith [le_max_left (hypDist u v + hypDist z w) (hypDist u w + hypDist z v)])
      have hm2 : Real.exp ((hypDist u w + hypDist z v) / 2) ≤ Real.exp (M / 2) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right (hypDist u v + hypDist z w) (hypDist u w + hypDist z v)])
      linarith [hL, hmul, hR1, hR2, hm1, hm2]
    have hfin := Real.exp_le_exp.mp hexp_le
    linarith
  have hstar : ∀ {k : ℕ} (w : Fin k → ℝ), (∀ i, 0 ≤ w i) → IsGromovHyperbolic (starDist w) 0 := by
    intro k w hw x y z t
    rw [mul_zero, add_zero]
    let rad : Option (Fin k) → ℝ := fun a => match a with | none => 0 | some i => w i
    have hrad : ∀ a, 0 ≤ rad a := fun a => by cases a with | none => exact le_rfl | some i => exact hw i
    have hsd : ∀ a b, starDist w a b = if a = b then 0 else rad a + rad b := by
      intro a b; cases a <;> cases b <;> simp [starDist, rad]
    have hsd_self : ∀ a, starDist w a a = 0 := fun a => by rw [hsd, if_pos rfl]
    have hsd_ne : ∀ a b, a ≠ b → starDist w a b = rad a + rad b := fun a b h => by rw [hsd, if_neg h]
    have hsd_symm : ∀ a b, starDist w a b = starDist w b a := fun a b => by
      rw [hsd, hsd]; by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), add_comm]
    have hsd_nn : ∀ a b, 0 ≤ starDist w a b := fun a b => by
      rw [hsd]; split_ifs; exact le_rfl; linarith [hrad a, hrad b]
    rw [le_max_iff]
    by_cases hxz : x = z
    · subst hxz
      by_cases hyt : y = t
      · subst hyt; left; rw [hsd_self, hsd_self]; linarith [hsd_nn x y, hsd_nn x y]
      · by_cases hxy : x = y
        · subst hxy; left; rw [hsd_self, zero_add]; exact le_rfl
        · by_cases hxt : x = t
          · subst hxt; right; rw [hsd_self, zero_add]; exact le_rfl
          · left; rw [hsd_self, zero_add, hsd_ne y t hyt, hsd_ne x y hxy, hsd_ne x t hxt]; linarith [hrad x]
    · by_cases hyt : y = t
      · subst hyt
        by_cases hxy : x = y
        · subst hxy; left; rw [hsd_self, add_zero, zero_add]; exact (hsd_symm _ _).le
        · by_cases hzy : z = y
          · subst hzy; right; rw [hsd_self, add_zero]; exact le_rfl
          · left; rw [hsd_self, add_zero, hsd_ne x z hxz, hsd_ne x y hxy, hsd_ne z y hzy]; linarith [hrad y]
      · by_cases h1 : x ≠ y ∧ z ≠ t
        · left; rw [hsd_ne x z hxz, hsd_ne y t hyt, hsd_ne x y h1.1, hsd_ne z t h1.2]; linarith
        · right
          have h2 : x ≠ t ∧ z ≠ y := by
            constructor <;> intro h
            · rcases not_and_or.mp h1 with h' | h'
              · exact hyt ((not_not.mp h').symm.trans h)
              · exact hxz (h.trans (not_not.mp h').symm)
            · rcases not_and_or.mp h1 with h' | h'
              · exact hxz ((not_not.mp h').trans h.symm)
              · exact hyt (h.symm.trans (not_not.mp h'))
          rw [hsd_ne x z hxz, hsd_ne y t hyt, hsd_ne x t h2.1, hsd_ne y z h2.2.symm]; linarith
  have heuc_not : ∀ δ : ℝ, 0 ≤ δ → ¬ IsGromovHyperbolic eucDist2 δ := by
    intro δ hδ hG
    set R := 5 * δ + 1
    have hRpos : 0 < R := by linarith
    let p0 : Fin 2 → ℝ := ![0, 0]
    let p1 : Fin 2 → ℝ := ![R, 0]
    let p2 : Fin 2 → ℝ := ![R, R]
    let p3 : Fin 2 → ℝ := ![0, R]
    have h := hG p0 p1 p2 p3
    have hd02 : eucDist2 p0 p2 = R * Real.sqrt 2 := by
      simp only [eucDist2, p0, p2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show (0 - R) ^ 2 + (0 - R) ^ 2 = R ^ 2 * 2 by ring,
          Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hRpos.le]
    have hd13 : eucDist2 p1 p3 = R * Real.sqrt 2 := by
      simp only [eucDist2, p1, p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show (R - 0) ^ 2 + (0 - R) ^ 2 = R ^ 2 * 2 by ring,
          Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hRpos.le]
    have hd01 : eucDist2 p0 p1 = R := by
      simp only [eucDist2, p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show (0 - R) ^ 2 + (0 - 0) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hRpos.le]
    have hd23 : eucDist2 p2 p3 = R := by
      simp only [eucDist2, p2, p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show (R - 0) ^ 2 + (R - R) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hRpos.le]
    have hd03 : eucDist2 p0 p3 = R := by
      simp only [eucDist2, p0, p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show (0 - 0) ^ 2 + (0 - R) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hRpos.le]
    have hd12 : eucDist2 p1 p2 = R := by
      simp only [eucDist2, p1, p2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show (R - R) ^ 2 + (0 - R) ^ 2 = R ^ 2 by ring, Real.sqrt_sq hRpos.le]
    rw [hd02, hd13, hd01, hd23, hd03, hd12, max_self] at h
    have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [h, hsqrt2, hRpos, hδ]
  exact ⟨hmetric, hl2p, hp2l, hptolemy, hgromov, hstar, heuc_not⟩

/-! ### Section 2: Converse Cayley (`A55` Gap Closed!), Rodrigues `SO(3)` & Quaternion `S³ → SO(3)` -/

/-- 3D cross product `u × v`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Skew-symmetric hat map `ℝ³ → so(3)`. -/
def hat3 (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -u 2, u 1], ![u 2, 0, -u 0], ![-u 1, u 0, 0]]

/-- Rodrigues' rotation matrix `R(u, θ)`. -/
noncomputable def rodrigues (u : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.cos θ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    Real.sin θ • hat3 u + (1 - Real.cos θ) • Matrix.vecMulVec u u

/-- Quaternion representation `(w, x, y, z)`. -/
abbrev Quat4 := ℝ × ℝ × ℝ × ℝ

/-- Hamilton quaternion multiplication. -/
def qMul (p q : Quat4) : Quat4 :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

/-- Quaternion negation `-q`. -/
def qNeg (q : Quat4) : Quat4 := (-q.1, -q.2.1, -q.2.2.1, -q.2.2.2)

/-- Quaternion squared norm `‖q‖²`. -/
def qNormSq (q : Quat4) : ℝ := q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2

/-- Homogeneous degree-2 map `q ↦ R(q) ∈ Mat₃(ℝ)` (maps `S³ → SO(3)`). -/
def quatToMat (q : Quat4) : Matrix (Fin 3) (Fin 3) ℝ :=
  let (w, x, y, z) := q
  ![![w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (x * y - w * z), 2 * (x * z + w * y)],
    ![2 * (x * y + w * z), w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (y * z - w * x)],
    ![2 * (x * z - w * y), 2 * (y * z + w * x), w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2]]

private lemma mul3_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

private lemma qm00 (w x y z : ℝ) : quatToMat (w, x, y, z) 0 0 = w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2 := rfl
private lemma qm01 (w x y z : ℝ) : quatToMat (w, x, y, z) 0 1 = 2 * (x * y - w * z) := rfl
private lemma qm02 (w x y z : ℝ) : quatToMat (w, x, y, z) 0 2 = 2 * (x * z + w * y) := rfl
private lemma qm10 (w x y z : ℝ) : quatToMat (w, x, y, z) 1 0 = 2 * (x * y + w * z) := rfl
private lemma qm11 (w x y z : ℝ) : quatToMat (w, x, y, z) 1 1 = w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2 := rfl
private lemma qm12 (w x y z : ℝ) : quatToMat (w, x, y, z) 1 2 = 2 * (y * z - w * x) := rfl
private lemma qm20 (w x y z : ℝ) : quatToMat (w, x, y, z) 2 0 = 2 * (x * z - w * y) := rfl
private lemma qm21 (w x y z : ℝ) : quatToMat (w, x, y, z) 2 1 = 2 * (y * z + w * x) := rfl
private lemma qm22 (w x y z : ℝ) : quatToMat (w, x, y, z) 2 2 = w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 := rfl

private lemma quat_hom_aux (p q : Quat4) :
    qNormSq (qMul p q) = qNormSq p * qNormSq q ∧
    quatToMat (qMul p q) = quatToMat p * quatToMat q := by
  rcases p with ⟨w1, x1, y1, z1⟩
  rcases q with ⟨w2, x2, y2, z2⟩
  constructor
  · dsimp only [qNormSq, qMul]; ring
  · ext i j; rw [mul3_apply]; dsimp only [qMul]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        qm00, qm01, qm02, qm10, qm11, qm12, qm20, qm21, qm22] <;> ring

private lemma quat_orth_det_aux (q : Quat4) (hq : qNormSq q = 1) :
    (quatToMat q)ᵀ * quatToMat q = 1 ∧ (quatToMat q).det = 1 := by
  rcases q with ⟨w, x, y, z⟩
  have hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := hq
  have hn2 : (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 1 := by rw [hn]; norm_num
  have hn3 : (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 3 = 1 := by rw [hn]; norm_num
  constructor
  · ext i j; rw [mul3_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.transpose_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        qm00, qm01, qm02, qm10, qm11, qm12, qm20, qm21, qm22]
    · rw [← hn2]; ring
    · ring
    · ring
    · ring
    · rw [← hn2]; ring
    · ring
    · ring
    · ring
    · rw [← hn2]; ring
  · rw [Matrix.det_fin_three, qm00, qm01, qm02, qm10, qm11, qm12, qm20, qm21, qm22, ← hn3]
    ring

private lemma quat_bridge_aux (u : Fin 3 → ℝ) (θ : ℝ) (hu : u ⬝ᵥ u = 1) :
    quatToMat (Real.cos (θ / 2), Real.sin (θ / 2) * u 0,
      Real.sin (θ / 2) * u 1, Real.sin (θ / 2) * u 2) = rodrigues u θ := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hu; linarith
  have hc2 : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h; exact h.symm
  have hs2 : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h; exact h.symm
  have hpy : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hsin_sq : 2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quatToMat, rodrigues, hat3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq]
  · linear_combination -Real.sin (θ / 2) ^ 2 * hu_sq + u 0 ^ 2 * hsin_sq + hc2
  · linear_combination u 0 * u 1 * hsin_sq - u 2 * hs2
  · linear_combination u 0 * u 2 * hsin_sq + u 1 * hs2
  · linear_combination u 0 * u 1 * hsin_sq + u 2 * hs2
  · linear_combination -Real.sin (θ / 2) ^ 2 * hu_sq + u 1 ^ 2 * hsin_sq + hc2
  · linear_combination u 1 * u 2 * hsin_sq - u 0 * hs2
  · linear_combination u 0 * u 2 * hsin_sq - u 1 * hs2
  · linear_combination u 1 * u 2 * hsin_sq + u 0 * hs2
  · linear_combination -Real.sin (θ / 2) ^ 2 * hu_sq + u 2 ^ 2 * hsin_sq + hc2

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (`A56` / `A-20` — Closes `A55` Converse-Cayley Gap!): Converse Cayley Transform
`O(n) \ {-1} ↔ so(n)`, Lie Isomorphism `(ℝ³, ×) ≃ so(3)`, Rodrigues' `SO(3)` Formula, and Unit
Quaternion `S³ → SO(3)` Double Cover**. -/
theorem converse_cayley_rodrigues_and_quaternion_so3 :
    -- (1) Converse Cayley: every Q ∈ O(n) with -1 ∉ spec(Q) comes uniquely from A ∈ so(n)
    (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 → IsUnit (1 + Q) →
      let A := A55.cayley Q
      Aᵀ = -A ∧ IsUnit (1 + A) ∧ A55.cayley A = Q ∧ Q.det = 1) ∧
    -- (2) Lie-algebra isomorphism (ℝ³, ×) ≃ (so(3), [·, ·])
    (∀ u v : Fin 3 → ℝ,
      (hat3 u)ᵀ = -hat3 u ∧
      (hat3 u).mulVec v = cross3 u v ∧
      hat3 u * hat3 v - hat3 v * hat3 u = hat3 (cross3 u v)) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A → ∃! u : Fin 3 → ℝ, hat3 u = A) ∧
    -- (3) Rodrigues' rotation formula on SO(3)
    (∀ (u : Fin 3 → ℝ) (θ θ₁ θ₂ : ℝ), u ⬝ᵥ u = 1 →
      (∀ v : Fin 3 → ℝ, (rodrigues u θ).mulVec v =
        Real.cos θ • v + Real.sin θ • cross3 u v + ((1 - Real.cos θ) * (u ⬝ᵥ v)) • u) ∧
      (rodrigues u θ)ᵀ * rodrigues u θ = 1 ∧ (rodrigues u θ).det = 1 ∧
      rodrigues u 0 = 1 ∧
      rodrigues u θ₁ * rodrigues u θ₂ = rodrigues u (θ₁ + θ₂) ∧
      (rodrigues u θ).mulVec u = u ∧
      (rodrigues u θ).trace = 1 + 2 * Real.cos θ) ∧
    -- (4) Unit quaternion S³ → SO(3) double cover & Rodrigues bridge
    (∀ p q : Quat4,
      qNormSq (qMul p q) = qNormSq p * qNormSq q ∧
      quatToMat (qMul p q) = quatToMat p * quatToMat q) ∧
    (∀ q : Quat4, qNormSq q = 1 →
      (quatToMat q)ᵀ * quatToMat q = 1 ∧ (quatToMat q).det = 1 ∧
      (quatToMat q = 1 ↔ q = (1, 0, 0, 0) ∨ q = (-1, 0, 0, 0))) ∧
    (∀ q₁ q₂ : Quat4, qNormSq q₁ = 1 → qNormSq q₂ = 1 →
      (quatToMat q₁ = quatToMat q₂ ↔ q₁ = q₂ ∨ q₁ = qNeg q₂)) ∧
    (∀ (u : Fin 3 → ℝ) (θ : ℝ), u ⬝ᵥ u = 1 →
      quatToMat (Real.cos (θ / 2), Real.sin (θ / 2) * u 0,
        Real.sin (θ / 2) * u 1, Real.sin (θ / 2) * u 2) = rodrigues u θ) := by
  have hconv_cayley : ∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 → IsUnit (1 + Q) →
      let A := A55.cayley Q
      Aᵀ = -A ∧ IsUnit (1 + A) ∧ A55.cayley A = Q ∧ Q.det = 1 := by
    intro n Q hQtQ hU
    have hQQt : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQtQ
    have hUdet : IsUnit (1 + Q).det := (Matrix.isUnit_iff_isUnit_det (1 + Q)).mp hU
    have hinv_r : (1 + Q) * (1 + Q)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + Q) hUdet
    have hinv_l : (1 + Q)⁻¹ * (1 + Q) = 1 := Matrix.nonsing_inv_mul (1 + Q) hUdet
    have hcomm : (1 - Q) * (1 + Q)⁻¹ = (1 + Q)⁻¹ * (1 - Q) := by
      calc (1 - Q) * (1 + Q)⁻¹ = (1 + Q)⁻¹ * ((1 + Q) * (1 - Q)) * (1 + Q)⁻¹ := by
            rw [← Matrix.mul_assoc, hinv_l, Matrix.one_mul]
        _ = (1 + Q)⁻¹ * ((1 - Q) * (1 + Q)) * (1 + Q)⁻¹ := by
            congr 2; noncomm_ring
        _ = (1 + Q)⁻¹ * (1 - Q) := by
            calc (1 + Q)⁻¹ * ((1 - Q) * (1 + Q)) * (1 + Q)⁻¹
              = (1 + Q)⁻¹ * ((1 - Q) * ((1 + Q) * (1 + Q)⁻¹)) := by simp only [Matrix.mul_assoc]
            _ = (1 + Q)⁻¹ * (1 - Q) := by rw [hinv_r, Matrix.mul_one]
    have h1Qt_inv : (1 + Qᵀ)⁻¹ = (1 + Q)⁻¹ * Q := by
      apply Matrix.inv_eq_right_inv
      calc (1 + Qᵀ) * ((1 + Q)⁻¹ * Q)
          = (Qᵀ * (1 + Q)) * ((1 + Q)⁻¹ * Q) := by
            congr 1; rw [Matrix.mul_add, Matrix.mul_one, hQtQ, add_comm]
        _ = Qᵀ * ((1 + Q) * (1 + Q)⁻¹) * Q := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinv_r, Matrix.mul_one, hQtQ]
    have hAskew : (A55.cayley Q)ᵀ = -A55.cayley Q := by
      unfold A55.cayley
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
          Matrix.transpose_one, Matrix.transpose_sub, Matrix.transpose_one, h1Qt_inv,
          Matrix.mul_assoc, show Q * (1 - Qᵀ) = -(1 - Q) by
            rw [Matrix.mul_sub, Matrix.mul_one, hQQt]; abel,
          Matrix.mul_neg, ← hcomm]
    have h1pA : 1 + A55.cayley Q = (2 : ℝ) • (1 + Q)⁻¹ := by
      unfold A55.cayley
      calc 1 + (1 - Q) * (1 + Q)⁻¹
          = (1 + Q) * (1 + Q)⁻¹ + (1 - Q) * (1 + Q)⁻¹ := by rw [hinv_r]
        _ = ((1 + Q) + (1 - Q)) * (1 + Q)⁻¹ := (Matrix.add_mul ..).symm
        _ = (2 : ℝ) • (1 + Q)⁻¹ := by
            have : (1 + Q) + (1 - Q) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
              ext i j; simp [two_mul]
            rw [this, Matrix.smul_mul, Matrix.one_mul]
    have h1mA : 1 - A55.cayley Q = (2 : ℝ) • (Q * (1 + Q)⁻¹) := by
      unfold A55.cayley
      calc 1 - (1 - Q) * (1 + Q)⁻¹
          = (1 + Q) * (1 + Q)⁻¹ - (1 - Q) * (1 + Q)⁻¹ := by rw [hinv_r]
        _ = ((1 + Q) - (1 - Q)) * (1 + Q)⁻¹ := (Matrix.sub_mul ..).symm
        _ = (2 : ℝ) • (Q * (1 + Q)⁻¹) := by
            have : (1 + Q) - (1 - Q) = (2 : ℝ) • Q := by
              ext i j; simp [two_mul]
            rw [this, Matrix.smul_mul]
    have h1pA_inv : (1 + A55.cayley Q)⁻¹ = (2⁻¹ : ℝ) • (1 + Q) := by
      apply Matrix.inv_eq_right_inv
      rw [h1pA, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, hinv_l]
    have hUA : IsUnit (1 + A55.cayley Q) :=
      isUnit_iff_exists_inv.mpr ⟨(2⁻¹ : ℝ) • (1 + Q), by
        rw [h1pA, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, hinv_l]⟩
    have hback : A55.cayley (A55.cayley Q) = Q := by
      change (1 - A55.cayley Q) * (1 + A55.cayley Q)⁻¹ = Q
      rw [h1mA, h1pA_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, Matrix.mul_assoc, hinv_l, Matrix.mul_one]
    have hdet1 : Q.det = 1 := by
      have hdet_num : (1 - A55.cayley Q).det = (1 + A55.cayley Q).det := by
        rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one, hAskew, sub_neg_eq_add]
      have hdet_ne : (1 + A55.cayley Q).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp hUA).ne_zero
      have hdet_b : (A55.cayley (A55.cayley Q)).det = 1 := by
        rw [A55.cayley, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
            hdet_num, mul_inv_cancel₀ hdet_ne]
      rw [hback] at hdet_b; exact hdet_b
    exact ⟨hAskew, hUA, hback, hdet1⟩
  have hhat : ∀ u v : Fin 3 → ℝ,
      (hat3 u)ᵀ = -hat3 u ∧
      (hat3 u).mulVec v = cross3 u v ∧
      hat3 u * hat3 v - hat3 v * hat3 u = hat3 (cross3 u v) := fun u v => by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hat3]
    · funext i; fin_cases i <;> simp [hat3, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [hat3, cross3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hhat_bij : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A → ∃! u : Fin 3 → ℝ, hat3 u = A := by
    intro A hA
    have hent : ∀ i j, A j i = -A i j := fun i j => by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hA; simpa using this
    refine ⟨![A 2 1, A 0 2, A 1 0], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hat3] <;>
        linarith [hent 0 0, hent 1 1, hent 2 2, hent 0 1, hent 0 2, hent 1 2]
    · intro u hu; funext k; fin_cases k
      · have := congrArg (fun M => M 2 1) hu; simpa [hat3] using this
      · have := congrArg (fun M => M 0 2) hu; simpa [hat3] using this
      · have := congrArg (fun M => M 1 0) hu; simpa [hat3] using this
  have hquat_hom := quat_hom_aux
  have hquat_so3 : ∀ q : Quat4, qNormSq q = 1 →
      (quatToMat q)ᵀ * quatToMat q = 1 ∧ (quatToMat q).det = 1 ∧
      (quatToMat q = 1 ↔ q = (1, 0, 0, 0) ∨ q = (-1, 0, 0, 0)) := by
    intro q hq
    have ⟨horth, hdet⟩ := quat_orth_det_aux q hq
    refine ⟨horth, hdet, ⟨?_, ?_⟩⟩
    · intro h1
      have e00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h1
      have e11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h1
      have e22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) h1
      simp only [quatToMat, Matrix.one_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.isValue] at e00 e11 e22
      have hn : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 := hq
      have hx : q.2.1 = 0 := by nlinarith
      have hy : q.2.2.1 = 0 := by nlinarith
      have hz : q.2.2.2 = 0 := by nlinarith
      have hw : q.1 = 1 ∨ q.1 = -1 := sq_eq_one_iff.mp (by nlinarith)
      rcases hw with hw | hw
      · left; rcases q with ⟨w, x, y, z⟩; simp_all
      · right; rcases q with ⟨w, x, y, z⟩; simp_all
    · rintro (rfl | rfl) <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat])
  have hquat_eq : ∀ q₁ q₂ : Quat4, qNormSq q₁ = 1 → qNormSq q₂ = 1 →
      (quatToMat q₁ = quatToMat q₂ ↔ q₁ = q₂ ∨ q₁ = qNeg q₂) := by
    intro q₁ q₂ h1 h2
    let q₂inv : Quat4 := (q₂.1, -q₂.2.1, -q₂.2.2.1, -q₂.2.2.2)
    have hmul_r : qMul q₂ q₂inv = (1, 0, 0, 0) := by
      rcases q₂ with ⟨w, x, y, z⟩; dsimp [qMul, q₂inv]
      have hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := h2
      ext <;> dsimp <;> linarith
    have hmul_inv : qNormSq (qMul q₁ q₂inv) = 1 := by
      have hq2inv : qNormSq q₂inv = 1 := by
        have h2' : q₂.1 ^ 2 + q₂.2.1 ^ 2 + q₂.2.2.1 ^ 2 + q₂.2.2.2 ^ 2 = 1 := h2
        dsimp [qNormSq, q₂inv]; linarith
      rw [(hquat_hom q₁ q₂inv).1, h1, hq2inv, one_mul]
    have hmat_inv : quatToMat q₂inv = (quatToMat q₂)ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat, q₂inv] <;> ring
    have hq2_t : quatToMat q₂ * (quatToMat q₂)ᵀ = 1 := Matrix.mul_eq_one_comm.mp (hquat_so3 q₂ h2).1
    have hq2_l : (quatToMat q₂)ᵀ * quatToMat q₂ = 1 := (hquat_so3 q₂ h2).1
    have hq_assoc : ∀ a b c : Quat4, qMul (qMul a b) c = qMul a (qMul b c) := fun a b c => by
      rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
      simp only [qMul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring⟩
    have hq_one : ∀ a : Quat4, qMul (1, 0, 0, 0) a = a := fun ⟨a1, a2, a3, a4⟩ => by
      simp [qMul]
    have hq_neg : ∀ a : Quat4, qMul (-1, 0, 0, 0) a = qNeg a := fun ⟨a1, a2, a3, a4⟩ => by
      simp [qMul, qNeg]
    have hinv_l : qMul q₂inv q₂ = (1, 0, 0, 0) := by
      rcases q₂ with ⟨w, x, y, z⟩; dsimp [qMul, q₂inv]
      have hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := h2
      ext <;> dsimp <;> linarith
    constructor
    · intro heq
      have hprod1 : quatToMat (qMul q₁ q₂inv) = 1 := by
        rw [(hquat_hom q₁ q₂inv).2, hmat_inv, heq, hq2_t]
      rcases (hquat_so3 _ hmul_inv).2.2.mp hprod1 with hpos | hneg
      · left; calc q₁ = qMul q₁ (1, 0, 0, 0) := by rcases q₁ with ⟨w, x, y, z⟩; simp [qMul]
          _ = qMul q₁ (qMul q₂inv q₂) := by rw [hinv_l]
          _ = qMul (qMul q₁ q₂inv) q₂ := (hq_assoc ..).symm
          _ = q₂ := by rw [hpos, hq_one]
      · right; calc q₁ = qMul q₁ (1, 0, 0, 0) := by rcases q₁ with ⟨w, x, y, z⟩; simp [qMul]
          _ = qMul q₁ (qMul q₂inv q₂) := by rw [hinv_l]
          _ = qMul (qMul q₁ q₂inv) q₂ := (hq_assoc ..).symm
          _ = qNeg q₂ := by rw [hneg, hq_neg]
    · rintro (rfl | rfl)
      · rfl
      · ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat, qNeg] <;> ring
  have hbridge := quat_bridge_aux
  have hrod : ∀ (u : Fin 3 → ℝ) (θ θ₁ θ₂ : ℝ), u ⬝ᵥ u = 1 →
      (∀ v : Fin 3 → ℝ, (rodrigues u θ).mulVec v =
        Real.cos θ • v + Real.sin θ • cross3 u v + ((1 - Real.cos θ) * (u ⬝ᵥ v)) • u) ∧
      (rodrigues u θ)ᵀ * rodrigues u θ = 1 ∧ (rodrigues u θ).det = 1 ∧
      rodrigues u 0 = 1 ∧
      rodrigues u θ₁ * rodrigues u θ₂ = rodrigues u (θ₁ + θ₂) ∧
      (rodrigues u θ).mulVec u = u ∧
      (rodrigues u θ).trace = 1 + 2 * Real.cos θ := by
    intro u θ θ₁ θ₂ hu
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      simp only [dotProduct, Fin.sum_univ_three] at hu; linarith
    have hqnorm : ∀ t : ℝ, qNormSq (Real.cos (t / 2), Real.sin (t / 2) * u 0,
        Real.sin (t / 2) * u 1, Real.sin (t / 2) * u 2) = 1 := fun t => by
      dsimp [qNormSq]; nlinarith [hu_sq, Real.cos_sq_add_sin_sq (t / 2)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; funext i; fin_cases i <;>
        simp only [rodrigues, hat3, cross3, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
          Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> ring
    · rw [← hbridge u θ hu]; exact (hquat_so3 _ (hqnorm θ)).1
    · rw [← hbridge u θ hu]; exact (hquat_so3 _ (hqnorm θ)).2.1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [rodrigues]
    · rw [← hbridge u θ₁ hu, ← hbridge u θ₂ hu, ← hbridge u (θ₁ + θ₂) hu, ← (hquat_hom _ _).2]
      congr 1; simp only [qMul, Prod.mk.injEq]
      have hc : Real.cos ((θ₁ + θ₂) / 2) =
          Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) - Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
        rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.cos_add]
      have hs : Real.sin ((θ₁ + θ₂) / 2) =
          Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2) + Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
        rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.sin_add]
      refine ⟨by rw [hc]; linear_combination -Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * hu_sq, by rw [hs]; ring, by rw [hs]; ring, by rw [hs]; ring⟩
    · funext i; fin_cases i <;>
        simp only [rodrigues, hat3, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
          Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
        first
        | linear_combination (1 - Real.cos θ) * u 0 * hu_sq
        | linear_combination (1 - Real.cos θ) * u 1 * hu_sq
        | linear_combination (1 - Real.cos θ) * u 2 * hu_sq
    · simp only [rodrigues, hat3, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_eq, Matrix.vecMulVec_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.isValue]
      linear_combination (1 - Real.cos θ) * hu_sq
  exact ⟨hconv_cayley, hhat, hhat_bij, hrod, hquat_hom, hquat_so3, hquat_eq, hbridge⟩

/-! ### Section 3: Stiefel & Grassmannian Manifold Geometry -/

/-- Frobenius inner product `⟪A, B⟫_F = tr(Aᵀ B)`. -/
def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Squared Frobenius norm `‖A‖_F² = tr(Aᵀ A)`. -/
def frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  frobInner A A

/-- Stiefel manifold `St(n, p) = {U ∈ ℝ^{n×p} | Uᵀ U = I_p}`. -/
def IsStiefel {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  Uᵀ * U = 1

/-- Stiefel tangent space `T_U St(n, p) = {Z | Uᵀ Z + Zᵀ U = 0}`. -/
def IsStiefelTan {n p : ℕ} (U Z : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  Uᵀ * Z + Zᵀ * U = 0

/-- Symmetric part `sym(M) = ½ (M + Mᵀ)`. -/
noncomputable def symPart {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Canonical Frobenius orthogonal projection onto `T_U St(n, p)`. -/
noncomputable def stiefelProj {n p : ℕ} (U G : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  G - U * symPart (Uᵀ * G)

/-- Squared Grassmannian chordal (projection-Frobenius) distance `½ ‖U Uᵀ - V Vᵀ‖_F²`. -/
noncomputable def grassDistSq {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq (U * Uᵀ - V * Vᵀ)

private lemma frobInner_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ r : Fin m, ∑ c : Fin n, A r c * B r c := by
  unfold frobInner Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma frobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq, frobInner_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma frobNormSq_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq, frobInner_eq_sum]
  constructor
  · intro h; ext r c
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j))).mp h r (Finset.mem_univ r)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_self_nonneg (A r j))).mp hr c (Finset.mem_univ c)
    exact mul_self_eq_zero.mp hc
  · rintro rfl; simp

/-- **Theorem 3 (`A56` / `A-20` — Cross-Pillar `A56 × C01`): Stiefel & Grassmannian Manifold
Geometry** — tangent projection, rectangular polar Procrustes optimality, `O(p)` gauge equivalence,
exact chordal metric & triangle inequality, and vertical-horizontal splitting of `T_U St(n, p)`. -/
theorem stiefel_and_grassmannian_geometry :
    -- (1) Canonical projection onto T_U St(n, p)
    (∀ {n p : ℕ} (U G H Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U →
      IsStiefelTan U (stiefelProj U G) ∧
      stiefelProj U (stiefelProj U G) = stiefelProj U G ∧
      frobInner (stiefelProj U G) H = frobInner G (stiefelProj U H) ∧
      (IsStiefelTan U Z →
        frobInner (G - stiefelProj U G) Z = 0 ∧
        frobInner G Z = frobInner (stiefelProj U G) Z) ∧
      frobNormSq G = frobNormSq (stiefelProj U G) + frobNormSq (G - stiefelProj U G)) ∧
    -- (2) Rectangular Stiefel Polar / Procrustes optimality (unique when S SPD)
    (∀ {n p : ℕ} (Q W : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin p) (Fin p) ℝ),
      IsStiefel Q → IsStiefel W → S.IsHermitian →
      (∀ v : Fin p → ℝ, 0 ≤ v ⬝ᵥ S.mulVec v) →
      frobNormSq (Q - Q * S) ≤ frobNormSq (W - Q * S) ∧
      ((∀ v : Fin p → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) →
        (frobNormSq (Q - Q * S) = frobNormSq (W - Q * S) ↔ W = Q))) ∧
    -- (3) Grassmannian O(p) gauge equivalence & projection-Frobenius (chordal) metric
    (∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      Rᵀ * R = 1 → (U * R) * (U * R)ᵀ = U * Uᵀ) ∧
    (∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V →
      (U * Uᵀ = V * Vᵀ ↔ ∃ R : Matrix (Fin p) (Fin p) ℝ, Rᵀ * R = 1 ∧ V = U * R)) ∧
    (∀ {n p : ℕ} (U V W : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V → IsStiefel W →
      grassDistSq U V = (p : ℝ) - frobNormSq (Uᵀ * V) ∧
      0 ≤ grassDistSq U V ∧ grassDistSq U V ≤ (p : ℝ) ∧
      (grassDistSq U V = 0 ↔ U * Uᵀ = V * Vᵀ) ∧
      (grassDistSq U V = (p : ℝ) ↔ Uᵀ * V = 0) ∧
      Real.sqrt (grassDistSq U W) ≤ Real.sqrt (grassDistSq U V) + Real.sqrt (grassDistSq V W)) ∧
    -- (4) Cross-pillar A56 × C01 vertical-horizontal splitting of T_U St(n, p)
    (∀ {n p : ℕ} (U Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefelTan U Z →
      let Vpart := U * (Uᵀ * Z)
      let Hpart := Z - Vpart
      Z = Vpart + Hpart ∧ (Uᵀ * Z)ᵀ = -(Uᵀ * Z) ∧ Uᵀ * Hpart = 0 ∧
      frobInner Vpart Hpart = 0) := by
  have hproj : ∀ {n p : ℕ} (U G H Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U →
      IsStiefelTan U (stiefelProj U G) ∧
      stiefelProj U (stiefelProj U G) = stiefelProj U G ∧
      frobInner (stiefelProj U G) H = frobInner G (stiefelProj U H) ∧
      (IsStiefelTan U Z →
        frobInner (G - stiefelProj U G) Z = 0 ∧
        frobInner G Z = frobInner (stiefelProj U G) Z) ∧
      frobNormSq G = frobNormSq (stiefelProj U G) + frobNormSq (G - stiefelProj U G) := by
    intro n p U G H Z hU
    have hsym_t : ∀ M : Matrix (Fin p) (Fin p) ℝ, (symPart M)ᵀ = symPart M := fun M => by
      simp [symPart, Matrix.transpose_smul, Matrix.transpose_add, add_comm]
    have hUtP : Uᵀ * stiefelProj U G = Uᵀ * G - symPart (Uᵀ * G) := by
      unfold stiefelProj; rw [Matrix.mul_sub, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have htan : IsStiefelTan U (stiefelProj U G) := by
      unfold IsStiefelTan
      have : (stiefelProj U G)ᵀ * U = (Uᵀ * stiefelProj U G)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [this, hUtP, Matrix.transpose_sub, hsym_t]
      simp [symPart]; ext i j; simp; ring
    have hsym_skew : ∀ M : Matrix (Fin p) (Fin p) ℝ, symPart (M - symPart M) = 0 := fun M => by
      ext i j; simp [symPart]; ring
    have hidemp : stiefelProj U (stiefelProj U G) = stiefelProj U G := by
      change stiefelProj U G - U * symPart (Uᵀ * stiefelProj U G) = stiefelProj U G
      rw [hUtP, hsym_skew, Matrix.mul_zero, sub_zero]
    have hself : frobInner (stiefelProj U G) H = frobInner G (stiefelProj U H) := by
      unfold frobInner stiefelProj
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub]
      congr 1
      rw [Matrix.transpose_mul, hsym_t, Matrix.mul_assoc, Matrix.trace_mul_comm (symPart (Uᵀ * G))]
      have : (Gᵀ * (U * symPart (Uᵀ * H))).trace = (symPart (Uᵀ * G) * (Uᵀ * H)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Gᵀ * U)]
        have htr : ∀ A B : Matrix (Fin p) (Fin p) ℝ, (symPart A * B).trace = (A * symPart B).trace := by
          intro A B; unfold symPart
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
              Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
              show (Aᵀ * B).trace = (Bᵀ * A).trace by
                rw [← Matrix.trace_transpose (Aᵀ * B), Matrix.transpose_mul, Matrix.transpose_transpose],
              Matrix.trace_mul_comm Bᵀ A]
        have : (symPart (Uᵀ * H) * (Gᵀ * U)).trace = (symPart (Uᵀ * G) * (Uᵀ * H)).trace := by
          calc (symPart (Uᵀ * H) * (Gᵀ * U)).trace
              = (symPart (Uᵀ * H) * (Uᵀ * G)ᵀ).trace := by
                rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            _ = (Uᵀ * H * symPart (Uᵀ * G)ᵀ).trace := htr _ _
            _ = (symPart (Uᵀ * G) * (Uᵀ * H)).trace := by
                rw [Matrix.trace_mul_comm]; congr 1; congr 1; ext i j; simp [symPart]; ring
        exact this
      rw [this, Matrix.trace_mul_comm]
    have horth : IsStiefelTan U Z → frobInner (G - stiefelProj U G) Z = 0 := fun hZ => by
      have hdiff : G - stiefelProj U G = U * symPart (Uᵀ * G) := by simp [stiefelProj]
      rw [hdiff]; unfold frobInner
      rw [Matrix.transpose_mul, hsym_t, Matrix.mul_assoc]
      set S := symPart (Uᵀ * G); set M := Uᵀ * Z
      have hMt : Mᵀ = -M := by
        have := congrArg (fun X => X - Zᵀ * U) hZ
        simp only [zero_sub] at this
        have hMt' : Zᵀ * U = Mᵀ := by dsimp [M]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        ext i j; have h1 := congrArg (fun X => X i j) hZ; have h2 := congrArg (fun X => X i j) hMt'; simp at h1 h2 ⊢; linarith
      have htr : (S * M).trace = -(S * M).trace := by
        calc (S * M).trace = (S * M)ᵀ.trace := (Matrix.trace_transpose _).symm
          _ = (Mᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
          _ = (-M * S).trace := by rw [hMt, hsym_t]
          _ = -(M * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
          _ = -(S * M).trace := by rw [Matrix.trace_mul_comm]
      linarith
    have hpyth : frobNormSq G = frobNormSq (stiefelProj U G) + frobNormSq (G - stiefelProj U G) := by
      have h0 : frobInner (G - stiefelProj U G) (stiefelProj U G) = 0 :=
        (by
          have hdiff : G - stiefelProj U G = U * symPart (Uᵀ * G) := by simp [stiefelProj]
          rw [hdiff]; unfold frobInner
          rw [Matrix.transpose_mul, hsym_t, Matrix.mul_assoc]
          set S := symPart (Uᵀ * G); set M := Uᵀ * stiefelProj U G
          have hMt : Mᵀ = -M := by
            have : Mᵀ = (stiefelProj U G)ᵀ * U := by
              dsimp [M]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            rw [this]; have := htan; unfold IsStiefelTan at this
            ext i j; have := congrArg (fun X => X i j) this; simp at this ⊢; linarith
          have htr : (S * M).trace = -(S * M).trace := by
            calc (S * M).trace = (S * M)ᵀ.trace := (Matrix.trace_transpose _).symm
              _ = (Mᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
              _ = (-M * S).trace := by rw [hMt, hsym_t]
              _ = -(M * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
              _ = -(S * M).trace := by rw [Matrix.trace_mul_comm]
          linarith)
      have hsplit : G = stiefelProj U G + (G - stiefelProj U G) := by abel
      calc frobNormSq G = frobInner (stiefelProj U G + (G - stiefelProj U G))
              (stiefelProj U G + (G - stiefelProj U G)) := by rw [← hsplit]; rfl
        _ = frobNormSq (stiefelProj U G) + frobNormSq (G - stiefelProj U G) +
            2 * frobInner (G - stiefelProj U G) (stiefelProj U G) := by
            unfold frobNormSq frobInner
            rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
                Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
            have hsym_f : ((stiefelProj U G)ᵀ * (G - stiefelProj U G)).trace =
                ((G - stiefelProj U G)ᵀ * stiefelProj U G).trace := by
              rw [← Matrix.trace_transpose ((stiefelProj U G)ᵀ * (G - stiefelProj U G)),
                  Matrix.transpose_mul, Matrix.transpose_transpose]
            linarith
        _ = _ := by rw [h0]; ring
    exact ⟨htan, hidemp, hself, fun hZ => ⟨horth hZ, by
      have : frobInner G Z - frobInner (stiefelProj U G) Z = frobInner (G - stiefelProj U G) Z := by
        unfold frobInner; rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
      linarith [horth hZ]⟩, hpyth⟩
  have hproc : ∀ {n p : ℕ} (Q W : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin p) (Fin p) ℝ),
      IsStiefel Q → IsStiefel W → S.IsHermitian →
      (∀ v : Fin p → ℝ, 0 ≤ v ⬝ᵥ S.mulVec v) →
      frobNormSq (Q - Q * S) ≤ frobNormSq (W - Q * S) ∧
      ((∀ v : Fin p → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) →
        (frobNormSq (Q - Q * S) = frobNormSq (W - Q * S) ↔ W = Q)) := by
    intro n p Q W S hQ hW hS hpsd
    have hdiff : frobNormSq (W - Q * S) - frobNormSq (Q - Q * S) =
        2 * (((1 : Matrix (Fin p) (Fin p) ℝ) - Wᵀ * Q) * S).trace := by
      unfold frobNormSq frobInner
      rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_sub, Matrix.trace_sub, hW, hQ,
          Matrix.transpose_mul, Matrix.mul_assoc,
          show (Wᵀ * (Q * S)).trace = (Wᵀ * Q * S).trace by rw [Matrix.mul_assoc],
          show (Sᵀ * (Qᵀ * W)).trace = (Wᵀ * Q * S).trace by
            rw [← Matrix.trace_transpose (Sᵀ * (Qᵀ * W)), Matrix.transpose_mul,
                Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
                Matrix.mul_assoc],
          show (Qᵀ * (Q * S)).trace = S.trace by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul],
          show (Sᵀ * Qᵀ * Q).trace = S.trace by
            rw [Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.trace_transpose],
          Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
      ring
    let U : Matrix (Fin p) (Fin p) ℝ := (hS.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    have hUtU : Uᵀ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.prop
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
      exact this
    have hUUt : U * Uᵀ = 1 := Matrix.mul_eq_one_comm.mp hUtU
    have hspec : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := by
      simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
        RCLike.ofReal_real_eq_id] using hS.spectral_theorem
    have htr_eq : (((1 : Matrix (Fin p) (Fin p) ℝ) - Wᵀ * Q) * S).trace =
        (1 / 2 : ℝ) * ∑ i : Fin p, hS.eigenvalues i *
          ∑ r : Fin n, ((W * U) r i - (Q * U) r i) ^ 2 := by
      have h1 : (((1 : Matrix (Fin p) (Fin p) ℝ) - Wᵀ * Q) * S).trace =
          ∑ i : Fin p, hS.eigenvalues i * ((1 : Matrix (Fin p) (Fin p) ℝ) - (W * U)ᵀ * (Q * U)) i i := by
        conv_lhs => rw [hspec]
        rw [show ((1 : Matrix (Fin p) (Fin p) ℝ) - Wᵀ * Q) * (U * Matrix.diagonal hS.eigenvalues * Uᵀ) =
              (((1 - Wᵀ * Q) * U) * Matrix.diagonal hS.eigenvalues) * Uᵀ by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc Uᵀ,
            show Uᵀ * ((1 - Wᵀ * Q) * U) = 1 - (W * U)ᵀ * (Q * U) by
              rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUtU, Matrix.transpose_mul]
              simp [Matrix.mul_assoc]]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hWUi : ∑ r : Fin n, (W * U) r i ^ 2 = 1 := by
        have hWU : (W * U)ᵀ * (W * U) = 1 := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hW, Matrix.one_mul, hUtU]
        have := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i i) hWU
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
        simpa [sq] using this
      have hQUi : ∑ r : Fin n, (Q * U) r i ^ 2 = 1 := by
        have hQU : (Q * U)ᵀ * (Q * U) = 1 := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, hUtU]
        have := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i i) hQU
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
        simpa [sq] using this
      have hsq : ∑ r : Fin n, ((W * U) r i - (Q * U) r i) ^ 2 =
          2 - 2 * ((W * U)ᵀ * (Q * U)) i i := by
        calc ∑ r : Fin n, ((W * U) r i - (Q * U) r i) ^ 2
            = (∑ r : Fin n, (W * U) r i ^ 2) + (∑ r : Fin n, (Q * U) r i ^ 2) -
              2 * ∑ r : Fin n, (W * U) r i * (Q * U) r i := by
              calc _ = ∑ r : Fin n, ((W * U) r i ^ 2 + (Q * U) r i ^ 2 -
                      2 * ((W * U) r i * (Q * U) r i)) := Finset.sum_congr rfl fun _ _ => by ring
                _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 2 - 2 * ((W * U)ᵀ * (Q * U)) i i := by
              rw [hWUi, hQUi]; simp only [Matrix.mul_apply, Matrix.transpose_apply]; ring
      rw [hsq]; simp only [Matrix.sub_apply, Matrix.one_apply_eq]; ring
    have heig_nn : ∀ i : Fin p, 0 ≤ hS.eigenvalues i := fun i => by
      have hMv := hS.mulVec_eigenvectorBasis i
      have hnn := hpsd (hS.eigenvectorBasis i)
      rw [hMv, dotProduct_smul, smul_eq_mul] at hnn
      have hnorm : (hS.eigenvectorBasis i : Fin p → ℝ) ⬝ᵥ (hS.eigenvectorBasis i : Fin p → ℝ) = 1 := by
        have h := hS.eigenvectorBasis.orthonormal.1 i
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
        simpa [dotProduct, sq] using h
      rw [hnorm, mul_one] at hnn; exact hnn
    have hgap : frobNormSq (W - Q * S) - frobNormSq (Q - Q * S) =
        ∑ i : Fin p, hS.eigenvalues i * ∑ r : Fin n, ((W * U) r i - (Q * U) r i) ^ 2 := by
      rw [hdiff, htr_eq]; ring
    have hle : frobNormSq (Q - Q * S) ≤ frobNormSq (W - Q * S) := by
      have : 0 ≤ ∑ i : Fin p, hS.eigenvalues i * ∑ r : Fin n, ((W * U) r i - (Q * U) r i) ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (heig_nn i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    refine ⟨hle, fun hpd => ⟨?_, fun h => by rw [h]⟩⟩
    intro heq
    have hsum0 : ∑ i : Fin p, hS.eigenvalues i * ∑ r : Fin n, ((W * U) r i - (Q * U) r i) ^ 2 = 0 := by
      linarith [hgap, heq]
    have hWU_eq : W * U = Q * U := by
      ext r i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (heig_nn j) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).mp
        hsum0 i (Finset.mem_univ i)
      have heig_pos : 0 < hS.eigenvalues i := by
        have hMv := hS.mulVec_eigenvectorBasis i
        have hvne : (hS.eigenvectorBasis i : Fin p → ℝ) ≠ 0 := fun h0 => by
          have := hS.eigenvectorBasis.orthonormal.1 i
          have h0' : hS.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
          simp [h0'] at this
        have hpos := hpd (hS.eigenvectorBasis i) hvne
        rw [hMv, dotProduct_smul, smul_eq_mul] at hpos
        have hnorm : (hS.eigenvectorBasis i : Fin p → ℝ) ⬝ᵥ (hS.eigenvectorBasis i : Fin p → ℝ) = 1 := by
          have h := hS.eigenvectorBasis.orthonormal.1 i
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
          simpa [dotProduct, sq] using h
        rw [hnorm, mul_one] at hpos; exact hpos
      have hrow0 : ∑ r' : Fin n, ((W * U) r' i - (Q * U) r' i) ^ 2 = 0 :=
        (mul_eq_zero.mp hi).resolve_left heig_pos.ne'
      have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => sq_nonneg _)).mp
        hrow0 r (Finset.mem_univ r)
      nlinarith
    calc W = (W * U) * Uᵀ := by rw [Matrix.mul_assoc, hUUt, Matrix.mul_one]
      _ = (Q * U) * Uᵀ := by rw [hWU_eq]
      _ = Q := by rw [Matrix.mul_assoc, hUUt, Matrix.mul_one]
  have hgauge_f : ∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      Rᵀ * R = 1 → (U * R) * (U * R)ᵀ = U * Uᵀ := fun U _ R hR => by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R,
        Matrix.mul_eq_one_comm.mp hR, Matrix.one_mul]
  have hgauge_iff : ∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V →
      (U * Uᵀ = V * Vᵀ ↔ ∃ R : Matrix (Fin p) (Fin p) ℝ, Rᵀ * R = 1 ∧ V = U * R) := by
    intro n p U V hU hV
    constructor
    · intro h
      refine ⟨Uᵀ * V, ?_, ?_⟩
      · calc (Uᵀ * V)ᵀ * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
          _ = Vᵀ * (V * Vᵀ) * V := by rw [h]
          _ = (Vᵀ * V) * (Vᵀ * V) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hV, Matrix.mul_one]
      · calc V = V * (Vᵀ * V) := by rw [hV, Matrix.mul_one]
          _ = (V * Vᵀ) * V := (Matrix.mul_assoc ..).symm
          _ = (U * Uᵀ) * V := by rw [h]
          _ = U * (Uᵀ * V) := Matrix.mul_assoc ..
    · rintro ⟨R, hR, rfl⟩; exact (hgauge_f U U R hR).symm
  have hgrass : ∀ {n p : ℕ} (U V W : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V → IsStiefel W →
      grassDistSq U V = (p : ℝ) - frobNormSq (Uᵀ * V) ∧
      0 ≤ grassDistSq U V ∧ grassDistSq U V ≤ (p : ℝ) ∧
      (grassDistSq U V = 0 ↔ U * Uᵀ = V * Vᵀ) ∧
      (grassDistSq U V = (p : ℝ) ↔ Uᵀ * V = 0) ∧
      Real.sqrt (grassDistSq U W) ≤ Real.sqrt (grassDistSq U V) + Real.sqrt (grassDistSq V W) := by
    intro n p U V W hU hV _
    have htr_proj : ∀ A : Matrix (Fin n) (Fin p) ℝ, IsStiefel A → frobNormSq (A * Aᵀ) = (p : ℝ) := by
      intro A hA; unfold frobNormSq frobInner
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Aᵀ A, hA, Matrix.one_mul, Matrix.trace_mul_comm, hA, Matrix.trace_one]
      simp
    have hcross : frobInner (U * Uᵀ) (V * Vᵀ) = frobNormSq (Uᵀ * V) := by
      simp only [frobInner, frobNormSq]
      rw [Matrix.transpose_mul U Uᵀ, Matrix.transpose_transpose,
          show U * Uᵀ * (V * Vᵀ) = U * (Uᵀ * V) * Vᵀ by simp [Matrix.mul_assoc],
          Matrix.trace_mul_comm _ Vᵀ, ← Matrix.mul_assoc]
      rw [Matrix.transpose_mul Uᵀ V, Matrix.transpose_transpose]
    have hEq : grassDistSq U V = (p : ℝ) - frobNormSq (Uᵀ * V) := by
      unfold grassDistSq frobNormSq frobInner
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      have h1 : ((U * Uᵀ)ᵀ * (U * Uᵀ)).trace = (p : ℝ) := htr_proj U hU
      have h2 : ((V * Vᵀ)ᵀ * (V * Vᵀ)).trace = (p : ℝ) := htr_proj V hV
      have h3 : ((U * Uᵀ)ᵀ * (V * Vᵀ)).trace = frobNormSq (Uᵀ * V) := hcross
      have h4 : ((V * Vᵀ)ᵀ * (U * Uᵀ)).trace = frobNormSq (Uᵀ * V) := by
        rw [← Matrix.trace_transpose ((V * Vᵀ)ᵀ * (U * Uᵀ)), Matrix.transpose_mul,
            Matrix.transpose_transpose]; exact h3
      rw [show (1 / 2 : ℝ) * (((U * Uᵀ)ᵀ * (U * Uᵀ)).trace - ((U * Uᵀ)ᵀ * (V * Vᵀ)).trace -
        (((V * Vᵀ)ᵀ * (U * Uᵀ)).trace - ((V * Vᵀ)ᵀ * (V * Vᵀ)).trace)) =
          (p : ℝ) - frobNormSq (Uᵀ * V) by linarith [h1, h2, h3, h4]]; rfl
    have hnn : 0 ≤ grassDistSq U V := mul_nonneg (by norm_num) (frobNormSq_nonneg _)
    have hle_p : grassDistSq U V ≤ (p : ℝ) := by linarith [hEq, frobNormSq_nonneg (Uᵀ * V)]
    have h0_iff : grassDistSq U V = 0 ↔ U * Uᵀ = V * Vᵀ := by
      rw [grassDistSq, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
          frobNormSq_eq_zero_iff, sub_eq_zero]
    have hp_iff : grassDistSq U V = (p : ℝ) ↔ Uᵀ * V = 0 := by
      rw [hEq, show (p : ℝ) - frobNormSq (Uᵀ * V) = (p : ℝ) ↔ frobNormSq (Uᵀ * V) = 0 by
        constructor <;> intro h <;> linarith, frobNormSq_eq_zero_iff]
    have htri : Real.sqrt (grassDistSq U W) ≤
        Real.sqrt (grassDistSq U V) + Real.sqrt (grassDistSq V W) := by
      have hfrob_tri : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
          Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
        intro A B
        have hcs : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
          rw [frobInner_eq_sum, frobNormSq, frobNormSq, frobInner_eq_sum, frobInner_eq_sum]
          simpa only [Fintype.sum_prod_type, sq] using
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
              (fun p => A p.1 p.2) (fun p => B p.1 p.2)
        have hdot : frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
          rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
          nlinarith [hcs, Real.sq_sqrt (mul_nonneg (frobNormSq_nonneg A) (frobNormSq_nonneg B)),
            Real.sqrt_nonneg (frobNormSq A * frobNormSq B)]
        have hexp : frobNormSq (A + B) = frobNormSq A + frobNormSq B + 2 * frobInner A B := by
          unfold frobNormSq frobInner
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
              Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
              show (Bᵀ * A).trace = (Aᵀ * B).trace by
                rw [← Matrix.trace_transpose (Bᵀ * A), Matrix.transpose_mul, Matrix.transpose_transpose]]
          ring
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [add_sq, Real.sq_sqrt (frobNormSq_nonneg A), Real.sq_sqrt (frobNormSq_nonneg B)]
          linarith [hexp, hdot]⟩
      unfold grassDistSq
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_add,
          show U * Uᵀ - W * Wᵀ = (U * Uᵀ - V * Vᵀ) + (V * Vᵀ - W * Wᵀ) by abel]
      exact mul_le_mul_of_nonneg_left (hfrob_tri _ _) (Real.sqrt_nonneg _)
    exact ⟨hEq, hnn, hle_p, h0_iff, hp_iff, htri⟩
  have hsplit : ∀ {n p : ℕ} (U Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefelTan U Z →
      let Vpart := U * (Uᵀ * Z)
      let Hpart := Z - Vpart
      Z = Vpart + Hpart ∧ (Uᵀ * Z)ᵀ = -(Uᵀ * Z) ∧ Uᵀ * Hpart = 0 ∧
      frobInner Vpart Hpart = 0 := by
    intro n p U Z hU hZ
    have hskew : (Uᵀ * Z)ᵀ = -(Uᵀ * Z) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      ext i j; have := congrArg (fun X => X i j) hZ; simp at this ⊢; linarith
    have hUhor : Uᵀ * (Z - U * (Uᵀ * Z)) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
    have horth : frobInner (U * (Uᵀ * Z)) (Z - U * (Uᵀ * Z)) = 0 := by
      unfold frobInner
      rw [Matrix.transpose_mul, hskew, Matrix.mul_assoc, hUhor, Matrix.mul_zero, Matrix.trace_zero]
    exact ⟨by abel, hskew, hUhor, horth⟩
  exact ⟨hproj, hproc, hgauge_f, hgauge_iff, hgrass, hsplit⟩

/-! ### Section 4: Chebyshev Monic Minimax, Exterior Growth & Christoffel–Darboux -/

/-- Chebyshev polynomials of the first kind `T_n ∈ ℝ[X]`. -/
noncomputable def chebT : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebT (n + 1) - chebT n

/-- General monic orthogonal polynomial sequence from three-term recurrence `(α, β)`. -/
noncomputable def orthPoly (α β : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (α 0)
  | k + 2 => (Polynomial.X - Polynomial.C (α (k + 1))) * orthPoly α β (k + 1) -
      Polynomial.C (β (k + 1)) * orthPoly α β k

/-- Squared norms `h_0 = h0, h_{k+1} = β_{k+1} h_k`. -/
def orthNorm (h0 : ℝ) (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => h0
  | k + 1 => β (k + 1) * orthNorm h0 β k

private lemma chebT_eval_cos : ∀ n : ℕ, ∀ θ : ℝ,
    (chebT n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, _ => by simp [chebT]
  | 1, _ => by simp [chebT]
  | n + 2, θ => by
    simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebT_eval_cos (n + 1) θ, chebT_eval_cos n θ]
    have h1 : Real.cos (((n + 2 : ℕ) : ℝ) * θ) + Real.cos ((n : ℝ) * θ) =
        2 * Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
      rw [show ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
          show (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
          Real.cos_add, Real.cos_sub]; ring
    linarith

private lemma chebT_eval_cosh : ∀ n : ℕ, ∀ t : ℝ,
    (chebT n).eval (Real.cosh t) = Real.cosh ((n : ℝ) * t)
  | 0, _ => by simp [chebT]
  | 1, _ => by simp [chebT]
  | n + 2, t => by
    simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebT_eval_cosh (n + 1) t, chebT_eval_cosh n t]
    have h1 : Real.cosh (((n + 2 : ℕ) : ℝ) * t) + Real.cosh ((n : ℝ) * t) =
        2 * Real.cosh (((n + 1 : ℕ) : ℝ) * t) * Real.cosh t := by
      rw [show ((n + 2 : ℕ) : ℝ) * t = ((n + 1 : ℕ) : ℝ) * t + t by push_cast; ring,
          show (n : ℝ) * t = ((n + 1 : ℕ) : ℝ) * t - t by push_cast; ring,
          Real.cosh_add, Real.cosh_sub]; ring
    linarith

private lemma chebT_eval_neg : ∀ n : ℕ, ∀ x : ℝ,
    (chebT n).eval (-x) = (-1 : ℝ) ^ n * (chebT n).eval x
  | 0, _ => by simp [chebT]
  | 1, _ => by simp [chebT]
  | n + 2, x => by
    simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, chebT_eval_neg (n + 1) x, chebT_eval_neg n x]
    ring

private lemma chebT_deg_lc : ∀ n : ℕ, 1 ≤ n →
    (chebT n).natDegree = n ∧ (chebT n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp [chebT]
    | 2 =>
      have heq : chebT 2 = Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1 := by
        show 2 * Polynomial.X * Polynomial.X - 1 = Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1
        rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]; ring
      rw [heq]
      have hd : (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 - 1).natDegree = 2 := by
        compute_degree!
      refine ⟨hd, ?_⟩
      rw [Polynomial.leadingCoeff, hd]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      have h2X : (2 * Polynomial.X : Polynomial ℝ) = Polynomial.C (2 : ℝ) * Polynomial.X := by
        rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
      have hlcA : (2 * Polynomial.X : Polynomial ℝ).leadingCoeff * (chebT (k + 2)).leadingCoeff ≠ 0 := by
        rw [h2X, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, h1.2]; positivity
      have hdegA : (2 * Polynomial.X * chebT (k + 2)).natDegree = k + 3 := by
        rw [Polynomial.natDegree_mul' hlcA, h2X,
            Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), Polynomial.natDegree_X, h1.1]; omega
      have hlt : (chebT (k + 1)).natDegree < (2 * Polynomial.X * chebT (k + 2)).natDegree := by
        omega
      have hdeg : (chebT (k + 3)).natDegree = k + 3 := by
        show (2 * Polynomial.X * chebT (k + 2) - chebT (k + 1)).natDegree = k + 3
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdegA]
      have hlc : (chebT (k + 3)).leadingCoeff = (2 : ℝ) ^ (k + 2) := by
        show (2 * Polynomial.X * chebT (k + 2) - chebT (k + 1)).leadingCoeff = (2 : ℝ) ^ (k + 2)
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
            Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_zero,
            ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, h2X,
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X,
            h1.2, show k + 2 - 1 = k + 1 by omega]; ring
      exact ⟨hdeg, hlc⟩

private lemma prod_X_sub_C_pow_dvd {q : Polynomial ℝ} (S : Finset ℝ) (m : ℝ → ℕ)
    (hdvd : ∀ r ∈ S, (Polynomial.X - Polynomial.C r) ^ m r ∣ q) :
    ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ m r ∣ q := by
  classical
  refine Finset.prod_dvd_of_coprime ?_ hdvd
  intro r₁ _ r₂ _ hne
  have hcop : IsCoprime (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₂) :=
    ⟨Polynomial.C ((r₂ - r₁)⁻¹), -Polynomial.C ((r₂ - r₁)⁻¹), by
      have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      calc Polynomial.C ((r₂ - r₁)⁻¹) * (Polynomial.X - Polynomial.C r₁) +
              (-Polynomial.C ((r₂ - r₁)⁻¹)) * (Polynomial.X - Polynomial.C r₂)
          = Polynomial.C ((r₂ - r₁)⁻¹) * Polynomial.C (r₂ - r₁) := by
            simp only [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsub, map_one]⟩
  exact hcop.pow

private lemma sum_mult_le_natDegree {q : Polynomial ℝ} (hq : q ≠ 0) (S : Finset ℝ) (m : ℝ → ℕ)
    (hdvd : ∀ r ∈ S, (Polynomial.X - Polynomial.C r) ^ m r ∣ q) :
    ∑ r ∈ S, m r ≤ q.natDegree := by
  have hpdvd := prod_X_sub_C_pow_dvd S m hdvd
  have hdeg_le := Polynomial.natDegree_le_of_dvd hpdvd hq
  have hprod_deg : (∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ m r).natDegree = ∑ r ∈ S, m r := by
    rw [Polynomial.natDegree_prod _ _ (fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r))]
    exact Finset.sum_congr rfl fun r _ => by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  omega

private lemma sq_dvd_of_eval_deriv_zero {q : Polynomial ℝ} {r : ℝ}
    (h0 : q.eval r = 0) (h1 : q.derivative.eval r = 0) :
    (Polynomial.X - Polynomial.C r) ^ 2 ∣ q := by
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hd : q.derivative = s + (Polynomial.X - Polynomial.C r) * s.derivative := by
    rw [hs, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
  have hs0 : s.eval r = 0 := by
    have := congrArg (Polynomial.eval r) hd; simp [h1] at this; exact this.symm
  obtain ⟨t, ht⟩ := Polynomial.dvd_iff_isRoot.mpr hs0
  refine ⟨t, ?_⟩; rw [hs, ht]; ring

private lemma ivt_open_root (q : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (hneg : q.eval a * q.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, q.eval r = 0 := by
  have hcont : ContinuousOn (fun x => q.eval x) (Set.Icc a b) := q.continuous.continuousOn
  by_cases ha : q.eval a < 0
  · have hb : 0 < q.eval b := by nlinarith
    obtain ⟨r, ⟨hra, hrb⟩, hr⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hra (fun h => by subst h; linarith),
                lt_of_le_of_ne hrb (fun h => by subst h; linarith)⟩, hr⟩
  · have ha' : 0 < q.eval a := by
      rcases lt_or_eq_of_le (not_lt.mp ha) with h | h
      · exact h
      · exfalso; rw [← h, zero_mul] at hneg; exact lt_irrefl 0 hneg
    have hb : q.eval b < 0 := by nlinarith
    obtain ⟨r, ⟨hra, hrb⟩, hr⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha'.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hra (fun h => by subst h; linarith),
                lt_of_le_of_ne hrb (fun h => by subst h; linarith)⟩, hr⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (`A56` / `A-20`): Chebyshev Monic Minimax Theorem & Uniqueness, Exterior Growth
Extremality, Christoffel–Darboux Orthogonal Polynomials & Discrete Chebyshev–Gauss Orthogonality**. -/
theorem chebyshev_minimax_and_christoffel_darboux :
    -- (1) Chebyshev trigonometric identity, degree, leading coeff, [-1, 1] bound & equioscillation
    (∀ (n : ℕ) (θ : ℝ), (chebT n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (chebT n).natDegree = n ∧ (chebT n).leadingCoeff = (2 : ℝ) ^ (n - 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(chebT n).eval x| ≤ 1) ∧
      (∀ k : ℕ, k ≤ n → (chebT n).eval (Real.cos ((k : ℝ) * Real.pi / n)) = (-1 : ℝ) ^ k)) ∧
    -- (2) Chebyshev Monic Minimax Theorem & strict uniqueness for ALL n ≥ 1
    (∀ (n : ℕ) (p : Polynomial ℝ), 1 ≤ n → p.Monic → p.natDegree = n →
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / (2 : ℝ) ^ (n - 1) ≤ |p.eval x|) ∧
      ((∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 / (2 : ℝ) ^ (n - 1)) →
        p = Polynomial.C (1 / (2 : ℝ) ^ (n - 1)) * chebT n)) ∧
    -- (3) Exterior growth extremality: |p| ≤ 1 on [-1, 1] ⇒ |p(y)| ≤ |T_n(y)| for ALL |y| ≥ 1
    (∀ (n : ℕ) (p : Polynomial ℝ) (y : ℝ), 1 ≤ n → p.natDegree ≤ n →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) → 1 ≤ |y| →
      |p.eval y| ≤ |(chebT n).eval y|) ∧
    -- (4) Exact Christoffel–Darboux & confluent identity + root simplicity
    (∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x y : ℝ),
        (x - y) * ∑ k ∈ Finset.range (n + 1),
            (orthPoly α β k).eval x * (orthPoly α β k).eval y / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).eval x * (orthPoly α β n).eval y -
            (orthPoly α β n).eval x * (orthPoly α β (n + 1)).eval y) / orthNorm h0 β n) ∧
    (∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x : ℝ),
        0 < ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k ∧
        ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).derivative.eval x * (orthPoly α β n).eval x -
            (orthPoly α β n).derivative.eval x * (orthPoly α β (n + 1)).eval x) /
              orthNorm h0 β n ∧
        ((orthPoly α β (n + 1)).eval x = 0 → (orthPoly α β (n + 1)).derivative.eval x ≠ 0)) ∧
    -- (5) Exact discrete Chebyshev–Gauss orthogonality for ALL N ≥ 1 and i, j < N
    (∀ (N i j : ℕ), 1 ≤ N → i < N → j < N →
      ∑ k : Fin N,
        (chebT i).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) *
        (chebT j).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) =
        if i = j then (if i = 0 then (N : ℝ) else (N : ℝ) / 2) else 0) := by
  have hcos_eq : ∀ n k : ℕ, 1 ≤ n →
      (chebT n).eval (Real.cos ((k : ℝ) * Real.pi / n)) = (-1 : ℝ) ^ k := fun n k hn => by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [chebT_eval_cos, mul_div_cancel₀ _ hn_ne, Real.cos_nat_mul_pi]
  have hbound : ∀ n : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(chebT n).eval x| ≤ 1 := fun n x hx => by
    rw [← Real.cos_arccos hx.1 hx.2, chebT_eval_cos]
    exact Real.abs_cos_le_one _
  have hminimax : ∀ (n : ℕ) (p : Polynomial ℝ), 1 ≤ n → p.Monic → p.natDegree = n →
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / (2 : ℝ) ^ (n - 1) ≤ |p.eval x|) ∧
      ((∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 / (2 : ℝ) ^ (n - 1)) →
        p = Polynomial.C (1 / (2 : ℝ) ^ (n - 1)) * chebT n) := by
    intro n p hn hmon hdeg
    set M : ℝ := 1 / (2 : ℝ) ^ (n - 1)
    have hMpos : 0 < M := by positivity
    let z : ℕ → ℝ := fun k => Real.cos (((n - k : ℕ) : ℝ) * Real.pi / n)
    have hz_mem : ∀ k : ℕ, z k ∈ Set.Icc (-1 : ℝ) 1 := fun k =>
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hz_strict : ∀ k : ℕ, k < n → z k < z (k + 1) := fun k hk => by
      dsimp only [z]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      refine Real.strictAntiOn_cos ?_ ?_ ?_
      · exact ⟨by positivity, by
          have : ((n - (k + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - (k + 1) ≤ n)
          rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]⟩
      · exact ⟨by positivity, by
          have : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k ≤ n)
          rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]⟩
      · have hlt : ((n - (k + 1) : ℕ) : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega)
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt Real.pi_pos) hn_pos
    let q : Polynomial ℝ := Polynomial.C M * chebT n - p
    have hq_deg : q.natDegree < n := by
      have hT := chebT_deg_lc n hn
      have hMT_deg : (Polynomial.C M * chebT n).natDegree = n := by
        rw [Polynomial.natDegree_C_mul hMpos.ne', hT.1]
      have hMT_lc : (Polynomial.C M * chebT n).leadingCoeff = 1 := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hT.2]
        dsimp [M]; field_simp
      by_contra hge; push_neg at hge
      have hle_n : q.natDegree ≤ n :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hMT_deg.le hdeg.le)
      have hqn : q.natDegree = n := le_antisymm hle_n hge
      have hc0 : q.coeff n = 0 := by
        dsimp only [q]
        rw [Polynomial.coeff_sub,
            show (Polynomial.C M * chebT n).coeff n = 1 by rw [Polynomial.leadingCoeff, hMT_deg] at hMT_lc; exact hMT_lc,
            show p.coeff n = 1 by rw [← hdeg]; exact hmon.leadingCoeff, sub_self]
      have hqne : q ≠ 0 := fun h0 => by simp [h0] at hqn; omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hqne (by rw [Polynomial.leadingCoeff, hqn, hc0])
    have huniq : (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) → q = 0 := fun hall => by
      by_contra hqne
      let s : ℕ → ℝ := fun k => (-1 : ℝ) ^ (n - k) * q.eval (z k)
      have hs_nn : ∀ k : ℕ, k ≤ n → 0 ≤ s k := fun k hk => by
        dsimp only [s, q]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hcos_eq n (n - k) hn, mul_sub]
        have hsq : (-1 : ℝ) ^ (n - k) * (M * (-1 : ℝ) ^ (n - k)) = M := by
          rw [mul_left_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hsq]
        have hb := abs_le.mp (hall (z k) (hz_mem k))
        rcases neg_one_pow_eq_or ℝ (n - k) with h1 | h1 <;> rw [h1] <;> linarith
      have hT_deriv0 : ∀ k : ℕ, 1 ≤ k → k < n → (chebT n).derivative.eval (z k) = 0 := by
        intro k hk1 hkn
        set t : ℝ := ((n - k : ℕ) : ℝ) * Real.pi / n
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have ht_pos : 0 < t := by
          dsimp [t]; exact div_pos (mul_pos (by exact_mod_cast (by omega : 0 < n - k)) Real.pi_pos) hn_pos
        have ht_lt : t < Real.pi := by
          dsimp [t]; rw [div_lt_iff₀ hn_pos]
          have : ((n - k : ℕ) : ℝ) < n := by exact_mod_cast (by omega)
          nlinarith [Real.pi_pos]
        have hd1 : HasDerivAt (fun θ : ℝ => (chebT n).eval (Real.cos θ))
            ((chebT n).derivative.eval (Real.cos t) * (-Real.sin t)) t :=
          ((chebT n).hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
        have hd2 : HasDerivAt (fun θ : ℝ => Real.cos ((n : ℝ) * θ))
            (-Real.sin ((n : ℝ) * t) * n) t := by
          have := (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t
            ((hasDerivAt_id t).const_mul (n : ℝ))
          simpa [Function.comp_def, mul_one] using this
        have hfun : (fun θ : ℝ => (chebT n).eval (Real.cos θ)) =
            (fun θ : ℝ => Real.cos ((n : ℝ) * θ)) := funext (chebT_eval_cos n)
        rw [hfun] at hd1
        have heq := hd1.unique hd2
        have hsin_nt : Real.sin ((n : ℝ) * t) = 0 := by
          dsimp [t]; rw [mul_div_cancel₀ _ hn_pos.ne', Real.sin_nat_mul_pi]
        rw [hsin_nt, neg_zero, zero_mul] at heq
        exact (mul_eq_zero.mp heq).resolve_right (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt).ne')
      have hsq_dvd_int : ∀ k : ℕ, 1 ≤ k → k < n → s k = 0 →
          (Polynomial.X - Polynomial.C (z k)) ^ 2 ∣ q := by
        intro k hk1 hkn hsk
        have hq0 : q.eval (z k) = 0 :=
          (mul_eq_zero.mp hsk).resolve_left (pow_ne_zero _ (by norm_num))
        have hTval : (chebT n).eval (z k) = (-1 : ℝ) ^ (n - k) := hcos_eq n (n - k) hn
        have hpval : p.eval (z k) = M * (-1 : ℝ) ^ (n - k) := by
          dsimp [q] at hq0; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hTval] at hq0
          linarith
        have hz_oo : z k ∈ Set.Ioo (-1 : ℝ) 1 := by
          have h0 : z 0 < z k := by
            have hz_lt : ∀ a b, a < b → b ≤ n → z a < z b := fun a b hab hbn => by
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
              have hstep : ∀ t, a + t < n → z a < z (a + t + 1) := by
                intro t; induction t with
                | zero => intro h; exact hz_strict a h
                | succ t iht => intro h; exact lt_trans (iht (by omega)) (hz_strict (a + t + 1) h)
              have := hstep d (by omega); rwa [show a + d + 1 = b by omega] at this
            exact hz_lt 0 k (by omega) (by omega)
          have hnn : z k < z n := by
            clear hsk hq0 hpval
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkn
            have : ∀ j, k + j < n → z k < z (k + j + 1) := by
              intro j; induction j with
              | zero => intro h; exact hz_strict k h
              | succ j ih => intro h; exact (ih (by omega)).trans (hz_strict (k + j + 1) h)
            have := this d (by omega)
            rwa [show k + d + 1 = n by omega] at this
          exact ⟨lt_of_le_of_lt (hz_mem 0).1 h0, lt_of_lt_of_le hnn (hz_mem n).2⟩
        have hpd0 : p.derivative.eval (z k) = 0 := by
          rcases neg_one_pow_eq_or ℝ (n - k) with h1 | h1
          · have hmax : IsLocalMax (fun x => p.eval x) (z k) := by
              refine Filter.mem_of_superset (Ioo_mem_nhds hz_oo.1 hz_oo.2) fun x hx => ?_
              change p.eval x ≤ p.eval (z k); rw [hpval, h1, mul_one]; exact (abs_le.mp (hall x ⟨hx.1.le, hx.2.le⟩)).2
            exact hmax.hasDerivAt_eq_zero (p.hasDerivAt (z k))
          · have hmin : IsLocalMin (fun x => p.eval x) (z k) := by
              refine Filter.mem_of_superset (Ioo_mem_nhds hz_oo.1 hz_oo.2) fun x hx => ?_
              change p.eval (z k) ≤ p.eval x; rw [hpval, h1, mul_neg_one]; exact (abs_le.mp (hall x ⟨hx.1.le, hx.2.le⟩)).1
            exact hmin.hasDerivAt_eq_zero (p.hasDerivAt (z k))
        have hqd0 : q.derivative.eval (z k) = 0 := by
          dsimp [q]; simp [Polynomial.derivative_sub, Polynomial.derivative_mul, hT_deriv0 k hk1 hkn, hpd0]
        exact sq_dvd_of_eval_deriv_zero hq0 hqd0
      -- Build exact root Finset S with multiplicities summing to ≥ n!
      let m_fn : ℝ → ℕ := fun r => if q.derivative.eval r = 0 then 2 else 1
      have hbuild : ∀ m : ℕ, m ≤ n →
          ∃ S : Finset ℝ,
            (∀ r ∈ S, r ∈ Set.Icc (z 0) (z m) ∧ (Polynomial.X - Polynomial.C r) ^ m_fn r ∣ q) ∧
            m + (if m < n ∧ s m = 0 then 1 else 0) ≤ ∑ r ∈ S, m_fn r := by
        intro m
        induction m with
        | zero =>
          intro _
          by_cases h0 : s 0 = 0
          · have hq0 : q.eval (z 0) = 0 :=
              (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
            refine ⟨{z 0}, fun r hr => by
              rw [Finset.mem_singleton.mp hr]
              refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
              dsimp [m_fn]; split_ifs with hd
              · exact sq_dvd_of_eval_deriv_zero hq0 hd
              · rw [pow_one]; exact Polynomial.dvd_iff_isRoot.mpr hq0,
              by simp only [h0, and_true, Finset.sum_singleton, zero_add]; dsimp [m_fn]; split_ifs <;> omega⟩
          · exact ⟨∅, fun _ h => (Finset.not_mem_empty _ h).elim, by simp [h0]⟩
        | succ m ih =>
          intro hm1
          obtain ⟨S, hSprop, hSsum⟩ := ih (by omega)
          have hzm : z m < z (m + 1) := hz_strict m (by omega)
          have hmono : ∀ r ∈ S, r ≤ z m := fun r hr => (hSprop r hr).1.2
          have hnotmem : z (m + 1) ∉ S := fun h => by linarith [hmono _ h]
          by_cases hs1 : s (m + 1) = 0
          · have hq1 : q.eval (z (m + 1)) = 0 :=
              (mul_eq_zero.mp hs1).resolve_left (pow_ne_zero _ (by norm_num))
            have hdvd1 : (Polynomial.X - Polynomial.C (z (m + 1))) ^ m_fn (z (m + 1)) ∣ q := by
              by_cases hlt : m + 1 < n
              · have hsq := hsq_dvd_int (m + 1) (by omega) hlt hs1
                have hd0 : q.derivative.eval (z (m + 1)) = 0 := by
                  obtain ⟨t, ht⟩ := hsq
                  rw [ht, Polynomial.derivative_mul, Polynomial.derivative_pow]
                  simp
                simpa [m_fn, hd0] using hsq
              · dsimp [m_fn]; split_ifs with hd
                · exact sq_dvd_of_eval_deriv_zero hq1 hd
                · rw [pow_one]; exact Polynomial.dvd_iff_isRoot.mpr hq1
            have hgain : (if m + 1 < n then 2 else 1) ≤ m_fn (z (m + 1)) := by
              by_cases hlt : m + 1 < n
              · have hsq := hsq_dvd_int (m + 1) (by omega) hlt hs1
                have hd0 : q.derivative.eval (z (m + 1)) = 0 := by
                  obtain ⟨t, ht⟩ := hsq
                  rw [ht, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp
                simp [hlt, m_fn, hd0]
              · simp [hlt, m_fn]; split_ifs <;> omega
            refine ⟨insert (z (m + 1)) S, fun r hr => ?_, ?_⟩
            · rcases Finset.mem_insert.mp hr with rfl | hrS
              · have hz0_le : ∀ t, t ≤ n → z 0 ≤ z t := fun t => by
                    induction t with
                    | zero => intro _; exact le_rfl
                    | succ j ihj => intro hj; exact le_trans (ihj (by omega)) (hz_strict j (by omega)).le
                exact ⟨⟨le_of_lt (lt_of_le_of_lt (hz0_le m (by omega)) hzm), le_rfl⟩, hdvd1⟩
              · exact ⟨⟨(hSprop r hrS).1.1, le_trans (hSprop r hrS).1.2 hzm.le⟩, (hSprop r hrS).2⟩
            · rw [Finset.sum_insert hnotmem]
              by_cases h1 : m < n <;> by_cases h2 : s m = 0 <;> by_cases h3 : m + 1 < n <;>
                simp only [h1, h2, h3, hs1, and_self, and_false, false_and, ↓reduceIte] at hSsum hgain ⊢ <;> omega
          · by_cases hs0 : s m = 0
            · refine ⟨S, fun r hr => ⟨⟨(hSprop r hr).1.1, le_trans (hSprop r hr).1.2 hzm.le⟩,
                (hSprop r hr).2⟩, ?_⟩
              simp only [show m < n ∧ s m = 0 from ⟨by omega, hs0⟩, ↓reduceIte] at hSsum
              simp only [hs1, and_false, ↓reduceIte]
              simpa using hSsum
            · have hs0_pos : 0 < s m := lt_of_le_of_ne (hs_nn m (by omega)) (Ne.symm hs0)
              have hs1_pos : 0 < s (m + 1) := lt_of_le_of_ne (hs_nn (m + 1) hm1) (Ne.symm hs1)
              have hneg : q.eval (z m) * q.eval (z (m + 1)) < 0 := by
                have hprod_pos : 0 < s m * s (m + 1) := mul_pos hs0_pos hs1_pos
                have heq : s m * s (m + 1) = -(q.eval (z m) * q.eval (z (m + 1))) := by
                  dsimp [s]
                  have hpow : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - (m + 1)) = -1 := by
                    rw [← pow_add, show n - m + (n - (m + 1)) = 2 * (n - (m + 1)) + 1 by omega,
                        pow_add, pow_mul]; norm_num
                  calc (-1 : ℝ) ^ (n - m) * q.eval (z m) * ((-1 : ℝ) ^ (n - (m + 1)) * q.eval (z (m + 1)))
                      = ((-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - (m + 1))) *
                        (q.eval (z m) * q.eval (z (m + 1))) := by ring
                    _ = -(q.eval (z m) * q.eval (z (m + 1))) := by rw [hpow]; ring
                linarith
              obtain ⟨r₀, ⟨hr_gt, hr_lt⟩, hr0⟩ := ivt_open_root q hzm hneg
              have hr_notmem : r₀ ∉ S := fun h => by linarith [hmono r₀ h]
              have hdvd0 : (Polynomial.X - Polynomial.C r₀) ^ m_fn r₀ ∣ q := by
                dsimp [m_fn]; split_ifs with hd
                · exact sq_dvd_of_eval_deriv_zero hr0 hd
                · rw [pow_one]; exact Polynomial.dvd_iff_isRoot.mpr hr0
              have hm_pos : 1 ≤ m_fn r₀ := by dsimp [m_fn]; split_ifs <;> omega
              refine ⟨insert r₀ S, fun r hr => ?_, ?_⟩
              · rcases Finset.mem_insert.mp hr with rfl | hrS
                · have hz0_le : ∀ t, t ≤ n → z 0 ≤ z t := fun t => by
                    induction t with
                    | zero => intro _; exact le_rfl
                    | succ j ihj => intro hj; exact le_trans (ihj (by omega)) (hz_strict j (by omega)).le
                  exact ⟨⟨le_trans (hz0_le m (by omega)) hr_gt.le, hr_lt.le⟩, hdvd0⟩
                · exact ⟨⟨(hSprop r hrS).1.1, le_trans (hSprop r hrS).1.2 hzm.le⟩, (hSprop r hrS).2⟩
              · rw [Finset.sum_insert hr_notmem]
                simp only [hs0, and_false, ↓reduceIte] at hSsum
                simp only [hs1, and_false, ↓reduceIte]; omega
      obtain ⟨S, hSprop, hSsum⟩ := hbuild n le_rfl
      simp only [lt_self_iff_false, false_and, ↓reduceIte, add_zero] at hSsum
      have hle_deg := sum_mult_le_natDegree hqne S m_fn (fun r hr => (hSprop r hr).2)
      omega
    refine ⟨?_, fun hall => (sub_eq_zero.mp (huniq hall)).symm⟩
    by_contra hlt; push_neg at hlt
    have hq0 := huniq (fun x hx => (hlt x hx).le)
    have hpeq : p = Polynomial.C M * chebT n := (sub_eq_zero.mp hq0).symm
    have h1 := hlt (z 0) (hz_mem 0)
    rw [hpeq, Polynomial.eval_mul, Polynomial.eval_C, hcos_eq n (n - 0) hn,
        abs_mul, abs_of_pos hMpos, abs_pow, abs_neg, abs_one, one_pow, mul_one] at h1
    linarith
  have hext : ∀ (n : ℕ) (p : Polynomial ℝ) (y : ℝ), 1 ≤ n → p.natDegree ≤ n →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) → 1 ≤ |y| →
      |p.eval y| ≤ |(chebT n).eval y| := by
    intro n p y hn hdeg hbd hy
    by_cases hy1 : |y| = 1
    · have hymem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy1.le
      have hTy : |(chebT n).eval y| = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hy1 with rfl | rfl
        · have := hcos_eq n 0 hn; simp at this; simp [this]
        · have := hcos_eq n n hn
          rw [show (n : ℝ) * Real.pi / n = Real.pi by field_simp [(by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)],
              Real.cos_pi] at this
          simp [this]
      rw [hTy]; exact hbd y hymem
    have hygt : 1 < |y| := lt_of_le_of_ne hy (Ne.symm hy1)
    have hTge : 1 ≤ |(chebT n).eval y| := by
      have habs : |(chebT n).eval y| = (chebT n).eval |y| := by
        rcases le_or_gt 0 y with hy0 | hy0
        · have hge1 : 1 ≤ y := by rwa [abs_of_nonneg hy0] at hy
          rw [abs_of_nonneg hy0, abs_of_nonneg]
          rw [← cosh_arcoshR hge1, chebT_eval_cosh]; exact (Real.cosh_pos _).le
        · have hge1 : 1 ≤ -y := by rwa [abs_of_neg hy0] at hy
          have hneg_ev : (chebT n).eval y = (-1 : ℝ) ^ n * (chebT n).eval (-y) := by
            have := chebT_eval_neg n (-y); simpa [neg_neg] using this
          rw [abs_of_neg hy0, hneg_ev, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg]
          rw [← cosh_arcoshR hge1, chebT_eval_cosh]; exact (Real.cosh_pos _).le
      rw [habs, ← cosh_arcoshR hy, chebT_eval_cosh]; exact Real.one_le_cosh _
    by_contra hlt; push_neg at hlt
    have hTne : (chebT n).eval y ≠ 0 := fun h0 => by rw [h0, abs_zero] at hTge; linarith
    set c := p.eval y / (chebT n).eval y
    have hc_gt : 1 < |c| := by
      dsimp [c]; rw [abs_div, one_lt_div (by linarith)]; exact hlt
    let r : Polynomial ℝ := Polynomial.C c * chebT n - p
    have hr_deg : r.natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le c _).trans (chebT_deg_lc n hn).1.le) hdeg)
    have hry : r.eval y = 0 := by
      dsimp [r, c]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      field_simp [hTne]; ring
    let z : ℕ → ℝ := fun k => Real.cos (((n - k : ℕ) : ℝ) * Real.pi / n)
    have hz_strict : ∀ k : ℕ, k < n → z k < z (k + 1) := fun k hk => by
      dsimp only [z]; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      refine Real.strictAntiOn_cos
        ⟨by positivity, by
          have : ((n - (k + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - (k + 1) ≤ n)
          rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by
          have : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - k ≤ n)
          rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]⟩
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega)) Real.pi_pos) hn_pos)
    have hsgn_pos : ∀ k : ℕ, k ≤ n →
        0 < (-1 : ℝ) ^ (n - k) * (if 0 ≤ c then 1 else -1) * r.eval (z k) := fun k _ => by
      dsimp [r]; rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hcos_eq n (n - k) hn]
      have hb := abs_le.mp (hbd (z k) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
      have hpow : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - k) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      by_cases hc0 : 0 ≤ c
      · rw [if_pos hc0, mul_one, abs_of_nonneg hc0] at *
        have : (-1 : ℝ) ^ (n - k) * (c * (-1 : ℝ) ^ (n - k) - p.eval (z k)) =
            c - (-1 : ℝ) ^ (n - k) * p.eval (z k) := by linear_combination c * hpow
        rw [this]
        rcases neg_one_pow_eq_or ℝ (n - k) with h1 | h1 <;> rw [h1] <;> linarith
      · rw [if_neg hc0] at *
        have hcneg : c < 0 := not_le.mp hc0
        rw [abs_of_neg hcneg] at hc_gt
        have : (-1 : ℝ) ^ (n - k) * -1 * (c * (-1 : ℝ) ^ (n - k) - p.eval (z k)) =
            -c + (-1 : ℝ) ^ (n - k) * p.eval (z k) := by linear_combination -c * hpow
        rw [this]
        rcases neg_one_pow_eq_or ℝ (n - k) with h1 | h1 <;> rw [h1] <;> linarith
    have hrne : r ≠ 0 := fun h0 => by
      have := hsgn_pos 0 (by omega); simp [h0] at this
    have hroots : ∀ k : ℕ, k < n → ∃ x ∈ Set.Ioo (z k) (z (k + 1)), r.eval x = 0 := fun k hk => by
      apply ivt_open_root r (hz_strict k hk)
      have h1 := hsgn_pos k (by omega)
      have h2 := hsgn_pos (k + 1) (by omega)
      have hprod := mul_pos h1 h2
      have hpow : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - (k + 1)) = -1 := by
        rw [← pow_add, show n - k + (n - (k + 1)) = 2 * (n - (k + 1)) + 1 by omega,
            pow_add, pow_mul]; norm_num
      have hsq : ((if 0 ≤ c then (1 : ℝ) else -1)) ^ 2 = 1 := by split_ifs <;> norm_num
      have heq : ((-1 : ℝ) ^ (n - k) * (if 0 ≤ c then 1 else -1) * r.eval (z k)) *
          ((-1 : ℝ) ^ (n - (k + 1)) * (if 0 ≤ c then 1 else -1) * r.eval (z (k + 1))) =
          -(r.eval (z k) * r.eval (z (k + 1))) := by
        calc ((-1 : ℝ) ^ (n - k) * (if 0 ≤ c then 1 else -1) * r.eval (z k)) *
            ((-1 : ℝ) ^ (n - (k + 1)) * (if 0 ≤ c then 1 else -1) * r.eval (z (k + 1)))
            = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - (k + 1))) *
              ((if 0 ≤ c then (1 : ℝ) else -1) ^ 2) * (r.eval (z k) * r.eval (z (k + 1))) := by ring
          _ = -(r.eval (z k) * r.eval (z (k + 1))) := by rw [hpow, hsq]; ring
      linarith
    choose ρ hρ_mem hρ0 using hroots
    have hρ_inj : ∀ i j (hi : i < n) (hj : j < n), ρ i hi = ρ j hj → i = j := by
      intro i j hi hj heq
      by_contra hne
      have hmono : ∀ a b, a < b → b ≤ n → z a < z b := fun a b hab hbn => by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
        have : ∀ t, a + t < n → z a < z (a + t + 1) := by
          intro t; induction t with
          | zero => intro h; exact hz_strict a h
          | succ t iht => intro h; exact (iht (by omega)).trans (hz_strict (a + t + 1) h)
        have := this d (by omega); rwa [show a + d + 1 = b by omega] at this
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hle : z (i + 1) ≤ z j := by
          by_cases h : i + 1 = j
          · rw [h]
          · exact (hmono (i + 1) j (by omega) (by omega)).le
        linarith [(hρ_mem i hi).2, (hρ_mem j hj).1, heq, hle]
      · have hle : z (j + 1) ≤ z i := by
          by_cases h : j + 1 = i
          · rw [h]
          · exact (hmono (j + 1) i (by omega) (by omega)).le
        linarith [(hρ_mem j hj).2, (hρ_mem i hi).1, heq, hle]
    let f : Fin n → ℝ := fun i => ρ i.val i.isLt
    have hfinj : Function.Injective f := fun i j h => Fin.ext (hρ_inj i.val j.val i.isLt j.isLt h)
    let S : Finset ℝ := insert y (Finset.univ.image f)
    have hynot : y ∉ Finset.univ.image f := by
      intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hz0_eq : z 0 = -1 := by
        dsimp [z]; rw [mul_div_cancel_left₀ _ (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0), Real.cos_pi]
      have hzn_eq : z n = 1 := by simp [z]
      have hz_le : ∀ a, a ≤ n → -1 ≤ z a ∧ z a ≤ 1 := fun a _ =>
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      have h1 : -1 < f i := lt_of_le_of_lt (hz_le i.val i.isLt.le).1 (hρ_mem i.val i.isLt).1
      have h2 : f i < 1 := lt_of_lt_of_le (hρ_mem i.val i.isLt).2 (hz_le (i.val + 1) i.isLt).2
      rw [hi] at h1 h2
      have : |y| < 1 := abs_lt.mpr ⟨h1, h2⟩
      linarith
    have hScard : S.card = n + 1 := by
      rw [Finset.card_insert_of_not_mem hynot, Finset.card_image_of_injective _ hfinj,
          Finset.card_univ, Fintype.card_fin]
    have hle := sum_mult_le_natDegree hrne S (fun _ => 1) fun x hx => by
      rw [pow_one, Polynomial.dvd_iff_isRoot]
      rcases Finset.mem_insert.mp hx with rfl | hxm
      · exact hry
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxm; exact hρ0 i.val i.isLt
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hScard] at hle
    omega
  have hnorm_pos : ∀ (h0 : ℝ) (β : ℕ → ℝ), 0 < h0 → (∀ k, 0 < β (k + 1)) →
      ∀ k, 0 < orthNorm h0 β k := by
    intro h0 β hh0 hβ k
    induction k with
    | zero => exact hh0
    | succ k ih => exact mul_pos (hβ k) ih
  have hCD : ∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x y : ℝ),
        (x - y) * ∑ k ∈ Finset.range (n + 1),
            (orthPoly α β k).eval x * (orthPoly α β k).eval y / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).eval x * (orthPoly α β n).eval y -
            (orthPoly α β n).eval x * (orthPoly α β (n + 1)).eval y) / orthNorm h0 β n := by
    intro α β h0 hh0 hβ n x y
    induction n with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [orthPoly, orthNorm, Polynomial.eval_one,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one, one_mul]
      field_simp [hh0.ne']; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hn : 0 < orthNorm h0 β n := hnorm_pos h0 β hh0 hβ n
      have hb : 0 < β (n + 1) := hβ n
      have hrec_x : (orthPoly α β (n + 2)).eval x =
          (x - α (n + 1)) * (orthPoly α β (n + 1)).eval x - β (n + 1) * (orthPoly α β n).eval x := by
        simp [orthPoly]
      have hrec_y : (orthPoly α β (n + 2)).eval y =
          (y - α (n + 1)) * (orthPoly α β (n + 1)).eval y - β (n + 1) * (orthPoly α β n).eval y := by
        simp [orthPoly]
      rw [hrec_x, hrec_y, show orthNorm h0 β (n + 1) = β (n + 1) * orthNorm h0 β n from rfl]
      field_simp [hn.ne', hb.ne']; ring
  have hCD_conf : ∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x : ℝ),
        0 < ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k ∧
        ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).derivative.eval x * (orthPoly α β n).eval x -
            (orthPoly α β n).derivative.eval x * (orthPoly α β (n + 1)).eval x) /
              orthNorm h0 β n ∧
        ((orthPoly α β (n + 1)).eval x = 0 → (orthPoly α β (n + 1)).derivative.eval x ≠ 0) := by
    intro α β h0 hh0 hβ n x
    have hpos : 0 < ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k := by
      have hterm0 : 0 < ((orthPoly α β 0).eval x) ^ 2 / orthNorm h0 β 0 := by
        simp [orthPoly, orthNorm, hh0]
      exact lt_of_lt_of_le hterm0 (Finset.single_le_sum
        (f := fun k => ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k)
        (fun k _ => div_nonneg (sq_nonneg _) (hnorm_pos h0 β hh0 hβ k).le)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    let Sfn : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (n + 1),
      (orthPoly α β k).eval t * (orthPoly α β k).eval x / orthNorm h0 β k
    have hSdiff : DifferentiableAt ℝ Sfn x := by
      dsimp only [Sfn]
      exact DifferentiableAt.fun_sum fun k _ =>
        (((orthPoly α β k).hasDerivAt x).differentiableAt.mul_const _).div_const _
    have hdL : HasDerivAt (fun t : ℝ => (t - x) * Sfn t) (Sfn x) x := by
      have h1 : HasDerivAt (fun t : ℝ => t - x) 1 x := (hasDerivAt_id x).sub_const x
      have := h1.mul hSdiff.hasDerivAt
      simpa [sub_self] using this
    have hdR : HasDerivAt
        (fun t : ℝ => ((orthPoly α β (n + 1)).eval t * (orthPoly α β n).eval x -
          (orthPoly α β n).eval t * (orthPoly α β (n + 1)).eval x) / orthNorm h0 β n)
        (((orthPoly α β (n + 1)).derivative.eval x * (orthPoly α β n).eval x -
          (orthPoly α β n).derivative.eval x * (orthPoly α β (n + 1)).eval x) / orthNorm h0 β n) x :=
      ((((orthPoly α β (n + 1)).hasDerivAt x).mul_const _).sub
        (((orthPoly α β n).hasDerivAt x).mul_const _)).div_const _
    have hfun : (fun t : ℝ => (t - x) * Sfn t) =
        (fun t : ℝ => ((orthPoly α β (n + 1)).eval t * (orthPoly α β n).eval x -
          (orthPoly α β n).eval t * (orthPoly α β (n + 1)).eval x) / orthNorm h0 β n) :=
      funext fun t => hCD α β h0 hh0 hβ n t x
    rw [hfun] at hdL
    have heq := hdL.unique hdR
    have hSx : Sfn x = ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k :=
      Finset.sum_congr rfl fun _ _ => by rw [sq]
    rw [hSx] at heq
    refine ⟨hpos, heq, fun hroot hd0 => ?_⟩
    rw [hroot, hd0, zero_mul, mul_zero, sub_self, zero_div] at heq
    linarith
  have hgauss_orth : ∀ (N i j : ℕ), 1 ≤ N → i < N → j < N →
      ∑ k : Fin N,
        (chebT i).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) *
        (chebT j).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) =
        if i = j then (if i = 0 then (N : ℝ) else (N : ℝ) / 2) else 0 := by
    intro N i j hN hi hj
    have hcos_sum : ∀ m : ℕ, 1 ≤ m → m < 2 * N →
        ∑ k : Fin N, Real.cos ((m : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) = 0 := by
      intro m hm1 hm2
      set θ : ℝ := (m : ℝ) * Real.pi / (2 * N)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hθ_pos : 0 < θ := by positivity
      have hθ_lt : θ < Real.pi := by
        dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
        have : (m : ℝ) < 2 * N := by exact_mod_cast hm2
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have htel : 2 * Real.sin θ * ∑ k : Fin N, Real.cos ((2 * (k : ℝ) + 1) * θ) =
          Real.sin (2 * (N : ℝ) * θ) - Real.sin 0 := by
        rw [Finset.mul_sum]
        have hstep : ∀ k : ℕ, 2 * Real.sin θ * Real.cos ((2 * (k : ℝ) + 1) * θ) =
            Real.sin (2 * ((k + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (k : ℝ) * θ) := fun k => by
          rw [show 2 * ((k + 1 : ℕ) : ℝ) * θ = (2 * (k : ℝ) + 1) * θ + θ by push_cast; ring,
              show 2 * (k : ℝ) * θ = (2 * (k : ℝ) + 1) * θ - θ by ring,
              Real.sin_add, Real.sin_sub]; ring
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 2 * Real.sin θ * Real.cos ((2 * (k : ℝ) + 1) * θ))]
        calc ∑ k ∈ Finset.range N, 2 * Real.sin θ * Real.cos ((2 * (k : ℝ) + 1) * θ)
            = ∑ k ∈ Finset.range N, (Real.sin (2 * ((k + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (k : ℝ) * θ)) :=
              Finset.sum_congr rfl fun k _ => hstep k
          _ = Real.sin (2 * (N : ℝ) * θ) - Real.sin (2 * (0 : ℝ) * θ) := by
              simpa using Finset.sum_range_sub (fun k : ℕ => Real.sin (2 * (k : ℝ) * θ)) N
          _ = Real.sin (2 * (N : ℝ) * θ) - Real.sin 0 := by simp
      have hsin_end : Real.sin (2 * (N : ℝ) * θ) = 0 := by
        dsimp [θ]; rw [show 2 * (N : ℝ) * ((m : ℝ) * Real.pi / (2 * N)) = (m : ℝ) * Real.pi by
          field_simp [hNpos.ne'], Real.sin_nat_mul_pi]
      rw [hsin_end, Real.sin_zero, sub_self] at htel
      have harg : ∀ k : Fin N, (m : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * N)) =
          (2 * (k : ℝ) + 1) * θ := fun k => by dsimp [θ]; ring
      rw [Finset.sum_congr rfl fun k _ => by rw [harg k]]
      exact (mul_eq_zero.mp htel).resolve_left (by linarith)
    have hrew : ∑ k : Fin N,
        (chebT i).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) *
        (chebT j).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) =
        (1 / 2 : ℝ) * (∑ k : Fin N, Real.cos (((i + j : ℕ) : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) +
          ∑ k : Fin N, Real.cos (((max i j - min i j : ℕ) : ℝ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * N)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      set φ : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (2 * N)
      rw [chebT_eval_cos, chebT_eval_cos]
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, min_eq_left hij,
            show ((i + j : ℕ) : ℝ) * φ = (j : ℝ) * φ + (i : ℝ) * φ by push_cast; ring,
            show ((j - i : ℕ) : ℝ) * φ = (j : ℝ) * φ - (i : ℝ) * φ by
              rw [Nat.cast_sub hij]; ring,
            Real.cos_add, Real.cos_sub]; ring
      · rw [max_eq_left hji, min_eq_right hji,
            show ((i + j : ℕ) : ℝ) * φ = (i : ℝ) * φ + (j : ℝ) * φ by push_cast; ring,
            show ((i - j : ℕ) : ℝ) * φ = (i : ℝ) * φ - (j : ℝ) * φ by
              rw [Nat.cast_sub hji]; ring,
            Real.cos_add, Real.cos_sub]; ring
    rw [hrew]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, max_self, min_self, Nat.sub_self, Nat.cast_zero]
      simp only [zero_mul, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      by_cases hi0 : i = 0
      · subst hi0; simp; ring
      · rw [if_neg hi0, hcos_sum (i + i) (by omega) (by omega)]; ring
    · rw [if_neg hij, hcos_sum (i + j) (by omega) (by omega),
          hcos_sum (max i j - min i j) (by omega) (by omega)]; ring
  exact ⟨chebT_eval_cos, fun n hn => ⟨(chebT_deg_lc n hn).1, (chebT_deg_lc n hn).2,
    hbound n, fun k _ => hcos_eq n k hn⟩, hminimax, hext, hCD, hCD_conf, hgauss_orth⟩

/-! ### Section 5: Concrete Quantitative Witnesses for `A56` (`A-20`) -/

/-- **Concrete Witnesses for `A56` (`A-20`)**:
1. Hyperbolic `ℍ¹`: exact Poincaré isometry `x = 1/2 ↦ u = (5/3, 4/3)` with `d_ℍ(e₀, u) = arcosh(5/3) = log 3`.
2. Rodrigues & Quaternion `S³ → SO(3)`: `90°` `z`-axis rotation `q = (√2/2, 0, 0, √2/2)` matches
   `rodrigues e₂ (π/2) = [[0, -1, 0], [1, 0, 0], [0, 0, 1]]` with `trace = 1`!
3. Grassmannian `Gr(3, 1)`: `e₀` vs `e₁` achieves maximal distance `d_Gr² = 1 = p`.
4. Chebyshev `T₂ = 2X² - 1`: exact equioscillation at `1, 0, -1`, exterior value `T₂(2) = 7`, and
   exact discrete Chebyshev–Gauss orthogonality `N = 2`. -/
theorem hyperbolic_quat_stiefel_cheb_a56_witness :
    (let x : Fin 1 → ℝ := ![1 / 2]
     poincareToLorentz x = ![5 / 3, 4 / 3] ∧
     hypDist (Fin.cons 1 (fun _ => 0)) (poincareToLorentz x) = Real.log 3) ∧
    (let e2 : Fin 3 → ℝ := ![0, 0, 1]
     rodrigues e2 (Real.pi / 2) = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] ∧
     quatToMat (Real.sqrt 2 / 2, 0, 0, Real.sqrt 2 / 2) = rodrigues e2 (Real.pi / 2) ∧
     (rodrigues e2 (Real.pi / 2)).trace = 1) ∧
    (let U : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![0], ![0]]
     let V : Matrix (Fin 3) (Fin 1) ℝ := ![![0], ![1], ![0]]
     grassDistSq U V = 1) ∧
    ((chebT 2).eval 1 = 1 ∧ (chebT 2).eval 0 = -1 ∧ (chebT 2).eval (-1) = 1 ∧
     (chebT 2).eval 2 = 7 ∧
     (∑ k : Fin 2,
       (chebT 1).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) *
       (chebT 0).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) = 0) ∧
     (∑ k : Fin 2,
       (chebT 1).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) ^ 2 = 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp : poincareToLorentz (![1 / 2] : Fin 1 → ℝ) = ![5 / 3, 4 / 3] := by
      funext k; fin_cases k <;> simp [poincareToLorentz] <;> norm_num
    refine ⟨hp, ?_⟩
    rw [hp]; unfold hypDist arcoshR lorentzInner
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, zero_mul, add_zero, one_mul, neg_neg]
    norm_num
  · have hrod : rodrigues ![0, 0, 1] (Real.pi / 2) = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rodrigues, hat3, Matrix.vecMulVec_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hq : quatToMat (Real.sqrt 2 / 2, 0, 0, Real.sqrt 2 / 2) =
        ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
      have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat] <;> linarith
    refine ⟨hrod, by rw [hrod, hq], by rw [hrod]; simp [Matrix.trace, Fin.sum_univ_three]⟩
  · unfold grassDistSq frobNormSq frobInner
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  · have hc3 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
    refine ⟨by simp [chebT]; norm_num, by simp [chebT], by simp [chebT]; norm_num,
      by simp [chebT]; norm_num, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        chebT, Polynomial.eval_X, Polynomial.eval_one, mul_one]
      norm_num [hc3]
    · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        chebT, Polynomial.eval_X]
      rw [show (2 * (0 : ℝ) + 1) * Real.pi / 4 = Real.pi / 4 by ring,
          show (2 * (1 : ℝ) + 1) * Real.pi / 4 = 3 * Real.pi / 4 by ring,
          hc3, neg_sq, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

end TheoryLab.NNSubRiemannian.A56
