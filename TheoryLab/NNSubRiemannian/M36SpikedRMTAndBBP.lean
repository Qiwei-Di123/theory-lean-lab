import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# M36 (`M-6` | Level-2 Frontier: Random Matrix Theory & Spiked Spectral Phase Transition):
# Rank-1 Spiked Perturbation Secular Law, Exact BBP-Type Outlier Threshold & Eigenvector Overlap

First theorem in the Level-2 Random Matrix Theory frontier (`M-6`), bridging `M04`
(spiked SNR / signal-vs-noise transition) and `D03` (Rayleigh-Oja principal-direction alignment):

1. **`additive_rank1_secular_and_overlap`**:
   - For any finite dimension `n`, spectrum `d : Fin n → ℝ`, spike vector `u : Fin n → ℝ`,
     strength `θ > 0`, and `lam` avoiding all `d i`:
     - Exact derivative `HasDerivAt (secular d u) (-(secularNegDeriv d u lam)) lam`.
     - Exact eigenpair ↔ secular equation:
       `(∃ v ≠ 0, (diagPlusSpike d u θ).mulVec v = lam • v) ↔ θ * secular d u lam = 1`.
     - Exact eigenvector overlap formula:
       `dot v u ^ 2 / normSq v = 1 / (θ ^ 2 * secularNegDeriv d u lam)`.
     - Exact orthogonal-conjugation invariance lifting the law to ANY orthogonally diagonalized
       real symmetric matrix `Q * diagonal d * Qᵀ + θ • vecMulVec (Q.mulVec u) (Q.mulVec u)`.

2. **`additive_rank1_outlier_threshold_and_monotonicity`**:
   - For `n ≥ 1` and unit spike `normSq u = 1`:
     - Two-sided Weyl/Jensen sandwich `∑ i, u i ^ 2 * d i + θ ≤ lam ≤ d_max + θ`.
     - Strict monotonicity of the outlier eigenvalue `lam(θ)` in `θ`.
     - Exact outlier emergence threshold dichotomy:
       - If `u` vanishes on the top eigenspace `{i | d i = d_max}`, then
         `θ_c := (secular d u d_max)⁻¹ > 0` is sharp:
         for `0 < θ ≤ θ_c`, NO outlier `lam > d_max` exists (and `e_k` stays an eigenvector at
         `d_max` with zero overlap); for `θ > θ_c`, a UNIQUE outlier `lam > d_max` exists with
         explicit eigenvector `v i = u i / (lam - d i)` and strictly positive overlap.
       - If `u` has nonzero weight on the top eigenspace, then `θ_c = 0`: a UNIQUE outlier
         `lam > d_max` exists for every `θ > 0`.

3. **`additive_rank1_cauchy_interlacing`**:
   - For strictly increasing `d : Fin m → ℝ` (`m ≥ 1`), nonvanishing weights `∀ k, u k ≠ 0`,
     and `θ > 0`, there exists a strictly increasing `m`-tuple of exact eigenvalues `lam : Fin m → ℝ`
     of `diagPlusSpike d u θ` solving `θ * secular d u (lam k) = 1` and satisfying strict
     Cauchy interlacing `d 0 < lam 0 < d 1 < lam 1 < ... < d (m-1) < lam (m-1)`.

4. **`multiplicative_rank1_secular_and_overlap`**:
   - For any diagonal spectrum `d : Fin n → ℝ`, unit `u`, and `θ > 0`,
     let `Σ^{1/2} = I + (√(1 + θ) - 1) u uᵀ` (so `Σ^{1/2} Σ^{1/2} = I + θ u uᵀ`) and
     `M_mult = Σ^{1/2} * diag(d) * Σ^{1/2}`.
   - For `lam > 0` avoiding all `d i`:
     - `(∃ v ≠ 0, M_mult.mulVec v = lam • v) ↔ lam * secular d u lam = (1 + θ) / θ`.
     - Exact overlap: `dot v u ^ 2 / normSq v = 1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * secularNegDeriv d u lam) - θ)`.

5. **`mp_stieltjes_and_bbp_phase_transition`**:
   - Analytic Marchenko-Pastur inverse Stieltjes map `mpZ γ g = 1/g + γ/(1-g)`, companion
     Stieltjes transform `mpCompanion γ lam`, and Stieltjes transform `mpStieltjes γ lam` for
     any aspect ratio `γ > 0`:
     - Global minimum `mpEdgePlus γ = (1 + √γ)²` uniquely attained at `g_c = 1/(1 + √γ)`.
     - Exact quadratic/functional identities and exact derivative `HasDerivAt (mpStieltjes γ)`.
     - Sharp BBP phase transition at `θ_c = √γ`:
       - For `0 < θ ≤ √γ`: NO outlier `lam > mpEdgePlus γ` solves `lam * mpStieltjes γ lam = (1 + θ)/θ`,
         and `bbpOverlap γ (√γ) = 0`.
       - For `θ > √γ`: UNIQUE outlier `lam > mpEdgePlus γ`, equal to `bbpOutlier γ θ = (1+θ)(1+γ/θ)`,
         quadratic edge gap `(θ - √γ)² / θ > 0`, exact overlap formula matching Theorem 4 verbatim
         `1 / ((θ²/(1+θ)) * (lam² * (-s')) - θ) = bbpOverlap γ θ = (1 - γ/θ²)/(1 + γ/θ) ∈ (0, 1)`,
         strict monotonicity in `θ`, threshold limit `0` as `θ → √γ⁺`, high-SNR limit `1` as `θ → ∞`,
         and exact log-derivative identity `(-g * mpZ'(g)) / lam = bbpOverlap γ θ`.
   - Note on scope: Theorem 5 formalizes the exact analytic Marchenko-Pastur Stieltjes functional
     equation and BBP phase transition; it does NOT claim asymptotic convergence of random Gaussian
     sample covariance matrices to the Marchenko-Pastur law.

6. **`spiked_rmt_bbp_m36_witness`**:
   - Concrete `3×3` additive witness (`d = ![4, 1, 0]`, `u = ![0, 1/√2, 1/√2]`, `θ_c = 24/7`:
     subcritical `θ = 3` vs supercritical `θ = 60/11`, `λ = 6`, overlap `121/122`).
   - Concrete `3×3` multiplicative witness (`θ = 10`, `λ = 6`, overlap `11/12`).
   - Concrete BBP witness (`γ = 1`, `θ_c = 1`, `λ_+ = 4`: subcritical `θ = 1/2`, critical `θ = 1`,
     supercritical `θ = 2`, `λ = 9/2`, `g = s = 1/3`, gap `1/2`, overlap `1/2`).
-/

namespace TheoryLab.NNSubRiemannian.M36

open Matrix BigOperators Filter Topology

/-- Euclidean dot product on `Fin n → ℝ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def normSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, v i ^ 2

/-- Empirical secular / weighted Stieltjes transform `G(λ) = ∑_i u_i² / (λ - d_i)`. -/
noncomputable def secular {n : ℕ} (d u : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ∑ i : Fin n, u i ^ 2 / (lam - d i)

/-- Negative derivative of the secular function `-G'(λ) = ∑_i u_i² / (λ - d_i)²`. -/
noncomputable def secularNegDeriv {n : ℕ} (d u : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ∑ i : Fin n, u i ^ 2 / (lam - d i) ^ 2

/-- Additive rank-1 spiked diagonal matrix `diag(d) + θ u uᵀ`. -/
def diagPlusSpike {n : ℕ} (d u : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal d + θ • Matrix.vecMulVec u u

/-- Symmetric square root `Σ^{1/2} = I + (√(1 + θ) - 1) u uᵀ` of `I + θ u uᵀ`. -/
noncomputable def covSqrt {n : ℕ} (u : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.sqrt (1 + θ) - 1) • Matrix.vecMulVec u u

/-- Symmetric inverse square root `Σ^{-1/2} = I + ((√(1 + θ))⁻¹ - 1) u uᵀ`. -/
noncomputable def covInvSqrt {n : ℕ} (u : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + ((Real.sqrt (1 + θ))⁻¹ - 1) • Matrix.vecMulVec u u

/-- Multiplicative rank-1 spiked matrix `Σ^{1/2} diag(d) Σ^{1/2}`. -/
noncomputable def multSpike {n : ℕ} (d u : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  covSqrt u θ * Matrix.diagonal d * covSqrt u θ

/-- Upper Marchenko-Pastur bulk edge `λ_+ = (1 + √γ)²`. -/
noncomputable def mpEdgePlus (γ : ℝ) : ℝ := (1 + Real.sqrt γ) ^ 2

/-- Lower Marchenko-Pastur bulk edge `λ_- = (1 - √γ)²`. -/
noncomputable def mpEdgeMinus (γ : ℝ) : ℝ := (1 - Real.sqrt γ) ^ 2

/-- Marchenko-Pastur inverse companion Stieltjes map `z_γ(g) = 1/g + γ/(1-g)`. -/
noncomputable def mpZ (γ g : ℝ) : ℝ := 1 / g + γ / (1 - g)

/-- Marchenko-Pastur companion Stieltjes transform `g_γ(λ) = -m̲(λ)` on `(λ_+, ∞)`. -/
noncomputable def mpCompanion (γ lam : ℝ) : ℝ :=
  ((lam + 1 - γ) - Real.sqrt ((lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ))) / (2 * lam)

/-- Marchenko-Pastur Stieltjes transform `s_γ(λ) = ∫ dμ_MP(x)/(λ - x)` on `(λ_+, ∞)`. -/
noncomputable def mpStieltjes (γ lam : ℝ) : ℝ :=
  ((lam + γ - 1) - Real.sqrt ((lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ))) / (2 * γ * lam)

/-- BBP outlier eigenvalue location `(1 + θ)(1 + γ/θ)`. -/
noncomputable def bbpOutlier (γ θ : ℝ) : ℝ := (1 + θ) * (1 + γ / θ)

/-- BBP squared eigenvector overlap `(1 - γ/θ²)/(1 + γ/θ)`. -/
noncomputable def bbpOverlap (γ θ : ℝ) : ℝ := (1 - γ / θ ^ 2) / (1 + γ / θ)

/-! ### Basic vector and matrix helpers -/

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u :=
  Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

lemma dot_self {n : ℕ} (v : Fin n → ℝ) : dot v v = normSq v :=
  Finset.sum_congr rfl fun i _ => (sq (v i)).symm

lemma normSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

lemma normSq_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < normSq v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

lemma vecMulVec_mulVec {n : ℕ} (u v : Fin n → ℝ) :
    (Matrix.vecMulVec u u).mulVec v = dot u v • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dot]
  calc ∑ j : Fin n, u i * u j * v j
      = ∑ j : Fin n, (u j * v j) * u i := Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j : Fin n, u j * v j) * u i := (Finset.sum_mul _ _ _).symm

lemma diagPlusSpike_mulVec {n : ℕ} (d u : Fin n → ℝ) (θ : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (diagPlusSpike d u θ).mulVec v i = d i * v i + θ * dot u v * u i := by
  simp only [diagPlusSpike, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
    vecMulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma hasDerivAt_secular {n : ℕ} (d u : Fin n → ℝ) {lam : ℝ} (havoid : ∀ i, d i ≠ lam) :
    HasDerivAt (secular d u) (-(secularNegDeriv d u lam)) lam := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun x => u i ^ 2 / (x - d i)) (-(u i ^ 2 / (lam - d i) ^ 2)) lam := by
    intro i _
    have hsub : lam - d i ≠ 0 := sub_ne_zero.mpr (havoid i).symm
    have hlin : HasDerivAt (fun x => x - d i) 1 lam := (hasDerivAt_id lam).sub_const (d i)
    have hinv : HasDerivAt (fun x => (x - d i)⁻¹) (-(1 / (lam - d i) ^ 2)) lam := by
      convert hlin.inv hsub using 1; ring
    have hmul := hinv.const_mul (u i ^ 2)
    simpa [div_eq_mul_inv, mul_neg] using hmul
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · funext x; unfold secular; simp
  · unfold secularNegDeriv; rw [← Finset.sum_neg_distrib]

lemma secular_strictAntiOn {n : ℕ} (d u : Fin n → ℝ) (hu : u ≠ 0) :
    StrictAntiOn (secular d u) {lam : ℝ | ∀ i, d i < lam} := by
  intro x hx y hy hxy
  unfold secular
  have hex : ∃ i, u i ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  rcases hex with ⟨i0, hi0⟩
  refine Finset.sum_lt_sum ?_ ⟨i0, Finset.mem_univ i0, ?_⟩
  · intro i _
    exact div_le_div_of_nonneg_left (sq_nonneg (u i)) (sub_pos.mpr (hx i)) (by linarith)
  · exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hi0) (sub_pos.mpr (hx i0)) (by linarith)

lemma secular_tendsto_zero_atTop {n : ℕ} (d u : Fin n → ℝ) :
    Tendsto (secular d u) atTop (nhds 0) := by
  unfold secular
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Tendsto (fun lam : ℝ => u i ^ 2 / (lam - d i)) atTop (nhds 0) := fun i _ =>
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using tendsto_finset_sum Finset.univ h

lemma dot_mulVec_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    dot (A.mulVec x) y = dot x (Aᵀ.mulVec y) := by
  unfold dot
  change dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y)
  calc dotProduct (A.mulVec x) y
      = dotProduct y (A.mulVec x) := dotProduct_comm _ _
    _ = dotProduct (y ᵥ* A) x := Matrix.dotProduct_mulVec y A x
    _ = dotProduct (Aᵀ.mulVec y) x := by rw [← Matrix.mulVec_transpose]
    _ = dotProduct x (Aᵀ.mulVec y) := dotProduct_comm _ _

lemma dot_mulVec_orth {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQTQ : Qᵀ * Q = 1)
    (x y : Fin n → ℝ) : dot (Q.mulVec x) (Q.mulVec y) = dot x y := by
  rw [dot_mulVec_transpose, Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec]

lemma normSq_mulVec_orth {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQTQ : Qᵀ * Q = 1)
    (x : Fin n → ℝ) : normSq (Q.mulVec x) = normSq x := by
  rw [← dot_self, ← dot_self, dot_mulVec_orth Q hQTQ]

lemma conj_diagPlusSpike_mulVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQTQ : Qᵀ * Q = 1)
    (d u : Fin n → ℝ) (θ : ℝ) (x : Fin n → ℝ) :
    (Q * Matrix.diagonal d * Qᵀ + θ • Matrix.vecMulVec (Q.mulVec u) (Q.mulVec u)).mulVec
      (Q.mulVec x) = Q.mulVec ((diagPlusSpike d u θ).mulVec x) := by
  have h1 : (Q * Matrix.diagonal d * Qᵀ).mulVec (Q.mulVec x) =
      Q.mulVec ((Matrix.diagonal d).mulVec x) := by
    rw [Matrix.mulVec_mulVec]
    have hmul : Q * Matrix.diagonal d * Qᵀ * Q = Q * Matrix.diagonal d := by
      rw [Matrix.mul_assoc, hQTQ, Matrix.mul_one]
    rw [hmul, ← Matrix.mulVec_mulVec]
  have h2 : (θ • Matrix.vecMulVec (Q.mulVec u) (Q.mulVec u)).mulVec (Q.mulVec x) =
      Q.mulVec ((θ • Matrix.vecMulVec u u).mulVec x) := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      dot_mulVec_orth Q hQTQ, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [Matrix.add_mulVec, h1, h2, diagPlusSpike, Matrix.add_mulVec, Matrix.mulVec_add]

/-! ### Theorem 1: Exact Additive Rank-1 Secular Equation, Overlap & Orthogonal Invariance -/

/-- Exact derivative, eigenpair-secular equivalence, eigenvector overlap formula
`⟨v, u⟩² / ‖v‖² = 1 / (θ² (-G'(λ)))`, and orthogonal-conjugation invariance for arbitrary
real symmetric matrices `A = Q diag(d) Qᵀ` perturbed by `θ (Qu)(Qu)ᵀ`. -/
theorem additive_rank1_secular_and_overlap {n : ℕ} (d u : Fin n → ℝ) {θ lam : ℝ}
    (hθ : 0 < θ) (havoid : ∀ i, d i ≠ lam) :
    HasDerivAt (secular d u) (-(secularNegDeriv d u lam)) lam ∧
    ((∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v) ↔
      θ * secular d u lam = 1) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → (diagPlusSpike d u θ).mulVec v = lam • v →
      dot v u ^ 2 / normSq v = 1 / (θ ^ 2 * secularNegDeriv d u lam)) ∧
    (∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 → Qᵀ * Q = 1 →
      let M := Q * Matrix.diagonal d * Qᵀ + θ • Matrix.vecMulVec (Q.mulVec u) (Q.mulVec u)
      ((∃ w : Fin n → ℝ, w ≠ 0 ∧ M.mulVec w = lam • w) ↔ θ * secular d u lam = 1) ∧
      (∀ w : Fin n → ℝ, w ≠ 0 → M.mulVec w = lam • w →
        dot w (Q.mulVec u) ^ 2 / normSq w = 1 / (θ ^ 2 * secularNegDeriv d u lam))) := by
  have hcoord : ∀ v : Fin n → ℝ, (diagPlusSpike d u θ).mulVec v = lam • v →
      ∀ i, v i = (θ * dot u v) * (u i / (lam - d i)) := by
    intro v hv i
    have hi := congrFun hv i
    rw [diagPlusSpike_mulVec, Pi.smul_apply, smul_eq_mul] at hi
    have hsub : lam - d i ≠ 0 := sub_ne_zero.mpr (havoid i).symm
    field_simp [hsub]
    linarith
  have hne_dot : ∀ v : Fin n → ℝ, v ≠ 0 → (diagPlusSpike d u θ).mulVec v = lam • v →
      dot u v ≠ 0 := by
    intro v hv heig hzero
    apply hv; ext i
    rw [hcoord v heig i, hzero]; simp
  have hsec_of_eig : ∀ v : Fin n → ℝ, v ≠ 0 → (diagPlusSpike d u θ).mulVec v = lam • v →
      θ * secular d u lam = 1 := by
    intro v hv heig
    have hdne := hne_dot v hv heig
    have hsum : dot u v = (θ * dot u v) * secular d u lam := by
      unfold dot secular
      calc ∑ i : Fin n, u i * v i
          = ∑ i : Fin n, u i * ((θ * dot u v) * (u i / (lam - d i))) :=
            Finset.sum_congr rfl fun i _ => by rw [hcoord v heig i]
        _ = (θ * dot u v) * ∑ i : Fin n, u i ^ 2 / (lam - d i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hmul : (θ * secular d u lam - 1) * dot u v = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_right hdne]
  have heig_of_sec : θ * secular d u lam = 1 →
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v := by
    intro hsec
    let v : Fin n → ℝ := fun i => u i / (lam - d i)
    have hdot_v : dot u v = secular d u lam :=
      Finset.sum_congr rfl fun i _ => by simp only [v]; ring
    have hvne : v ≠ 0 := by
      intro hv0
      have : secular d u lam = 0 := by rw [← hdot_v, hv0]; simp [dot]
      rw [this, mul_zero] at hsec; exact zero_ne_one hsec
    refine ⟨v, hvne, ?_⟩
    ext i
    rw [diagPlusSpike_mulVec, hdot_v, hsec, Pi.smul_apply, smul_eq_mul]
    have hsub : lam - d i ≠ 0 := sub_ne_zero.mpr (havoid i).symm
    simp only [v]; field_simp [hsub]; ring
  have hoverlap : ∀ v : Fin n → ℝ, v ≠ 0 → (diagPlusSpike d u θ).mulVec v = lam • v →
      dot v u ^ 2 / normSq v = 1 / (θ ^ 2 * secularNegDeriv d u lam) := by
    intro v hv heig
    have hdne := hne_dot v hv heig
    have hnorm : normSq v = (θ * dot u v) ^ 2 * secularNegDeriv d u lam := by
      unfold normSq secularNegDeriv
      calc ∑ i : Fin n, v i ^ 2
          = ∑ i : Fin n, ((θ * dot u v) * (u i / (lam - d i))) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hcoord v heig i]
        _ = ∑ i : Fin n, (θ * dot u v) ^ 2 * (u i ^ 2 / (lam - d i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by rw [mul_pow, div_pow]
        _ = (θ * dot u v) ^ 2 * ∑ i : Fin n, u i ^ 2 / (lam - d i) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
    have hnd_pos : 0 < secularNegDeriv d u lam := by
      have hvpos := normSq_pos_of_ne_zero hv
      rw [hnorm] at hvpos
      exact pos_of_mul_pos_right hvpos (sq_nonneg _)
    rw [dot_comm, hnorm]
    field_simp [hθ.ne', hdne, hnd_pos.ne']
  refine ⟨hasDerivAt_secular d u havoid, ⟨fun ⟨v, hv, he⟩ => hsec_of_eig v hv he, heig_of_sec⟩,
    hoverlap, ?_⟩
  intro Q hQQT hQTQ
  dsimp only
  have hequiv : ∀ w : Fin n → ℝ,
      (Q * Matrix.diagonal d * Qᵀ + θ • Matrix.vecMulVec (Q.mulVec u) (Q.mulVec u)).mulVec w =
        lam • w ↔ (diagPlusSpike d u θ).mulVec (Qᵀ.mulVec w) = lam • (Qᵀ.mulVec w) := by
    intro w
    have hQ : Q.mulVec (Qᵀ.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
    have hcong := conj_diagPlusSpike_mulVec Q hQTQ d u θ (Qᵀ.mulVec w)
    rw [hQ] at hcong
    constructor
    · intro hw
      rw [hw] at hcong
      have hT := congrArg Qᵀ.mulVec hcong
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec] at hT
      exact hT.symm
    · intro hx
      rw [hcong, hx, Matrix.mulVec_smul, hQ]
  have hne_iff : ∀ w : Fin n → ℝ, w ≠ 0 ↔ Qᵀ.mulVec w ≠ 0 := by
    intro w
    constructor
    · intro hw h0; apply hw
      have := congrArg Q.mulVec h0
      rw [Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    · intro h0 hw; exact h0 (by rw [hw, Matrix.mulVec_zero])
  constructor
  · constructor
    · rintro ⟨w, hw, he⟩
      exact hsec_of_eig (Qᵀ.mulVec w) ((hne_iff w).mp hw) ((hequiv w).mp he)
    · intro hsec
      rcases heig_of_sec hsec with ⟨v, hv, he⟩
      refine ⟨Q.mulVec v, ?_, ?_⟩
      · intro h0; apply hv
        have := congrArg Qᵀ.mulVec h0
        rw [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      · rw [conj_diagPlusSpike_mulVec Q hQTQ, he, Matrix.mulVec_smul]
  · intro w hw he
    have hQ : Q.mulVec (Qᵀ.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
    have hdot_eq : dot w (Q.mulVec u) = dot (Qᵀ.mulVec w) u := by
      conv_lhs => rw [← hQ]
      exact dot_mulVec_orth Q hQTQ (Qᵀ.mulVec w) u
    have hnorm_eq : normSq w = normSq (Qᵀ.mulVec w) := by
      conv_lhs => rw [← hQ]
      exact normSq_mulVec_orth Q hQTQ (Qᵀ.mulVec w)
    rw [hdot_eq, hnorm_eq]
    exact hoverlap (Qᵀ.mulVec w) ((hne_iff w).mp hw) ((hequiv w).mp he)

/-! ### Theorem 2: Sharp Outlier Emergence Threshold, Weyl Sandwich & Monotonicity -/

lemma tendsto_sub_inv_atTop_nhdsGT (a : ℝ) :
    Tendsto (fun lam : ℝ => (lam - a)⁻¹) (nhdsWithin a (Set.Ioi a)) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun lam : ℝ => lam - a) (nhds a) (nhds (a - a)) :=
      (continuous_id.sub continuous_const).continuousAt.tendsto
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact sub_pos.mpr (Set.mem_Ioi.mp hlam)

lemma tendsto_const_sub_inv_atTop_nhdsLT (a : ℝ) :
    Tendsto (fun lam : ℝ => (a - lam)⁻¹) (nhdsWithin a (Set.Iio a)) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun lam : ℝ => a - lam) (nhds a) (nhds (a - a)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact sub_pos.mpr (Set.mem_Iio.mp hlam)

lemma secular_tendsto_atTop_at_pole {n : ℕ} (d u : Fin n → ℝ) (i0 : Fin n)
    (hi0 : u i0 ≠ 0) (hmax : ∀ i, d i ≤ d i0) :
    Tendsto (secular d u) (nhdsWithin (d i0) (Set.Ioi (d i0))) atTop := by
  have hge : ∀ lam, d i0 < lam → u i0 ^ 2 / (lam - d i0) ≤ secular d u lam := fun lam hlam =>
    Finset.single_le_sum
      (fun j _ => div_nonneg (sq_nonneg _) (sub_pos.mpr (lt_of_le_of_lt (hmax j) hlam)).le)
      (Finset.mem_univ i0)
  have hdom : Tendsto (fun lam : ℝ => u i0 ^ 2 / (lam - d i0))
      (nhdsWithin (d i0) (Set.Ioi (d i0))) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_sub_inv_atTop_nhdsGT (d i0)).const_mul_atTop (sq_pos_of_ne_zero hi0)
  refine tendsto_atTop_mono' _ ?_ hdom
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact hge lam (Set.mem_Ioi.mp hlam)

lemma exists_unique_root_above {n : ℕ} (d u : Fin n → ℝ) (hu : u ≠ 0) {a θ : ℝ}
    (ha : ∀ i, d i ≤ a) (hθ : 0 < θ)
    (hlim : ∃ δ > 0, ∀ lam ∈ Set.Ioo a (a + δ), 1 < θ * secular d u lam) :
    ∃! lam : ℝ, a < lam ∧ θ * secular d u lam = 1 := by
  rcases hlim with ⟨δ, hδ, hbig⟩
  let x1 := a + δ / 2
  have hx1_gt : a < x1 := by dsimp only [x1]; linarith
  have hx1_big : 1 < θ * secular d u x1 := hbig x1 ⟨hx1_gt, by dsimp only [x1]; linarith⟩
  have hto0 : Tendsto (fun lam => θ * secular d u lam) atTop (nhds 0) := by
    simpa using (secular_tendsto_zero_atTop d u).const_mul θ
  rcases Filter.eventually_atTop.mp (hto0.eventually (Iio_mem_nhds zero_lt_one)) with ⟨M, hM⟩
  let x2 := max x1 M
  have hx1_le_x2 : x1 ≤ x2 := le_max_left _ _
  have hx2_small : θ * secular d u x2 < 1 := hM x2 (le_max_right _ _)
  have hcont : ContinuousOn (fun lam => θ * secular d u lam) (Set.Icc x1 x2) := by
    refine continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun i _ => ?_)
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun lam hlam => ?_
    exact (sub_pos.mpr (lt_of_le_of_lt (ha i) (lt_of_lt_of_le hx1_gt hlam.1))).ne'
  rcases intermediate_value_Icc' hx1_le_x2 hcont ⟨hx2_small.le, hx1_big.le⟩
    with ⟨lam, hlam_mem, hlam_eq⟩
  have hlam_gt : a < lam := lt_of_lt_of_le hx1_gt hlam_mem.1
  refine ⟨lam, ⟨hlam_gt, hlam_eq⟩, ?_⟩
  intro y ⟨hy_gt, hy_eq⟩
  have hsec_eq : secular d u y = secular d u lam := by nlinarith
  exact (secular_strictAntiOn d u hu).injOn
    (fun i => lt_of_le_of_lt (ha i) hy_gt)
    (fun i => lt_of_le_of_lt (ha i) hlam_gt) hsec_eq

/-- Sharp outlier emergence threshold, Weyl two-sided sandwich, strict monotonicity in `θ`,
and subcritical zero-overlap preservation for additive rank-1 perturbations of any diagonal
spectrum `d : Fin n → ℝ` (`n ≥ 1`) with unit spike `normSq u = 1`. -/
theorem additive_rank1_outlier_threshold_and_monotonicity {n : ℕ} [NeZero n]
    (d u : Fin n → ℝ) (hu : normSq u = 1) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    let dMax := Finset.univ.sup' hne d
    let dBar := ∑ i : Fin n, u i ^ 2 * d i
    (∀ θ lam : ℝ, 0 < θ → dMax < lam → θ * secular d u lam = 1 →
      dBar + θ ≤ lam ∧ lam ≤ dMax + θ) ∧
    (∀ θ₁ θ₂ lam₁ lam₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ → dMax < lam₁ → dMax < lam₂ →
      θ₁ * secular d u lam₁ = 1 → θ₂ * secular d u lam₂ = 1 → lam₁ < lam₂) ∧
    ((∀ i, d i = dMax → u i = 0) →
      0 < secular d u dMax ∧
      let θc := (secular d u dMax)⁻¹
      0 < θc ∧
      (∀ θ, 0 < θ → θ ≤ θc →
        (¬ ∃ lam > dMax, ∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v) ∧
        (∀ k, d k = dMax →
          (diagPlusSpike d u θ).mulVec (Pi.single k 1 : Fin n → ℝ) =
            dMax • (Pi.single k 1 : Fin n → ℝ) ∧
          dot (Pi.single k 1 : Fin n → ℝ) u = 0)) ∧
      (∀ θ, θc < θ →
        (∃! lam : ℝ, dMax < lam ∧ θ * secular d u lam = 1) ∧
        (∀ lam, dMax < lam → θ * secular d u lam = 1 →
          let v : Fin n → ℝ := fun i => u i / (lam - d i)
          v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v ∧ 0 < dot v u ^ 2 / normSq v))) ∧
    ((∃ i, d i = dMax ∧ u i ≠ 0) →
      ∀ θ, 0 < θ → ∃! lam : ℝ, dMax < lam ∧ θ * secular d u lam = 1) := by
  intro hne dMax dBar
  have hle_max : ∀ i : Fin n, d i ≤ dMax := fun i => Finset.le_sup' d (Finset.mem_univ i)
  have hune : u ≠ 0 := by
    intro h0
    have hz : normSq u = 0 := by rw [h0]; simp [normSq]
    linarith
  have hanti := secular_strictAntiOn d u hune
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Weyl/Jensen sandwich
    intro θ lam hθ hlam hsec
    have hpos : ∀ i, 0 < lam - d i := fun i => sub_pos.mpr (lt_of_le_of_lt (hle_max i) hlam)
    have hup : secular d u lam ≤ 1 / (lam - dMax) := by
      calc secular d u lam
          ≤ ∑ i : Fin n, u i ^ 2 / (lam - dMax) :=
            Finset.sum_le_sum fun i _ =>
              div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hlam) (by linarith [hle_max i])
        _ = (∑ i : Fin n, u i ^ 2) / (lam - dMax) := (Finset.sum_div _ _ _).symm
        _ = 1 / (lam - dMax) := by rw [show ∑ i, u i ^ 2 = normSq u from rfl, hu]
    have hupper : lam ≤ dMax + θ := by
      have h1 : 1 / θ ≤ 1 / (lam - dMax) := by
        calc 1 / θ = secular d u lam := by field_simp [hθ.ne']; linarith
          _ ≤ 1 / (lam - dMax) := hup
      linarith [(div_le_div_iff₀ hθ (sub_pos.mpr hlam)).mp h1]
    have hcs : (∑ i : Fin n, u i ^ 2) ^ 2 ≤
        (∑ i : Fin n, u i ^ 2 * (lam - d i)) * (∑ i : Fin n, u i ^ 2 / (lam - d i)) := by
      let f : Fin n → ℝ := fun i => u i * Real.sqrt (lam - d i)
      let g : Fin n → ℝ := fun i => u i / Real.sqrt (lam - d i)
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) f g
      have hlhs : ∑ i : Fin n, f i * g i = ∑ i : Fin n, u i ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          have hsq : Real.sqrt (lam - d i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
          simp only [f, g]; field_simp [hsq]
      have hf2 : ∑ i : Fin n, f i ^ 2 = ∑ i : Fin n, u i ^ 2 * (lam - d i) :=
        Finset.sum_congr rfl fun i _ => by simp only [f, mul_pow, Real.sq_sqrt (hpos i).le]
      have hg2 : ∑ i : Fin n, g i ^ 2 = ∑ i : Fin n, u i ^ 2 / (lam - d i) :=
        Finset.sum_congr rfl fun i _ => by simp only [g, div_pow, Real.sq_sqrt (hpos i).le]
      simpa only [hlhs, hf2, hg2] using hcs0
    have hlin : ∑ i : Fin n, u i ^ 2 * (lam - d i) = lam - dBar := by
      calc ∑ i : Fin n, u i ^ 2 * (lam - d i)
          = ∑ i : Fin n, (u i ^ 2 * lam - u i ^ 2 * d i) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, u i ^ 2) * lam - dBar := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = lam - dBar := by rw [show ∑ i, u i ^ 2 = normSq u from rfl, hu, one_mul]
    rw [show ∑ i, u i ^ 2 = normSq u from rfl, hu, one_pow, hlin,
      show ∑ i, u i ^ 2 / (lam - d i) = secular d u lam from rfl] at hcs
    have hlower : dBar + θ ≤ lam := by
      have : θ * 1 ≤ θ * ((lam - dBar) * secular d u lam) :=
        mul_le_mul_of_nonneg_left hcs hθ.le
      nlinarith
    exact ⟨hlower, hupper⟩
  · -- (b) Strict monotonicity in θ
    intro θ₁ θ₂ lam₁ lam₂ hθ₁ h12 hlam₁ hlam₂ hsec₁ hsec₂
    have hθ₂ : 0 < θ₂ := lt_trans hθ₁ h12
    have hlt : secular d u lam₂ < secular d u lam₁ := by
      have h1 : secular d u lam₁ = 1 / θ₁ := by field_simp [hθ₁.ne']; linarith
      have h2 : secular d u lam₂ = 1 / θ₂ := by field_simp [hθ₂.ne']; linarith
      rw [h1, h2]; exact one_div_lt_one_div_of_lt hθ₁ h12
    by_contra hnot; push_neg at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · rw [heq] at hlt; exact lt_irrefl _ hlt
    · have := hanti (fun i => lt_of_le_of_lt (hle_max i) hlam₂)
        (fun i => lt_of_le_of_lt (hle_max i) hlam₁) hgt
      linarith
  · -- (c) Orthogonal to top eigenspace: sharp θ_c > 0
    intro horth
    have hterm_nonneg : ∀ i : Fin n, 0 ≤ u i ^ 2 / (dMax - d i) := fun i => by
      by_cases he : d i = dMax
      · simp [horth i he]
      · exact div_nonneg (sq_nonneg _) (sub_pos.mpr (lt_of_le_of_ne (hle_max i) he)).le
    have hexu : ∃ i, u i ≠ 0 := by
      by_contra h; push_neg at h; exact hune (funext h)
    rcases hexu with ⟨i0, hi0⟩
    have hdi0_lt : d i0 < dMax := lt_of_le_of_ne (hle_max i0) fun he => hi0 (horth i0 he)
    have hG_pos : 0 < secular d u dMax :=
      lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hi0) (sub_pos.mpr hdi0_lt))
        (Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ i0))
    have hθc_pos : 0 < (secular d u dMax)⁻¹ := inv_pos.mpr hG_pos
    have hstrict_below : ∀ lam > dMax, secular d u lam < secular d u dMax := by
      intro lam hlam
      refine Finset.sum_lt_sum ?_ ⟨i0, Finset.mem_univ i0, ?_⟩
      · intro i _
        by_cases he : d i = dMax
        · simp [horth i he]
        · exact div_le_div_of_nonneg_left (sq_nonneg _)
            (sub_pos.mpr (lt_of_le_of_ne (hle_max i) he)) (by linarith)
      · exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hi0) (sub_pos.mpr hdi0_lt) (by linarith)
    refine ⟨hG_pos, hθc_pos, ?_, ?_⟩
    · intro θ hθ hθle
      constructor
      · rintro ⟨lam, hlam, v, hv, heig⟩
        have havoid : ∀ i, d i ≠ lam := fun i => (lt_of_le_of_lt (hle_max i) hlam).ne
        have hsec := (additive_rank1_secular_and_overlap d u hθ havoid).2.1.mp ⟨v, hv, heig⟩
        have hlt := hstrict_below lam hlam
        have hle : θ * secular d u dMax ≤ 1 := by
          simpa [hG_pos.ne'] using mul_le_mul_of_nonneg_right hθle hG_pos.le
        have : θ * secular d u lam < θ * secular d u dMax := mul_lt_mul_of_pos_left hlt hθ
        linarith
      · intro k hk
        have huk : u k = 0 := horth k hk
        have hdot0 : dot (Pi.single k (1 : ℝ)) u = 0 := by
          unfold dot; simp [Pi.single_apply, huk]
        refine ⟨?_, hdot0⟩
        ext i
        rw [diagPlusSpike_mulVec, dot_comm, hdot0]
        simp only [mul_zero, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i = k
        · subst hi; simp [hk]
        · simp [hi]
    · intro θ hθgt
      have hθ : 0 < θ := lt_trans hθc_pos hθgt
      have hbig_at_max : 1 < θ * secular d u dMax := by
        simpa [hG_pos.ne'] using mul_lt_mul_of_pos_right hθgt hG_pos
      have hcont_at : ContinuousAt (fun lam => θ * secular d u lam) dMax := by
        refine continuousAt_const.mul ?_
        have hsum : ContinuousAt (fun lam => ∑ i : Fin n, u i ^ 2 / (lam - d i)) dMax := by
          change Tendsto _ (nhds dMax) (nhds _)
          refine tendsto_finset_sum Finset.univ fun i _ => ?_
          by_cases he : d i = dMax
          · simp only [horth i he, zero_pow two_ne_zero, zero_div]
            exact continuousAt_const.tendsto
          · exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
              (sub_ne_zero.mpr (Ne.symm he))).tendsto
        exact hsum
      have hev : ∀ᶠ lam in nhds dMax, 1 < θ * secular d u lam :=
        hcont_at.eventually (Ioi_mem_nhds hbig_at_max)
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
      have huniq := exists_unique_root_above d u hune hle_max hθ ⟨δ, hδ, fun lam hlam =>
        hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlam.1)]; linarith [hlam.2])⟩
      refine ⟨huniq, ?_⟩
      intro lam hlam hsec
      have havoid : ∀ i, d i ≠ lam := fun i => (lt_of_le_of_lt (hle_max i) hlam).ne
      have hT1 := additive_rank1_secular_and_overlap d u hθ havoid
      let v : Fin n → ℝ := fun i => u i / (lam - d i)
      have hdot_v : dot u v = secular d u lam :=
        Finset.sum_congr rfl fun i _ => by simp only [v]; ring
      have hvne : v ≠ 0 := by
        intro hv0
        have : secular d u lam = 0 := by rw [← hdot_v, hv0]; simp [dot]
        rw [this, mul_zero] at hsec; exact zero_ne_one hsec
      have heig : (diagPlusSpike d u θ).mulVec v = lam • v := by
        ext i
        rw [diagPlusSpike_mulVec, hdot_v, hsec, Pi.smul_apply, smul_eq_mul]
        have hsub : lam - d i ≠ 0 := sub_ne_zero.mpr (havoid i).symm
        simp only [v]; field_simp [hsub]; ring
      have hov_eq := hT1.2.2.1 v hvne heig
      have hnd_pos : 0 < secularNegDeriv d u lam :=
        lt_of_lt_of_le
          (div_pos (sq_pos_of_ne_zero hi0)
            (sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt (hle_max i0) hlam))))
          (Finset.single_le_sum (f := fun j => u j ^ 2 / (lam - d j) ^ 2)
            (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i0))
      have hov_pos : 0 < dot v u ^ 2 / normSq v := by
        rw [hov_eq]; exact div_pos one_pos (mul_pos (sq_pos_of_pos hθ) hnd_pos)
      exact ⟨hvne, heig, hov_pos⟩
  · -- (d) Spike overlaps top eigenspace: θ_c = 0
    rintro ⟨i0, hi0_eq, hi0_ne⟩ θ hθ
    have hmax_i0 : ∀ i, d i ≤ d i0 := fun i => hi0_eq ▸ hle_max i
    have hlim_top := (secular_tendsto_atTop_at_pole d u i0 hi0_ne hmax_i0).const_mul_atTop hθ
    have hev : ∀ᶠ lam in nhdsWithin dMax (Set.Ioi dMax), 1 < θ * secular d u lam := by
      rw [← hi0_eq]; exact hlim_top.eventually (Ioi_mem_atTop 1)
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
    exact exists_unique_root_above d u hune hle_max hθ ⟨δ, hδ, fun lam hlam =>
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlam.1)]; linarith [hlam.2],
        hlam.1⟩⟩

/-! ### Theorem 3: Exact Strict Cauchy Eigenvalue Interlacing -/

lemma secular_tendsto_atTop_from_right {m : ℕ} (d u : Fin m → ℝ) (k : Fin m)
    (hstrict : StrictMono d) (huk : u k ≠ 0) :
    Tendsto (secular d u) (nhdsWithin (d k) (Set.Ioi (d k))) atTop := by
  have hrest_cont : ContinuousAt
      (fun lam => ∑ j ∈ Finset.univ.erase k, u j ^ 2 / (lam - d j)) (d k) := by
    change Tendsto _ (nhds (d k)) (nhds _)
    refine tendsto_finset_sum _ fun j hj => ?_
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hstrict.injective.ne (Finset.ne_of_mem_erase hj).symm))).tendsto
  let C := (∑ j ∈ Finset.univ.erase k, u j ^ 2 / (d k - d j)) - 1
  have hC : ∀ᶠ lam in nhdsWithin (d k) (Set.Ioi (d k)),
      C ≤ ∑ j ∈ Finset.univ.erase k, u j ^ 2 / (lam - d j) :=
    ((hrest_cont.eventually (Ioi_mem_nhds (show C < _ by simp [C]))).mono fun _ h => h.le).filter_mono
      nhdsWithin_le_nhds
  have hdom : Tendsto (fun lam : ℝ => u k ^ 2 / (lam - d k) + C)
      (nhdsWithin (d k) (Set.Ioi (d k))) atTop := by
    simpa [div_eq_mul_inv] using
      ((tendsto_sub_inv_atTop_nhdsGT (d k)).const_mul_atTop (sq_pos_of_ne_zero huk)).atTop_add
        tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hdom
  filter_upwards [hC] with lam hlam
  unfold secular
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  linarith

lemma secular_tendsto_atBot_from_left {m : ℕ} (d u : Fin m → ℝ) (k : Fin m)
    (hstrict : StrictMono d) (huk : u k ≠ 0) :
    Tendsto (secular d u) (nhdsWithin (d k) (Set.Iio (d k))) atBot := by
  have hrest_cont : ContinuousAt
      (fun lam => ∑ j ∈ Finset.univ.erase k, u j ^ 2 / (lam - d j)) (d k) := by
    change Tendsto _ (nhds (d k)) (nhds _)
    refine tendsto_finset_sum _ fun j hj => ?_
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hstrict.injective.ne (Finset.ne_of_mem_erase hj).symm))).tendsto
  let C := (∑ j ∈ Finset.univ.erase k, u j ^ 2 / (d k - d j)) + 1
  have hC : ∀ᶠ lam in nhdsWithin (d k) (Set.Iio (d k)),
      ∑ j ∈ Finset.univ.erase k, u j ^ 2 / (lam - d j) ≤ C :=
    ((hrest_cont.eventually (Iio_mem_nhds (show _ < C by simp [C]))).mono fun _ h => h.le).filter_mono
      nhdsWithin_le_nhds
  have hdom : Tendsto (fun lam : ℝ => -(u k ^ 2 / (d k - lam)) + C)
      (nhdsWithin (d k) (Set.Iio (d k))) atBot := by
    have hpos : Tendsto (fun lam : ℝ => u k ^ 2 / (d k - lam))
        (nhdsWithin (d k) (Set.Iio (d k))) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_sub_inv_atTop_nhdsLT (d k)).const_mul_atTop (sq_pos_of_ne_zero huk)
    exact (tendsto_neg_atTop_atBot.comp hpos).atBot_add tendsto_const_nhds
  refine tendsto_atBot_mono' _ ?_ hdom
  filter_upwards [hC] with lam hlam
  unfold secular
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hneg : u k ^ 2 / (lam - d k) = -(u k ^ 2 / (d k - lam)) := by
    rw [show lam - d k = -(d k - lam) by ring, div_neg]
  linarith

/-- Full strict Cauchy eigenvalue interlacing for strictly ordered spectra `d : Fin m → ℝ`
with nonvanishing spike components `∀ k, u k ≠ 0` and `θ > 0`: there exist `m` exact
eigenvalues `lam : Fin m → ℝ` of `diagPlusSpike d u θ` solving `θ * secular d u (lam k) = 1`
with `d 0 < lam 0 < d 1 < lam 1 < ... < d (m-1) < lam (m-1)`. -/
theorem additive_rank1_cauchy_interlacing {m : ℕ} [NeZero m] (d u : Fin m → ℝ)
    (hstrict : StrictMono d) (hu : ∀ k, u k ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ lam : Fin m → ℝ,
      (∀ k, d k < lam k) ∧
      (∀ k (hk : k.val + 1 < m), lam k < d ⟨k.val + 1, hk⟩) ∧
      (∀ k, θ * secular d u (lam k) = 1) ∧
      (∀ k, ∃ v : Fin m → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam k • v) := by
  have hgap : ∀ k : Fin m, ∃ x : ℝ,
      d k < x ∧ (∀ hk : k.val + 1 < m, x < d ⟨k.val + 1, hk⟩) ∧
      θ * secular d u x = 1 := by
    intro k
    by_cases hk : k.val + 1 < m
    · let kn : Fin m := ⟨k.val + 1, hk⟩
      have hdk_lt : d k < d kn := hstrict (by show k.val < k.val + 1; omega)
      have htop := (secular_tendsto_atTop_from_right d u k hstrict (hu k)).const_mul_atTop hθ
      have hbot := (secular_tendsto_atBot_from_left d u kn hstrict (hu kn)).const_mul_atBot hθ
      rcases Metric.mem_nhdsWithin_iff.mp (htop.eventually (Ioi_mem_atTop 1)) with ⟨δ₁, hδ₁, hb₁⟩
      rcases Metric.mem_nhdsWithin_iff.mp (hbot.eventually (Iio_mem_atBot 1)) with ⟨δ₂, hδ₂, hb₂⟩
      let ε := min (min δ₁ δ₂) (d kn - d k) / 3
      have hε : 0 < ε := by
        have hm : 0 < min (min δ₁ δ₂) (d kn - d k) :=
          lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hdk_lt)
        dsimp only [ε]; linarith
      let x1 := d k + ε
      let x2 := d kn - ε
      have hx1_gt : d k < x1 := by dsimp only [x1]; linarith
      have hx2_lt : x2 < d kn := by dsimp only [x2]; linarith
      have hx1_le_x2 : x1 ≤ x2 := by
        have h3 : 3 * ε ≤ d kn - d k := by
          have hm : min (min δ₁ δ₂) (d kn - d k) ≤ d kn - d k := min_le_right _ _
          dsimp only [ε]; linarith
        dsimp only [x1, x2]; linarith
      have hε_δ₁ : ε < δ₁ := by
        have hm : min (min δ₁ δ₂) (d kn - d k) ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
        dsimp only [ε]; linarith
      have hε_δ₂ : ε < δ₂ := by
        have hm : min (min δ₁ δ₂) (d kn - d k) ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
        dsimp only [ε]; linarith
      have h1big : 1 < θ * secular d u x1 := hb₁ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx1_gt)]
        dsimp only [x1]; linarith, hx1_gt⟩
      have h2small : θ * secular d u x2 < 1 := hb₂ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx2_lt)]
        dsimp only [x2]; linarith, hx2_lt⟩
      have havoid_Icc : ∀ x ∈ Set.Icc x1 x2, ∀ j : Fin m, d j ≠ x := by
        intro x hx j
        by_cases hj : j ≤ k
        · exact (lt_of_le_of_lt (hstrict.monotone hj) (lt_of_lt_of_le hx1_gt hx.1)).ne
        · have hjge : kn ≤ j := by
            show k.val + 1 ≤ j.val; have : ¬ j.val ≤ k.val := hj; omega
          exact (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hx2_lt (hstrict.monotone hjge))).ne'
      have hcont : ContinuousOn (fun x => θ * secular d u x) (Set.Icc x1 x2) := by
        refine continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun j _ => ?_)
        refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx => ?_
        exact sub_ne_zero.mpr (havoid_Icc x hx j).symm
      rcases intermediate_value_Icc' hx1_le_x2 hcont ⟨h2small.le, h1big.le⟩
        with ⟨x, hxmem, hxeq⟩
      exact ⟨x, lt_of_lt_of_le hx1_gt hxmem.1, fun _ => lt_of_le_of_lt hxmem.2 hx2_lt, hxeq⟩
    · have hkmax : ∀ j : Fin m, d j ≤ d k := fun j =>
        hstrict.monotone (by show j.val ≤ k.val; omega)
      have hune : u ≠ 0 := fun h0 => hu k (by rw [h0]; rfl)
      have hlim := (secular_tendsto_atTop_at_pole d u k (hu k) hkmax).const_mul_atTop hθ
      rcases Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_atTop 1)) with ⟨δ, hδ, hb⟩
      rcases exists_unique_root_above d u hune hkmax hθ ⟨δ, hδ, fun x hx =>
        hb ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2],
          hx.1⟩⟩ with ⟨x, ⟨hxgt, hxeq⟩, _⟩
      exact ⟨x, hxgt, fun hk' => absurd hk' hk, hxeq⟩
  choose lam hgt hlt hsec using hgap
  refine ⟨lam, hgt, hlt, hsec, fun k => ?_⟩
  have havoid : ∀ j : Fin m, d j ≠ lam k := by
    intro j
    by_cases hj : j ≤ k
    · exact (lt_of_le_of_lt (hstrict.monotone hj) (hgt k)).ne
    · have hk' : k.val + 1 < m := by have : ¬ j.val ≤ k.val := hj; omega
      have hjge : (⟨k.val + 1, hk'⟩ : Fin m) ≤ j := by
        show k.val + 1 ≤ j.val; have : ¬ j.val ≤ k.val := hj; omega
      exact (lt_of_lt_of_le (hlt k hk') (hstrict.monotone hjge)).ne'
  exact (additive_rank1_secular_and_overlap d u hθ havoid).2.1.mpr (hsec k)

/-! ### Theorem 4: Exact Multiplicative Rank-1 Spiked Covariance Secular & Overlap Law -/

lemma covSqrt_mulVec {n : ℕ} (u v : Fin n → ℝ) (θ : ℝ) :
    (covSqrt u θ).mulVec v = v + ((Real.sqrt (1 + θ) - 1) * dot u v) • u := by
  simp only [covSqrt, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
    smul_smul]

lemma covInvSqrt_mulVec {n : ℕ} (u v : Fin n → ℝ) (θ : ℝ) :
    (covInvSqrt u θ).mulVec v = v + (((Real.sqrt (1 + θ))⁻¹ - 1) * dot u v) • u := by
  simp only [covInvSqrt, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
    smul_smul]

lemma rank1_mul_self {n : ℕ} (u : Fin n → ℝ) (hu : normSq u = 1) :
    Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc ∑ k : Fin n, u i * u k * (u k * u j)
      = (u i * u j) * ∑ k : Fin n, u k ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = u i * u j := by rw [show ∑ k, u k ^ 2 = normSq u from rfl, hu, mul_one]

lemma add_smul_rank1_mul {n : ℕ} (u : Fin n → ℝ) (hu : normSq u = 1) (a b : ℝ) :
    (1 + a • Matrix.vecMulVec u u) * (1 + b • Matrix.vecMulVec u u) =
      1 + (a + b + a * b) • Matrix.vecMulVec u u := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, rank1_mul_self u hu, smul_smul, add_assoc, ← add_smul, ← add_smul]
  congr 2; ring

lemma covSqrt_mul_covInvSqrt {n : ℕ} (u : Fin n → ℝ) (hu : normSq u = 1) {θ : ℝ} (hθ : 0 < θ) :
    covSqrt u θ * covInvSqrt u θ = 1 ∧ covInvSqrt u θ * covSqrt u θ = 1 ∧
    covSqrt u θ * covSqrt u θ = 1 + θ • Matrix.vecMulVec u u := by
  have hs_pos : 0 < Real.sqrt (1 + θ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + θ) ^ 2 = 1 + θ := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold covSqrt covInvSqrt; rw [add_smul_rank1_mul u hu]
    have hc : (Real.sqrt (1 + θ) - 1) + ((Real.sqrt (1 + θ))⁻¹ - 1) +
        (Real.sqrt (1 + θ) - 1) * ((Real.sqrt (1 + θ))⁻¹ - 1) = 0 := by
      field_simp [hs_pos.ne']; ring
    rw [hc, zero_smul, add_zero]
  · unfold covSqrt covInvSqrt; rw [add_smul_rank1_mul u hu]
    have hc : ((Real.sqrt (1 + θ))⁻¹ - 1) + (Real.sqrt (1 + θ) - 1) +
        ((Real.sqrt (1 + θ))⁻¹ - 1) * (Real.sqrt (1 + θ) - 1) = 0 := by
      field_simp [hs_pos.ne']; ring
    rw [hc, zero_smul, add_zero]
  · unfold covSqrt; rw [add_smul_rank1_mul u hu]
    have hc : (Real.sqrt (1 + θ) - 1) + (Real.sqrt (1 + θ) - 1) +
        (Real.sqrt (1 + θ) - 1) * (Real.sqrt (1 + θ) - 1) = θ := by nlinarith [hsq]
    rw [hc]

lemma covInvSqrt_sq_mulVec {n : ℕ} (u : Fin n → ℝ) (hu : normSq u = 1) {θ : ℝ} (hθ : 0 < θ)
    (z : Fin n → ℝ) :
    (covInvSqrt u θ).mulVec ((covInvSqrt u θ).mulVec z) =
      z - (θ / (1 + θ) * dot u z) • u := by
  have hs_pos : 0 < Real.sqrt (1 + θ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + θ) ^ 2 = 1 + θ := Real.sq_sqrt (by linarith)
  have hc : ((Real.sqrt (1 + θ))⁻¹ - 1) + ((Real.sqrt (1 + θ))⁻¹ - 1) +
      ((Real.sqrt (1 + θ))⁻¹ - 1) * ((Real.sqrt (1 + θ))⁻¹ - 1) = -(θ / (1 + θ)) := by
    field_simp [hs_pos.ne']; nlinarith [hsq]
  rw [Matrix.mulVec_mulVec]
  unfold covInvSqrt
  rw [add_smul_rank1_mul u hu, hc, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, smul_smul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact finite-dimensional multiplicative spiked-covariance secular equation
`λ G(λ) = (1 + θ)/θ` and exact squared eigenvector overlap formula
`⟨v, u⟩² / ‖v‖² = 1 / ((θ²/(1+θ)) (λ² (-G'(λ))) - θ)` for `Σ^{1/2} diag(d) Σ^{1/2}`. -/
theorem multiplicative_rank1_secular_and_overlap {n : ℕ} (d u : Fin n → ℝ)
    (hu : normSq u = 1) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (havoid : ∀ i, d i ≠ lam) :
    ((∃ v : Fin n → ℝ, v ≠ 0 ∧ (multSpike d u θ).mulVec v = lam • v) ↔
      lam * secular d u lam = (1 + θ) / θ) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → (multSpike d u θ).mulVec v = lam • v →
      dot v u ^ 2 / normSq v =
        1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * secularNegDeriv d u lam) - θ)) := by
  have hs_pos : 0 < Real.sqrt (1 + θ) := Real.sqrt_pos.mpr (by linarith)
  have h1θ : 0 < 1 + θ := by linarith
  have hsq : Real.sqrt (1 + θ) ^ 2 = 1 + θ := Real.sq_sqrt h1θ.le
  obtain ⟨hSI, hIS, _⟩ := covSqrt_mul_covInvSqrt u hu hθ
  have hdu : dot u u = 1 := by rw [dot_self, hu]
  have hdot_inv_u : ∀ z : Fin n → ℝ,
      dot ((covInvSqrt u θ).mulVec z) u = (Real.sqrt (1 + θ))⁻¹ * dot u z := by
    intro z
    rw [covInvSqrt_mulVec]
    unfold dot at hdu ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, z i * u i = ∑ i : Fin n, u i * z i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ∑ i : Fin n, ((Real.sqrt (1 + θ))⁻¹ - 1) * (∑ j, u j * z j) * u i * u i =
        ((Real.sqrt (1 + θ))⁻¹ - 1) * (∑ j, u j * z j) * ∑ i, u i * u i := by
      calc ∑ i : Fin n, ((Real.sqrt (1 + θ))⁻¹ - 1) * (∑ j, u j * z j) * u i * u i
          = ∑ i : Fin n, ((Real.sqrt (1 + θ))⁻¹ - 1) * (∑ j, u j * z j) * (u i * u i) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = ((Real.sqrt (1 + θ))⁻¹ - 1) * (∑ j, u j * z j) * ∑ i, u i * u i :=
            (Finset.mul_sum _ _ _).symm
    rw [h1, h2, hdu]; ring
  have hnorm_inv : ∀ z : Fin n → ℝ,
      normSq ((covInvSqrt u θ).mulVec z) = normSq z - θ / (1 + θ) * dot u z ^ 2 := by
    intro z
    have hsym : (covInvSqrt u θ)ᵀ = covInvSqrt u θ := by
      ext i j; simp [covInvSqrt, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    calc normSq ((covInvSqrt u θ).mulVec z)
        = dot ((covInvSqrt u θ).mulVec z) ((covInvSqrt u θ).mulVec z) := (dot_self _).symm
      _ = dot z ((covInvSqrt u θ)ᵀ.mulVec ((covInvSqrt u θ).mulVec z)) :=
          dot_mulVec_transpose _ _ _
      _ = dot z (z - (θ / (1 + θ) * dot u z) • u) := by
          rw [hsym, covInvSqrt_sq_mulVec u hu hθ z]
      _ = normSq z - θ / (1 + θ) * dot u z ^ 2 := by
          unfold dot normSq
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ i : Fin n, z i * z i = ∑ i : Fin n, z i ^ 2 :=
            Finset.sum_congr rfl fun i _ => (sq (z i)).symm
          have h2 : ∑ i : Fin n, z i * (θ / (1 + θ) * (∑ j, u j * z j) * u i) =
              θ / (1 + θ) * (∑ j, u j * z j) * ∑ i, u i * z i := by
            calc ∑ i : Fin n, z i * (θ / (1 + θ) * (∑ j, u j * z j) * u i)
                = ∑ i : Fin n, (θ / (1 + θ) * (∑ j, u j * z j)) * (u i * z i) :=
                  Finset.sum_congr rfl fun i _ => by ring
              _ = θ / (1 + θ) * (∑ j, u j * z j) * ∑ i, u i * z i :=
                  (Finset.mul_sum _ _ _).symm
          rw [h1, h2]; ring
  have hcancel_left : ∀ v : Fin n → ℝ, (covInvSqrt u θ).mulVec ((covSqrt u θ).mulVec v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, hIS, Matrix.one_mulVec]
  have hcancel_right : ∀ z : Fin n → ℝ, (covSqrt u θ).mulVec ((covInvSqrt u θ).mulVec z) = z := by
    intro z; rw [Matrix.mulVec_mulVec, hSI, Matrix.one_mulVec]
  have hzeq : ∀ v : Fin n → ℝ,
      (multSpike d u θ).mulVec v = lam • v ↔
        ∀ i, (covSqrt u θ).mulVec v i =
          (lam * θ / (1 + θ) * dot u ((covSqrt u θ).mulVec v)) * (u i / (lam - d i)) := by
    intro v
    set z := (covSqrt u θ).mulVec v
    constructor
    · intro hv i
      have h1 := congrArg (covInvSqrt u θ).mulVec hv
      have hmult : (covInvSqrt u θ).mulVec ((multSpike d u θ).mulVec v) =
          (Matrix.diagonal d).mulVec z := by
        unfold multSpike
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcancel_left]
      rw [hmult, Matrix.mulVec_smul] at h1
      have h2 : (covInvSqrt u θ).mulVec v = z - (θ / (1 + θ) * dot u z) • u := by
        conv_lhs => rw [← hcancel_left v]
        exact covInvSqrt_sq_mulVec u hu hθ z
      rw [h2] at h1
      have hi := congrFun h1 i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
      have hsub : lam - d i ≠ 0 := sub_ne_zero.mpr (havoid i).symm
      field_simp [hsub, h1θ.ne'] at hi ⊢; linarith
    · intro hz
      have h1 : (Matrix.diagonal d).mulVec z = lam • (covInvSqrt u θ).mulVec v := by
        have h2 : (covInvSqrt u θ).mulVec v = z - (θ / (1 + θ) * dot u z) • u := by
          conv_lhs => rw [← hcancel_left v]
          exact covInvSqrt_sq_mulVec u hu hθ z
        rw [h2]; ext i
        have hsub : lam - d i ≠ 0 := sub_ne_zero.mpr (havoid i).symm
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hmul : (lam - d i) * z i = (lam * θ / (1 + θ) * dot u z) * u i := by
          rw [hz i]; field_simp [hsub]
        field_simp [h1θ.ne'] at hmul ⊢; linarith
      have hS := congrArg (covSqrt u θ).mulVec h1
      rw [Matrix.mulVec_smul, hcancel_right] at hS
      unfold multSpike
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact hS
  have hzne_dot : ∀ v : Fin n → ℝ, v ≠ 0 → (multSpike d u θ).mulVec v = lam • v →
      dot u ((covSqrt u θ).mulVec v) ≠ 0 := by
    intro v hv heig hd0
    have hz0 : (covSqrt u θ).mulVec v = 0 := by
      ext i; rw [(hzeq v).mp heig i, hd0]; simp
    apply hv
    rw [← hcancel_left v, hz0, Matrix.mulVec_zero]
  have hsec_of_eig : ∀ v : Fin n → ℝ, v ≠ 0 → (multSpike d u θ).mulVec v = lam • v →
      lam * secular d u lam = (1 + θ) / θ := by
    intro v hv heig
    set z := (covSqrt u θ).mulVec v
    have hz := (hzeq v).mp heig
    have hdne := hzne_dot v hv heig
    have hsum : dot u z = (lam * θ / (1 + θ) * dot u z) * secular d u lam := by
      unfold dot secular
      calc ∑ i : Fin n, u i * z i
          = ∑ i : Fin n, u i * ((lam * θ / (1 + θ) * dot u z) * (u i / (lam - d i))) :=
            Finset.sum_congr rfl fun i _ => by dsimp only [z]; rw [hz i]
        _ = ∑ i : Fin n, (lam * θ / (1 + θ) * dot u z) * (u i ^ 2 / (lam - d i)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (lam * θ / (1 + θ) * dot u z) * ∑ i : Fin n, u i ^ 2 / (lam - d i) :=
            (Finset.mul_sum _ _ _).symm
    have h1 : lam * θ / (1 + θ) * secular d u lam = 1 := by
      have : (lam * θ / (1 + θ) * secular d u lam - 1) * dot u z = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hdne]
    field_simp [hθ.ne', h1θ.ne'] at h1 ⊢; linarith
  constructor
  · constructor
    · rintro ⟨v, hv, heig⟩; exact hsec_of_eig v hv heig
    · intro hsec
      let z : Fin n → ℝ := fun i => u i / (lam - d i)
      let v : Fin n → ℝ := (covInvSqrt u θ).mulVec z
      have hdot_z : dot u z = secular d u lam :=
        Finset.sum_congr rfl fun i _ => by simp only [z]; ring
      have hsec_pos : 0 < secular d u lam := by
        have : 0 < (1 + θ) / θ := div_pos h1θ hθ; nlinarith
      have hvne : v ≠ 0 := by
        intro hv0
        have hz0 : z = 0 := by rw [← hcancel_right z]; change (covSqrt u θ).mulVec v = 0; rw [hv0, Matrix.mulVec_zero]
        have : secular d u lam = 0 := by rw [← hdot_z, hz0]; simp [dot]
        linarith
      refine ⟨v, hvne, (hzeq v).mpr ?_⟩
      have hzv : (covSqrt u θ).mulVec v = z := hcancel_right z
      rw [hzv, hdot_z]
      intro i
      have hc : lam * θ / (1 + θ) * secular d u lam = 1 := by
        field_simp [hθ.ne'] at hsec; field_simp [h1θ.ne']; linarith
      rw [hc, one_mul]
  · intro v hv heig
    set z := (covSqrt u θ).mulVec v
    have hz := (hzeq v).mp heig
    have hdne := hzne_dot v hv heig
    have hv_eq : v = (covInvSqrt u θ).mulVec z := (hcancel_left v).symm
    have hsec := hsec_of_eig v hv heig
    have hnorm_z : normSq z = (lam * θ / (1 + θ) * dot u z) ^ 2 * secularNegDeriv d u lam := by
      unfold normSq secularNegDeriv
      calc ∑ i : Fin n, z i ^ 2
          = ∑ i : Fin n, ((lam * θ / (1 + θ) * dot u z) * (u i / (lam - d i))) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by dsimp only [z]; rw [hz i]
        _ = ∑ i : Fin n, (lam * θ / (1 + θ) * dot u z) ^ 2 * (u i ^ 2 / (lam - d i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by rw [mul_pow, div_pow]
        _ = (lam * θ / (1 + θ) * dot u z) ^ 2 * ∑ i : Fin n, u i ^ 2 / (lam - d i) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
    have hv_dot : dot v u ^ 2 = dot u z ^ 2 / (1 + θ) := by
      rw [hv_eq, hdot_inv_u, mul_pow, inv_pow, hsq]; ring
    have hv_norm : normSq v = dot u z ^ 2 / (1 + θ) *
        ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * secularNegDeriv d u lam) - θ) := by
      rw [hv_eq, hnorm_inv, hnorm_z]
      field_simp [h1θ.ne']
    have hnum_pos : 0 < dot u z ^ 2 / (1 + θ) := div_pos (sq_pos_of_ne_zero hdne) h1θ
    have hden_pos : 0 < (θ ^ 2 / (1 + θ)) * (lam ^ 2 * secularNegDeriv d u lam) - θ := by
      have hvpos := normSq_pos_of_ne_zero hv
      rw [hv_norm] at hvpos
      exact pos_of_mul_pos_right hvpos hnum_pos.le
    rw [hv_dot, hv_norm]
    have hden' : θ * lam ^ 2 * secularNegDeriv d u lam - (1 + θ) ≠ 0 := by
      have : θ / (1 + θ) * (θ * lam ^ 2 * secularNegDeriv d u lam - (1 + θ)) =
          (θ ^ 2 / (1 + θ)) * (lam ^ 2 * secularNegDeriv d u lam) - θ := by
        field_simp [h1θ.ne']
      intro hz; rw [hz, mul_zero] at this; linarith
    field_simp [hnum_pos.ne', hden_pos.ne', hdne, hden']; exact div_self hdne

/-! ### Theorem 5: Analytic Marchenko-Pastur Stieltjes Equation & Sharp BBP Phase Transition -/

lemma mpZ_ge_edge {γ g : ℝ} (hγ : 0 < γ) (hg0 : 0 < g) (hg1 : g < 1) :
    mpEdgePlus γ ≤ mpZ γ g ∧ (mpZ γ g = mpEdgePlus γ ↔ g = 1 / (1 + Real.sqrt γ)) := by
  have h1g : 0 < 1 - g := sub_pos.mpr hg1
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hdiff : mpZ γ g - mpEdgePlus γ =
      (1 - (1 + Real.sqrt γ) * g) ^ 2 / (g * (1 - g)) := by
    unfold mpZ mpEdgePlus; field_simp [hg0.ne', h1g.ne']; nlinarith [hsq]
  constructor
  · have : 0 ≤ mpZ γ g - mpEdgePlus γ := by
      rw [hdiff]; exact div_nonneg (sq_nonneg _) (mul_pos hg0 h1g).le
    linarith
  · constructor
    · intro heq
      have h0 : (1 - (1 + Real.sqrt γ) * g) ^ 2 / (g * (1 - g)) = 0 := by linarith
      have hsq0 := (div_eq_zero_iff.mp h0).resolve_right (mul_pos hg0 h1g).ne'
      have hlin : (1 + Real.sqrt γ) * g = 1 := by nlinarith
      field_simp [show (1 + Real.sqrt γ) ≠ 0 by linarith]; linarith
    · intro hg
      have h0 : 1 - (1 + Real.sqrt γ) * g = 0 := by
        rw [hg]; field_simp [show (1 + Real.sqrt γ) ≠ 0 by linarith]; ring
      rw [show mpZ γ g = mpEdgePlus γ + (1 - (1 + Real.sqrt γ) * g) ^ 2 / (g * (1 - g))
        by linarith, h0]; simp

lemma hasDerivAt_mpZ {γ g : ℝ} (hg0 : g ≠ 0) (hg1 : g ≠ 1) :
    HasDerivAt (mpZ γ) (γ / (1 - g) ^ 2 - 1 / g ^ 2) g := by
  have h1 : HasDerivAt (fun x => 1 / x) (-(1 / g ^ 2)) g := by
    convert hasDerivAt_inv hg0 using 1
    · funext x; exact one_div x
    · ring
  have h2 : HasDerivAt (fun x => γ / (1 - x)) (γ / (1 - g) ^ 2) g := by
    have hsub : HasDerivAt (fun x => 1 - x) (-1) g := by
      simpa using (hasDerivAt_const g (1 : ℝ)).sub (hasDerivAt_id g)
    have hinv : HasDerivAt (fun x => (1 - x)⁻¹) (1 / (1 - g) ^ 2) g := by
      convert hsub.inv (sub_ne_zero.mpr hg1.symm) using 1; ring
    simpa [div_eq_mul_inv] using hinv.const_mul γ
  convert h1.add h2 using 1
  ring

lemma mp_disc_eq {γ lam : ℝ} (hγ : 0 < γ) :
    (lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ) = (lam + 1 - γ) ^ 2 - 4 * lam ∧
    (lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ) = (lam + γ - 1) ^ 2 - 4 * γ * lam := by
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsq4 : Real.sqrt γ ^ 4 = γ ^ 2 := by
    calc Real.sqrt γ ^ 4 = (Real.sqrt γ ^ 2) ^ 2 := by ring
      _ = γ ^ 2 := by rw [hsq]
  unfold mpEdgePlus mpEdgeMinus
  constructor
  · ring_nf; rw [hsq4, hsq]
  · ring_nf; rw [hsq4, hsq]

lemma mpCompanion_props {γ lam : ℝ} (hγ : 0 < γ) (hlam : mpEdgePlus γ < lam) :
    let gc := 1 / (1 + Real.sqrt γ)
    let g := mpCompanion γ lam
    let s := mpStieltjes γ lam
    0 < g ∧ g < gc ∧ mpZ γ g = lam ∧
    γ * lam * s ^ 2 - (lam + γ - 1) * s + 1 = 0 ∧
    lam * g = 1 - γ + γ * lam * s ∧
    lam * s = 1 / (1 - g) := by
  intro gc g s
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have h1s : 0 < 1 + Real.sqrt γ := by linarith
  have hedge_pos : 0 < mpEdgePlus γ := sq_pos_of_pos h1s
  have hlam_pos : 0 < lam := lt_trans hedge_pos hlam
  have hm_lt_p : mpEdgeMinus γ < mpEdgePlus γ := by
    unfold mpEdgeMinus mpEdgePlus; nlinarith [hsγ]
  have hgap : 0 < lam - mpEdgePlus γ := sub_pos.mpr hlam
  set Δ := (lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ)
  have hdisc_pos : 0 < Δ := mul_pos hgap (sub_pos.mpr (lt_trans hm_lt_p hlam))
  set r := Real.sqrt Δ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc_pos
  have hr_sq : r ^ 2 = Δ := Real.sq_sqrt hdisc_pos.le
  obtain ⟨hd1, hd2⟩ := mp_disc_eq (lam := lam) hγ
  have hsum_pos : 0 < lam + 1 - γ := by
    have : mpEdgePlus γ = 1 + 2 * Real.sqrt γ + γ := by unfold mpEdgePlus; nlinarith [hsq]
    linarith [hlam, hsγ]
  have hr_lt_sum : r < lam + 1 - γ := by
    have : r ^ 2 < (lam + 1 - γ) ^ 2 := by
      rw [hr_sq]; dsimp only [Δ]; rw [hd1]; linarith
    nlinarith [hr_pos, hsum_pos]
  have hg_pos : 0 < g := div_pos (sub_pos.mpr hr_lt_sum) (by linarith)
  have hg_lt_gc : g < gc := by
    change ((lam + 1 - γ) - r) / (2 * lam) < 1 / (1 + Real.sqrt γ)
    rw [div_lt_div_iff₀ (by linarith) h1s]
    have hdiff_id : (r * (1 + Real.sqrt γ)) ^ 2 -
        ((lam + 1 - γ) * (1 + Real.sqrt γ) - 2 * lam) ^ 2 =
        4 * Real.sqrt γ * lam * (lam - mpEdgePlus γ) := by
      have hΔ' : Δ = (lam + 1 - γ) ^ 2 - 4 * lam := hd1
      have hep : mpEdgePlus γ = 1 + 2 * Real.sqrt γ + γ := by unfold mpEdgePlus; nlinarith [hsq]
      rw [mul_pow, hr_sq, hΔ', hep]
      ring_nf; rw [hsq]; ring
    have hpos_id : 0 < 4 * Real.sqrt γ * lam * (lam - mpEdgePlus γ) := by positivity
    have hlt_sq : ((lam + 1 - γ) * (1 + Real.sqrt γ) - 2 * lam) ^ 2 <
        (r * (1 + Real.sqrt γ)) ^ 2 := by linarith [hdiff_id, hpos_id]
    have hlt_abs : |(lam + 1 - γ) * (1 + Real.sqrt γ) - 2 * lam| < |r * (1 + Real.sqrt γ)| :=
      sq_lt_sq.mp hlt_sq
    have hB_pos : 0 < r * (1 + Real.sqrt γ) := mul_pos hr_pos h1s
    rw [abs_of_pos hB_pos] at hlt_abs
    linarith [(abs_lt.mp hlt_abs).2]
  have hgc_lt1 : gc < 1 := by
    change 1 / (1 + Real.sqrt γ) < 1; rw [div_lt_one h1s]; linarith
  have h1g_pos : 0 < 1 - g := sub_pos.mpr (lt_trans hg_lt_gc hgc_lt1)
  have hquad_g : lam * g ^ 2 - (lam + 1 - γ) * g + 1 = 0 := by
    have hg_def : g = ((lam + 1 - γ) - r) / (2 * lam) := rfl
    have hr2 : r ^ 2 = (lam + 1 - γ) ^ 2 - 4 * lam := hr_sq.trans hd1
    rw [hg_def]
    calc lam * (((lam + 1 - γ) - r) / (2 * lam)) ^ 2 -
        (lam + 1 - γ) * (((lam + 1 - γ) - r) / (2 * lam)) + 1
        = (r ^ 2 - ((lam + 1 - γ) ^ 2 - 4 * lam)) / (4 * lam) := by
          field_simp [hlam_pos.ne']; ring
      _ = 0 := by rw [hr2, sub_self, zero_div]
  have hmpZ : mpZ γ g = lam := by
    unfold mpZ; field_simp [hg_pos.ne', h1g_pos.ne']; linarith [hquad_g]
  have hquad_s : γ * lam * s ^ 2 - (lam + γ - 1) * s + 1 = 0 := by
    have hs_def : s = ((lam + γ - 1) - r) / (2 * γ * lam) := rfl
    have hr2 : r ^ 2 = (lam + γ - 1) ^ 2 - 4 * γ * lam := hr_sq.trans hd2
    rw [hs_def]
    calc γ * lam * (((lam + γ - 1) - r) / (2 * γ * lam)) ^ 2 -
        (lam + γ - 1) * (((lam + γ - 1) - r) / (2 * γ * lam)) + 1
        = (r ^ 2 - ((lam + γ - 1) ^ 2 - 4 * γ * lam)) / (4 * γ * lam) := by
          field_simp [hγ.ne', hlam_pos.ne']; ring
      _ = 0 := by rw [hr2, sub_self, zero_div]
  have hgs : lam * g = 1 - γ + γ * lam * s := by
    have hg_def : g = ((lam + 1 - γ) - r) / (2 * lam) := rfl
    have hs_def : s = ((lam + γ - 1) - r) / (2 * γ * lam) := rfl
    rw [hg_def, hs_def]; field_simp [hγ.ne', hlam_pos.ne']; ring
  have hls : lam * s = 1 / (1 - g) := by
    have h1 : γ * (lam * s) = lam * g - (1 - γ) := by linarith [hgs]
    have h2 : lam * g = 1 + γ * g / (1 - g) := by
      calc lam * g = mpZ γ g * g := by rw [hmpZ]
        _ = 1 + γ * g / (1 - g) := by unfold mpZ; field_simp [hg_pos.ne', h1g_pos.ne']
    have h3 : γ * (lam * s) = γ / (1 - g) := by
      rw [h1, h2]; field_simp [h1g_pos.ne']; ring
    field_simp [hγ.ne', h1g_pos.ne'] at h3 ⊢; linarith
  exact ⟨hg_pos, hg_lt_gc, hmpZ, hquad_s, hgs, hls⟩

/-- Exact analytic Marchenko-Pastur Stieltjes equation, exact `HasDerivAt`, and sharp BBP
phase transition at `θ_c = √γ` with outlier `λ_out = (1+θ)(1+γ/θ)` and squared eigenvector
overlap `(1 - γ/θ²)/(1 + γ/θ)` matching `multiplicative_rank1_secular_and_overlap` verbatim. -/
theorem mp_stieltjes_and_bbp_phase_transition {γ : ℝ} (hγ : 0 < γ) :
    (∀ g ∈ Set.Ioo (0 : ℝ) 1,
      mpEdgePlus γ ≤ mpZ γ g ∧ (mpZ γ g = mpEdgePlus γ ↔ g = 1 / (1 + Real.sqrt γ)) ∧
      HasDerivAt (mpZ γ) (γ / (1 - g) ^ 2 - 1 / g ^ 2) g) ∧
    (∀ θ, 0 < θ → θ ≤ Real.sqrt γ →
      ¬ ∃ lam > mpEdgePlus γ, lam * mpStieltjes γ lam = (1 + θ) / θ) ∧
    bbpOverlap γ (Real.sqrt γ) = 0 ∧
    (∀ θ, Real.sqrt γ < θ →
      (∃! lam : ℝ, mpEdgePlus γ < lam ∧ lam * mpStieltjes γ lam = (1 + θ) / θ) ∧
      let lam := bbpOutlier γ θ
      let g := mpCompanion γ lam
      mpEdgePlus γ < lam ∧
      lam - mpEdgePlus γ = (θ - Real.sqrt γ) ^ 2 / θ ∧
      g = 1 / (1 + θ) ∧
      lam * mpStieltjes γ lam = (1 + θ) / θ ∧
      (∃ s' : ℝ, HasDerivAt (mpStieltjes γ) s' lam ∧
        -(lam ^ 2 * s') = (1 + θ) ^ 2 / (θ ^ 2 * (1 - γ / θ ^ 2)) ∧
        1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * (-s')) - θ) = bbpOverlap γ θ) ∧
      bbpOverlap γ θ = (-(g) * (γ / (1 - g) ^ 2 - 1 / g ^ 2)) / lam ∧
      0 < bbpOverlap γ θ ∧ bbpOverlap γ θ < 1) ∧
    StrictMonoOn (bbpOverlap γ) (Set.Ioi (Real.sqrt γ)) ∧
    Tendsto (bbpOverlap γ) (nhdsWithin (Real.sqrt γ) (Set.Ioi (Real.sqrt γ))) (nhds 0) ∧
    Tendsto (bbpOverlap γ) atTop (nhds 1) := by
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hgc_lt1 : 1 / (1 + Real.sqrt γ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g ⟨hg0, hg1⟩
    obtain ⟨hge, heq⟩ := mpZ_ge_edge hγ hg0 hg1
    exact ⟨hge, heq, hasDerivAt_mpZ hg0.ne' hg1.ne⟩
  · intro θ hθ hθle ⟨lam, hlam, hsec⟩
    obtain ⟨_, hg_lt_gc, _, _, _, hls⟩ := mpCompanion_props hγ hlam
    have h1g_pos : 0 < 1 - mpCompanion γ lam := sub_pos.mpr (lt_trans hg_lt_gc hgc_lt1)
    have h1θ : 0 < 1 + θ := by linarith
    have hg_eq : mpCompanion γ lam = 1 / (1 + θ) := by
      have h1 : 1 / (1 - mpCompanion γ lam) = (1 + θ) / θ := by linarith
      field_simp [hθ.ne', h1g_pos.ne', h1θ.ne'] at h1 ⊢; linarith
    have hle : 1 / (1 + Real.sqrt γ) ≤ 1 / (1 + θ) :=
      one_div_le_one_div_of_le h1θ (by linarith)
    linarith [hg_lt_gc, hg_eq, hle]
  · unfold bbpOverlap; rw [hsq, div_self hγ.ne', sub_self, zero_div]
  · intro θ hθgt
    have hθ : 0 < θ := lt_trans hsγ hθgt
    have h1θ : 0 < 1 + θ := by linarith
    have hgap : bbpOutlier γ θ - mpEdgePlus γ = (θ - Real.sqrt γ) ^ 2 / θ := by
      unfold bbpOutlier mpEdgePlus; field_simp [hθ.ne']; nlinarith [hsq]
    have hlam_gt : mpEdgePlus γ < bbpOutlier γ θ := by
      linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hθgt)) hθ]
    have hγ_lt_θ2 : γ < θ ^ 2 := by nlinarith [hsq, hθgt]
    have hθ2_sub_pos : 0 < θ ^ 2 - γ := sub_pos.mpr hγ_lt_θ2
    have hsub_pos : 0 < θ - γ / θ := by
      rw [sub_pos, div_lt_iff₀ hθ]; nlinarith [hγ_lt_θ2]
    have hpos_factor : 0 < 1 - γ / θ ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hθ)]; exact hγ_lt_θ2
    have hden_pos : 0 < 1 + γ / θ := by positivity
    set lam := bbpOutlier γ θ
    have hlam_pos : 0 < lam := mul_pos h1θ hden_pos
    have hΔ : (lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ) = (θ - γ / θ) ^ 2 := by
      have hp : lam - mpEdgePlus γ = (θ - Real.sqrt γ) ^ 2 / θ := hgap
      have hm : lam - mpEdgeMinus γ = (θ + Real.sqrt γ) ^ 2 / θ := by
        unfold lam bbpOutlier mpEdgeMinus; field_simp [hθ.ne']; nlinarith [hsq]
      rw [hp, hm]
      field_simp [hθ.ne']
      calc (θ - Real.sqrt γ) ^ 2 * (θ + Real.sqrt γ) ^ 2
          = ((θ - Real.sqrt γ) * (θ + Real.sqrt γ)) ^ 2 := by ring
        _ = (θ ^ 2 - γ) ^ 2 := by congr 1; nlinarith [hsq]
    have hroot : Real.sqrt ((lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ)) = θ - γ / θ := by
      rw [hΔ, Real.sqrt_sq hsub_pos.le]
    have hcomp_eq : mpCompanion γ lam = 1 / (1 + θ) := by
      unfold mpCompanion; rw [hroot]; unfold lam bbpOutlier
      field_simp [hθ.ne', h1θ.ne', hden_pos.ne']; ring
    have hsec_eq : lam * mpStieltjes γ lam = (1 + θ) / θ := by
      obtain ⟨_, _, _, _, _, hls⟩ := mpCompanion_props hγ hlam_gt
      rw [hls, hcomp_eq]; field_simp [hθ.ne', h1θ.ne']; ring
    have huniq : ∃! x : ℝ, mpEdgePlus γ < x ∧ x * mpStieltjes γ x = (1 + θ) / θ := by
      refine ⟨lam, ⟨hlam_gt, hsec_eq⟩, ?_⟩
      intro x ⟨hx_gt, hx_sec⟩
      obtain ⟨_, hx_glt, hx_mpZ, _, _, hx_ls⟩ := mpCompanion_props hγ hx_gt
      have h1gx : 0 < 1 - mpCompanion γ x := sub_pos.mpr (lt_trans hx_glt hgc_lt1)
      have hx_geq : mpCompanion γ x = 1 / (1 + θ) := by
        have h1 : 1 / (1 - mpCompanion γ x) = (1 + θ) / θ := by linarith
        field_simp [hθ.ne', h1gx.ne', h1θ.ne'] at h1 ⊢; linarith
      rw [← hx_mpZ, hx_geq]
      unfold mpZ lam bbpOutlier; field_simp [hθ.ne', h1θ.ne']; ring
    -- Exact derivative of mpStieltjes γ at lam
    have hΔ_pos : 0 < (lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ) := by
      rw [hΔ]; exact sq_pos_of_pos hsub_pos
    have hderiv_Δ : HasDerivAt (fun x => (x - mpEdgePlus γ) * (x - mpEdgeMinus γ))
        (2 * (lam - 1 - γ)) lam := by
      have hm := ((hasDerivAt_id lam).sub_const (mpEdgePlus γ)).mul
        ((hasDerivAt_id lam).sub_const (mpEdgeMinus γ))
      convert hm using 1
      simp only [id]
      unfold mpEdgePlus mpEdgeMinus
      ring_nf; rw [hsq]
    have hderiv_r : HasDerivAt (fun x => Real.sqrt ((x - mpEdgePlus γ) * (x - mpEdgeMinus γ)))
        ((lam - 1 - γ) / (θ - γ / θ)) lam := by
      have hs := hderiv_Δ.sqrt hΔ_pos.ne'
      rw [hroot] at hs; convert hs using 1; field_simp [hsub_pos.ne']
    have hderiv_num : HasDerivAt
        (fun x => (x + γ - 1) - Real.sqrt ((x - mpEdgePlus γ) * (x - mpEdgeMinus γ)))
        (1 - (lam - 1 - γ) / (θ - γ / θ)) lam :=
      (((hasDerivAt_id lam).add_const γ).sub_const 1).sub hderiv_r
    have hderiv_den : HasDerivAt (fun x => 2 * γ * x) (2 * γ) lam := by
      simpa using (hasDerivAt_id lam).const_mul (2 * γ)
    set num := (lam + γ - 1) - Real.sqrt ((lam - mpEdgePlus γ) * (lam - mpEdgeMinus γ))
    set den := 2 * γ * lam
    set num' := 1 - (lam - 1 - γ) / (θ - γ / θ)
    set s' := (num' * den - num * (2 * γ)) / den ^ 2
    have hden_ne : den ≠ 0 := by positivity
    have hderiv_s : HasDerivAt (mpStieltjes γ) s' lam := by
      simpa [mpStieltjes, num, den, num', s'] using hderiv_num.div hderiv_den hden_ne
    have hs'_eq : -(lam ^ 2 * s') = (1 + θ) ^ 2 / (θ ^ 2 * (1 - γ / θ ^ 2)) := by
      have hnum_val : num = 2 * γ * (1 + θ) / θ := by
        dsimp only [num]; rw [hroot]; unfold lam bbpOutlier; field_simp [hθ.ne']; ring
      have hnum'_val : num' = -(2 * γ) / (θ ^ 2 - γ) := by
        dsimp only [num']; unfold lam bbpOutlier
        field_simp [hθ.ne', hsub_pos.ne', hθ2_sub_pos.ne']; ring
      have hden_val : den = 2 * γ * lam := rfl
      have hlam_eq : lam = (1 + θ) * (θ + γ) / θ := by
        unfold lam bbpOutlier; field_simp [hθ.ne']
      have hrhs : (1 + θ) ^ 2 / (θ ^ 2 * (1 - γ / θ ^ 2)) = (1 + θ) ^ 2 / (θ ^ 2 - γ) := by
        congr 1; field_simp [hθ.ne']
      rw [hrhs]
      have hlhs : -(lam ^ 2 * s') = (num * (2 * γ) - num' * den) / (4 * γ ^ 2) := by
        dsimp only [s', den]; field_simp [hγ.ne', hlam_pos.ne']; ring
      rw [hlhs, hnum_val, hnum'_val, hden_val, hlam_eq]
      field_simp [hγ.ne', hθ.ne', hθ2_sub_pos.ne']
      ring
    have hov_match : 1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * (-s')) - θ) = bbpOverlap γ θ := by
      have hneg : lam ^ 2 * (-s') = (1 + θ) ^ 2 / (θ ^ 2 - γ) := by
        have h1 : lam ^ 2 * (-s') = (1 + θ) ^ 2 / (θ ^ 2 * (1 - γ / θ ^ 2)) := by
          linarith [hs'_eq]
        rw [h1]; congr 1; field_simp [hθ.ne']
      have hθγ_pos : 0 < θ + γ := by linarith
      rw [hneg]
      unfold bbpOverlap
      field_simp [hθ.ne', h1θ.ne', hθ2_sub_pos.ne', hden_pos.ne', hθγ_pos.ne']
      rw [show θ * (1 + θ) - (θ ^ 2 - γ) = θ + γ by ring, div_self hθγ_pos.ne']
    have hlog_deriv : bbpOverlap γ θ =
        (-(mpCompanion γ lam) * (γ / (1 - mpCompanion γ lam) ^ 2 - 1 / mpCompanion γ lam ^ 2)) /
          lam := by
      rw [hcomp_eq]; unfold bbpOverlap lam bbpOutlier
      field_simp [hθ.ne', h1θ.ne', hden_pos.ne']; ring
    have hov_pos : 0 < bbpOverlap γ θ := div_pos hpos_factor hden_pos
    have hov_lt1 : bbpOverlap γ θ < 1 := by
      unfold bbpOverlap; rw [div_lt_one hden_pos]
      linarith [show 0 < γ / θ ^ 2 + γ / θ by positivity]
    exact ⟨huniq, hlam_gt, hgap, hcomp_eq, hsec_eq, ⟨s', hderiv_s, hs'_eq, hov_match⟩,
      hlog_deriv, hov_pos, hov_lt1⟩
  · intro θ₁ hθ₁ θ₂ hθ₂ h12
    have hp₁ : 0 < θ₁ := lt_trans hsγ hθ₁
    have hp₂ : 0 < θ₂ := lt_trans hsγ hθ₂
    have hd₁ : 0 < 1 + γ / θ₁ := by positivity
    have hd₂ : 0 < 1 + γ / θ₂ := by positivity
    unfold bbpOverlap
    rw [div_lt_div_iff₀ hd₁ hd₂]
    have hdiff : (1 - γ / θ₂ ^ 2) * (1 + γ / θ₁) - (1 - γ / θ₁ ^ 2) * (1 + γ / θ₂) =
        γ * (θ₂ - θ₁) * (θ₁ * θ₂ + θ₁ + θ₂ + γ) / (θ₁ ^ 2 * θ₂ ^ 2) := by
      field_simp [hp₁.ne', hp₂.ne']; ring
    have hpos : 0 < γ * (θ₂ - θ₁) * (θ₁ * θ₂ + θ₁ + θ₂ + γ) / (θ₁ ^ 2 * θ₂ ^ 2) := by
      have : 0 < θ₂ - θ₁ := sub_pos.mpr h12
      positivity
    linarith
  · have hden_ne : 1 + γ / Real.sqrt γ ≠ 0 := by positivity
    have hcont : ContinuousAt (bbpOverlap γ) (Real.sqrt γ) := by
      unfold bbpOverlap
      exact (continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2)
        (sq_pos_of_pos hsγ).ne')).div
        (continuousAt_const.add (continuousAt_const.div continuousAt_id hsγ.ne')) hden_ne
    have hval : bbpOverlap γ (Real.sqrt γ) = 0 := by
      unfold bbpOverlap; rw [hsq, div_self hγ.ne', sub_self, zero_div]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun θ : ℝ => γ / θ ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun θ : ℝ => γ / θ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hnum : Tendsto (fun θ : ℝ => 1 - γ / θ ^ 2) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h1
    have hden : Tendsto (fun θ : ℝ => 1 + γ / θ) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add h2
    simpa [bbpOverlap] using hnum.div hden one_ne_zero

/-! ### Theorem 6: Concrete Finite-Dimensional & BBP Quantitative Witnesses -/

/-- Concrete `3×3` additive & multiplicative spiked matrix witnesses and exact `γ = 1` BBP
phase transition witness contrasting subcritical, critical, and supercritical regimes. -/
theorem spiked_rmt_bbp_m36_witness :
    let d : Fin 3 → ℝ := ![4, 1, 0]
    let u : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let v : Fin 3 → ℝ := ![0, 6, 5]
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    normSq u = 1 ∧
    (secular d u 4)⁻¹ = 24 / 7 ∧
    (¬ ∃ lam : ℝ, lam > 4 ∧ ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ (diagPlusSpike d u 3).mulVec w = lam • w) ∧
    (diagPlusSpike d u 3).mulVec e0 = (4 : ℝ) • e0 ∧ dot e0 u = 0 ∧
    (diagPlusSpike d u (60 / 11)).mulVec v = (6 : ℝ) • v ∧
    dot v u ^ 2 / normSq v = 121 / 122 ∧
    (6 : ℝ) * secular d u 6 = (1 + 10) / 10 ∧
    1 / (((10 : ℝ) ^ 2 / (1 + 10)) * ((6 : ℝ) ^ 2 * secularNegDeriv d u 6) - 10) = 11 / 12 ∧
    mpEdgePlus 1 = 4 ∧
    (¬ ∃ lam > 4, lam * mpStieltjes 1 lam = 3) ∧
    bbpOverlap 1 1 = 0 ∧
    bbpOutlier 1 2 = 9 / 2 ∧
    mpCompanion 1 (9 / 2) = 1 / 3 ∧
    mpStieltjes 1 (9 / 2) = 1 / 3 ∧
    bbpOverlap 1 2 = 1 / 2 := by
  intro d u v e0
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : normSq u = 1 := by
    simp only [normSq, Fin.sum_univ_three, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_div, inv_pow, hs2]
    norm_num
  have hsec4 : secular d u 4 = 7 / 24 := by
    simp only [secular, Fin.sum_univ_three, d, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_div, inv_pow, hs2]
    norm_num
  have hsec6 : secular d u 6 = 11 / 60 := by
    simp only [secular, Fin.sum_univ_three, d, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_div, inv_pow, hs2]
    norm_num
  have hnd6 : secularNegDeriv d u 6 = 61 / 1800 := by
    simp only [secularNegDeriv, Fin.sum_univ_three, d, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_div, inv_pow, hs2]
    norm_num
  have hdMax : Finset.univ.sup' Finset.univ_nonempty d = 4 := by
    refine le_antisymm ?_ (Finset.le_sup' d (Finset.mem_univ (0 : Fin 3)))
    refine Finset.sup'_le _ _ fun i _ => ?_
    fin_cases i <;> simp [d]
  have hT2 := additive_rank1_outlier_threshold_and_monotonicity d u hu
  dsimp only at hT2
  rw [hdMax] at hT2
  have horth : ∀ i : Fin 3, d i = 4 → u i = 0 := by
    intro i hi; fin_cases i <;> simp [d, u] at hi ⊢
  obtain ⟨_, _, hsub, _⟩ := hT2.2.2.1 horth
  have hsub3 := hsub 3 (by norm_num) (by rw [hsec4]; norm_num)
  have heig0 := hsub3.2 0 (by simp [d])
  have he0_eq : Pi.single (0 : Fin 3) (1 : ℝ) = e0 := by
    ext i; fin_cases i <;> simp [e0]
  rw [he0_eq] at heig0
  have hv_dot : dot u v = 11 / Real.sqrt 2 := by
    simp only [dot, Fin.sum_univ_three, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have hv_eig : (diagPlusSpike d u (60 / 11)).mulVec v = (6 : ℝ) • v := by
    ext i
    rw [diagPlusSpike_mulVec, hv_dot]
    fin_cases i <;>
      simp only [d, u, v, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    · norm_num
    · field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith [hs2]
    · field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith [hs2]
  have hv_ov : dot v u ^ 2 / normSq v = 121 / 122 := by
    rw [dot_comm, hv_dot]
    have hn : normSq v = 61 := by
      simp only [normSq, Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      norm_num
    rw [hn, div_pow, hs2]; norm_num
  have hT5 := mp_stieltjes_and_bbp_phase_transition (γ := 1) one_pos
  have hedge1 : mpEdgePlus 1 = 4 := by unfold mpEdgePlus; norm_num
  have hsub_bbp : ¬ ∃ lam > 4, lam * mpStieltjes 1 lam = 3 := by
    have := hT5.2.1 (1 / 2) (by norm_num) (by rw [Real.sqrt_one]; norm_num)
    rw [hedge1] at this
    convert this using 3; norm_num
  have hroot92 : Real.sqrt (((9 / 2 : ℝ) - mpEdgePlus 1) * ((9 / 2 : ℝ) - mpEdgeMinus 1)) = 3 / 2 := by
    have hval : ((9 / 2 : ℝ) - mpEdgePlus 1) * ((9 / 2 : ℝ) - mpEdgeMinus 1) = (3 / 2 : ℝ) ^ 2 := by
      unfold mpEdgePlus mpEdgeMinus; norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  refine ⟨hu, by rw [hsec4]; norm_num, hsub3.1, heig0.1, heig0.2, hv_eig, hv_ov,
    by rw [hsec6]; norm_num, by rw [hnd6]; norm_num, hedge1, hsub_bbp,
    by unfold bbpOverlap; norm_num, by unfold bbpOutlier; norm_num,
    by unfold mpCompanion; rw [hroot92]; norm_num,
    by unfold mpStieltjes; rw [hroot92]; norm_num,
    by unfold bbpOverlap; norm_num⟩

end TheoryLab.NNSubRiemannian.M36
