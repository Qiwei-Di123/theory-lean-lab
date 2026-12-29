import Mathlib
import TheoryLab.NNSubRiemannian.O48KKTSelfConcordanceAndFrankWolfe
import TheoryLab.NNSubRiemannian.D40PotentialHedgeReplicatorAndOMWU
import TheoryLab.NNSubRiemannian.M53SauerShelahGoldenThompsonAndBvN

/-!
# O56 (`O-20` — **250th Lean File Milestone**, Completing Tier-20 Quartet `{M-20, A-20, D-20, O-20}`!)

**Multi-Dimensional Self-Concordant Newton & Analytic Center (Closing `O48`'s 1D Gap),
General Bregman OMD & Exponentiated Gradient (Cross-Pillar `O56 × D40`),
Chambolle–Pock (2011) PDHG Primal–Dual Convergence (Closing `O-12`'s Gap),
and Exact Monge–Kantorovich Assignment Integrality & Hungarian Duality (Cross-Pillar `O56 × M53`).**

## Five Public Theorems
1. `multidim_self_concordant_newton_and_barrier`:
   - Reuses `O48.scOmega`, `O48.scOmega_ge_quad`, and `O48.sc_hessian_sandwich_pos`!
   - Arbitrary finite-dim `n` matrix-Hessian Dikin-ellipsoid Loewner sandwich
     `(1 - r)² H(x) ⪯ H(x + v) ⪯ (1 - r)⁻² H(x)` (all `w : Fin n → ℝ`, `r = ‖v‖_{H(x)} < 1`).
   - Exact inverse-Hessian Loewner bound `H₁⁻¹ ⪯ (1 - r)⁻² H₀⁻¹` and zero-spectral 3-line
     symmetric difference bound `|wᵀ (H_t - H₀) d| ≤ ((1 - t r)⁻² - 1) ‖w‖_{H₀} ‖d‖_{H₀}`.
   - Damped-Newton global decrease `f(x + (1/(1+λ)) d) ≤ f(x) - ω(λ) ≤ f(x) - λ²/(2(1+λ))`.
   - Full-Newton quadratic contraction `λ₁ ≤ (λ₀ / (1 - λ₀))²` and exact threshold
     `0 < λ₀ < (3 - √5) / 2 → λ₁ < λ₀`.
   - Polyhedral log-barrier `-∑ log(b_i - a_iᵀ x)`: exact ray derivatives (`φ', φ'', φ'''`),
     exact multilinear self-concordance `|D³ f(x)[v, w, w]| ≤ 2 ‖v‖_H ‖w‖_H²`, SPD Hessian
     under full column rank, and strict global optimality/uniqueness of the analytic center!
2. `bregman_omd_and_exponentiated_gradient`:
   - Reuses `D40.IsSimplex`, `D40.IsPosSimplex`, `D40.klDiv`, `D40.l1Dist`,
     `D40.uniformDist`, `D40.uniformDist_isPosSimplex`, `D40.klDiv_uniform_le`,
     `D40.mwuStep`, `D40.mwuStep_isPosSimplex`, `D40.mwu_three_point_identity`, and
     `D40.finite_pinsker`!
   - Arbitrary real inner-product-space `E` Bregman three-point identity & generalized
     Pythagorean projection inequality.
   - Universal `μ`-strongly-convex-w.r.t.-general-norm OMD regret bound
     `∑ ⟪g_t, x_t - u⟫ ≤ D_φ(u, x₀)/η + (η/(2μ)) ∑ dNorm(g_t)²` and `O(1/√T)` batch mirror descent.
   - Simplex Exponentiated Gradient / Hedge exact `G_∞ √(2 T log d)` regret (via `D40.finite_pinsker`
     with `μ = 1` in `ℓ₁`), strictly beating `L₂`-OGD's `G_∞ √(2 d T)` for ALL `d ≥ 2`!
3. `chambolle_pock_pdhg_and_saddle_gap`:
   - Closes `O-12`'s explicit Chambolle–Pock / PDHG gap in ANY real inner product spaces `(E, F)`!
   - Exact PDHG metric coercivity (`τ σ L² < 1`) and failure witness (`τ σ L² > 1`).
   - Exact 1-step `θ = 1` extrapolation primal–dual descent identity, telescoping sum bound
     (for ALL `τ σ L² ≤ 1`), iterate boundedness (`τ σ L² < 1`), and ergodic **`O(1/T)`**
     restricted primal–dual Lagrangian gap `ℒ(x̂_T, y) - ℒ(x, ŷ_T) ≤ D(x, y) / T`.
   - Linear convergence of constant-step PDHG under strong convexity `(μ_g, μ_{f*})`.
4. `monge_kantorovich_assignment_and_birkhoff`:
   - Reuses `M53.IsDoublyStoch`, `M53.permMat`, and `M53.birkhoff_von_neumann`!
   - Exact weak duality & complementary-slackness optimality `iff` on the Birkhoff polytope.
   - **Kantorovich-to-Monge Exact Integrality** (every doubly stochastic `P` is dominated by a
     permutation matrix; global minimum over `IsDoublyStoch` is always attained at `permMat σ*`).
   - Hungarian / Egerváry dual-potential update invariance (preserves feasibility and tight edges
     in `S × T` and `Sᶜ × Tᶜ`; exact gain `δ (|S| - |T|) > 0` whenever `|T| < |S|`).
5. `selfconc_bregman_pdhg_assign_o56_witness`:
   - Four concrete numerical witnesses covering every pillar!
-/

open scoped Matrix RealInnerProductSpace
open Filter Topology BigOperators

namespace TheoryLab.NNSubRiemannian.O56

noncomputable section

/-! ### Part 1: Multi-Dimensional Self-Concordant Newton & Polyhedral Analytic Center -/

/-- Symmetric positive definite real matrix predicate. -/
def IsSPD {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  H.IsSymm ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ H.mulVec v

/-- Local Hessian seminorm `‖v‖_H = √(vᵀ H v)`. -/
def quadNorm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ H.mulVec v)

/-- Local Newton decrement `λ(H, g) = √((H⁻¹ g)ᵀ H (H⁻¹ g))`. -/
def newtonDec {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : ℝ :=
  quadNorm H (H⁻¹.mulVec g)

/-- Polyhedral log-barrier `Φ(x) = -∑_i log(b_i - a_iᵀ x)`. -/
def polyBarrier {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin m, Real.log (b i - A i ⬝ᵥ x)

/-- Exact gradient of `polyBarrier`. -/
def polyBarrierGrad {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j => ∑ i : Fin m, A i j / (b i - A i ⬝ᵥ x)

/-- Exact Hessian of `polyBarrier`. -/
def polyBarrierHess {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j k => ∑ i : Fin m, A i j * A i k / (b i - A i ⬝ᵥ x) ^ 2

/-- Directional trilinear third derivative `D³ Φ(x)[v, w, w]` of `polyBarrier`. -/
def polyBarrierD3 {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x v w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, 2 * (A i ⬝ᵥ v) * (A i ⬝ᵥ w) ^ 2 / (b i - A i ⬝ᵥ x) ^ 3

private lemma symm_dot_mulVec {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hS : H.IsSymm)
    (u v : Fin n → ℝ) : u ⬝ᵥ H.mulVec v = v ⬝ᵥ H.mulVec u := by
  calc u ⬝ᵥ H.mulVec v
      = Matrix.vecMul u H ⬝ᵥ v := Matrix.dotProduct_mulVec u H v
    _ = Hᵀ.mulVec u ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
    _ = H.mulVec u ⬝ᵥ v := by rw [hS.eq]
    _ = v ⬝ᵥ H.mulVec u := dotProduct_comm _ _

private lemma isSPD_isUnit_det {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsSPD H) :
    IsUnit H.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  have hker : ∃ v : Fin n → ℝ, v ≠ 0 ∧ H.mulVec v = 0 := by
    by_contra h
    push_neg at h
    have hinj : Function.Injective H.mulVec := by
      intro u v huv
      by_contra hne
      have := h (u - v) (sub_ne_zero.mpr hne)
      rw [Matrix.mulVec_sub, huv, sub_self] at this
      exact this rfl
    have := Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact absurd ((Matrix.isUnit_iff_isUnit_det H).mp this) (by rwa [isUnit_iff_ne_zero, not_not])
  obtain ⟨v, hv, hMv⟩ := hker
  have hpos := hH.2 v hv
  rw [hMv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma isSPD_inv {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsSPD H) :
    IsSPD H⁻¹ := by
  have hu : IsUnit H.det := isSPD_isUnit_det hH
  have hinv_sym : (H⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hH.1.eq]
  refine ⟨hinv_sym, fun v hv => ?_⟩
  have hMv : H⁻¹.mulVec v ≠ 0 := by
    intro h0
    have : H.mulVec (H⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hu, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this
    exact hv this.symm
  have hpos := hH.2 (H⁻¹.mulVec v) hMv
  have heq : (H⁻¹.mulVec v) ⬝ᵥ H.mulVec (H⁻¹.mulVec v) = v ⬝ᵥ H⁻¹.mulVec v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hu, Matrix.one_mulVec, dotProduct_comm]
  rwa [heq] at hpos

private lemma isSPD_quad_nonneg {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsSPD H)
    (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ H.mulVec v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hH.2 v hv).le

private lemma isSPD_cauchy_schwarz {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsSPD H)
    (u v : Fin n → ℝ) : (u ⬝ᵥ H.mulVec v) ^ 2 ≤ (u ⬝ᵥ H.mulVec u) * (v ⬝ᵥ H.mulVec v) := by
  have hquad : ∀ t : ℝ, 0 ≤ (u + t • v) ⬝ᵥ H.mulVec (u + t • v) := fun t => isSPD_quad_nonneg hH _
  have hexp : ∀ t : ℝ, (u + t • v) ⬝ᵥ H.mulVec (u + t • v) =
      (u ⬝ᵥ H.mulVec u) + 2 * (u ⬝ᵥ H.mulVec v) * t + (v ⬝ᵥ H.mulVec v) * t ^ 2 := by
    intro t
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct]
    rw [symm_dot_mulVec hH.1 v u]
    simp only [smul_eq_mul]; ring
  by_cases hb : v ⬝ᵥ H.mulVec v = 0
  · have := hquad (-(u ⬝ᵥ H.mulVec u + 1) / (2 * (u ⬝ᵥ H.mulVec v)))
    by_cases hc : u ⬝ᵥ H.mulVec v = 0
    · rw [hc, hb]; norm_num
    · rw [hexp, hb] at this
      have h2 : 2 * (u ⬝ᵥ H.mulVec v) ≠ 0 := mul_ne_zero two_ne_zero hc
      have : 2 * (u ⬝ᵥ H.mulVec v) * (-(u ⬝ᵥ H.mulVec u + 1) / (2 * (u ⬝ᵥ H.mulVec v))) =
          -(u ⬝ᵥ H.mulVec u + 1) := mul_div_cancel₀ _ h2
      linarith
  · have hbp : 0 < v ⬝ᵥ H.mulVec v := lt_of_le_of_ne (isSPD_quad_nonneg hH v) (Ne.symm hb)
    have h := hquad (-(u ⬝ᵥ H.mulVec v) / (v ⬝ᵥ H.mulVec v))
    rw [hexp] at h
    have hmul := mul_le_mul_of_nonneg_right h hbp.le
    have : ((u ⬝ᵥ H.mulVec u) + 2 * (u ⬝ᵥ H.mulVec v) * (-(u ⬝ᵥ H.mulVec v) / (v ⬝ᵥ H.mulVec v)) +
        (v ⬝ᵥ H.mulVec v) * (-(u ⬝ᵥ H.mulVec v) / (v ⬝ᵥ H.mulVec v)) ^ 2) * (v ⬝ᵥ H.mulVec v) =
        (u ⬝ᵥ H.mulVec u) * (v ⬝ᵥ H.mulVec v) - (u ⬝ᵥ H.mulVec v) ^ 2 := by
      field_simp [hbp.ne']; ring
    linarith

private lemma loewner_inv_le {n : ℕ} {H0 H1 : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hH0 : IsSPD H0) (hH1 : IsSPD H1) (hc : 0 < c)
    (hle : ∀ w : Fin n → ℝ, c * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ H1.mulVec w) :
    ∀ z : Fin n → ℝ, z ⬝ᵥ H1⁻¹.mulVec z ≤ c⁻¹ * (z ⬝ᵥ H0⁻¹.mulVec z) := by
  intro z
  have hu0 := isSPD_isUnit_det hH0
  have hu1 := isSPD_isUnit_det hH1
  let w : Fin n → ℝ := H1⁻¹.mulVec z
  have hz_eq : z = H1.mulVec w := by
    change z = H1.mulVec (H1⁻¹.mulVec z)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H1 hu1, Matrix.one_mulVec]
  have hzw : z ⬝ᵥ w = z ⬝ᵥ H1⁻¹.mulVec z := by rw [dotProduct_comm]
  have hzw_eq : z ⬝ᵥ w = H0⁻¹.mulVec z ⬝ᵥ H0.mulVec w := by
    rw [symm_dot_mulVec hH0.1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H0 hu0,
      Matrix.one_mulVec, dotProduct_comm]
  have hcs := isSPD_cauchy_schwarz hH0 (H0⁻¹.mulVec z) w
  rw [← hzw_eq] at hcs
  have hlhs : H0⁻¹.mulVec z ⬝ᵥ H0.mulVec (H0⁻¹.mulVec z) = z ⬝ᵥ H0⁻¹.mulVec z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H0 hu0, Matrix.one_mulVec, dotProduct_comm]
  rw [hlhs] at hcs
  have hw_le : c * (w ⬝ᵥ H0.mulVec w) ≤ z ⬝ᵥ w := by
    have := hle w
    have h1 : w ⬝ᵥ H1.mulVec w = z ⬝ᵥ w := by rw [← hz_eq, dotProduct_comm]
    linarith
  have hchain : c * (z ⬝ᵥ w) ^ 2 ≤ (z ⬝ᵥ H0⁻¹.mulVec z) * (z ⬝ᵥ w) := by
    have hnn : 0 ≤ z ⬝ᵥ H0⁻¹.mulVec z := isSPD_quad_nonneg (isSPD_inv hH0) z
    nlinarith [hcs, hw_le]
  have hzw_nn : 0 ≤ z ⬝ᵥ w := by
    rw [hzw]; exact isSPD_quad_nonneg (isSPD_inv hH1) z
  rw [← hzw]
  rcases hzw_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (isSPD_quad_nonneg (isSPD_inv hH0) z)
  · have hmul : c * (z ⬝ᵥ w) ≤ z ⬝ᵥ H0⁻¹.mulVec z := by nlinarith
    exact (le_inv_mul_iff₀ hc).mpr hmul

/-- Zero-spectral 3-line symmetric difference bound from two-sided Loewner sandwich:
if `r² H₀ ⪯ Hₜ ⪯ r⁻² H₀` (`0 < r ≤ 1`), then `|wᵀ (Hₜ - H₀) d| ≤ (r⁻² - 1) ‖w‖_{H₀} ‖d‖_{H₀}`. -/
private lemma loewner_diff_bilinear_le {n : ℕ} {H0 Ht : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hH0 : IsSPD H0) (hHt_sym : Ht.IsSymm) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hlo : ∀ w : Fin n → ℝ, r ^ 2 * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ Ht.mulVec w)
    (hhi : ∀ w : Fin n → ℝ, w ⬝ᵥ Ht.mulVec w ≤ (1 / r ^ 2) * (w ⬝ᵥ H0.mulVec w))
    (w d : Fin n → ℝ) :
    |w ⬝ᵥ (Ht - H0).mulVec d| ≤ (1 / r ^ 2 - 1) * quadNorm H0 w * quadNorm H0 d := by
  let c : ℝ := 1 / r ^ 2 - 1
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  have hc_nn : 0 ≤ c := by
    dsimp only [c]; rw [sub_nonneg, le_div_iff₀ hr2]; linarith
  have h1mc_le : 1 - c ≤ r ^ 2 := by
    dsimp only [c]
    have : 1 / r ^ 2 - 1 ≥ 1 - r ^ 2 := by
      have : (1 / r ^ 2 - 1) - (1 - r ^ 2) = (1 - r ^ 2) ^ 2 / r ^ 2 := by
        field_simp [hr2.ne']
      linarith [div_nonneg (sq_nonneg (1 - r ^ 2)) hr2.le]
    linarith
  let Δ : Matrix (Fin n) (Fin n) ℝ := Ht - H0
  have hΔ_sym : Δ.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, hHt_sym.eq, hH0.1.eq]
  have hP1 : ∀ u : Fin n → ℝ, 0 ≤ c * (u ⬝ᵥ H0.mulVec u) - u ⬝ᵥ Δ.mulVec u := fun u => by
    have := hhi u
    simp only [Δ, c, Matrix.sub_mulVec, dotProduct_sub]; linarith
  have hP2 : ∀ u : Fin n → ℝ, 0 ≤ c * (u ⬝ᵥ H0.mulVec u) + u ⬝ᵥ Δ.mulVec u := fun u => by
    have h1 := hlo u
    have hnn := isSPD_quad_nonneg hH0 u
    simp only [Δ, Matrix.sub_mulVec, dotProduct_sub]; nlinarith
  have hpair : ∀ u v : Fin n → ℝ,
      |u ⬝ᵥ Δ.mulVec v| ≤ (c / 2) * (u ⬝ᵥ H0.mulVec u + v ⬝ᵥ H0.mulVec v) := by
    intro u v
    have hsum : ∀ u' v' : Fin n → ℝ,
        2 * (u' ⬝ᵥ Δ.mulVec v') ≤ c * (u' ⬝ᵥ H0.mulVec u' + v' ⬝ᵥ H0.mulVec v') := by
      intro u' v'
      have hp1 := hP1 (u' + v')
      have hp2 := hP2 (u' - v')
      have hexp : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
          (u' - v') ⬝ᵥ M.mulVec (u' - v') =
            u' ⬝ᵥ M.mulVec u' - 2 * (u' ⬝ᵥ M.mulVec v') + v' ⬝ᵥ M.mulVec v' ∧
          (u' + v') ⬝ᵥ M.mulVec (u' + v') =
            u' ⬝ᵥ M.mulVec u' + 2 * (u' ⬝ᵥ M.mulVec v') + v' ⬝ᵥ M.mulVec v' := fun M hMs => by
        constructor
        · rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
            symm_dot_mulVec hMs v' u']; ring
        · rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
            symm_dot_mulVec hMs v' u']; ring
      have eH := hexp H0 hH0.1
      have eD := hexp Δ hΔ_sym
      simp only [eH.2, eD.2] at hp1; simp only [eH.1, eD.1] at hp2; linarith
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := hsum u (-v)
      rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
        neg_neg] at this
      linarith
    · linarith [hsum u v]
  have hw_nn := isSPD_quad_nonneg hH0 w
  have hd_nn := isSPD_quad_nonneg hH0 d
  by_cases hw0 : quadNorm H0 w = 0
  · have hq0 : w ⬝ᵥ H0.mulVec w = 0 := by
      have := Real.sq_sqrt hw_nn; unfold quadNorm at hw0; nlinarith
    have hw_zero : w = 0 := by
      by_contra hne; exact (hH0.2 w hne).ne' hq0
    simp [hw_zero, quadNorm]
  · by_cases hd0 : quadNorm H0 d = 0
    · have hq0 : d ⬝ᵥ H0.mulVec d = 0 := by
        have := Real.sq_sqrt hd_nn; unfold quadNorm at hd0; nlinarith
      have hd_zero : d = 0 := by
        by_contra hne; exact (hH0.2 d hne).ne' hq0
      simp [hd_zero, quadNorm]
    · have hw_p : 0 < quadNorm H0 w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
      have hd_p : 0 < quadNorm H0 d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
      let α : ℝ := Real.sqrt (quadNorm H0 d / quadNorm H0 w)
      have hα_p : 0 < α := Real.sqrt_pos.mpr (div_pos hd_p hw_p)
      have hα2 : α ^ 2 = quadNorm H0 d / quadNorm H0 w :=
        Real.sq_sqrt (div_pos hd_p hw_p).le
      have h := hpair (α • w) (α⁻¹ • d)
      have hl : (α • w) ⬝ᵥ Δ.mulVec (α⁻¹ • d) = w ⬝ᵥ Δ.mulVec d := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hα_p.ne', one_mul]
      have hq1 : (α • w) ⬝ᵥ H0.mulVec (α • w) = α ^ 2 * (w ⬝ᵥ H0.mulVec w) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]; ring
      have hq2 : (α⁻¹ • d) ⬝ᵥ H0.mulVec (α⁻¹ • d) = (α ^ 2)⁻¹ * (d ⬝ᵥ H0.mulVec d) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]
        rw [sq, mul_inv]; ring
      rw [hl, hq1, hq2, hα2, inv_div] at h
      have hsw : w ⬝ᵥ H0.mulVec w = quadNorm H0 w ^ 2 := (Real.sq_sqrt hw_nn).symm
      have hsd : d ⬝ᵥ H0.mulVec d = quadNorm H0 d ^ 2 := (Real.sq_sqrt hd_nn).symm
      rw [hsw, hsd] at h
      have heq : (c / 2) * (quadNorm H0 d / quadNorm H0 w * quadNorm H0 w ^ 2 +
          quadNorm H0 w / quadNorm H0 d * quadNorm H0 d ^ 2) =
          c * quadNorm H0 w * quadNorm H0 d := by
        field_simp [hw_p.ne', hd_p.ne']; ring
      linarith

set_option maxHeartbeats 600000 in
/-- **Theorem 1 (`O56` / `O-20` — Closing `O48`'s 1D Gap): Multi-Dimensional Matrix-Hessian
Self-Concordant Dikin Sandwich, Damped-Newton Global Decrease, Full-Newton Quadratic Contraction,
and Polyhedral Log-Barrier Analytic Center** (reusing `O48.scOmega`, `O48.scOmega_ge_quad`, and
`O48.sc_hessian_sandwich_pos`). -/
theorem multidim_self_concordant_newton_and_barrier :
    -- (1) Multi-D Dikin ellipsoid matrix Loewner sandwich `(1 - r)² H(x) ⪯ H(x + v) ⪯ (1 - r)⁻² H(x)`
    (∀ {n : ℕ} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (D3 : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
      (x v : Fin n → ℝ) (φv' φv'' : ℝ → ℝ),
      IsSPD (H x) →
      quadNorm (H x) v < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsSPD (H (x + t • v)) ∧
        φv'' t = v ⬝ᵥ (H (x + t • v)).mulVec v ∧
        HasDerivAt φv' (φv'' t) t ∧
        HasDerivAt φv'' (D3 (x + t • v) v v) t ∧
        (∀ w : Fin n → ℝ,
          HasDerivAt (fun s => w ⬝ᵥ (H (x + s • v)).mulVec w) (D3 (x + t • v) v w) t ∧
          |D3 (x + t • v) v w| ≤ 2 * quadNorm (H (x + t • v)) v * (w ⬝ᵥ (H (x + t • v)).mulVec w))) →
      let r := quadNorm (H x) v
      ∀ w : Fin n → ℝ,
        (1 - r) ^ 2 * (w ⬝ᵥ (H x).mulVec w) ≤ w ⬝ᵥ (H (x + v)).mulVec w ∧
        w ⬝ᵥ (H (x + v)).mulVec w ≤ (1 / (1 - r) ^ 2) * (w ⬝ᵥ (H x).mulVec w)) ∧
    -- (2) Damped-Newton global decrease `f(x + d/(1+λ)) ≤ f(x) - ω(λ) ≤ f(x) - λ²/(2(1+λ))`
    (∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
      (φ φ' φ'' φ''' : ℝ → ℝ),
      IsSPD H →
      let lam := newtonDec H g
      let tStar := 1 / (1 + lam)
      φ' 0 = -(lam ^ 2) → φ'' 0 = lam ^ 2 →
      O48.IsSelfConcordant1D φ φ' φ'' φ''' (Set.Icc 0 tStar) →
      ContinuousOn φ' (Set.Icc 0 tStar) → ContinuousOn φ'' (Set.Icc 0 tStar) →
      φ tStar - φ 0 ≤ -O48.scOmega lam ∧
      φ tStar - φ 0 ≤ -(lam ^ 2 / (2 * (1 + lam)))) ∧
    -- (3) Full-Newton quadratic contraction `λ₁ ≤ (λ₀ / (1 - λ₀))²` & threshold `(3 - √5)/2`
    (∀ {n : ℕ} (H0 H1 : Matrix (Fin n) (Fin n) ℝ) (Ht : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (g0 g1 : Fin n → ℝ),
      IsSPD H0 → IsSPD H1 →
      let lam0 := newtonDec H0 g0
      let d := -(H0⁻¹.mulVec g0)
      lam0 < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (Ht t).IsSymm ∧
        ∀ w : Fin n → ℝ,
          (1 - t * lam0) ^ 2 * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ (Ht t).mulVec w ∧
          w ⬝ᵥ (Ht t).mulVec w ≤ (1 / (1 - t * lam0) ^ 2) * (w ⬝ᵥ H0.mulVec w)) →
      (∀ w : Fin n → ℝ,
        (1 - lam0) ^ 2 * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ H1.mulVec w) →
      (∀ w : Fin n → ℝ,
        ContinuousOn (fun t => w ⬝ᵥ (Ht t - H0).mulVec d) (Set.Icc 0 1) ∧
        w ⬝ᵥ g1 = ∫ t in (0 : ℝ)..1, w ⬝ᵥ (Ht t - H0).mulVec d) →
      newtonDec H1 g1 ≤ (lam0 / (1 - lam0)) ^ 2 ∧
      (0 < lam0 → lam0 < (3 - Real.sqrt 5) / 2 → (lam0 / (1 - lam0)) ^ 2 < lam0)) ∧
    -- (4) Polyhedral log-barrier: exact derivatives, multilinear SC, SPD Hessian & analytic center
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ),
      (∀ i : Fin m, A i ⬝ᵥ x < b i) →
      (∀ v w : Fin n → ℝ,
        HasDerivAt (fun t : ℝ => polyBarrier A b (x + t • v)) (polyBarrierGrad A b x ⬝ᵥ v) 0 ∧
        |polyBarrierD3 A b x v w| ≤
          2 * quadNorm (polyBarrierHess A b x) v * (w ⬝ᵥ (polyBarrierHess A b x).mulVec w)) ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : Fin m, A i ⬝ᵥ v ≠ 0) →
        IsSPD (polyBarrierHess A b x)) ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : Fin m, A i ⬝ᵥ v ≠ 0) →
        polyBarrierGrad A b x = 0 →
        ∀ y : Fin n → ℝ, (∀ i : Fin m, A i ⬝ᵥ y < b i) → y ≠ x →
          polyBarrier A b x < polyBarrier A b y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Multi-D Dikin Loewner sandwich
    intro n H D3 x v φv' φv'' hHx hr hreg r w
    by_cases hv : v = 0
    · simp [hv, r, quadNorm]
    · by_cases hw : w = 0
      · simp [hw]
      ·
        have hvv_pos : 0 < v ⬝ᵥ (H x).mulVec v := hHx.2 v hv
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hvv_pos
        have hr_lt : r < 1 := hr
        let gExt : ℝ → ℝ := fun s => φv' (max 0 (min 1 s))
        have hgExt_cont : Continuous gExt := by
          have hφv'_cont : ContinuousOn φv' (Set.Icc 0 1) :=
            fun t ht => (hreg t ht).2.2.1.continuousAt.continuousWithinAt
          exact hφv'_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
            (fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
        let φv : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, gExt s
        have hgExt_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, gExt t = φv' t := fun t ht => by
          simp [gExt, min_eq_right ht.2, max_eq_right ht.1]
        have hsc_v : O48.IsSelfConcordant1D φv φv' φv''
            (fun t => D3 (x + t • v) v v) (Set.Icc 0 1) := by
          intro t ht
          obtain ⟨hHt, hφeq, hd1, hd2, hmult⟩ := hreg t ht
          have hpos : 0 < φv'' t := by rw [hφeq]; exact hHt.2 v hv
          have hbd := (hmult v).2
          have : 2 * quadNorm (H (x + t • v)) v * (v ⬝ᵥ (H (x + t • v)).mulVec v) =
              2 * φv'' t * Real.sqrt (φv'' t) := by
            unfold quadNorm; rw [← hφeq]; ring
          have hd0 : HasDerivAt φv (φv' t) t := by
            have := intervalIntegral.integral_hasDerivAt_right
              (hgExt_cont.intervalIntegrable 0 t)
              (hgExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
              hgExt_cont.continuousAt
            rwa [hgExt_eq t ht] at this
          refine ⟨hd0, hd1, hd2, hpos, by rwa [this] at hbd⟩
        have hv_upper : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            quadNorm (H (x + t • v)) v ≤ r / (1 - t * r) := by
          intro t ht
          have hsub : O48.IsSelfConcordant1D φv φv' φv''
              (fun s => D3 (x + s • v) v v) (Set.Icc 0 t) :=
            fun s hs => hsc_v s ⟨hs.1, le_trans hs.2 ht.2⟩
          have htr : t * Real.sqrt (φv'' 0) < 1 := by
            have h0 : φv'' 0 = v ⬝ᵥ (H x).mulVec v := by
              simpa using (hreg 0 ⟨le_refl 0, zero_le_one⟩).2.1
            rw [h0]; change t * r < 1; nlinarith [ht.1, ht.2, hr_pos, hr_lt]
          have hsw := (O48.sc_hessian_sandwich_pos ht.1 hsub htr).2
          have h0 : φv'' 0 = v ⬝ᵥ (H x).mulVec v := by
            simpa using (hreg 0 ⟨le_refl 0, zero_le_one⟩).2.1
          have ht_eq : φv'' t = v ⬝ᵥ (H (x + t • v)).mulVec v := (hreg t ht).2.1
          rw [h0, ht_eq] at hsw
          have h1mtr : 0 < 1 - t * r := by nlinarith [ht.2, hr_pos, hr_lt]
          have hsq : (r / (1 - t * r)) ^ 2 = (v ⬝ᵥ (H x).mulVec v) / (1 - t * r) ^ 2 := by
            rw [div_pow, show r ^ 2 = v ⬝ᵥ (H x).mulVec v from Real.sq_sqrt hvv_pos.le]
          calc quadNorm (H (x + t • v)) v
              = Real.sqrt (v ⬝ᵥ (H (x + t • v)).mulVec v) := rfl
            _ ≤ Real.sqrt ((v ⬝ᵥ (H x).mulVec v) / (1 - t * r) ^ 2) :=
                Real.sqrt_le_sqrt (by simpa [quadNorm, r] using hsw)
            _ = Real.sqrt ((r / (1 - t * r)) ^ 2) := by rw [hsq]
            _ = r / (1 - t * r) := Real.sqrt_sq (div_nonneg hr_pos.le h1mtr.le)
        let ψ : ℝ → ℝ := fun t => w ⬝ᵥ (H (x + t • v)).mulVec w
        have hψ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ψ t := fun t ht => (hreg t ht).1.2 w hw
        have hup_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt (fun s => Real.log (ψ s) + 2 * Real.log (1 - s * r))
              (D3 (x + t • v) v w / ψ t - 2 * r / (1 - t * r)) t := by
          intro t ht
          have h1mtr : 0 < 1 - t * r := by nlinarith [ht.2, hr_pos, hr_lt]
          have hd_ψ : HasDerivAt ψ (D3 (x + t • v) v w) t := (hreg t ht).2.2.2.2 w |>.1
          have hd_lψ : HasDerivAt (fun s => Real.log (ψ s)) (D3 (x + t • v) v w / ψ t) t :=
            ((Real.hasDerivAt_log (hψ_pos t ht).ne').comp t hd_ψ).congr_deriv (by ring)
          have hd_lin : HasDerivAt (fun s => 1 - s * r) (-r) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const r)
          have hd_l2 : HasDerivAt (fun s => 2 * Real.log (1 - s * r)) (-2 * r / (1 - t * r)) t := by
            have := ((Real.hasDerivAt_log h1mtr.ne').comp t hd_lin).const_mul 2
            convert this using 1; ring
          exact (hd_lψ.add hd_l2).congr_deriv (by ring)
        have hlo_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt (fun s => Real.log (ψ s) - 2 * Real.log (1 - s * r))
              (D3 (x + t • v) v w / ψ t + 2 * r / (1 - t * r)) t := by
          intro t ht
          have h1mtr : 0 < 1 - t * r := by nlinarith [ht.2, hr_pos, hr_lt]
          have hd_ψ : HasDerivAt ψ (D3 (x + t • v) v w) t := (hreg t ht).2.2.2.2 w |>.1
          have hd_lψ : HasDerivAt (fun s => Real.log (ψ s)) (D3 (x + t • v) v w / ψ t) t :=
            ((Real.hasDerivAt_log (hψ_pos t ht).ne').comp t hd_ψ).congr_deriv (by ring)
          have hd_lin : HasDerivAt (fun s => 1 - s * r) (-r) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const r)
          have hd_l2 : HasDerivAt (fun s => 2 * Real.log (1 - s * r)) (-2 * r / (1 - t * r)) t := by
            have := ((Real.hasDerivAt_log h1mtr.ne').comp t hd_lin).const_mul 2
            convert this using 1; ring
          exact (hd_lψ.sub hd_l2).congr_deriv (by ring)
        have hratio : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |D3 (x + t • v) v w / ψ t| ≤ 2 * r / (1 - t * r) := by
          intro t ht
          have hbd := ((hreg t ht).2.2.2.2 w).2
          have hp := hψ_pos t ht
          rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
          have hvu := hv_upper t ht
          have : 2 * quadNorm (H (x + t • v)) v * ψ t ≤ 2 * (r / (1 - t * r)) * ψ t := by
            nlinarith
          have heq : 2 * (r / (1 - t * r)) * ψ t = 2 * r / (1 - t * r) * ψ t := by ring
          linarith
        have hanti : AntitoneOn (fun s => Real.log (ψ s) + 2 * Real.log (1 - s * r)) (Set.Icc 0 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
            (fun t ht => (hup_d t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hup_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have ht' := interior_subset ht
              rw [(hup_d t ht').deriv]
              linarith [(abs_le.mp (hratio t ht')).2])
        have hmono : MonotoneOn (fun s => Real.log (ψ s) - 2 * Real.log (1 - s * r)) (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun t ht => (hlo_d t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hlo_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have ht' := interior_subset ht
              rw [(hlo_d t ht').deriv]
              linarith [(abs_le.mp (hratio t ht')).1])
        have h1mr : 0 < 1 - r := by linarith
        have h1mr2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1mr
        have hψ0 : ψ 0 = w ⬝ᵥ (H x).mulVec w := by simp [ψ]
        have hψ1 : ψ 1 = w ⬝ᵥ (H (x + v)).mulVec w := by simp [ψ]
        have hup := hanti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
        have hlo := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
        simp only [zero_mul, sub_zero, Real.log_one, mul_zero, add_zero, one_mul] at hup hlo
        have hlog_sq : 2 * Real.log (1 - r) = Real.log ((1 - r) ^ 2) := by
          rw [Real.log_pow]; norm_cast
        rw [hlog_sq] at hup hlo
        have hψ0_p := hψ_pos 0 ⟨le_refl 0, zero_le_one⟩
        have hψ1_p := hψ_pos 1 ⟨zero_le_one, le_refl 1⟩
        constructor
        · have hle : Real.log ((1 - r) ^ 2 * ψ 0) ≤ Real.log (ψ 1) := by
            rw [Real.log_mul h1mr2.ne' hψ0_p.ne']; linarith
          have := (Real.log_le_log_iff (mul_pos h1mr2 hψ0_p) hψ1_p).mp hle
          rwa [hψ0, hψ1] at this
        · have hle : Real.log (ψ 1 * (1 - r) ^ 2) ≤ Real.log (ψ 0) := by
            rw [Real.log_mul hψ1_p.ne' h1mr2.ne']; linarith
          have := (Real.log_le_log_iff (mul_pos hψ1_p h1mr2) hψ0_p).mp hle
          rw [hψ0, hψ1] at this
          rw [one_div_mul_eq_div, le_div_iff₀ h1mr2]
          exact this
  · -- (2) Damped-Newton global decrease
    intro n H g φ φ' φ'' φ''' _ lam tStar hφ'0 hφ''0 hsc hcont' hcont''
    have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
    have h1pl : 0 < 1 + lam := by linarith
    have ht_nn : 0 ≤ tStar := by dsimp only [tStar]; positivity
    have hftc1 : φ tStar - φ 0 = ∫ s in (0 : ℝ)..tStar, φ' s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => (hsc s (by rwa [Set.uIcc_of_le ht_nn] at hs)).1)
        (hcont'.intervalIntegrable_of_Icc ht_nn)).symm
    have hφ'_ub : ∀ s ∈ Set.Icc (0 : ℝ) tStar,
        φ' s ≤ -(lam ^ 2) + lam / (1 - s * lam) - lam := by
      intro s hs
      have h1msl : 0 < 1 - s * lam := by
        have : s * lam ≤ tStar * lam := mul_le_mul_of_nonneg_right hs.2 hlam_nn
        have : tStar * lam = lam / (1 + lam) := by dsimp only [tStar]; ring
        have : lam / (1 + lam) < 1 := (div_lt_one h1pl).mpr (by linarith)
        linarith
      have hftc2 : φ' s - φ' 0 = ∫ u in (0 : ℝ)..s, φ'' u :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => (hsc u (by
            rw [Set.uIcc_of_le hs.1] at hu
            exact ⟨hu.1, le_trans hu.2 hs.2⟩)).2.1)
          ((hcont''.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)).symm
      have hφ''_ub : ∀ u ∈ Set.Icc (0 : ℝ) s, φ'' u ≤ lam ^ 2 / (1 - u * lam) ^ 2 := by
        intro u hu
        have hsub : O48.IsSelfConcordant1D φ φ' φ'' φ''' (Set.Icc 0 u) :=
          fun z hz => hsc z ⟨hz.1, le_trans hz.2 (le_trans hu.2 hs.2)⟩
        have hur : u * Real.sqrt (φ'' 0) < 1 := by
          rw [hφ''0, Real.sqrt_sq hlam_nn]
          have : u * lam ≤ tStar * lam :=
            mul_le_mul_of_nonneg_right (le_trans hu.2 hs.2) hlam_nn
          have : tStar * lam = lam / (1 + lam) := by dsimp only [tStar]; ring
          have : lam / (1 + lam) < 1 := (div_lt_one h1pl).mpr (by linarith)
          linarith
        have hsw := (O48.sc_hessian_sandwich_pos hu.1 hsub hur).2
        simpa [hφ''0, Real.sqrt_sq hlam_nn] using hsw
      have hint_rhs : ∫ u in (0 : ℝ)..s, lam ^ 2 / (1 - u * lam) ^ 2 =
          lam / (1 - s * lam) - lam := by
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s,
            HasDerivAt (fun z => lam / (1 - z * lam)) (lam ^ 2 / (1 - u * lam) ^ 2) u := by
          intro u hu
          rw [Set.uIcc_of_le hs.1] at hu
          have h1mul : 0 < 1 - u * lam := by
            have := mul_le_mul_of_nonneg_right hu.2 hlam_nn; linarith
          have hd_den : HasDerivAt (fun z => 1 - z * lam) (-lam) u := by
            simpa using (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).mul_const lam)
          exact ((hasDerivAt_const u lam).div hd_den h1mul.ne').congr_deriv (by ring)
        have hcont_rhs : ContinuousOn (fun u => lam ^ 2 / (1 - u * lam) ^ 2) (Set.Icc 0 s) := by
          refine continuousOn_const.div ?_ ?_
          · fun_prop
          · intro u hu; have : 0 < 1 - u * lam := by
              have := mul_le_mul_of_nonneg_right hu.2 hlam_nn; linarith
            exact (sq_pos_of_pos this).ne'
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont_rhs.intervalIntegrable_of_Icc hs.1)
        simpa using this
      have hint_le : ∫ u in (0 : ℝ)..s, φ'' u ≤
          ∫ u in (0 : ℝ)..s, lam ^ 2 / (1 - u * lam) ^ 2 :=
        intervalIntegral.integral_mono_on hs.1
          ((hcont''.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
          ((continuousOn_const.div (by fun_prop) (fun u hu => by
            have : 0 < 1 - u * lam := by
              have := mul_le_mul_of_nonneg_right hu.2 hlam_nn; linarith
            exact (sq_pos_of_pos this).ne')).intervalIntegrable_of_Icc hs.1)
          hφ''_ub
      linarith
    have hint_ub : ∫ s in (0 : ℝ)..tStar, (-(lam ^ 2) + lam / (1 - s * lam) - lam) =
        -O48.scOmega lam := by
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) tStar,
          HasDerivAt (fun u => -(lam ^ 2 + lam) * u - Real.log (1 - u * lam))
            (-(lam ^ 2) + lam / (1 - s * lam) - lam) s := by
        intro s hs
        rw [Set.uIcc_of_le ht_nn] at hs
        have h1msl : 0 < 1 - s * lam := by
          have := mul_le_mul_of_nonneg_right hs.2 hlam_nn
          have : tStar * lam = lam / (1 + lam) := by dsimp only [tStar]; ring
          have : lam / (1 + lam) < 1 := (div_lt_one h1pl).mpr (by linarith)
          linarith
        have hd1 : HasDerivAt (fun u => -(lam ^ 2 + lam) * u) (-(lam ^ 2 + lam)) s := by
          have h := (hasDerivAt_id s).mul_const (-(lam ^ 2 + lam))
          have hf : (fun u : ℝ => -(lam ^ 2 + lam) * u) = fun u => u * -(lam ^ 2 + lam) :=
            funext fun u => mul_comm _ _
          rw [hf]; exact h.congr_deriv (by ring)
        have hd_lin : HasDerivAt (fun u => 1 - u * lam) (-lam) s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).mul_const lam)
        have hd2 : HasDerivAt (fun u => Real.log (1 - u * lam)) (-lam / (1 - s * lam)) s := by
          have := (Real.hasDerivAt_log h1msl.ne').comp s hd_lin
          convert this using 1; ring
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hcont_ub : ContinuousOn (fun s => -(lam ^ 2) + lam / (1 - s * lam) - lam)
          (Set.Icc 0 tStar) := by
        refine (continuousOn_const.add (continuousOn_const.div (by fun_prop) ?_)).sub continuousOn_const
        intro s hs
        have : s * lam ≤ tStar * lam := mul_le_mul_of_nonneg_right hs.2 hlam_nn
        have : tStar * lam = lam / (1 + lam) := by dsimp only [tStar]; ring
        have : lam / (1 + lam) < 1 := (div_lt_one h1pl).mpr (by linarith)
        linarith
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_ub.intervalIntegrable_of_Icc ht_nn)
      rw [h]
      have hsub1 : 1 - tStar * lam = (1 + lam)⁻¹ := by
        dsimp only [tStar]; field_simp [h1pl.ne']; ring
      have hsub2 : -(lam ^ 2 + lam) * tStar = -lam := by
        dsimp only [tStar]; field_simp [h1pl.ne']; ring
      rw [hsub1, hsub2, Real.log_inv]
      simp only [mul_zero, sub_zero, Real.log_one, O48.scOmega]; ring_nf; rw [Real.log_one]; ring
    have hmain : φ tStar - φ 0 ≤ -O48.scOmega lam := by
      rw [hftc1]
      calc ∫ s in (0 : ℝ)..tStar, φ' s
          ≤ ∫ s in (0 : ℝ)..tStar, (-(lam ^ 2) + lam / (1 - s * lam) - lam) :=
            intervalIntegral.integral_mono_on ht_nn
              (hcont'.intervalIntegrable_of_Icc ht_nn)
              (((continuousOn_const.add (continuousOn_const.div (by fun_prop) (fun s hs => by
                have := mul_le_mul_of_nonneg_right hs.2 hlam_nn
                have : tStar * lam = lam / (1 + lam) := by dsimp only [tStar]; ring
                have : lam / (1 + lam) < 1 := (div_lt_one h1pl).mpr (by linarith)
                linarith))).sub continuousOn_const).intervalIntegrable_of_Icc ht_nn)
              hφ'_ub
        _ = -O48.scOmega lam := hint_ub
    exact ⟨hmain, le_trans hmain (by linarith [O48.scOmega_ge_quad hlam_nn])⟩
  · -- (3) Full-Newton quadratic contraction
    intro n H0 H1 Ht g0 g1 hH0 hH1 lam0 d hlam0 hHt hH1_lo hg1
    have hlam_nn : 0 ≤ lam0 := Real.sqrt_nonneg _
    have h1ml : 0 < 1 - lam0 := by linarith
    have hd_norm : quadNorm H0 d = lam0 := by
      unfold quadNorm; dsimp only [d, lam0]; unfold newtonDec quadNorm
      simp [Matrix.mulVec_neg]
    have hgw_bound : ∀ w : Fin n → ℝ,
        |w ⬝ᵥ g1| ≤ (lam0 ^ 2 / (1 - lam0)) * quadNorm H0 w := by
      intro w
      rw [(hg1 w).2]
      have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |w ⬝ᵥ (Ht t - H0).mulVec d| ≤ (1 / (1 - t * lam0) ^ 2 - 1) * quadNorm H0 w * lam0 := by
        intro t ht
        have hr0 : 0 < 1 - t * lam0 := by nlinarith [ht.2, hlam_nn, hlam0]
        have hr1 : 1 - t * lam0 ≤ 1 := by nlinarith [ht.1, hlam_nn]
        have h := loewner_diff_bilinear_le hH0 (hHt t ht).1 hr0 hr1
          (fun u => ((hHt t ht).2 u).1) (fun u => ((hHt t ht).2 u).2) w d
        rwa [hd_norm] at h
      have hcont_rhs : ContinuousOn
          (fun t : ℝ => (1 / (1 - t * lam0) ^ 2 - 1) * quadNorm H0 w * lam0) (Set.Icc 0 1) := by
        refine (((continuousOn_const.div (by fun_prop) ?_).sub continuousOn_const).mul
          continuousOn_const).mul continuousOn_const
        intro t ht
        have : 0 < 1 - t * lam0 := by nlinarith [ht.2, hlam_nn, hlam0]
        exact (sq_pos_of_pos this).ne'
      have hint_rhs : ∫ t in (0 : ℝ)..1, (1 / (1 - t * lam0) ^ 2 - 1) * quadNorm H0 w * lam0 =
          (lam0 ^ 2 / (1 - lam0)) * quadNorm H0 w := by
        have hd_anti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s => (1 / (1 - s * lam0) - s * lam0) * quadNorm H0 w)
              ((1 / (1 - t * lam0) ^ 2 - 1) * quadNorm H0 w * lam0) t := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have hr0 : 0 < 1 - t * lam0 := by nlinarith [ht.2, hlam_nn, hlam0]
          have hd_den : HasDerivAt (fun s => 1 - s * lam0) (-lam0) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const lam0)
          have h1 := ((hasDerivAt_const t (1 : ℝ)).div hd_den hr0.ne').sub
            ((hasDerivAt_id t).mul_const lam0)
          exact (h1.mul_const (quadNorm H0 w)).congr_deriv (by ring)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_anti
          (hcont_rhs.intervalIntegrable_of_Icc zero_le_one)
        rw [h]; simp only [one_mul, zero_mul, sub_zero, div_one]
        field_simp [h1ml.ne']; ring
      have hnorm_le : |∫ t in (0 : ℝ)..1, w ⬝ᵥ (Ht t - H0).mulVec d| ≤
          ∫ t in (0 : ℝ)..1, |w ⬝ᵥ (Ht t - H0).mulVec d| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
            (f := fun t => w ⬝ᵥ (Ht t - H0).mulVec d) zero_le_one
      calc |∫ t in (0 : ℝ)..1, w ⬝ᵥ (Ht t - H0).mulVec d|
          ≤ ∫ t in (0 : ℝ)..1, |w ⬝ᵥ (Ht t - H0).mulVec d| := hnorm_le
        _ ≤ ∫ t in (0 : ℝ)..1, (1 / (1 - t * lam0) ^ 2 - 1) * quadNorm H0 w * lam0 :=
            intervalIntegral.integral_mono_on zero_le_one
              (((hg1 w).1.abs).intervalIntegrable_of_Icc zero_le_one)
              (hcont_rhs.intervalIntegrable_of_Icc zero_le_one)
              hpw
        _ = (lam0 ^ 2 / (1 - lam0)) * quadNorm H0 w := hint_rhs
    have hlam1_le : newtonDec H1 g1 ≤ (lam0 / (1 - lam0)) ^ 2 := by
      let w1 : Fin n → ℝ := H1⁻¹.mulVec g1
      have hinv_bd : w1 ⬝ᵥ H0.mulVec w1 ≤ (1 / (1 - lam0) ^ 2) * (w1 ⬝ᵥ H1.mulVec w1) := by
        have := hH1_lo w1
        rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos h1ml)]; linarith
      have hq1_eq : w1 ⬝ᵥ H1.mulVec w1 = w1 ⬝ᵥ g1 := by
        change H1⁻¹.mulVec g1 ⬝ᵥ H1.mulVec (H1⁻¹.mulVec g1) = w1 ⬝ᵥ g1
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H1 (isSPD_isUnit_det hH1),
          Matrix.one_mulVec]
      have hq_nn : 0 ≤ w1 ⬝ᵥ H1.mulVec w1 := isSPD_quad_nonneg hH1 w1
      have hlam1_sq : newtonDec H1 g1 ^ 2 = w1 ⬝ᵥ H1.mulVec w1 :=
        Real.sq_sqrt hq_nn
      have hnw : quadNorm H0 w1 ≤ newtonDec H1 g1 / (1 - lam0) := by
        unfold quadNorm
        have hsq : (newtonDec H1 g1 / (1 - lam0)) ^ 2 =
            (1 / (1 - lam0) ^ 2) * (w1 ⬝ᵥ H1.mulVec w1) := by
          rw [div_pow, hlam1_sq]; ring
        calc Real.sqrt (w1 ⬝ᵥ H0.mulVec w1)
            ≤ Real.sqrt ((1 / (1 - lam0) ^ 2) * (w1 ⬝ᵥ H1.mulVec w1)) := Real.sqrt_le_sqrt hinv_bd
          _ = Real.sqrt ((newtonDec H1 g1 / (1 - lam0)) ^ 2) := by rw [hsq]
          _ = newtonDec H1 g1 / (1 - lam0) :=
              Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) h1ml.le)
      have hbd := le_trans (le_abs_self _) (hgw_bound w1)
      rw [← hq1_eq, ← hlam1_sq] at hbd
      have hmul : newtonDec H1 g1 ^ 2 ≤
          (lam0 ^ 2 / (1 - lam0)) * (newtonDec H1 g1 / (1 - lam0)) :=
        le_trans hbd (mul_le_mul_of_nonneg_left hnw (div_nonneg (sq_nonneg _) h1ml.le))
      have heq : (lam0 ^ 2 / (1 - lam0)) * (newtonDec H1 g1 / (1 - lam0)) =
          (lam0 / (1 - lam0)) ^ 2 * newtonDec H1 g1 := by ring
      rw [heq] at hmul
      rcases (Real.sqrt_nonneg (w1 ⬝ᵥ H1.mulVec w1)).eq_or_lt with h0 | hp
      · change Real.sqrt (w1 ⬝ᵥ H1.mulVec w1) ≤ _; rw [← h0]; positivity
      · change Real.sqrt (w1 ⬝ᵥ H1.mulVec w1) ≤ _
        change newtonDec H1 g1 ^ 2 ≤ _ at hmul
        change 0 < newtonDec H1 g1 at hp
        rw [sq] at hmul; exact le_of_mul_le_mul_right hmul hp
    refine ⟨hlam1_le, fun hpos hlt => ?_⟩
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hquad : 0 < lam0 ^ 2 - 3 * lam0 + 1 := by
      have h1 : 0 < (3 - Real.sqrt 5) / 2 - lam0 := by linarith
      have h2 : 0 < (3 + Real.sqrt 5) / 2 - lam0 := by
        have := Real.sqrt_nonneg 5; linarith
      have hprod : ((3 - Real.sqrt 5) / 2 - lam0) * ((3 + Real.sqrt 5) / 2 - lam0) =
          lam0 ^ 2 - 3 * lam0 + 1 := by nlinarith [hsq5]
      nlinarith
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos h1ml)]
    nlinarith
  · -- (4) Polyhedral log-barrier
    intro m n A b x hx
    have hs : ∀ i : Fin m, 0 < b i - A i ⬝ᵥ x := fun i => sub_pos.mpr (hx i)
    have hq_eq : ∀ v : Fin n → ℝ,
        v ⬝ᵥ (polyBarrierHess A b x).mulVec v =
          ∑ i : Fin m, ((A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)) ^ 2 := by
      intro v
      simp only [polyBarrierHess, dotProduct, Matrix.mulVec, Finset.mul_sum]
      calc ∑ j : Fin n, ∑ k : Fin n, v j * ((∑ i : Fin m, A i j * A i k / (b i - A i ⬝ᵥ x) ^ 2) * v k)
          = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin m,
              (v j * A i j) * (A i k * v k) / (b i - A i ⬝ᵥ x) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n,
              (v j * A i j) * (A i k * v k) / (b i - A i ⬝ᵥ x) ^ 2 := by
            trans (∑ j : Fin n, ∑ i : Fin m, ∑ k : Fin n,
                (v j * A i j) * (A i k * v k) / (b i - A i ⬝ᵥ x) ^ 2)
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ i : Fin m, ((A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [div_pow, ← Finset.sum_div]
            congr 1
            simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    refine ⟨fun v w => ⟨?_, ?_⟩, fun hrank => ?_, fun hrank hgrad y hy hne => ?_⟩
    · -- Exact directional derivative
      have hterm : ∀ i : Fin m, HasDerivAt
          (fun t : ℝ => -Real.log (b i - A i ⬝ᵥ (x + t • v)))
          ((A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)) 0 := by
        intro i
        have hlin : (fun t : ℝ => -Real.log (b i - A i ⬝ᵥ (x + t • v))) =
            fun t => -Real.log ((b i - A i ⬝ᵥ x) - t * (A i ⬝ᵥ v)) :=
          funext fun t => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring_nf
        rw [hlin]
        have hd_arg : HasDerivAt (fun t : ℝ => (b i - A i ⬝ᵥ x) - t * (A i ⬝ᵥ v))
            (-(A i ⬝ᵥ v)) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (b i - A i ⬝ᵥ x)).sub
            ((hasDerivAt_id (0 : ℝ)).mul_const (A i ⬝ᵥ v))
        have harg0 : (b i - A i ⬝ᵥ x) - 0 * (A i ⬝ᵥ v) = b i - A i ⬝ᵥ x := by ring
        have := ((Real.hasDerivAt_log (by rw [harg0]; exact (hs i).ne')).comp 0 hd_arg).neg
        convert this using 1; rw [harg0]; ring
      have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin m, -Real.log (b i - A i ⬝ᵥ (x + t • v)))
          (∑ i : Fin m, (A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)) 0 := by
        simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
      have hgrad_eq : ∑ i : Fin m, (A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x) = polyBarrierGrad A b x ⬝ᵥ v := by
        simp only [polyBarrierGrad, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hgrad_eq] at hsum
      simpa [polyBarrier, Finset.sum_neg_distrib] using hsum
    · -- Exact multilinear self-concordance `|D³| ≤ 2 ‖v‖_H ‖w‖_H²`
      have hα_le : ∀ i : Fin m, |(A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)| ≤ quadNorm (polyBarrierHess A b x) v := by
        intro i
        unfold quadNorm; rw [hq_eq v]
        have hsq : ((A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)) ^ 2 ≤
            ∑ j : Fin m, ((A j ⬝ᵥ v) / (b j - A j ⬝ᵥ x)) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin m => ((A j ⬝ᵥ v) / (b j - A j ⬝ᵥ x)) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        calc |(A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)|
            = Real.sqrt (((A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (∑ j : Fin m, ((A j ⬝ᵥ v) / (b j - A j ⬝ᵥ x)) ^ 2) := Real.sqrt_le_sqrt hsq
      unfold polyBarrierD3
      rw [hq_eq w]
      calc |∑ i : Fin m, 2 * (A i ⬝ᵥ v) * (A i ⬝ᵥ w) ^ 2 / (b i - A i ⬝ᵥ x) ^ 3|
          ≤ ∑ i : Fin m, |2 * (A i ⬝ᵥ v) * (A i ⬝ᵥ w) ^ 2 / (b i - A i ⬝ᵥ x) ^ 3| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, 2 * |(A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)| *
              ((A i ⬝ᵥ w) / (b i - A i ⬝ᵥ x)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have : 2 * (A i ⬝ᵥ v) * (A i ⬝ᵥ w) ^ 2 / (b i - A i ⬝ᵥ x) ^ 3 =
                2 * ((A i ⬝ᵥ v) / (b i - A i ⬝ᵥ x)) * ((A i ⬝ᵥ w) / (b i - A i ⬝ᵥ x)) ^ 2 := by
              field_simp [(hs i).ne']
            rw [this, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg ((A i ⬝ᵥ w) / (b i - A i ⬝ᵥ x)))]
        _ ≤ ∑ i : Fin m, 2 * quadNorm (polyBarrierHess A b x) v *
              ((A i ⬝ᵥ w) / (b i - A i ⬝ᵥ x)) ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_le i) (by norm_num)) (sq_nonneg _)
        _ = 2 * quadNorm (polyBarrierHess A b x) v *
              ∑ i : Fin m, ((A i ⬝ᵥ w) / (b i - A i ⬝ᵥ x)) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
    · -- SPD Hessian under full column rank
      refine ⟨?_, fun v hv => ?_⟩
      · ext j k; simp only [Matrix.transpose_apply, polyBarrierHess]
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [hq_eq v]
        obtain ⟨i₀, hi₀⟩ := hrank v hv
        exact Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (div_ne_zero hi₀ (hs i₀).ne')⟩
    · -- Analytic center strict global optimality & uniqueness
      obtain ⟨i₀, hi₀⟩ := hrank (y - x) (sub_ne_zero.mpr hne)
      have hratio_pos : ∀ i : Fin m, 0 < (b i - A i ⬝ᵥ y) / (b i - A i ⬝ᵥ x) :=
        fun i => div_pos (sub_pos.mpr (hy i)) (hs i)
      have hratio_ne : (b i₀ - A i₀ ⬝ᵥ y) / (b i₀ - A i₀ ⬝ᵥ x) ≠ 1 := by
        intro h1
        have heq := (div_eq_one_iff_eq (hs i₀).ne').mp h1
        rw [dotProduct_sub] at hi₀; exact hi₀ (sub_eq_zero.mpr (by linarith [heq]))
      have hlog_strict : ∀ t : ℝ, 0 < t → t ≠ 1 → Real.log t < t - 1 :=
        fun t ht h1 => Real.log_lt_sub_one_of_pos ht h1
      have hsum_lt : ∑ i : Fin m, Real.log ((b i - A i ⬝ᵥ y) / (b i - A i ⬝ᵥ x)) <
          ∑ i : Fin m, ((b i - A i ⬝ᵥ y) / (b i - A i ⬝ᵥ x) - 1) :=
        Finset.sum_lt_sum
          (fun i _ => Real.log_le_sub_one_of_pos (hratio_pos i))
          ⟨i₀, Finset.mem_univ i₀, hlog_strict _ (hratio_pos i₀) hratio_ne⟩
      have hrhs_zero : ∑ i : Fin m, ((b i - A i ⬝ᵥ y) / (b i - A i ⬝ᵥ x) - 1) = 0 := by
        have h1 : ∀ i : Fin m, (b i - A i ⬝ᵥ y) / (b i - A i ⬝ᵥ x) - 1 =
            -(A i ⬝ᵥ (y - x)) / (b i - A i ⬝ᵥ x) := fun i => by
          rw [dotProduct_sub]; field_simp [(hs i).ne']; ring
        simp_rw [h1, neg_div, Finset.sum_neg_distrib, neg_eq_zero]
        have h2 : ∑ i : Fin m, (A i ⬝ᵥ (y - x)) / (b i - A i ⬝ᵥ x) =
            polyBarrierGrad A b x ⬝ᵥ (y - x) := by
          simp only [polyBarrierGrad, dotProduct, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [h2, hgrad, zero_dotProduct]
      have hlhs_eq : ∑ i : Fin m, Real.log ((b i - A i ⬝ᵥ y) / (b i - A i ⬝ᵥ x)) =
          polyBarrier A b x - polyBarrier A b y := by
        unfold polyBarrier
        rw [show -(∑ i : Fin m, Real.log (b i - A i ⬝ᵥ x)) -
              -(∑ i : Fin m, Real.log (b i - A i ⬝ᵥ y)) =
              ∑ i : Fin m, (Real.log (b i - A i ⬝ᵥ y) - Real.log (b i - A i ⬝ᵥ x)) by
            rw [neg_sub_neg, ← Finset.sum_sub_distrib]]
        exact Finset.sum_congr rfl fun i _ =>
          Real.log_div (sub_pos.mpr (hy i)).ne' (hs i).ne'
      linarith

/-! ### Part 2: General Bregman OMD & Simplex Exponentiated Gradient (`O56 × D40`) -/

/-- Bregman divergence `D_φ(x, y) = φ(x) - φ(y) - ⟪∇φ(y), x - y⟫` in any real inner product space. -/
def bregman {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  φ x - φ y - ⟪g y, x - y⟫

/-- Multi-step Exponentiated Gradient / Hedge trajectory starting at `uniformDist d`. -/
def egSeq {d : ℕ} (grad : ℕ → Fin d → ℝ) (η : ℝ) : ℕ → Fin d → ℝ
  | 0 => D40.uniformDist d
  | t + 1 => D40.mwuStep (egSeq grad η t) (grad t) η

private lemma bregman_three_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (g : E → E) (x y z : E) :
    bregman φ g x z + bregman φ g z y - bregman φ g x y = ⟪g y - g z, x - z⟫ := by
  unfold bregman
  rw [show x - y = (x - z) + (z - y) by abel, inner_add_right, inner_sub_left]
  ring

private lemma bregman_omd_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (g : E → E) (pNorm dNorm : E → ℝ)
    (grad : ℕ → E) (x : ℕ → E) (u : E) (μ η : ℝ) (T : ℕ)
    (hμ : 0 < μ) (hη : 0 < η)
    (hsym : ∀ a : E, pNorm (-a) = pNorm a)
    (hpair : ∀ a b : E, ⟪a, b⟫ ≤ dNorm a * pNorm b)
    (hsc : ∀ a b : E, (μ / 2) * (pNorm (a - b)) ^ 2 ≤ bregman φ g a b)
    (hnn : ∀ a b : E, 0 ≤ bregman φ g a b)
    (hopt : ∀ t : ℕ, 0 ≤ ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫) :
    ∑ t ∈ Finset.range T, ⟪grad t, x t - u⟫ ≤
      bregman φ g u (x 0) / η + (η / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 := by
  have hstep : ∀ t : ℕ, η * ⟪grad t, x t - u⟫ ≤
      bregman φ g u (x t) - bregman φ g u (x (t + 1)) + η ^ 2 / (2 * μ) * (dNorm (grad t)) ^ 2 := by
    intro t
    have ho := hopt t
    have hrewrite : ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫ =
        ⟪g (x (t + 1)) - g (x t), u - x (t + 1)⟫ + η * ⟪grad t, u - x (t + 1)⟫ := by
      rw [show g (x (t + 1)) - (g (x t) - η • grad t) =
          (g (x (t + 1)) - g (x t)) + η • grad t by abel, inner_add_left, inner_smul_left]
      simp
    rw [hrewrite] at ho
    have h3 := bregman_three_point φ g u (x t) (x (t + 1))
    have hflip : ⟪g (x t) - g (x (t + 1)), u - x (t + 1)⟫ =
        -⟪g (x (t + 1)) - g (x t), u - x (t + 1)⟫ := by
      rw [show g (x t) - g (x (t + 1)) = -(g (x (t + 1)) - g (x t)) by abel, inner_neg_left]
    have hsplit : ⟪grad t, x t - u⟫ = ⟪grad t, x t - x (t + 1)⟫ - ⟪grad t, u - x (t + 1)⟫ := by
      rw [show x t - u = (x t - x (t + 1)) - (u - x (t + 1)) by abel, inner_sub_right]
    have hcs := hpair (grad t) (x t - x (t + 1))
    have hsc_t := hsc (x (t + 1)) (x t)
    have hp_eq : pNorm (x (t + 1) - x t) = pNorm (x t - x (t + 1)) := by
      rw [← neg_sub (x t) (x (t + 1)), hsym]
    rw [hp_eq] at hsc_t
    have hsq : 0 ≤ (Real.sqrt (μ / 2) * pNorm (x t - x (t + 1)) -
        η / Real.sqrt (2 * μ) * dNorm (grad t)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (μ / 2) ^ 2 = μ / 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (2 * μ) ^ 2 = 2 * μ := Real.sq_sqrt (by positivity)
    have h3p : Real.sqrt (μ / 2) * (η / Real.sqrt (2 * μ)) = η / 2 := by
      have hs_p : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by positivity)
      have hrel : Real.sqrt (μ / 2) = Real.sqrt (2 * μ) / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
        congr 1; ring
      rw [hrel]; field_simp [hs_p.ne']
    have hcs_clean : η * ⟪grad t, x t - x (t + 1)⟫ ≤
        (μ / 2) * (pNorm (x t - x (t + 1))) ^ 2 + η ^ 2 / (2 * μ) * (dNorm (grad t)) ^ 2 := by
      have hexp : (Real.sqrt (μ / 2) * pNorm (x t - x (t + 1)) -
          η / Real.sqrt (2 * μ) * dNorm (grad t)) ^ 2 =
          (μ / 2) * (pNorm (x t - x (t + 1))) ^ 2 -
          η * (dNorm (grad t) * pNorm (x t - x (t + 1))) +
          η ^ 2 / (2 * μ) * (dNorm (grad t)) ^ 2 := by
        calc (Real.sqrt (μ / 2) * pNorm (x t - x (t + 1)) -
              η / Real.sqrt (2 * μ) * dNorm (grad t)) ^ 2
            = Real.sqrt (μ / 2) ^ 2 * pNorm (x t - x (t + 1)) ^ 2 -
              2 * (Real.sqrt (μ / 2) * (η / Real.sqrt (2 * μ))) *
                (dNorm (grad t) * pNorm (x t - x (t + 1))) +
              η ^ 2 / Real.sqrt (2 * μ) ^ 2 * dNorm (grad t) ^ 2 := by ring
          _ = _ := by rw [h1, h2, h3p]; ring
      nlinarith [hsq, hexp, hcs, hη]
    rw [hsplit, mul_sub]; linarith [ho, h3, hflip, hsc_t, hcs_clean]
  have hsum : η * ∑ t ∈ Finset.range T, ⟪grad t, x t - u⟫ ≤
      bregman φ g u (x 0) - bregman φ g u (x T) +
        (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range T, η * ⟪grad t, x t - u⟫
        ≤ ∑ t ∈ Finset.range T, (bregman φ g u (x t) - bregman φ g u (x (t + 1)) +
            η ^ 2 / (2 * μ) * (dNorm (grad t)) ^ 2) :=
          Finset.sum_le_sum fun t _ => hstep t
      _ = (∑ t ∈ Finset.range T, (bregman φ g u (x t) - bregman φ g u (x (t + 1)))) +
            (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = bregman φ g u (x 0) - bregman φ g u (x T) +
            (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 := by
          congr 1
          have hs := Finset.sum_range_sub (fun t => bregman φ g u (x t)) T
          rw [show ∑ t ∈ Finset.range T, (bregman φ g u (x t) - bregman φ g u (x (t + 1))) =
              -(∑ t ∈ Finset.range T, (bregman φ g u (x (t + 1)) - bregman φ g u (x t))) by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by ring]
          rw [hs]; ring
  have hdiv := div_le_div_of_nonneg_right
    (show η * ∑ t ∈ Finset.range T, ⟪grad t, x t - u⟫ ≤
      bregman φ g u (x 0) + (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 by
        linarith [hnn u (x T)]) hη.le
  rw [mul_div_cancel_left₀ _ hη.ne'] at hdiv
  refine le_trans hdiv ?_
  have : (bregman φ g u (x 0) +
      (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2) / η =
      bregman φ g u (x 0) / η + (η / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 := by
    field_simp [hη.ne', hμ.ne']
  linarith

/-- **Theorem 2 (`O56` / `O-20` — Cross-Pillar `O56 × D40`): Bregman Three-Point Identity,
Generalized Pythagorean Projection, Universal OMD Regret & Batch Mirror Descent, and Simplex
Exponentiated Gradient `G_∞ √(2 T log d)` Strictly Beating `L₂`-OGD** (reusing
`D40.finite_pinsker`, `D40.mwu_three_point_identity`, and `D40.klDiv_uniform_le`). -/
theorem bregman_omd_and_exponentiated_gradient :
    -- (1) Exact Bregman three-point identity & generalized Pythagorean projection inequality
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (x y z : E),
      bregman φ g x z + bregman φ g z y - bregman φ g x y = ⟪g y - g z, x - z⟫) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (C : Set E) (u xPlus y : E),
      (0 ≤ ⟪g xPlus - g y, u - xPlus⟫) →
      bregman φ g u xPlus + bregman φ g xPlus y ≤ bregman φ g u y) ∧
    -- (2) Universal OMD regret bound in ANY real inner product space E with ANY dual norm pair
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (pNorm dNorm : E → ℝ) (C : Set E)
      (grad : ℕ → E) (x : ℕ → E) (u : E) (μ η : ℝ) (T : ℕ),
      0 < μ → 0 < η → u ∈ C →
      (∀ a : E, pNorm (-a) = pNorm a) →
      (∀ a b : E, ⟪a, b⟫ ≤ dNorm a * pNorm b) →
      (∀ a b : E, (μ / 2) * (pNorm (a - b)) ^ 2 ≤ bregman φ g a b) →
      (∀ a b : E, 0 ≤ bregman φ g a b) →
      (∀ t : ℕ, x (t + 1) ∈ C ∧
        0 ≤ ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫) →
      ∑ t ∈ Finset.range T, ⟪grad t, x t - u⟫ ≤
        bregman φ g u (x 0) / η + (η / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2) ∧
    -- (3) Optimal-step batch Mirror Descent `O(1/√T)` convergence
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (pNorm dNorm : E → ℝ) (C : Set E)
      (f : E → ℝ) (grad : ℕ → E) (x : ℕ → E) (u : E) (μ D0 G : ℝ) (T : ℕ),
      0 < μ → 0 < D0 → 0 < G → 1 ≤ T → u ∈ C →
      (∀ a : E, pNorm (-a) = pNorm a) →
      (∀ a : E, 0 ≤ dNorm a) →
      (∀ a b : E, ⟪a, b⟫ ≤ dNorm a * pNorm b) →
      (∀ a b : E, (μ / 2) * (pNorm (a - b)) ^ 2 ≤ bregman φ g a b) →
      (∀ a b : E, 0 ≤ bregman φ g a b) →
      bregman φ g u (x 0) ≤ D0 →
      (∀ t < T, dNorm (grad t) ≤ G ∧ f (x t) - f u ≤ ⟪grad t, x t - u⟫) →
      let η := Real.sqrt (2 * μ * D0 / ((T : ℝ) * G ^ 2))
      (∀ t : ℕ, 0 ≤ ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫) →
      (∑ t ∈ Finset.range T, (f (x t) - f u)) / (T : ℝ) ≤
        G * Real.sqrt (2 * D0 / (μ * (T : ℝ)))) ∧
    -- (4) Cross-pillar O56 × D40: Simplex Exponentiated Gradient / Hedge `G_∞ √(2 T log d)` regret
    --     (using D40.finite_pinsker with μ = 1 in ℓ₁!) & strict separation vs L₂-OGD for ALL d ≥ 2
    (∀ {d T : ℕ} (grad : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (G η : ℝ),
      0 < d → D40.IsSimplex u → 0 ≤ G → 0 < η →
      (∀ t < T, ∀ i : Fin d, |grad t i| ≤ G) →
      ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad η t i - u i) ≤
        Real.log (d : ℝ) / η + (η / 2) * (T : ℝ) * G ^ 2) ∧
    (∀ {d T : ℕ} (grad : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (G : ℝ),
      2 ≤ d → 1 ≤ T → D40.IsSimplex u → 0 < G →
      (∀ t < T, ∀ i : Fin d, |grad t i| ≤ G) →
      let ηStar := Real.sqrt (2 * Real.log (d : ℝ) / ((T : ℝ) * G ^ 2))
      ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - u i) ≤
        G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) ∧
      G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) <
        G * Real.sqrt (2 * (d : ℝ) * (T : ℝ))) := by
  refine ⟨bregman_three_point, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1b) Generalized Pythagorean projection inequality
    intro E _ _ φ g _ u xPlus y hopt
    have h := bregman_three_point φ g u y xPlus
    have hf : ⟪g y - g xPlus, u - xPlus⟫ = -⟪g xPlus - g y, u - xPlus⟫ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  · -- (2) Universal OMD regret
    intro E _ _ φ g pNorm dNorm _ grad x u μ η T hμ hη _ hsym hpair hsc hnn hopt
    exact bregman_omd_aux φ g pNorm dNorm grad x u μ η T hμ hη hsym hpair hsc hnn (fun t => (hopt t).2)
  · -- (3) Batch mirror descent O(1/√T)
    intro E _ _ φ g pNorm dNorm _ f grad x u μ D0 G T hμ hD0 hG hT _ hsym hdnn hpair hsc hnn hD0_le hfg η hopt
    have hT_p : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hη_p : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hreg := bregman_omd_aux φ g pNorm dNorm grad x u μ η T hμ hη_p hsym hpair hsc hnn hopt
    have hf_le : ∑ t ∈ Finset.range T, (f (x t) - f u) ≤
        ∑ t ∈ Finset.range T, ⟪grad t, x t - u⟫ :=
      Finset.sum_le_sum fun t ht => (hfg t (Finset.mem_range.mp ht)).2
    have hG_le : ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 ≤ (T : ℝ) * G ^ 2 := by
      calc ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2
          ≤ ∑ _t ∈ Finset.range T, G ^ 2 :=
            Finset.sum_le_sum fun t ht => by
              have h := (hfg t (Finset.mem_range.mp ht)).1
              nlinarith [hdnn (grad t), hG]
        _ = (T : ℝ) * G ^ 2 := by simp
    have hstep1 : ∑ t ∈ Finset.range T, (f (x t) - f u) ≤
        D0 / η + (η / (2 * μ)) * ((T : ℝ) * G ^ 2) := by
      have h1 : bregman φ g u (x 0) / η ≤ D0 / η :=
        div_le_div_of_nonneg_right hD0_le hη_p.le
      have h2 : (η / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2 ≤
          (η / (2 * μ)) * ((T : ℝ) * G ^ 2) :=
        mul_le_mul_of_nonneg_left hG_le (by positivity)
      linarith
    have hη_sq : η ^ 2 = 2 * μ * D0 / ((T : ℝ) * G ^ 2) :=
      Real.sq_sqrt (by positivity)
    have hopt_eq : (D0 / η + (η / (2 * μ)) * ((T : ℝ) * G ^ 2)) / (T : ℝ) =
        G * Real.sqrt (2 * D0 / (μ * (T : ℝ))) := by
      have hterm : D0 / η = (η / (2 * μ)) * ((T : ℝ) * G ^ 2) := by
        rw [div_eq_iff hη_p.ne']
        have : η ^ 2 * ((T : ℝ) * G ^ 2) = 2 * μ * D0 := by
          rw [hη_sq]; field_simp [hT_p.ne', hG.ne']
        field_simp [hμ.ne']; linarith
      rw [hterm]
      have hsq_eq : (2 * ((η / (2 * μ)) * ((T : ℝ) * G ^ 2)) / (T : ℝ)) ^ 2 =
          (G * Real.sqrt (2 * D0 / (μ * (T : ℝ)))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hT_p.ne', hμ.ne']
        rw [hη_sq]; field_simp [hT_p.ne', hG.ne', hμ.ne']
      have hl_nn : 0 ≤ 2 * ((η / (2 * μ)) * ((T : ℝ) * G ^ 2)) / (T : ℝ) := by positivity
      have hr_nn : 0 ≤ G * Real.sqrt (2 * D0 / (μ * (T : ℝ))) := by positivity
      have heq2 : ((η / (2 * μ)) * ((T : ℝ) * G ^ 2) + (η / (2 * μ)) * ((T : ℝ) * G ^ 2)) / (T : ℝ) =
          2 * ((η / (2 * μ)) * ((T : ℝ) * G ^ 2)) / (T : ℝ) := by ring
      rw [heq2]
      nlinarith [hsq_eq, hl_nn, hr_nn]
    rw [← hopt_eq]
    exact div_le_div_of_nonneg_right hstep1 hT_p.le
  · -- (4a) Cross-pillar O56 × D40: Simplex Exponentiated Gradient via D40.finite_pinsker
    intro d T grad u G η hd hu hG hη hgrad
    have hpos : ∀ t : ℕ, D40.IsPosSimplex (egSeq grad η t) := by
      intro t
      induction t with
      | zero => exact D40.uniformDist_isPosSimplex hd
      | succ k ih => exact D40.mwuStep_isPosSimplex ih (grad k) η
    have hstep : ∀ t < T, η * ∑ i : Fin d, grad t i * (egSeq grad η t i - u i) ≤
        D40.klDiv u (egSeq grad η t) - D40.klDiv u (egSeq grad η (t + 1)) +
          (η ^ 2 / 2) * G ^ 2 := by
      intro t ht
      have h3 := D40.mwu_three_point_identity hu (hpos t) (grad t) η
      have hp := D40.finite_pinsker
        (D40.isPosSimplex_isSimplex (hpos (t + 1))) (hpos t)
      have hpair_inf : ∑ i : Fin d, grad t i * (egSeq grad η t i - egSeq grad η (t + 1) i) ≤
          G * D40.l1Dist (egSeq grad η (t + 1)) (egSeq grad η t) := by
        unfold D40.l1Dist
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc grad t i * (egSeq grad η t i - egSeq grad η (t + 1) i)
            ≤ |grad t i * (egSeq grad η t i - egSeq grad η (t + 1) i)| := le_abs_self _
          _ = |grad t i| * |egSeq grad η (t + 1) i - egSeq grad η t i| := by
              rw [abs_mul, abs_sub_comm]
          _ ≤ G * |egSeq grad η (t + 1) i - egSeq grad η t i| :=
              mul_le_mul_of_nonneg_right (hgrad t ht i) (abs_nonneg _)
      have hsplit : ∑ i : Fin d, grad t i * (egSeq grad η t i - u i) =
          ∑ i : Fin d, grad t i * (egSeq grad η t i - egSeq grad η (t + 1) i) -
          ∑ i : Fin d, (u i - egSeq grad η (t + 1) i) * grad t i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hsq : 0 ≤ (D40.l1Dist (egSeq grad η (t + 1)) (egSeq grad η t) - η * G) ^ 2 := sq_nonneg _
      change D40.klDiv u (egSeq grad η (t + 1)) - D40.klDiv u (egSeq grad η t) +
        D40.klDiv (egSeq grad η (t + 1)) (egSeq grad η t) =
        η * ∑ i : Fin d, (u i - egSeq grad η (t + 1) i) * grad t i at h3
      rw [hsplit, mul_sub]
      nlinarith [h3, hp, hpair_inf, hsq, hη]
    have hsum : ∑ t ∈ Finset.range T, η * ∑ i : Fin d, grad t i * (egSeq grad η t i - u i) ≤
        D40.klDiv u (egSeq grad η 0) - D40.klDiv u (egSeq grad η T) +
          (T : ℝ) * ((η ^ 2 / 2) * G ^ 2) := by
      calc ∑ t ∈ Finset.range T, η * ∑ i : Fin d, grad t i * (egSeq grad η t i - u i)
          ≤ ∑ t ∈ Finset.range T,
              (D40.klDiv u (egSeq grad η t) - D40.klDiv u (egSeq grad η (t + 1)) +
                (η ^ 2 / 2) * G ^ 2) :=
            Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
        _ = (∑ t ∈ Finset.range T,
              (D40.klDiv u (egSeq grad η t) - D40.klDiv u (egSeq grad η (t + 1)))) +
              (T : ℝ) * ((η ^ 2 / 2) * G ^ 2) := by
            rw [Finset.sum_add_distrib]; simp
        _ = D40.klDiv u (egSeq grad η 0) - D40.klDiv u (egSeq grad η T) +
              (T : ℝ) * ((η ^ 2 / 2) * G ^ 2) := by
            congr 1
            have := Finset.sum_range_sub (fun t => D40.klDiv u (egSeq grad η t)) T
            -- sum (f(t+1) - f(t)) = f T - f 0
            rw [show ∑ t ∈ Finset.range T,
                  (D40.klDiv u (egSeq grad η t) - D40.klDiv u (egSeq grad η (t + 1))) =
                -(∑ t ∈ Finset.range T,
                  (D40.klDiv u (egSeq grad η (t + 1)) - D40.klDiv u (egSeq grad η t))) by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by ring]
            rw [this]; ring
    have hkl0 : D40.klDiv u (egSeq grad η 0) ≤ Real.log (d : ℝ) :=
      D40.klDiv_uniform_le hd hu
    have hklT : 0 ≤ D40.klDiv u (egSeq grad η T) :=
      (D40.klDiv_nonneg_and_eq_zero_iff hu (hpos T)).1
    rw [← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right (show η * ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad η t i - u i) ≤ Real.log (d : ℝ) +
        (T : ℝ) * ((η ^ 2 / 2) * G ^ 2) by linarith [hsum, hkl0, hklT]) hη.le
    rw [mul_div_cancel_left₀ _ hη.ne'] at hdiv
    refine le_trans hdiv ?_
    field_simp [hη.ne']; ring_nf; exact le_rfl
  · -- (4b) Optimal η* = √(2 log d / (T G²)) and strict separation vs L₂-OGD for ALL d ≥ 2
    intro d T grad u G hd hT hu hG hgrad ηStar
    have hd_p : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hT_p : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hlog_p : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hη_p : 0 < ηStar := Real.sqrt_pos.mpr (by positivity)
    have hη_sq : ηStar ^ 2 = 2 * Real.log (d : ℝ) / ((T : ℝ) * G ^ 2) :=
      Real.sq_sqrt (by positivity)
    have hbase : ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - u i) ≤
        Real.log (d : ℝ) / ηStar + (ηStar / 2) * (T : ℝ) * G ^ 2 := by
      have hpos : ∀ t : ℕ, D40.IsPosSimplex (egSeq grad ηStar t) := fun t => by
        induction t with
        | zero => exact D40.uniformDist_isPosSimplex (by omega)
        | succ k ih => exact D40.mwuStep_isPosSimplex ih (grad k) ηStar
      have hstep : ∀ t < T, ηStar * ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - u i) ≤
          D40.klDiv u (egSeq grad ηStar t) - D40.klDiv u (egSeq grad ηStar (t + 1)) +
            (ηStar ^ 2 / 2) * G ^ 2 := by
        intro t ht
        have h3 := D40.mwu_three_point_identity hu (hpos t) (grad t) ηStar
        have hp := D40.finite_pinsker (D40.isPosSimplex_isSimplex (hpos (t + 1))) (hpos t)
        have hpair_inf : ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - egSeq grad ηStar (t + 1) i) ≤
            G * D40.l1Dist (egSeq grad ηStar (t + 1)) (egSeq grad ηStar t) := by
          unfold D40.l1Dist; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          calc grad t i * (egSeq grad ηStar t i - egSeq grad ηStar (t + 1) i)
              ≤ |grad t i * (egSeq grad ηStar t i - egSeq grad ηStar (t + 1) i)| := le_abs_self _
            _ = |grad t i| * |egSeq grad ηStar (t + 1) i - egSeq grad ηStar t i| := by
                rw [abs_mul, abs_sub_comm]
            _ ≤ G * |egSeq grad ηStar (t + 1) i - egSeq grad ηStar t i| :=
                mul_le_mul_of_nonneg_right (hgrad t ht i) (abs_nonneg _)
        have hsplit : ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - u i) =
            ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - egSeq grad ηStar (t + 1) i) -
            ∑ i : Fin d, (u i - egSeq grad ηStar (t + 1) i) * grad t i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        have hsq : 0 ≤ (D40.l1Dist (egSeq grad ηStar (t + 1)) (egSeq grad ηStar t) - ηStar * G) ^ 2 :=
          sq_nonneg _
        change D40.klDiv u (egSeq grad ηStar (t + 1)) - D40.klDiv u (egSeq grad ηStar t) +
          D40.klDiv (egSeq grad ηStar (t + 1)) (egSeq grad ηStar t) =
          ηStar * ∑ i : Fin d, (u i - egSeq grad ηStar (t + 1) i) * grad t i at h3
        rw [hsplit, mul_sub]; nlinarith [h3, hp, hpair_inf, hsq, hη_p]
      have hsum : ηStar * ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - u i) ≤
          Real.log (d : ℝ) + (T : ℝ) * ((ηStar ^ 2 / 2) * G ^ 2) := by
        have := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) => hstep t (Finset.mem_range.mp ht)
        rw [← Finset.mul_sum] at this
        rw [Finset.sum_add_distrib] at this
        have htel : ∑ t ∈ Finset.range T,
            (D40.klDiv u (egSeq grad ηStar t) - D40.klDiv u (egSeq grad ηStar (t + 1))) =
            D40.klDiv u (egSeq grad ηStar 0) - D40.klDiv u (egSeq grad ηStar T) := by
          have hs := Finset.sum_range_sub (fun t => D40.klDiv u (egSeq grad ηStar t)) T
          rw [show ∑ t ∈ Finset.range T,
              (D40.klDiv u (egSeq grad ηStar t) - D40.klDiv u (egSeq grad ηStar (t + 1))) =
            -(∑ t ∈ Finset.range T,
              (D40.klDiv u (egSeq grad ηStar (t + 1)) - D40.klDiv u (egSeq grad ηStar t))) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by ring]
          rw [hs]; ring
        rw [htel] at this; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
        have hkl0 : D40.klDiv u (egSeq grad ηStar 0) ≤ Real.log (d : ℝ) :=
          D40.klDiv_uniform_le (by omega : 0 < d) hu
        have hklT : 0 ≤ D40.klDiv u (egSeq grad ηStar T) :=
          (D40.klDiv_nonneg_and_eq_zero_iff hu (hpos T)).1
        linarith [this, hkl0, hklT]
      have hdiv := div_le_div_of_nonneg_right hsum hη_p.le
      rw [mul_div_cancel_left₀ _ hη_p.ne'] at hdiv
      refine le_trans hdiv ?_; field_simp [hη_p.ne']; ring_nf; exact le_rfl
    have heq : Real.log (d : ℝ) / ηStar + (ηStar / 2) * (T : ℝ) * G ^ 2 =
        G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) := by
      have hhalf : Real.log (d : ℝ) / ηStar = (ηStar / 2) * (T : ℝ) * G ^ 2 := by
        rw [div_eq_iff hη_p.ne']
        have : ηStar ^ 2 * ((T : ℝ) * G ^ 2) = 2 * Real.log (d : ℝ) := by
          rw [hη_sq]; field_simp [hT_p.ne', hG.ne']
        linarith
      rw [hhalf]
      have hrhs_sq : (G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ))) ^ 2 =
          G ^ 2 * (2 * (T : ℝ) * Real.log (d : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsq : (2 * ((ηStar / 2) * (T : ℝ) * G ^ 2)) ^ 2 =
          (G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ))) ^ 2 := by
        rw [hrhs_sq]
        calc (2 * ((ηStar / 2) * (T : ℝ) * G ^ 2)) ^ 2
            = ηStar ^ 2 * (T : ℝ) ^ 2 * G ^ 4 := by ring
          _ = 2 * Real.log (d : ℝ) / ((T : ℝ) * G ^ 2) * (T : ℝ) ^ 2 * G ^ 4 := by rw [hη_sq]
          _ = G ^ 2 * (2 * (T : ℝ) * Real.log (d : ℝ)) := by field_simp [hT_p.ne', hG.ne']
      rw [show (ηStar / 2) * (T : ℝ) * G ^ 2 + (ηStar / 2) * (T : ℝ) * G ^ 2 =
          2 * ((ηStar / 2) * (T : ℝ) * G ^ 2) by ring]
      nlinarith [hsq, show 0 ≤ 2 * ((ηStar / 2) * (T : ℝ) * G ^ 2) by positivity,
        show 0 ≤ G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) by positivity]
    refine ⟨by linarith, ?_⟩
    have hlog_lt : Real.log (d : ℝ) < (d : ℝ) := by
      have := Real.log_le_sub_one_of_pos hd_p; linarith
    exact mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)) hG

/-! ### Part 3: Chambolle–Pock (2011) PDHG Primal–Dual Convergence (Closing `O-12`'s Gap!) -/

/-- Chambolle–Pock PDHG metric quadratic form `‖x‖²/(2τ) + ‖y‖²/(2σ) - ⟪K x, y⟫`. -/
def pdhgMetric {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (τ σ : ℝ) (K : E →ₗ[ℝ] F) (x : E) (y : F) : ℝ :=
  ‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ) - ⟪K x, y⟫

/-- Saddle-point Lagrangian `ℒ(x, y) = g(x) + ⟪K x, y⟫ - f*(y)`. -/
def saddleLag {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : E → ℝ) (fConj : F → ℝ) (K : E →ₗ[ℝ] F) (x : E) (y : F) : ℝ :=
  g x + ⟪K x, y⟫ - fConj y

private lemma pdhg_k_amgm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : E →ₗ[ℝ] F) (τ σ L : ℝ) (hτ : 0 < τ) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hK : ∀ u, ‖K u‖ ≤ L * ‖u‖) (u : E) (v : F) :
    ⟪K u, v⟫ ≤ Real.sqrt (τ * σ) * L * (‖u‖ ^ 2 / (2 * τ) + ‖v‖ ^ 2 / (2 * σ)) := by
  have hcs : ⟪K u, v⟫ ≤ L * ‖u‖ * ‖v‖ :=
    le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hK u) (norm_nonneg v))
  have hsq : 0 ≤ (‖u‖ / Real.sqrt τ - ‖v‖ / Real.sqrt σ) ^ 2 := sq_nonneg _
  have hst : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hss : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hprod : Real.sqrt τ * Real.sqrt σ = Real.sqrt (τ * σ) := (Real.sqrt_mul hτ.le σ).symm
  have hst_p : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hss_p : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have ham : ‖u‖ * ‖v‖ ≤ Real.sqrt (τ * σ) * (‖u‖ ^ 2 / (2 * τ) + ‖v‖ ^ 2 / (2 * σ)) := by
    have h1 : 2 * (‖u‖ / Real.sqrt τ) * (‖v‖ / Real.sqrt σ) ≤ ‖u‖ ^ 2 / τ + ‖v‖ ^ 2 / σ := by
      rw [sub_sq, div_pow, div_pow, hst, hss] at hsq; linarith
    have h2 : ‖u‖ * ‖v‖ / Real.sqrt (τ * σ) ≤ ‖u‖ ^ 2 / (2 * τ) + ‖v‖ ^ 2 / (2 * σ) := by
      rw [← hprod]; field_simp [hst_p.ne', hss_p.ne'] at h1 ⊢; linarith
    exact ((div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hτ hσ))).mp h2).trans_eq (by ring)
  nlinarith [hcs, ham, hL]

private lemma pdhg_k_amgm2 {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : E →ₗ[ℝ] F) (τ L : ℝ) (hτ : 0 < τ) (hL : 0 ≤ L)
    (hK : ∀ u, ‖K u‖ ≤ L * ‖u‖) (u : E) (v : F) :
    ⟪K u, v⟫ ≤ ‖u‖ ^ 2 / (2 * τ) + τ * L ^ 2 * ‖v‖ ^ 2 / 2 := by
  have hcs : ⟪K u, v⟫ ≤ L * ‖u‖ * ‖v‖ :=
    le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hK u) (norm_nonneg v))
  have hsq : 0 ≤ (‖u‖ - τ * L * ‖v‖) ^ 2 := sq_nonneg _
  have hmul : 2 * τ * (L * ‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + τ ^ 2 * L ^ 2 * ‖v‖ ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * τ)
  have hfin : L * ‖u‖ * ‖v‖ ≤ ‖u‖ ^ 2 / (2 * τ) + τ * L ^ 2 * ‖v‖ ^ 2 / 2 := by
    field_simp [hτ.ne'] at hdiv ⊢; linarith
  exact le_trans hcs hfin

private lemma pdhg_three_point {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b c : V) :
    2 * ⟪a - b, b - c⟫ = ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 - ‖b - a‖ ^ 2 := by
  have h1 : ‖a - c‖ ^ 2 = ‖(a - b) + (b - c)‖ ^ 2 := by congr 1; abel
  rw [h1, norm_add_sq_real, norm_sub_rev b a]; ring

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (`O56` / `O-20` — Closing `O-12`'s Explicit Gap): Chambolle–Pock (2011)
Primal–Dual Hybrid Gradient (PDHG) Metric Coercivity, Exact `θ = 1` Telescoping, Ergodic `O(1/T)`
Lagrangian Gap, Iterate Boundedness, and Linear Convergence under Strong Convexity**. -/
theorem chambolle_pock_pdhg_and_saddle_gap :
    -- (1) Exact PDHG metric coercivity under τ σ L² < 1 & failure witness when τ σ L² > 1
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (K : E →ₗ[ℝ] F) (τ σ L : ℝ),
      0 < τ → 0 < σ → 0 ≤ L → (∀ x : E, ‖K x‖ ≤ L * ‖x‖) →
      ∀ (x : E) (y : F),
        (1 - Real.sqrt (τ * σ) * L) * (‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ)) ≤
          pdhgMetric τ σ K x y) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (K : E →ₗ[ℝ] F) (τ σ L : ℝ) (x0 : E),
      0 < τ → 0 < σ → 0 < L → 1 < τ * σ * L ^ 2 → x0 ≠ 0 → ‖K x0‖ = L * ‖x0‖ →
      ∃ y0 : F, pdhgMetric τ σ K x0 y0 < 0) ∧
    -- (2) Constant-step θ = 1 PDHG: exact telescoping sum, ergodic O(1/T) gap & boundedness
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (g : E → ℝ) (fConj : F → ℝ) (K : E →ₗ[ℝ] F) (Kstar : F →ₗ[ℝ] E)
      (x : ℕ → E) (y : ℕ → F) (τ σ L : ℝ) (T : ℕ),
      0 < τ → 0 < σ → 0 ≤ L → τ * σ * L ^ 2 ≤ 1 → 1 ≤ T →
      (∀ u v, ⟪K u, v⟫ = ⟪u, Kstar v⟫) →
      (∀ u, ‖K u‖ ≤ L * ‖u‖) →
      ConvexOn ℝ Set.univ g → ConvexOn ℝ Set.univ fConj →
      (∀ k < T, ∀ v : F,
        fConj (y (k + 1)) - fConj v ≤
          ⟪(1 / σ) • (y k - y (k + 1)) + K (if k = 0 then x 0 else (2 : ℝ) • x k - x (k - 1)),
            y (k + 1) - v⟫) →
      (∀ k < T, ∀ u : E,
        g (x (k + 1)) - g u ≤
          ⟪(1 / τ) • (x k - x (k + 1)) - Kstar (y (k + 1)), x (k + 1) - u⟫) →
      ∀ (u : E) (v : F),
        (∑ k ∈ Finset.range T, (saddleLag g fConj K (x (k + 1)) v -
            saddleLag g fConj K u (y (k + 1)))) ≤
          ‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ) -
            ‖x T - u‖ ^ 2 / (2 * τ) - (1 - τ * σ * L ^ 2) * (‖y T - v‖ ^ 2 / (2 * σ)) ∧
        saddleLag g fConj K ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, x (k + 1)) v -
          saddleLag g fConj K u ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, y (k + 1)) ≤
          (‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ)) / (T : ℝ)) ∧
    -- (3) Linear convergence under strong convexity `(μ_g, μ_{f*})` at constant `(τ, σ, θ)`
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (g : E → ℝ) (fConj : F → ℝ) (K : E →ₗ[ℝ] F) (Kstar : F →ₗ[ℝ] E)
      (x : ℕ → E) (y : ℕ → F) (xStar : E) (yStar : F)
      (τ σ L μg μf θ : ℝ) (T : ℕ),
      0 < τ → 0 < σ → 0 ≤ L → 0 < μg → 0 < μf →
      0 < θ → θ < 1 →
      1 ≤ θ * (1 + τ * μg) → 1 ≤ θ * (1 + σ * μf) → τ * σ * L ^ 2 ≤ 1 →
      1 ≤ T →
      (∀ u v, ⟪K u, v⟫ = ⟪u, Kstar v⟫) →
      (∀ u, ‖K u‖ ≤ L * ‖u‖) →
      (∀ u v, saddleLag g fConj K xStar v ≤ saddleLag g fConj K u yStar) →
      (∀ k < T,
        fConj (y (k + 1)) - fConj yStar + (μf / 2) * ‖y (k + 1) - yStar‖ ^ 2 ≤
          ⟪(1 / σ) • (y k - y (k + 1)) +
            K (if k = 0 then x 0 else x k + θ • (x k - x (k - 1))),
            y (k + 1) - yStar⟫) →
      (∀ k < T,
        g (x (k + 1)) - g xStar + (μg / 2) * ‖x (k + 1) - xStar‖ ^ 2 ≤
          ⟪(1 / τ) • (x k - x (k + 1)) - Kstar (y (k + 1)), x (k + 1) - xStar⟫) →
      (1 + τ * μg) * (‖x T - xStar‖ ^ 2 / (2 * τ)) +
        (1 + σ * μf - τ * σ * L ^ 2) * (‖y T - yStar‖ ^ 2 / (2 * σ)) ≤
        θ ^ (T - 1) * (‖x 0 - xStar‖ ^ 2 / (2 * τ) + ‖y 0 - yStar‖ ^ 2 / (2 * σ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) Coercivity
    intro E F _ _ _ _ K τ σ L hτ hσ hL hK x y
    unfold pdhgMetric
    linarith [pdhg_k_amgm K τ σ L hτ hσ hL hK x y]
  · -- (1b) Failure witness when τ σ L² > 1
    intro E F _ _ _ _ K τ σ L x0 hτ hσ hL hgt hx0 hKx0
    refine ⟨(Real.sqrt (σ / τ) / L) • K x0, ?_⟩
    unfold pdhgMetric
    have hsn : ‖(Real.sqrt (σ / τ) / L) • K x0‖ ^ 2 = (σ / τ) * ‖x0‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (Real.sqrt_pos.mpr (div_pos hσ hτ)) hL),
        hKx0, show Real.sqrt (σ / τ) / L * (L * ‖x0‖) = Real.sqrt (σ / τ) * ‖x0‖ by
          field_simp [hL.ne'],
        mul_pow, Real.sq_sqrt (div_pos hσ hτ).le]
    have hin : ⟪K x0, (Real.sqrt (σ / τ) / L) • K x0⟫ = Real.sqrt (σ / τ) * L * ‖x0‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hKx0]; field_simp [hL.ne']
    rw [hsn, hin]
    have hsqrt_gt : 1 < Real.sqrt (τ * σ) * L := by
      have h1 : (1 : ℝ) ^ 2 < (Real.sqrt (τ * σ) * L) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_pos hτ hσ).le]; linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (τ * σ)) hL.le]
    have hrel : Real.sqrt (σ / τ) = Real.sqrt (τ * σ) / τ := by
      rw [Real.sqrt_div hσ.le, Real.sqrt_mul hτ.le]
      field_simp [(Real.sqrt_pos.mpr hτ).ne']
      rw [Real.sq_sqrt hτ.le]
    have hsimp : ‖x0‖ ^ 2 / (2 * τ) + σ / τ * ‖x0‖ ^ 2 / (2 * σ) -
        Real.sqrt (σ / τ) * L * ‖x0‖ ^ 2 =
        (1 - Real.sqrt (τ * σ) * L) * ‖x0‖ ^ 2 / τ := by
      rw [hrel]; field_simp [hτ.ne', hσ.ne']; ring
    rw [hsimp]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hx0))) hτ
  · -- (2) θ = 1 PDHG telescoping + ergodic O(1/T) gap
    intro E F _ _ _ _ g fConj K Kstar x y τ σ L T hτ hσ hL hprod hT hadj hK hg hf hy hx u v
    have hsqrt_le : Real.sqrt (τ * σ) * L ≤ 1 := by
      have : (Real.sqrt (τ * σ) * L) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_pos hτ hσ).le]; linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (τ * σ)) hL]
    let Δx : ℕ → E := fun k => if k = 0 then 0 else x k - x (k - 1)
    let Φ : ℕ → ℝ := fun k =>
      ‖x k - u‖ ^ 2 / (2 * τ) + ‖y k - v‖ ^ 2 / (2 * σ) + ⟪K (Δx k), y k - v⟫
    have hstep : ∀ k < T,
        saddleLag g fConj K (x (k + 1)) v - saddleLag g fConj K u (y (k + 1)) ≤
          (Φ k - Φ (k + 1)) -
          (‖Δx (k + 1)‖ ^ 2 / (2 * τ) -
            Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) -
          ((1 - Real.sqrt (τ * σ) * L) * (‖y (k + 1) - y k‖ ^ 2 / (2 * σ))) := by
      intro k hk
      have hxk_bar : (if k = 0 then x 0 else (2 : ℝ) • x k - x (k - 1)) = x k + Δx k := by
        by_cases hk0 : k = 0
        · simp [hk0, Δx]
        · simp only [hk0, ↓reduceIte, Δx]; rw [two_smul]; abel
      have hdx_succ : Δx (k + 1) = x (k + 1) - x k := by simp [Δx]
      have hyk := hy k hk v
      have hxk := hx k hk u
      rw [hxk_bar, inner_add_left, inner_smul_left] at hyk
      rw [inner_sub_left, inner_smul_left] at hxk
      simp only [conj_trivial] at hyk hxk
      have hy3 : (1 / σ) * ⟪y k - y (k + 1), y (k + 1) - v⟫ =
          (‖y k - v‖ ^ 2 - ‖y (k + 1) - v‖ ^ 2 - ‖y (k + 1) - y k‖ ^ 2) / (2 * σ) := by
        have := pdhg_three_point (y k) (y (k + 1)) v; field_simp [hσ.ne']; linarith
      have hx3 : (1 / τ) * ⟪x k - x (k + 1), x (k + 1) - u⟫ =
          (‖x k - u‖ ^ 2 - ‖x (k + 1) - u‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2) / (2 * τ) := by
        have := pdhg_three_point (x k) (x (k + 1)) u; field_simp [hτ.ne']; linarith
      rw [hy3] at hyk
      rw [hx3, real_inner_comm (x (k + 1) - u), ← hadj (x (k + 1) - u) (y (k + 1))] at hxk
      have hK_alg : ⟪K (x (k + 1)), v⟫ - ⟪K u, y (k + 1)⟫ -
          ⟪K (x (k + 1) - u), y (k + 1)⟫ + ⟪K (x k + Δx k), y (k + 1) - v⟫ =
          ⟪K (Δx k), y k - v⟫ - ⟪K (x (k + 1) - x k), y (k + 1) - v⟫ +
            ⟪K (Δx k), y (k + 1) - y k⟫ := by
        have h1 : y (k + 1) - v = (y k - v) + (y (k + 1) - y k) := by abel
        have h2 : x (k + 1) - u = x (k + 1) - u := rfl
        rw [map_add, inner_add_left, map_sub, inner_sub_left]
        rw [show ⟪K (Δx k), y (k + 1) - v⟫ =
            ⟪K (Δx k), y k - v⟫ + ⟪K (Δx k), y (k + 1) - y k⟫ by
              rw [h1, inner_add_right]]
        rw [show ⟪K (x k), y (k + 1) - v⟫ = -⟪K (x k), v - y (k + 1)⟫ by
              rw [← inner_neg_right, neg_sub]]
        rw [show ⟪K (x (k + 1)), v⟫ - ⟪K u, y (k + 1)⟫ -
              (⟪K (x (k + 1)), y (k + 1)⟫ - ⟪K u, y (k + 1)⟫) =
              ⟪K (x (k + 1)), v - y (k + 1)⟫ by rw [inner_sub_right]; ring]
        rw [show ⟪K (x (k + 1) - x k), y (k + 1) - v⟫ =
              -⟪K (x (k + 1)) - K (x k), v - y (k + 1)⟫ by
                rw [map_sub, ← inner_neg_right, neg_sub]]
        rw [inner_sub_left]; ring
      have hK_bd := pdhg_k_amgm K τ σ L hτ hσ hL hK (Δx k) (y (k + 1) - y k)
      rw [map_add, inner_add_left] at hK_alg
      unfold saddleLag
      dsimp only [Φ]
      rw [hdx_succ]
      linarith [hyk, hxk, hK_alg, hK_bd]
    have hsum_le : ∑ k ∈ Finset.range T,
        (saddleLag g fConj K (x (k + 1)) v - saddleLag g fConj K u (y (k + 1))) ≤
        (Φ 0 - Φ T) -
        ∑ k ∈ Finset.range T, (‖Δx (k + 1)‖ ^ 2 / (2 * τ) -
          Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) -
        ∑ k ∈ Finset.range T,
          ((1 - Real.sqrt (τ * σ) * L) * (‖y (k + 1) - y k‖ ^ 2 / (2 * σ))) := by
      have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range T) =>
        hstep k (Finset.mem_range.mp hk)
      have htel : ∑ k ∈ Finset.range T, (Φ k - Φ (k + 1)) = Φ 0 - Φ T := by
        have hs := Finset.sum_range_sub Φ T
        rw [show ∑ k ∈ Finset.range T, (Φ k - Φ (k + 1)) =
            -(∑ k ∈ Finset.range T, (Φ (k + 1) - Φ k)) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring]
        rw [hs]; ring
      have hrhs_split : ∑ k ∈ Finset.range T, ((Φ k - Φ (k + 1)) -
          (‖Δx (k + 1)‖ ^ 2 / (2 * τ) - Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) -
          ((1 - Real.sqrt (τ * σ) * L) * (‖y (k + 1) - y k‖ ^ 2 / (2 * σ)))) =
          (∑ k ∈ Finset.range T, (Φ k - Φ (k + 1))) -
          (∑ k ∈ Finset.range T, (‖Δx (k + 1)‖ ^ 2 / (2 * τ) -
            Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ)))) -
          (∑ k ∈ Finset.range T,
            ((1 - Real.sqrt (τ * σ) * L) * (‖y (k + 1) - y k‖ ^ 2 / (2 * σ)))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [hrhs_split, htel] at h1; exact h1
    have hdx_tel : ‖Δx T‖ ^ 2 / (2 * τ) ≤
        ∑ k ∈ Finset.range T, (‖Δx (k + 1)‖ ^ 2 / (2 * τ) -
          Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) := by
      have hsplit : ∑ k ∈ Finset.range T, (‖Δx (k + 1)‖ ^ 2 / (2 * τ) -
          Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) =
          ‖Δx T‖ ^ 2 / (2 * τ) - Real.sqrt (τ * σ) * L * (‖Δx 0‖ ^ 2 / (2 * τ)) +
          (1 - Real.sqrt (τ * σ) * L) * ∑ k ∈ Finset.range T, (‖Δx k‖ ^ 2 / (2 * τ)) := by
        rw [Finset.sum_sub_distrib]
        have hs := Finset.sum_range_sub (fun k => ‖Δx k‖ ^ 2 / (2 * τ)) T
        have hrel : ∑ k ∈ Finset.range T, ‖Δx (k + 1)‖ ^ 2 / (2 * τ) =
            ‖Δx T‖ ^ 2 / (2 * τ) - ‖Δx 0‖ ^ 2 / (2 * τ) +
            ∑ k ∈ Finset.range T, ‖Δx k‖ ^ 2 / (2 * τ) := by
          rw [Finset.sum_sub_distrib] at hs; linarith [hs]
        have h0 : Δx 0 = 0 := by simp [Δx]
        rw [hrel, ← Finset.mul_sum, h0, norm_zero]; ring
      rw [hsplit]
      have h0 : Δx 0 = 0 := by simp [Δx]
      simp only [h0, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, sub_zero]
      have hnn : 0 ≤ (1 - Real.sqrt (τ * σ) * L) * ∑ k ∈ Finset.range T, (‖Δx k‖ ^ 2 / (2 * τ)) :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ => by positivity)
      linarith
    have hy_nn : 0 ≤ ∑ k ∈ Finset.range T,
        ((1 - Real.sqrt (τ * σ) * L) * (‖y (k + 1) - y k‖ ^ 2 / (2 * σ))) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by linarith) (by positivity)
    have hΦ0 : Φ 0 = ‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ) := by
      simp [Φ, Δx]
    have hcross : -⟪K (Δx T), y T - v⟫ ≤
        ‖Δx T‖ ^ 2 / (2 * τ) + τ * σ * L ^ 2 * (‖y T - v‖ ^ 2 / (2 * σ)) := by
      have := pdhg_k_amgm2 K τ L hτ hL hK (-Δx T) (y T - v)
      rw [map_neg, inner_neg_left, norm_neg] at this
      have heq : τ * L ^ 2 * ‖y T - v‖ ^ 2 / 2 =
          τ * σ * L ^ 2 * (‖y T - v‖ ^ 2 / (2 * σ)) := by
        field_simp [hσ.ne']
      linarith
    have hmain : (∑ k ∈ Finset.range T, (saddleLag g fConj K (x (k + 1)) v -
          saddleLag g fConj K u (y (k + 1)))) ≤
        ‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ) -
          ‖x T - u‖ ^ 2 / (2 * τ) - (1 - τ * σ * L ^ 2) * (‖y T - v‖ ^ 2 / (2 * σ)) := by
      dsimp only [Φ] at hsum_le hΦ0
      linarith [hsum_le, hdx_tel, hy_nn, hΦ0, hcross]
    refine ⟨hmain, ?_⟩
    have hT_p : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hw_nn : ∀ k ∈ Finset.range T, (0 : ℝ) ≤ 1 / (T : ℝ) := fun _ _ => by positivity
    have hw_sum : ∑ _k ∈ Finset.range T, (1 / (T : ℝ)) = 1 := by
      simp [hT_p.ne']
    have hg_jensen : g ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, x (k + 1)) ≤
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, g (x (k + 1)) := by
      rw [Finset.smul_sum, Finset.mul_sum]
      exact hg.map_sum_le hw_nn hw_sum (fun _ _ => Set.mem_univ _)
    have hf_jensen : fConj ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, y (k + 1)) ≤
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, fConj (y (k + 1)) := by
      rw [Finset.smul_sum, Finset.mul_sum]
      exact hf.map_sum_le hw_nn hw_sum (fun _ _ => Set.mem_univ _)
    have hKx_avg : ⟪K ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, x (k + 1)), v⟫ =
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ⟪K (x (k + 1)), v⟫ := by
      rw [map_smul, map_sum, inner_smul_left, sum_inner]; simp
    have hKy_avg : ⟪K u, (1 / (T : ℝ)) • ∑ k ∈ Finset.range T, y (k + 1)⟫ =
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ⟪K u, y (k + 1)⟫ := by
      rw [inner_smul_right, inner_sum]
    have hlag_le : saddleLag g fConj K ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, x (k + 1)) v -
        saddleLag g fConj K u ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, y (k + 1)) ≤
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (saddleLag g fConj K (x (k + 1)) v - saddleLag g fConj K u (y (k + 1))) := by
      unfold saddleLag
      rw [hKx_avg, hKy_avg]
      have : ∑ k ∈ Finset.range T, (g (x (k + 1)) + ⟪K (x (k + 1)), v⟫ - fConj v -
            (g u + ⟪K u, y (k + 1)⟫ - fConj (y (k + 1)))) =
          (∑ k ∈ Finset.range T, g (x (k + 1))) + (∑ k ∈ Finset.range T, ⟪K (x (k + 1)), v⟫) -
          (T : ℝ) * fConj v - (T : ℝ) * g u - (∑ k ∈ Finset.range T, ⟪K u, y (k + 1)⟫) +
          (∑ k ∈ Finset.range T, fConj (y (k + 1))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; ring
      rw [this]
      have hc1 : (1 / (T : ℝ)) * ((T : ℝ) * fConj v) = fConj v := by field_simp [hT_p.ne']
      have hc2 : (1 / (T : ℝ)) * ((T : ℝ) * g u) = g u := by field_simp [hT_p.ne']
      linarith [hg_jensen, hf_jensen, hc1, hc2]
    have hdrop : ∑ k ∈ Finset.range T, (saddleLag g fConj K (x (k + 1)) v -
        saddleLag g fConj K u (y (k + 1))) ≤
        ‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ) := by
      have h1 : 0 ≤ ‖x T - u‖ ^ 2 / (2 * τ) := by positivity
      have h2 : 0 ≤ (1 - τ * σ * L ^ 2) * (‖y T - v‖ ^ 2 / (2 * σ)) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    calc saddleLag g fConj K ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, x (k + 1)) v -
          saddleLag g fConj K u ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, y (k + 1))
        ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (saddleLag g fConj K (x (k + 1)) v - saddleLag g fConj K u (y (k + 1))) := hlag_le
      _ ≤ (1 / (T : ℝ)) * (‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ)) :=
          mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ = (‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ)) / (T : ℝ) := by ring
  · -- (3) Linear convergence under strong convexity `(μ_g, μ_{f*})`
    intro E F _ _ _ _ g fConj K Kstar x y xStar yStar τ σ L μg μf θ T
      hτ hσ hL hμg hμf hθ0 hθ1 hθg hθf hprod hT hadj hK hsaddle hy hx
    have hsqrt_le : Real.sqrt (τ * σ) * L ≤ 1 := by
      have : (Real.sqrt (τ * σ) * L) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_pos hτ hσ).le]; linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (τ * σ)) hL]
    let Δx : ℕ → E := fun k => if k = 0 then 0 else x k - x (k - 1)
    let w : ℕ → ℝ := fun k => (θ⁻¹) ^ k
    have hw_pos : ∀ k : ℕ, 0 < w k := fun k => pow_pos (inv_pos.mpr hθ0) k
    have hw_mul_θ : ∀ k : ℕ, w (k + 1) * θ = w k := fun k => by
      dsimp only [w]; rw [pow_succ, mul_assoc, inv_mul_cancel₀ hθ0.ne', mul_one]
    have hstep_w : ∀ k < T,
        w (k + 1) * ((1 + τ * μg) * (‖x (k + 1) - xStar‖ ^ 2 / (2 * τ)) +
          (1 + σ * μf) * (‖y (k + 1) - yStar‖ ^ 2 / (2 * σ)) +
          ⟪K (Δx (k + 1)), y (k + 1) - yStar⟫ + ‖Δx (k + 1)‖ ^ 2 / (2 * τ)) ≤
        w (k + 1) * (‖x k - xStar‖ ^ 2 / (2 * τ) + ‖y k - yStar‖ ^ 2 / (2 * σ)) +
          w k * ⟪K (Δx k), y k - yStar⟫ +
          w k * (Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) := by
      intro k hk
      have hxk_bar : (if k = 0 then x 0 else x k + θ • (x k - x (k - 1))) = x k + θ • Δx k := by
        by_cases hk0 : k = 0
        · simp [hk0, Δx]
        · simp [hk0, Δx]
      have hdx_succ : Δx (k + 1) = x (k + 1) - x k := by simp [Δx]
      have hyk := hy k hk
      have hxk := hx k hk
      rw [hxk_bar, inner_add_left, inner_smul_left] at hyk
      rw [inner_sub_left, inner_smul_left] at hxk
      simp only [conj_trivial] at hyk hxk
      have hy3 : (1 / σ) * ⟪y k - y (k + 1), y (k + 1) - yStar⟫ =
          (‖y k - yStar‖ ^ 2 - ‖y (k + 1) - yStar‖ ^ 2 - ‖y (k + 1) - y k‖ ^ 2) / (2 * σ) := by
        have := pdhg_three_point (y k) (y (k + 1)) yStar; field_simp [hσ.ne']; linarith
      have hx3 : (1 / τ) * ⟪x k - x (k + 1), x (k + 1) - xStar⟫ =
          (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2) / (2 * τ) := by
        have := pdhg_three_point (x k) (x (k + 1)) xStar; field_simp [hτ.ne']; linarith
      rw [hy3] at hyk
      rw [hx3, real_inner_comm (x (k + 1) - xStar), ← hadj (x (k + 1) - xStar) (y (k + 1))] at hxk
      have hsad : 0 ≤ saddleLag g fConj K (x (k + 1)) yStar -
          saddleLag g fConj K xStar (y (k + 1)) := by
        linarith [hsaddle (x (k + 1)) (y (k + 1))]
      have hK_alg : ⟪K (x (k + 1)), yStar⟫ - ⟪K xStar, y (k + 1)⟫ -
          ⟪K (x (k + 1) - xStar), y (k + 1)⟫ + ⟪K (x k), y (k + 1) - yStar⟫ +
          ⟪K (θ • Δx k), y (k + 1) - yStar⟫ =
          θ * ⟪K (Δx k), y k - yStar⟫ - ⟪K (x (k + 1) - x k), y (k + 1) - yStar⟫ +
            θ * ⟪K (Δx k), y (k + 1) - y k⟫ := by
        have h1 : y (k + 1) - yStar = (y k - yStar) + (y (k + 1) - y k) := by abel
        rw [map_smul, inner_smul_left]; simp only [conj_trivial]
        rw [show ⟪K (Δx k), y (k + 1) - yStar⟫ =
            ⟪K (Δx k), y k - yStar⟫ + ⟪K (Δx k), y (k + 1) - y k⟫ by
              rw [h1, inner_add_right]]
        rw [map_sub, inner_sub_left, inner_sub_right]
        ring
      have hK_bd := pdhg_k_amgm K τ σ L hτ hσ hL hK (Δx k) (y (k + 1) - y k)
      have hsc_x : (μg / 2) * ‖x (k + 1) - xStar‖ ^ 2 =
          τ * μg * (‖x (k + 1) - xStar‖ ^ 2 / (2 * τ)) := by field_simp [hτ.ne']
      have hsc_y : (μf / 2) * ‖y (k + 1) - yStar‖ ^ 2 =
          σ * μf * (‖y (k + 1) - yStar‖ ^ 2 / (2 * σ)) := by field_simp [hσ.ne']
      have hraw : (1 + τ * μg) * (‖x (k + 1) - xStar‖ ^ 2 / (2 * τ)) +
          (1 + σ * μf) * (‖y (k + 1) - yStar‖ ^ 2 / (2 * σ)) +
          ⟪K (Δx (k + 1)), y (k + 1) - yStar⟫ + ‖Δx (k + 1)‖ ^ 2 / (2 * τ) ≤
          ‖x k - xStar‖ ^ 2 / (2 * τ) + ‖y k - yStar‖ ^ 2 / (2 * σ) +
          θ * ⟪K (Δx k), y k - yStar⟫ +
          θ * (Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) := by
        unfold saddleLag at hsad
        rw [hdx_succ]
        have hθL : θ * Real.sqrt (τ * σ) * L ≤ 1 := by
          calc θ * Real.sqrt (τ * σ) * L
              = θ * (Real.sqrt (τ * σ) * L) := by ring
            _ ≤ 1 * 1 := mul_le_mul hθ1.le hsqrt_le (by positivity) zero_le_one
            _ = 1 := one_mul 1
        have hy_drop : 0 ≤ (1 - θ * Real.sqrt (τ * σ) * L) * (‖y (k + 1) - y k‖ ^ 2 / (2 * σ)) :=
          mul_nonneg (sub_nonneg.mpr hθL) (by positivity)
        have hθ_bd : θ * ⟪K (Δx k), y (k + 1) - y k⟫ ≤
            θ * Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ) + ‖y (k + 1) - y k‖ ^ 2 / (2 * σ)) := by
          have := mul_le_mul_of_nonneg_left hK_bd hθ0.le
          linarith
        linarith [hyk, hxk, hsad, hK_alg, hθ_bd, hsc_x, hsc_y, hy_drop]
      have hmul := mul_le_mul_of_nonneg_left hraw (hw_pos (k + 1)).le
      have hc1 : w (k + 1) * (θ * ⟪K (Δx k), y k - yStar⟫) = w k * ⟪K (Δx k), y k - yStar⟫ := by
        rw [← mul_assoc, hw_mul_θ k]
      have hc2 : w (k + 1) * (θ * (Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ)))) =
          w k * (Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) := by
        rw [← mul_assoc, hw_mul_θ k]
      linarith
    have hind : ∀ m : ℕ, 1 ≤ m → m ≤ T →
        w m * ((1 + τ * μg) * (‖x m - xStar‖ ^ 2 / (2 * τ)) +
          (1 + σ * μf) * (‖y m - yStar‖ ^ 2 / (2 * σ)) +
          ⟪K (Δx m), y m - yStar⟫ + ‖Δx m‖ ^ 2 / (2 * τ)) ≤
        w 1 * (‖x 0 - xStar‖ ^ 2 / (2 * τ) + ‖y 0 - yStar‖ ^ 2 / (2 * σ)) := by
      intro m hm1 hmT
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have hs := hstep_w 0 hmT
          have h0 : Δx 0 = 0 := by simp [Δx]
          simpa [h0] using hs
        · have hk1 : 1 ≤ k := by omega
          have ihk := ih hk1 (by omega)
          have hsk := hstep_w k (by omega)
          have hx_up : w (k + 1) ≤ w k * (1 + τ * μg) := by
            calc w (k + 1) = w (k + 1) * 1 := (mul_one _).symm
              _ ≤ w (k + 1) * (θ * (1 + τ * μg)) :=
                  mul_le_mul_of_nonneg_left hθg (hw_pos (k + 1)).le
              _ = w k * (1 + τ * μg) := by rw [← mul_assoc, hw_mul_θ k]
          have hy_up : w (k + 1) ≤ w k * (1 + σ * μf) := by
            calc w (k + 1) = w (k + 1) * 1 := (mul_one _).symm
              _ ≤ w (k + 1) * (θ * (1 + σ * μf)) :=
                  mul_le_mul_of_nonneg_left hθf (hw_pos (k + 1)).le
              _ = w k * (1 + σ * μf) := by rw [← mul_assoc, hw_mul_θ k]
          have hdx_up : w k * (Real.sqrt (τ * σ) * L * (‖Δx k‖ ^ 2 / (2 * τ))) ≤
              w k * (‖Δx k‖ ^ 2 / (2 * τ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (by positivity) hsqrt_le) (hw_pos k).le
          have hxn : 0 ≤ ‖x k - xStar‖ ^ 2 / (2 * τ) := by positivity
          have hyn : 0 ≤ ‖y k - yStar‖ ^ 2 / (2 * σ) := by positivity
          linarith [hsk, ihk, mul_le_mul_of_nonneg_right hx_up hxn,
            mul_le_mul_of_nonneg_right hy_up hyn, hdx_up]
    have hT_ineq := hind T hT (le_refl T)
    have hcross : -⟪K (Δx T), y T - yStar⟫ ≤
        ‖Δx T‖ ^ 2 / (2 * τ) + τ * σ * L ^ 2 * (‖y T - yStar‖ ^ 2 / (2 * σ)) := by
      have := pdhg_k_amgm2 K τ L hτ hL hK (-Δx T) (y T - yStar)
      rw [map_neg, inner_neg_left, norm_neg] at this
      have heq : τ * L ^ 2 * ‖y T - yStar‖ ^ 2 / 2 =
          τ * σ * L ^ 2 * (‖y T - yStar‖ ^ 2 / (2 * σ)) := by
        field_simp [hσ.ne']
      linarith
    have hT_clean : w T * ((1 + τ * μg) * (‖x T - xStar‖ ^ 2 / (2 * τ)) +
        (1 + σ * μf - τ * σ * L ^ 2) * (‖y T - yStar‖ ^ 2 / (2 * σ))) ≤
        w 1 * (‖x 0 - xStar‖ ^ 2 / (2 * τ) + ‖y 0 - yStar‖ ^ 2 / (2 * σ)) := by
      have := mul_le_mul_of_nonneg_left hcross (hw_pos T).le
      linarith
    have hscale := mul_le_mul_of_nonneg_left hT_clean (pow_nonneg hθ0.le T)
    have hlhs : θ ^ T * w T = 1 := by
      dsimp only [w]; rw [← mul_pow, mul_inv_cancel₀ hθ0.ne', one_pow]
    have hrhs : θ ^ T * w 1 = θ ^ (T - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      dsimp only [w]; rw [pow_succ, pow_one, mul_assoc, mul_inv_cancel₀ hθ0.ne', mul_one]
      simp
    rw [← mul_assoc, hlhs, one_mul, ← mul_assoc, hrhs] at hscale
    exact hscale

/-! ### Part 4: Exact Monge–Kantorovich Assignment Integrality & Hungarian Duality (`O56 × M53`) -/

/-- Linear assignment cost `⟨C, P⟩_F = ∑_{i,j} C_{ij} P_{ij}`. -/
def assignCost {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C i j * P i j

/-- **Theorem 4 (`O56` / `O-20` — Cross-Pillar `O56 × M53`): Monge–Kantorovich Assignment Duality,
Exact Complementary Slackness `iff`, Birkhoff Zero-Integrality-Gap Attainment, and Hungarian /
Egerváry Dual-Potential Update Invariant** (reusing `M53.IsDoublyStoch`, `M53.permMat`, and
`M53.birkhoff_von_neumann`). -/
theorem monge_kantorovich_assignment_and_birkhoff :
    -- (1) Exact weak duality & complementary-slackness optimality iff on the Birkhoff polytope
    (∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
      M53.IsDoublyStoch P → (∀ i j : Fin n, u i + v j ≤ C i j) →
      (∑ i : Fin n, u i) + (∑ j : Fin n, v j) ≤ assignCost C P ∧
      (assignCost C P = (∑ i : Fin n, u i) + (∑ j : Fin n, v j) ↔
        ∀ i j : Fin n, 0 < P i j → C i j = u i + v j)) ∧
    -- (2) Kantorovich-to-Monge exact integrality (reusing M53.birkhoff_von_neumann!)
    (∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n → M53.IsDoublyStoch P →
      ∃ σ : Equiv.Perm (Fin n), assignCost C (M53.permMat σ) ≤ assignCost C P) ∧
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n →
      ∃ σStar : Equiv.Perm (Fin n),
        ∀ P : Matrix (Fin n) (Fin n) ℝ, M53.IsDoublyStoch P →
          assignCost C (M53.permMat σStar) ≤ assignCost C P) ∧
    -- (3) Hungarian / Egerváry dual-potential update invariant
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
      (S T : Finset (Fin n)) (δ : ℝ),
      (∀ i j : Fin n, u i + v j ≤ C i j) →
      (∀ i ∈ S, ∀ j : Fin n, u i + v j = C i j → j ∈ T) →
      0 < δ →
      (∀ i ∈ S, ∀ j ∉ T, δ ≤ C i j - u i - v j) →
      let u' : Fin n → ℝ := fun i => if i ∈ S then u i + δ else u i
      let v' : Fin n → ℝ := fun j => if j ∈ T then v j - δ else v j
      (∀ i j : Fin n, u' i + v' j ≤ C i j) ∧
      (∀ i j : Fin n, (i ∈ S ↔ j ∈ T) → (u' i + v' j = C i j ↔ u i + v j = C i j)) ∧
      ((∑ i : Fin n, u' i) + (∑ j : Fin n, v' j)) -
        ((∑ i : Fin n, u i) + (∑ j : Fin n, v j)) =
        δ * ((S.card : ℝ) - (T.card : ℝ)) ∧
      (T.card < S.card →
        (∑ i : Fin n, u i) + (∑ j : Fin n, v j) <
          (∑ i : Fin n, u' i) + (∑ j : Fin n, v' j))) := by
  have hweak : ∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
      M53.IsDoublyStoch P → (∀ i j : Fin n, u i + v j ≤ C i j) →
      assignCost C P - ((∑ i : Fin n, u i) + (∑ j : Fin n, v j)) =
        ∑ i : Fin n, ∑ j : Fin n, (C i j - (u i + v j)) * P i j := by
    intro n C P u v hP _
    have hu : ∑ i : Fin n, u i = ∑ i : Fin n, ∑ j : Fin n, u i * P i j :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hP.2.1 i, mul_one]
    have hv : ∑ j : Fin n, v j = ∑ i : Fin n, ∑ j : Fin n, v j * P i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hP.2.2 j, mul_one]
    unfold assignCost
    rw [hu, hv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdom : ∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n → M53.IsDoublyStoch P →
      ∃ σ : Equiv.Perm (Fin n), assignCost C (M53.permMat σ) ≤ assignCost C P := by
    intro n C P hn hP
    obtain ⟨ws, _, hwpos, hwsum, hPeq⟩ := M53.birkhoff_von_neumann hn hP
    have hcost_lin : ∀ (ls : List (ℝ × Equiv.Perm (Fin n))),
        assignCost C ((ls.map fun p => p.1 • M53.permMat p.2).sum) =
          (ls.map fun p => p.1 * assignCost C (M53.permMat p.2)).sum := by
      intro ls
      induction ls with
      | nil => simp [assignCost]
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
            assignCost C (A + B) = assignCost C A + assignCost C B := fun A B => by
          unfold assignCost
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        have hsmul : ∀ (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
            assignCost C (a • A) = a * assignCost C A := fun a A => by
          unfold assignCost
          simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hadd, hsmul, ih]
    have hmin_exists : ∀ (ls : List (ℝ × Equiv.Perm (Fin n))), ls ≠ [] →
        (∀ p ∈ ls, 0 < p.1) →
        ∃ σ : Equiv.Perm (Fin n),
          (ls.map Prod.fst).sum * assignCost C (M53.permMat σ) ≤
            (ls.map fun p => p.1 * assignCost C (M53.permMat p.2)).sum := by
      intro ls
      induction ls with
      | nil => intro h; exact absurd rfl h
      | cons p ps ih =>
        intro _ hp
        cases ps with
        | nil => exact ⟨p.2, by simp⟩
        | cons q qs =>
          obtain ⟨σ, hσ⟩ := ih (List.cons_ne_nil q qs) (fun r hr => hp r (List.mem_cons_of_mem p hr))
          have hp_nn : 0 ≤ p.1 := (hp p (by simp)).le
          have hq_nn : 0 ≤ ((q :: qs).map Prod.fst).sum :=
            List.sum_nonneg fun x hx => by
              rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
              exact (hp r (List.mem_cons_of_mem p hr)).le
          rcases le_total (assignCost C (M53.permMat p.2)) (assignCost C (M53.permMat σ)) with hle | hle
          · refine ⟨p.2, ?_⟩
            simp only [List.map_cons, List.sum_cons] at hσ hq_nn ⊢
            have h1 := mul_le_mul_of_nonneg_left hle hq_nn
            linarith [h1, hσ]
          · refine ⟨σ, ?_⟩
            simp only [List.map_cons, List.sum_cons] at hσ hq_nn ⊢
            have h1 := mul_le_mul_of_nonneg_left hle hp_nn
            linarith [h1, hσ]
    have hne : ws ≠ [] := by
      intro h; rw [h] at hwsum; norm_num at hwsum
    obtain ⟨σ, hσ⟩ := hmin_exists ws hne hwpos
    refine ⟨σ, ?_⟩
    rw [hPeq, hcost_lin]
    rwa [hwsum, one_mul] at hσ
  refine ⟨?_, hdom, ?_, ?_⟩
  · -- (1) Weak duality & complementary slackness iff
    intro n C P u v hP hfeas
    have hdiff := hweak C P u v hP hfeas
    have hnn : ∀ i j : Fin n, 0 ≤ (C i j - (u i + v j)) * P i j :=
      fun i j => mul_nonneg (sub_nonneg.mpr (hfeas i j)) (hP.1 i j)
    refine ⟨by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn i j], ?_⟩
    constructor
    · intro heq i j hPij
      have h0 : ∑ i' : Fin n, ∑ j' : Fin n, (C i' j' - (u i' + v j')) * P i' j' = 0 := by
        linarith
      have hrow : ∑ j' : Fin n, (C i j' - (u i + v j')) * P i j' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
          Finset.sum_nonneg fun j' _ => hnn i' j').mp h0 i (Finset.mem_univ i)
      have hterm : (C i j - (u i + v j)) * P i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hnn i j').mp hrow j (Finset.mem_univ j)
      have := (mul_eq_zero.mp hterm).resolve_right hPij.ne'
      linarith
    · intro hcs
      have h0 : ∑ i : Fin n, ∑ j : Fin n, (C i j - (u i + v j)) * P i j = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rcases (hP.1 i j).eq_or_lt with h0 | hp
          · simp [← h0]
          · simp [hcs i j hp]
      linarith
  · -- (2b) Global minimum attained at a permutation matrix
    intro n C hn
    obtain ⟨σStar, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun σ => assignCost C (M53.permMat σ)) Finset.univ_nonempty
    refine ⟨σStar, fun P hP => ?_⟩
    obtain ⟨σ, hσ⟩ := hdom C P hn hP
    exact le_trans (hmin σ (Finset.mem_univ σ)) hσ
  · -- (3) Hungarian / Egerváry dual-potential update invariant
    intro n C u v S T δ hfeas htight hδ hgap u' v'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      dsimp only [u', v']
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
      · simp only [hi, hj, ↓reduceIte]; linarith [hfeas i j]
      · simp only [hi, hj, ↓reduceIte]; linarith [hgap i hi j hj]
      · simp only [hi, hj, ↓reduceIte]; linarith [hfeas i j]
      · simp only [hi, hj, ↓reduceIte]; exact hfeas i j
    · intro i j hiff
      dsimp only [u', v']
      by_cases hi : i ∈ S
      · have hj : j ∈ T := hiff.mp hi
        simp only [hi, hj, ↓reduceIte]
        constructor <;> intro h <;> linarith
      · have hj : j ∉ T := fun h => hi (hiff.mpr h)
        simp only [hi, hj, ↓reduceIte]
    · have hsum_u : ∑ i : Fin n, u' i = ∑ i : Fin n, u i + δ * (S.card : ℝ) := by
        dsimp only [u']
        rw [show (fun i => if i ∈ S then u i + δ else u i) =
            fun i => u i + if i ∈ S then δ else 0 by ext i; by_cases h : i ∈ S <;> simp [h]]
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      have hsum_v : ∑ j : Fin n, v' j = ∑ j : Fin n, v j - δ * (T.card : ℝ) := by
        dsimp only [v']
        rw [show (fun j => if j ∈ T then v j - δ else v j) =
            fun j => v j - if j ∈ T then δ else 0 by ext j; by_cases h : j ∈ T <;> simp [h]]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      linarith
    · intro hlt
      have hsum_u : ∑ i : Fin n, u' i = ∑ i : Fin n, u i + δ * (S.card : ℝ) := by
        dsimp only [u']
        rw [show (fun i => if i ∈ S then u i + δ else u i) =
            fun i => u i + if i ∈ S then δ else 0 by ext i; by_cases h : i ∈ S <;> simp [h]]
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      have hsum_v : ∑ j : Fin n, v' j = ∑ j : Fin n, v j - δ * (T.card : ℝ) := by
        dsimp only [v']
        rw [show (fun j => if j ∈ T then v j - δ else v j) =
            fun j => v j - if j ∈ T then δ else 0 by ext j; by_cases h : j ∈ T <;> simp [h]]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      have hcard : (T.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hlt
      nlinarith

/-! ### Part 5: Concrete Numerical Witnesses -/

/-- **Theorem 5 (`O56` / `O-20`): Concrete Numerical Witnesses**. -/
theorem selfconc_bregman_pdhg_assign_o56_witness :
    -- (1) 2D box [-1, 1]² log-barrier analytic center at (0, 0): H = 2 I₂, SPD, grad = 0, strict min
    (let A : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
     let b : Fin 4 → ℝ := ![1, 1, 1, 1]
     polyBarrier A b ![0, 0] = 0 ∧
     polyBarrierGrad A b ![0, 0] = 0 ∧
     polyBarrierHess A b ![0, 0] = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
     IsSPD (polyBarrierHess A b ![0, 0]) ∧
     polyBarrier A b ![0, 0] < polyBarrier A b ![1 / 2, 0]) ∧
    -- (2) d = 8, T = 100 EG strictly beats L₂-OGD: √(200 log 8) < √1600 = 40
    (Real.sqrt (2 * (100 : ℝ) * Real.log 8) < Real.sqrt (2 * (8 : ℝ) * 100)) ∧
    -- (3) 1D bilinear PDHG K = 1, L = 1: τ = σ = 1/2 coercive vs τ = σ = 2 indefinite
    ((∀ x y : ℝ, (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) ≤ pdhgMetric (1 / 2) (1 / 2) LinearMap.id x y) ∧
     pdhgMetric 2 2 LinearMap.id (1 : ℝ) (1 : ℝ) = -1 / 2) ∧
    -- (4) 3×3 assignment exact dual certificate & permutation attainment (cost = 5)
    (let C : Matrix (Fin 3) (Fin 3) ℝ := ![![4, 1, 3], ![2, 0, 5], ![3, 2, 2]]
     let u : Fin 3 → ℝ := ![1, 0, 1]
     let v : Fin 3 → ℝ := ![2, 0, 1]
     let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     (∀ i j : Fin 3, u i + v j ≤ C i j) ∧
     (∑ i : Fin 3, u i) + (∑ j : Fin 3, v j) = 5 ∧
     assignCost C (M53.permMat σ) = 5 ∧
     ∀ P : Matrix (Fin 3) (Fin 3) ℝ, M53.IsDoublyStoch P →
       assignCost C (M53.permMat σ) ≤ assignCost C P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) 2D box log-barrier
    dsimp only
    let A : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
    let b : Fin 4 → ℝ := ![1, 1, 1, 1]
    have hx : ∀ i : Fin 4, A i ⬝ᵥ ![0, 0] < b i := by
      intro i; fin_cases i <;> simp [A, b, dotProduct, Fin.sum_univ_two]
    have hgrad : polyBarrierGrad A b ![0, 0] = 0 := by
      ext j; fin_cases j <;>
        simp [polyBarrierGrad, A, b, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    have hhess : polyBarrierHess A b ![0, 0] = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext j k; fin_cases j <;> fin_cases k <;>
        simp [polyBarrierHess, A, b, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
    have hrank : ∀ v : Fin 2 → ℝ, v ≠ 0 → ∃ i : Fin 4, A i ⬝ᵥ v ≠ 0 := by
      intro v hv
      by_cases h0 : v 0 ≠ 0
      · exact ⟨0, by simpa [A, dotProduct, Fin.sum_univ_two] using h0⟩
      · push_neg at h0
        have h1 : v 1 ≠ 0 := fun h1 => hv (by ext j; fin_cases j <;> simp [h0, h1])
        exact ⟨2, by simpa [A, dotProduct, Fin.sum_univ_two] using h1⟩
    have hy : ∀ i : Fin 4, A i ⬝ᵥ ![1 / 2, 0] < b i := by
      intro i; fin_cases i <;> simp [A, b, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hne : (![1 / 2, 0] : Fin 2 → ℝ) ≠ ![0, 0] := by
      intro h; have := congrFun h 0; norm_num at this
    have hT1 := (multidim_self_concordant_newton_and_barrier).2.2.2 A b ![0, 0] hx
    refine ⟨by simp [polyBarrier, A, b, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two],
      hgrad, hhess, hT1.2.1 hrank, hT1.2.2 hrank hgrad ![1 / 2, 0] hy hne⟩
  · -- (2) d = 8, T = 100 EG vs OGD
    have hlog8 : Real.log (8 : ℝ) < 8 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · -- (3) 1D PDHG K = 1
    refine ⟨fun x y => ?_, ?_⟩
    · have h := (chambolle_pock_pdhg_and_saddle_gap.{0, 0, 0, 0, 0, 0, 0, 0}).1 (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (fun u => by simp) x y
      have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      rw [hsq] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      linarith
    · unfold pdhgMetric; simp; norm_num
  · -- (4) 3×3 assignment witness
    dsimp only
    let C : Matrix (Fin 3) (Fin 3) ℝ := ![![4, 1, 3], ![2, 0, 5], ![3, 2, 2]]
    let u : Fin 3 → ℝ := ![1, 0, 1]
    let v : Fin 3 → ℝ := ![2, 0, 1]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hfeas : ∀ i j : Fin 3, u i + v j ≤ C i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [C, u, v] <;> norm_num
    have hsum : (∑ i : Fin 3, u i) + (∑ j : Fin 3, v j) = 5 := by
      simp [u, v, Fin.sum_univ_three]; norm_num
    have hcost : assignCost C (M53.permMat σ) = 5 := by
      simp [assignCost, C, M53.permMat, σ, Fin.sum_univ_three,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]; norm_num
    refine ⟨hfeas, hsum, hcost, fun P hP => ?_⟩
    have hw := ((monge_kantorovich_assignment_and_birkhoff).1 C P u v hP hfeas).1
    linarith

end

end TheoryLab.NNSubRiemannian.O56
