import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion
import TheoryLab.NNSubRiemannian.C05HolonomyShift
import TheoryLab.NNSubRiemannian.E02MiniBatchBCH
import TheoryLab.Support.PermutationVariance

/-!
# A35 (P0 Flagship #1, Stage 1): Training-Order Variance from Vertical Holonomy

Formalizes Stage 1 of Flagship Conjecture **A35** from `topics/01_nn_subriemannian/CONJECTURES.md`
(motivated by Section 2.1 & Conjecture 1 of `reviews/2026-12-28_system_audit.md`):

Reusing `C04`, `C05`, `E02`, and the pure-math helper `TheoryLab.Support.PermutationVariance`,
this module exports individually named, reusable theorems (zero mega-conjunctions):

1. `eulerEpoch_sub_reverse_tendsto`:
   For any finite list `Ys` of vector fields differentiable at `θ₀`,
   `η⁻² • (eulerEpoch Ys η θ₀ - eulerEpoch Ys.reverse η θ₀) → pairBrackets Ys θ₀`.
2. `pairBrackets_ofFn_eq_sum_pairs`:
   `pairBrackets (List.ofFn Ys) θ₀ = ∑_{a < c} [Ys a, Ys c](θ₀)`.
3. `nearestPoint_fderiv_eq_vertProj`:
   At a `C²` submersion point `θ₀`, any differentiable local Euclidean nearest-point projection
   `Π` onto the output fiber `𝓕₀ = {x | Φ x = Φ θ₀}` satisfies `DΠ(θ₀) = P_{V_{θ₀}}`.
4. `lossGradField_vertProj_lieBracket`:
   For smooth losses `ℓ₁, ℓ₂ : F → ℝ` (`C²` at `Φ θ₀`) with `F_i(θ) = -∇(ℓ_i ∘ Φ)(θ)` and
   `u_i = -∇ℓ_i(Φ θ₀)`, the horizontal correction from differentiating `∇ℓ_i(Φ θ)` is killed by
   `P_{V_{θ₀}}`, yielding `P_{V_{θ₀}}[F₁, F₂](θ₀) = -2 • S_{θ₀}⁻(u₁, u₂)`.
5. `projected_epoch_reversal_holonomy_limit`:
   For `q(θ) = K_θ^{(2)}(a, b)` and antisymmetric `b_{ij} = -4 ⟪S⁺(a, b), S⁻(u_i, u_j)⟫`,
   `η⁻² * (q(Π θ_π(η)) - q(Π θ_{π^R}(η))) → orderedPairSum b π`.
6. `projected_epoch_order_variance_limit`:
   Setting `η = h / N` (`1 ≤ N`) and averaging over uniform `π ∈ S_N`,
   `h⁻⁴ * 𝔼_π[(q(Π θ_π(h/N)) - q(Π θ_{π^R}(h/N)))²] → (1/(3 N⁴)) (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)`.
7. `tanh_unprojected_vs_projected_opposite_sign_witness`:
   Concrete nonlinear network `Φ(a, u, v) = (a tanh u, a tanh(u + v))` at
   `θ₀ = (1, 0, (1/2) log 3)` (`tanh v₀ = 1/2`), squared-loss targets `(1, 3/2)`, observable
   `q = K_{00}` (1-indexed `K_{11}`): proves `Dq[X₀, X₁] = 0` vs `Dq[P_V[X₀, X₁]] = 9/13`, and
   `Dq[F₁, F₂] = -3/4 < 0` vs `Dq[P_V[F₁, F₂]] = +9/13 > 0` (**strict opposite signs**!),
   matching `holonomyCoeff = 9/13`.

Stage 2 (uniform finite-epoch remainder bound `≤ C h⁵ / N`) will deepen this same file.
-/

open scoped BigOperators
open TheoryLab.Support

namespace TheoryLab.NNSubRiemannian.A35

/-! ### Part 1: Epoch-Reversal 2nd-Order Difference & Ordered Pair-Bracket Sum -/

private lemma sumFields_append' {E : Type*} [AddCommMonoid E]
    (A B : List (E → E)) :
    sumFields (A ++ B) = fun x => sumFields A x + sumFields B x := by
  induction A with
  | nil => funext x; simp [sumFields]
  | cons Y rest ih =>
      funext x
      simp only [List.cons_append, sumFields, ih, add_assoc]

private lemma sumFields_reverse' {E : Type*} [AddCommMonoid E]
    (Ys : List (E → E)) :
    sumFields Ys.reverse = sumFields Ys := by
  induction Ys with
  | nil => rfl
  | cons Y rest ih =>
      rw [List.reverse_cons, sumFields_append', ih]
      funext x
      simp only [sumFields, add_zero, add_comm]

private lemma diagSecond_append' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : List (E → E)) (θ : E) :
    diagSecond (A ++ B) θ = diagSecond A θ + diagSecond B θ := by
  induction A with
  | nil => simp [diagSecond]
  | cons Y rest ih =>
      simp only [List.cons_append, diagSecond, ih, add_assoc]

private lemma diagSecond_reverse' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) (θ : E) :
    diagSecond Ys.reverse θ = diagSecond Ys θ := by
  induction Ys with
  | nil => rfl
  | cons Y rest ih =>
      rw [List.reverse_cons, diagSecond_append', ih]
      simp [diagSecond, add_comm]

/-- For two curves sharing the same base point and first derivative, their difference has
quadratic limit `(1/2) • (w₁ - w₂)`. -/
private lemma hasTaylor2At_sub_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ₁ γ₂ : ℝ → E} {θ v w₁ w₂ : E}
    (h₁ : HasTaylor2At γ₁ θ v w₁) (h₂ : HasTaylor2At γ₂ θ v w₂) :
    Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (γ₁ t - γ₂ t))
      (nhdsWithin 0 {0}ᶜ) (nhds ((2⁻¹ : ℝ) • (w₁ - w₂))) := by
  have hsub := h₁.2.2.sub h₂.2.2
  rw [← smul_sub] at hsub
  refine hsub.congr fun t => ?_
  rw [← smul_sub]
  congr 1
  abel

/-- **Theorem 1**: Reversing a discrete Euler epoch cancels both the 1st-order sum and the 2nd-order
diagonal IGR drift, isolating the exact ordered Lie-bracket sum `pairBrackets Ys θ₀`. -/
theorem eulerEpoch_sub_reverse_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ₀ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ₀) :
    Filter.Tendsto
      (fun η : ℝ => (η ^ 2)⁻¹ • (eulerEpoch Ys η θ₀ - eulerEpoch Ys.reverse η θ₀))
      (nhdsWithin 0 {0}ᶜ) (nhds (pairBrackets Ys θ₀)) := by
  have hrev_diff : ∀ Y ∈ Ys.reverse, DifferentiableAt ℝ Y θ₀ :=
    fun Y hY => hYs Y (List.mem_reverse.mp hY)
  have h1 := eulerEpoch_hasTaylor2At Ys hYs
  have h2 := eulerEpoch_hasTaylor2At Ys.reverse hrev_diff
  rw [sumFields_reverse'] at h2
  have hlim := hasTaylor2At_sub_tendsto h1 h2
  have heq : (2 : ℝ) • eulerCross Ys θ₀ - (2 : ℝ) • eulerCross Ys.reverse θ₀ =
      (2 : ℝ) • pairBrackets Ys θ₀ := by
    have hd1 := eulerDrift_eq_pairBrackets_sub_diagSecond Ys hYs
    have hd2 := eulerDrift_eq_pairBrackets_sub_diagSecond Ys.reverse hrev_diff
    unfold eulerDrift at hd1 hd2
    rw [sumFields_reverse', diagSecond_reverse'] at hd2
    rw [pairBrackets_reverse Ys hYs] at hd2
    have hdiff : ((2 : ℝ) • eulerCross Ys θ₀ - fderiv ℝ (sumFields Ys) θ₀ (sumFields Ys θ₀)) -
        ((2 : ℝ) • eulerCross Ys.reverse θ₀ - fderiv ℝ (sumFields Ys) θ₀ (sumFields Ys θ₀)) =
        (pairBrackets Ys θ₀ - diagSecond Ys θ₀) - (-pairBrackets Ys θ₀ - diagSecond Ys θ₀) := by
      rw [hd1, hd2]
    have hsimp : (2 : ℝ) • eulerCross Ys θ₀ - (2 : ℝ) • eulerCross Ys.reverse θ₀ =
        ((2 : ℝ) • eulerCross Ys θ₀ - fderiv ℝ (sumFields Ys) θ₀ (sumFields Ys θ₀)) -
        ((2 : ℝ) • eulerCross Ys.reverse θ₀ - fderiv ℝ (sumFields Ys) θ₀ (sumFields Ys θ₀)) := by
      abel
    rw [hsimp, hdiff]
    module
  rw [heq, smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul] at hlim
  exact hlim

private lemma sumFields_ofFn_eq_sum {E : Type*} [AddCommMonoid E] :
    ∀ {N : ℕ} (Ys : Fin N → E → E) (x : E),
      sumFields (List.ofFn Ys) x = ∑ i : Fin N, Ys i x
  | 0, _, _ => by simp [sumFields]
  | _ + 1, Ys, x => by
      simp [List.ofFn_succ, sumFields, Fin.sum_univ_succ, sumFields_ofFn_eq_sum]

private lemma lieBracket_sum_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {X : E → E} {Ys : Fin N → E → E} {θ : E}
    (hYs : ∀ i : Fin N, DifferentiableAt ℝ (Ys i) θ) :
    lieBracket X (fun x => ∑ i : Fin N, Ys i x) θ = ∑ i : Fin N, lieBracket X (Ys i) θ := by
  induction N with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      simp [lieBracket]
  | succ n ih =>
      have hfun : (fun x => ∑ i : Fin (n + 1), Ys i x) =
          fun x => Ys 0 x + ∑ i : Fin n, Ys i.succ x := by
        funext x; exact Fin.sum_univ_succ (fun i => Ys i x)
      rw [hfun]
      have hsum_diff : DifferentiableAt ℝ (fun x => ∑ i : Fin n, Ys i.succ x) θ := by
        have h : DifferentiableAt ℝ (sumFields (List.ofFn (fun i : Fin n => Ys i.succ))) θ :=
          differentiableAt_sumFields (by
            intro Z hZ
            rcases List.mem_ofFn.mp hZ with ⟨i, rfl⟩
            exact hYs i.succ)
        rwa [show sumFields (List.ofFn (fun i : Fin n => Ys i.succ)) =
            fun x => ∑ i : Fin n, Ys i.succ x from funext (sumFields_ofFn_eq_sum _)] at h
      rw [lieBracket_add_right (hYs 0) hsum_diff, ih (fun i => hYs i.succ), Fin.sum_univ_succ]

/-- **Theorem 2**: Express `pairBrackets (List.ofFn Ys) θ₀` as the ordered pair sum
`∑_{a < c} [Ys a, Ys c](θ₀)`. -/
theorem pairBrackets_ofFn_eq_sum_pairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {N : ℕ} (Ys : Fin N → E → E) {θ₀ : E},
      (∀ i : Fin N, DifferentiableAt ℝ (Ys i) θ₀) →
      pairBrackets (List.ofFn Ys) θ₀ =
        ∑ a : Fin N, ∑ c : Fin N, if a < c then lieBracket (Ys a) (Ys c) θ₀ else 0
  | 0, _, _, _ => by simp [pairBrackets]
  | n + 1, Ys, θ₀, hYs => by
      rw [List.ofFn_succ, pairBrackets,
        pairBrackets_ofFn_eq_sum_pairs (fun i : Fin n => Ys i.succ) (fun i => hYs i.succ)]
      have hsf : sumFields (List.ofFn (fun i : Fin n => Ys i.succ)) =
          fun x => ∑ i : Fin n, Ys i.succ x := funext (sumFields_ofFn_eq_sum _)
      rw [hsf, lieBracket_sum_right (fun i => hYs i.succ)]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ c : Fin (n + 1), if (0 : Fin (n + 1)) < c then lieBracket (Ys 0) (Ys c) θ₀ else 0) =
          ∑ i : Fin n, lieBracket (Ys 0) (Ys i.succ) θ₀ := by
        rw [Fin.sum_univ_succ]
        simp [Fin.succ_pos]
      have hrest : (∑ a : Fin n, ∑ c : Fin (n + 1),
          if a.succ < c then lieBracket (Ys a.succ) (Ys c) θ₀ else 0) =
          ∑ a : Fin n, ∑ c : Fin n,
            if a < c then lieBracket (Ys a.succ) (Ys c.succ) θ₀ else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fin.sum_univ_succ]
        simp [Fin.not_lt_zero, Fin.succ_lt_succ_iff]
      rw [h0, hrest, add_comm]

/-! ### Part 2: Derivative of Local Euclidean Nearest-Point Fiber Projection -/

/-- **Theorem 3**: At a regular `C²` submersion point `θ₀` into a finite-dimensional output space,
any differentiable local Euclidean nearest-point projection `Π` onto the output fiber
`𝓕₀ = {x | Φ x = Φ θ₀}` has Fréchet derivative equal to the orthogonal vertical projection
`P_{V_{θ₀}}`. -/
theorem nearestPoint_fderiv_eq_vertProj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {P : E → E} {θ₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_diff : DifferentiableAt ℝ P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖) :
    fderiv ℝ P θ₀ = (vertSpace Φ θ₀).starProjection := by
  ext u
  set p : E := fderiv ℝ P θ₀ u
  -- Step A: p ∈ V_{θ₀} since Φ(Π(θ₀ + t u)) ≡ Φ θ₀ near t = 0
  have hline : HasDerivAt (fun t : ℝ => θ₀ + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ₀
  have hline_tend : Filter.Tendsto (fun t : ℝ => θ₀ + t • u) (nhds 0) (nhds θ₀) := by
    simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto
  have hP_line : HasDerivAt (fun t : ℝ => P (θ₀ + t • u)) p 0 := by
    have hp : HasFDerivAt P (fderiv ℝ P θ₀) (θ₀ + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hP_diff.hasFDerivAt
    exact hp.comp_hasDerivAt 0 hline
  have hΦ_line : HasDerivAt (fun t : ℝ => Φ (P (θ₀ + t • u))) (fderiv ℝ Φ θ₀ p) 0 := by
    have hΦp : HasFDerivAt Φ (fderiv ℝ Φ θ₀) (P (θ₀ + (0 : ℝ) • u)) := by
      simpa only [zero_smul, add_zero, hP0] using (hΦ.differentiableAt (by norm_num)).hasFDerivAt
    exact hΦp.comp_hasDerivAt 0 hP_line
  have hconst : HasDerivAt (fun t : ℝ => Φ (P (θ₀ + t • u))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (Φ θ₀)).congr_of_eventuallyEq (hline_tend.eventually hP_mem)
  have hp_mem : p ∈ vertSpace Φ θ₀ := hΦ_line.unique hconst
  -- Step B: u - p ∈ (V_{θ₀})ᗮ via nearest-point inequality along fiber curves
  have hup_orth : u - p ∈ (vertSpace Φ θ₀)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hquad : ∀ s : ℝ, ‖u - p‖ ^ 2 ≤ ‖u - (p + s • v)‖ ^ 2 := by
      intro s
      have hw_mem : p + s • v ∈ vertSpace Φ θ₀ :=
        (vertSpace Φ θ₀).add_mem hp_mem ((vertSpace Φ θ₀).smul_mem s hv)
      rcases exists_fiber_curve_of_surjective_fderiv hΦ hsurj hw_mem with ⟨γ, hγ0, hγd, hγfib⟩
      rcases hP_min with ⟨δ, hδ, hmin⟩
      have hγ_tend : Filter.Tendsto γ (nhds 0) (nhds θ₀) := by
        simpa only [hγ0] using hγd.continuousAt.tendsto
      have hev_ineq : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
          ‖t⁻¹ • ((θ₀ + t • u) - P (θ₀ + t • u))‖ ^ 2 ≤
          ‖t⁻¹ • ((θ₀ + t • u) - γ t)‖ ^ 2 := by
        have hev_x : ∀ᶠ t in nhds (0 : ℝ), θ₀ + t • u ∈ Metric.ball θ₀ δ :=
          hline_tend.eventually (Metric.ball_mem_nhds θ₀ hδ)
        have hev_y : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ Metric.ball θ₀ δ :=
          hγ_tend.eventually (Metric.ball_mem_nhds θ₀ hδ)
        filter_upwards [hev_x.filter_mono nhdsWithin_le_nhds,
          hev_y.filter_mono nhdsWithin_le_nhds,
          hγfib.filter_mono nhdsWithin_le_nhds] with t hxt hyt hft
        have hle := hmin _ hxt _ hyt hft
        have hmul := mul_le_mul_of_nonneg_left hle (norm_nonneg (t⁻¹ : ℝ))
        rw [← norm_smul, ← norm_smul] at hmul
        exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
      have ht_lhs : Filter.Tendsto
          (fun t : ℝ => ‖t⁻¹ • ((θ₀ + t • u) - P (θ₀ + t • u))‖ ^ 2)
          (nhdsWithin 0 {0}ᶜ) (nhds (‖u - p‖ ^ 2)) := by
        have hslope_P : Filter.Tendsto (fun t : ℝ => t⁻¹ • (P (θ₀ + t • u) - θ₀))
            (nhdsWithin 0 {0}ᶜ) (nhds p) := by
          have := hasDerivAt_iff_tendsto_slope.mp hP_line
          refine this.congr fun t => ?_
          simp [slope_def_module, hP0]
        have hlim : Filter.Tendsto (fun t : ℝ => u - t⁻¹ • (P (θ₀ + t • u) - θ₀))
            (nhdsWithin 0 {0}ᶜ) (nhds (u - p)) :=
          tendsto_const_nhds.sub hslope_P
        refine (hlim.norm.pow 2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht0
        congr 2
        have : (θ₀ + t • u) - P (θ₀ + t • u) = t • u - (P (θ₀ + t • u) - θ₀) := by abel
        rw [this, smul_sub t⁻¹ (t • u), smul_smul, inv_mul_cancel₀ ht0, one_smul]
      have ht_rhs : Filter.Tendsto
          (fun t : ℝ => ‖t⁻¹ • ((θ₀ + t • u) - γ t)‖ ^ 2)
          (nhdsWithin 0 {0}ᶜ) (nhds (‖u - (p + s • v)‖ ^ 2)) := by
        have hslope_γ : Filter.Tendsto (fun t : ℝ => t⁻¹ • (γ t - θ₀))
            (nhdsWithin 0 {0}ᶜ) (nhds (p + s • v)) := by
          have := hasDerivAt_iff_tendsto_slope.mp hγd
          refine this.congr fun t => ?_
          simp [slope_def_module, hγ0]
        have hlim : Filter.Tendsto (fun t : ℝ => u - t⁻¹ • (γ t - θ₀))
            (nhdsWithin 0 {0}ᶜ) (nhds (u - (p + s • v))) :=
          tendsto_const_nhds.sub hslope_γ
        refine (hlim.norm.pow 2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht0
        congr 2
        have : (θ₀ + t • u) - γ t = t • u - (γ t - θ₀) := by abel
        rw [this, smul_sub t⁻¹ (t • u), smul_smul, inv_mul_cancel₀ ht0, one_smul]
      exact le_of_tendsto_of_tendsto ht_lhs ht_rhs hev_ineq
    have hinner : ∀ s : ℝ, 0 ≤ -2 * s * inner ℝ v (u - p) + s ^ 2 * ‖v‖ ^ 2 := by
      intro s
      have h := hquad s
      have hexp : ‖u - (p + s • v)‖ ^ 2 =
          ‖u - p‖ ^ 2 - 2 * s * inner ℝ v (u - p) + s ^ 2 * ‖v‖ ^ 2 := by
        rw [show u - (p + s • v) = (u - p) - s • v by abel,
          norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, real_inner_comm (u - p) v]
        ring
      linarith
    by_contra hne
    have hv_pos : 0 < ‖v‖ ^ 2 := by
      have hv_ne : v ≠ 0 := fun hv0 => hne (by simp [hv0])
      positivity
    set s₀ : ℝ := inner ℝ v (u - p) / ‖v‖ ^ 2
    have hbad := hinner s₀
    have hval : -2 * s₀ * inner ℝ v (u - p) + s₀ ^ 2 * ‖v‖ ^ 2 =
        -((inner ℝ v (u - p)) ^ 2 / ‖v‖ ^ 2) := by
      dsimp only [s₀]
      field_simp [hv_pos.ne']
      ring
    rw [hval] at hbad
    have hpos : 0 < (inner ℝ v (u - p)) ^ 2 / ‖v‖ ^ 2 := by
      positivity
    linarith
  -- Step C: Uniqueness of orthogonal projection
  have h1 : (vertSpace Φ θ₀).starProjection p = p :=
    (Submodule.starProjection_eq_self_iff).mpr hp_mem
  have h2 : (vertSpace Φ θ₀).starProjection (u - p) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ θ₀)).mpr hup_orth
  have hsplit : u = p + (u - p) := by abel
  calc p = (vertSpace Φ θ₀).starProjection p + (vertSpace Φ θ₀).starProjection (u - p) := by
          rw [h1, h2, add_zero]
    _ = (vertSpace Φ θ₀).starProjection (p + (u - p)) := by rw [← map_add]
    _ = (vertSpace Φ θ₀).starProjection u := by rw [← hsplit]

/-! ### Part 3: Loss-Gradient Fields, Vertical Bracket Invariance & Holonomy Coefficients -/

/-- Negative parameter-space gradient field of an example loss `ℓ ∘ Φ`:
`F(θ) = -∇(ℓ ∘ Φ)(θ) = -J_θᵀ ∇ℓ(Φ θ)`. -/
noncomputable def lossGradField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Φ : E → F) (ℓ : F → ℝ) (θ : E) : E :=
  -gradient (fun x => ℓ (Φ x)) θ

/-- Antisymmetric holonomy coefficient `b(a, b; u, v) = -4 ⟪S_θ⁺(a, b), S_θ⁻(u, v)⟫`. -/
noncomputable def holonomyCoeff
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (a b u v : F) : ℝ :=
  -4 * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v)

lemma holonomyCoeff_antisymm
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (a b u v : F) :
    holonomyCoeff Φ θ a b v u = -holonomyCoeff Φ θ a b u v := by
  unfold holonomyCoeff vertCouplingMinus
  have hsub : vertCoupling Φ θ v u - vertCoupling Φ θ u v =
      -(vertCoupling Φ θ u v - vertCoupling Φ θ v u) := by abel
  rw [hsub, smul_neg, inner_neg_right]
  ring

lemma horizField_add_left
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u v : F) :
    horizField Φ (u + v) θ = horizField Φ u θ + horizField Φ v θ := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left, inner_horizField_eq_inner_fderiv (u + v) hΦ w,
    inner_horizField_eq_inner_fderiv u hΦ w, inner_horizField_eq_inner_fderiv v hΦ w,
    inner_add_left]

lemma horizField_smul_left
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (c : ℝ) (u : F) :
    horizField Φ (c • u) θ = c • horizField Φ u θ := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_smul_left, RCLike.conj_to_real, inner_horizField_eq_inner_fderiv (c • u) hΦ w,
    inner_horizField_eq_inner_fderiv u hΦ w, inner_smul_left, RCLike.conj_to_real]

lemma horizField_mem_vertOrth
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F) :
    horizField Φ u θ ∈ (vertSpace Φ θ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hw0 : fderiv ℝ Φ θ w = 0 := hw
  rw [real_inner_comm, inner_horizField_eq_inner_fderiv u hΦ w, hw0, inner_zero_right]

lemma vertProj_horizField_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F) :
    vertProj Φ θ (horizField Φ u θ) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ θ)).mpr
    (horizField_mem_vertOrth hΦ u)

/-- Chain rule: `lossGradField Φ ℓ θ = horizField Φ (-gradient ℓ (Φ θ)) θ`. -/
lemma lossGradField_eq_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Φ : E → F} {ℓ : F → ℝ} {θ : E}
    (hΦ : DifferentiableAt ℝ Φ θ) (hℓ : DifferentiableAt ℝ ℓ (Φ θ)) :
    lossGradField Φ ℓ θ = horizField Φ (-gradient ℓ (Φ θ)) θ := by
  have hcomp : DifferentiableAt ℝ (fun x => ℓ (Φ x)) θ := hℓ.comp θ hΦ
  have hgrad := hcomp.hasGradientAt
  have hfd_comp : fderiv ℝ (fun x => ℓ (Φ x)) θ = (fderiv ℝ ℓ (Φ θ)).comp (fderiv ℝ Φ θ) :=
    (hℓ.hasFDerivAt.comp θ hΦ.hasFDerivAt).fderiv
  have hgrad_ℓ : HasFDerivAt ℓ (InnerProductSpace.toDual ℝ F (gradient ℓ (Φ θ))) (Φ θ) :=
    hasGradientAt_iff_hasFDerivAt.mp hℓ.hasGradientAt
  apply ext_inner_right ℝ
  intro w
  rw [lossGradField, inner_neg_left, inner_horizField_eq_inner_fderiv _ hΦ w, inner_neg_left]
  congr 1
  have h1 : inner ℝ (gradient (fun x => ℓ (Φ x)) θ) w = fderiv ℝ (fun x => ℓ (Φ x)) θ w := by
    have hf := hasGradientAt_iff_hasFDerivAt.mp hgrad
    have := congrArg (fun L : E →L[ℝ] ℝ => L w) hf.fderiv
    simpa only [InnerProductSpace.toDual_apply_apply] using this.symm
  rw [h1, hfd_comp, ContinuousLinearMap.comp_apply, hgrad_ℓ.fderiv,
    InnerProductSpace.toDual_apply_apply]

lemma differentiableAt_lossGradField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Φ : E → F} {ℓ : F → ℝ} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ) (hℓ : ContDiffAt ℝ 2 ℓ (Φ θ)) :
    DifferentiableAt ℝ (lossGradField Φ ℓ) θ := by
  have hcomp : ContDiffAt ℝ 2 (fun x => ℓ (Φ x)) θ := hℓ.comp θ hΦ
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun x => ℓ (Φ x))) θ :=
    (hcomp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let L : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  exact (L.differentiableAt.comp θ hfd).neg

/-- Key vertical derivative identity: differentiating the costate `u(θ) = -∇ℓ(Φ θ)` produces only
a horizontal vector `X_{Du[v]}(θ₀)`, which vanishes identically under `P_{V_{θ₀}}`. -/
lemma vertProj_fderiv_lossGradField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {ℓ : F → ℝ} {θ₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ₀) (hℓ : ContDiffAt ℝ 2 ℓ (Φ θ₀)) (v : E) :
    vertProj Φ θ₀ (fderiv ℝ (lossGradField Φ ℓ) θ₀ v) =
      vertProj Φ θ₀ (fderiv ℝ (horizField Φ (-gradient ℓ (Φ θ₀))) θ₀ v) := by
  let b := stdOrthonormalBasis ℝ F
  let U : E → F := fun x => -gradient ℓ (Φ x)
  have hU_diff : DifferentiableAt ℝ U θ₀ := by
    have hfd_ℓ : DifferentiableAt ℝ (fderiv ℝ ℓ) (Φ θ₀) :=
      (hℓ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    let L : (F →L[ℝ] ℝ) →L[ℝ] F :=
      (InnerProductSpace.toDual ℝ F).symm.toLinearIsometry.toContinuousLinearMap
    exact ((L.differentiableAt.comp (Φ θ₀) hfd_ℓ).comp θ₀
      (hΦ.differentiableAt (by norm_num))).neg
  let c : Fin (Module.finrank ℝ F) → E → ℝ := fun k x => inner ℝ (b k) (U x)
  have hc_diff : ∀ k, DifferentiableAt ℝ (c k) θ₀ := fun k =>
    (innerSL ℝ (b k)).differentiableAt.comp θ₀ hU_diff
  have hev_eq : lossGradField Φ ℓ =ᶠ[nhds θ₀]
      fun x => ∑ k, c k x • horizField Φ (b k) x := by
    have hΦ_ev : ∀ᶠ x in nhds θ₀, DifferentiableAt ℝ Φ x :=
      (hΦ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
    have hℓ_ev : ∀ᶠ x in nhds θ₀, DifferentiableAt ℝ ℓ (Φ x) :=
      hΦ.continuousAt.tendsto.eventually
        ((hℓ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num))
    filter_upwards [hΦ_ev, hℓ_ev] with x hΦx hℓx
    rw [lossGradField_eq_horizField hΦx hℓx]
    have hU_exp : U x = ∑ k, c k x • b k := (b.sum_repr' (U x)).symm
    change horizField Φ (U x) x = _
    rw [hU_exp]
    have hlin : ∀ (s : Finset (Fin (Module.finrank ℝ F))),
        horizField Φ (∑ k ∈ s, c k x • b k) x = ∑ k ∈ s, c k x • horizField Φ (b k) x := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
          apply ext_inner_right ℝ; intro w
          simp [inner_horizField_eq_inner_fderiv _ hΦx w]
      | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, horizField_add_left hΦx,
            horizField_smul_left hΦx, ih]
    exact hlin Finset.univ
  have hsum_fd : fderiv ℝ (fun x => ∑ k, c k x • horizField Φ (b k) x) θ₀ v =
      ∑ k, (c k θ₀ • fderiv ℝ (horizField Φ (b k)) θ₀ v +
            fderiv ℝ (c k) θ₀ v • horizField Φ (b k) θ₀) := by
    have hterm : ∀ k, HasFDerivAt (fun x => c k x • horizField Φ (b k) x)
        (c k θ₀ • fderiv ℝ (horizField Φ (b k)) θ₀ +
         (fderiv ℝ (c k) θ₀).smulRight (horizField Φ (b k) θ₀)) θ₀ :=
      fun k => (hc_diff k).hasFDerivAt.smul (differentiableAt_horizField (b k) hΦ).hasFDerivAt
    have htot := HasFDerivAt.sum (u := Finset.univ) (fun k _ => hterm k)
    have hfun : (fun x => ∑ k, c k x • horizField Φ (b k) x) =
        ∑ k, fun x => c k x • horizField Φ (b k) x := by funext x; simp
    rw [hfun]
    have h := congrArg (fun L : E →L[ℝ] E => L v) htot.fderiv
    simpa [Finset.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply] using h
  have hrhs_exp : fderiv ℝ (horizField Φ (U θ₀)) θ₀ v =
      ∑ k, c k θ₀ • fderiv ℝ (horizField Φ (b k)) θ₀ v := by
    have hΦ_ev : ∀ᶠ x in nhds θ₀, DifferentiableAt ℝ Φ x :=
      (hΦ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
    have hev_u : horizField Φ (U θ₀) =ᶠ[nhds θ₀]
        fun x => ∑ k, c k θ₀ • horizField Φ (b k) x := by
      filter_upwards [hΦ_ev] with x hΦx
      have hU_exp : U θ₀ = ∑ k, c k θ₀ • b k := (b.sum_repr' (U θ₀)).symm
      rw [hU_exp]
      have hlin : ∀ (s : Finset (Fin (Module.finrank ℝ F))),
          horizField Φ (∑ k ∈ s, c k θ₀ • b k) x = ∑ k ∈ s, c k θ₀ • horizField Φ (b k) x := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
            apply ext_inner_right ℝ; intro w
            simp [inner_horizField_eq_inner_fderiv _ hΦx w]
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, horizField_add_left hΦx,
              horizField_smul_left hΦx, ih]
      exact hlin Finset.univ
    rw [hev_u.fderiv_eq]
    have hterm : ∀ k, HasFDerivAt (fun x => c k θ₀ • horizField Φ (b k) x)
        (c k θ₀ • fderiv ℝ (horizField Φ (b k)) θ₀) θ₀ :=
      fun k => (differentiableAt_horizField (b k) hΦ).hasFDerivAt.const_smul (c k θ₀)
    have htot := HasFDerivAt.sum (u := Finset.univ) (fun k _ => hterm k)
    have hfun : (fun x => ∑ k, c k θ₀ • horizField Φ (b k) x) =
        ∑ k, fun x => c k θ₀ • horizField Φ (b k) x := by funext x; simp
    rw [hfun]
    have h := congrArg (fun L : E →L[ℝ] E => L v) htot.fderiv
    simpa [Finset.sum_apply, ContinuousLinearMap.smul_apply] using h
  rw [hev_eq.fderiv_eq, hsum_fd, hrhs_exp]
  unfold vertProj
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul,
    show (vertSpace Φ θ₀).starProjection (horizField Φ (b k) θ₀) = 0 from
      vertProj_horizField_eq_zero (hΦ.differentiableAt (by norm_num)) (b k),
    smul_zero, add_zero]

/-- **Theorem 4**: Vertical Lie bracket of two smooth example-loss gradient fields equals the
exact pure-holonomy curvature `-2 • S_{θ₀}⁻(u₁, u₂)`! -/
theorem lossGradField_vertProj_lieBracket
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {ℓ₁ ℓ₂ : F → ℝ} {θ₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hℓ₁ : ContDiffAt ℝ 2 ℓ₁ (Φ θ₀)) (hℓ₂ : ContDiffAt ℝ 2 ℓ₂ (Φ θ₀)) :
    vertProj Φ θ₀ (lieBracket (lossGradField Φ ℓ₁) (lossGradField Φ ℓ₂) θ₀) =
      -(2 : ℝ) • vertCouplingMinus Φ θ₀ (-gradient ℓ₁ (Φ θ₀)) (-gradient ℓ₂ (Φ θ₀)) := by
  have hΦd := hΦ.differentiableAt (by norm_num)
  have hF₁ := lossGradField_eq_horizField hΦd (hℓ₁.differentiableAt (by norm_num))
  have hF₂ := lossGradField_eq_horizField hΦd (hℓ₂.differentiableAt (by norm_num))
  rw [lieBracket]
  unfold vertProj
  rw [map_sub]
  change vertProj Φ θ₀ (fderiv ℝ (lossGradField Φ ℓ₂) θ₀ (lossGradField Φ ℓ₁ θ₀)) -
    vertProj Φ θ₀ (fderiv ℝ (lossGradField Φ ℓ₁) θ₀ (lossGradField Φ ℓ₂ θ₀)) = _
  rw [hF₁, hF₂, vertProj_fderiv_lossGradField hΦ hℓ₂, vertProj_fderiv_lossGradField hΦ hℓ₁]
  have hsub : vertProj Φ θ₀
        (fderiv ℝ (horizField Φ (-gradient ℓ₂ (Φ θ₀))) θ₀
          (horizField Φ (-gradient ℓ₁ (Φ θ₀)) θ₀)) -
      vertProj Φ θ₀
        (fderiv ℝ (horizField Φ (-gradient ℓ₁ (Φ θ₀))) θ₀
          (horizField Φ (-gradient ℓ₂ (Φ θ₀)) θ₀)) =
      vertProj Φ θ₀
        (lieBracket (horizField Φ (-gradient ℓ₁ (Φ θ₀)))
          (horizField Φ (-gradient ℓ₂ (Φ θ₀))) θ₀) := by
    unfold vertProj lieBracket
    rw [map_sub]
  rw [hsub, vertProj_lieBracket_horizField]

/-! ### Part 4: Projected Epoch-Reversal Limit & Exact Training-Order Variance Limit -/

/-- Permuted list of vector fields `[F (π 0), ..., F (π (N-1))]`. -/
def permFields {E : Type*} {N : ℕ} (F : Fin N → E → E) (π : Equiv.Perm (Fin N)) : List (E → E) :=
  List.ofFn (fun k : Fin N => F (π k))

private lemma permFields_revOrder {E : Type*} {N : ℕ}
    (F : Fin N → E → E) (π : Equiv.Perm (Fin N)) :
    permFields F (revOrder π) = (permFields F π).reverse := by
  apply List.ext_getElem
  · simp [permFields]
  · intro i hi1 hi2
    simp only [permFields, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn,
      revOrder, Equiv.trans_apply, Fin.revPerm_apply]
    congr 2
    ext
    simp [Fin.rev]
    omega

/-- `ntk2 Φ · a b` is `C¹` at `θ₀` whenever `Φ` is `C²` at `θ₀`. -/
lemma contDiffAt_ntk2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ₀ : E} (hΦ : ContDiffAt ℝ 2 Φ θ₀) (a b : F) :
    ContDiffAt ℝ 1 (fun x => ntk2 Φ x a b) θ₀ :=
  (contDiffAt_horizField a hΦ).inner ℝ (contDiffAt_horizField b hΦ)

/-- **Theorem 5 (Flagship A35 Stage 1.2)**:
For a regular `C²` map `Φ`, a `C¹` local nearest-point projection `Π` onto the output fiber `𝓕₀`,
kernel observable `q(θ) = K_θ^{(2)}(a, b)`, and `N` smooth example losses `ℓ_i`,
the projected epoch-reversal difference satisfies
`η⁻² * (q(Π θ_π(η)) - q(Π θ_{π^R}(η))) → orderedPairSum b π`,
where `b_{ij} = -4 ⟪S_{θ₀}⁺(a, b), S_{θ₀}⁻(u_i, u_j)⟫`.
(Note: `C¹` regularity of `Π` is required for `q ∘ Π` to have the strict Fréchet remainder
`o(‖γ₁ - γ₂‖) = o(η²)`; `A35` assumes `q ∘ Π` is `C²`.) -/
theorem projected_epoch_reversal_holonomy_limit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_c1 : ContDiffAt ℝ 1 P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖)
    (π : Equiv.Perm (Fin N)) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    Filter.Tendsto
      (fun η : ℝ => (η ^ 2)⁻¹ *
        (ntk2 Φ (P (eulerEpoch (permFields Fs π) η θ₀)) a b -
         ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) η θ₀)) a b))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (orderedPairSum bij π)) := by
  intro Fs us bij
  let q : E → ℝ := fun x => ntk2 Φ x a b
  let g : E → ℝ := fun x => q (P x)
  have hq_c1 : ContDiffAt ℝ 1 q θ₀ := contDiffAt_ntk2 hΦ a b
  have hq_strict : HasStrictFDerivAt q (fderiv ℝ q θ₀) (P θ₀) := by
    rw [hP0]; exact hq_c1.hasStrictFDerivAt (by norm_num)
  have hP_diff : DifferentiableAt ℝ P θ₀ := hP_c1.differentiableAt (by norm_num)
  have hP_strict : HasStrictFDerivAt P (fderiv ℝ P θ₀) θ₀ :=
    hP_c1.hasStrictFDerivAt (by norm_num)
  have hg_strict : HasStrictFDerivAt g ((fderiv ℝ q θ₀).comp (fderiv ℝ P θ₀)) θ₀ :=
    hq_strict.comp θ₀ hP_strict
  have hDP : fderiv ℝ P θ₀ = (vertSpace Φ θ₀).starProjection :=
    nearestPoint_fderiv_eq_vertProj hΦ hsurj hP0 hP_diff hP_mem hP_min
  let L : E →L[ℝ] ℝ := (fderiv ℝ q θ₀).comp (fderiv ℝ P θ₀)
  have hL_apply : ∀ w : E, L w = fderiv ℝ q θ₀ (vertProj Φ θ₀ w) := by
    intro w; simp [L, hDP, vertProj]
  have hF_diff : ∀ i : Fin N, DifferentiableAt ℝ (Fs i) θ₀ :=
    fun i => differentiableAt_lossGradField hΦ (hℓ i)
  have hlist_diff : ∀ Y ∈ permFields Fs π, DifferentiableAt ℝ Y θ₀ := by
    intro Y hY
    rcases List.mem_ofFn.mp hY with ⟨k, rfl⟩
    exact hF_diff (π k)
  let γ₁ : ℝ → E := fun η => eulerEpoch (permFields Fs π) η θ₀
  let γ₂ : ℝ → E := fun η => eulerEpoch (permFields Fs (revOrder π)) η θ₀
  let w : E := pairBrackets (permFields Fs π) θ₀
  have hγ_sub : Filter.Tendsto (fun η : ℝ => (η ^ 2)⁻¹ • (γ₁ η - γ₂ η))
      (nhdsWithin 0 {0}ᶜ) (nhds w) := by
    have h := eulerEpoch_sub_reverse_tendsto (permFields Fs π) hlist_diff
    rwa [← permFields_revOrder] at h
  have hγ1_tend : Filter.Tendsto γ₁ (nhdsWithin 0 {0}ᶜ) (nhds θ₀) :=
    (eulerEpoch_hasTaylor2At (permFields Fs π) hlist_diff).tendsto_nhdsWithin
  have hγ2_tend : Filter.Tendsto γ₂ (nhdsWithin 0 {0}ᶜ) (nhds θ₀) := by
    have hrev : ∀ Y ∈ (permFields Fs π).reverse, DifferentiableAt ℝ Y θ₀ :=
      fun Y hY => hlist_diff Y (List.mem_reverse.mp hY)
    have h := (eulerEpoch_hasTaylor2At (permFields Fs π).reverse hrev).tendsto_nhdsWithin
    rwa [← permFields_revOrder] at h
  have hpair_tend : Filter.Tendsto (fun η : ℝ => (γ₁ η, γ₂ η))
      (nhdsWithin 0 {0}ᶜ) (nhds (θ₀, θ₀)) := hγ1_tend.prodMk_nhds hγ2_tend
  have hdiff_bigO : (fun η : ℝ => γ₁ η - γ₂ η) =O[nhdsWithin 0 {0}ᶜ] (fun η : ℝ => η ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖w‖ + 1, ?_⟩
    filter_upwards [hγ_sub.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖)),
      self_mem_nhdsWithin] with η hη hη0
    rw [norm_smul, norm_inv] at hη
    have hpos : 0 < ‖η ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hη0)
    calc ‖γ₁ η - γ₂ η‖ = ‖η ^ 2‖ * (‖η ^ 2‖⁻¹ * ‖γ₁ η - γ₂ η‖) := by field_simp [hpos.ne']
      _ ≤ ‖η ^ 2‖ * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hη.le hpos.le
      _ = (‖w‖ + 1) * ‖η ^ 2‖ := mul_comm _ _
  have hrem_lo : (fun η : ℝ => g (γ₁ η) - g (γ₂ η) - L (γ₁ η - γ₂ η))
      =o[nhdsWithin 0 {0}ᶜ] (fun η : ℝ => η ^ 2) :=
    (hg_strict.isLittleO.comp_tendsto hpair_tend).trans_isBigO hdiff_bigO
  have hrem_zero : Filter.Tendsto
      (fun η : ℝ => (η ^ 2)⁻¹ * (g (γ₁ η) - g (γ₂ η) - L (γ₁ η - γ₂ η)))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hrem_lo.bound (half_pos hε), self_mem_nhdsWithin] with η hη hη0
    rw [dist_zero_right, ← smul_eq_mul, norm_smul, norm_inv]
    have hpos : 0 < ‖η ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 hη0)
    calc ‖η ^ 2‖⁻¹ * ‖g (γ₁ η) - g (γ₂ η) - L (γ₁ η - γ₂ η)‖
        ≤ ‖η ^ 2‖⁻¹ * (ε / 2 * ‖η ^ 2‖) := mul_le_mul_of_nonneg_left hη (inv_nonneg.mpr hpos.le)
      _ = ε / 2 := by field_simp [hpos.ne']
      _ < ε := half_lt_self hε
  have hlin_tend : Filter.Tendsto
      (fun η : ℝ => L ((η ^ 2)⁻¹ • (γ₁ η - γ₂ η)))
      (nhdsWithin 0 {0}ᶜ) (nhds (L w)) := (L.continuous.tendsto w).comp hγ_sub
  have hval : L w = orderedPairSum bij π := by
    rw [hL_apply]
    dsimp only [w]
    rw [show permFields Fs π = List.ofFn (fun k => Fs (π k)) from rfl,
      pairBrackets_ofFn_eq_sum_pairs (fun k => Fs (π k)) (fun k => hF_diff (π k))]
    unfold vertProj
    rw [map_sum, map_sum]
    unfold orderedPairSum
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases hac : a' < c'
    · simp only [hac, ↓reduceIte]
      change fderiv ℝ q θ₀
        (vertProj Φ θ₀ (lieBracket (lossGradField Φ (ℓ (π a')))
          (lossGradField Φ (ℓ (π c'))) θ₀)) = bij (π a') (π c')
      rw [lossGradField_vertProj_lieBracket hΦ (hℓ (π a')) (hℓ (π c'))]
      have hmem : vertCouplingMinus Φ θ₀ (us (π a')) (us (π c')) ∈ vertSpace Φ θ₀ :=
        (vertSpace Φ θ₀).smul_mem _
          ((vertSpace Φ θ₀).sub_mem
            (vertProj_mem_vertSpace Φ θ₀ _)
            (vertProj_mem_vertSpace Φ θ₀ _))
      rw [map_smul, fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hmem,
        smul_eq_mul, real_inner_comm]
      unfold bij holonomyCoeff
      ring
    · simp [hac]
  have hsum := hrem_zero.add hlin_tend
  rw [zero_add, hval] at hsum
  refine hsum.congr fun η => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- **Theorem 6 (Flagship A35 Stage 1.3 — Exact Training-Order Variance Limit)**:
With `η = h / N` (`1 ≤ N`), averaging the squared projected epoch-reversal shift over uniform
random permutations `π ∈ S_N` converges as `h → 0` to
`(1 / (3 N⁴)) * (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)`. -/
theorem projected_epoch_order_variance_limit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} (hN : 1 ≤ N) {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_c1 : ContDiffAt ℝ 1 P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    let Δ : Equiv.Perm (Fin N) → ℝ → ℝ := fun π h =>
      ntk2 Φ (P (eulerEpoch (permFields Fs π) (h / (N : ℝ)) θ₀)) a b -
      ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) (h / (N : ℝ)) θ₀)) a b
    Filter.Tendsto
      (fun h : ℝ => (h ^ 4)⁻¹ * permUnifExpect N (fun π => (Δ π h) ^ 2))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2)))) := by
  intro Fs us bij Δ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hbij_anti : ∀ i j : Fin N, bij j i = -bij i j :=
    fun i j => holonomyCoeff_antisymm Φ θ₀ a b (us i) (us j)
  have hscale_tend : Filter.Tendsto (fun h : ℝ => h / (N : ℝ))
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun h : ℝ => h / (N : ℝ)) := continuous_id.div_const (N : ℝ)
      simpa only [zero_div] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_ne_zero hh hN_ne
  have hπ_sq : ∀ π : Equiv.Perm (Fin N),
      Filter.Tendsto (fun h : ℝ => (h ^ 4)⁻¹ * (Δ π h) ^ 2)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (((N : ℝ) ^ 4)⁻¹ * (orderedPairSum bij π) ^ 2)) := by
    intro π
    have h1 := (projected_epoch_reversal_holonomy_limit ℓ a b hΦ hsurj hℓ hP0 hP_c1 hP_mem hP_min π).comp
      hscale_tend
    have h2 := (h1.pow 2).const_mul (((N : ℝ) ^ 4)⁻¹)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    dsimp only [Function.comp_def, Δ, Fs]
    field_simp [hN_ne]
  have hsum_tend : Filter.Tendsto
      (fun h : ℝ => ∑ π : Equiv.Perm (Fin N), (h ^ 4)⁻¹ * (Δ π h) ^ 2)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ π : Equiv.Perm (Fin N), ((N : ℝ) ^ 4)⁻¹ * (orderedPairSum bij π) ^ 2)) :=
    tendsto_finset_sum Finset.univ fun π _ => hπ_sq π
  have havg := hsum_tend.const_mul ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹)
  have hrhs : (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), ((N : ℝ) ^ 4)⁻¹ * (orderedPairSum bij π) ^ 2 =
      (1 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2)) := by
    rw [← Finset.mul_sum]
    have hexp := perm_orderedPairSum_sq_expect hbij_anti
    unfold permUnifExpect at hexp
    calc (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
            (((N : ℝ) ^ 4)⁻¹ * ∑ π, (orderedPairSum bij π) ^ 2)
        = ((N : ℝ) ^ 4)⁻¹ *
            ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ π, (orderedPairSum bij π) ^ 2) := by ring
      _ = ((N : ℝ) ^ 4)⁻¹ * ((1 / 3 : ℝ) *
            ((∑ i, ∑ j, if i < j then (bij i j) ^ 2 else 0) +
             (∑ i, (∑ j, bij i j) ^ 2))) := by rw [hexp]
      _ = _ := by ring
  rw [hrhs] at havg
  refine havg.congr fun h => ?_
  unfold permUnifExpect
  rw [← Finset.mul_sum]
  ring

/-! ### Part 5: Required Concrete Opposite-Sign Witness (`tanh` Network) -/

/-- Smooth 2-output nonlinear network `Φ(a, u, v) = (a * tanh u, a * tanh(u + v))`
from `ℝ³` to `ℝ²` (Section 2.1 of `reviews/2026-12-28_system_audit.md`). -/
noncomputable def tanhWitnessPhi (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => match i with
    | 0 => θ 0 * Real.tanh (θ 1)
    | 1 => θ 0 * Real.tanh (θ 1 + θ 2)

/-- Witness point `θ₀ = (1, 0, (1/2) * log 3)` where `tanh v₀ = 1/2`. -/
noncomputable def tanhWitnessPoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => match i with
    | 0 => 1
    | 1 => 0
    | 2 => (2⁻¹ : ℝ) * Real.log 3

/-- Exact evaluation `tanh((1/2) * log 3) = 1/2`. -/
lemma tanh_half_log_three : Real.tanh ((2⁻¹ : ℝ) * Real.log 3) = (2⁻¹ : ℝ) := by
  have hlog : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hsq : Real.exp ((2⁻¹ : ℝ) * Real.log 3) * Real.exp ((2⁻¹ : ℝ) * Real.log 3) = 3 := by
    rw [← Real.exp_add, show (2⁻¹ : ℝ) * Real.log 3 + (2⁻¹ : ℝ) * Real.log 3 = Real.log 3 by ring, hlog]
  have hpos : 0 < Real.exp ((2⁻¹ : ℝ) * Real.log 3) := Real.exp_pos _
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  rw [Real.exp_neg]
  field_simp [hpos.ne']
  have hsq' : Real.exp (Real.log 3 / 2) ^ 2 = 3 := by
    rw [sq, ← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring, hlog]
  nlinarith [hsq']

private lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have heq : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hch
  refine hd.congr_deriv ?_
  have hpyth := Real.cosh_sq_sub_sinh_sq x
  field_simp [hch]
  linarith

private lemma hasDerivAt_sechSq (x : ℝ) :
    HasDerivAt (fun y => ((Real.cosh y) ^ 2)⁻¹) (-2 * Real.tanh x * ((Real.cosh x) ^ 2)⁻¹) x := by
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsq : HasDerivAt (fun y => (Real.cosh y) ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
    simpa [pow_one, mul_comm, mul_assoc] using (Real.hasDerivAt_cosh x).pow 2
  have hinv := hsq.inv (pow_ne_zero 2 hch)
  refine hinv.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]

private lemma cosh_sq_inv_half_log_three :
    ((Real.cosh ((2⁻¹ : ℝ) * Real.log 3)) ^ 2)⁻¹ = (3 / 4 : ℝ) := by
  have ht := tanh_half_log_three
  rw [Real.tanh_eq_sinh_div_cosh] at ht
  have hch : Real.cosh ((2⁻¹ : ℝ) * Real.log 3) ≠ 0 := (Real.cosh_pos _).ne'
  have hsh : Real.sinh ((2⁻¹ : ℝ) * Real.log 3) = (2⁻¹ : ℝ) * Real.cosh ((2⁻¹ : ℝ) * Real.log 3) := by
    have : Real.log 3 / 2 = (2⁻¹ : ℝ) * Real.log 3 := by ring
    field_simp [hch] at ht
    rw [this] at ht
    linarith
  have hpyth := Real.cosh_sq_sub_sinh_sq ((2⁻¹ : ℝ) * Real.log 3)
  have hcsq : (Real.cosh ((2⁻¹ : ℝ) * Real.log 3)) ^ 2 = (4 / 3 : ℝ) := by
    rw [hsh] at hpyth; linarith
  rw [hcsq]; norm_num

private lemma contDiff_tanh' : ContDiff ℝ 2 Real.tanh := by
  have heq : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')

set_option maxHeartbeats 800000 in
/-- **Theorem 7 (Required Concrete Opposite-Sign Witness for Flagship A35)**:
On `Φ(a, u, v) = (a tanh u, a tanh(u + v))` at `θ₀ = (1, 0, (1/2) log 3)` with squared-loss
targets `y₁ = 1` (output 0) and `y₂ = 3/2` (output 1), and kernel observable `q(θ) = K_θ^{(2)}(e₀, e₀)`
(1-indexed `K_{11}`):
1. `Φ` is globally `C²` and `V_{θ₀} = span{(1, 0, -2/3)}`;
2. For raw coordinate gradient fields `X₀, X₁`: `Dq[X₀, X₁] = 0` vs `Dq[P_V[X₀, X₁]] = 9/13`;
3. For squared-loss gradient fields `F₁, F₂`: **`Dq[F₁, F₂] = -3/4 < 0`** while
   **`Dq[P_V[F₁, F₂]] = +9/13 > 0`** (strict opposite signs!), proving that discarding
   `P_H[F₁, F₂]` can invert the predicted direction of kernel change;
4. `holonomyCoeff Φ θ₀ e₀ e₀ u₁ u₂ = 9/13`, exactly matching `Dq[P_V[F₁, F₂]]`. -/
theorem tanh_unprojected_vs_projected_opposite_sign_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let v₀ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => -(2 / 3 : ℝ)
    let ℓ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (2⁻¹ : ℝ) * (y 0 - 1) ^ 2
    let ℓ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (2⁻¹ : ℝ) * (y 1 - 3 / 2) ^ 2
    let F₁ := lossGradField tanhWitnessPhi ℓ₁
    let F₂ := lossGradField tanhWitnessPhi ℓ₂
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun θ => ntk2 tanhWitnessPhi θ e₀ e₀
    ContDiff ℝ 2 tanhWitnessPhi ∧
    v₀ ∈ vertSpace tanhWitnessPhi tanhWitnessPoint ∧
    fderiv ℝ q tanhWitnessPoint
      (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁) tanhWitnessPoint) = 0 ∧
    fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint
        (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁) tanhWitnessPoint)) = 9 / 13 ∧
    fderiv ℝ q tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint) = -(3 / 4 : ℝ) ∧
    fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint)) = 9 / 13 ∧
    holonomyCoeff tanhWitnessPhi tanhWitnessPoint e₀ e₀
      (-gradient ℓ₁ (tanhWitnessPhi tanhWitnessPoint))
      (-gradient ℓ₂ (tanhWitnessPhi tanhWitnessPoint)) = 9 / 13 := by
  intro e₀ e₁ v₀ ℓ₁ ℓ₂ F₁ F₂ q
  let b₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
  let b₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
  let b₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let y0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => y 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let y1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => y 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hΦ_eq : tanhWitnessPhi = fun x =>
      (p0 x * Real.tanh (p1 x)) • e₀ + (p0 x * Real.tanh (p1 x + p2 x)) • e₁ := by
    funext x; ext i; fin_cases i <;> simp [tanhWitnessPhi, p0, p1, p2, e₀, e₁]
  have hC2 : ContDiff ℝ 2 tanhWitnessPhi := by
    rw [hΦ_eq]
    exact ((p0.contDiff.mul (contDiff_tanh'.comp p1.contDiff)).smul contDiff_const).add
      ((p0.contDiff.mul (contDiff_tanh'.comp (p1.contDiff.add p2.contDiff))).smul contDiff_const)
  have hdiff : ∀ x, DifferentiableAt ℝ tanhWitnessPhi x :=
    fun x => hC2.differentiable (by norm_num) x
  have ht0 : tanhWitnessPoint 0 = 1 := rfl
  have ht1 : tanhWitnessPoint 1 = 0 := rfl
  have ht2 : tanhWitnessPoint 2 = (2⁻¹ : ℝ) * Real.log 3 := rfl
  have htanh0 : Real.tanh 0 = 0 := Real.tanh_zero
  have hsech0 : ((Real.cosh 0) ^ 2)⁻¹ = 1 := by simp [Real.cosh_zero]
  have htanh_v : Real.tanh ((2⁻¹ : ℝ) * Real.log 3) = (2⁻¹ : ℝ) := tanh_half_log_three
  have hsech_v : ((Real.cosh ((2⁻¹ : ℝ) * Real.log 3)) ^ 2)⁻¹ = (3 / 4 : ℝ) :=
    cosh_sq_inv_half_log_three
  -- Explicit horizontal fields X₀, X₁
  have hX0 : ∀ x, horizField tanhWitnessPhi e₀ x =
      Real.tanh (p1 x) • b₀ + (p0 x * ((Real.cosh (p1 x)) ^ 2)⁻¹) • b₁ := by
    intro x
    have hscal : scalarFun tanhWitnessPhi e₀ = fun z => p0 z * Real.tanh (p1 z) := by
      funext z
      simp only [scalarFun, tanhWitnessPhi, e₀, p0, p1, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hfd : HasFDerivAt (fun z => p0 z * Real.tanh (p1 z))
        (p0 x • (((Real.cosh (p1 x)) ^ 2)⁻¹ • p1) + Real.tanh (p1 x) • p0) x :=
      p0.hasFDerivAt.mul ((hasDerivAt_tanh' (p1 x)).comp_hasFDerivAt x p1.hasFDerivAt)
    apply ext_inner_right ℝ; intro w
    rw [inner_horizField_eq_inner_fderiv e₀ (hdiff x) w, ← fderiv_scalarFun_apply e₀ (hdiff x) w,
      hscal, hfd.fderiv]
    simp only [b₀, b₁, p0, p1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hX1 : ∀ x, horizField tanhWitnessPhi e₁ x =
      Real.tanh (p1 x + p2 x) • b₀ +
      (p0 x * ((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹) • b₁ +
      (p0 x * ((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹) • b₂ := by
    intro x
    have hscal : scalarFun tanhWitnessPhi e₁ = fun z => p0 z * Real.tanh (p1 z + p2 z) := by
      funext z
      simp only [scalarFun, tanhWitnessPhi, e₁, p0, p1, p2, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hfd : HasFDerivAt (fun z => p0 z * Real.tanh (p1 z + p2 z))
        (p0 x • (((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹ • (p1 + p2)) +
          Real.tanh (p1 x + p2 x) • p0) x := by
      have ht : HasFDerivAt (fun z => Real.tanh (p1 z + p2 z))
          (((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹ • (p1 + p2)) x := by
        have h' := (hasDerivAt_tanh' (p1 x + p2 x)).comp_hasFDerivAt x
          (p1.hasFDerivAt.add p2.hasFDerivAt)
        simpa only [Function.comp_def, Pi.add_apply] using h'
      exact p0.hasFDerivAt.mul ht
    apply ext_inner_right ℝ; intro w
    rw [inner_horizField_eq_inner_fderiv e₁ (hdiff x) w, ← fderiv_scalarFun_apply e₁ (hdiff x) w,
      hscal, hfd.fderiv]
    simp only [b₀, b₁, b₂, p0, p1, p2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_three, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hX0_0 : horizField tanhWitnessPhi e₀ tanhWitnessPoint = b₁ := by
    rw [hX0 tanhWitnessPoint]
    simp [p0, p1, ht0, ht1, htanh0]
  have hX1_0 : horizField tanhWitnessPhi e₁ tanhWitnessPoint =
      (2⁻¹ : ℝ) • b₀ + (3 / 4 : ℝ) • b₁ + (3 / 4 : ℝ) • b₂ := by
    rw [hX1 tanhWitnessPoint]
    simp [p0, p1, p2, ht0, ht1, ht2, htanh_v, hsech_v]
  -- Exact vertical space V_{θ₀} = span{v₀}
  have hv0_mem : v₀ ∈ vertSpace tanhWitnessPhi tanhWitnessPoint := by
    change fderiv ℝ tanhWitnessPhi tanhWitnessPoint v₀ = 0
    apply ext_inner_left ℝ; intro a
    rw [← inner_horizField_eq_inner_fderiv a (hdiff tanhWitnessPoint) v₀, inner_zero_right]
    have ha_exp : a = a 0 • e₀ + a 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [ha_exp, horizField_add_left (hdiff tanhWitnessPoint),
      horizField_smul_left (hdiff tanhWitnessPoint),
      horizField_smul_left (hdiff tanhWitnessPoint), hX0_0, hX1_0]
    simp only [b₀, b₁, b₂, v₀, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  have hPV_eq : ∀ w : EuclideanSpace ℝ (Fin 3),
      vertProj tanhWitnessPhi tanhWitnessPoint w =
        (inner ℝ w v₀ / inner ℝ v₀ v₀) • v₀ := by
    intro w
    have hproj_mem : (inner ℝ w v₀ / inner ℝ v₀ v₀) • v₀ ∈
        vertSpace tanhWitnessPhi tanhWitnessPoint :=
      (vertSpace tanhWitnessPhi tanhWitnessPoint).smul_mem _ hv0_mem
    have hv_pos : inner ℝ v₀ v₀ ≠ 0 := by
      simp only [v₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      norm_num
    have horth : w - (inner ℝ w v₀ / inner ℝ v₀ v₀) • v₀ ∈
        (vertSpace tanhWitnessPhi tanhWitnessPoint)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have hz' : fderiv ℝ tanhWitnessPhi tanhWitnessPoint z = 0 := hz
      have hz0 : inner ℝ (horizField tanhWitnessPhi e₀ tanhWitnessPoint) z = 0 := by
        rw [inner_horizField_eq_inner_fderiv e₀ (hdiff tanhWitnessPoint) z, hz', inner_zero_right]
      have hz1 : inner ℝ (horizField tanhWitnessPhi e₁ tanhWitnessPoint) z = 0 := by
        rw [inner_horizField_eq_inner_fderiv e₁ (hdiff tanhWitnessPoint) z, hz', inner_zero_right]
      rw [hX0_0] at hz0; rw [hX1_0] at hz1
      simp only [b₀, b₁, b₂, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hz0 hz1
      have hz_eq : z = z 0 • v₀ := by
        ext i; fin_cases i
        · simp [v₀]
        · simp [v₀]; linarith
        · simp [v₀]; linarith
      rw [hz_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
        inner_smul_right, real_inner_comm v₀ w]
      field_simp [hv_pos]
      ring
    unfold vertProj
    have h1 := (Submodule.starProjection_eq_self_iff).mpr hproj_mem
    have h2 := (Submodule.starProjection_apply_eq_zero_iff
      (vertSpace tanhWitnessPhi tanhWitnessPoint)).mpr horth
    calc (vertSpace tanhWitnessPhi tanhWitnessPoint).starProjection w
        = (vertSpace tanhWitnessPhi tanhWitnessPoint).starProjection
            ((inner ℝ w v₀ / inner ℝ v₀ v₀) • v₀ + (w - (inner ℝ w v₀ / inner ℝ v₀ v₀) • v₀)) := by
          congr 1; abel
      _ = (inner ℝ w v₀ / inner ℝ v₀ v₀) • v₀ := by rw [map_add, h1, h2, add_zero]
  -- Exact derivative of q(θ) = K_{00}(θ) = tanh(u)² + a² sech⁴(u)
  have hq_eq : q = fun x =>
      (Real.tanh (p1 x)) ^ 2 + (p0 x) ^ 2 * (((Real.cosh (p1 x)) ^ 2)⁻¹) ^ 2 := by
    funext x
    unfold q ntk2
    rw [hX0 x]
    simp only [b₀, b₁, p0, p1, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  have hDq_0 : ∀ w : EuclideanSpace ℝ (Fin 3), fderiv ℝ q tanhWitnessPoint w = 2 * w 0 := by
    intro w
    have h1 : HasFDerivAt (fun x => (Real.tanh (p1 x)) ^ 2)
        ((2 * Real.tanh (p1 tanhWitnessPoint) * ((Real.cosh (p1 tanhWitnessPoint)) ^ 2)⁻¹) • p1)
        tanhWitnessPoint := by
      have ht := (hasDerivAt_tanh' (p1 tanhWitnessPoint)).comp_hasFDerivAt tanhWitnessPoint p1.hasFDerivAt
      simpa [pow_one, smul_smul, mul_assoc] using ht.pow 2
    have h2a : HasFDerivAt (fun x => (p0 x) ^ 2) ((2 * p0 tanhWitnessPoint) • p0) tanhWitnessPoint := by
      simpa [pow_one, smul_smul] using p0.hasFDerivAt.pow 2
    have h2b : HasFDerivAt (fun x => (((Real.cosh (p1 x)) ^ 2)⁻¹) ^ 2)
        ((2 * ((Real.cosh (p1 tanhWitnessPoint)) ^ 2)⁻¹ *
          (-2 * Real.tanh (p1 tanhWitnessPoint) * ((Real.cosh (p1 tanhWitnessPoint)) ^ 2)⁻¹)) • p1)
        tanhWitnessPoint := by
      have hs := (hasDerivAt_sechSq (p1 tanhWitnessPoint)).comp_hasFDerivAt tanhWitnessPoint p1.hasFDerivAt
      simpa [pow_one, smul_smul, mul_assoc] using hs.pow 2
    have htot : HasFDerivAt (fun x => (Real.tanh (p1 x)) ^ 2 +
        (p0 x) ^ 2 * (((Real.cosh (p1 x)) ^ 2)⁻¹) ^ 2) _ tanhWitnessPoint :=
      h1.add (h2a.mul h2b)
    rw [hq_eq, htot.fderiv]
    simp only [p0, p1, ht0, ht1, htanh0, hsech0, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  -- Exact derivatives DX₀(θ₀) and DX₁(θ₀)
  have hDX0 : ∀ w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (horizField tanhWitnessPhi e₀) tanhWitnessPoint w =
        w 1 • b₀ + w 0 • b₁ := by
    intro w
    have hfun : horizField tanhWitnessPhi e₀ = fun x =>
        Real.tanh (p1 x) • b₀ + (p0 x * ((Real.cosh (p1 x)) ^ 2)⁻¹) • b₁ := funext hX0
    rw [hfun]
    have ha := ((hasDerivAt_tanh' (p1 tanhWitnessPoint)).comp_hasFDerivAt tanhWitnessPoint
      p1.hasFDerivAt).smul_const b₀
    have hb := (p0.hasFDerivAt.mul
      ((hasDerivAt_sechSq (p1 tanhWitnessPoint)).comp_hasFDerivAt tanhWitnessPoint
        p1.hasFDerivAt)).smul_const b₁
    have htot : HasFDerivAt (fun x => Real.tanh (p1 x) • b₀ +
        (p0 x * ((Real.cosh (p1 x)) ^ 2)⁻¹) • b₁) _ tanhWitnessPoint := ha.add hb
    rw [htot.fderiv]
    simp only [p0, p1, ht0, ht1, htanh0, hsech0, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ext i; fin_cases i <;> simp [b₀, b₁, Function.comp_apply, ht1]
  have hDX1 : ∀ w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (horizField tanhWitnessPhi e₁) tanhWitnessPoint w =
        ((3 / 4 : ℝ) * (w 1 + w 2)) • b₀ +
        ((3 / 4 : ℝ) * w 0 - (3 / 4 : ℝ) * (w 1 + w 2)) • b₁ +
        ((3 / 4 : ℝ) * w 0 - (3 / 4 : ℝ) * (w 1 + w 2)) • b₂ := by
    intro w
    have hfun : horizField tanhWitnessPhi e₁ = fun x =>
        Real.tanh (p1 x + p2 x) • b₀ +
        (p0 x * ((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹) • b₁ +
        (p0 x * ((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹) • b₂ := funext hX1
    rw [hfun]
    have hsum_fd : HasFDerivAt (fun x => p1 x + p2 x) (p1 + p2) tanhWitnessPoint :=
      (p1.hasFDerivAt (x := tanhWitnessPoint)).add (p2.hasFDerivAt (x := tanhWitnessPoint))
    have ha := ((hasDerivAt_tanh' (p1 tanhWitnessPoint + p2 tanhWitnessPoint)).comp_hasFDerivAt
      tanhWitnessPoint hsum_fd).smul_const b₀
    have hb := (p0.hasFDerivAt.mul
      ((hasDerivAt_sechSq (p1 tanhWitnessPoint + p2 tanhWitnessPoint)).comp_hasFDerivAt
        tanhWitnessPoint hsum_fd)).smul_const b₁
    have hc := (p0.hasFDerivAt.mul
      ((hasDerivAt_sechSq (p1 tanhWitnessPoint + p2 tanhWitnessPoint)).comp_hasFDerivAt
        tanhWitnessPoint hsum_fd)).smul_const b₂
    have htot : HasFDerivAt (fun x => Real.tanh (p1 x + p2 x) • b₀ +
        (p0 x * ((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹) • b₁ +
        (p0 x * ((Real.cosh (p1 x + p2 x)) ^ 2)⁻¹) • b₂) _ tanhWitnessPoint := (ha.add hb).add hc
    rw [htot.fderiv]
    simp only [p0, p1, p2, Function.comp_apply, ht0, ht1, ht2, zero_add, htanh_v, hsech_v,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ext i; fin_cases i <;> simp [b₀, b₁, b₂] <;> ring
  -- Evaluate [X₀, X₁](θ₀) = (0, -5/4, -3/4)
  have hbrX : lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁)
      tanhWitnessPoint = (-(5 / 4 : ℝ)) • b₁ + (-(3 / 4 : ℝ)) • b₂ := by
    rw [lieBracket, hX0_0, hX1_0, hDX1 b₁, hDX0]
    ext i; fin_cases i <;> simp [b₀, b₁, b₂] <;> norm_num
  have hDq_brX : fderiv ℝ q tanhWitnessPoint
      (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁)
        tanhWitnessPoint) = 0 := by
    rw [hDq_0, hbrX]; simp [b₁, b₂]
  have hDq_PVX : fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint
        (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁)
          tanhWitnessPoint)) = 9 / 13 := by
    rw [hDq_0, hPV_eq, hbrX]
    simp only [b₁, b₂, v₀, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    norm_num
  -- Squared-loss gradients: -∇ℓ₁(Φ(θ₀)) = e₀, -∇ℓ₂(Φ(θ₀)) = e₁
  have hℓ1_C2 : ContDiff ℝ 2 ℓ₁ := by
    have : ℓ₁ = fun y => (2⁻¹ : ℝ) * (y0 y - 1) ^ 2 := rfl
    rw [this]; exact contDiff_const.mul ((y0.contDiff.sub contDiff_const).pow 2)
  have hℓ2_C2 : ContDiff ℝ 2 ℓ₂ := by
    have : ℓ₂ = fun y => (2⁻¹ : ℝ) * (y1 y - 3 / 2) ^ 2 := rfl
    rw [this]; exact contDiff_const.mul ((y1.contDiff.sub contDiff_const).pow 2)
  have hgℓ1 : ∀ y, -gradient ℓ₁ y = (1 - y 0) • e₀ := by
    intro y
    have hfd : HasFDerivAt ℓ₁ ((y0 y - 1) • y0) y := by
      have h := (y0.hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) y)).pow 2
      exact (h.const_mul (2⁻¹ : ℝ)).congr_fderiv (by ext w; simp [y0]; ring)
    apply ext_inner_right ℝ; intro w
    rw [inner_neg_left]
    have h1 : inner ℝ (gradient ℓ₁ y) w = fderiv ℝ ℓ₁ y w := by
      have hf := hasGradientAt_iff_hasFDerivAt.mp (hℓ1_C2.differentiable (by norm_num) y).hasGradientAt
      have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L w) hf.fderiv
      simpa only [InnerProductSpace.toDual_apply_apply] using this.symm
    rw [h1, hfd.fderiv]
    simp only [e₀, y0, ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.inner_apply,
      PiLp.smul_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hgℓ2 : ∀ y, -gradient ℓ₂ y = (3 / 2 - y 1) • e₁ := by
    intro y
    have hfd : HasFDerivAt ℓ₂ ((y1 y - 3 / 2) • y1) y := by
      have h := (y1.hasFDerivAt.sub (hasFDerivAt_const (3 / 2 : ℝ) y)).pow 2
      exact (h.const_mul (2⁻¹ : ℝ)).congr_fderiv (by ext w; simp [y1]; ring)
    apply ext_inner_right ℝ; intro w
    rw [inner_neg_left]
    have h1 : inner ℝ (gradient ℓ₂ y) w = fderiv ℝ ℓ₂ y w := by
      have hf := hasGradientAt_iff_hasFDerivAt.mp (hℓ2_C2.differentiable (by norm_num) y).hasGradientAt
      have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L w) hf.fderiv
      simpa only [InnerProductSpace.toDual_apply_apply] using this.symm
    rw [h1, hfd.fderiv]
    simp only [e₁, y1, ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.inner_apply,
      PiLp.smul_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hu1_0 : -gradient ℓ₁ (tanhWitnessPhi tanhWitnessPoint) = e₀ := by
    rw [hgℓ1]; simp [tanhWitnessPhi, ht1, htanh0]
  have hu2_0 : -gradient ℓ₂ (tanhWitnessPhi tanhWitnessPoint) = e₁ := by
    rw [hgℓ2]; simp [tanhWitnessPhi, ht0, ht1, ht2, htanh_v]; norm_num
  have hF1_eq : F₁ = fun x => (1 - tanhWitnessPhi x 0) • horizField tanhWitnessPhi e₀ x := by
    funext x
    change lossGradField tanhWitnessPhi ℓ₁ x = _
    rw [lossGradField_eq_horizField (hdiff x) (hℓ1_C2.differentiable (by norm_num) _),
      hgℓ1, horizField_smul_left (hdiff x)]
  have hF2_eq : F₂ = fun x => (3 / 2 - tanhWitnessPhi x 1) • horizField tanhWitnessPhi e₁ x := by
    funext x
    change lossGradField tanhWitnessPhi ℓ₂ x = _
    rw [lossGradField_eq_horizField (hdiff x) (hℓ2_C2.differentiable (by norm_num) _),
      hgℓ2, horizField_smul_left (hdiff x)]
  have hF1_0 : F₁ tanhWitnessPoint = b₁ := by
    rw [hF1_eq]; simp [tanhWitnessPhi, ht1, htanh0, hX0_0]
  have hF2_0 : F₂ tanhWitnessPoint = (2⁻¹ : ℝ) • b₀ + (3 / 4 : ℝ) • b₁ + (3 / 4 : ℝ) • b₂ := by
    rw [hF2_eq]; simp [tanhWitnessPhi, ht0, ht1, ht2, htanh_v, hX1_0]; norm_num
  have hDF1_0 : ∀ w, fderiv ℝ F₁ tanhWitnessPoint w =
      fderiv ℝ (horizField tanhWitnessPhi e₀) tanhWitnessPoint w -
        (w 1) • b₁ := by
    intro w
    rw [hF1_eq]
    have hcoeff : HasFDerivAt (fun x => 1 - tanhWitnessPhi x 0)
        (-(y0.comp (fderiv ℝ tanhWitnessPhi tanhWitnessPoint))) tanhWitnessPoint :=
      (hasFDerivAt_const (1 : ℝ) tanhWitnessPoint).sub
        (y0.hasFDerivAt.comp tanhWitnessPoint (hdiff tanhWitnessPoint).hasFDerivAt) |>.congr_fderiv
        (by ext z; simp)
    have htot : HasFDerivAt (fun x => (1 - tanhWitnessPhi x 0) • horizField tanhWitnessPhi e₀ x)
        _ tanhWitnessPoint := hcoeff.smul (differentiableAt_horizField e₀ (hC2.contDiffAt)).hasFDerivAt
    rw [htot.fderiv]
    have hphi0 : tanhWitnessPhi tanhWitnessPoint 0 = 0 := by simp [tanhWitnessPhi, ht1, htanh0]
    have hjac0 : fderiv ℝ tanhWitnessPhi tanhWitnessPoint w 0 = w 1 := by
      have := inner_horizField_eq_inner_fderiv e₀ (hdiff tanhWitnessPoint) w
      rw [hX0_0] at this
      simp only [b₁, e₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Fin.sum_univ_three] at this
      linarith
    simp only [hphi0, sub_zero, one_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, y0,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hjac0, hX0_0]
    rw [neg_smul, sub_eq_add_neg]
  have hDF2_0 : ∀ w, fderiv ℝ F₂ tanhWitnessPoint w =
      fderiv ℝ (horizField tanhWitnessPhi e₁) tanhWitnessPoint w -
        ((2⁻¹ : ℝ) * w 0 + (3 / 4 : ℝ) * w 1 + (3 / 4 : ℝ) * w 2) •
          ((2⁻¹ : ℝ) • b₀ + (3 / 4 : ℝ) • b₁ + (3 / 4 : ℝ) • b₂) := by
    intro w
    rw [hF2_eq]
    have hcoeff : HasFDerivAt (fun x => 3 / 2 - tanhWitnessPhi x 1)
        (-(y1.comp (fderiv ℝ tanhWitnessPhi tanhWitnessPoint))) tanhWitnessPoint :=
      (hasFDerivAt_const (3 / 2 : ℝ) tanhWitnessPoint).sub
        (y1.hasFDerivAt.comp tanhWitnessPoint (hdiff tanhWitnessPoint).hasFDerivAt) |>.congr_fderiv
        (by ext z; simp)
    have htot : HasFDerivAt (fun x => (3 / 2 - tanhWitnessPhi x 1) • horizField tanhWitnessPhi e₁ x)
        _ tanhWitnessPoint := hcoeff.smul (differentiableAt_horizField e₁ (hC2.contDiffAt)).hasFDerivAt
    rw [htot.fderiv]
    have hphi1 : tanhWitnessPhi tanhWitnessPoint 1 = (2⁻¹ : ℝ) := by
      simp [tanhWitnessPhi, ht0, ht1, ht2, htanh_v]
    have hjac1 : fderiv ℝ tanhWitnessPhi tanhWitnessPoint w 1 =
        (2⁻¹ : ℝ) * w 0 + (3 / 4 : ℝ) * w 1 + (3 / 4 : ℝ) * w 2 := by
      have := inner_horizField_eq_inner_fderiv e₁ (hdiff tanhWitnessPoint) w
      rw [hX1_0] at this
      simp only [b₀, b₁, b₂, e₁, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Fin.sum_univ_three] at this
      linarith
    simp only [hphi1, show (3 / 2 : ℝ) - 2⁻¹ = 1 by norm_num, one_smul,
      ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, y1, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, hjac1, hX1_0]
    rw [neg_smul, sub_eq_add_neg]
  have hDq_brF : fderiv ℝ q tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint) = -(3 / 4 : ℝ) := by
    have h1 := hDF2_0 b₁
    have h2 := hDF1_0 ((2⁻¹ : ℝ) • b₀ + (3 / 4 : ℝ) • b₁ + (3 / 4 : ℝ) • b₂)
    rw [lieBracket, hF1_0, hF2_0, h1, h2, hDX1 b₁,
      hDX0 ((2⁻¹ : ℝ) • b₀ + (3 / 4 : ℝ) • b₁ + (3 / 4 : ℝ) • b₂), hDq_0]
    have hb00 : b₀ 0 = 1 := rfl
    have hb10 : b₁ 0 = 0 := rfl
    have hb11 : b₁ 1 = 1 := rfl
    have hb12 : b₁ 2 = 0 := rfl
    have hb20 : b₂ 0 = 0 := rfl
    have hb01 : b₀ 1 = 0 := rfl
    have hb02 : b₀ 2 = 0 := rfl
    have hb21 : b₂ 1 = 0 := rfl
    have hb22 : b₂ 2 = 1 := rfl
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21, hb22]
    norm_num
  have hPV_F_eq : vertProj tanhWitnessPhi tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint) =
      -(2 : ℝ) • vertCouplingMinus tanhWitnessPhi tanhWitnessPoint
        (-gradient ℓ₁ (tanhWitnessPhi tanhWitnessPoint))
        (-gradient ℓ₂ (tanhWitnessPhi tanhWitnessPoint)) :=
    lossGradField_vertProj_lieBracket hC2.contDiffAt hℓ1_C2.contDiffAt hℓ2_C2.contDiffAt
  have hDq_PVF : fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint)) = 9 / 13 := by
    rw [hPV_F_eq, hu1_0, hu2_0, ← vertProj_lieBracket_horizField, hDq_PVX]
  have hcoeff : holonomyCoeff tanhWitnessPhi tanhWitnessPoint e₀ e₀
      (-gradient ℓ₁ (tanhWitnessPhi tanhWitnessPoint))
      (-gradient ℓ₂ (tanhWitnessPhi tanhWitnessPoint)) = 9 / 13 := by
    have hmem : vertCouplingMinus tanhWitnessPhi tanhWitnessPoint e₀ e₁ ∈
        vertSpace tanhWitnessPhi tanhWitnessPoint :=
      (vertSpace tanhWitnessPhi tanhWitnessPoint).smul_mem _
        ((vertSpace tanhWitnessPhi tanhWitnessPoint).sub_mem
          (vertProj_mem_vertSpace _ _ _) (vertProj_mem_vertSpace _ _ _))
    rw [hu1_0, hu2_0, ← hDq_PVX, vertProj_lieBracket_horizField, map_smul,
      fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hC2.contDiffAt e₀ e₀ hmem,
      smul_eq_mul, real_inner_comm]
    unfold holonomyCoeff
    ring
  exact ⟨hC2, hv0_mem, hDq_brX, hDq_PVX, hDq_brF, hDq_PVF, hcoeff⟩

/-! ### Part 6: Flagship A35 Stage 2 — Uniform Finite-Epoch `O(h⁵ / N)` Remainder Bound -/

/-- Explicit Stage 2 remainder constant `C(M, L₁, L₂, G₁, G₂)` (independent of `N`, `h`, `r`). -/
noncomputable def stage2Const (M L₁ L₂ G₁ G₂ : ℝ) : ℝ :=
  let eL := Real.exp L₁
  let K₁ := 2 * M * eL
  let Kw1 := 2 * L₁ * M * (1 + eL)
  let K2 := 2 * (L₁ ^ 2 * M + L₂ * M ^ 2)
  let Kz_mid := L₁ * Kw1 + L₂ * M * K₁
  let Kw_post := eL * (2 * L₁ * M * (2 + eL))
  let Kz_post := (L₁ + L₂ * M) * Kw_post
  let Kz := 2 * K2 + Kz_mid + Kz_post
  let Kf := G₁ * Kz + G₂ * M * Kw_post
  (2 / 3 : ℝ) * (2 * G₁ * L₁ * M) ^ 2 + 8 * Kf ^ 2

lemma stage2Const_nonneg (M L₁ L₂ G₁ G₂ : ℝ) : 0 ≤ stage2Const M L₁ L₂ G₁ G₂ := by
  unfold stage2Const
  positivity

/-- 1st-order Taylor remainder Lipschitz bound on an open ball (no `C³` or integrals needed). -/
private lemma taylor1_rem_lip_on_ball
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {θ₀ x y : E} {r L₂ : ℝ}
    (hL₂ : 0 ≤ L₂)
    (hx : x ∈ Metric.ball θ₀ r) (hy : y ∈ Metric.ball θ₀ r)
    (hdiff : ∀ z ∈ Metric.ball θ₀ r, DifferentiableAt ℝ f z)
    (hlip : ∀ z₁ ∈ Metric.ball θ₀ r, ∀ z₂ ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ ≤ L₂ * ‖z₁ - z₂‖) :
    ‖(f x - f θ₀ - fderiv ℝ f θ₀ (x - θ₀)) - (f y - f θ₀ - fderiv ℝ f θ₀ (y - θ₀))‖ ≤
      L₂ * max ‖x - θ₀‖ ‖y - θ₀‖ * ‖x - y‖ := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg (x - θ₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
  let ρ : ℝ := max ‖x - θ₀‖ ‖y - θ₀‖
  have hρ_lt : ρ < r := max_lt
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hsub : Metric.closedBall θ₀ ρ ⊆ Metric.ball θ₀ r :=
    Metric.closedBall_subset_ball hρ_lt
  let φ : E → G := fun z => f z - f θ₀ - fderiv ℝ f θ₀ (z - θ₀)
  have hφ_diff : ∀ z ∈ Metric.closedBall θ₀ ρ, DifferentiableAt ℝ φ z := by
    intro z hz
    exact ((hdiff z (hsub hz)).sub_const (f θ₀)).sub
      ((fderiv ℝ f θ₀).differentiableAt.comp z (differentiableAt_id.sub_const θ₀))
  have hφ_bound : ∀ z ∈ Metric.closedBall θ₀ ρ, ‖fderiv ℝ φ z‖ ≤ L₂ * ρ := by
    intro z hz
    have hfd : HasFDerivAt φ (fderiv ℝ f z - fderiv ℝ f θ₀) z := by
      have h1 := (hdiff z (hsub hz)).hasFDerivAt.sub_const (f θ₀)
      have h2 := (fderiv ℝ f θ₀).hasFDerivAt.comp z (hasFDerivAt_id z |>.sub_const θ₀)
      exact (h1.sub h2).congr_fderiv (by ext v; simp)
    rw [hfd.fderiv]
    have hz_norm : ‖z - θ₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact (hlip z (hsub hz) θ₀ hθ₀).trans (mul_le_mul_of_nonneg_left hz_norm hL₂)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hφ_diff hφ_bound
    (convex_closedBall θ₀ ρ)
    (by simp [Metric.mem_closedBall, dist_eq_norm, ρ])
    (by simp [Metric.mem_closedBall, dist_eq_norm, ρ])

private lemma taylor1_rem_norm_on_ball
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {θ₀ x : E} {r L₂ : ℝ}
    (hL₂ : 0 ≤ L₂)
    (hx : x ∈ Metric.ball θ₀ r)
    (hdiff : ∀ z ∈ Metric.ball θ₀ r, DifferentiableAt ℝ f z)
    (hlip : ∀ z₁ ∈ Metric.ball θ₀ r, ∀ z₂ ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ ≤ L₂ * ‖z₁ - z₂‖) :
    ‖f x - f θ₀ - fderiv ℝ f θ₀ (x - θ₀)‖ ≤ L₂ * ‖x - θ₀‖ ^ 2 := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg (x - θ₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have h := taylor1_rem_lip_on_ball hL₂ hx (Metric.mem_ball_self hr) hdiff hlip
  simpa [sub_self, map_zero, max_eq_left (norm_nonneg (x - θ₀)), sq, mul_assoc] using h

private lemma lip_on_ball_of_norm_fderiv_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {θ₀ x y : E} {r L₁ : ℝ}
    (hx : x ∈ Metric.ball θ₀ r) (hy : y ∈ Metric.ball θ₀ r)
    (hdiff : ∀ z ∈ Metric.ball θ₀ r, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ Metric.ball θ₀ r, ‖fderiv ℝ f z‖ ≤ L₁) :
    ‖f x - f y‖ ≤ L₁ * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hb (convex_ball θ₀ r) hy hx

/-- Indexed partial Euler epoch trajectory `x_0, ..., x_N` for permutation `π ∈ S_N`. -/
private def eulerIter {E : Type*} [Add E] [SMul ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 =>
      if hk : k < N then
        eulerIter Fs π η θ₀ k + η • Fs (π ⟨k, hk⟩) (eulerIter Fs π η θ₀ k)
      else eulerIter Fs π η θ₀ k

private lemma eulerIter_eq_eulerEpoch_drop {E : Type*} [Add E] [SMul ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) :
    ∀ k : ℕ, k ≤ N →
      eulerEpoch ((permFields Fs π).drop k) η (eulerIter Fs π η θ₀ k) =
        eulerEpoch (permFields Fs π) η θ₀
  | 0, _ => by simp [eulerIter]
  | k + 1, hk => by
      have hlt : k < N := Nat.lt_of_succ_le hk
      have hlen : k < (permFields Fs π).length := by simpa [permFields] using hlt
      have hdrop : (permFields Fs π).drop k =
          (permFields Fs π)[k]'hlen :: (permFields Fs π).drop (k + 1) :=
        List.drop_eq_getElem_cons hlen
      have ih := eulerIter_eq_eulerEpoch_drop Fs π η θ₀ k (Nat.le_of_lt hlt)
      rw [hdrop, eulerEpoch, eulerStep] at ih
      simpa [eulerIter, hlt, permFields] using ih

private lemma eulerIter_N_eq_eulerEpoch {E : Type*} [Add E] [SMul ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) :
    eulerIter Fs π η θ₀ N = eulerEpoch (permFields Fs π) η θ₀ := by
  have h := eulerIter_eq_eulerEpoch_drop Fs π η θ₀ N le_rfl
  have hdrop : (permFields Fs π).drop N = [] := by
    rw [List.drop_eq_nil_iff]; simp [permFields]
  rw [hdrop, eulerEpoch] at h
  exact h

/-- 1st-order base-point sum `s_k = η ∑_{a < k} F_{π(a)}(θ₀)`. -/
private noncomputable def eulerS1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) (k : ℕ) : E :=
  η • ∑ a : Fin N, if (a : ℕ) < k then Fs (π a) θ₀ else 0

/-- 2nd-order ordered cross-derivative sum `c_{2,k} = η² ∑_{a < c < k} DF_{π(c)}(θ₀)[F_{π(a)}(θ₀)]`. -/
private noncomputable def eulerC2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) (k : ℕ) : E :=
  (η ^ 2) • ∑ a : Fin N, ∑ c : Fin N,
    if (a : ℕ) < (c : ℕ) ∧ (c : ℕ) < k then fderiv ℝ (Fs (π c)) θ₀ (Fs (π a) θ₀) else 0

private lemma eulerS1_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) :
    eulerS1 Fs π η θ₀ 0 = 0 := by simp [eulerS1]

private lemma eulerS1_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) {k : ℕ} (hk : k < N) :
    eulerS1 Fs π η θ₀ (k + 1) = eulerS1 Fs π η θ₀ k + η • Fs (π ⟨k, hk⟩) θ₀ := by
  unfold eulerS1
  rw [← smul_add]
  congr 1
  have hsplit : ∀ a : Fin N,
      (if (a : ℕ) < k + 1 then Fs (π a) θ₀ else 0) =
      (if (a : ℕ) < k then Fs (π a) θ₀ else 0) + (if a = ⟨k, hk⟩ then Fs (π a) θ₀ else 0) := by
    intro a
    by_cases hlt : (a : ℕ) < k
    · have hne : a ≠ ⟨k, hk⟩ := fun h => by rw [h] at hlt; exact lt_irrefl k hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : (a : ℕ) = k
      · have ha : a = ⟨k, hk⟩ := Fin.ext heq
        simp [ha]
      · have hne : a ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ (a : ℕ) < k + 1 := by omega
        simp [hlt, hne, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

private lemma eulerC2_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) :
    eulerC2 Fs π η θ₀ 0 = 0 := by simp [eulerC2]

private lemma eulerC2_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) {k : ℕ} (hk : k < N) :
    eulerC2 Fs π η θ₀ (k + 1) =
      eulerC2 Fs π η θ₀ k + η • fderiv ℝ (Fs (π ⟨k, hk⟩)) θ₀ (eulerS1 Fs π η θ₀ k) := by
  unfold eulerC2 eulerS1
  rw [map_smul, smul_smul, ← sq, ← smul_add, map_sum]
  congr 1
  have hsplit : ∀ a c : Fin N,
      (if (a : ℕ) < (c : ℕ) ∧ (c : ℕ) < k + 1 then fderiv ℝ (Fs (π c)) θ₀ (Fs (π a) θ₀) else 0) =
      (if (a : ℕ) < (c : ℕ) ∧ (c : ℕ) < k then fderiv ℝ (Fs (π c)) θ₀ (Fs (π a) θ₀) else 0) +
      (if c = ⟨k, hk⟩ then if (a : ℕ) < k then fderiv ℝ (Fs (π c)) θ₀ (Fs (π a) θ₀) else 0 else 0) := by
    intro a c
    by_cases hck : (c : ℕ) < k
    · have hne : c ≠ ⟨k, hk⟩ := fun h => by rw [h] at hck; exact lt_irrefl k hck
      simp [hck, Nat.lt_succ_of_lt hck, hne]
    · by_cases heq : (c : ℕ) = k
      · have hc : c = ⟨k, hk⟩ := Fin.ext heq
        simp [hc]
      · have hne : c ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ (c : ℕ) < k + 1 := by omega
        simp [hck, hne, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : (a : ℕ) < k <;> simp [ha]

private lemma eulerS1_N_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) :
    eulerS1 Fs π η θ₀ N = η • ∑ i : Fin N, Fs i θ₀ := by
  unfold eulerS1
  congr 1
  calc ∑ a : Fin N, (if (a : ℕ) < N then Fs (π a) θ₀ else 0)
      = ∑ a : Fin N, Fs (π a) θ₀ := Finset.sum_congr rfl fun a _ => by simp [a.isLt]
    _ = ∑ i : Fin N, Fs i θ₀ := Equiv.sum_comp π (fun i => Fs i θ₀)

private lemma eulerS1_swap_eq_of_le_or_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E)
    {p q : Fin N} (hpq : p < q) {k : ℕ} (hk : k ≤ (p : ℕ) ∨ (q : ℕ) < k) :
    eulerS1 Fs ((Equiv.swap p q).trans π) η θ₀ k = eulerS1 Fs π η θ₀ k := by
  unfold eulerS1
  congr 1
  rcases hk with hle | hgt
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : ℕ) < k
    · have hne_p : a ≠ p := fun h => by rw [h] at ha; omega
      have hne_q : a ≠ q := fun h => by rw [h] at ha; omega
      simp [ha, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
    · simp [ha]
  · calc ∑ a : Fin N, (if (a : ℕ) < k then Fs (π (Equiv.swap p q a)) θ₀ else 0)
        = ∑ a : Fin N, (if (Equiv.swap p q a : ℕ) < k then Fs (π (Equiv.swap p q a)) θ₀ else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h1 : a = p
          · rw [h1]; have hp' : (p : ℕ) < k := lt_trans hpq hgt; simp [hp', hgt]
          · by_cases h2 : a = q
            · rw [h2]; have hp' : (p : ℕ) < k := lt_trans hpq hgt; simp [hp', hgt]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      _ = ∑ a : Fin N, (if (a : ℕ) < k then Fs (π a) θ₀ else 0) :=
          Equiv.sum_comp (Equiv.swap p q) (fun a => if (a : ℕ) < k then Fs (π a) θ₀ else 0)

private lemma eulerS1_swap_sub_mid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E)
    {p q : Fin N} (hpq : p < q) {k : ℕ} (h1 : (p : ℕ) < k) (h2 : k ≤ (q : ℕ)) :
    eulerS1 Fs ((Equiv.swap p q).trans π) η θ₀ k - eulerS1 Fs π η θ₀ k =
      η • (Fs (π q) θ₀ - Fs (π p) θ₀) := by
  unfold eulerS1
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have hterm : ∀ a : Fin N,
      (if (a : ℕ) < k then Fs (π (Equiv.swap p q a)) θ₀ else 0) -
        (if (a : ℕ) < k then Fs (π a) θ₀ else 0) =
      if a = p then Fs (π q) θ₀ - Fs (π p) θ₀ else 0 := by
    intro a
    by_cases hap : a = p
    · rw [hap]; simp [h1]
    · by_cases haq : a = q
      · rw [haq]; have hnot : ¬ (q : ℕ) < k := not_lt.mpr h2; simp [hnot, ne_of_gt hpq]
      · simp [Equiv.swap_apply_of_ne_of_ne hap haq, hap]
  calc ∑ a : Fin N, ((if (a : ℕ) < k then Fs (π (Equiv.swap p q a)) θ₀ else 0) -
        (if (a : ℕ) < k then Fs (π a) θ₀ else 0))
      = ∑ a : Fin N, if a = p then Fs (π q) θ₀ - Fs (π p) θ₀ else 0 :=
        Finset.sum_congr rfl fun a _ => hterm a
    _ = Fs (π q) θ₀ - Fs (π p) θ₀ := by simp

private lemma eulerC2_N_sub_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Fs : Fin N → E → E) (π : Equiv.Perm (Fin N)) (η : ℝ) (θ₀ : E) :
    eulerC2 Fs π η θ₀ N - eulerC2 Fs (revOrder π) η θ₀ N =
      (η ^ 2) • ∑ a : Fin N, ∑ c : Fin N,
        if a < c then lieBracket (Fs (π a)) (Fs (π c)) θ₀ else 0 := by
  unfold eulerC2
  rw [← smul_sub]
  congr 1
  have hrev_eq :
      (∑ a : Fin N, ∑ c : Fin N,
        if (a : ℕ) < (c : ℕ) ∧ (c : ℕ) < N then
          fderiv ℝ (Fs (revOrder π c)) θ₀ (Fs (revOrder π a) θ₀)
        else 0) =
      ∑ a : Fin N, ∑ c : Fin N,
        if a < c then fderiv ℝ (Fs (π a)) θ₀ (Fs (π c) θ₀) else 0 := by
    calc ∑ a : Fin N, ∑ c : Fin N,
            (if (a : ℕ) < (c : ℕ) ∧ (c : ℕ) < N then
              fderiv ℝ (Fs (revOrder π c)) θ₀ (Fs (revOrder π a) θ₀) else 0)
        = ∑ a : Fin N, ∑ c : Fin N,
            (if a < c then fderiv ℝ (Fs (π c.rev)) θ₀ (Fs (π a.rev) θ₀) else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          simp only [c.isLt, and_true, revOrder, Equiv.trans_apply, Fin.revPerm_apply]; rfl
      _ = ∑ c' : Fin N, ∑ a' : Fin N,
            (if c'.rev < a'.rev then fderiv ℝ (Fs (π a')) θ₀ (Fs (π c') θ₀) else 0) := by
          calc _ = ∑ c' : Fin N, ∑ c : Fin N,
                (if c'.rev < c then fderiv ℝ (Fs (π c.rev)) θ₀ (Fs (π c'.rev.rev) θ₀) else 0) :=
              (Equiv.sum_comp Fin.revPerm _).symm
            _ = ∑ c' : Fin N, ∑ a' : Fin N,
                (if c'.rev < a'.rev then fderiv ℝ (Fs (π a')) θ₀ (Fs (π c') θ₀) else 0) := by
              refine Finset.sum_congr rfl fun c' _ => ?_
              simpa [Fin.revPerm_apply, Fin.rev_rev] using
                (Equiv.sum_comp Fin.revPerm (fun c : Fin N =>
                  if c'.rev < c then fderiv ℝ (Fs (π c.rev)) θ₀ (Fs (π c') θ₀) else 0)).symm
      _ = ∑ a' : Fin N, ∑ c' : Fin N,
            (if a' < c' then fderiv ℝ (Fs (π a')) θ₀ (Fs (π c') θ₀) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
          simp [Fin.rev_lt_rev]
  have hf_eq :
      (∑ a : Fin N, ∑ c : Fin N,
        if (a : ℕ) < (c : ℕ) ∧ (c : ℕ) < N then
          fderiv ℝ (Fs (π c)) θ₀ (Fs (π a) θ₀)
        else 0) =
      ∑ a : Fin N, ∑ c : Fin N,
        if a < c then fderiv ℝ (Fs (π c)) θ₀ (Fs (π a) θ₀) else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [c.isLt, and_true]; rfl
  rw [hf_eq, hrev_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hac : a < c
  · simp [hac, lieBracket]
  · simp [hac]

private lemma one_add_le_exp_mul {a η : ℝ} : 1 + a * η ≤ Real.exp (a * η) := by
  linarith [Real.add_one_le_exp (a * η)]

set_option maxHeartbeats 1200000 in
/-- **Theorem 8 (Flagship A35 Stage 2 — Quantitative Finite-Epoch Remainder Bound)**:
For ANY `N ≥ 1`, ANY `C²` vector fields `Fs : Fin N → E → E` and observable `g : E → ℝ` with uniform
bounds `(M, L₁, L₂, G₁, G₂)` on `Metric.ball θ₀ r` (`r > 0`), and ANY `0 < h ≤ min 1 (r / (M + 1))`
with `η = h / N`, setting `bij i j = Dg(θ₀) [Fs i, Fs j](θ₀)` and
`Δ π = g(θ_π(η)) - g(θ_{π^R}(η))`:
`|𝔼_π[Δ π²] - (h⁴ / (3 N⁴)) (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)| ≤ stage2Const * (h⁵ / N)`. -/
theorem euler_epoch_transposition_remainder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {Fs : Fin N → E → E} {g : E → ℝ} {θ₀ : E}
    {r M L₁ L₂ G₁ G₂ h : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hh_pos : 0 < h) (hh_le : h ≤ min 1 (r / (M + 1)))
    (hF_diff : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (Fs i) x)
    (hF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖Fs i x‖ ≤ M)
    (hDF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (Fs i) x‖ ≤ L₁)
    (hDF_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (Fs i) x - fderiv ℝ (Fs i) y‖ ≤ L₂ * ‖x - y‖)
    (hg_diff : ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ g x)
    (hDg_bd : ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ g x‖ ≤ G₁)
    (hDg_lip : ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ G₂ * ‖x - y‖) :
    let η := h / (N : ℝ)
    let bij : Fin N → Fin N → ℝ := fun i j => fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀)
    let Δ : Equiv.Perm (Fin N) → ℝ := fun π =>
      g (eulerEpoch (permFields Fs π) η θ₀) - g (eulerEpoch (permFields Fs (revOrder π)) η θ₀)
    |permUnifExpect N (fun π => (Δ π) ^ 2) -
      (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))| ≤
      stage2Const M L₁ L₂ G₁ G₂ * (h ^ 5 / (N : ℝ)) := by
  intro η bij Δ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hη_pos : 0 < η := div_pos hh_pos hN_pos
  have hNη : (N : ℝ) * η = h := mul_div_cancel₀ h hN_ne
  have hh_one : h ≤ 1 := hh_le.trans (min_le_left _ _)
  have hh_r : h ≤ r / (M + 1) := hh_le.trans (min_le_right _ _)
  have hMh_lt : M * h < r := by
    have h1 : M * h ≤ M * (r / (M + 1)) := mul_le_mul_of_nonneg_left hh_r hM
    have h2 : M * (r / (M + 1)) < r := by
      have hMp : 0 < M + 1 := by linarith
      have : M * r < (M + 1) * r := by nlinarith
      rw [mul_div_assoc', div_lt_iff₀ hMp]
      linarith
    linarith
  have hη_le_h : η ≤ h := by
    have : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_self hh_pos.le this
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
  -- Abbreviations for trajectory pieces
  let X : Equiv.Perm (Fin N) → ℕ → E := fun π k => eulerIter Fs π η θ₀ k
  let S1 : Equiv.Perm (Fin N) → ℕ → E := fun π k => eulerS1 Fs π η θ₀ k
  let C2 : Equiv.Perm (Fin N) → ℕ → E := fun π k => eulerC2 Fs π η θ₀ k
  let W : Equiv.Perm (Fin N) → ℕ → E := fun π k => X π k - θ₀ - S1 π k
  let Z : Equiv.Perm (Fin N) → ℕ → E := fun π k => W π k - C2 π k
  let rem : Fin N → E → E := fun i d => Fs i (θ₀ + d) - Fs i θ₀ - fderiv ℝ (Fs i) θ₀ d
  let H : E → ℝ := fun x => g x - g θ₀ - fderiv ℝ g θ₀ (x - θ₀)
  have hF_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖Fs i x - Fs i y‖ ≤ L₁ * ‖x - y‖ :=
    fun i x hx y hy => lip_on_ball_of_norm_fderiv_le hx hy (hF_diff i) (hDF_bd i)
  have hrem_norm : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r,
      ‖rem i (x - θ₀)‖ ≤ L₂ * ‖x - θ₀‖ ^ 2 := by
    intro i x hx
    simpa [rem] using taylor1_rem_norm_on_ball hL₂ hx (hF_diff i) (hDF_lip i)
  have hrem_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖rem i (x - θ₀) - rem i (y - θ₀)‖ ≤ L₂ * max ‖x - θ₀‖ ‖y - θ₀‖ * ‖x - y‖ := by
    intro i x hx y hy
    simpa [rem] using taylor1_rem_lip_on_ball hL₂ hx hy (hF_diff i) (hDF_lip i)
  have hH_lip : ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      |H x - H y| ≤ G₂ * max ‖x - θ₀‖ ‖y - θ₀‖ * ‖x - y‖ := by
    intro x hx y hy
    simpa [H, Real.norm_eq_abs] using taylor1_rem_lip_on_ball hG₂ hx hy hg_diff hDg_lip
  -- Step 1: Uniform bounds on X, W for every permutation π and k ≤ N
  have hX_norm : ∀ π k, k ≤ N → ‖X π k - θ₀‖ ≤ (k : ℝ) * η * M := by
    intro π k hk
    induction k with
    | zero => simp [X, eulerIter]
    | succ k ih =>
        have hlt : k < N := Nat.lt_of_succ_le hk
        have hprev := ih (Nat.le_of_lt hlt)
        have hxk_lt : ‖X π k - θ₀‖ < r := by
          have hkη : (k : ℝ) * η ≤ h := by
            have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt hlt)
            nlinarith
          nlinarith
        have hxk_mem : X π k ∈ Metric.ball θ₀ r := by
          simpa [Metric.mem_ball, dist_eq_norm] using hxk_lt
        have hstep : X π (k + 1) - θ₀ = (X π k - θ₀) + η • Fs (π ⟨k, hlt⟩) (X π k) := by
          have hx1 : X π (k + 1) = X π k + η • Fs (π ⟨k, hlt⟩) (X π k) := by
            simp only [X]; rw [eulerIter]; simp only [hlt, ↓reduceDIte]
          rw [hx1]; abel
        rw [hstep]
        calc ‖(X π k - θ₀) + η • Fs (π ⟨k, hlt⟩) (X π k)‖
            ≤ ‖X π k - θ₀‖ + ‖η • Fs (π ⟨k, hlt⟩) (X π k)‖ := norm_add_le _ _
          _ = ‖X π k - θ₀‖ + η * ‖Fs (π ⟨k, hlt⟩) (X π k)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
          _ ≤ (k : ℝ) * η * M + η * M := add_le_add hprev
              (mul_le_mul_of_nonneg_left (hF_bd _ _ hxk_mem) hη_pos.le)
          _ = ((k + 1 : ℕ) : ℝ) * η * M := by push_cast; ring
  have hX_ball : ∀ π k, k ≤ N → X π k ∈ Metric.ball θ₀ r := by
    intro π k hk
    have hkη : (k : ℝ) * η ≤ h := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      nlinarith
    have hlt : ‖X π k - θ₀‖ < r := lt_of_le_of_lt (hX_norm π k hk) (by nlinarith)
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hX_Mh : ∀ π k, k ≤ N → ‖X π k - θ₀‖ ≤ M * h := by
    intro π k hk
    have hkη : (k : ℝ) * η ≤ h := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      nlinarith
    exact (hX_norm π k hk).trans (by nlinarith)
  -- Recurrences for W and Z
  have hW_zero : ∀ π, W π 0 = 0 := fun π => by simp [W, X, eulerIter, S1, eulerS1_zero]
  have hW_succ : ∀ π k (hk : k < N),
      W π (k + 1) = W π k + η • (Fs (π ⟨k, hk⟩) (X π k) - Fs (π ⟨k, hk⟩) θ₀) := by
    intro π k hk
    simp only [W, X, eulerIter, hk, ↓reduceDIte, S1, eulerS1_succ Fs π η θ₀ hk]
    rw [smul_sub]; abel
  have hZ_zero : ∀ π, Z π 0 = 0 := fun π => by simp [Z, hW_zero, C2, eulerC2_zero]
  have hZ_succ : ∀ π k (hk : k < N),
      Z π (k + 1) = Z π k + η • (fderiv ℝ (Fs (π ⟨k, hk⟩)) θ₀ (W π k) +
        rem (π ⟨k, hk⟩) (X π k - θ₀)) := by
    intro π k hk
    simp only [Z, hW_succ π k hk, C2, eulerC2_succ Fs π η θ₀ hk, rem]
    have hx_eq : θ₀ + (X π k - θ₀) = X π k := by abel
    have hsplit : X π k - θ₀ = S1 π k + W π k := by simp [W]
    rw [hx_eq, hsplit, map_add]
    simp only [smul_add, smul_sub]
    abel
  have hW_norm : ∀ π k, k ≤ N → ‖W π k‖ ≤ (k : ℝ) * η * (L₁ * M * h) := by
    intro π k hk
    induction k with
    | zero => simp [hW_zero]
    | succ k ih =>
        have hlt : k < N := Nat.lt_of_succ_le hk
        rw [hW_succ π k hlt]
        calc ‖W π k + η • (Fs (π ⟨k, hlt⟩) (X π k) - Fs (π ⟨k, hlt⟩) θ₀)‖
            ≤ ‖W π k‖ + η * ‖Fs (π ⟨k, hlt⟩) (X π k) - Fs (π ⟨k, hlt⟩) θ₀‖ := by
              simpa [norm_smul, Real.norm_of_nonneg hη_pos.le] using
                norm_add_le (W π k) (η • (Fs (π ⟨k, hlt⟩) (X π k) - Fs (π ⟨k, hlt⟩) θ₀))
          _ ≤ (k : ℝ) * η * (L₁ * M * h) + η * (L₁ * ‖X π k - θ₀‖) :=
              add_le_add (ih (Nat.le_of_lt hlt))
                (mul_le_mul_of_nonneg_left (hF_lip _ _ (hX_ball π k (Nat.le_of_lt hlt)) θ₀ hθ₀) hη_pos.le)
          _ ≤ (k : ℝ) * η * (L₁ * M * h) + η * (L₁ * (M * h)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hX_Mh π k (Nat.le_of_lt hlt)) hL₁) hη_pos.le)
          _ = ((k + 1 : ℕ) : ℝ) * η * (L₁ * M * h) := by push_cast; ring
  have hW_h2 : ∀ π k, k ≤ N → ‖W π k‖ ≤ L₁ * M * h ^ 2 := by
    intro π k hk
    have hkη : (k : ℝ) * η ≤ h := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      nlinarith
    exact (hW_norm π k hk).trans (by
      have h0 : 0 ≤ L₁ * M * h := by positivity
      calc (k : ℝ) * η * (L₁ * M * h) ≤ h * (L₁ * M * h) := mul_le_mul_of_nonneg_right hkη h0
        _ = L₁ * M * h ^ 2 := by ring)
  -- Constants for transposition sensitivity
  set eL : ℝ := Real.exp L₁
  set K₁ : ℝ := 2 * M * eL
  set Kw1 : ℝ := 2 * L₁ * M * (1 + eL)
  set K2 : ℝ := 2 * (L₁ ^ 2 * M + L₂ * M ^ 2)
  set Kz_mid : ℝ := L₁ * Kw1 + L₂ * M * K₁
  set Kw_post : ℝ := eL * (2 * L₁ * M * (2 + eL))
  set Kz_post : ℝ := (L₁ + L₂ * M) * Kw_post
  set Kz : ℝ := 2 * K2 + Kz_mid + Kz_post
  set Kf : ℝ := G₁ * Kz + G₂ * M * Kw_post
  have heL_ge1 : 1 ≤ eL := Real.one_le_exp hL₁
  have hK1_nn : 0 ≤ K₁ := by positivity
  have hKw1_nn : 0 ≤ Kw1 := by positivity
  have hK2_nn : 0 ≤ K2 := by positivity
  have hKz_mid_nn : 0 ≤ Kz_mid := by positivity
  have hKw_post_nn : 0 ≤ Kw_post := by positivity
  have hKz_post_nn : 0 ≤ Kz_post := by positivity
  have hKz_nn : 0 ≤ Kz := by positivity
  have hKf_nn : 0 ≤ Kf := by positivity
  -- Helper: bound on `A_i(W_k) + rem_i(X_k - θ₀)`
  have hZterm_norm : ∀ π i k, k ≤ N →
      ‖fderiv ℝ (Fs i) θ₀ (W π k) + rem i (X π k - θ₀)‖ ≤ (L₁ ^ 2 * M + L₂ * M ^ 2) * h ^ 2 := by
    intro π i k hk
    have h1 : ‖fderiv ℝ (Fs i) θ₀ (W π k)‖ ≤ L₁ * (L₁ * M * h ^ 2) :=
      ((fderiv ℝ (Fs i) θ₀).le_opNorm (W π k)).trans
        (mul_le_mul (hDF_bd i θ₀ hθ₀) (hW_h2 π k hk) (norm_nonneg _) hL₁)
    have h2 : ‖rem i (X π k - θ₀)‖ ≤ L₂ * (M * h) ^ 2 :=
      (hrem_norm i (X π k) (hX_ball π k hk)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hX_Mh π k hk) 2) hL₂)
    calc ‖fderiv ℝ (Fs i) θ₀ (W π k) + rem i (X π k - θ₀)‖
        ≤ ‖fderiv ℝ (Fs i) θ₀ (W π k)‖ + ‖rem i (X π k - θ₀)‖ := norm_add_le _ _
      _ ≤ L₁ * (L₁ * M * h ^ 2) + L₂ * (M * h) ^ 2 := add_le_add h1 h2
      _ = (L₁ ^ 2 * M + L₂ * M ^ 2) * h ^ 2 := by ring
  -- Step 2: Transposition sensitivity of f(π) = Dg(θ₀)(Z_N(π)) + H(X_N(π))
  let f : Equiv.Perm (Fin N) → ℝ := fun π => fderiv ℝ g θ₀ (Z π N) + H (X π N)
  have hf_swap_lt : ∀ (π : Equiv.Perm (Fin N)) (p q : Fin N), p < q →
      |f ((Equiv.swap p q).trans π) - f π| ≤ Kf * (h ^ 3 / (N : ℝ)) := by
    intro π p q hpq
    set π' : Equiv.Perm (Fin N) := (Equiv.swap p q).trans π
    -- Phase 1: k ≤ p, trajectories coincide
    have hpre : ∀ k, k ≤ (p : ℕ) →
        X π' k = X π k ∧ W π' k = W π k ∧ Z π' k = Z π k := by
      intro k hk
      induction k with
      | zero => exact ⟨rfl, by rw [hW_zero, hW_zero], by rw [hZ_zero, hZ_zero]⟩
      | succ k ih =>
          have hlt : k < (p : ℕ) := Nat.lt_of_succ_le hk
          have hltN : k < N := lt_trans hlt p.isLt
          have hne_p : (⟨k, hltN⟩ : Fin N) ≠ p := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hne_q : (⟨k, hltN⟩ : Fin N) ≠ q := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; have : (p : ℕ) < (q : ℕ) := hpq; omega
          have hπk : π' ⟨k, hltN⟩ = π ⟨k, hltN⟩ := by
            simp [π', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
          obtain ⟨hX, hW, hZ⟩ := ih (Nat.le_of_lt hlt)
          refine ⟨?_, ?_, ?_⟩
          · simp [X, eulerIter, hltN, hX, hπk]
          · rw [hW_succ π' k hltN, hW_succ π k hltN, hW, hX, hπk]
          · rw [hZ_succ π' k hltN, hZ_succ π k hltN, hZ, hW, hX, hπk]
    have hpre_p := hpre (p : ℕ) le_rfl
    -- Phase 2: p + 1 ≤ k ≤ q
    have hmid_X : ∀ m : ℕ, (p : ℕ) + 1 + m ≤ (q : ℕ) →
        ‖X π' ((p : ℕ) + 1 + m) - X π ((p : ℕ) + 1 + m)‖ ≤
          2 * M * η * Real.exp (L₁ * (m : ℝ) * η) := by
      intro m hm
      induction m with
      | zero =>
          simp only [add_zero, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
          have hpN : (p : ℕ) < N := p.isLt
          have hπp : π' ⟨(p : ℕ), hpN⟩ = π q := by simp [π', Equiv.trans_apply]
          have hπp0 : π ⟨(p : ℕ), hpN⟩ = π p := by simp
          have hd : X π' ((p : ℕ) + 1) - X π ((p : ℕ) + 1) =
              η • (Fs (π q) (X π p) - Fs (π p) (X π p)) := by
            have hx1 : X π' ((p : ℕ) + 1) = X π' p + η • Fs (π' ⟨p, hpN⟩) (X π' p) := by
              simp only [X]; rw [eulerIter]; simp only [hpN, ↓reduceDIte]
            have hx2 : X π ((p : ℕ) + 1) = X π p + η • Fs (π ⟨p, hpN⟩) (X π p) := by
              simp only [X]; rw [eulerIter]; simp only [hpN, ↓reduceDIte]
            rw [hx1, hx2, hpre_p.1, hπp, hπp0, smul_sub]; abel
          rw [hd, norm_smul, Real.norm_of_nonneg hη_pos.le]
          have h2M : ‖Fs (π q) (X π p) - Fs (π p) (X π p)‖ ≤ 2 * M :=
            (norm_sub_le _ _).trans (by
              linarith [hF_bd (π q) (X π p) (hX_ball π p p.isLt.le),
                        hF_bd (π p) (X π p) (hX_ball π p p.isLt.le)])
          nlinarith
      | succ m ih =>
          set k := (p : ℕ) + 1 + m
          have hk_lt_q : k < (q : ℕ) := by omega
          have hk_lt_N : k < N := lt_trans hk_lt_q q.isLt
          have hne_p : (⟨k, hk_lt_N⟩ : Fin N) ≠ p := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hne_q : (⟨k, hk_lt_N⟩ : Fin N) ≠ q := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hπk : π' ⟨k, hk_lt_N⟩ = π ⟨k, hk_lt_N⟩ := by
            simp [π', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
          have hd : X π' (k + 1) - X π (k + 1) =
              (X π' k - X π k) + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k)) := by
            have hx1 : X π' (k + 1) = X π' k + η • Fs (π' ⟨k, hk_lt_N⟩) (X π' k) := by
              simp only [X]; rw [eulerIter]; simp only [hk_lt_N, ↓reduceDIte]
            have hx2 : X π (k + 1) = X π k + η • Fs (π ⟨k, hk_lt_N⟩) (X π k) := by
              simp only [X]; rw [eulerIter]; simp only [hk_lt_N, ↓reduceDIte]
            rw [hx1, hx2, hπk, smul_sub]; abel
          have hidx : (p : ℕ) + 1 + (m + 1) = k + 1 := by omega
          rw [hidx, hd]
          calc ‖(X π' k - X π k) + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k))‖
              ≤ ‖X π' k - X π k‖ + η * (L₁ * ‖X π' k - X π k‖) := by
                refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
                rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
                exact mul_le_mul_of_nonneg_left
                  (hF_lip _ _ (hX_ball π' k hk_lt_N.le) _ (hX_ball π k hk_lt_N.le)) hη_pos.le
            _ = (1 + L₁ * η) * ‖X π' k - X π k‖ := by ring
            _ ≤ Real.exp (L₁ * η) * (2 * M * η * Real.exp (L₁ * (m : ℝ) * η)) :=
                mul_le_mul one_add_le_exp_mul (ih (by omega)) (norm_nonneg _) (Real.exp_pos _).le
            _ = 2 * M * η * Real.exp (L₁ * ((m + 1 : ℕ) : ℝ) * η) := by
                have he : Real.exp (L₁ * η) * Real.exp (L₁ * (m : ℝ) * η) =
                    Real.exp (L₁ * ((m + 1 : ℕ) : ℝ) * η) := by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
                rw [← he]; ring
    have hmid_X_K1 : ∀ k, (p : ℕ) + 1 ≤ k → k ≤ (q : ℕ) → ‖X π' k - X π k‖ ≤ K₁ * η := by
      intro k hk1 hk2
      set m := k - ((p : ℕ) + 1)
      have hkm : k = (p : ℕ) + 1 + m := by omega
      have hm_le : (m : ℝ) * η ≤ 1 := by
        have h1 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
        calc (m : ℝ) * η ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
          _ = h := hNη
          _ ≤ 1 := hh_one
      rw [hkm]
      calc ‖X π' ((p : ℕ) + 1 + m) - X π ((p : ℕ) + 1 + m)‖
          ≤ 2 * M * η * Real.exp (L₁ * (m : ℝ) * η) := hmid_X m (by omega)
        _ ≤ 2 * M * η * Real.exp L₁ := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith
        _ = K₁ * η := by dsimp only [K₁, eL]; ring
    have hmid_W : ∀ m : ℕ, (p : ℕ) + 1 + m ≤ (q : ℕ) →
        ‖W π' ((p : ℕ) + 1 + m) - W π ((p : ℕ) + 1 + m)‖ ≤
          2 * L₁ * M * h * η + (m : ℝ) * (L₁ * K₁ * η ^ 2) := by
      intro m hm
      induction m with
      | zero =>
          simp only [add_zero, Nat.cast_zero, zero_mul]
          have hpN : (p : ℕ) < N := p.isLt
          have hπp : π' ⟨(p : ℕ), hpN⟩ = π q := by simp [π', Equiv.trans_apply]
          have hπp0 : π ⟨(p : ℕ), hpN⟩ = π p := by simp
          rw [hW_succ π' p hpN, hW_succ π p hpN, hpre_p.2.1, hpre_p.1, hπp, hπp0]
          have hd : W π p + η • (Fs (π q) (X π p) - Fs (π q) θ₀) -
              (W π p + η • (Fs (π p) (X π p) - Fs (π p) θ₀)) =
              η • ((Fs (π q) (X π p) - Fs (π q) θ₀) - (Fs (π p) (X π p) - Fs (π p) θ₀)) := by
            simp only [smul_sub]; abel
          rw [hd, norm_smul, Real.norm_of_nonneg hη_pos.le]
          have hq1 : ‖Fs (π q) (X π p) - Fs (π q) θ₀‖ ≤ L₁ * (M * h) :=
            (hF_lip _ _ (hX_ball π p hpN.le) θ₀ hθ₀).trans
              (mul_le_mul_of_nonneg_left (hX_Mh π p hpN.le) hL₁)
          have hp1 : ‖Fs (π p) (X π p) - Fs (π p) θ₀‖ ≤ L₁ * (M * h) :=
            (hF_lip _ _ (hX_ball π p hpN.le) θ₀ hθ₀).trans
              (mul_le_mul_of_nonneg_left (hX_Mh π p hpN.le) hL₁)
          have hsub := (norm_sub_le _ _).trans (add_le_add hq1 hp1)
          nlinarith
      | succ m ih =>
          set k := (p : ℕ) + 1 + m
          have hk_lt_q : k < (q : ℕ) := by omega
          have hk_lt_N : k < N := lt_trans hk_lt_q q.isLt
          have hne_p : (⟨k, hk_lt_N⟩ : Fin N) ≠ p := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hne_q : (⟨k, hk_lt_N⟩ : Fin N) ≠ q := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hπk : π' ⟨k, hk_lt_N⟩ = π ⟨k, hk_lt_N⟩ := by
            simp [π', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
          have hidx : (p : ℕ) + 1 + (m + 1) = k + 1 := by omega
          rw [hidx, hW_succ π' k hk_lt_N, hW_succ π k hk_lt_N, hπk]
          have hd : W π' k + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) θ₀) -
              (W π k + η • (Fs (π ⟨k, hk_lt_N⟩) (X π k) - Fs (π ⟨k, hk_lt_N⟩) θ₀)) =
              (W π' k - W π k) + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k)) := by
            simp only [smul_sub]; abel
          rw [hd]
          have hstep : η * ‖Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k)‖ ≤
              L₁ * K₁ * η ^ 2 := by
            have h1 := hF_lip (π ⟨k, hk_lt_N⟩) (X π' k) (hX_ball π' k hk_lt_N.le) (X π k) (hX_ball π k hk_lt_N.le)
            have h2 := hmid_X_K1 k (by omega) hk_lt_q.le
            calc η * ‖Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k)‖
                ≤ η * (L₁ * ‖X π' k - X π k‖) := mul_le_mul_of_nonneg_left h1 hη_pos.le
              _ ≤ η * (L₁ * (K₁ * η)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hL₁) hη_pos.le
              _ = L₁ * K₁ * η ^ 2 := by ring
          calc ‖(W π' k - W π k) + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k))‖
              ≤ ‖W π' k - W π k‖ + η * ‖Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k)‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
            _ ≤ (2 * L₁ * M * h * η + (m : ℝ) * (L₁ * K₁ * η ^ 2)) + L₁ * K₁ * η ^ 2 :=
                add_le_add (ih (by omega)) hstep
            _ = 2 * L₁ * M * h * η + ((m + 1 : ℕ) : ℝ) * (L₁ * K₁ * η ^ 2) := by push_cast; ring
    have hmid_W_Kw1 : ∀ k, (p : ℕ) + 1 ≤ k → k ≤ (q : ℕ) → ‖W π' k - W π k‖ ≤ Kw1 * (h * η) := by
      intro k hk1 hk2
      set m := k - ((p : ℕ) + 1)
      have hkm : k = (p : ℕ) + 1 + m := by omega
      have hm_h : (m : ℝ) * η ≤ h := by
        have h1 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
        calc (m : ℝ) * η ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
          _ = h := hNη
      rw [hkm]
      calc ‖W π' ((p : ℕ) + 1 + m) - W π ((p : ℕ) + 1 + m)‖
          ≤ 2 * L₁ * M * h * η + (m : ℝ) * (L₁ * K₁ * η ^ 2) := hmid_W m (by omega)
        _ = 2 * L₁ * M * h * η + L₁ * K₁ * ((m : ℝ) * η) * η := by ring
        _ ≤ 2 * L₁ * M * h * η + L₁ * K₁ * h * η := by
            have hterm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_h (mul_nonneg hL₁ hK1_nn)) hη_pos.le
            linarith
        _ = Kw1 * (h * η) := by dsimp only [Kw1, K₁]; ring
    have hmid_Z : ∀ m : ℕ, (p : ℕ) + 1 + m ≤ (q : ℕ) →
        ‖Z π' ((p : ℕ) + 1 + m) - Z π ((p : ℕ) + 1 + m)‖ ≤
          K2 * (h ^ 2 * η) + (m : ℝ) * (Kz_mid * (h * η ^ 2)) := by
      intro m hm
      induction m with
      | zero =>
          simp only [add_zero, Nat.cast_zero, zero_mul]
          have hpN : (p : ℕ) < N := p.isLt
          have hπp : π' ⟨(p : ℕ), hpN⟩ = π q := by simp [π', Equiv.trans_apply]
          have hπp0 : π ⟨(p : ℕ), hpN⟩ = π p := by simp
          rw [hZ_succ π' p hpN, hZ_succ π p hpN, hpre_p.2.2, hpre_p.2.1, hpre_p.1, hπp, hπp0]
          have hd : Z π p + η • (fderiv ℝ (Fs (π q)) θ₀ (W π p) + rem (π q) (X π p - θ₀)) -
              (Z π p + η • (fderiv ℝ (Fs (π p)) θ₀ (W π p) + rem (π p) (X π p - θ₀))) =
              η • ((fderiv ℝ (Fs (π q)) θ₀ (W π p) + rem (π q) (X π p - θ₀)) -
                   (fderiv ℝ (Fs (π p)) θ₀ (W π p) + rem (π p) (X π p - θ₀))) := by
            simp only [smul_sub]; abel
          rw [hd, norm_smul, Real.norm_of_nonneg hη_pos.le]
          have hsub : ‖(fderiv ℝ (Fs (π q)) θ₀ (W π p) + rem (π q) (X π p - θ₀)) -
              (fderiv ℝ (Fs (π p)) θ₀ (W π p) + rem (π p) (X π p - θ₀))‖ ≤
              2 * ((L₁ ^ 2 * M + L₂ * M ^ 2) * h ^ 2) :=
            (norm_sub_le _ _).trans (by linarith [hZterm_norm π (π q) p hpN.le, hZterm_norm π (π p) p hpN.le])
          calc η * ‖(fderiv ℝ (Fs (π q)) θ₀ (W π p) + rem (π q) (X π p - θ₀)) -
                (fderiv ℝ (Fs (π p)) θ₀ (W π p) + rem (π p) (X π p - θ₀))‖
              ≤ η * (2 * ((L₁ ^ 2 * M + L₂ * M ^ 2) * h ^ 2)) := mul_le_mul_of_nonneg_left hsub hη_pos.le
            _ = K2 * (h ^ 2 * η) := by dsimp only [K2]; ring
      | succ m ih =>
          set k := (p : ℕ) + 1 + m
          have hk_lt_q : k < (q : ℕ) := by omega
          have hk_lt_N : k < N := lt_trans hk_lt_q q.isLt
          have hne_p : (⟨k, hk_lt_N⟩ : Fin N) ≠ p := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hne_q : (⟨k, hk_lt_N⟩ : Fin N) ≠ q := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hπk : π' ⟨k, hk_lt_N⟩ = π ⟨k, hk_lt_N⟩ := by
            simp [π', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
          have hidx : (p : ℕ) + 1 + (m + 1) = k + 1 := by omega
          rw [hidx, hZ_succ π' k hk_lt_N, hZ_succ π k hk_lt_N, hπk]
          set i := π ⟨k, hk_lt_N⟩
          have hd : Z π' k + η • (fderiv ℝ (Fs i) θ₀ (W π' k) + rem i (X π' k - θ₀)) -
              (Z π k + η • (fderiv ℝ (Fs i) θ₀ (W π k) + rem i (X π k - θ₀))) =
              (Z π' k - Z π k) +
              η • (fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                   (rem i (X π' k - θ₀) - rem i (X π k - θ₀))) := by
            rw [map_sub, smul_add, smul_sub, smul_add, smul_add]; abel
          rw [hd]
          have ht1 : ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k)‖ ≤ L₁ * Kw1 * (h * η) := by
            calc ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k)‖
                ≤ ‖fderiv ℝ (Fs i) θ₀‖ * ‖W π' k - W π k‖ := (fderiv ℝ (Fs i) θ₀).le_opNorm _
              _ ≤ L₁ * (Kw1 * (h * η)) :=
                  mul_le_mul (hDF_bd i θ₀ hθ₀) (hmid_W_Kw1 k (by omega) hk_lt_q.le)
                    (norm_nonneg _) hL₁
              _ = L₁ * Kw1 * (h * η) := by ring
          have ht2 : ‖rem i (X π' k - θ₀) - rem i (X π k - θ₀)‖ ≤ L₂ * M * K₁ * (h * η) := by
            have hrl := hrem_lip i (X π' k) (hX_ball π' k hk_lt_N.le)
              (X π k) (hX_ball π k hk_lt_N.le)
            have hmax : max ‖X π' k - θ₀‖ ‖X π k - θ₀‖ ≤ M * h :=
              max_le (hX_Mh π' k hk_lt_N.le) (hX_Mh π k hk_lt_N.le)
            have hxd := hmid_X_K1 k (by omega) hk_lt_q.le
            calc ‖rem i (X π' k - θ₀) - rem i (X π k - θ₀)‖
                ≤ L₂ * max ‖X π' k - θ₀‖ ‖X π k - θ₀‖ * ‖X π' k - X π k‖ := hrl
              _ ≤ L₂ * (M * h) * (K₁ * η) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hmax hL₂) hxd (norm_nonneg _) (by positivity)
              _ = L₂ * M * K₁ * (h * η) := by ring
          have hstep : η * ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
              (rem i (X π' k - θ₀) - rem i (X π k - θ₀))‖ ≤ Kz_mid * (h * η ^ 2) := by
            have hadd := (norm_add_le _ _).trans (add_le_add ht1 ht2)
            calc η * ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                  (rem i (X π' k - θ₀) - rem i (X π k - θ₀))‖
                ≤ η * (L₁ * Kw1 * (h * η) + L₂ * M * K₁ * (h * η)) := mul_le_mul_of_nonneg_left hadd hη_pos.le
              _ = Kz_mid * (h * η ^ 2) := by dsimp only [Kz_mid]; ring
          calc ‖(Z π' k - Z π k) + η • (fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                  (rem i (X π' k - θ₀) - rem i (X π k - θ₀)))‖
              ≤ ‖Z π' k - Z π k‖ + η * ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                  (rem i (X π' k - θ₀) - rem i (X π k - θ₀))‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
            _ ≤ (K2 * (h ^ 2 * η) + (m : ℝ) * (Kz_mid * (h * η ^ 2))) + Kz_mid * (h * η ^ 2) :=
                add_le_add (ih (by omega)) hstep
            _ = K2 * (h ^ 2 * η) + ((m + 1 : ℕ) : ℝ) * (Kz_mid * (h * η ^ 2)) := by push_cast; ring
    have hq_W : ‖W π' q - W π q‖ ≤ Kw1 * (h * η) := hmid_W_Kw1 q (by omega) le_rfl
    have hq_Z : ‖Z π' q - Z π q‖ ≤ (K2 + Kz_mid) * (h ^ 2 * η) := by
      set m := (q : ℕ) - ((p : ℕ) + 1)
      have hqm : (q : ℕ) = (p : ℕ) + 1 + m := by omega
      have hm_h : (m : ℝ) * η ≤ h := by
        have h1 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
        calc (m : ℝ) * η ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
          _ = h := hNη
      rw [hqm]
      calc ‖Z π' ((p : ℕ) + 1 + m) - Z π ((p : ℕ) + 1 + m)‖
          ≤ K2 * (h ^ 2 * η) + (m : ℝ) * (Kz_mid * (h * η ^ 2)) := hmid_Z m (by omega)
        _ = K2 * (h ^ 2 * η) + Kz_mid * h * ((m : ℝ) * η) * η := by ring
        _ ≤ K2 * (h ^ 2 * η) + Kz_mid * h * h * η := by
            have : 0 ≤ Kz_mid * h * η := by positivity
            nlinarith
        _ = (K2 + Kz_mid) * (h ^ 2 * η) := by ring
    -- Phase 3: step q → q + 1
    have hqN : (q : ℕ) < N := q.isLt
    have hπq : π' ⟨(q : ℕ), hqN⟩ = π p := by simp [π', Equiv.trans_apply]
    have hπq0 : π ⟨(q : ℕ), hqN⟩ = π q := by simp
    have hq1_W : ‖W π' ((q : ℕ) + 1) - W π ((q : ℕ) + 1)‖ ≤
        2 * L₁ * M * (2 + eL) * (h * η) := by
      rw [hW_succ π' q hqN, hW_succ π q hqN, hπq, hπq0]
      have hd : W π' q + η • (Fs (π p) (X π' q) - Fs (π p) θ₀) -
          (W π q + η • (Fs (π q) (X π q) - Fs (π q) θ₀)) =
          (W π' q - W π q) +
          η • ((Fs (π p) (X π' q) - Fs (π p) θ₀) - (Fs (π q) (X π q) - Fs (π q) θ₀)) := by
        simp only [smul_sub]; abel
      rw [hd]
      have hp1 : ‖Fs (π p) (X π' q) - Fs (π p) θ₀‖ ≤ L₁ * (M * h) :=
        (hF_lip _ _ (hX_ball π' q hqN.le) θ₀ hθ₀).trans
          (mul_le_mul_of_nonneg_left (hX_Mh π' q hqN.le) hL₁)
      have hq1 : ‖Fs (π q) (X π q) - Fs (π q) θ₀‖ ≤ L₁ * (M * h) :=
        (hF_lip _ _ (hX_ball π q hqN.le) θ₀ hθ₀).trans
          (mul_le_mul_of_nonneg_left (hX_Mh π q hqN.le) hL₁)
      have hsub : ‖(Fs (π p) (X π' q) - Fs (π p) θ₀) - (Fs (π q) (X π q) - Fs (π q) θ₀)‖ ≤
          2 * (L₁ * (M * h)) := (norm_sub_le _ _).trans (by linarith [hp1, hq1])
      have hbound : ‖(W π' q - W π q) +
          η • ((Fs (π p) (X π' q) - Fs (π p) θ₀) - (Fs (π q) (X π q) - Fs (π q) θ₀))‖ ≤
          Kw1 * (h * η) + η * (2 * (L₁ * (M * h))) := by
        refine (norm_add_le _ _).trans (add_le_add hq_W ?_)
        rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
        exact mul_le_mul_of_nonneg_left hsub hη_pos.le
      have heq : Kw1 * (h * η) + η * (2 * (L₁ * (M * h))) = 2 * L₁ * M * (2 + eL) * (h * η) := by
        dsimp only [Kw1]; ring
      linarith
    have hq1_Z : ‖Z π' ((q : ℕ) + 1) - Z π ((q : ℕ) + 1)‖ ≤
        (2 * K2 + Kz_mid) * (h ^ 2 * η) := by
      rw [hZ_succ π' q hqN, hZ_succ π q hqN, hπq, hπq0]
      have hd : Z π' q + η • (fderiv ℝ (Fs (π p)) θ₀ (W π' q) + rem (π p) (X π' q - θ₀)) -
          (Z π q + η • (fderiv ℝ (Fs (π q)) θ₀ (W π q) + rem (π q) (X π q - θ₀))) =
          (Z π' q - Z π q) +
          η • ((fderiv ℝ (Fs (π p)) θ₀ (W π' q) + rem (π p) (X π' q - θ₀)) -
               (fderiv ℝ (Fs (π q)) θ₀ (W π q) + rem (π q) (X π q - θ₀))) := by
        simp only [smul_sub]; abel
      rw [hd]
      have hsub : ‖(fderiv ℝ (Fs (π p)) θ₀ (W π' q) + rem (π p) (X π' q - θ₀)) -
          (fderiv ℝ (Fs (π q)) θ₀ (W π q) + rem (π q) (X π q - θ₀))‖ ≤
          2 * ((L₁ ^ 2 * M + L₂ * M ^ 2) * h ^ 2) :=
        (norm_sub_le _ _).trans (by linarith [hZterm_norm π' (π p) q hqN.le, hZterm_norm π (π q) q hqN.le])
      have hbound : ‖(Z π' q - Z π q) +
          η • ((fderiv ℝ (Fs (π p)) θ₀ (W π' q) + rem (π p) (X π' q - θ₀)) -
               (fderiv ℝ (Fs (π q)) θ₀ (W π q) + rem (π q) (X π q - θ₀)))‖ ≤
          (K2 + Kz_mid) * (h ^ 2 * η) + η * (2 * ((L₁ ^ 2 * M + L₂ * M ^ 2) * h ^ 2)) := by
        refine (norm_add_le _ _).trans (add_le_add hq_Z ?_)
        rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
        exact mul_le_mul_of_nonneg_left hsub hη_pos.le
      have heq : (K2 + Kz_mid) * (h ^ 2 * η) + η * (2 * ((L₁ ^ 2 * M + L₂ * M ^ 2) * h ^ 2)) =
          (2 * K2 + Kz_mid) * (h ^ 2 * η) := by dsimp only [K2]; ring
      linarith
    -- Phase 4: q + 1 ≤ k ≤ N, S1 coincides so X' - X = W' - W
    have hpost_XW : ∀ k, (q : ℕ) < k → X π' k - X π k = W π' k - W π k := by
      intro k hk
      have hs : S1 π' k = S1 π k := eulerS1_swap_eq_of_le_or_gt Fs π η θ₀ hpq (Or.inr hk)
      dsimp only [W]; rw [hs]; abel
    have hpost_W : ∀ m : ℕ, (q : ℕ) + 1 + m ≤ N →
        ‖W π' ((q : ℕ) + 1 + m) - W π ((q : ℕ) + 1 + m)‖ ≤
          2 * L₁ * M * (2 + eL) * (h * η) * Real.exp (L₁ * (m : ℝ) * η) := by
      intro m hm
      induction m with
      | zero => simpa using hq1_W
      | succ m ih =>
          set k := (q : ℕ) + 1 + m
          have hk_lt_N : k < N := by omega
          have hne_p : (⟨k, hk_lt_N⟩ : Fin N) ≠ p := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; have : (p : ℕ) < (q : ℕ) := hpq; omega
          have hne_q : (⟨k, hk_lt_N⟩ : Fin N) ≠ q := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hπk : π' ⟨k, hk_lt_N⟩ = π ⟨k, hk_lt_N⟩ := by
            simp [π', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
          have hidx : (q : ℕ) + 1 + (m + 1) = k + 1 := by omega
          rw [hidx, hW_succ π' k hk_lt_N, hW_succ π k hk_lt_N, hπk]
          have hd : W π' k + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) θ₀) -
              (W π k + η • (Fs (π ⟨k, hk_lt_N⟩) (X π k) - Fs (π ⟨k, hk_lt_N⟩) θ₀)) =
              (W π' k - W π k) + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k)) := by
            simp only [smul_sub]; abel
          rw [hd]
          have hxw : ‖X π' k - X π k‖ = ‖W π' k - W π k‖ := by
            rw [hpost_XW k (by omega)]
          calc ‖(W π' k - W π k) + η • (Fs (π ⟨k, hk_lt_N⟩) (X π' k) - Fs (π ⟨k, hk_lt_N⟩) (X π k))‖
              ≤ ‖W π' k - W π k‖ + η * (L₁ * ‖W π' k - W π k‖) := by
                refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
                rw [norm_smul, Real.norm_of_nonneg hη_pos.le, ← hxw]
                exact mul_le_mul_of_nonneg_left
                  (hF_lip _ _ (hX_ball π' k hk_lt_N.le) _ (hX_ball π k hk_lt_N.le)) hη_pos.le
            _ = (1 + L₁ * η) * ‖W π' k - W π k‖ := by ring
            _ ≤ Real.exp (L₁ * η) * (2 * L₁ * M * (2 + eL) * (h * η) * Real.exp (L₁ * (m : ℝ) * η)) :=
                mul_le_mul one_add_le_exp_mul (ih (by omega)) (norm_nonneg _) (Real.exp_pos _).le
            _ = 2 * L₁ * M * (2 + eL) * (h * η) * Real.exp (L₁ * ((m + 1 : ℕ) : ℝ) * η) := by
                have he : Real.exp (L₁ * η) * Real.exp (L₁ * (m : ℝ) * η) =
                    Real.exp (L₁ * ((m + 1 : ℕ) : ℝ) * η) := by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
                rw [← he]; ring
    have hpost_W_bound : ∀ k, (q : ℕ) + 1 ≤ k → k ≤ N → ‖W π' k - W π k‖ ≤ Kw_post * (h * η) := by
      intro k hk1 hk2
      set m := k - ((q : ℕ) + 1)
      have hkm : k = (q : ℕ) + 1 + m := by omega
      have hm_le : (m : ℝ) * η ≤ 1 := by
        have h1 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
        calc (m : ℝ) * η ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
          _ = h := hNη
          _ ≤ 1 := hh_one
      rw [hkm]
      calc ‖W π' ((q : ℕ) + 1 + m) - W π ((q : ℕ) + 1 + m)‖
          ≤ 2 * L₁ * M * (2 + eL) * (h * η) * Real.exp (L₁ * (m : ℝ) * η) := hpost_W m (by omega)
        _ ≤ 2 * L₁ * M * (2 + eL) * (h * η) * eL :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        _ = Kw_post * (h * η) := by dsimp only [Kw_post]; ring
    have hpost_Z : ∀ m : ℕ, (q : ℕ) + 1 + m ≤ N →
        ‖Z π' ((q : ℕ) + 1 + m) - Z π ((q : ℕ) + 1 + m)‖ ≤
          (2 * K2 + Kz_mid) * (h ^ 2 * η) + (m : ℝ) * (Kz_post * (h * η ^ 2)) := by
      intro m hm
      induction m with
      | zero => simpa using hq1_Z
      | succ m ih =>
          set k := (q : ℕ) + 1 + m
          have hk_lt_N : k < N := by omega
          have hne_p : (⟨k, hk_lt_N⟩ : Fin N) ≠ p := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; have : (p : ℕ) < (q : ℕ) := hpq; omega
          have hne_q : (⟨k, hk_lt_N⟩ : Fin N) ≠ q := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have hπk : π' ⟨k, hk_lt_N⟩ = π ⟨k, hk_lt_N⟩ := by
            simp [π', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_p hne_q]
          have hidx : (q : ℕ) + 1 + (m + 1) = k + 1 := by omega
          rw [hidx, hZ_succ π' k hk_lt_N, hZ_succ π k hk_lt_N, hπk]
          set i := π ⟨k, hk_lt_N⟩
          have hd : Z π' k + η • (fderiv ℝ (Fs i) θ₀ (W π' k) + rem i (X π' k - θ₀)) -
              (Z π k + η • (fderiv ℝ (Fs i) θ₀ (W π k) + rem i (X π k - θ₀))) =
              (Z π' k - Z π k) +
              η • (fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                   (rem i (X π' k - θ₀) - rem i (X π k - θ₀))) := by
            rw [map_sub, smul_add, smul_sub, smul_add, smul_add]; abel
          rw [hd]
          have hwk := hpost_W_bound k (by omega) hk_lt_N.le
          have hxk : ‖X π' k - X π k‖ ≤ Kw_post * (h * η) := by
            rw [hpost_XW k (by omega)]; exact hwk
          have ht1 : ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k)‖ ≤ L₁ * (Kw_post * (h * η)) :=
            ((fderiv ℝ (Fs i) θ₀).le_opNorm _).trans
              (mul_le_mul (hDF_bd i θ₀ hθ₀) hwk (norm_nonneg _) hL₁)
          have ht2 : ‖rem i (X π' k - θ₀) - rem i (X π k - θ₀)‖ ≤ L₂ * M * (Kw_post * (h * η)) := by
            have hrl := hrem_lip i (X π' k) (hX_ball π' k hk_lt_N.le)
              (X π k) (hX_ball π k hk_lt_N.le)
            have hmax : max ‖X π' k - θ₀‖ ‖X π k - θ₀‖ ≤ M := by
              have hMh : M * h ≤ M := mul_le_of_le_one_right hM hh_one
              exact max_le ((hX_Mh π' k hk_lt_N.le).trans hMh) ((hX_Mh π k hk_lt_N.le).trans hMh)
            exact hrl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax hL₂) hxk
              (norm_nonneg _) (by positivity))
          have hstep : η * ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
              (rem i (X π' k - θ₀) - rem i (X π k - θ₀))‖ ≤ Kz_post * (h * η ^ 2) := by
            have hadd := (norm_add_le _ _).trans (add_le_add ht1 ht2)
            calc η * ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                  (rem i (X π' k - θ₀) - rem i (X π k - θ₀))‖
                ≤ η * (L₁ * (Kw_post * (h * η)) + L₂ * M * (Kw_post * (h * η))) := mul_le_mul_of_nonneg_left hadd hη_pos.le
              _ = Kz_post * (h * η ^ 2) := by dsimp only [Kz_post]; ring
          calc ‖(Z π' k - Z π k) + η • (fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                  (rem i (X π' k - θ₀) - rem i (X π k - θ₀)))‖
              ≤ ‖Z π' k - Z π k‖ + η * ‖fderiv ℝ (Fs i) θ₀ (W π' k - W π k) +
                  (rem i (X π' k - θ₀) - rem i (X π k - θ₀))‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
            _ ≤ ((2 * K2 + Kz_mid) * (h ^ 2 * η) + (m : ℝ) * (Kz_post * (h * η ^ 2))) +
                Kz_post * (h * η ^ 2) := add_le_add (ih (by omega)) hstep
            _ = (2 * K2 + Kz_mid) * (h ^ 2 * η) + ((m + 1 : ℕ) : ℝ) * (Kz_post * (h * η ^ 2)) := by
                push_cast; ring
    have hXN_diff : ‖X π' N - X π N‖ ≤ Kw_post * (h * η) := by
      rw [hpost_XW N q.isLt]; exact hpost_W_bound N (by omega) le_rfl
    have hZN_diff : ‖Z π' N - Z π N‖ ≤ Kz * (h ^ 2 * η) := by
      set m := N - ((q : ℕ) + 1)
      have hNm : N = (q : ℕ) + 1 + m := by omega
      have hm_h : (m : ℝ) * η ≤ h := by
        have h1 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
        calc (m : ℝ) * η ≤ (N : ℝ) * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
          _ = h := hNη
      rw [hNm]
      calc ‖Z π' ((q : ℕ) + 1 + m) - Z π ((q : ℕ) + 1 + m)‖
          ≤ (2 * K2 + Kz_mid) * (h ^ 2 * η) + (m : ℝ) * (Kz_post * (h * η ^ 2)) :=
            hpost_Z m (by omega)
        _ = (2 * K2 + Kz_mid) * (h ^ 2 * η) + Kz_post * h * ((m : ℝ) * η) * η := by ring
        _ ≤ (2 * K2 + Kz_mid) * (h ^ 2 * η) + Kz_post * h * h * η := by
            have hterm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_h (mul_nonneg hKz_post_nn hh_pos.le)) hη_pos.le
            linarith
        _ = Kz * (h ^ 2 * η) := by dsimp only [Kz]; ring
    have h1 : |fderiv ℝ g θ₀ (Z π' N - Z π N)| ≤ G₁ * Kz * (h ^ 2 * η) := by
      have := ((fderiv ℝ g θ₀).le_opNorm (Z π' N - Z π N)).trans
        (mul_le_mul (hDg_bd θ₀ hθ₀) hZN_diff (norm_nonneg _) hG₁)
      simpa [Real.norm_eq_abs, mul_assoc] using this
    have h2 : |H (X π' N) - H (X π N)| ≤ G₂ * M * Kw_post * (h ^ 2 * η) := by
      have hhl := hH_lip (X π' N) (hX_ball π' N le_rfl) (X π N) (hX_ball π N le_rfl)
      have hmax : max ‖X π' N - θ₀‖ ‖X π N - θ₀‖ ≤ M * h :=
        max_le (hX_Mh π' N le_rfl) (hX_Mh π N le_rfl)
      calc |H (X π' N) - H (X π N)|
          ≤ G₂ * max ‖X π' N - θ₀‖ ‖X π N - θ₀‖ * ‖X π' N - X π N‖ := hhl
        _ ≤ G₂ * (M * h) * (Kw_post * (h * η)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmax hG₂) hXN_diff (norm_nonneg _) (by positivity)
        _ = G₂ * M * Kw_post * (h ^ 2 * η) := by ring
    have hsub : f π' - f π = fderiv ℝ g θ₀ (Z π' N - Z π N) + (H (X π' N) - H (X π N)) := by
      change (fderiv ℝ g θ₀ (Z π' N) + H (X π' N)) - (fderiv ℝ g θ₀ (Z π N) + H (X π N)) = _
      rw [map_sub]; ring
    rw [hsub]
    have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hη_eq : h ^ 2 * η = h ^ 3 / (N : ℝ) := by dsimp only [η]; ring
    rw [hη_eq] at htri
    linarith [show G₁ * Kz * (h ^ 3 / (N : ℝ)) + G₂ * M * Kw_post * (h ^ 3 / (N : ℝ)) =
      Kf * (h ^ 3 / (N : ℝ)) by dsimp only [Kf]; ring]
  -- Symmetrize transposition bound for all p, q : Fin N
  have hf_swap : ∀ (π : Equiv.Perm (Fin N)) (p q : Fin N),
      |f ((Equiv.swap p q).trans π) - f π| ≤ Kf * (h ^ 3 / (N : ℝ)) := by
    intro π p q
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · exact hf_swap_lt π p q hpq
    · subst hpq
      simp only [Equiv.swap_self, Equiv.refl_trans, sub_self, abs_zero]
      positivity
    · rw [Equiv.swap_comm]
      exact hf_swap_lt π q p hpq
  -- Step 3: Exact decomposition Δ π = U π + Err π
  let U : Equiv.Perm (Fin N) → ℝ := fun π => (η ^ 2) * orderedPairSum bij π
  let Err : Equiv.Perm (Fin N) → ℝ := fun π => f π - f (revOrder π)
  have hΔ_eq : ∀ π : Equiv.Perm (Fin N), Δ π = U π + Err π := by
    intro π
    dsimp only [Δ]
    rw [← eulerIter_N_eq_eulerEpoch Fs π η θ₀, ← eulerIter_N_eq_eulerEpoch Fs (revOrder π) η θ₀]
    change g (X π N) - g (X (revOrder π) N) = U π + Err π
    have hX_split : ∀ σ : Equiv.Perm (Fin N),
        X σ N - θ₀ = S1 σ N + C2 σ N + Z σ N := fun σ => by dsimp only [Z, W]; abel
    have hdg_split : g (X π N) - g (X (revOrder π) N) =
        fderiv ℝ g θ₀ (X π N - X (revOrder π) N) + (H (X π N) - H (X (revOrder π) N)) := by
      dsimp only [H]
      rw [map_sub (fderiv ℝ g θ₀) (X π N) (X (revOrder π) N),
          map_sub (fderiv ℝ g θ₀) (X π N) θ₀,
          map_sub (fderiv ℝ g θ₀) (X (revOrder π) N) θ₀]
      ring
    have hx_diff : X π N - X (revOrder π) N =
        (C2 π N - C2 (revOrder π) N) + (Z π N - Z (revOrder π) N) := by
      have h1 := hX_split π
      have h2 := hX_split (revOrder π)
      have hs : S1 π N = S1 (revOrder π) N := by
        dsimp only [S1]; rw [eulerS1_N_eq_sum, eulerS1_N_eq_sum]
      calc X π N - X (revOrder π) N = (X π N - θ₀) - (X (revOrder π) N - θ₀) := by abel
        _ = (S1 π N + C2 π N + Z π N) - (S1 (revOrder π) N + C2 (revOrder π) N + Z (revOrder π) N) := by
            rw [h1, h2]
        _ = (C2 π N - C2 (revOrder π) N) + (Z π N - Z (revOrder π) N) := by rw [hs]; abel
    have hU_eq : fderiv ℝ g θ₀ (C2 π N - C2 (revOrder π) N) = U π := by
      dsimp only [C2, U, orderedPairSum]
      rw [eulerC2_N_sub_rev, map_smul, smul_eq_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hac : a < c <;> simp [hac, bij]
    rw [hdg_split, hx_diff, map_add, hU_eq]
    dsimp only [Err, f]
    rw [map_sub]
    ring
  -- Step 4: Exact expectation of U² and upper bound Ku * (h⁴ / N)
  have hbij_anti : ∀ i j : Fin N, bij j i = -bij i j := by
    intro i j
    dsimp only [bij, lieBracket]
    rw [← map_neg]
    congr 1; abel
  have hU_exp : permUnifExpect N (fun π => (U π) ^ 2) =
      (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2)) := by
    have hsq : ∀ π, (U π) ^ 2 = (η ^ 4) * (orderedPairSum bij π) ^ 2 := fun π => by
      dsimp only [U]; ring
    unfold permUnifExpect
    simp_rw [hsq, ← Finset.mul_sum]
    have he := perm_orderedPairSum_sq_expect hbij_anti
    unfold permUnifExpect at he
    have h1 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
          (η ^ 4 * ∑ π, (orderedPairSum bij π) ^ 2) =
        η ^ 4 * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ π, (orderedPairSum bij π) ^ 2) := by ring
    rw [h1, he]
    dsimp only [η]
    ring
  set B : ℝ := 2 * G₁ * L₁ * M
  have hbij_bd : ∀ i j : Fin N, |bij i j| ≤ B := by
    intro i j
    have hbr : ‖lieBracket (Fs i) (Fs j) θ₀‖ ≤ 2 * L₁ * M := by
      dsimp only [lieBracket]
      have h1 : ‖fderiv ℝ (Fs j) θ₀ (Fs i θ₀)‖ ≤ L₁ * M :=
        ((fderiv ℝ (Fs j) θ₀).le_opNorm _).trans
          (mul_le_mul (hDF_bd j θ₀ hθ₀) (hF_bd i θ₀ hθ₀) (norm_nonneg _) hL₁)
      have h2 : ‖fderiv ℝ (Fs i) θ₀ (Fs j θ₀)‖ ≤ L₁ * M :=
        ((fderiv ℝ (Fs i) θ₀).le_opNorm _).trans
          (mul_le_mul (hDF_bd i θ₀ hθ₀) (hF_bd j θ₀ hθ₀) (norm_nonneg _) hL₁)
      exact (norm_sub_le _ _).trans (by linarith)
    calc |bij i j| = ‖fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ g θ₀‖ * ‖lieBracket (Fs i) (Fs j) θ₀‖ := (fderiv ℝ g θ₀).le_opNorm _
      _ ≤ G₁ * (2 * L₁ * M) := mul_le_mul (hDg_bd θ₀ hθ₀) hbr (norm_nonneg _) hG₁
      _ = B := by dsimp only [B]; ring
  set Ku : ℝ := (2 / 3 : ℝ) * B ^ 2
  have hU_le : permUnifExpect N (fun π => (U π) ^ 2) ≤ Ku * (h ^ 4 / (N : ℝ)) := by
    rw [hU_exp]
    have hs1 : (∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) ≤
        (N : ℝ) ^ 2 * B ^ 2 := by
      calc (∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0)
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, B ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            by_cases hij : i < j
            · simp only [hij, ↓reduceIte]
              have := pow_le_pow_left₀ (abs_nonneg _) (hbij_bd i j) 2
              rwa [sq_abs] at this
            · simp only [hij, ↓reduceIte]; positivity
        _ = (N : ℝ) ^ 2 * B ^ 2 := by simp [sq, mul_assoc]
    have hs2 : (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2) ≤ (N : ℝ) ^ 3 * B ^ 2 := by
      calc ∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2
          ≤ ∑ _i : Fin N, ((N : ℝ) * B) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have ha : |∑ j : Fin N, bij i j| ≤ (N : ℝ) * B := by
              calc |∑ j : Fin N, bij i j| ≤ ∑ j : Fin N, |bij i j| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _j : Fin N, B := Finset.sum_le_sum fun j _ => hbij_bd i j
                _ = (N : ℝ) * B := by simp
            have := pow_le_pow_left₀ (abs_nonneg _) ha 2
            rwa [sq_abs] at this
        _ = (N : ℝ) ^ 3 * B ^ 2 := by simp; ring
    have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hsum_le :
        (∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
        (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2) ≤ 2 * (N : ℝ) ^ 3 * B ^ 2 := by
      nlinarith [sq_nonneg B]
    have hfac_nn : 0 ≤ h ^ 4 / (3 * (N : ℝ) ^ 4) := by positivity
    calc (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
            ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
             (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))
        ≤ (h ^ 4 / (3 * (N : ℝ) ^ 4)) * (2 * (N : ℝ) ^ 3 * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le hfac_nn
      _ = Ku * (h ^ 4 / (N : ℝ)) := by dsimp only [Ku]; field_simp [hN_ne]
  -- Step 5: Variance bound on Err and AM-GM combination (zero sqrt!)
  have hE_le : permUnifExpect N (fun π => (Err π) ^ 2) ≤ 4 * Kf ^ 2 * (h ^ 6 / (N : ℝ)) := by
    have hv := perm_sub_rev_sq_expect_le_of_swap_bound (by positivity : 0 ≤ Kf * (h ^ 3 / (N : ℝ))) hf_swap
    calc permUnifExpect N (fun π => (Err π) ^ 2)
        ≤ 4 * (N : ℝ) * (Kf * (h ^ 3 / (N : ℝ))) ^ 2 := hv
      _ = 4 * Kf ^ 2 * (h ^ 6 / (N : ℝ)) := by field_simp [hN_ne]
  have hdiff_eq :
      permUnifExpect N (fun π => (Δ π) ^ 2) - permUnifExpect N (fun π => (U π) ^ 2) =
      permUnifExpect N (fun π => 2 * U π * Err π + (Err π) ^ 2) := by
    unfold permUnifExpect
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hΔ_eq π]; ring
  rw [← hU_exp, hdiff_eq]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin N))
  have hamgm : ∀ π : Equiv.Perm (Fin N),
      |2 * U π * Err π + (Err π) ^ 2| ≤ h * (U π) ^ 2 + (h⁻¹ + 1) * (Err π) ^ 2 := by
    intro π
    have h1 : |2 * U π * Err π| ≤ h * (U π) ^ 2 + h⁻¹ * (Err π) ^ 2 := by
      have hsq : 0 ≤ (h * |U π| - |Err π|) ^ 2 := sq_nonneg _
      have hexp : 2 * |U π| * |Err π| ≤ h * (U π) ^ 2 + h⁻¹ * (Err π) ^ 2 := by
        have hmul : 0 ≤ h⁻¹ * (h * |U π| - |Err π|) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hh_pos.le) hsq
        have hid : h⁻¹ * (h * |U π| - |Err π|) ^ 2 =
            h * |U π| ^ 2 + h⁻¹ * |Err π| ^ 2 - 2 * |U π| * |Err π| := by
          field_simp [hh_pos.ne']; ring
        rw [hid, sq_abs, sq_abs] at hmul
        linarith
      calc |2 * U π * Err π| = 2 * |U π| * |Err π| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ h * (U π) ^ 2 + h⁻¹ * (Err π) ^ 2 := hexp
    calc |2 * U π * Err π + (Err π) ^ 2|
        ≤ |2 * U π * Err π| + |(Err π) ^ 2| := abs_add_le _ _
      _ = |2 * U π * Err π| + (Err π) ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]
      _ ≤ h * (U π) ^ 2 + (h⁻¹ + 1) * (Err π) ^ 2 := by linarith
  have habs_exp :
      |permUnifExpect N (fun π => 2 * U π * Err π + (Err π) ^ 2)| ≤
      h * permUnifExpect N (fun π => (U π) ^ 2) +
      (h⁻¹ + 1) * permUnifExpect N (fun π => (Err π) ^ 2) := by
    unfold permUnifExpect
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    calc (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * |∑ π, (2 * U π * Err π + (Err π) ^ 2)|
        ≤ (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ π, |2 * U π * Err π + (Err π) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
            ∑ π, (h * (U π) ^ 2 + (h⁻¹ + 1) * (Err π) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hamgm π) (by positivity)
      _ = h * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ π, (U π) ^ 2) +
          (h⁻¹ + 1) * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ π, (Err π) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hh6_le : h ^ 6 ≤ h ^ 5 := by
    have : 0 ≤ h ^ 5 := by positivity
    nlinarith
  have h1_term : h * permUnifExpect N (fun π => (U π) ^ 2) ≤ Ku * (h ^ 5 / (N : ℝ)) := by
    calc h * permUnifExpect N (fun π => (U π) ^ 2)
        ≤ h * (Ku * (h ^ 4 / (N : ℝ))) := mul_le_mul_of_nonneg_left hU_le hh_pos.le
      _ = Ku * (h ^ 5 / (N : ℝ)) := by ring
  have h2_term : (h⁻¹ + 1) * permUnifExpect N (fun π => (Err π) ^ 2) ≤
      8 * Kf ^ 2 * (h ^ 5 / (N : ℝ)) := by
    calc (h⁻¹ + 1) * permUnifExpect N (fun π => (Err π) ^ 2)
        ≤ (h⁻¹ + 1) * (4 * Kf ^ 2 * (h ^ 6 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = 4 * Kf ^ 2 * (h ^ 5 / (N : ℝ)) + 4 * Kf ^ 2 * (h ^ 6 / (N : ℝ)) := by
          field_simp [hh_pos.ne', hN_ne]; ring
      _ ≤ 4 * Kf ^ 2 * (h ^ 5 / (N : ℝ)) + 4 * Kf ^ 2 * (h ^ 5 / (N : ℝ)) := by
          have : 0 ≤ 4 * Kf ^ 2 / (N : ℝ) := by positivity
          have : h ^ 6 / (N : ℝ) ≤ h ^ 5 / (N : ℝ) := div_le_div_of_nonneg_right hh6_le hN_pos.le
          nlinarith [sq_nonneg Kf]
      _ = 8 * Kf ^ 2 * (h ^ 5 / (N : ℝ)) := by ring
  have hconst : stage2Const M L₁ L₂ G₁ G₂ = Ku + 8 * Kf ^ 2 := by
    dsimp only [stage2Const, Ku, B, Kf, Kz, Kz_post, Kw_post, Kz_mid, K2, Kw1, K₁, eL]
  rw [hconst]
  linarith

/-- **Theorem 9 (Flagship A35 Stage 2 — Projected Sub-Riemannian Holonomy Variance Bound)**:
Connects `euler_epoch_transposition_remainder_bound` directly to smooth example-loss gradient fields
`Fs i = lossGradField Φ (ℓ i)`, local nearest-point output-fiber projection `P`, kernel observable
`q θ = ntk2 Φ θ a b`, and exact antisymmetric vertical holonomy coefficients
`b_{ij} = -4 ⟪S_{θ₀}⁺(a, b), S_{θ₀}⁻(u_i, u_j)⟫`. -/
theorem projected_epoch_order_variance_quantitative_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} (hN : 1 ≤ N) {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_diff_0 : DifferentiableAt ℝ P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖)
    {r M L₁ L₂ G₁ G₂ h : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hh_pos : 0 < h) (hh_le : h ≤ min 1 (r / (M + 1)))
    (hF_diff : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (lossGradField Φ (ℓ i)) x)
    (hF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖lossGradField Φ (ℓ i) x‖ ≤ M)
    (hDF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (lossGradField Φ (ℓ i)) x‖ ≤ L₁)
    (hDF_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (lossGradField Φ (ℓ i)) x - fderiv ℝ (lossGradField Φ (ℓ i)) y‖ ≤ L₂ * ‖x - y‖)
    (hg_diff : ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (fun z => ntk2 Φ (P z) a b) x)
    (hDg_bd : ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (fun z => ntk2 Φ (P z) a b) x‖ ≤ G₁)
    (hDg_lip : ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (fun z => ntk2 Φ (P z) a b) x - fderiv ℝ (fun z => ntk2 Φ (P z) a b) y‖ ≤
        G₂ * ‖x - y‖) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    let Δ : Equiv.Perm (Fin N) → ℝ := fun π =>
      ntk2 Φ (P (eulerEpoch (permFields Fs π) (h / (N : ℝ)) θ₀)) a b -
      ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) (h / (N : ℝ)) θ₀)) a b
    |permUnifExpect N (fun π => (Δ π) ^ 2) -
      (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))| ≤
      stage2Const M L₁ L₂ G₁ G₂ * (h ^ 5 / (N : ℝ)) := by
  intro Fs us bij Δ
  let q : E → ℝ := fun x => ntk2 Φ x a b
  let g : E → ℝ := fun x => q (P x)
  have hq_diff : DifferentiableAt ℝ q (P θ₀) := by
    rw [hP0]; exact (contDiffAt_ntk2 hΦ a b).differentiableAt (by norm_num)
  have hDP : fderiv ℝ P θ₀ = (vertSpace Φ θ₀).starProjection :=
    nearestPoint_fderiv_eq_vertProj hΦ hsurj hP0 hP_diff_0 hP_mem hP_min
  have hDg_eq : fderiv ℝ g θ₀ = (fderiv ℝ q θ₀).comp (fderiv ℝ P θ₀) := by
    have hfd := (hq_diff.hasFDerivAt.comp θ₀ hP_diff_0.hasFDerivAt).fderiv
    simpa [g, hP0] using hfd
  have hbij_eq : ∀ i j : Fin N, fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀) = bij i j := by
    intro i j
    rw [hDg_eq, ContinuousLinearMap.comp_apply, hDP]
    change fderiv ℝ q θ₀ (vertProj Φ θ₀ (lieBracket (lossGradField Φ (ℓ i))
      (lossGradField Φ (ℓ j)) θ₀)) = bij i j
    rw [lossGradField_vertProj_lieBracket hΦ (hℓ i) (hℓ j)]
    have hmem : vertCouplingMinus Φ θ₀ (us i) (us j) ∈ vertSpace Φ θ₀ :=
      (vertSpace Φ θ₀).smul_mem _
        ((vertSpace Φ θ₀).sub_mem
          (vertProj_mem_vertSpace Φ θ₀ _) (vertProj_mem_vertSpace Φ θ₀ _))
    rw [map_smul, fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hmem,
      smul_eq_mul, real_inner_comm]
    dsimp only [bij, holonomyCoeff]
    ring
  have hmain := euler_epoch_transposition_remainder_bound hN hr hM hL₁ hL₂ hG₁ hG₂ hh_pos hh_le
    hF_diff hF_bd hDF_bd hDF_lip hg_diff hDg_bd hDg_lip
  dsimp only [Fs, bij, Δ] at hbij_eq ⊢
  have hsum1 : (∑ i : Fin N, ∑ j : Fin N, if i < j then (fderiv ℝ g θ₀ (lieBracket (lossGradField Φ (ℓ i)) (lossGradField Φ (ℓ j)) θ₀)) ^ 2 else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then (holonomyCoeff Φ θ₀ a b (us i) (us j)) ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hbij_eq i j]
  have hsum2 : (∑ i : Fin N, (∑ j : Fin N, fderiv ℝ g θ₀ (lieBracket (lossGradField Φ (ℓ i)) (lossGradField Φ (ℓ j)) θ₀)) ^ 2) =
      ∑ i : Fin N, (∑ j : Fin N, holonomyCoeff Φ θ₀ a b (us i) (us j)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_congr rfl fun j _ => hbij_eq i j]
  dsimp only at hmain
  rw [hsum1, hsum2] at hmain
  exact hmain

/-- **Regression Witness for A35 Stage 2 (`O(h⁵ / N)` Non-Vacuity & Sharpness)**:
On `ℝ³` with `F₀(x) = (1, 0, 0)`, `F₁(x) = (0, x₀, x₀²)`, `g(x) = x₁ + x₂`, `θ₀ = 0`, `r = 1`, `N = 2`:
1. The exact reversal-variance difference equals `h⁴ / 16 + h⁵ / 16 + h⁶ / 64`, while the leading
   holonomy prediction `(h⁴ / (3 · 2⁴)) (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)` equals **`h⁴ / 16`**
   (showing the exact `Θ(h⁵)` remainder cannot be improved to `o(h⁵)`!);
2. `euler_epoch_transposition_remainder_bound` holds with explicit bounds `(M, L₁, L₂, G₁, G₂) = (2, 3, 2, 2, 0)`
   for ALL `0 < h ≤ 1/3`! -/
theorem a35_stage2_sharpness_witness (h : ℝ) (hh_pos : 0 < h) (hh_le : h ≤ 1 / 3) :
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
    let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
    let Fs : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i x =>
      match i with | 0 => e0 | 1 => x 0 • e1 + (x 0) ^ 2 • e2
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 1 + x 2
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let bij : Fin 2 → Fin 2 → ℝ := fun i j => fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀)
    let Δ : Equiv.Perm (Fin 2) → ℝ := fun π =>
      g (eulerEpoch (permFields Fs π) (h / 2) θ₀) -
      g (eulerEpoch (permFields Fs (revOrder π)) (h / 2) θ₀)
    permUnifExpect 2 (fun π => (Δ π) ^ 2) = h ^ 4 / 16 + h ^ 5 / 16 + h ^ 6 / 64 ∧
    (h ^ 4 / (3 * (2 : ℝ) ^ 4)) *
      ((∑ i : Fin 2, ∑ j : Fin 2, if i < j then (bij i j) ^ 2 else 0) +
       (∑ i : Fin 2, (∑ j : Fin 2, bij i j) ^ 2)) = h ^ 4 / 16 ∧
    |permUnifExpect 2 (fun π => (Δ π) ^ 2) - h ^ 4 / 16| ≤
      stage2Const 2 3 2 2 0 * (h ^ 5 / 2) := by
  intro e0 e1 e2 Fs g θ₀ bij Δ
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hDg_eq : ∀ x, fderiv ℝ g x = p1 + p2 := by
    intro x
    exact (p1.hasFDerivAt.add p2.hasFDerivAt).fderiv
  have hDF0 : ∀ x, fderiv ℝ (Fs 0) x = 0 := fun x => (hasFDerivAt_const e0 x).fderiv
  have hDF1 : ∀ x, fderiv ℝ (Fs 1) x = p0.smulRight e1 + ((2 * x 0) • p0).smulRight e2 := by
    intro x
    have h1 := (p0.hasFDerivAt (x := x)).smul_const e1
    have h2 := ((p0.hasFDerivAt (x := x)).pow 2).smul_const e2
    exact (h1.add h2).congr_fderiv (by ext v; simp [p0, pow_one, mul_assoc]) |>.fderiv
  -- Exact evaluation of b_{ij}
  have hb00 : bij 0 0 = 0 := by simp [bij, lieBracket]
  have hb11 : bij 1 1 = 0 := by simp [bij, lieBracket]
  have hb01 : bij 0 1 = 1 := by
    dsimp only [bij, lieBracket]
    rw [hDg_eq, hDF1, hDF0]
    simp [Fs, θ₀, e0, e1, e2, p0, p1, p2]
  have hb10 : bij 1 0 = -1 := by
    dsimp only [bij, lieBracket]
    rw [hDg_eq, hDF1, hDF0]
    simp [Fs, θ₀, e0, e1, e2, p0, p1, p2]
  have hlead : (h ^ 4 / (3 * (2 : ℝ) ^ 4)) *
      ((∑ i : Fin 2, ∑ j : Fin 2, if i < j then (bij i j) ^ 2 else 0) +
       (∑ i : Fin 2, (∑ j : Fin 2, bij i j) ^ 2)) = h ^ 4 / 16 := by
    have h01 : (0 : Fin 2) < 1 := by decide
    have h10 : ¬ (1 : Fin 2) < 0 := by decide
    simp only [Fin.sum_univ_two, hb00, hb01, hb10, hb11, h01, h10, lt_irrefl, ↓reduceIte]
    norm_num; ring
  -- Exact evaluation of 𝔼_π[Δ π²] over S₂ = {1, swap 0 1}
  have hS2_exact : permUnifExpect 2 (fun π => (Δ π) ^ 2) = h ^ 4 / 16 + h ^ 5 / 16 + h ^ 6 / 64 := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h0 : π 0 = 0 ∨ π 0 = 1 := by generalize π 0 = a; fin_cases a <;> simp
      rcases h0 with h0 | h0
      · left; refine Equiv.ext fun i => ?_; fin_cases i
        · exact h0
        · have hne : π 1 ≠ 0 := fun he => by
            have : (1 : Fin 2) = 0 := π.injective (he.trans h0.symm)
            exact absurd this (by decide)
          have h1 : π 1 = 0 ∨ π 1 = 1 := by generalize π 1 = a; fin_cases a <;> simp
          exact h1.resolve_left hne
      · right; refine Equiv.ext fun i => ?_; fin_cases i
        · simpa using h0
        · have hne : π 1 ≠ 1 := fun he => by
            have : (1 : Fin 2) = 0 := π.injective (he.trans h0.symm)
            exact absurd this (by decide)
          have h1 : π 1 = 0 ∨ π 1 = 1 := by generalize π 1 = a; fin_cases a <;> simp
          simpa using h1.resolve_right hne
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
      intro he; have := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) he; simp at this
    have hrev1 : revOrder (1 : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 :=
      Equiv.ext fun i => by fin_cases i <;> decide
    have hrev2 : revOrder (Equiv.swap (0 : Fin 2) 1) = 1 :=
      Equiv.ext fun i => by fin_cases i <;> decide
    have hΔ1 : Δ 1 = h ^ 2 / 4 + h ^ 3 / 8 := by
      simp only [Δ, hrev1, permFields, List.ofFn_succ, List.ofFn_zero, eulerEpoch, eulerStep,
        Fs, g, θ₀, e0, e1, e2, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Fin.isValue, Fin.succ_zero_eq_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      norm_num; ring
    have hΔ2 : Δ (Equiv.swap 0 1) = -(h ^ 2 / 4 + h ^ 3 / 8) := by
      simp only [Δ, hrev2, permFields, List.ofFn_succ, List.ofFn_zero, eulerEpoch, eulerStep,
        Fs, g, θ₀, e0, e1, e2, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Fin.isValue, Fin.succ_zero_eq_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      norm_num; ring
    unfold permUnifExpect
    rw [huniv, Finset.sum_pair hne, hΔ1, hΔ2]
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    rw [hcard]; norm_num; ring
  -- Apply Theorem 8 with (M, L₁, L₂, G₁, G₂) = (2, 3, 2, 2, 0)
  have hbound : |permUnifExpect 2 (fun π => (Δ π) ^ 2) - h ^ 4 / 16| ≤
      stage2Const 2 3 2 2 0 * (h ^ 5 / 2) := by
    have hmain := euler_epoch_transposition_remainder_bound (N := 2) (by norm_num)
      (Fs := Fs) (g := g) (θ₀ := θ₀) (r := 1) (M := 2) (L₁ := 3) (L₂ := 2) (G₁ := 2) (G₂ := 0)
      (h := h) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hh_pos (by
        rw [show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num, min_eq_right (by norm_num : (1 / 3 : ℝ) ≤ 1)]
        exact hh_le)
      (fun i x _ => by
        fin_cases i
        · exact (hasFDerivAt_const e0 x).differentiableAt
        · exact (((p0.hasFDerivAt (x := x)).smul_const e1).add
            (((p0.hasFDerivAt (x := x)).pow 2).smul_const e2)).differentiableAt)
      (fun i x hx => by
        have hx0 : |x 0| ≤ 1 := by
          have : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm, θ₀] using hx
          exact (PiLp.norm_apply_le x (0 : Fin 3)).trans this.le
        have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        have he1 : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        have he2 : ‖e2‖ = 1 := by simp [e2, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        fin_cases i
        · simp [Fs, he0]
        · calc ‖x 0 • e1 + (x 0) ^ 2 • e2‖
              ≤ ‖x 0 • e1‖ + ‖(x 0) ^ 2 • e2‖ := norm_add_le _ _
            _ = |x 0| + (x 0) ^ 2 := by
                rw [norm_smul, norm_smul, he1, he2, Real.norm_eq_abs,
                  Real.norm_of_nonneg (sq_nonneg _)]; ring
            _ ≤ 1 + 1 := add_le_add hx0 (by rw [← sq_abs]; nlinarith [abs_nonneg (x 0), hx0])
            _ = 2 := by norm_num)
      (fun i x hx => by
        have hx0 : |x 0| ≤ 1 := by
          have : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm, θ₀] using hx
          exact (PiLp.norm_apply_le x (0 : Fin 3)).trans this.le
        have he1 : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        have he2 : ‖e2‖ = 1 := by simp [e2, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        fin_cases i
        · rw [hDF0]; norm_num
        · rw [hDF1]
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
          have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v (0 : Fin 3)
          calc ‖v 0 • e1 + (2 * x 0 * v 0) • e2‖
              ≤ ‖v 0 • e1‖ + ‖(2 * x 0 * v 0) • e2‖ := norm_add_le _ _
            _ = |v 0| + 2 * |x 0| * |v 0| := by
                rw [norm_smul, norm_smul, he1, he2, mul_one, mul_one, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ ‖v‖ + 2 * 1 * ‖v‖ := by nlinarith [abs_nonneg (x 0), abs_nonneg (v 0)]
            _ = 3 * ‖v‖ := by ring)
      (fun i x _ y _ => by
        have he2 : ‖e2‖ = 1 := by simp [e2, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        fin_cases i
        · rw [hDF0, hDF0]; simp
        · rw [hDF1, hDF1]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v (0 : Fin 3)
          have hxy0 : |x 0 - y 0| ≤ ‖x - y‖ := by
            simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (0 : Fin 3)
          have hdiff : ((p0.smulRight e1 + ((2 * x 0) • p0).smulRight e2) -
              (p0.smulRight e1 + ((2 * y 0) • p0).smulRight e2)) v =
              (2 * (x 0 - y 0) * v 0) • e2 := by
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, p0,
              smul_eq_mul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            rw [add_sub_add_left_eq_sub, ← sub_smul]
            congr 1; ring
          rw [hdiff, norm_smul, he2, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |x 0 - y 0| * |v 0|
              ≤ 2 * ‖x - y‖ * ‖v‖ := mul_le_mul (mul_le_mul_of_nonneg_left hxy0 (by norm_num)) hv0 (abs_nonneg _) (by positivity))
      (fun x _ => (p1.hasFDerivAt.add p2.hasFDerivAt).differentiableAt)
      (fun x _ => by
        rw [hDg_eq]
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
        have h1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v (1 : Fin 3)
        have h2 : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v (2 : Fin 3)
        change |v 1 + v 2| ≤ 2 * ‖v‖
        exact (abs_add_le _ _).trans (by linarith))
      (fun x _ y _ => by rw [hDg_eq, hDg_eq]; simp)
    dsimp only [Δ, bij] at hmain ⊢
    rw [Nat.cast_ofNat] at hmain
    rw [hlead] at hmain
    exact hmain
  exact ⟨hS2_exact, hlead, hbound⟩

end TheoryLab.NNSubRiemannian.A35

