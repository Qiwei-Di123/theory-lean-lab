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

end TheoryLab.NNSubRiemannian.A35

