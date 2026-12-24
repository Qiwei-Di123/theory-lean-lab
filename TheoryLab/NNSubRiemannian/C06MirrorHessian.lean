import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion
import TheoryLab.NNSubRiemannian.C05HolonomyShift

/-!
# C06: Proposition 3 — Mirror Descent / Hessian Integrability Obstruction

Formalizes Conjecture **C06** from `topics/01_nn_subriemannian/CONJECTURES.md`:
1. Defines the standard orthonormal basis `stdE i` of `EuclideanSpace ℝ (Fin N)` and proves the
   general horizontal Lie-bracket identity (`inner_horizField_lieBracket_eq`,
   `inner_horizField_horizProj_lieBracket_eq`):
   `⟪X_a, P_H[X_j, X_k]⟫ = X_j(K^{(2)}(a, k)) - X_k(K^{(2)}(a, j))`.
2. On a closed, invertible region where `K^{(2)}(x)(e_a, e_b) = K(Φ(x))_{ab}` and `g = K⁻¹`
   locally around `y = Φ(θ)`:
   - Proves the matrix inverse derivative identity `∑ r s, g_{ar} (∂_b K_{rs}) g_{sc} = -∂_b g_{ac}`
     (`sum_g_deriv_K_g_eq_neg_deriv_g`).
   - Proves the exact Proposition 3 identity (`mirror_obstruction_identity`):
     `∑ r j k, g_{ar} g_{jb} g_{kc} ⟪X_{e_r}, P_H[X_{e_j}, X_{e_k}]⟫ = ∂_c g_{ab} - ∂_b g_{ac}`.
   - Proves the exact vanishing equivalence (`horizProj_lieBracket_eq_zero_iff_codazzi`):
     `(∀ j k, P_H[X_{e_j}, X_{e_k}] = 0) ↔ (∀ a b c, ∂_c g_{ab} = ∂_b g_{ac})`.
3. Links the Codazzi flatness condition to Hessian potentials (`g = ∇² ψ`):
   - `hessian_satisfies_codazzi`: for any `C³` scalar potential `ψ`, its Hessian `g = ∇² ψ`
     satisfies `∂_c g_{ab} = ∂_b g_{ac}`.
   - `horizProj_lieBracket_eq_zero_of_hessian`: hence `P_H[X_{e_j}, X_{e_k}] = 0` on closed
     invertible regions where `g = ∇² ψ` locally.
   - `non_hessian_obstruction_witness` & `no_hessian_potential_for_non_hessian_witness`:
     `g(y₀, y₁) = diag(1 + y₁², 1)` at `y = (0, 1)` satisfies `∂₁ g₀₀ - ∂₀ g₀₁ = 2 ≠ 0`,
     proving no `C³` mirror-descent potential `ψ` with `g = ∇² ψ` can exist near `(0, 1)`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-- Standard orthonormal basis vector `e_i` of `EuclideanSpace ℝ (Fin N)`. -/
def stdE {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j => if j = i then (1 : ℝ) else 0

lemma inner_stdE_left {N : ℕ} (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (stdE i) x = x i := by
  simp [stdE, PiLp.inner_apply, RCLike.inner_apply]

lemma sum_smul_stdE {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, x i • stdE i = x := by
  ext j
  simp [stdE]

/-- Any horizontal vector `w ∈ H_θ = V_θ⊥` orthogonal to every `X_{e_p}(θ)` must be `0`. -/
lemma horizProj_eq_zero_of_forall_inner_horizField_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    (hΦ : DifferentiableAt ℝ Φ θ) {v : E}
    (hzero : ∀ p : Fin N, inner ℝ (horizField Φ (stdE p) θ) (horizProj Φ θ v) = 0) :
    horizProj Φ θ v = 0 := by
  have hmemV : horizProj Φ θ v ∈ vertSpace Φ θ := by
    change fderiv ℝ Φ θ (horizProj Φ θ v) = 0
    ext p
    have hp := hzero p
    rw [inner_horizField_eq_inner_fderiv (stdE p) hΦ, inner_stdE_left] at hp
    exact hp
  have hmemO : horizProj Φ θ v ∈ (vertSpace Φ θ)ᗮ := by
    simp [horizProj, vertProj]
  have hself : inner ℝ (horizProj Φ θ v) (horizProj Φ θ v) = 0 :=
    (vertSpace Φ θ).inner_right_of_mem_orthogonal hmemV hmemO
  exact inner_self_eq_zero.mp hself

/-- **C06 General Bracket Identity**:
`⟪X_a, [X_j, X_k]⟫ = X_j(K^{(2)}(a, k)) - X_k(K^{(2)}(a, j))` (cross terms cancel by Schwarz!). -/
theorem inner_horizField_lieBracket_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a j k : F) :
    inner ℝ (horizField Φ a θ) (lieBracket (horizField Φ j) (horizField Φ k) θ) =
      fderiv ℝ (fun x => ntk2 Φ x a k) θ (horizField Φ j θ) -
      fderiv ℝ (fun x => ntk2 Φ x a j) θ (horizField Φ k θ) := by
  rw [fderiv_ntk2_apply hΦ a k (horizField Φ j θ),
    fderiv_ntk2_apply hΦ a j (horizField Φ k θ),
    inner_add_right, inner_add_right]
  unfold rawCoupling lieBracket
  have hcancel : inner ℝ (horizField Φ j θ) (fderiv ℝ (horizField Φ a) θ (horizField Φ k θ)) =
      inner ℝ (horizField Φ k θ) (fderiv ℝ (horizField Φ a) θ (horizField Φ j θ)) :=
    inner_fderiv_horizField_symm a hΦ (horizField Φ k θ) (horizField Φ j θ)
  have h1 : inner ℝ (horizField Φ j θ) (fderiv ℝ (horizField Φ k) θ (horizField Φ a θ)) =
      inner ℝ (horizField Φ a θ) (fderiv ℝ (horizField Φ k) θ (horizField Φ j θ)) :=
    inner_fderiv_horizField_symm k hΦ (horizField Φ a θ) (horizField Φ j θ)
  have h2 : inner ℝ (horizField Φ k θ) (fderiv ℝ (horizField Φ j) θ (horizField Φ a θ)) =
      inner ℝ (horizField Φ a θ) (fderiv ℝ (horizField Φ j) θ (horizField Φ k θ)) :=
    inner_fderiv_horizField_symm j hΦ (horizField Φ a θ) (horizField Φ k θ)
  rw [hcancel, h1, h2, inner_sub_right]
  ring

/-- Same identity with the horizontal projection `P_H[X_j, X_k]`, since `X_a ⊥ V_θ`. -/
theorem inner_horizField_horizProj_lieBracket_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a j k : F) :
    inner ℝ (horizField Φ a θ) (horizProj Φ θ (lieBracket (horizField Φ j) (horizField Φ k) θ)) =
      fderiv ℝ (fun x => ntk2 Φ x a k) θ (horizField Φ j θ) -
      fderiv ℝ (fun x => ntk2 Φ x a j) θ (horizField Φ k θ) := by
  have hdiff : DifferentiableAt ℝ Φ θ := hΦ.differentiableAt (by norm_num)
  have hV : inner ℝ (horizField Φ a θ)
      (vertProj Φ θ (lieBracket (horizField Φ j) (horizField Φ k) θ)) = 0 := by
    rw [inner_horizField_eq_inner_fderiv a hdiff]
    have hker : fderiv ℝ Φ θ (vertProj Φ θ (lieBracket (horizField Φ j) (horizField Φ k) θ)) = 0 :=
      vertProj_mem_vertSpace Φ θ _
    rw [hker, inner_zero_right]
  rw [horizProj, inner_sub_right, hV, sub_zero]
  exact inner_horizField_lieBracket_eq hΦ a j k

/-- Chain rule on a closed region `K^{(2)}(x)(e_a, e_k) = K(Φ(x))_{ak}`:
`X_{e_j}(K^{(2)}(e_a, e_k)) = ∑ p, K(Φ θ)_{pj} * ∂_p K_{ak}(Φ θ)`. -/
lemma fderiv_ntk2_closed_eq_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    {K : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hK_diff : ∀ a k, DifferentiableAt ℝ (fun z => K z a k) (Φ θ))
    (hclosed : ∀ᶠ x in nhds θ, ∀ a k : Fin N,
      ntk2 Φ x (stdE a) (stdE k) = K (Φ x) a k)
    (a k j : Fin N) :
    fderiv ℝ (fun x => ntk2 Φ x (stdE a) (stdE k)) θ (horizField Φ (stdE j) θ) =
      ∑ p : Fin N, K (Φ θ) p j * fderiv ℝ (fun z => K z a k) (Φ θ) (stdE p) := by
  have hev : (fun x => ntk2 Φ x (stdE a) (stdE k)) =ᶠ[nhds θ] (fun x => K (Φ x) a k) :=
    hclosed.mono fun x hx => hx a k
  have hcomp : HasFDerivAt (fun x => K (Φ x) a k)
      ((fderiv ℝ (fun z => K z a k) (Φ θ)).comp (fderiv ℝ Φ θ)) θ :=
    (hK_diff a k).hasFDerivAt.comp θ hΦ.hasFDerivAt
  rw [hev.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : fderiv ℝ Φ θ (horizField Φ (stdE j) θ) =
      ∑ p : Fin N, K (Φ θ) p j • stdE p := by
    have h1 := sum_smul_stdE (fderiv ℝ Φ θ (horizField Φ (stdE j) θ))
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have hp : (fderiv ℝ Φ θ (horizField Φ (stdE j) θ)) p =
        inner ℝ (stdE p) (fderiv ℝ Φ θ (horizField Φ (stdE j) θ)) := (inner_stdE_left p _).symm
    rw [hp, ← inner_horizField_eq_inner_fderiv (stdE p) hΦ]
    have hcur := hclosed.self_of_nhds p j
    exact hcur
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]

/-- Matrix inverse derivative identity `∑ r s, g_{ar} (∂_b K_{rs}) g_{sc} = -∂_b g_{ac}`. -/
lemma sum_g_deriv_K_g_eq_neg_deriv_g
    {N : ℕ} {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N)}
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) y)
    (hg_diff : ∀ a r, DifferentiableAt ℝ (fun z => g z a r) y)
    (hgK : ∀ᶠ z in nhds y, g z * K z = 1)
    (hKg : K y * g y = 1)
    (a b c : Fin N) :
    ∑ r : Fin N, ∑ s : Fin N,
      g y a r * fderiv ℝ (fun z => K z r s) y (stdE b) * g y s c =
      -fderiv ℝ (fun z => g z a c) y (stdE b) := by
  have hrow : ∀ s : Fin N,
      ∑ r : Fin N, (fderiv ℝ (fun z => g z a r) y (stdE b) * K y r s +
        g y a r * fderiv ℝ (fun z => K z r s) y (stdE b)) = 0 := by
    intro s
    have hline : HasDerivAt (fun t : ℝ => y + t • stdE b) (stdE b) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (stdE b)).const_add y
    have hterm : ∀ r : Fin N, HasDerivAt (fun t : ℝ => g (y + t • stdE b) a r * K (y + t • stdE b) r s)
        (fderiv ℝ (fun z => g z a r) y (stdE b) * K y r s +
          g y a r * fderiv ℝ (fun z => K z r s) y (stdE b)) 0 := by
      intro r
      have hg_d : HasDerivAt (fun t : ℝ => g (y + t • stdE b) a r)
          (fderiv ℝ (fun z => g z a r) y (stdE b)) 0 := by
        have hc : HasFDerivAt (fun z => g z a r) (fderiv ℝ (fun z => g z a r) y) (y + (0 : ℝ) • stdE b) := by
          simpa only [zero_smul, add_zero] using (hg_diff a r).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hline
      have hK_d : HasDerivAt (fun t : ℝ => K (y + t • stdE b) r s)
          (fderiv ℝ (fun z => K z r s) y (stdE b)) 0 := by
        have hc : HasFDerivAt (fun z => K z r s) (fderiv ℝ (fun z => K z r s) y) (y + (0 : ℝ) • stdE b) := by
          simpa only [zero_smul, add_zero] using (hK_diff r s).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hline
      simpa only [zero_smul, add_zero] using hg_d.mul hK_d
    have hsum_d : HasDerivAt
        (fun t : ℝ => ∑ r : Fin N, g (y + t • stdE b) a r * K (y + t • stdE b) r s)
        (∑ r : Fin N, (fderiv ℝ (fun z => g z a r) y (stdE b) * K y r s +
          g y a r * fderiv ℝ (fun z => K z r s) y (stdE b))) 0 :=
      (HasDerivAt.sum (u := Finset.univ) fun r _ => hterm r).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp)
    have hltend : Filter.Tendsto (fun t : ℝ => y + t • stdE b) (nhds (0 : ℝ)) (nhds y) := by
      simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto
    have hev : (fun t : ℝ => ∑ r : Fin N, g (y + t • stdE b) a r * K (y + t • stdE b) r s)
        =ᶠ[nhds (0 : ℝ)] (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ) a s) := by
      filter_upwards [hltend.eventually hgK] with t ht
      have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M a s) ht
      simpa only [Matrix.mul_apply] using this
    have hconst_d : HasDerivAt
        (fun t : ℝ => ∑ r : Fin N, g (y + t • stdE b) a r * K (y + t • stdE b) r s) 0 0 :=
      (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
    exact hsum_d.unique hconst_d
  have hmul : ∑ s : Fin N, (∑ r : Fin N, (fderiv ℝ (fun z => g z a r) y (stdE b) * K y r s +
      g y a r * fderiv ℝ (fun z => K z r s) y (stdE b))) * g y s c = 0 := by
    simp [hrow]
  have hsplit : ∑ r : Fin N, ∑ s : Fin N,
      fderiv ℝ (fun z => g z a r) y (stdE b) * (K y r s * g y s c) +
      ∑ r : Fin N, ∑ s : Fin N,
      g y a r * fderiv ℝ (fun z => K z r s) y (stdE b) * g y s c = 0 := by
    rw [← hmul]
    simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun r s => fderiv ℝ (fun z => g z a r) y (stdE b) * (K y r s * g y s c))]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun r s => g y a r * (fderiv ℝ (fun z => K z r s) y (stdE b) * g y s c))]
  have hdelta : ∑ r : Fin N, ∑ s : Fin N,
      fderiv ℝ (fun z => g z a r) y (stdE b) * (K y r s * g y s c) =
      fderiv ℝ (fun z => g z a c) y (stdE b) := by
    have h1 : ∀ r : Fin N, ∑ s : Fin N, K y r s * g y s c = if r = c then 1 else 0 := by
      intro r
      have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M r c) hKg
      simpa only [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [← Finset.mul_sum, h1]
    simp
  rw [hdelta] at hsplit
  linarith

/-- **C06 Core Identity (Proposition 3 — Mirror Descent Obstruction)**:
On a closed invertible region where `K^{(2)}(x)(e_a, e_b) = K(Φ(x))_{ab}` and `g = K⁻¹`:
`∑ r j k, g_{ar} g_{jb} g_{kc} ⟪X_{e_r}, P_H[X_{e_j}, X_{e_k}]⟫ = ∂_c g_{ab} - ∂_b g_{ac}`. -/
theorem mirror_obstruction_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => g z r s) (Φ θ))
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin N,
      ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ᶠ z in nhds (Φ θ), g z * K z = 1)
    (hKg : K (Φ θ) * g (Φ θ) = 1)
    (a b c : Fin N) :
    ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c *
        inner ℝ (horizField Φ (stdE r) θ)
          (horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ)) =
      fderiv ℝ (fun z => g z a b) (Φ θ) (stdE c) -
      fderiv ℝ (fun z => g z a c) (Φ θ) (stdE b) := by
  have hΦ_diff : DifferentiableAt ℝ Φ θ := hΦ.differentiableAt (by norm_num)
  have hstep1 : ∀ r j k : Fin N,
      inner ℝ (horizField Φ (stdE r) θ)
        (horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ)) =
        (∑ p : Fin N, K (Φ θ) p j * fderiv ℝ (fun z => K z r k) (Φ θ) (stdE p)) -
        (∑ p : Fin N, K (Φ θ) p k * fderiv ℝ (fun z => K z r j) (Φ θ) (stdE p)) := by
    intro r j k
    rw [inner_horizField_horizProj_lieBracket_eq hΦ (stdE r) (stdE j) (stdE k),
      fderiv_ntk2_closed_eq_sum hΦ_diff hK_diff hclosed r k j,
      fderiv_ntk2_closed_eq_sum hΦ_diff hK_diff hclosed r j k]
  simp_rw [hstep1, mul_sub, Finset.sum_sub_distrib]
  have hcontract : ∀ (x y : Fin N),
      ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        g (Φ θ) a r * g (Φ θ) j x * g (Φ θ) k y *
          (∑ p : Fin N, K (Φ θ) p j * fderiv ℝ (fun z => K z r k) (Φ θ) (stdE p)) =
        -fderiv ℝ (fun z => g z a y) (Φ θ) (stdE x) := by
    intro x y
    have hKg_entry : ∀ p : Fin N,
        ∑ j : Fin N, K (Φ θ) p j * g (Φ θ) j x = if p = x then 1 else 0 := by
      intro p
      have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M p x) hKg
      simpa only [Matrix.mul_apply, Matrix.one_apply] using this
    calc ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          g (Φ θ) a r * g (Φ θ) j x * g (Φ θ) k y *
            (∑ p : Fin N, K (Φ θ) p j * fderiv ℝ (fun z => K z r k) (Φ θ) (stdE p))
        = ∑ r : Fin N, ∑ k : Fin N, ∑ p : Fin N,
            (∑ j : Fin N, K (Φ θ) p j * g (Φ θ) j x) *
              (g (Φ θ) a r * fderiv ℝ (fun z => K z r k) (Φ θ) (stdE p) * g (Φ θ) k y) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r : Fin N, ∑ k : Fin N,
            g (Φ θ) a r * fderiv ℝ (fun z => K z r k) (Φ θ) (stdE x) * g (Φ θ) k y := by
            simp_rw [hKg_entry]
            simp
      _ = -fderiv ℝ (fun z => g z a y) (Φ θ) (stdE x) :=
            sum_g_deriv_K_g_eq_neg_deriv_g hK_diff hg_diff hgK hKg a x y
  have hT1 := hcontract b c
  have hT2 : ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c *
        (∑ p : Fin N, K (Φ θ) p k * fderiv ℝ (fun z => K z r j) (Φ θ) (stdE p)) =
      -fderiv ℝ (fun z => g z a b) (Φ θ) (stdE c) := by
    rw [← hcontract c b]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hT1, hT2]
  ring

/-- **C06 Vanishing Equivalence (Proposition 3)**:
On a closed invertible region, `P_H[X_{e_j}, X_{e_k}] = 0` for all `j, k` if and only if
`g = (K^{(2)})⁻¹` satisfies the Codazzi / Hessian flatness condition
`∂_c g_{ab} = ∂_b g_{ac}` for all `a, b, c`. -/
theorem horizProj_lieBracket_eq_zero_iff_codazzi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => g z r s) (Φ θ))
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin N,
      ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ᶠ z in nhds (Φ θ), g z * K z = 1)
    (hKg : K (Φ θ) * g (Φ θ) = 1) :
    (∀ j k : Fin N,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0) ↔
    (∀ a b c : Fin N,
      fderiv ℝ (fun z => g z a b) (Φ θ) (stdE c) =
      fderiv ℝ (fun z => g z a c) (Φ θ) (stdE b)) := by
  have hgK0 : g (Φ θ) * K (Φ θ) = 1 := hgK.self_of_nhds
  constructor
  · intro hzero a b c
    have hid := mirror_obstruction_identity hΦ hK_diff hg_diff hclosed hgK hKg a b c
    have hlhs : ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c *
          inner ℝ (horizField Φ (stdE r) θ)
            (horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ)) = 0 := by
      simp [hzero]
    rw [hlhs] at hid
    linarith
  · intro hcod q s
    refine horizProj_eq_zero_of_forall_inner_horizField_eq_zero
      (hΦ.differentiableAt (by norm_num)) fun p => ?_
    have hKg_entry : ∀ u v : Fin N,
        ∑ a : Fin N, K (Φ θ) u a * g (Φ θ) a v = if u = v then 1 else 0 := by
      intro u v
      have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) hKg
      simpa only [Matrix.mul_apply, Matrix.one_apply] using this
    have hgK_entry : ∀ u v : Fin N,
        ∑ b : Fin N, g (Φ θ) u b * K (Φ θ) b v = if u = v then 1 else 0 := by
      intro u v
      have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) hgK0
      simpa only [Matrix.mul_apply, Matrix.one_apply] using this
    have hinv : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        K (Φ θ) p a * K (Φ θ) q b * K (Φ θ) s c *
          (∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c *
              inner ℝ (horizField Φ (stdE r) θ)
                (horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ))) =
        0 := by
      refine Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun b _ =>
          Finset.sum_eq_zero fun c _ => ?_
      rw [mirror_obstruction_identity hΦ hK_diff hg_diff hclosed hgK hKg a b c,
        hcod a b c, sub_self, mul_zero]
    have hK_symm : (K (Φ θ))ᵀ = K (Φ θ) := by
      ext r s
      change K (Φ θ) s r = K (Φ θ) r s
      rw [← hclosed.self_of_nhds s r, ← hclosed.self_of_nhds r s]
      exact ntk2_symm Φ θ (stdE s) (stdE r)
    have hg_symm : ∀ u v : Fin N, g (Φ θ) u v = g (Φ θ) v u := by
      have hgt : (g (Φ θ))ᵀ = g (Φ θ) := calc
        (g (Φ θ))ᵀ = (g (Φ θ))ᵀ * (K (Φ θ) * g (Φ θ)) := by rw [hKg, Matrix.mul_one]
        _ = ((g (Φ θ))ᵀ * (K (Φ θ))ᵀ) * g (Φ θ) := by rw [hK_symm, Matrix.mul_assoc]
        _ = (K (Φ θ) * g (Φ θ))ᵀ * g (Φ θ) := by rw [Matrix.transpose_mul]
        _ = g (Φ θ) := by rw [hKg, Matrix.transpose_one, Matrix.one_mul]
      intro u v
      have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) hgt
      exact this.symm
    let B : Fin N → Fin N → Fin N → ℝ := fun r j k =>
      inner ℝ (horizField Φ (stdE r) θ)
        (horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ))
    have hback : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        K (Φ θ) p a * K (Φ θ) q b * K (Φ θ) s c *
          (∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c * B r j k) = B p q s := by
      have hpull :
          ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            K (Φ θ) p a * K (Φ θ) q b * K (Φ θ) s c *
              (∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
                g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c * B r j k) =
          ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (∑ a : Fin N, K (Φ θ) p a * g (Φ θ) a r) *
            (∑ b : Fin N, K (Φ θ) q b * g (Φ θ) b j) *
            (∑ c : Fin N, K (Φ θ) s c * g (Φ θ) c k) * B r j k := by
        let F : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℝ := fun a b c r j k =>
          K (Φ θ) p a * g (Φ θ) a r * (K (Φ θ) q b * g (Φ θ) b j) *
            (K (Φ θ) s c * g (Φ θ) c k) * B r j k
        have h1 : ∀ a b c : Fin N,
            K (Φ θ) p a * K (Φ θ) q b * K (Φ θ) s c *
              (∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
                g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c * B r j k) =
            ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N, F a b c r j k := by
          intro a b c
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          dsimp only [F]
          rw [hg_symm j b, hg_symm k c]; ring
        have h2 : ∀ r j k : Fin N,
            (∑ a : Fin N, K (Φ θ) p a * g (Φ θ) a r) *
            (∑ b : Fin N, K (Φ θ) q b * g (Φ θ) b j) *
            (∑ c : Fin N, K (Φ θ) s c * g (Φ θ) c k) * B r j k =
            ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, F a b c r j k := by
          intro r j k
          have hstep : ∀ (x y z : Fin N → ℝ) (w : ℝ),
              (∑ a, x a) * (∑ b, y b) * (∑ c, z c) * w =
                ∑ a, ∑ b, ∑ c, x a * y b * z c * w := by
            intro x y z w
            calc (∑ a, x a) * (∑ b, y b) * (∑ c, z c) * w
                = (∑ a, x a) * ((∑ b, y b) * ((∑ c, z c) * w)) := by ring
              _ = ∑ a, x a * ((∑ b, y b) * ((∑ c, z c) * w)) := by rw [Finset.sum_mul]
              _ = ∑ a, ∑ b, x a * (y b * ((∑ c, z c) * w)) :=
                    Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul, Finset.mul_sum]
              _ = ∑ a, ∑ b, ∑ c, x a * y b * z c * w :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun c _ => by ring
          exact hstep _ _ _ _
        have swap13 : ∀ (G : Fin N → Fin N → Fin N → Fin N → ℝ),
            ∑ u, ∑ r, ∑ j, ∑ k, G u r j k = ∑ r, ∑ j, ∑ k, ∑ u, G u r j k := by
          intro G
          calc ∑ u, ∑ r, ∑ j, ∑ k, G u r j k
              = ∑ r, ∑ u, ∑ j, ∑ k, G u r j k := Finset.sum_comm
            _ = ∑ r, ∑ j, ∑ u, ∑ k, G u r j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r, ∑ j, ∑ k, ∑ u, G u r j k :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        calc ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              K (Φ θ) p a * K (Φ θ) q b * K (Φ θ) s c *
                (∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
                  g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c * B r j k)
            = ∑ a, ∑ b, ∑ c, ∑ r, ∑ j, ∑ k, F a b c r j k :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => h1 a b c
          _ = ∑ a, ∑ b, ∑ r, ∑ j, ∑ k, ∑ c, F a b c r j k :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => swap13 _
          _ = ∑ a, ∑ r, ∑ j, ∑ k, ∑ b, ∑ c, F a b c r j k :=
                Finset.sum_congr rfl fun _ _ => swap13 _
          _ = ∑ r, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, F a b c r j k :=
                swap13 _
          _ = ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
                (∑ a : Fin N, K (Φ θ) p a * g (Φ θ) a r) *
                (∑ b : Fin N, K (Φ θ) q b * g (Φ θ) b j) *
                (∑ c : Fin N, K (Φ θ) s c * g (Φ θ) c k) * B r j k :=
                Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => (h2 r j k).symm
      rw [hpull]
      simp_rw [hKg_entry]
      simp
    exact hback.symm.trans hinv

/-- **Hessian Potential Sufficient Condition**:
For any `C³` scalar mirror-descent potential `ψ`, its Hessian matrix `g_{ab} = ∂_a ∂_b ψ`
satisfies the Codazzi flatness condition `∂_c g_{ab} = ∂_b g_{ac}` by Schwarz symmetry! -/
theorem hessian_satisfies_codazzi
    {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)}
    (hψ : ContDiffAt ℝ 3 ψ y) (a b c : Fin N) :
    let hess : EuclideanSpace ℝ (Fin N) → Fin N → Fin N → ℝ :=
      fun z i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))
    fderiv ℝ (fun z => hess z a b) y (stdE c) =
    fderiv ℝ (fun z => hess z a c) y (stdE b) := by
  intro hess
  have h1 : ContDiffAt ℝ 2 (fun z => fderiv ℝ ψ z (stdE a)) y := by
    have hfd : ContDiffAt ℝ 2 (fderiv ℝ ψ) y := hψ.fderiv_right (m := 2) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (stdE a)).contDiff.contDiffAt.comp y hfd
  have hhess_eq : ∀ p : Fin N, (fun z => hess z a p) =ᶠ[nhds y]
      (fun z => inner ℝ (stdE p) (gradient (fun u => fderiv ℝ ψ u (stdE a)) z)) := by
    intro p
    filter_upwards [hψ.eventually (by norm_num)] with z hz
    have hsym : inner ℝ (stdE p) (fderiv ℝ (gradient ψ) z (stdE a)) =
        inner ℝ (stdE a) (fderiv ℝ (gradient ψ) z (stdE p)) :=
      inner_fderiv_gradient_symm (hz.of_le (by norm_num)) (stdE a) (stdE p)
    rw [show hess z a p = inner ℝ (stdE p) (fderiv ℝ (gradient ψ) z (stdE a)) from rfl]
    have hfd_z : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
      (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hgrad_z : HasGradientAt (fun u => fderiv ℝ ψ u (stdE a))
        (gradient (fun u => fderiv ℝ ψ u (stdE a)) z) z :=
      (((ContinuousLinearMap.apply ℝ ℝ (stdE a)).differentiableAt.comp z hfd_z)).hasGradientAt
    have hfd_h := hasGradientAt_iff_hasFDerivAt.mp hgrad_z
    have hev_p := congrArg (fun L => L (stdE p)) hfd_h.fderiv
    dsimp only at hev_p
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hev_p
    rw [← hev_p]
    have hcomp_p : fderiv ℝ (fun u => fderiv ℝ ψ u (stdE a)) z (stdE p) =
        fderiv ℝ (fderiv ℝ ψ) z (stdE p) (stdE a) := by
      have hc := (ContinuousLinearMap.apply ℝ ℝ (stdE a)).hasFDerivAt.comp z hfd_z.hasFDerivAt
      rw [show (fun u => fderiv ℝ ψ u (stdE a)) =
        (ContinuousLinearMap.apply ℝ ℝ (stdE a)) ∘ (fderiv ℝ ψ) from rfl, hc.fderiv]
      rfl
    rw [hcomp_p]
    let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toLinearIsometry.toContinuousLinearMap
    have hgrad_fd : HasFDerivAt (gradient ψ) (L.comp (fderiv ℝ (fderiv ℝ ψ) z)) z :=
      L.hasFDerivAt.comp z hfd_z.hasFDerivAt
    rw [hsym, hgrad_fd.fderiv, ContinuousLinearMap.comp_apply, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply]
    change (InnerProductSpace.toDual ℝ _ ((InnerProductSpace.toDual ℝ _).symm _)) _ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hderiv_eq : ∀ p : Fin N,
      fderiv ℝ (fun z => hess z a p) y (stdE (if p = b then c else b)) =
      inner ℝ (stdE p) (fderiv ℝ (gradient (fun u => fderiv ℝ ψ u (stdE a))) y
        (stdE (if p = b then c else b))) := by
    intro p
    rw [(hhess_eq p).fderiv_eq]
    have hdiff_g : DifferentiableAt ℝ (gradient (fun u => fderiv ℝ ψ u (stdE a))) y := by
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ (fun u => fderiv ℝ ψ u (stdE a))) y :=
        (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toLinearIsometry.toContinuousLinearMap
      exact L.differentiableAt.comp y hfd1
    have hlin := (innerSL ℝ (stdE p)).hasFDerivAt.comp y hdiff_g.hasFDerivAt
    rw [show (fun z => inner ℝ (stdE p) (gradient (fun u => fderiv ℝ ψ u (stdE a)) z)) =
      (innerSL ℝ (stdE p)) ∘ (gradient (fun u => fderiv ℝ ψ u (stdE a))) from rfl, hlin.fderiv]
    rfl
  have hL := hderiv_eq b
  have hR := hderiv_eq c
  simp only [if_true] at hL
  by_cases hbc : b = c
  · subst hbc; rfl
  · have hcb : c ≠ b := Ne.symm hbc
    simp only [hcb, if_false] at hR
    rw [hL, hR]
    exact inner_fderiv_gradient_symm h1 (stdE c) (stdE b)

/-- **Concrete Non-Hessian Obstruction Witness**:
For the symmetric positive-definite metric `g(y₀, y₁) = diag(1 + y₁², 1)` at `y = (0, 1)`,
`∂₁ g₀₀ - ∂₀ g₀₁ = 2 ≠ 0`, violating Codazzi flatness! -/
theorem non_hessian_obstruction_witness :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z i j =>
      match i, j with
      | 0, 0 => 1 + z 1 ^ 2
      | 1, 1 => 1
      | _, _ => 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    fderiv ℝ (fun z => g z 0 0) y (stdE 1) - fderiv ℝ (fun z => g z 0 1) y (stdE 0) = 2 := by
  intro g y
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => z 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hfd00 : HasFDerivAt (fun z => g z 0 0) (p1 y • p1 + p1 y • p1) y := by
    have hfun : (fun z => g z 0 0) = fun z => 1 + p1 z * p1 z := by
      funext z; simp [g, p1, sq]
    rw [hfun]
    simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) y).add (p1.hasFDerivAt.mul p1.hasFDerivAt)
  have hfd01 : fderiv ℝ (fun z => g z 0 1) y (stdE 0) = 0 := by
    have hfun : (fun z => g z 0 1) = fun _ => (0 : ℝ) := rfl
    rw [hfun, (hasFDerivAt_const (0 : ℝ) y).fderiv]
    simp
  rw [hfd00.fderiv, hfd01]
  simp [p1, y, stdE]
  norm_num

/-- Corollary: if `g = (K^{(2)})⁻¹` coincides locally around `Φ θ` with the Hessian `∇² ψ` of a
`C³` potential `ψ`, then the horizontal Lie bracket vanishes: `P_H[X_{e_j}, X_{e_k}] = 0`. -/
theorem horizProj_lieBracket_eq_zero_of_hessian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => g z r s) (Φ θ))
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin N,
      ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ᶠ z in nhds (Φ θ), g z * K z = 1)
    (hKg : K (Φ θ) * g (Φ θ) = 1)
    (hψ : ContDiffAt ℝ 3 ψ (Φ θ))
    (hg_hess : ∀ᶠ z in nhds (Φ θ), ∀ i j : Fin N,
      g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))) :
    ∀ j k : Fin N,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0 := by
  refine (horizProj_lieBracket_eq_zero_iff_codazzi hΦ hK_diff hg_diff hclosed hgK hKg).mpr ?_
  intro a b c
  have hcod := hessian_satisfies_codazzi hψ a b c
  have hab : (fun z => g z a b) =ᶠ[nhds (Φ θ)]
      fun z => inner ℝ (stdE b) (fderiv ℝ (gradient ψ) z (stdE a)) :=
    hg_hess.mono fun z hz => hz a b
  have hac : (fun z => g z a c) =ᶠ[nhds (Φ θ)]
      fun z => inner ℝ (stdE c) (fderiv ℝ (gradient ψ) z (stdE a)) :=
    hg_hess.mono fun z hz => hz a c
  rw [hab.fderiv_eq, hac.fderiv_eq]
  exact hcod

/-- No `C³` scalar potential `ψ` can satisfy `g = ∇² ψ` in a neighborhood of `(0, 1)` for the
non-Hessian witness metric `g(y₀, y₁) = diag(1 + y₁², 1)`. -/
theorem no_hessian_potential_for_non_hessian_witness :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z i j =>
      match i, j with
      | 0, 0 => 1 + z 1 ^ 2
      | 1, 1 => 1
      | _, _ => 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 2,
          g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  intro g y ⟨ψ, hψ, heq⟩
  have hcod := hessian_satisfies_codazzi hψ 0 0 1
  dsimp only at hcod
  have h00 : (fun z => g z 0 0) =ᶠ[nhds y]
      fun z => inner ℝ (stdE 0) (fderiv ℝ (gradient ψ) z (stdE 0)) :=
    heq.mono fun z hz => hz 0 0
  have h01 : (fun z => g z 0 1) =ᶠ[nhds y]
      fun z => inner ℝ (stdE 1) (fderiv ℝ (gradient ψ) z (stdE 0)) :=
    heq.mono fun z hz => hz 0 1
  rw [← h00.fderiv_eq, ← h01.fderiv_eq] at hcod
  dsimp only [g, y] at hcod
  have hne := non_hessian_obstruction_witness
  dsimp only at hne
  linarith

end TheoryLab.NNSubRiemannian
