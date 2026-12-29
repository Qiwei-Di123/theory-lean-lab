import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
import TheoryLab.Support.BooleanFourierHypercontractivityAndArrow

/-!
# D35 (P1 Flagship #3, Stage 1): Initial Tangent-Space XOR Hardness & Gated-Tanh Signal Alignment

Formalizes Stage 1 of Flagship Conjecture **D35** from `topics/01_nn_subriemannian/CONJECTURES.md`
(reusing `TheoryLab.Support.BooleanFourierHypercontractivityAndArrow` [`A51`]):

For the smooth gated 2-layer network `f_θ(x) = (1/m) ∑_{r=1}^m a_r σ(w_rᵀ x)` with
`σ(z) = z * tanh z` on the Boolean hypercube `{±1}^d` (`Fin d → Bool`) and target `y = x_p x_q`
(`p ≠ q`), this module exports individually named, reusable theorems (zero mega-conjunctions):

1. `bessel_walsh_pair_projection_bound`:
   For ANY finite-dimensional subspace `V` of `L²({±1}^d)` (`EuclideanSpace ℝ (Fin d → Bool)`
   under `bInner`), summing squared projections onto all `C(d, 2)` orthonormal degree-2 Walsh
   characters gives `∑_{|S|=2} ‖P_V(χ_S)‖₂² ≤ dim(V)`.
2. `tangent_subspace_xor_expect_bound`:
   For ANY coordinate-exchangeable probability measure `μ` on `(a, W) : (Fin m → ℝ) × (Fin m → Fin d → ℝ)`
   (invariant under every `π ∈ S_d`), the initial affine tangent subspace `T_0 = span{1, ∂_a f, ∂_w f}`
   satisfies `𝔼_μ[‖P_{T_0}(x_p x_q)‖₂²] ≤ (1 + m (d + 1)) / C(d, 2)` for ALL `p ≠ q`.
3. `tangent_class_xor_risk_markov_bound` & `tangent_class_xor_risk_asymptotic`:
   For every `t > 0`, `Pr(∃ g ∈ T_0, R(g) < 1 - t) ≤ (1 + m (d + 1)) / (t * C(d, 2))`;
   for `m = ⌈8 log d⌉₊` and `t = (log d)⁻¹`, this drops below `d^{-1/4}` for all sufficiently large `d`.
4. `gatedTanh_even`, `gatedTanh_nonneg`, `gatedTanh_eq_silu_two_sub`, `contDiff_gatedTanh`,
   `hasDerivAt_gatedTanh`, `hasDerivAt_gatedTanh_deriv`, `gatedTanh_at_zero`,
   `gatedTanh_quad_approx_bound` (`0 ≤ z² - σ(z) ≤ z⁴ / 3`), and
   `gatedTanh_deriv_lin_approx_bound` (`|σ'(z) - 2 z| ≤ (4/3) |z|³`).
5. `xor_readout_alignment_bound` & `xor_weight_alignment_bound`:
   Reusing `A51.noise_stability_and_bonami_hypercontractivity` degree-1 hypercontractivity,
   for ALL `d`, ALL `p ≠ q`, and ALL `w ∈ ℝ^d`:
   - `|⟨σ(wᵀ x), x_p x_q⟩ - 2 w_p w_q| ≤ 3 ‖w‖₂⁴`;
   - `|⟨σ'(wᵀ x), x_q⟩ - 2 w_q| ≤ 4 ‖w‖₂³`.
6. `xor_two_coord_alignment_pos` & `d35_stage1_witness`:
   Exact strict positivity whenever `w` is supported on `{p, q}` with `w_p w_q > 0`, plus concrete
   numerical sanity checks.

Stage 2 (reused-sample full-batch GD convergence & population-risk upper bound `≤ 1/log d` on
`n = ⌈d log² d⌉` examples) will deepen this same file.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian.A51

namespace TheoryLab.NNSubRiemannian.D35

/-! ### Part 1: `L²({±1}^d)` Isometry & Bessel Bound Over Degree-2 Walsh Characters -/

/-- Isometric embedding of `{±1}^d → ℝ` (with uniform `L²` inner product `bInner`) into
`EuclideanSpace ℝ (Fin d → Bool)`. -/
noncomputable def toL2 {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    EuclideanSpace ℝ (Fin d → Bool) :=
  WithLp.toLp 2 fun x => (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * f x

lemma inner_toL2 {d : ℕ} (f g : (Fin d → Bool) → ℝ) :
    inner ℝ (toL2 f) (toL2 g) = bInner f g := by
  simp only [toL2, bInner, bExp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsq : ((Real.sqrt ((2 : ℝ) ^ d))⁻¹) ^ 2 = ((2 : ℝ) ^ d)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  calc ∑ x : Fin d → Bool,
          ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ * g x) * ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ * f x)
      = ∑ x : Fin d → Bool, ((Real.sqrt ((2 : ℝ) ^ d))⁻¹) ^ 2 * (f x * g x) :=
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, f x * g x := by
          rw [hsq, ← Finset.mul_sum]

lemma norm_sq_toL2 {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    ‖toL2 f‖ ^ 2 = bExp (fun x => f x ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2]
  simp [bInner, sq]

lemma norm_sq_toL2_sub {d : ℕ} (f g : (Fin d → Bool) → ℝ) :
    ‖toL2 f - toL2 g‖ ^ 2 = bExp (fun x => (f x - g x) ^ 2) := by
  have hsub : toL2 f - toL2 g = toL2 (fun x => f x - g x) := by
    ext x; simp [toL2, mul_sub]
  rw [hsub, norm_sq_toL2]

lemma orthonormal_walsh_L2 {d : ℕ} :
    Orthonormal ℝ (fun S : Finset (Fin d) => toL2 (walsh S)) := by
  rw [orthonormal_iff_ite]
  intro S T
  rw [inner_toL2, bInner_walsh]

/-- **Theorem 1 (`bessel_walsh_pair_projection_bound`)**:
For any submodule `V` of `L²({±1}^d)`, the sum of squared orthogonal-projection norms over all
`C(d, 2)` degree-2 Walsh characters is at most `finrank ℝ V`. -/
theorem bessel_walsh_pair_projection_bound {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d → Bool))) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => s.card = 2),
      ‖V.starProjection (toL2 (walsh S))‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ) := by
  let pairs := (Finset.univ : Finset (Finset (Fin d))).filter (fun s => s.card = 2)
  let b := stdOrthonormalBasis ℝ V
  have hproj_norm : ∀ u : EuclideanSpace ℝ (Fin d → Bool),
      ‖V.starProjection u‖ ^ 2 = ∑ k : Fin (Module.finrank ℝ V), (inner ℝ (b k : EuclideanSpace ℝ (Fin d → Bool)) u) ^ 2 := by
    intro u
    let pV : V := ⟨V.starProjection u, Submodule.starProjection_apply_mem V u⟩
    have hnorm : ‖V.starProjection u‖ = ‖pV‖ := rfl
    rw [hnorm, ← b.sum_sq_norm_inner_right pV]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    have hmem : (b k : EuclideanSpace ℝ (Fin d → Bool)) ∈ V := (b k).2
    have hdiff : u - V.starProjection u ∈ Vᗮ := by simp
    have hz : inner ℝ (b k : EuclideanSpace ℝ (Fin d → Bool)) (u - V.starProjection u) = 0 :=
      V.inner_right_of_mem_orthogonal hmem hdiff
    rw [inner_sub_right] at hz
    change inner ℝ (b k : EuclideanSpace ℝ (Fin d → Bool)) (V.starProjection u) =
      inner ℝ (b k : EuclideanSpace ℝ (Fin d → Bool)) u
    linarith
  calc ∑ S ∈ pairs, ‖V.starProjection (toL2 (walsh S))‖ ^ 2
      = ∑ S ∈ pairs, ∑ k : Fin (Module.finrank ℝ V),
          (inner ℝ (b k : EuclideanSpace ℝ (Fin d → Bool)) (toL2 (walsh S))) ^ 2 :=
        Finset.sum_congr rfl fun S _ => hproj_norm _
    _ = ∑ k : Fin (Module.finrank ℝ V), ∑ S ∈ pairs,
          (inner ℝ (b k : EuclideanSpace ℝ (Fin d → Bool)) (toL2 (walsh S))) ^ 2 :=
        Finset.sum_comm
    _ ≤ ∑ k : Fin (Module.finrank ℝ V), ‖(b k : EuclideanSpace ℝ (Fin d → Bool))‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc ∑ S ∈ pairs, (inner ℝ (b k : EuclideanSpace ℝ (Fin d → Bool)) (toL2 (walsh S))) ^ 2
            = ∑ S ∈ pairs, (inner ℝ (toL2 (walsh S)) (b k : EuclideanSpace ℝ (Fin d → Bool))) ^ 2 :=
                Finset.sum_congr rfl fun S _ => by rw [real_inner_comm]
          _ = ∑ S ∈ pairs, ‖inner ℝ (toL2 (walsh S)) (b k : EuclideanSpace ℝ (Fin d → Bool))‖ ^ 2 := by
                simp only [Real.norm_eq_abs, sq_abs]
          _ ≤ ‖(b k : EuclideanSpace ℝ (Fin d → Bool))‖ ^ 2 :=
                orthonormal_walsh_L2.sum_inner_products_le (b k : EuclideanSpace ℝ (Fin d → Bool))
    _ = ∑ _k : Fin (Module.finrank ℝ V), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hn : ‖(b k : EuclideanSpace ℝ (Fin d → Bool))‖ = 1 := b.orthonormal.1 k
        rw [hn, one_pow]
    _ = (Module.finrank ℝ V : ℝ) := by simp

/-! ### Part 2: Exchangeable Initial Tangent Subspace Lower Bound & Markov Inequality -/

/-- Action of coordinate permutation `π ∈ S_d` on Boolean inputs: `(permInput π x)_i = x_{π⁻¹ i}`. -/
def permInput {d : ℕ} (π : Equiv.Perm (Fin d)) (x : Fin d → Bool) : Fin d → Bool :=
  fun i => x (π.symm i)

/-- Action of coordinate permutation `π ∈ S_d` on 2-layer parameters `(a, W)`. -/
def permInit {d m : ℕ} (π : Equiv.Perm (Fin d))
    (ω : (Fin m → ℝ) × (Fin m → Fin d → ℝ)) :
    (Fin m → ℝ) × (Fin m → Fin d → ℝ) :=
  (ω.1, fun r j => ω.2 r (π.symm j))

/-- Unitary coordinate-permutation operator on `L²({±1}^d)`. -/
noncomputable def permL2 {d : ℕ} (π : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d → Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d → Bool) where
  toFun v := WithLp.toLp 2 fun x => v (permInput π.symm x)
  invFun v := WithLp.toLp 2 fun x => v (permInput π x)
  left_inv v := by
    ext x
    exact congrArg v.ofLp (funext fun i => by simp [permInput])
  right_inv v := by
    ext x
    exact congrArg v.ofLp (funext fun i => by simp [permInput])
  map_add' u v := by ext x; simp
  map_smul' c v := by ext x; simp
  norm_map' v := by
    let w : EuclideanSpace ℝ (Fin d → Bool) := WithLp.toLp 2 fun x => v (permInput π.symm x)
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [w, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
        { toFun := permInput π.symm, invFun := permInput π,
          left_inv := fun x => by ext i; simp [permInput],
          right_inv := fun x => by ext i; simp [permInput] }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    change ‖w‖ = ‖v‖
    nlinarith [norm_nonneg w, norm_nonneg v]

lemma permL2_toL2 {d : ℕ} (π : Equiv.Perm (Fin d)) (f : (Fin d → Bool) → ℝ) :
    permL2 π (toL2 f) = toL2 (fun x => f (permInput π.symm x)) := rfl

lemma permL2_walsh {d : ℕ} (π : Equiv.Perm (Fin d)) (S : Finset (Fin d)) :
    permL2 π (toL2 (walsh S)) = toL2 (walsh (S.map π.toEmbedding)) := by
  rw [permL2_toL2]
  ext x
  simp only [toL2, walsh, permInput, Equiv.symm_symm, Finset.prod_map, Equiv.toEmbedding_apply]

/-- Initial affine tangent feature family of `f_θ(x) = (1/m) ∑_{r=1}^m a_r σ(w_rᵀ x)`:
bias `1` (`none`), readout tangents `∂_{a_r} f`, and input-weight tangents `∂_{w_{r,j}} f`. -/
noncomputable def initTangentFamily {d m : ℕ} (σ : ℝ → ℝ)
    (ω : (Fin m → ℝ) × (Fin m → Fin d → ℝ)) :
    Option (Fin m ⊕ (Fin m × Fin d)) → EuclideanSpace ℝ (Fin d → Bool)
  | none => toL2 (fun _ => 1)
  | some (Sum.inl r) => toL2 (fun x => (m : ℝ)⁻¹ * σ (∑ j : Fin d, ω.2 r j * sgnB (x j)))
  | some (Sum.inr (r, j)) =>
      toL2 (fun x => (ω.1 r / (m : ℝ)) * deriv σ (∑ k : Fin d, ω.2 r k * sgnB (x k)) * sgnB (x j))

/-- Initial affine tangent subspace `T_0(ω) = span(initTangentFamily σ ω) ⊆ L²({±1}^d)`. -/
noncomputable def initTangentSubspace {d m : ℕ} (σ : ℝ → ℝ)
    (ω : (Fin m → ℝ) × (Fin m → Fin d → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d → Bool)) :=
  Submodule.span ℝ (Set.range (initTangentFamily σ ω))

lemma finrank_initTangentSubspace_le {d m : ℕ} (σ : ℝ → ℝ)
    (ω : (Fin m → ℝ) × (Fin m → Fin d → ℝ)) :
    Module.finrank ℝ (initTangentSubspace σ ω) ≤ 1 + m * (d + 1) := by
  have h1 := finrank_span_le_card (R := ℝ) (Set.range (initTangentFamily σ ω))
  have hcard : Fintype.card (Option (Fin m ⊕ (Fin m × Fin d))) = 1 + m * (d + 1) := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Module.finrank ℝ (initTangentSubspace σ ω)
      ≤ (Set.range (initTangentFamily σ ω)).toFinset.card := by
        simpa [Set.ncard_eq_toFinset_card'] using h1
    _ ≤ (Finset.univ : Finset (Option (Fin m ⊕ (Fin m × Fin d)))).card := by
        rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = 1 + m * (d + 1) := by rw [Finset.card_univ, hcard]

lemma initTangentSubspace_perm {d m : ℕ} (σ : ℝ → ℝ) (π : Equiv.Perm (Fin d))
    (ω : (Fin m → ℝ) × (Fin m → Fin d → ℝ)) :
    initTangentSubspace σ (permInit π ω) =
      (initTangentSubspace σ ω).map (permL2 π).toLinearMap := by
  have hdot : ∀ (r : Fin m) (x : Fin d → Bool),
      ∑ j : Fin d, ω.2 r (π.symm j) * sgnB (x j) =
      ∑ k : Fin d, ω.2 r k * sgnB (x (π k)) := by
    intro r x
    exact Fintype.sum_equiv π.symm _ _ fun j => by simp [Equiv.apply_symm_apply]
  let eIdx : Option (Fin m ⊕ (Fin m × Fin d)) ≃ Option (Fin m ⊕ (Fin m × Fin d)) :=
    Equiv.optionCongr (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.prodCongr (Equiv.refl (Fin m)) π))
  have hmap_fam : ∀ idx, permL2 π (initTangentFamily σ ω idx) =
      initTangentFamily σ (permInit π ω) (eIdx idx) := by
    intro idx
    cases idx with
    | none => simp [initTangentFamily, permL2_toL2, eIdx]
    | some s =>
        cases s with
        | inl r =>
            simp only [initTangentFamily, permL2_toL2, eIdx, Equiv.optionCongr_apply,
              Option.map_some, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
              permInput, Equiv.symm_symm, permInit]
            congr 1; funext x; rw [hdot]
        | inr rj =>
            rcases rj with ⟨r, j⟩
            simp only [initTangentFamily, permL2_toL2, eIdx, Equiv.optionCongr_apply,
              Option.map_some, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply,
              Equiv.refl_apply, Prod.map_apply, permInput, Equiv.symm_symm, permInit,
              Equiv.symm_apply_apply]
            congr 1; funext x; rw [hdot]
  have hrange : Set.range (initTangentFamily σ (permInit π ω)) =
      (permL2 π).toLinearMap '' Set.range (initTangentFamily σ ω) := by
    ext v; constructor
    · rintro ⟨idx', rfl⟩
      refine ⟨initTangentFamily σ ω (eIdx.symm idx'), ⟨eIdx.symm idx', rfl⟩, ?_⟩
      change permL2 π (initTangentFamily σ ω (eIdx.symm idx')) = _
      rw [hmap_fam, Equiv.apply_symm_apply]
    · rintro ⟨_, ⟨idx, rfl⟩, rfl⟩
      exact ⟨eIdx idx, (hmap_fam idx).symm⟩
  unfold initTangentSubspace
  rw [Submodule.map_span, hrange]

lemma proj_norm_sq_perm_equivariant {d m : ℕ} (σ : ℝ → ℝ) (π : Equiv.Perm (Fin d))
    (ω : (Fin m → ℝ) × (Fin m → Fin d → ℝ)) (S : Finset (Fin d)) :
    ‖(initTangentSubspace σ (permInit π ω)).starProjection (toL2 (walsh (S.map π.toEmbedding)))‖ ^ 2 =
    ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2 := by
  let V := initTangentSubspace σ ω
  let U := permL2 π
  let p := V.starProjection (toL2 (walsh S))
  have hp_mem : U p ∈ (initTangentSubspace σ (permInit π ω)) := by
    rw [initTangentSubspace_perm]
    exact ⟨p, Submodule.starProjection_apply_mem V _, rfl⟩
  have horth : U (toL2 (walsh S)) - U p ∈ (initTangentSubspace σ (permInit π ω))ᗮ := by
    rw [Submodule.mem_orthogonal, initTangentSubspace_perm]
    rintro _ ⟨v, hv, rfl⟩
    change inner ℝ (U v) (U (toL2 (walsh S)) - U p) = 0
    rw [← map_sub U, U.inner_map_map]
    exact V.inner_right_of_mem_orthogonal hv (by simp [p])
  have hproj_eq : (initTangentSubspace σ (permInit π ω)).starProjection (U (toL2 (walsh S))) = U p := by
    have h1 := (Submodule.starProjection_eq_self_iff).mpr hp_mem
    have h2 := (Submodule.starProjection_apply_eq_zero_iff
      (initTangentSubspace σ (permInit π ω))).mpr horth
    calc (initTangentSubspace σ (permInit π ω)).starProjection (U (toL2 (walsh S)))
        = (initTangentSubspace σ (permInit π ω)).starProjection
            (U p + (U (toL2 (walsh S)) - U p)) := by congr 1; abel
      _ = U p := by rw [map_add, h1, h2, add_zero]
  rw [← permL2_walsh π S, hproj_eq, U.norm_map]

/-- Existence of a coordinate permutation sending any 2-element subset `{p, q}` to `{p', q'}`. -/
private lemma exists_perm_map_pair {d : ℕ} {S T : Finset (Fin d)}
    (hS : S.card = 2) (hT : T.card = 2) :
    ∃ π : Equiv.Perm (Fin d), S.map π.toEmbedding = T := by
  rcases Finset.card_eq_two.mp hS with ⟨a, b, hab, rfl⟩
  rcases Finset.card_eq_two.mp hT with ⟨c, e, hce, rfl⟩
  let π₁ : Equiv.Perm (Fin d) := Equiv.swap a c
  let b' : Fin d := π₁ b
  have hb'_ne_c : b' ≠ c := fun h => hab (π₁.injective (by simp [b', π₁, h]))
  let π₂ : Equiv.Perm (Fin d) := Equiv.swap b' e
  refine ⟨π₁.trans π₂, ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply,
    Equiv.trans_apply]
  have h1 : π₂ (π₁ a) = c := by
    have hpa : π₁ a = c := Equiv.swap_apply_left a c
    rw [hpa]
    exact Equiv.swap_apply_of_ne_of_ne hb'_ne_c.symm hce
  have h2 : π₂ (π₁ b) = e := Equiv.swap_apply_left b' e
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, h1⟩
    · exact ⟨b, Or.inr rfl, h2⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (Flagship D35 Stage 1.1 — Exact Exchangeable Tangent-Space Projection Bound)**:
For ANY coordinate-exchangeable probability measure `μ` on `(Fin m → ℝ) × (Fin m → Fin d → ℝ)`
and ANY distinct `p ≠ q : Fin d`:
`𝔼_μ[‖P_{T_0(ω)}(x_p x_q)‖₂²] ≤ (1 + m (d + 1)) / C(d, 2)`. -/
theorem tangent_subspace_xor_expect_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ ≤
      ((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ) := by
  let pairs : Finset (Finset (Fin d)) :=
    (Finset.univ : Finset (Finset (Fin d))).filter (fun s => s.card = 2)
  have hcard_pairs : pairs.card = d.choose 2 := by
    have : pairs = Finset.powersetCard 2 (Finset.univ : Finset (Fin d)) := by
      ext s; simp [pairs, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpq_card : ({p, q} : Finset (Fin d)).card = 2 := Finset.card_pair hpq
  have hint : ∀ S ∈ pairs, MeasureTheory.Integrable
      (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ := by
    intro S hS
    have hScard : S.card = 2 := (Finset.mem_filter.mp hS).2
    refine MeasureTheory.Integrable.of_bound (hmeas S hScard) 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ≤ ‖toL2 (walsh S)‖ :=
      Submodule.norm_starProjection_apply_le _ _
    have hn : ‖toL2 (walsh S)‖ = 1 := orthonormal_walsh_L2.1 S
    nlinarith [norm_nonneg ((initTangentSubspace σ ω).starProjection (toL2 (walsh S)))]
  have heq_int : ∀ S ∈ pairs,
      ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2 ∂μ =
      ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ := by
    intro S hS
    rcases exists_perm_map_pair hpq_card (Finset.mem_filter.mp hS).2 with ⟨π, hπ⟩
    rw [← hπ]
    let e : ((Fin m → ℝ) × (Fin m → Fin d → ℝ)) ≃ₜ ((Fin m → ℝ) × (Fin m → Fin d → ℝ)) :=
      { toFun := permInit π
        invFun := permInit π.symm
        left_inv := fun ⟨a, W⟩ => by simp [permInit]
        right_inv := fun ⟨a, W⟩ => by simp [permInit]
        continuous_toFun := continuous_fst.prodMk
          (continuous_pi fun r => continuous_pi fun j =>
            (continuous_apply (π.symm j)).comp ((continuous_apply r).comp continuous_snd))
        continuous_invFun := continuous_fst.prodMk
          (continuous_pi fun r => continuous_pi fun j =>
            (continuous_apply (π j)).comp ((continuous_apply r).comp continuous_snd)) }
    let gFn : ((Fin m → ℝ) × (Fin m → Fin d → ℝ)) → ℝ := fun ω =>
      ‖(initTangentSubspace σ ω).starProjection
        (toL2 (walsh (({p, q} : Finset (Fin d)).map π.toEmbedding)))‖ ^ 2
    have hcomp : ∫ ω, gFn ω ∂μ = ∫ ω, gFn (permInit π ω) ∂μ := by
      have hmap : MeasureTheory.Measure.map (permInit π) μ = μ := (hexch π).map_eq
      calc ∫ ω, gFn ω ∂μ
          = ∫ ω, gFn ω ∂(MeasureTheory.Measure.map (permInit π) μ) := by rw [hmap]
        _ = ∫ ω, gFn (permInit π ω) ∂μ := e.measurableEmbedding.integral_map gFn
    calc ∫ ω, gFn ω ∂μ
        = ∫ ω, gFn (permInit π ω) ∂μ := hcomp
      _ = ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ := by
          congr 1; funext ω; exact proj_norm_sq_perm_equivariant σ π ω {p, q}
  have hsum_eq : (d.choose 2 : ℝ) *
      ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ =
      ∫ ω, ∑ S ∈ pairs, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2 ∂μ := by
    rw [MeasureTheory.integral_finset_sum pairs hint]
    calc (d.choose 2 : ℝ) *
          ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ
        = ∑ _S ∈ pairs,
            ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_pairs]
      _ = ∑ S ∈ pairs, ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2 ∂μ :=
          Finset.sum_congr rfl fun S hS => (heq_int S hS).symm
  have hsum_le :
      ∫ ω, ∑ S ∈ pairs, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2 ∂μ ≤
      ((1 + m * (d + 1) : ℕ) : ℝ) := by
    have hpt : ∀ ω, ∑ S ∈ pairs, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2 ≤
        ((1 + m * (d + 1) : ℕ) : ℝ) := fun ω => by
      exact_mod_cast (bessel_walsh_pair_projection_bound (initTangentSubspace σ ω)).trans
        (by exact_mod_cast finrank_initTangentSubspace_le σ ω)
    calc ∫ ω, ∑ S ∈ pairs, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2 ∂μ
        ≤ ∫ _ω, ((1 + m * (d + 1) : ℕ) : ℝ) ∂μ :=
          MeasureTheory.integral_mono (MeasureTheory.integrable_finset_sum pairs hint)
            (MeasureTheory.integrable_const _) hpt
      _ = ((1 + m * (d + 1) : ℕ) : ℝ) := by simp
  have hpairs_pos : (0 : ℝ) < (d.choose 2 : ℝ) := by
    have hd2 : 2 ≤ d := by
      have : 2 ≤ (Finset.univ : Finset (Fin d)).card :=
        Finset.card_le_card (Finset.subset_univ {p, q}) |>.trans_eq' hpq_card.symm
      simpa using this
    exact_mod_cast Nat.choose_pos hd2
  exact (le_div_iff₀' hpairs_pos).mpr (by linarith)

/-- Pythagorean lower bound: for any `g ∈ V`, the squared population XOR risk satisfies
`𝔼_x[(g(x) - x_p x_q)²] ≥ 1 - ‖P_V(x_p x_q)‖₂²`. -/
lemma subspace_xor_risk_ge {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d → Bool)))
    {g : (Fin d → Bool) → ℝ} (hg : toL2 g ∈ V) (S : Finset (Fin d)) :
    1 - ‖V.starProjection (toL2 (walsh S))‖ ^ 2 ≤
      bExp (fun x => (g x - walsh S x) ^ 2) := by
  let u := toL2 (walsh S)
  let p := V.starProjection u
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    have : ‖u‖ = 1 := orthonormal_walsh_L2.1 S
    rw [this, one_pow]
  have hpyth1 : ‖u - p‖ ^ 2 = 1 - ‖p‖ ^ 2 := by
    have horth : inner ℝ p (u - p) = 0 :=
      V.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem V u) (by simp [p])
    have := norm_add_sq_real p (u - p)
    rw [add_sub_cancel, horth, hu_norm] at this
    linarith
  have hpyth2 : ‖u - toL2 g‖ ^ 2 = ‖u - p‖ ^ 2 + ‖p - toL2 g‖ ^ 2 := by
    have hmem : p - toL2 g ∈ V := V.sub_mem (Submodule.starProjection_apply_mem V u) hg
    have horth : inner ℝ (u - p) (p - toL2 g) = 0 := by
      rw [real_inner_comm]
      exact V.inner_right_of_mem_orthogonal hmem (by simp [p])
    have := norm_add_sq_real (u - p) (p - toL2 g)
    rw [sub_add_sub_cancel, horth] at this
    linarith
  have hswap : bExp (fun x => (g x - walsh S x) ^ 2) = ‖u - toL2 g‖ ^ 2 := by
    rw [norm_sq_toL2_sub]
    congr 1; funext x; ring
  rw [hswap, hpyth2, hpyth1]
  linarith [sq_nonneg ‖p - toL2 g‖]

/-- **Theorem 3 (Flagship D35 Stage 1.1 — Markov High-Probability Risk Lower Bound)**:
For ANY coordinate-exchangeable initialization `μ` and ANY threshold `t > 0`:
`μ.real {ω | ∃ g, toL2 g ∈ T_0(ω) ∧ R(g) < 1 - t} ≤ ((1 + m (d + 1)) / C(d, 2)) / t`. -/
theorem tangent_class_xor_risk_markov_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - t} ≤
      (((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)) / t := by
  let f : (Fin m → ℝ) × (Fin m → Fin d → ℝ) → ℝ :=
    fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2
  have hsub : {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - t} ⊆
      {ω | t ≤ f ω} := by
    intro ω ⟨g, hg, hrisk⟩
    have hlow := subspace_xor_risk_ge (initTangentSubspace σ ω) hg {p, q}
    change t ≤ f ω
    linarith
  have hint : MeasureTheory.Integrable f μ := by
    refine MeasureTheory.Integrable.of_bound (hmeas {p, q} (Finset.card_pair hpq)) 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := Submodule.norm_starProjection_apply_le (initTangentSubspace σ ω) (toL2 (walsh {p, q}))
    have hn : ‖toL2 (walsh {p, q})‖ = 1 := orthonormal_walsh_L2.1 {p, q}
    nlinarith [norm_nonneg ((initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q})))]
  have hmarkov : t * μ.real {ω | t ≤ f ω} ≤ ∫ ω, f ω ∂μ :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => sq_nonneg _) hint t
  have hmono : μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - t} ≤ μ.real {ω | t ≤ f ω} :=
    MeasureTheory.measureReal_mono hsub
  have hexp := tangent_subspace_xor_expect_bound hexch hmeas hpq
  rw [le_div_iff₀ ht]
  calc μ.real _ * t ≤ μ.real {ω | t ≤ f ω} * t := mul_le_mul_of_nonneg_right hmono ht.le
    _ = t * μ.real {ω | t ≤ f ω} := mul_comm _ _
    _ ≤ ∫ ω, f ω ∂μ := hmarkov
    _ ≤ ((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ) := hexp

/-- **Corollary (`tangent_class_xor_risk_asymptotic`)**:
For `m = ⌈8 log d⌉₊` and `d ≥ 1216⁴`, the probability that ANY predictor in the initial affine
tangent space `T_0(ω)` achieves XOR risk `< 1 - 1 / log d` is at most `d^{-1/4}`! -/
theorem tangent_class_xor_risk_asymptotic {d : ℕ} (hd : 1216 ^ 4 ≤ d) {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin ⌈8 * Real.log (d : ℝ)⌉₊ → ℝ) ×
      (Fin ⌈8 * Real.log (d : ℝ)⌉₊ → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹} ≤
      (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set m : ℕ := ⌈8 * Real.log (d : ℝ)⌉₊
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (by norm_num : 3 ≤ 1216 ^ 4).trans hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog_gt1 : 1 < Real.log (d : ℝ) := by
    have he : Real.exp 1 < (d : ℝ) := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hd_ge3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (d : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hmarkov := tangent_class_xor_risk_markov_bound hexch hmeas hpq (inv_pos.mpr hlog_pos)
  refine hmarkov.trans ?_
  have hm_le : (m : ℝ) ≤ 9 * Real.log (d : ℝ) := by
    have hceil : (m : ℝ) < 8 * Real.log (d : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hnum_le : ((1 + m * (d + 1) : ℕ) : ℝ) ≤ 19 * (d : ℝ) * Real.log (d : ℝ) := by
    push_cast
    nlinarith
  have hch_eq : ((d.choose 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have h2 : 2 * d.choose 2 = d * (d - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
    have hcast : (2 : ℝ) * ((d.choose 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h2
      push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at this
      exact this
    linarith
  have hden_ge : (d : ℝ) ^ 2 / 4 ≤ ((d.choose 2 : ℕ) : ℝ) := by
    rw [hch_eq]; nlinarith
  have hlog_rpow : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hd_pos] at h1
    linarith
  have hpow4 : (1216 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
    have hd_cast : ((1216 : ℝ) ^ 4) ≤ (d : ℝ) := by exact_mod_cast hd
    have := Real.rpow_le_rpow (by positivity) hd_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (1216 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1216)] at this
    simpa using this
  have hsqrt_le : (Real.log (d : ℝ)) ^ 2 ≤ 16 * (d : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq := pow_le_pow_left₀ hlog_pos.le hlog_rpow 2
    rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hd_pos.le] at hsq
    rw [show (4 : ℝ) ^ 2 = 16 by norm_num,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num] at hsq
    exact hsq
  have hstep1 : (((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)) / (Real.log (d : ℝ))⁻¹ ≤
      76 * (Real.log (d : ℝ)) ^ 2 / (d : ℝ) := by
    rw [div_inv_eq_mul]
    have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 / 4 := by positivity
    have hq : ((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ) ≤
        (19 * (d : ℝ) * Real.log (d : ℝ)) / ((d : ℝ) ^ 2 / 4) :=
      div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    calc (((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)) * Real.log (d : ℝ)
        ≤ ((19 * (d : ℝ) * Real.log (d : ℝ)) / ((d : ℝ) ^ 2 / 4)) * Real.log (d : ℝ) :=
          mul_le_mul_of_nonneg_right hq hlog_pos.le
      _ = 76 * (Real.log (d : ℝ)) ^ 2 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
  refine hstep1.trans ?_
  have hstep2 : 76 * (Real.log (d : ℝ)) ^ 2 / (d : ℝ) ≤ 1216 * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 76)) hd_pos.le
    calc 76 * (Real.log (d : ℝ)) ^ 2 / (d : ℝ)
        ≤ 76 * (16 * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) := h1
      _ = 1216 * ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = 1216 * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hd_pos]; norm_num
  refine hstep2.trans ?_
  calc (1216 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow4 (Real.rpow_nonneg hd_pos.le _)
    _ = (d : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hd_pos]; norm_num

/-! ### Part 3: Smooth Gated-Tanh Activation `σ(z) = z * tanh z` -/

/-- Smooth even gated activation `σ(z) = z * tanh z = SiLU(2 z) - z`. -/
noncomputable def gatedTanh (z : ℝ) : ℝ := z * Real.tanh z

lemma gatedTanh_even (z : ℝ) : gatedTanh (-z) = gatedTanh z := by
  unfold gatedTanh
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
  ring

lemma gatedTanh_nonneg (z : ℝ) : 0 ≤ gatedTanh z := by
  rcases le_or_gt 0 z with hz | hz
  · exact mul_nonneg hz (by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hz) (Real.cosh_pos z).le)
  · rw [← gatedTanh_even]
    have hpos : 0 ≤ -z := by linarith
    exact mul_nonneg hpos (by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hpos) (Real.cosh_pos (-z)).le)

lemma gatedTanh_eq_silu_two_sub (z : ℝ) :
    gatedTanh z = (2 * z) / (1 + Real.exp (-2 * z)) - z := by
  unfold gatedTanh
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < 1 + Real.exp (-2 * z) := by positivity
  have h2 : 0 < Real.exp z + Real.exp (-z) := by positivity
  have hexp : Real.exp (-2 * z) = Real.exp (-z) / Real.exp z := by
    rw [show -2 * z = -z - z by ring, Real.exp_sub]
  rw [hexp]
  field_simp [h1.ne', h2.ne', (Real.exp_pos z).ne']
  ring

private lemma hasDerivAt_tanh_d35 (z : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh z ^ 2)⁻¹) z := by
  have heq : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have h := (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne'
  refine h.congr_deriv ?_
  have hpyth := Real.cosh_sq_sub_sinh_sq z
  field_simp [(Real.cosh_pos z).ne']
  linarith

lemma contDiff_gatedTanh : ContDiff ℝ ⊤ gatedTanh := by
  have ht : ContDiff ℝ ⊤ Real.tanh := by
    rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')
  exact contDiff_id.mul ht

lemma hasDerivAt_gatedTanh (z : ℝ) :
    HasDerivAt gatedTanh (Real.tanh z + z * (Real.cosh z ^ 2)⁻¹) z := by
  refine ((hasDerivAt_id z).mul (hasDerivAt_tanh_d35 z)).congr_deriv ?_
  dsimp only [id_eq]
  ring

lemma hasDerivAt_gatedTanh_deriv (z : ℝ) :
    HasDerivAt (deriv gatedTanh) (2 * (Real.cosh z ^ 2)⁻¹ * (1 - z * Real.tanh z)) z := by
  have hdeq : deriv gatedTanh = fun y => Real.tanh y + y * (Real.cosh y ^ 2)⁻¹ :=
    funext fun y => (hasDerivAt_gatedTanh y).deriv
  rw [hdeq]
  have hsech : HasDerivAt (fun y => (Real.cosh y ^ 2)⁻¹)
      (-2 * Real.tanh z * (Real.cosh z ^ 2)⁻¹) z := by
    have hpow : HasDerivAt (fun y : ℝ => Real.cosh y ^ 2) (2 * Real.cosh z * Real.sinh z) z := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (Real.hasDerivAt_cosh z).pow 2
    have hinv := hpow.inv (pow_ne_zero 2 (Real.cosh_pos z).ne')
    refine hinv.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos z).ne']
  refine ((hasDerivAt_tanh_d35 z).add ((hasDerivAt_id z).mul hsech)).congr_deriv ?_
  dsimp only [id_eq]
  ring

lemma gatedTanh_at_zero :
    gatedTanh 0 = 0 ∧ deriv gatedTanh 0 = 0 ∧ deriv (deriv gatedTanh) 0 = 2 := by
  refine ⟨by simp [gatedTanh], ?_, ?_⟩
  · rw [(hasDerivAt_gatedTanh 0).deriv]; simp
  · rw [(hasDerivAt_gatedTanh_deriv 0).deriv]; simp [Real.cosh_zero]

private lemma tanh_bounds_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ Real.tanh z ∧ Real.tanh z ≤ z ∧ z - z ^ 3 / 3 ≤ Real.tanh z := by
  have hsech_eq : ∀ y : ℝ, (Real.cosh y ^ 2)⁻¹ = 1 - Real.tanh y ^ 2 := fun y => by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have hpyth := Real.cosh_sq_sub_sinh_sq y
    field_simp [hch]
    linarith
  have hcont_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have h0 : 0 ≤ Real.tanh z := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hz) (Real.cosh_pos z).le
  have hmono1 : MonotoneOn (fun y : ℝ => y - Real.tanh y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub hcont_tanh).continuousOn
      (fun y _ => ((hasDerivAt_id y).sub (hasDerivAt_tanh_d35 y)).differentiableAt.differentiableWithinAt)
      (fun y _ => ?_)
    have hd : HasDerivAt (fun x : ℝ => x - Real.tanh x) (1 - (Real.cosh y ^ 2)⁻¹) y :=
      (hasDerivAt_id y).sub (hasDerivAt_tanh_d35 y)
    rw [hd.deriv, hsech_eq]
    nlinarith [sq_nonneg (Real.tanh y)]
  have hle : Real.tanh z ≤ z := by
    have := hmono1 (Set.left_mem_Ici) hz hz
    simp only [Real.tanh_zero, sub_zero] at this
    linarith
  have hmono2 : MonotoneOn (fun y : ℝ => Real.tanh y - (y - y ^ 3 / 3)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hcont_tanh.sub (continuous_id.sub ((continuous_pow 3).div_const 3))).continuousOn
      (fun y _ => ((hasDerivAt_tanh_d35 y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3))).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_)
    have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
    have hd : HasDerivAt (fun x : ℝ => Real.tanh x - (x - x ^ 3 / 3))
        ((Real.cosh y ^ 2)⁻¹ - (1 - 3 * y ^ 2 / 3)) y := by
      refine ((hasDerivAt_tanh_d35 y).sub
        ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3))).congr_deriv ?_
      ring
    rw [hd.deriv, hsech_eq]
    have hty_nn : 0 ≤ Real.tanh y := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hy0) (Real.cosh_pos y).le
    have hty_le : Real.tanh y ≤ y := by
      have := hmono1 (Set.left_mem_Ici) hy0 hy0
      simp only [Real.tanh_zero, sub_zero] at this; linarith
    nlinarith
  have hge : z - z ^ 3 / 3 ≤ Real.tanh z := by
    have := hmono2 (Set.left_mem_Ici) hz hz
    simp only [Real.tanh_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div] at this
    linarith
  exact ⟨h0, hle, hge⟩

/-- Sharp global quadratic-near-zero approximation bound:
`0 ≤ z² - gatedTanh z ≤ z⁴ / 3` for ALL `z ∈ ℝ`. -/
theorem gatedTanh_quad_approx_bound (z : ℝ) :
    0 ≤ z ^ 2 - gatedTanh z ∧ z ^ 2 - gatedTanh z ≤ z ^ 4 / 3 := by
  have hpos : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 2 - gatedTanh y ∧ y ^ 2 - gatedTanh y ≤ y ^ 4 / 3 := by
    intro y hy
    rcases tanh_bounds_nonneg hy with ⟨_, hle, hge⟩
    unfold gatedTanh
    constructor <;> nlinarith
  rcases le_or_gt 0 z with hz | hz
  · exact hpos z hz
  · have h := hpos (-z) (by linarith)
    rw [gatedTanh_even] at h
    simpa [show (-z) ^ 2 = z ^ 2 by ring, show (-z) ^ 4 = z ^ 4 by ring] using h

/-- Sharp global linear-near-zero derivative approximation bound:
`|deriv gatedTanh z - 2 z| ≤ (4/3) |z|³` for ALL `z ∈ ℝ`. -/
theorem gatedTanh_deriv_lin_approx_bound (z : ℝ) :
    |deriv gatedTanh z - 2 * z| ≤ (4 / 3 : ℝ) * |z| ^ 3 := by
  have hsech_eq : ∀ y : ℝ, (Real.cosh y ^ 2)⁻¹ = 1 - Real.tanh y ^ 2 := fun y => by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have hpyth := Real.cosh_sq_sub_sinh_sq y
    field_simp [hch]; linarith
  have hpos : ∀ y : ℝ, 0 ≤ y → |deriv gatedTanh y - 2 * y| ≤ (4 / 3 : ℝ) * y ^ 3 := by
    intro y hy
    rcases tanh_bounds_nonneg hy with ⟨h0, hle, hge⟩
    rw [(hasDerivAt_gatedTanh y).deriv, hsech_eq, abs_le]
    have htsq : Real.tanh y ^ 2 ≤ y ^ 2 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (Real.tanh y)]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]; exact hpos z hz
  · have hodd : deriv gatedTanh (-z) = -deriv gatedTanh z := by
      rw [(hasDerivAt_gatedTanh (-z)).deriv, (hasDerivAt_gatedTanh z).deriv,
        Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        Real.sinh_neg, Real.cosh_neg]
      ring
    have h := hpos (-z) (by linarith)
    rw [hodd, abs_of_neg hz] at *
    have habs : |-deriv gatedTanh z - 2 * (-z)| = |deriv gatedTanh z - 2 * z| := by
      rw [show -deriv gatedTanh z - 2 * (-z) = -(deriv gatedTanh z - 2 * z) by ring, abs_neg]
    rwa [habs] at h

/-! ### Part 4: Population-Gradient XOR Signal Alignment (Reusing `A51` Hypercontractivity) -/

/-- Linear pre-activation `z_w(x) = ∑_k w_k x_k` on `{±1}^d`. -/
def linPre {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) : ℝ :=
  ∑ k : Fin d, w k * sgnB (x k)

lemma bExp_linPre_sq {d : ℕ} (w : Fin d → ℝ) :
    bExp (fun x => linPre w x ^ 2) = ∑ k : Fin d, w k ^ 2 := by
  have h1 : ∀ x : Fin d → Bool, linPre w x = ∑ k : Fin d, w k * walsh {k} x := by
    intro x; simp [linPre, walsh]
  calc bExp (fun x => linPre w x ^ 2)
      = bExp (fun x => ∑ k : Fin d, ∑ l : Fin d, (w k * w l) * (walsh {k} x * walsh {l} x)) := by
          congr 1; funext x; rw [h1 x, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k : Fin d, ∑ l : Fin d, (w k * w l) * bInner (walsh {k}) (walsh {l}) := by
          simp_rw [bExp_sum, bExp_smul]; rfl
    _ = ∑ k : Fin d, w k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [bInner_walsh, sq]

lemma bExp_linPre_four_le {d : ℕ} (w : Fin d → ℝ) :
    bExp (fun x => linPre w x ^ 4) ≤ 9 * (∑ k : Fin d, w k ^ 2) ^ 2 := by
  have hdeg1 : ∀ S : Finset (Fin d), 1 < S.card → bHat (linPre w) S = 0 := by
    intro S hS
    have hlin : linPre w = fun x => ∑ k : Fin d, w k * walsh {k} x := by
      funext x; simp [linPre, walsh]
    rw [bHat, bInner, hlin]
    have hexp : (fun x => (∑ k : Fin d, w k * walsh {k} x) * walsh S x) =
        fun x => ∑ k : Fin d, w k * (walsh {k} x * walsh S x) := by
      funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, bExp_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [bExp_smul]
    change w k * bInner (walsh {k}) (walsh S) = 0
    rw [bInner_walsh]
    have hne : ({k} : Finset (Fin d)) ≠ S := by
      intro heq; rw [← heq] at hS; simp at hS
    simp [hne]
  have hhyp := (noise_stability_and_bonami_hypercontractivity).2.2.2.2.2.1 (d := 1) (linPre w) hdeg1
  simpa only [pow_one, bExp_linPre_sq] using hhyp

lemma bInner_linPre_sq_xor {d : ℕ} (w : Fin d → ℝ) {p q : Fin d} (hpq : p ≠ q) :
    bInner (fun x => linPre w x ^ 2) (walsh {p, q}) = 2 * w p * w q := by
  have h1 : ∀ x : Fin d → Bool, linPre w x ^ 2 =
      ∑ k : Fin d, ∑ l : Fin d, (w k * w l) * walsh (symmDiff {k} {l}) x := by
    intro x
    have hlin : linPre w x = ∑ k : Fin d, w k * walsh {k} x := by simp [linPre, walsh]
    rw [hlin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← walsh_mul {k} {l} x]; ring
  calc bInner (fun x => linPre w x ^ 2) (walsh {p, q})
      = bExp (fun x => ∑ k : Fin d, ∑ l : Fin d,
          (w k * w l) * (walsh (symmDiff {k} {l}) x * walsh {p, q} x)) := by
          unfold bInner; congr 1; funext x; dsimp only []; rw [h1 x, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k : Fin d, ∑ l : Fin d,
          (w k * w l) * bInner (walsh (symmDiff {k} {l})) (walsh {p, q}) := by
          simp_rw [bExp_sum, bExp_smul]; rfl
    _ = ∑ k : Fin d, ∑ l : Fin d,
          if (k = p ∧ l = q) ∨ (k = q ∧ l = p) then w k * w l else 0 := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [bInner_walsh]
          have hiff : symmDiff ({k} : Finset (Fin d)) {l} = {p, q} ↔
              (k = p ∧ l = q) ∨ (k = q ∧ l = p) := by
            constructor
            · intro heq
              have hkp : k ∈ ({p, q} : Finset (Fin d)) ∨ k = l := by
                by_cases hkl : k = l
                · exact Or.inr hkl
                · left; rw [← heq]; simp [Finset.mem_symmDiff, hkl]
              have hkl : k ≠ l := by
                intro h; subst h; rw [symmDiff_self] at heq
                have := congrArg Finset.card heq
                simp [Finset.card_pair hpq] at this
              have hk : k = p ∨ k = q := by
                have := hkp.resolve_right hkl
                simpa [Finset.mem_insert, Finset.mem_singleton] using this
              have hl : l = p ∨ l = q := by
                have : l ∈ ({p, q} : Finset (Fin d)) := by
                  rw [← heq]; simp [Finset.mem_symmDiff, hkl.symm]
                simpa [Finset.mem_insert, Finset.mem_singleton] using this
              rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
              · exact absurd rfl hkl
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hkl
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · ext z; by_cases h1 : z = k <;> by_cases h2 : z = l <;>
                  simp [Finset.mem_symmDiff, h1, h2, hpq, hpq.symm]
              · ext z; by_cases h1 : z = k <;> by_cases h2 : z = l <;>
                  simp [Finset.mem_symmDiff, h1, h2, hpq, hpq.symm]
          simp only [hiff, mul_ite, mul_one, mul_zero]
    _ = 2 * w p * w q := by
          have hterm : ∀ k : Fin d,
              (∑ l : Fin d, if (k = p ∧ l = q) ∨ (k = q ∧ l = p) then w k * w l else 0) =
              (if k = p then w p * w q else 0) + (if k = q then w q * w p else 0) := by
            intro k
            by_cases h1 : k = p
            · subst h1; simp [hpq]
            · by_cases h2 : k = q
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp; ring

/-- **Theorem 4 (Flagship D35 Stage 1.2 — Readout XOR Alignment Bound)**:
`|⟨σ(wᵀ x), x_p x_q⟩ - 2 w_p w_q| ≤ 3 ‖w‖₂⁴` for ALL `d`, ALL `p ≠ q`, ALL `w ∈ ℝ^d`. -/
theorem xor_readout_alignment_bound {d : ℕ} (w : Fin d → ℝ) {p q : Fin d} (hpq : p ≠ q) :
    |bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) - 2 * w p * w q| ≤
      3 * (∑ k : Fin d, w k ^ 2) ^ 2 := by
  rw [← bInner_linPre_sq_xor w hpq]
  have hsub : bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) -
      bInner (fun x => linPre w x ^ 2) (walsh {p, q}) =
      bExp (fun x => (gatedTanh (linPre w x) - linPre w x ^ 2) * walsh {p, q} x) := by
    unfold bInner bExp; rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub]
  calc |bExp (fun x => (gatedTanh (linPre w x) - linPre w x ^ 2) * walsh {p, q} x)|
      ≤ bExp (fun x => |(gatedTanh (linPre w x) - linPre w x ^ 2) * walsh {p, q} x|) := by
          unfold bExp; rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ bExp (fun x => linPre w x ^ 4 / 3) := by
          refine bExp_mono fun x => ?_
          rw [abs_mul]
          have hw1 : |walsh {p, q} x| = 1 := by
            simp only [walsh, Finset.prod_pair hpq, abs_mul]
            have ha : ∀ b : Bool, |sgnB b| = 1 := fun b => by cases b <;> norm_num [sgnB]
            rw [ha, ha, mul_one]
          rw [hw1, mul_one]
          rcases gatedTanh_quad_approx_bound (linPre w x) with ⟨hnn, hle⟩
          rw [show gatedTanh (linPre w x) - linPre w x ^ 2 = -(linPre w x ^ 2 - gatedTanh (linPre w x)) by ring,
            abs_neg, abs_of_nonneg hnn]
          exact hle
    _ = (3⁻¹ : ℝ) * bExp (fun x => linPre w x ^ 4) := by
          rw [show (fun x => linPre w x ^ 4 / 3) = fun x => (3⁻¹ : ℝ) * linPre w x ^ 4 by
            funext x; ring, bExp_smul]
    _ ≤ (3⁻¹ : ℝ) * (9 * (∑ k : Fin d, w k ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (bExp_linPre_four_le w) (by norm_num)
    _ = 3 * (∑ k : Fin d, w k ^ 2) ^ 2 := by ring

/-- **Theorem 5 (Flagship D35 Stage 1.2 — Weight-Gradient XOR Alignment Bound)**:
`|⟨σ'(wᵀ x), x_q⟩ - 2 w_q| ≤ 4 ‖w‖₂³` for ALL `d`, ALL `q`, ALL `w ∈ ℝ^d`. -/
theorem xor_weight_alignment_bound {d : ℕ} (w : Fin d → ℝ) (q : Fin d) :
    |bInner (fun x => deriv gatedTanh (linPre w x)) (fun x => sgnB (x q)) - 2 * w q| ≤
      4 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3 := by
  have hlin_inner : bInner (fun x => 2 * linPre w x) (fun x => sgnB (x q)) = 2 * w q := by
    have hlin : ∀ x : Fin d → Bool, 2 * linPre w x * sgnB (x q) =
        ∑ k : Fin d, (2 * w k) * (walsh {k} x * walsh {q} x) := by
      intro x; simp only [linPre, walsh, Finset.prod_singleton, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    unfold bInner
    simp_rw [hlin, bExp_sum, bExp_smul]
    change ∑ k : Fin d, (2 * w k) * bInner (walsh {k}) (walsh {q}) = 2 * w q
    simp [bInner_walsh]
  rw [← hlin_inner]
  have hsub : bInner (fun x => deriv gatedTanh (linPre w x)) (fun x => sgnB (x q)) -
      bInner (fun x => 2 * linPre w x) (fun x => sgnB (x q)) =
      bExp (fun x => (deriv gatedTanh (linPre w x) - 2 * linPre w x) * sgnB (x q)) := by
    unfold bInner bExp; rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub]
  have hcs : bExp (fun x => |linPre w x| ^ 3) ≤ 3 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3 := by
    have hsq : (bExp (fun x => |linPre w x| ^ 3)) ^ 2 ≤
        bExp (fun x => linPre w x ^ 2) * bExp (fun x => linPre w x ^ 4) := by
      have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → Bool))
        (fun x => |linPre w x|) (fun x => linPre w x ^ 2)
      have hl : ∑ x : Fin d → Bool, |linPre w x| * linPre w x ^ 2 =
          ∑ x : Fin d → Bool, |linPre w x| ^ 3 :=
        Finset.sum_congr rfl fun x _ => by rw [← sq_abs (linPre w x)]; ring
      have hr1 : ∑ x : Fin d → Bool, |linPre w x| ^ 2 = ∑ x : Fin d → Bool, linPre w x ^ 2 :=
        Finset.sum_congr rfl fun x _ => sq_abs _
      have hr2 : ∑ x : Fin d → Bool, (linPre w x ^ 2) ^ 2 = ∑ x : Fin d → Bool, linPre w x ^ 4 :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hl, hr1, hr2] at hc
      unfold bExp
      have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹ ^ 2 := by positivity
      calc (((2 : ℝ) ^ d)⁻¹ * ∑ x, |linPre w x| ^ 3) ^ 2
          = ((2 : ℝ) ^ d)⁻¹ ^ 2 * (∑ x, |linPre w x| ^ 3) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ d)⁻¹ ^ 2 * ((∑ x, linPre w x ^ 2) * ∑ x, linPre w x ^ 4) :=
            mul_le_mul_of_nonneg_left hc hpos
        _ = (((2 : ℝ) ^ d)⁻¹ * ∑ x, linPre w x ^ 2) * (((2 : ℝ) ^ d)⁻¹ * ∑ x, linPre w x ^ 4) := by
            ring
    have hrhs_le : bExp (fun x => linPre w x ^ 2) * bExp (fun x => linPre w x ^ 4) ≤
        (3 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3) ^ 2 := by
      rw [bExp_linPre_sq]
      have h4 := bExp_linPre_four_le w
      have hS_nn : 0 ≤ ∑ k : Fin d, w k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_rhs : (3 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3) ^ 2 =
          9 * (∑ k : Fin d, w k ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hS_nn]
        norm_num
      rw [hsq_rhs]
      calc (∑ k, w k ^ 2) * bExp (fun x => linPre w x ^ 4)
          ≤ (∑ k, w k ^ 2) * (9 * (∑ k, w k ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left h4 hS_nn
        _ = 9 * (∑ k, w k ^ 2) ^ 3 := by ring
    have hnn_l : 0 ≤ bExp (fun x => |linPre w x| ^ 3) := bExp_nonneg fun _ => by positivity
    have hnn_r : 0 ≤ 3 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3 := by positivity
    nlinarith
  calc |bExp (fun x => (deriv gatedTanh (linPre w x) - 2 * linPre w x) * sgnB (x q))|
      ≤ bExp (fun x => |(deriv gatedTanh (linPre w x) - 2 * linPre w x) * sgnB (x q)|) := by
          unfold bExp; rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ bExp (fun x => (4 / 3 : ℝ) * |linPre w x| ^ 3) := by
          refine bExp_mono fun x => ?_
          rw [abs_mul]
          have h1 : |sgnB (x q)| = 1 := by cases x q <;> norm_num [sgnB]
          rw [h1, mul_one]
          exact gatedTanh_deriv_lin_approx_bound (linPre w x)
    _ = (4 / 3 : ℝ) * bExp (fun x => |linPre w x| ^ 3) := bExp_smul _ _
    _ ≤ (4 / 3 : ℝ) * (3 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = 4 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3 := by ring

/-- Exact 2-coordinate alignment: for `w` supported on `{p, q}` (`p ≠ q`),
`⟨σ(wᵀ x), x_p x_q⟩ = (σ(w_p + w_q) - σ(w_p - w_q)) / 2`, strictly positive whenever `w_p * w_q > 0`. -/
theorem xor_two_coord_alignment_pos {d : ℕ} {w : Fin d → ℝ} {p q : Fin d}
    (hpq : p ≠ q) (hsupp : ∀ k : Fin d, k ≠ p → k ≠ q → w k = 0)
    (hpos : 0 < w p * w q) :
    bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) =
      (gatedTanh (w p + w q) - gatedTanh (w p - w q)) / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) := by
  have hval : ∀ x : Fin d → Bool, linPre w x = w p * sgnB (x p) + w q * sgnB (x q) := by
    intro x; unfold linPre
    have hsum : ∑ k : Fin d, w k * sgnB (x k) =
        ∑ k ∈ ({p, q} : Finset (Fin d)), w k * sgnB (x k) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hsupp k hk.1 hk.2]
    rw [hsum, Finset.sum_pair hpq]
  have hpair : bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) =
      (gatedTanh (w p + w q) - gatedTanh (w p - w q)) / 2 := by
    have hterm : ∀ x : Fin d → Bool,
        gatedTanh (linPre w x) * walsh {p, q} x =
        ((gatedTanh (w p + w q) - gatedTanh (w p - w q)) / 2) +
        ((gatedTanh (w p + w q) + gatedTanh (w p - w q)) / 2) * walsh {p, q} x := by
      intro x
      rw [hval x, walsh, Finset.prod_pair hpq]
      have he1 : gatedTanh (w q - w p) = gatedTanh (w p - w q) := by
        rw [← gatedTanh_even]; congr 1; ring
      have he2 : gatedTanh (-w p - w q) = gatedTanh (w p + w q) := by
        rw [← gatedTanh_even]; congr 1; ring
      have he3 : gatedTanh (-w q + w p) = gatedTanh (w p - w q) := by congr 1; ring
      have he4 : gatedTanh (-w p + -w q) = gatedTanh (w p + w q) := by
        rw [← gatedTanh_even]; congr 1; ring
      have he5 : gatedTanh (w p + -w q) = gatedTanh (w p - w q) := by congr 1; ring
      have he6 : gatedTanh (-w p + w q) = gatedTanh (w p - w q) := by
        rw [← gatedTanh_even]; congr 1; ring
      cases hp : x p <;> cases hq : x q <;>
        simp [sgnB, hp, hq, he1, he2, he3, he4, he5, he6] <;> ring
    unfold bInner
    simp_rw [hterm, bExp_add, bExp_const, bExp_smul, bExp_walsh]
    simp
  have hstrict : StrictMonoOn gatedTanh (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (contDiff_gatedTanh.continuous.continuousOn) (fun y hy => ?_)
    have hy_pos : 0 < y := by simpa [interior_Ici] using hy
    rw [(hasDerivAt_gatedTanh y).deriv]
    have hth : 0 < Real.tanh y := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hy_pos) (Real.cosh_pos y)
    have hsc : 0 < y * (Real.cosh y ^ 2)⁻¹ := by positivity
    linarith
  have hgt : gatedTanh (w p - w q) < gatedTanh (w p + w q) := by
    have habs : |w p - w q| < |w p + w q| := by
      have hsq : (w p - w q) ^ 2 < (w p + w q) ^ 2 := by nlinarith
      nlinarith [abs_nonneg (w p - w q), abs_nonneg (w p + w q),
        sq_abs (w p - w q), sq_abs (w p + w q)]
    have heq_abs : ∀ z : ℝ, gatedTanh |z| = gatedTanh z := fun z => by
      rcases le_or_gt 0 z with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, gatedTanh_even]
    rw [← heq_abs (w p - w q), ← heq_abs (w p + w q)]
    exact hstrict (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (abs_nonneg _)) habs
  exact ⟨hpair, by rw [hpair]; linarith⟩

/-- **Concrete Stage 1 Witness (`d35_stage1_witness`)**:
1. Dimension-vs-capacity ratio at `(d = 10, m = 1)` is `12/45 = 4/15 < 1`;
2. `gatedTanh 0 = 0`, `deriv gatedTanh 0 = 0`, `deriv² gatedTanh 0 = 2`, and `gatedTanh (log 2) = SiLU(2 log 2) - log 2`;
3. On `d = 4`, `w = (1/2, 1/2, 0, 0)`, exact XOR readout correlation is `gatedTanh 1 / 2 > 0`. -/
theorem d35_stage1_witness :
    ((1 + 1 * (10 + 1) : ℕ) : ℝ) / ((Nat.choose 10 2 : ℕ) : ℝ) = 4 / 15 ∧
    gatedTanh 0 = 0 ∧
    deriv gatedTanh 0 = 0 ∧
    deriv (deriv gatedTanh) 0 = 2 ∧
    gatedTanh (Real.log 2) = (2 * Real.log 2) / (1 + Real.exp (-2 * Real.log 2)) - Real.log 2 ∧
    let w : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1}) = gatedTanh 1 / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1}) := by
  let w : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
  have hratio : ((1 + 1 * (10 + 1) : ℕ) : ℝ) / ((Nat.choose 10 2 : ℕ) : ℝ) = 4 / 15 := by
    norm_num [Nat.choose]
  have h0 := gatedTanh_at_zero
  have hsilu := gatedTanh_eq_silu_two_sub (Real.log 2)
  have hsupp : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → w k = 0 := by
    intro k h0 h1; fin_cases k <;> simp_all [w]
  have hpos : 0 < w 0 * w 1 := by norm_num [w]
  have hal := xor_two_coord_alignment_pos (by decide : (0 : Fin 4) ≠ 1) hsupp hpos
  have heq : bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1}) = gatedTanh 1 / 2 := by
    rw [hal.1]
    simp [w, gatedTanh_at_zero.1]
    norm_num
  exact ⟨hratio, h0.1, h0.2.1, h0.2.2, hsilu, heq, hal.2⟩

end TheoryLab.NNSubRiemannian.D35
