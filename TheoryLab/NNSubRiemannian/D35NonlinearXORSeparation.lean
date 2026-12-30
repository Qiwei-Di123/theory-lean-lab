import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
import TheoryLab.Support.BooleanFourierHypercontractivityAndArrow
import TheoryLab.Support.RademacherMatrixConc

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
        Finset.card_le_card (Finset.subset_univ {p, q}) |>.trans_eq' hpq_card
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
      have he5 : gatedTanh (w p + -w q) = gatedTanh (w p - w q) := by rw [← sub_eq_add_neg]
      have he6 : gatedTanh (-w p + w q) = gatedTanh (w p - w q) := by
        rw [← gatedTanh_even]; congr 1; ring
      cases hp : x p <;> cases hq : x q <;>
        simp [sgnB, he1, he2, he3, he4, he5, he6] <;> ring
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

/-! ### Part 5 (Stage 2): Global `gatedTanh` Regularity & Phase-1 Scalar Dynamics Bounds -/

private lemma sech_sq_eq (z : ℝ) : (Real.cosh z ^ 2)⁻¹ = 1 - Real.tanh z ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hch : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have hpyth := Real.cosh_sq_sub_sinh_sq z
  field_simp [hch]; linarith

private lemma abs_tanh_le_one (z : ℝ) : |Real.tanh z| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos z),
    div_le_one (Real.cosh_pos z)]
  have hpyth := Real.cosh_sq_sub_sinh_sq z
  nlinarith [sq_abs (Real.sinh z), abs_nonneg (Real.sinh z), Real.cosh_pos z]

private lemma mul_sech_sq_le_half {z : ℝ} (hz : 0 ≤ z) :
    z * (Real.cosh z ^ 2)⁻¹ ≤ 1 / 2 := by
  have hsinh : z ≤ Real.sinh z := by
    have hm : MonotoneOn (fun x : ℝ => Real.sinh x - x) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun x _ => ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          have hd : HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh x - 1) x :=
            (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
          rw [hd.deriv]
          have := Real.one_le_cosh x; linarith)
    have h := hm Set.left_mem_Ici hz hz
    simp only [Real.sinh_zero, sub_zero] at h; linarith
  have hch2 : 2 * z ≤ Real.cosh z ^ 2 := by
    have hpyth := Real.cosh_sq_sub_sinh_sq z
    nlinarith [sq_nonneg (z - 1)]
  rw [mul_inv_le_iff₀ (pow_pos (Real.cosh_pos z) 2)]
  linarith

private lemma abs_mul_sech_sq_le_half (z : ℝ) :
    |z| * (Real.cosh z ^ 2)⁻¹ ≤ 1 / 2 := by
  have := mul_sech_sq_le_half (abs_nonneg z)
  have hch : Real.cosh |z| = Real.cosh z := by
    rcases le_or_gt 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cosh_neg]
  rwa [hch] at this

lemma abs_deriv_gatedTanh_le_three_halves (z : ℝ) :
    |deriv gatedTanh z| ≤ 3 / 2 := by
  rw [(hasDerivAt_gatedTanh z).deriv]
  calc |Real.tanh z + z * (Real.cosh z ^ 2)⁻¹|
      ≤ |Real.tanh z| + |z * (Real.cosh z ^ 2)⁻¹| := abs_add_le _ _
    _ = |Real.tanh z| + |z| * (Real.cosh z ^ 2)⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (Real.cosh_pos z) 2))]
    _ ≤ 1 + 1 / 2 := add_le_add (abs_tanh_le_one z) (abs_mul_sech_sq_le_half z)
    _ = 3 / 2 := by norm_num

lemma deriv_gatedTanh_nonneg_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ deriv gatedTanh z := by
  rw [(hasDerivAt_gatedTanh z).deriv]
  have ht : 0 ≤ Real.tanh z := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hz) (Real.cosh_pos z).le
  positivity

lemma deriv_gatedTanh_le_nine_sevenths (z : ℝ) :
    |deriv gatedTanh z| ≤ 9 / 7 := by
  have hodd : ∀ y : ℝ, deriv gatedTanh (-y) = -deriv gatedTanh y := fun y => by
    rw [(hasDerivAt_gatedTanh (-y)).deriv, (hasDerivAt_gatedTanh y).deriv,
      Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
    ring
  have hpos : ∀ y : ℝ, 0 ≤ y → deriv gatedTanh y ≤ 9 / 7 := by
    intro y hy
    rw [(hasDerivAt_gatedTanh y).deriv, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    set t : ℝ := 2 * y
    have ht0 : 0 ≤ t := by positivity
    have het : Real.exp y / Real.exp (-y) = Real.exp t := by
      rw [← Real.exp_sub]; congr 1; simp [t]; ring
    have he_inv : Real.exp (-y) = Real.exp y * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; simp [t]; ring
    have hch_eq : (Real.exp y + Real.exp (-y)) / 2 = Real.exp y * (1 + Real.exp (-t)) / 2 := by
      rw [he_inv]; ring
    have hsh_eq : (Real.exp y - Real.exp (-y)) / 2 = Real.exp y * (1 - Real.exp (-t)) / 2 := by
      rw [he_inv]; ring
    rw [hsh_eq, hch_eq]
    have h1p : 0 < 1 + Real.exp (-t) := by positivity
    have hey : 0 < Real.exp y := Real.exp_pos y
    have halg : Real.exp y * (1 - Real.exp (-t)) / 2 / (Real.exp y * (1 + Real.exp (-t)) / 2) +
        y * ((Real.exp y * (1 + Real.exp (-t)) / 2) ^ 2)⁻¹ =
        1 + 2 * (Real.exp (-t) * (t - 1 - Real.exp (-t))) / (1 + Real.exp (-t)) ^ 2 := by
      have hsq : Real.exp y ^ 2 = Real.exp t := by
        rw [sq, ← Real.exp_add]; congr 1; simp [t]; ring
      have hinv : Real.exp (-t) = (Real.exp y ^ 2)⁻¹ := by rw [Real.exp_neg, ← hsq]
      have hy2_ne : Real.exp y ^ 2 ≠ 0 := by positivity
      have ht_eq : y = t / 2 := by simp [t]
      have hsub : Real.exp y * (1 - Real.exp (-t)) / 2 / (Real.exp y * (1 + Real.exp (-t)) / 2) =
          (1 - Real.exp (-t)) / (1 + Real.exp (-t)) := by field_simp [h1p.ne', hey.ne']
      have hsech : y * ((Real.exp y * (1 + Real.exp (-t)) / 2) ^ 2)⁻¹ =
          2 * t * Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 := by
        conv_lhs => arg 1; rw [ht_eq]
        rw [hinv]
        have hpos_a : 0 < Real.exp y ^ 2 := by positivity
        have hpos_b : 0 < 1 + (Real.exp y ^ 2)⁻¹ := by positivity
        rw [div_pow, mul_pow, inv_div, ← mul_div_assoc]
        field_simp [hpos_a.ne', hpos_b.ne']
      rw [hsub, hsech]
      field_simp [h1p.ne']; ring
    rw [halg]
    -- Show `2 * exp(-t) * (t - 1) ≤ 2/7` via `7 * (t - 1) ≤ exp t` (since `e^t = e^2 * e^{t-2} ≥ 7 * (t - 1)`)
    have he2 : (7 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 2
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2; linarith
    have hexp_lin : 7 * (t - 1) ≤ Real.exp t := by
      have h1 : t - 1 ≤ Real.exp (t - 2) := by linarith [Real.add_one_le_exp (t - 2)]
      calc 7 * (t - 1) ≤ Real.exp 2 * Real.exp (t - 2) := by
            rcases le_or_gt 0 (t - 1) with hpos1 | hneg1
            · exact mul_le_mul he2 h1 hpos1 (Real.exp_pos 2).le
            · linarith [mul_pos (Real.exp_pos 2) (Real.exp_pos (t - 2))]
        _ = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
    have hnum : 2 * (Real.exp (-t) * (t - 1 - Real.exp (-t))) ≤ (2 / 7 : ℝ) := by
      have h1 : Real.exp (-t) * (t - 1) ≤ 1 / 7 := by
        have := mul_le_mul_of_nonneg_left hexp_lin (Real.exp_pos (-t)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        linarith
      nlinarith [Real.exp_pos (-t)]
    have hden1 : (1 : ℝ) ≤ (1 + Real.exp (-t)) ^ 2 := by nlinarith [Real.exp_pos (-t)]
    have hfrac : 2 * (Real.exp (-t) * (t - 1 - Real.exp (-t))) / (1 + Real.exp (-t)) ^ 2 ≤ 2 / 7 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg (deriv_gatedTanh_nonneg_of_nonneg hz)]
    exact hpos z hz
  · rw [show deriv gatedTanh z = -deriv gatedTanh (-z) by rw [hodd, neg_neg], abs_neg,
      abs_of_nonneg (deriv_gatedTanh_nonneg_of_nonneg (by linarith))]
    exact hpos (-z) (by linarith)

lemma deriv2_gatedTanh_bounds (z : ℝ) :
    -(1 : ℝ) ≤ deriv (deriv gatedTanh) z ∧ deriv (deriv gatedTanh) z ≤ 2 := by
  rw [(hasDerivAt_gatedTanh_deriv z).deriv]
  have hnn : 0 ≤ z * Real.tanh z := gatedTanh_nonneg z
  have hsc_nn : 0 ≤ (Real.cosh z ^ 2)⁻¹ := by positivity
  have hsc_le : (Real.cosh z ^ 2)⁻¹ ≤ 1 := by
    rw [sech_sq_eq]; nlinarith [sq_nonneg (Real.tanh z)]
  constructor
  · have hzt : |z * Real.tanh z| * (Real.cosh z ^ 2)⁻¹ ≤ 1 / 2 := by
      calc |z * Real.tanh z| * (Real.cosh z ^ 2)⁻¹
          = |z| * |Real.tanh z| * (Real.cosh z ^ 2)⁻¹ := by rw [abs_mul]
        _ ≤ |z| * 1 * (Real.cosh z ^ 2)⁻¹ := by
            have := mul_le_mul_of_nonneg_left (abs_tanh_le_one z) (abs_nonneg z)
            exact mul_le_mul_of_nonneg_right this hsc_nn
        _ = |z| * (Real.cosh z ^ 2)⁻¹ := by ring
        _ ≤ 1 / 2 := abs_mul_sech_sq_le_half z
    rw [abs_of_nonneg hnn] at hzt
    linarith
  · have h1 : (Real.cosh z ^ 2)⁻¹ * (1 - z * Real.tanh z) ≤ (Real.cosh z ^ 2)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hsc_nn
    linarith

lemma abs_deriv2_gatedTanh_le_two (z : ℝ) : |deriv (deriv gatedTanh) z| ≤ 2 := by
  have h := deriv2_gatedTanh_bounds z
  rw [abs_le]; constructor <;> linarith

lemma hasDerivAt_gatedTanh_deriv2 (z : ℝ) :
    HasDerivAt (deriv (deriv gatedTanh))
      (2 * (Real.cosh z ^ 2)⁻¹ *
        (-3 * Real.tanh z + 2 * z * Real.tanh z ^ 2 - z * (Real.cosh z ^ 2)⁻¹)) z := by
  have heq : deriv (deriv gatedTanh) =
      fun y => 2 * (Real.cosh y ^ 2)⁻¹ * (1 - y * Real.tanh y) :=
    funext fun y => (hasDerivAt_gatedTanh_deriv y).deriv
  rw [heq]
  have hsech : HasDerivAt (fun y => (Real.cosh y ^ 2)⁻¹)
      (-2 * Real.tanh z * (Real.cosh z ^ 2)⁻¹) z := by
    have hpow : HasDerivAt (fun y : ℝ => Real.cosh y ^ 2) (2 * Real.cosh z * Real.sinh z) z := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (Real.hasDerivAt_cosh z).pow 2
    refine (hpow.inv (pow_ne_zero 2 (Real.cosh_pos z).ne')).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos z).ne']
  have hgt : HasDerivAt (fun y => 1 - y * Real.tanh y)
      (-(Real.tanh z + z * (Real.cosh z ^ 2)⁻¹)) z := by
    simpa [gatedTanh] using (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_gatedTanh z)
  refine ((hsech.const_mul 2).mul hgt).congr_deriv ?_
  ring

lemma abs_deriv3_gatedTanh_le_ten (z : ℝ) :
    |deriv (deriv (deriv gatedTanh)) z| ≤ 10 := by
  rw [(hasDerivAt_gatedTanh_deriv2 z).deriv]
  have hsc_nn : 0 ≤ (Real.cosh z ^ 2)⁻¹ := by positivity
  have hsc_le : (Real.cosh z ^ 2)⁻¹ ≤ 1 := by
    rw [sech_sq_eq]; nlinarith [sq_nonneg (Real.tanh z)]
  have hth : |Real.tanh z| ≤ 1 := abs_tanh_le_one z
  have hth2 : Real.tanh z ^ 2 ≤ 1 := by nlinarith [sq_abs (Real.tanh z), abs_nonneg (Real.tanh z)]
  have hzs : |z| * (Real.cosh z ^ 2)⁻¹ ≤ 1 / 2 := abs_mul_sech_sq_le_half z
  calc |2 * (Real.cosh z ^ 2)⁻¹ *
          (-3 * Real.tanh z + 2 * z * Real.tanh z ^ 2 - z * (Real.cosh z ^ 2)⁻¹)|
      = 2 * (Real.cosh z ^ 2)⁻¹ *
          |-3 * Real.tanh z + 2 * z * Real.tanh z ^ 2 - z * (Real.cosh z ^ 2)⁻¹| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 2 * (Real.cosh z ^ 2)⁻¹ *
          (3 * |Real.tanh z| + 2 * |z| * Real.tanh z ^ 2 + |z| * (Real.cosh z ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := abs_sub (-3 * Real.tanh z + 2 * z * Real.tanh z ^ 2) (z * (Real.cosh z ^ 2)⁻¹)
        have h2 := abs_add_le (-3 * Real.tanh z) (2 * z * Real.tanh z ^ 2)
        have ha : |-3 * Real.tanh z| = 3 * |Real.tanh z| := by rw [abs_mul]; norm_num
        have hb : |2 * z * Real.tanh z ^ 2| = 2 * |z| * Real.tanh z ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (Real.tanh z))]
        have hc : |z * (Real.cosh z ^ 2)⁻¹| = |z| * (Real.cosh z ^ 2)⁻¹ := by
          rw [abs_mul, abs_of_nonneg hsc_nn]
        linarith
    _ = 6 * (Real.cosh z ^ 2)⁻¹ * |Real.tanh z| +
        4 * (|z| * (Real.cosh z ^ 2)⁻¹) * Real.tanh z ^ 2 +
        2 * (|z| * (Real.cosh z ^ 2)⁻¹) * (Real.cosh z ^ 2)⁻¹ := by ring
    _ ≤ 6 * 1 * 1 + 4 * (1 / 2) * 1 + 2 * (1 / 2) * 1 := by
        have ht1 : 6 * (Real.cosh z ^ 2)⁻¹ * |Real.tanh z| ≤ 6 * 1 * 1 :=
          mul_le_mul (by linarith) hth (abs_nonneg _) (by norm_num)
        have ht2 : 4 * (|z| * (Real.cosh z ^ 2)⁻¹) * Real.tanh z ^ 2 ≤ 4 * (1 / 2) * 1 :=
          mul_le_mul (by linarith) hth2 (sq_nonneg _) (by norm_num)
        have ht3 : 2 * (|z| * (Real.cosh z ^ 2)⁻¹) * (Real.cosh z ^ 2)⁻¹ ≤ 2 * (1 / 2) * 1 :=
          mul_le_mul (by linarith) hsc_le hsc_nn (by norm_num)
        linarith
    _ = 9 := by norm_num
    _ ≤ 10 := by norm_num

lemma gatedTanh_lipschitz (a b : ℝ) : |gatedTanh a - gatedTanh b| ≤ (9 / 7 : ℝ) * |a - b| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x _ => (hasDerivAt_gatedTanh x).differentiableAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using deriv_gatedTanh_le_nine_sevenths x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hmvt

lemma deriv_gatedTanh_lipschitz (a b : ℝ) :
    |deriv gatedTanh a - deriv gatedTanh b| ≤ 2 * |a - b| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x _ => (hasDerivAt_gatedTanh_deriv x).differentiableAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using abs_deriv2_gatedTanh_le_two x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hmvt

/-- Second-order Taylor bound for `deriv gatedTanh`:
`|σ'(z + δ) - σ'(z) - σ''(z) δ| ≤ 5 δ²` for ALL `z, δ ∈ ℝ`. -/
theorem deriv_gatedTanh_taylor2 (z δ : ℝ) :
    |deriv gatedTanh (z + δ) - deriv gatedTanh z - deriv (deriv gatedTanh) z * δ| ≤ 5 * δ ^ 2 := by
  let g : ℝ → ℝ := fun t =>
    deriv gatedTanh (z + t) - deriv gatedTanh z - deriv (deriv gatedTanh) z * t
  have hg_d : ∀ t : ℝ, HasDerivAt g (deriv (deriv gatedTanh) (z + t) - deriv (deriv gatedTanh) z) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => deriv gatedTanh (z + u))
        (deriv (deriv gatedTanh) (z + t) * 1) t := by
      have hadd : HasDerivAt (fun u : ℝ => z + u) 1 t := by
        simpa using (hasDerivAt_const t z).add (hasDerivAt_id t)
      have hc := (hasDerivAt_gatedTanh_deriv (z + t)).comp t hadd
      rw [← (hasDerivAt_gatedTanh_deriv (z + t)).deriv] at hc
      exact hc
    have h2 : HasDerivAt (fun u : ℝ => deriv (deriv gatedTanh) z * u)
        (deriv (deriv gatedTanh) z * 1) t := (hasDerivAt_id t).const_mul _
    simpa [g] using (h1.sub (hasDerivAt_const t _)).sub h2
  have hg'_lip : ∀ t : ℝ, |deriv (deriv gatedTanh) (z + t) - deriv (deriv gatedTanh) z| ≤ 10 * |t| := by
    intro t
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ => (hasDerivAt_gatedTanh_deriv2 x).differentiableAt)
      (fun x _ => by simpa [Real.norm_eq_abs] using abs_deriv3_gatedTanh_le_ten x)
      convex_univ (Set.mem_univ z) (Set.mem_univ (z + t))
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have hpos : ∀ s : ℝ, 0 ≤ s → |g s| ≤ 5 * s ^ 2 := by
    intro s hs
    have h1 : MonotoneOn (fun t => 5 * t ^ 2 - g t) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).sub (hg_d t)).continuousAt.continuousWithinAt)
        (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).sub (hg_d t)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          have hd : HasDerivAt (fun y => 5 * y ^ 2 - g y)
              (5 * (2 * t ^ (2 - 1)) - (deriv (deriv gatedTanh) (z + t) - deriv (deriv gatedTanh) z)) t :=
            ((hasDerivAt_pow 2 t).const_mul 5).sub (hg_d t)
          rw [hd.deriv]
          have := (abs_le.mp (hg'_lip t)).2
          rw [abs_of_nonneg ht0] at this; norm_num at *; linarith)
    have h2 : MonotoneOn (fun t => 5 * t ^ 2 + g t) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).add (hg_d t)).continuousAt.continuousWithinAt)
        (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).add (hg_d t)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          have hd : HasDerivAt (fun y => 5 * y ^ 2 + g y)
              (5 * (2 * t ^ (2 - 1)) + (deriv (deriv gatedTanh) (z + t) - deriv (deriv gatedTanh) z)) t :=
            ((hasDerivAt_pow 2 t).const_mul 5).add (hg_d t)
          rw [hd.deriv]
          have := (abs_le.mp (hg'_lip t)).1
          rw [abs_of_nonneg ht0] at this; norm_num at *; linarith)
    have hg0 : g 0 = 0 := by simp [g]
    have ha := h1 Set.left_mem_Ici hs hs
    have hb := h2 Set.left_mem_Ici hs hs
    simp only [hg0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero] at ha hb
    rw [abs_le]; constructor <;> linarith
  rcases le_or_gt 0 δ with hδ | hδ
  · exact hpos δ hδ
  · have hneg : ∀ s : ℝ, 0 ≤ s → |g (-s)| ≤ 5 * s ^ 2 := by
      intro s hs
      have h1 : MonotoneOn (fun t => 5 * t ^ 2 - g (-t)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).sub
            ((hg_d (-t)).comp t (hasDerivAt_neg t))).continuousAt.continuousWithinAt)
          (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).sub
            ((hg_d (-t)).comp t (hasDerivAt_neg t))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
            have hd : HasDerivAt (fun y => 5 * y ^ 2 - g (-y))
                (5 * (2 * t ^ (2 - 1)) - (deriv (deriv gatedTanh) (z + -t) - deriv (deriv gatedTanh) z) * (-1)) t :=
              ((hasDerivAt_pow 2 t).const_mul 5).sub ((hg_d (-t)).comp t (hasDerivAt_neg t))
            rw [hd.deriv]
            have := (abs_le.mp (hg'_lip (-t))).1
            rw [abs_neg, abs_of_nonneg ht0] at this; norm_num at *; linarith)
      have h2 : MonotoneOn (fun t => 5 * t ^ 2 + g (-t)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).add
            ((hg_d (-t)).comp t (hasDerivAt_neg t))).continuousAt.continuousWithinAt)
          (fun t _ => (((hasDerivAt_pow 2 t).const_mul 5).add
            ((hg_d (-t)).comp t (hasDerivAt_neg t))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
            have hd : HasDerivAt (fun y => 5 * y ^ 2 + g (-y))
                (5 * (2 * t ^ (2 - 1)) + (deriv (deriv gatedTanh) (z + -t) - deriv (deriv gatedTanh) z) * (-1)) t :=
              ((hasDerivAt_pow 2 t).const_mul 5).add ((hg_d (-t)).comp t (hasDerivAt_neg t))
            rw [hd.deriv]
            have := (abs_le.mp (hg'_lip (-t))).2
            rw [abs_neg, abs_of_nonneg ht0] at this; norm_num at *; linarith)
      have hg0 : g 0 = 0 := by simp [g]
      have ha := h1 Set.left_mem_Ici hs hs
      have hb := h2 Set.left_mem_Ici hs hs
      simp only [neg_zero, hg0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero] at ha hb
      rw [abs_le]; constructor <;> linarith
    have := hneg (-δ) (by linarith)
    simpa [neg_neg, neg_sq] using this

lemma gatedTanh_deriv_lower_quarter {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) :
    (10 / 3 : ℝ) * γ ≤ deriv gatedTanh (2 * γ) := by
  have hb := (abs_le.mp (gatedTanh_deriv_lin_approx_bound (2 * γ))).1
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 * γ)] at hb
  have hsq : γ ^ 2 ≤ 1 / 16 := by nlinarith
  nlinarith

lemma gatedTanh_half_ge : (1 / 5 : ℝ) ≤ gatedTanh (1 / 2) := by
  have hb := (gatedTanh_quad_approx_bound (1 / 2)).2
  linarith

lemma gatedTanh_le_abs (z : ℝ) : gatedTanh z ≤ |z| := by
  have heq : gatedTanh z = |z| * Real.tanh |z| := by
    rcases le_or_gt 0 z with h | h
    · rw [abs_of_nonneg h]; rfl
    · rw [abs_of_neg h, ← gatedTanh_even]; rfl
  rw [heq]
  have ht := (abs_le.mp (abs_tanh_le_one |z|)).2
  nlinarith [abs_nonneg z]

lemma gatedTanh_phase1_map_bounds :
    let F : ℝ → ℝ := fun γ => (3 / 5 : ℝ) * γ + (1 / 5 : ℝ) * deriv gatedTanh (2 * γ)
    (∀ γ, 0 ≤ γ → γ ≤ 1 / 4 → (19 / 15 : ℝ) * γ ≤ F γ) ∧
    (∀ γ, 1 / 4 ≤ γ → γ ≤ 13 / 20 → 1 / 4 ≤ F γ) ∧
    (∀ γ, 0 ≤ γ → γ ≤ 13 / 20 → F γ ≤ 13 / 20) ∧
    (∀ γ₁ γ₂, 0 ≤ γ₁ → γ₁ ≤ γ₂ → γ₂ ≤ 13 / 20 →
      (1 / 2 : ℝ) * (γ₂ - γ₁) ≤ F γ₂ - F γ₁) := by
  intro F
  have hmono_F : ∀ γ₁ γ₂, 0 ≤ γ₁ → γ₁ ≤ γ₂ → γ₂ ≤ 13 / 20 →
      (1 / 2 : ℝ) * (γ₂ - γ₁) ≤ F γ₂ - F γ₁ := by
    intro γ₁ γ₂ h1 h12 h2
    have hlow : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 13 / 20 → -(1 / 4 : ℝ) ≤ deriv (deriv gatedTanh) (2 * γ) := by
      intro γ hγ0 hγ1
      rw [(hasDerivAt_gatedTanh_deriv (2 * γ)).deriv]
      have hsc_nn : 0 ≤ (Real.cosh (2 * γ) ^ 2)⁻¹ := by positivity
      have hth_le : Real.tanh (2 * γ) ≤ 1 := (abs_le.mp (abs_tanh_le_one (2 * γ))).2
      have hth_nn : 0 ≤ Real.tanh (2 * γ) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
      by_cases hpos : 0 ≤ 1 - 2 * γ * Real.tanh (2 * γ)
      · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsc_nn) hpos]
      · have hgt : 1 < 2 * γ * Real.tanh (2 * γ) := by linarith
        have ht_lo : (10 / 13 : ℝ) ≤ Real.tanh (2 * γ) := by nlinarith
        have hsc_hi : (Real.cosh (2 * γ) ^ 2)⁻¹ ≤ 69 / 169 := by
          rw [sech_sq_eq]; nlinarith
        have hdiff_hi : 2 * γ * Real.tanh (2 * γ) - 1 ≤ 3 / 10 := by nlinarith
        have hprod : (Real.cosh (2 * γ) ^ 2)⁻¹ * (2 * γ * Real.tanh (2 * γ) - 1) ≤ (69 / 169) * (3 / 10) :=
          mul_le_mul hsc_hi hdiff_hi (by linarith) (by norm_num)
        linarith
    have hm : MonotoneOn (fun γ => F γ - (1 / 2 : ℝ) * γ) (Set.Icc 0 (13 / 20)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (13 / 20))
        (fun γ _ => ?_) (fun γ _ => ?_) (fun γ hγ => ?_)
      · exact (((hasDerivAt_id γ).const_mul (3 / 5)).add
          (((hasDerivAt_gatedTanh_deriv (2 * γ)).comp γ ((hasDerivAt_id γ).const_mul 2)).const_mul
            (1 / 5)) |>.sub ((hasDerivAt_id γ).const_mul (1 / 2))).continuousAt.continuousWithinAt
      · exact (((hasDerivAt_id γ).const_mul (3 / 5)).add
          (((hasDerivAt_gatedTanh_deriv (2 * γ)).comp γ ((hasDerivAt_id γ).const_mul 2)).const_mul
            (1 / 5)) |>.sub ((hasDerivAt_id γ).const_mul (1 / 2))).differentiableAt.differentiableWithinAt
      · have hγ_mem : γ ∈ Set.Icc (0 : ℝ) (13 / 20) := interior_subset hγ
        have hd : HasDerivAt (fun x => F x - (1 / 2 : ℝ) * x)
            ((1 / 10 : ℝ) + (2 / 5 : ℝ) * deriv (deriv gatedTanh) (2 * γ)) γ := by
          have hgd : HasDerivAt (fun x : ℝ => deriv gatedTanh (2 * x))
              (deriv (deriv gatedTanh) (2 * γ) * 2) γ := by
            have h0 := (hasDerivAt_gatedTanh_deriv (2 * γ)).comp γ ((hasDerivAt_id γ).const_mul 2)
            rw [← (hasDerivAt_gatedTanh_deriv (2 * γ)).deriv] at h0
            simpa [mul_one] using h0
          have h := (((hasDerivAt_id γ).const_mul (3 / 5)).add (hgd.const_mul (1 / 5))).sub
            ((hasDerivAt_id γ).const_mul (1 / 2))
          refine h.congr_deriv ?_; ring
        rw [hd.deriv]
        linarith [hlow γ hγ_mem.1 hγ_mem.2]
    have hle := hm ⟨h1, h12.trans h2⟩ ⟨h1.trans h12, h2⟩ h12
    linarith
  refine ⟨?_, ?_, ?_, hmono_F⟩
  · intro γ h0 h1
    have hd := gatedTanh_deriv_lower_quarter h0 h1
    simp only [F]; linarith
  · intro γ h1 h2
    have hq : F (1 / 4) ≥ (19 / 15 : ℝ) * (1 / 4) := by
      have hd := gatedTanh_deriv_lower_quarter (by norm_num) (le_refl _)
      simp only [F]; linarith
    have hm := hmono_F (1 / 4) γ (by norm_num) h1 h2
    linarith
  · intro γ h0 h1
    have hd := (abs_le.mp (deriv_gatedTanh_le_nine_sevenths (2 * γ))).2
    simp only [F]; linarith

/-! ### Part 6 (Stage 2): Full-Batch Reused-Sample GD & Exchangeable Initialization -/

/-- Two-layer smooth gated network `f_{a, W}(x) = (1/m) ∑_r a_r σ(w_rᵀ x)`. -/
noncomputable def netEval {d m : ℕ} (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ)
    (x : Fin d → Bool) : ℝ :=
  (m : ℝ)⁻¹ * ∑ r : Fin m, a r * gatedTanh (linPre (W r) x)

/-- Empirical squared loss on sample `S` with XOR label `walsh {p, q}`. -/
noncomputable def empLoss {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ l : Fin n, (netEval a W (S l) - walsh {p, q} (S l)) ^ 2

/-- Exact empirical gradient `∂_{w_{r,j}} L̂_S(a, W)`. -/
noncomputable def empGradW {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) (j : Fin d) : ℝ :=
  (a r / ((m : ℝ) * (n : ℝ))) *
    ∑ l : Fin n, (netEval a W (S l) - walsh {p, q} (S l)) *
      deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j)

/-- Exact empirical gradient `∂_{a_r} L̂_S(a, W)`. -/
noncomputable def empGradA {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  (((m : ℝ) * (n : ℝ)))⁻¹ *
    ∑ l : Fin n, (netEval a W (S l) - walsh {p, q} (S l)) * gatedTanh (linPre (W r) (S l))

/-- Verification that `empGradA` is the exact partial derivative `∂_{a_r} empLoss`. -/
theorem hasDerivAt_empLoss_A {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) :
    HasDerivAt (fun t : ℝ => empLoss S p q (Function.update a r t) W)
      (empGradA S p q a W r) (a r) := by
  unfold empLoss empGradA
  have hnet : ∀ l : Fin n,
      HasDerivAt (fun t : ℝ => netEval (Function.update a r t) W (S l) - walsh {p, q} (S l))
        ((m : ℝ)⁻¹ * gatedTanh (linPre (W r) (S l))) (a r) := by
    intro l
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ r' : Fin m, Function.update a r t r' * gatedTanh (linPre (W r') (S l)))
        (gatedTanh (linPre (W r) (S l))) (a r) := by
      have ht : ∀ r' : Fin m, HasDerivAt
          (fun t : ℝ => Function.update a r t r' * gatedTanh (linPre (W r') (S l)))
          (if r' = r then gatedTanh (linPre (W r) (S l)) else 0) (a r) := fun r' => by
        by_cases h : r' = r
        · subst h; simp only [Function.update_self, ite_true]
          simpa using (hasDerivAt_id (a r')).mul_const (gatedTanh (linPre (W r') (S l)))
        · simp only [Function.update_of_ne h, h, ite_false]
          exact hasDerivAt_const _ _
      convert HasDerivAt.fun_sum (u := Finset.univ) (fun r' _ => ht r') using 1
      simp
    convert (hsum.const_mul (m : ℝ)⁻¹).sub (hasDerivAt_const _ _) using 1
    ring
  have hsq : ∀ l : Fin n,
      HasDerivAt (fun t : ℝ => (netEval (Function.update a r t) W (S l) - walsh {p, q} (S l)) ^ 2)
        (2 * (netEval a W (S l) - walsh {p, q} (S l)) *
          ((m : ℝ)⁻¹ * gatedTanh (linPre (W r) (S l)))) (a r) := fun l => by
    have h := (hnet l).pow 2
    simpa [Function.update_eq_self, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] using h
  convert (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hsq l)).const_mul
    ((2 * (n : ℝ))⁻¹) using 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Verification that `empGradW` is the exact partial derivative `∂_{w_{r,j}} empLoss`. -/
theorem hasDerivAt_empLoss_W {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) (j : Fin d) :
    HasDerivAt (fun t : ℝ => empLoss S p q a (Function.update W r (Function.update (W r) j t)))
      (empGradW S p q a W r j) (W r j) := by
  unfold empLoss empGradW
  have hpre : ∀ l : Fin n,
      HasDerivAt (fun t : ℝ => linPre (Function.update (W r) j t) (S l))
        (sgnB (S l j)) (W r j) := by
    intro l
    have ht : ∀ k : Fin d,
        HasDerivAt (fun t : ℝ => Function.update (W r) j t k * sgnB (S l k))
          (if k = j then sgnB (S l j) else 0) (W r j) := fun k => by
      by_cases h : k = j
      · subst h; simp only [Function.update_self, ite_true]
        simpa using (hasDerivAt_id (W r k)).mul_const (sgnB (S l k))
      · simp only [Function.update_of_ne h, h, ite_false]
        exact hasDerivAt_const _ _
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => ht k) using 1
    simp
  have hnet : ∀ l : Fin n,
      HasDerivAt (fun t : ℝ => netEval a (Function.update W r (Function.update (W r) j t)) (S l) -
          walsh {p, q} (S l))
        ((m : ℝ)⁻¹ * (a r * (deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j)))) (W r j) := by
    intro l
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ r' : Fin m, a r' *
          gatedTanh (linPre (Function.update W r (Function.update (W r) j t) r') (S l)))
        (a r * (deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j))) (W r j) := by
      have ht : ∀ r' : Fin m, HasDerivAt
          (fun t : ℝ => a r' *
            gatedTanh (linPre (Function.update W r (Function.update (W r) j t) r') (S l)))
          (if r' = r then a r * (deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j)) else 0)
          (W r j) := fun r' => by
        by_cases h : r' = r
        · subst h; simp only [Function.update_self, ite_true]
          have harg : HasDerivAt gatedTanh
              (deriv gatedTanh (linPre (W r') (S l)))
              (linPre (Function.update (W r') j (W r' j)) (S l)) := by
            rw [Function.update_eq_self]
            have h0 := hasDerivAt_gatedTanh (linPre (W r') (S l))
            rwa [← h0.deriv] at h0
          exact (harg.comp (W r' j) (hpre l)).const_mul (a r')
        · simp only [Function.update_of_ne h, h, ite_false]
          exact hasDerivAt_const _ _
      convert HasDerivAt.fun_sum (u := Finset.univ) (fun r' _ => ht r') using 1
      simp
    convert (hsum.const_mul (m : ℝ)⁻¹).sub (hasDerivAt_const _ _) using 1
    ring
  have hsq : ∀ l : Fin n,
      HasDerivAt (fun t : ℝ =>
        (netEval a (Function.update W r (Function.update (W r) j t)) (S l) - walsh {p, q} (S l)) ^ 2)
        (2 * (netEval a W (S l) - walsh {p, q} (S l)) *
          ((m : ℝ)⁻¹ * (a r * (deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j))))) (W r j) :=
    fun l => by
      have h := (hnet l).pow 2
      simpa [Function.update_eq_self, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] using h
  convert (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hsq l)).const_mul
    ((2 * (n : ℝ))⁻¹) using 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Phase 1 full-batch weight GD step with L2 weight decay `λ_w = 1/2` and `η_w = (1/2) m d²`
(leaving readout weights `a` fixed at initialization `a^{(0)} = d⁻² sgnB(α)`). -/
noncomputable def gdPhase1Step {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  fun r j => (1 / 2 : ℝ) * W r j - ((1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ^ 2) * empGradW S p q a W r j

/-- Phase 2 full-batch readout GD step with `η_a = exp(-7210) m d²`
(leaving weights `W` fixed at `W^{(T₁)}`). -/
noncomputable def gdPhase2Step {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun r => a r - (Real.exp (-7210) * (m : ℝ) * (d : ℝ) ^ 2) * empGradA S p q a W r

/-- `T₁`-step Phase 1 weight trajectory (indexed over `t : ℕ`). -/
noncomputable def phase1Traj {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W₀ : Fin m → Fin d → ℝ) : ℕ → (Fin m → Fin d → ℝ)
  | 0 => W₀
  | t + 1 => gdPhase1Step S p q a (phase1Traj S p q a W₀ t)

/-- `T₂`-step Phase 2 readout trajectory (indexed over `t : ℕ`). -/
noncomputable def phase2Traj {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (W : Fin m → Fin d → ℝ) (a₀ : Fin m → ℝ) : ℕ → (Fin m → ℝ)
  | 0 => a₀
  | t + 1 => gdPhase2Step S p q (phase2Traj S p q W a₀ t) W

/-- Full 2-phase reused-sample GD trajectory: Phase 1 for `T₁ = ⌈10 log d⌉₊` steps,
followed by Phase 2 for `T₂ = T - T₁` steps (`T = ⌈12 log d⌉₊`). -/
noncomputable def d35FullTraj {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (T₁ T₂ : ℕ) (a₀ : Fin m → ℝ) (W₀ : Fin m → Fin d → ℝ) :
    (Fin m → ℝ) × (Fin m → Fin d → ℝ) :=
  let W₁ := phase1Traj S p q a₀ W₀ T₁
  (phase2Traj S p q W₁ a₀ T₂, W₁)

/-- Dimension-only initial weight scale `s_init(d) = ((3/2)^{⌈10 log d⌉₊} √d)⁻¹`. -/
noncomputable def d35InitWeightScale (d : ℕ) : ℝ :=
  (((3 / 2 : ℝ) ^ ⌈10 * Real.log (d : ℝ)⌉₊) * Real.sqrt (d : ℝ))⁻¹

/-- Coordinate-exchangeable discrete initialization embedding:
`a_r^{(0)} = d⁻² sgnB(α_r)`, `w_{r, j}^{(0)} = s_init(d) * sgnB(ω_{r, j})`. -/
noncomputable def d35InitEmbed (d m : ℕ)
    (z : (Fin m → Bool) × (Fin m → Fin d → Bool)) :
    (Fin m → ℝ) × (Fin m → Fin d → ℝ) :=
  (fun r => ((d : ℝ) ^ 2)⁻¹ * sgnB (z.1 r),
   fun r j => d35InitWeightScale d * sgnB (z.2 r j))

/-- Uniform probability measure on the finite initialization space `Ω_init`. -/
noncomputable def d35InitCodeMeas (d m : ℕ) :
    MeasureTheory.Measure ((Fin m → Bool) × (Fin m → Fin d → Bool)) :=
  ((Fintype.card ((Fin m → Bool) × (Fin m → Fin d → Bool)) : ENNReal)⁻¹) •
    MeasureTheory.Measure.count

/-- Pushforward initialization measure `μ` on `(Fin m → ℝ) × (Fin m → Fin d → ℝ)`. -/
noncomputable def d35InitMeas (d m : ℕ) :
    MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ)) :=
  MeasureTheory.Measure.map (d35InitEmbed d m) (d35InitCodeMeas d m)

lemma d35InitCodeMeas_isProb (d m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (d35InitCodeMeas d m) := by
  constructor
  rw [d35InitCodeMeas, MeasureTheory.Measure.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

lemma d35InitMeas_isProb (d m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (d35InitMeas d m) := by
  haveI := d35InitCodeMeas_isProb d m
  exact MeasureTheory.Measure.isProbabilityMeasure_map
    (measurable_of_finite (d35InitEmbed d m)).aemeasurable

lemma d35InitMeas_exchangeable (d m : ℕ) (π : Equiv.Perm (Fin d)) :
    MeasureTheory.MeasurePreserving (permInit π) (d35InitMeas d m) (d35InitMeas d m) := by
  haveI := d35InitCodeMeas_isProb d m
  let e : ((Fin m → Bool) × (Fin m → Fin d → Bool)) ≃
      ((Fin m → Bool) × (Fin m → Fin d → Bool)) :=
    { toFun := fun z => (z.1, fun r j => z.2 r (π.symm j))
      invFun := fun z => (z.1, fun r j => z.2 r (π j))
      left_inv := fun ⟨a, w⟩ => by ext r j <;> simp
      right_inv := fun ⟨a, w⟩ => by ext r j <;> simp }
  have hcomm : permInit π ∘ d35InitEmbed d m = d35InitEmbed d m ∘ e := by
    funext ⟨a, w⟩; rfl
  have hmp_code : MeasureTheory.MeasurePreserving e (d35InitCodeMeas d m) (d35InitCodeMeas d m) := by
    refine ⟨measurable_of_finite _, ?_⟩
    rw [d35InitCodeMeas, MeasureTheory.Measure.map_smul]
    congr 1
    refine MeasureTheory.Measure.ext_of_singleton fun x => ?_
    rw [MeasureTheory.Measure.map_apply (measurable_of_finite _) (measurableSet_singleton x),
      show e ⁻¹' {x} = {e.symm x} by ext y; simp [Equiv.eq_symm_apply],
      MeasureTheory.Measure.count_singleton, MeasureTheory.Measure.count_singleton]
  have hmeas_p : Measurable (permInit (d := d) (m := m) π) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun r =>
      measurable_pi_lambda _ fun j =>
        (measurable_pi_apply (π.symm j)).comp ((measurable_pi_apply r).comp measurable_snd))
  refine ⟨hmeas_p, ?_⟩
  rw [d35InitMeas, MeasureTheory.Measure.map_map hmeas_p (measurable_of_finite _), hcomm,
    ← MeasureTheory.Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    hmp_code.map_eq]

/-! ### Part 7 (Stage 2): Phase 1 Leave-One-Out Matrix & Single-Neuron Analysis -/

/-- Exact leave-one-out Phase 1 step excluding sample index `i` (keeping `(n : ℝ)⁻¹` scaling). -/
noncomputable def phase1StepLOO {d n : ℕ} (S : Fin n → Fin d → Bool) (i : Fin n)
    (p q : Fin d) (s : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (1 / 2 : ℝ) * w j + (1 / 2 : ℝ) * s * (n : ℝ)⁻¹ *
    ∑ l ∈ Finset.univ.erase i, walsh {p, q} (S l) * deriv gatedTanh (linPre w (S l)) * sgnB (S l j)

/-- Single-neuron idealized (decoupled, `f = 0`) Phase 1 step on the full sample `S`. -/
noncomputable def phase1StepDec {d n : ℕ} (S : Fin n → Fin d → Bool)
    (p q : Fin d) (s : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (1 / 2 : ℝ) * w j + (1 / 2 : ℝ) * s * (n : ℝ)⁻¹ *
    ∑ l : Fin n, walsh {p, q} (S l) * deriv gatedTanh (linPre w (S l)) * sgnB (S l j)

/-- Leave-one-out single-neuron trajectory excluding sample `i`. -/
noncomputable def phase1TrajLOO {d n : ℕ} (S : Fin n → Fin d → Bool) (i : Fin n)
    (p q : Fin d) (s : ℝ) (w₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => w₀
  | t + 1 => phase1StepLOO S i p q s (phase1TrajLOO S i p q s w₀ t)

/-- Decoupled full-sample single-neuron trajectory. -/
noncomputable def phase1TrajDec {d n : ℕ} (S : Fin n → Fin d → Bool)
    (p q : Fin d) (s : ℝ) (w₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => w₀
  | t + 1 => phase1StepDec S p q s (phase1TrajDec S p q s w₀ t)

/-- Exact target XOR covariance matrix `E_{pq} = e_p e_qᵀ + e_q e_pᵀ`. -/
def targetMat {d : ℕ} (p q : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0

lemma expQuadMat_one_eq_one (d : ℕ) :
    TheoryLab.Support.expQuadMat (d := d) (fun _ => 1) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simp only [TheoryLab.Support.expQuadMat, one_mul, Matrix.one_apply]
  have h : bExp (fun x : Fin d → Bool => sgnB (x i) * sgnB (x j)) =
      bInner (walsh {i}) (walsh {j}) := by simp [bInner, walsh]
  rw [h, bInner_walsh]
  simp [Finset.singleton_inj]

lemma expQuadMat_xor_eq_target {d : ℕ} {p q : Fin d} (hpq : p ≠ q) :
    TheoryLab.Support.expQuadMat (walsh {p, q}) = targetMat p q := by
  ext i j
  simp only [TheoryLab.Support.expQuadMat, targetMat]
  have h : bExp (fun x : Fin d → Bool => walsh {p, q} x * sgnB (x i) * sgnB (x j)) =
      bInner (walsh (symmDiff {i} {j})) (walsh {p, q}) := by
    unfold bInner; congr 1; funext x
    rw [← walsh_mul {i} {j} x]; simp [walsh]; ring
  rw [h, bInner_walsh]
  have hiff : symmDiff ({i} : Finset (Fin d)) {j} = {p, q} ↔
      (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
    constructor
    · intro heq
      have hij : i ≠ j := by
        intro hh; subst hh; rw [symmDiff_self] at heq
        have := congrArg Finset.card heq; simp [Finset.card_pair hpq] at this
      have hi : i = p ∨ i = q := by
        have : i ∈ ({p, q} : Finset (Fin d)) := by
          rw [← heq]; simp [Finset.mem_symmDiff, hij]
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      have hj : j = p ∨ j = q := by
        have : j ∈ ({p, q} : Finset (Fin d)) := by
          rw [← heq]; simp [Finset.mem_symmDiff, hij.symm]
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hij
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · ext z; by_cases h1 : z = i <;> by_cases h2 : z = j <;>
          simp [Finset.mem_symmDiff, h1, h2, hpq, hpq.symm]
      · ext z; by_cases h1 : z = i <;> by_cases h2 : z = j <;>
          simp [Finset.mem_symmDiff, h1, h2, hpq, hpq.symm]
  simp only [hiff]

/-- Helper: `ℓ₂` squared norm on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ j : Fin d, v j ^ 2

/-- Helper: `ℓ₂` norm on `Fin d → ℝ`. -/
noncomputable def vecNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (vecNormSq v)

lemma vecNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_sq {d : ℕ} (v : Fin d → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma vecNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    vecNorm (fun j => u j + v j) ≤ vecNorm u + vecNorm v := by
  have h1 : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) + WithLp.toLp 2 v‖ ≤
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ +
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := norm_add_le _ _
  have heq : ∀ w : Fin d → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ = vecNorm w := by
    intro w; unfold vecNorm vecNormSq
    have hsq : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ j, w j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [show (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) + WithLp.toLp 2 v =
    WithLp.toLp 2 (fun j => u j + v j) from rfl] at h1
  rwa [heq, heq, heq] at h1

lemma vecNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    vecNorm (fun j => c * v j) = |c| * vecNorm v := by
  unfold vecNorm vecNormSq
  have : ∑ j : Fin d, (c * v j) ^ 2 = c ^ 2 * ∑ j : Fin d, v j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vecNorm_sub_le_sum {d : ℕ} (u v : Fin d → ℝ) :
    vecNorm (fun j => u j - v j) ≤ vecNorm u + vecNorm v := by
  have := vecNorm_add_le u (fun j => -v j)
  have heq : vecNorm (fun j => -v j) = vecNorm v := by simp [vecNorm, vecNormSq]
  simpa [sub_eq_add_neg, heq] using this

lemma dotProduct_le_vecNorm_mul {d : ℕ} (u v : Fin d → ℝ) :
    |dotProduct u v| ≤ vecNorm u * vecNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u v
  change (∑ j, u j * v j) ^ 2 ≤ vecNormSq u * vecNormSq v at hcs
  have hsq : |dotProduct u v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]; exact hcs
  have hrhs : 0 ≤ vecNorm u * vecNorm v := mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  nlinarith [abs_nonneg (dotProduct u v), hrhs]

/-- Vector of coordinates `sgnB (x j)` on `Fin d → ℝ`. -/
def xVec {d : ℕ} (x : Fin d → Bool) : Fin d → ℝ := fun j => sgnB (x j)

lemma vecNormSq_xVec {d : ℕ} (x : Fin d → Bool) : vecNormSq (xVec x) = (d : ℝ) := by
  simp [vecNormSq, xVec, sgnB_sq]

lemma linPre_eq_dot {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) :
    linPre w x = dotProduct w (xVec x) := rfl

/-- Orthonormal signal basis vectors `u_s = (e_p + s e_q) / √2` for `s ∈ {-1, +1}`. -/
noncomputable def sigVec {d : ℕ} (p q : Fin d) (s : ℝ) : Fin d → ℝ :=
  fun j => (Real.sqrt 2)⁻¹ * ((if j = p then 1 else 0) + s * (if j = q then 1 else 0))

/-- Bulk projection zeroing coordinates `p` and `q`. -/
def bulkProj {d : ℕ} (p q : Fin d) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun j => if j = p ∨ j = q then 0 else v j

lemma sigVec_normSq {d : ℕ} {p q : Fin d} (hpq : p ≠ q) {s : ℝ} (hs : s ^ 2 = 1) :
    vecNormSq (sigVec p q s) = 1 := by
  unfold vecNormSq sigVec
  have hsplit : ∑ j : Fin d,
      ((Real.sqrt 2)⁻¹ * ((if j = p then (1 : ℝ) else 0) + s * (if j = q then 1 else 0))) ^ 2 =
      ∑ j ∈ ({p, q} : Finset (Fin d)),
        ((Real.sqrt 2)⁻¹ * ((if j = p then (1 : ℝ) else 0) + s * (if j = q then 1 else 0))) ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]).symm
  rw [hsplit, Finset.sum_pair hpq]
  simp only [ite_true, hpq, hpq.symm, ite_false, mul_zero, add_zero, zero_add, mul_one]
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs]
  norm_num

lemma sigVec_orth {d : ℕ} {p q : Fin d} (hpq : p ≠ q) {s : ℝ} (hs : s ^ 2 = 1) :
    dotProduct (sigVec p q s) (sigVec p q (-s)) = 0 := by
  unfold dotProduct sigVec
  have hsplit : ∑ j : Fin d,
      ((Real.sqrt 2)⁻¹ * ((if j = p then (1 : ℝ) else 0) + s * (if j = q then 1 else 0))) *
      ((Real.sqrt 2)⁻¹ * ((if j = p then (1 : ℝ) else 0) + (-s) * (if j = q then 1 else 0))) =
      ∑ j ∈ ({p, q} : Finset (Fin d)),
        ((Real.sqrt 2)⁻¹ * ((if j = p then (1 : ℝ) else 0) + s * (if j = q then 1 else 0))) *
        ((Real.sqrt 2)⁻¹ * ((if j = p then (1 : ℝ) else 0) + (-s) * (if j = q then 1 else 0))) :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]).symm
  rw [hsplit, Finset.sum_pair hpq]
  simp only [ite_true, hpq, hpq.symm, ite_false, mul_zero, add_zero, zero_add, mul_one]
  have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ +
      ((Real.sqrt 2)⁻¹ * s) * ((Real.sqrt 2)⁻¹ * (-s)) =
      (Real.sqrt 2)⁻¹ ^ 2 * (1 - s ^ 2) := by ring
  rw [this, hs]; ring

lemma sigVec_decomp {d : ℕ} {p q : Fin d} (hpq : p ≠ q) {s : ℝ} (hs : s ^ 2 = 1)
    (v : Fin d → ℝ) (j : Fin d) :
    v j = dotProduct v (sigVec p q s) * sigVec p q s j +
          dotProduct v (sigVec p q (-s)) * sigVec p q (-s) j +
          bulkProj p q v j := by
  have hdp : ∀ t : ℝ, dotProduct v (sigVec p q t) = (Real.sqrt 2)⁻¹ * (v p + t * v q) := by
    intro t; unfold dotProduct sigVec
    have hsplit : ∑ k : Fin d, v k * ((Real.sqrt 2)⁻¹ *
        ((if k = p then (1 : ℝ) else 0) + t * (if k = q then 1 else 0))) =
        ∑ k ∈ ({p, q} : Finset (Fin d)), v k * ((Real.sqrt 2)⁻¹ *
        ((if k = p then (1 : ℝ) else 0) + t * (if k = q then 1 else 0))) :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]).symm
    rw [hsplit, Finset.sum_pair hpq]
    simp only [ite_true, hpq, hpq.symm, ite_false, mul_zero, add_zero, zero_add, mul_one]; ring
  rw [hdp s, hdp (-s)]
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  by_cases hp : j = p
  · subst hp; simp only [sigVec, bulkProj, ite_true, hpq, ite_false, true_or, mul_zero, add_zero,
      mul_one]
    have hrew : (Real.sqrt 2)⁻¹ * (v j + s * v q) * (Real.sqrt 2)⁻¹ +
        (Real.sqrt 2)⁻¹ * (v j + -s * v q) * (Real.sqrt 2)⁻¹ =
        2 * (Real.sqrt 2)⁻¹ ^ 2 * v j := by ring
    rw [hrew, hinv2]; ring
  · by_cases hq : j = q
    · subst hq; simp only [sigVec, bulkProj, hp, ite_false, ite_true, or_true, mul_zero, zero_add,
        add_zero, mul_one]
      have hrew : (Real.sqrt 2)⁻¹ * (v p + s * v j) * ((Real.sqrt 2)⁻¹ * s) +
          (Real.sqrt 2)⁻¹ * (v p + -s * v j) * ((Real.sqrt 2)⁻¹ * -s) =
          2 * (Real.sqrt 2)⁻¹ ^ 2 * s ^ 2 * v j := by ring
      rw [hrew, hinv2, hs]; ring
    · simp only [sigVec, bulkProj, hp, hq, ite_false, or_self, mul_zero, add_zero, zero_add]

lemma sigVec_dot_xVec_abs_le {d : ℕ} {p q : Fin d} (hpq : p ≠ q) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x : Fin d → Bool) :
    |dotProduct (sigVec p q s) (xVec x)| ≤ Real.sqrt 2 := by
  have hdp : dotProduct (sigVec p q s) (xVec x) = (Real.sqrt 2)⁻¹ * (sgnB (x p) + s * sgnB (x q)) := by
    unfold dotProduct sigVec xVec
    have hsplit : ∑ k : Fin d, ((Real.sqrt 2)⁻¹ *
        ((if k = p then (1 : ℝ) else 0) + s * (if k = q then 1 else 0))) * sgnB (x k) =
        ∑ k ∈ ({p, q} : Finset (Fin d)), ((Real.sqrt 2)⁻¹ *
        ((if k = p then (1 : ℝ) else 0) + s * (if k = q then 1 else 0))) * sgnB (x k) :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]).symm
    rw [hsplit, Finset.sum_pair hpq]
    simp only [ite_true, hpq, hpq.symm, ite_false, mul_zero, add_zero, zero_add, mul_one]; ring
  rw [hdp, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))]
  have hb : |sgnB (x p) + s * sgnB (x q)| ≤ 2 := by
    rcases hs with rfl | rfl <;> cases x p <;> cases x q <;> norm_num [sgnB]
  calc (Real.sqrt 2)⁻¹ * |sgnB (x p) + s * sgnB (x q)|
      ≤ (Real.sqrt 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Real.sqrt 2 := by
        calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
              rw [Real.mul_self_sqrt (by norm_num)]
          _ = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * Real.sqrt 2 := by ring
          _ = Real.sqrt 2 := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul]

lemma bulkProj_normSq_le {d : ℕ} (p q : Fin d) (v : Fin d → ℝ) :
    vecNormSq (bulkProj p q v) ≤ vecNormSq v :=
  Finset.sum_le_sum fun j _ => by
    unfold bulkProj; split_ifs <;> simp [sq_nonneg]

lemma targetMat_mulVec_sigVec {d : ℕ} {p q : Fin d} (hpq : p ≠ q) {s : ℝ} (hs : s ^ 2 = 1) :
    (targetMat p q).mulVec (sigVec p q s) = fun j => s * sigVec p q s j := by
  funext j
  unfold Matrix.mulVec dotProduct targetMat sigVec
  have hrow : ∀ k : Fin d, (if (j = p ∧ k = q) ∨ (j = q ∧ k = p) then (1 : ℝ) else 0) *
      ((Real.sqrt 2)⁻¹ * ((if k = p then (1 : ℝ) else 0) + s * (if k = q then 1 else 0))) =
      (if j = p ∧ k = q then (Real.sqrt 2)⁻¹ * s else 0) +
      (if j = q ∧ k = p then (Real.sqrt 2)⁻¹ else 0) := fun k => by
    by_cases h1 : j = p ∧ k = q
    · rcases h1 with ⟨rfl, rfl⟩; simp [hpq, hpq.symm]
    · by_cases h2 : j = q ∧ k = p
      · rcases h2 with ⟨rfl, rfl⟩; simp [hpq, hpq.symm]
      · simp [h1, h2]
  simp_rw [hrow, Finset.sum_add_distrib]
  by_cases hj1 : j = p
  · subst hj1; simp [hpq]; ring
  · by_cases hj2 : j = q
    · subst hj2; simp [hpq.symm]
      rw [show s * ((Real.sqrt 2)⁻¹ * s) = s ^ 2 * (Real.sqrt 2)⁻¹ by ring, hs, one_mul]
    · simp [hj1, hj2]

lemma targetMat_mulVec_bulk {d : ℕ} (p q : Fin d) (v : Fin d → ℝ) :
    (targetMat p q).mulVec (bulkProj p q v) = 0 := by
  funext j; unfold Matrix.mulVec dotProduct targetMat bulkProj
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = p ∨ k = q
  · simp [hk]
  · simp only [not_or] at hk
    have : ¬((j = p ∧ k = q) ∨ (j = q ∧ k = p)) := by tauto
    simp [this]

set_option maxHeartbeats 1200000 in
/-- Elementary spectral perturbation lemma (zero external Davis–Kahan needed):
If a real symmetric matrix `M` satisfies `‖M - E_{pq}‖_op ≤ ε` with `0 ≤ ε < 1/4`, then `M`
admits orthonormal eigenvectors `(v₊, v₋)` with eigenvalues `|λ₊ - 1| ≤ ε`, `|λ₋ + 1| ≤ ε`,
aligned sign `‖v_± - u_±‖₂ ≤ 3 ε`, and ALL remaining eigenvalues satisfying `|λ k| ≤ ε`! -/
theorem targetMat_symm_perturbation_spectrum {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    {M : Matrix (Fin d) (Fin d) ℝ} (hSymm : M.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 4)
    (hpert : ∀ u : Fin d → ℝ, vecNormSq ((M - targetMat p q).mulVec u) ≤ ε ^ 2 * vecNormSq u) :
    ∃ (kpos kneg : Fin d) (spos sneg : ℝ),
      kpos ≠ kneg ∧ (spos = 1 ∨ spos = -1) ∧ (sneg = 1 ∨ sneg = -1) ∧
      |hSymm.eigenvalues kpos - 1| ≤ ε ∧
      |hSymm.eigenvalues kneg + 1| ≤ ε ∧
      vecNorm (fun j => spos * hSymm.eigenvectorBasis kpos j - sigVec p q 1 j) ≤ 3 * ε ∧
      vecNorm (fun j => sneg * hSymm.eigenvectorBasis kneg j - sigVec p q (-1) j) ≤ 3 * ε ∧
      (∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hSymm.eigenvalues k| ≤ ε) := by
  let b := hSymm.eigenvectorBasis
  let lam := hSymm.eigenvalues
  have hbnorm : ∀ k : Fin d, vecNormSq (b k) = 1 := fun k => by
    have h := b.orthonormal.1 k
    have hsq : ‖b k‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    exact le_antisymm
      ((Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]).symm.trans_le hsq.le)
      (hsq.ge.trans_eq (Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]))
  have hmode : ∀ k : Fin d,
      (lam k - 1) ^ 2 * dotProduct (b k) (sigVec p q 1) ^ 2 +
      (lam k + 1) ^ 2 * dotProduct (b k) (sigVec p q (-1)) ^ 2 +
      lam k ^ 2 * vecNormSq (bulkProj p q (b k)) ≤ ε ^ 2 := by
    intro k
    have hdiff_le := hpert (b k)
    rw [hbnorm k, mul_one] at hdiff_le
    set cp := dotProduct (b k) (sigVec p q 1)
    set cm := dotProduct (b k) (sigVec p q (-1))
    set r := bulkProj p q (b k)
    have hdecomp : (M - targetMat p q).mulVec (b k) =
        fun j => (lam k - 1) * cp * sigVec p q 1 j +
                 (lam k + 1) * cm * sigVec p q (-1) j +
                 lam k * r j := by
      rw [Matrix.sub_mulVec, hSymm.mulVec_eigenvectorBasis k]
      have hb_eq : (b k : Fin d → ℝ) =
          fun j => cp * sigVec p q 1 j + cm * sigVec p q (-1) j + r j :=
        funext fun j => sigVec_decomp hpq (by norm_num) (b k) j
      have hEb : (targetMat p q).mulVec (b k) =
          fun j => cp * sigVec p q 1 j - cm * sigVec p q (-1) j := by
        rw [hb_eq]
        have hlin : (targetMat p q).mulVec
            (fun j => cp * sigVec p q 1 j + cm * sigVec p q (-1) j + r j) =
            fun j => cp * (targetMat p q).mulVec (sigVec p q 1) j +
              cm * (targetMat p q).mulVec (sigVec p q (-1)) j +
              (targetMat p q).mulVec r j := by
          ext j; simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum]; congr 1
          · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin, targetMat_mulVec_sigVec hpq (by norm_num),
          targetMat_mulVec_sigVec hpq (by norm_num), targetMat_mulVec_bulk]
        funext j; simp; ring
      funext j
      change lam k * b k j - (targetMat p q).mulVec (b k) j = _
      rw [hEb, congrFun hb_eq j]; ring
    have hnorm_eq : vecNormSq ((M - targetMat p q).mulVec (b k)) =
        (lam k - 1) ^ 2 * cp ^ 2 + (lam k + 1) ^ 2 * cm ^ 2 + lam k ^ 2 * vecNormSq r := by
      rw [hdecomp]; unfold vecNormSq
      have hup := sigVec_normSq hpq (s := 1) (by norm_num)
      have hum := sigVec_normSq hpq (s := -1) (by norm_num)
      have horth := sigVec_orth hpq (s := 1) (by norm_num)
      have hrb : ∀ s : ℝ, dotProduct r (sigVec p q s) = 0 := fun s => by
        unfold dotProduct r bulkProj sigVec
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = p ∨ j = q
        · simp [hj]
        · simp only [not_or] at hj; simp [hj.1, hj.2]
      calc ∑ j, ((lam k - 1) * cp * sigVec p q 1 j +
              (lam k + 1) * cm * sigVec p q (-1) j + lam k * r j) ^ 2
          = ((lam k - 1) * cp) ^ 2 * vecNormSq (sigVec p q 1) +
            ((lam k + 1) * cm) ^ 2 * vecNormSq (sigVec p q (-1)) +
            lam k ^ 2 * vecNormSq r +
            2 * ((lam k - 1) * cp) * ((lam k + 1) * cm) * dotProduct (sigVec p q 1) (sigVec p q (-1)) +
            2 * ((lam k - 1) * cp) * lam k * dotProduct r (sigVec p q 1) +
            2 * ((lam k + 1) * cm) * lam k * dotProduct r (sigVec p q (-1)) := by
            unfold vecNormSq dotProduct; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = (lam k - 1) ^ 2 * cp ^ 2 + (lam k + 1) ^ 2 * cm ^ 2 + lam k ^ 2 * vecNormSq r := by
            rw [hup, hum, horth, hrb 1, hrb (-1)]; ring
    rwa [hnorm_eq] at hdiff_le
  have hpyth_b : ∀ k : Fin d,
      dotProduct (b k) (sigVec p q 1) ^ 2 + dotProduct (b k) (sigVec p q (-1)) ^ 2 +
      vecNormSq (bulkProj p q (b k)) = 1 := by
    intro k
    have hsplit : ∑ j : Fin d, b k j ^ 2 =
        ∑ j ∈ ({p, q} : Finset (Fin d)), b k j ^ 2 + vecNormSq (bulkProj p q (b k)) := by
      unfold vecNormSq bulkProj
      have h1 : ∑ j : Fin d, b k j ^ 2 =
          ∑ j ∈ ({p, q} : Finset (Fin d)), b k j ^ 2 +
          ∑ j ∈ ({p, q} : Finset (Fin d))ᶜ, b k j ^ 2 :=
        (Finset.sum_add_sum_compl {p, q} (fun j => b k j ^ 2)).symm
      rw [h1]; congr 1
      have h2 : ∑ j : Fin d, (if j = p ∨ j = q then (0 : ℝ) else b k j) ^ 2 =
          ∑ j ∈ ({p, q} : Finset (Fin d))ᶜ, b k j ^ 2 := by
        have hite : ∀ j : Fin d, (if j = p ∨ j = q then (0 : ℝ) else b k j) ^ 2 =
            if ¬(j = p ∨ j = q) then b k j ^ 2 else 0 := fun j => by split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp [Finset.mem_compl, not_or]) fun j hj => ?_
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]
      exact h2.symm
    have hdp : ∀ s : ℝ, dotProduct (b k) (sigVec p q s) =
        (Real.sqrt 2)⁻¹ * (b k p + s * b k q) := fun s => by
      unfold dotProduct sigVec
      have hs : ∑ j : Fin d, b k j * ((Real.sqrt 2)⁻¹ *
          ((if j = p then (1 : ℝ) else 0) + s * (if j = q then 1 else 0))) =
          ∑ j ∈ ({p, q} : Finset (Fin d)), b k j * ((Real.sqrt 2)⁻¹ *
          ((if j = p then (1 : ℝ) else 0) + s * (if j = q then 1 else 0))) :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2]).symm
      rw [hs, Finset.sum_pair hpq]
      simp only [ite_true, hpq, hpq.symm, ite_false, mul_zero, add_zero, zero_add, mul_one]; ring
    have hpq_sq : dotProduct (b k) (sigVec p q 1) ^ 2 + dotProduct (b k) (sigVec p q (-1)) ^ 2 =
        b k p ^ 2 + b k q ^ 2 := by
      rw [hdp 1, hdp (-1)]
      have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [hinv2]
    rw [hpq_sq, ← Finset.sum_pair (f := fun j => b k j ^ 2) hpq, ← hsplit]
    exact hbnorm k
  -- Every eigenvalue lies in `[-1 - ε, -1 + ε] ∪ [-ε, ε] ∪ [1 - ε, 1 + ε]`
  have hspec_loc : ∀ k : Fin d,
      |lam k - 1| ≤ ε ∨ |lam k + 1| ≤ ε ∨ |lam k| ≤ ε := by
    intro k
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have hm := hmode k
    have hp := hpyth_b k
    have hlow : ε ^ 2 < min ((lam k - 1) ^ 2) (min ((lam k + 1) ^ 2) (lam k ^ 2)) := by
      rw [lt_min_iff, lt_min_iff]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_abs (lam k - 1), sq_abs (lam k + 1), sq_abs (lam k),
        abs_nonneg (lam k - 1), abs_nonneg (lam k + 1), abs_nonneg (lam k)]
    have hge : min ((lam k - 1) ^ 2) (min ((lam k + 1) ^ 2) (lam k ^ 2)) ≤
        (lam k - 1) ^ 2 * dotProduct (b k) (sigVec p q 1) ^ 2 +
        (lam k + 1) ^ 2 * dotProduct (b k) (sigVec p q (-1)) ^ 2 +
        lam k ^ 2 * vecNormSq (bulkProj p q (b k)) := by
      set m := min ((lam k - 1) ^ 2) (min ((lam k + 1) ^ 2) (lam k ^ 2))
      have hm1 : m ≤ (lam k - 1) ^ 2 := min_le_left _ _
      have hm2 : m ≤ (lam k + 1) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : m ≤ lam k ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      calc m = m * 1 := (mul_one m).symm
        _ = m * (dotProduct (b k) (sigVec p q 1) ^ 2 + dotProduct (b k) (sigVec p q (-1)) ^ 2 +
              vecNormSq (bulkProj p q (b k))) := by rw [hp]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (dotProduct (b k) (sigVec p q 1)))
            have := mul_le_mul_of_nonneg_right hm2 (sq_nonneg (dotProduct (b k) (sigVec p q (-1))))
            have := mul_le_mul_of_nonneg_right hm3 (vecNormSq_nonneg (bulkProj p q (b k)))
            linarith
    linarith
  -- Alignment bound for any eigenvector with `|lam k - s| ≤ ε`
  have halign : ∀ k : Fin d, ∀ s : ℝ, s = 1 ∨ s = -1 → |lam k - s| ≤ ε →
      ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
        vecNorm (fun j => sg * b k j - sigVec p q s j) ≤ 3 * ε ∧
        1 - 4 * ε ^ 2 ≤ dotProduct (b k) (sigVec p q s) ^ 2 := by
    intro k s hs hlam
    have hm := hmode k
    have hp := hpyth_b k
    have hrem : 1 - dotProduct (b k) (sigVec p q s) ^ 2 ≤ 4 * ε ^ 2 := by
      rcases hs with rfl | rfl
      · have h1 : (1 / 4 : ℝ) ≤ (lam k + 1) ^ 2 := by
          have := (abs_le.mp hlam).1; nlinarith
        have h2 : (1 / 4 : ℝ) ≤ lam k ^ 2 := by
          have := (abs_le.mp hlam).1; nlinarith
        have hsum : (1 / 4 : ℝ) * (dotProduct (b k) (sigVec p q (-1)) ^ 2 +
            vecNormSq (bulkProj p q (b k))) ≤ ε ^ 2 := by
          nlinarith [sq_nonneg (lam k - 1), sq_nonneg (dotProduct (b k) (sigVec p q 1)),
            sq_nonneg (dotProduct (b k) (sigVec p q (-1))), vecNormSq_nonneg (bulkProj p q (b k))]
        linarith
      · have h1 : (1 / 4 : ℝ) ≤ (lam k - 1) ^ 2 := by
          have := (abs_le.mp hlam).2; nlinarith
        have h2 : (1 / 4 : ℝ) ≤ lam k ^ 2 := by
          have := (abs_le.mp hlam).2; nlinarith
        have hsum : (1 / 4 : ℝ) * (dotProduct (b k) (sigVec p q 1) ^ 2 +
            vecNormSq (bulkProj p q (b k))) ≤ ε ^ 2 := by
          nlinarith [sq_nonneg (lam k + 1), sq_nonneg (dotProduct (b k) (sigVec p q 1)),
            sq_nonneg (dotProduct (b k) (sigVec p q (-1))), vecNormSq_nonneg (bulkProj p q (b k))]
        linarith
    have hc2 : 1 - 4 * ε ^ 2 ≤ dotProduct (b k) (sigVec p q s) ^ 2 := by linarith
    let sg : ℝ := if 0 ≤ dotProduct (b k) (sigVec p q s) then 1 else -1
    have hsg : sg = 1 ∨ sg = -1 := by unfold sg; split_ifs <;> simp
    have hdp_abs : sg * dotProduct (b k) (sigVec p q s) = |dotProduct (b k) (sigVec p q s)| := by
      unfold sg; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsq_dist : vecNormSq (fun j => sg * b k j - sigVec p q s j) ≤ (3 * ε) ^ 2 := by
      have hus : vecNormSq (sigVec p q s) = 1 :=
        sigVec_normSq hpq (by rcases hs with rfl | rfl <;> norm_num)
      have hsg2 : sg ^ 2 = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
      have hexp : vecNormSq (fun j => sg * b k j - sigVec p q s j) =
          sg ^ 2 * vecNormSq (b k) + vecNormSq (sigVec p q s) -
          2 * (sg * dotProduct (b k) (sigVec p q s)) := by
        unfold vecNormSq dotProduct; simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hsg2, hbnorm k, hus, hdp_abs]
      have habs_ge : 1 - 4 * ε ^ 2 ≤ |dotProduct (b k) (sigVec p q s)| := by
        have hle1 : |dotProduct (b k) (sigVec p q s)| ≤ 1 := by
          have := dotProduct_le_vecNorm_mul (b k) (sigVec p q s)
          unfold vecNorm at this; rwa [hbnorm k, hus, Real.sqrt_one, mul_one] at this
        nlinarith [sq_abs (dotProduct (b k) (sigVec p q s)), abs_nonneg (dotProduct (b k) (sigVec p q s))]
      nlinarith
    refine ⟨sg, hsg, ?_, hc2⟩
    unfold vecNorm
    calc Real.sqrt (vecNormSq _) ≤ Real.sqrt ((3 * ε) ^ 2) := Real.sqrt_le_sqrt hsq_dist
      _ = 3 * ε := Real.sqrt_sq (by linarith)
  -- Shared Rayleigh-quotient spectral expansion for any unit vector `w`
  have hrayleigh : ∀ w : Fin d → ℝ, vecNormSq w = 1 →
      dotProduct w (M.mulVec w) = ∑ k : Fin d, lam k * dotProduct (b k) w ^ 2 ∧
      ∑ k : Fin d, dotProduct (b k) w ^ 2 = 1 := by
    intro w hw
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    have hMu : M.mulVec w = ∑ k : Fin d, (lam k * inner ℝ (b k) u) • (b k : Fin d → ℝ) := by
      have hdecomp : u = ∑ k : Fin d, inner ℝ (b k) u • b k := (b.sum_repr' u).symm
      have h1 : M.mulVec u.ofLp = ∑ k : Fin d, inner ℝ (b k) u • (M.mulVec (b k).ofLp) := by
        conv_lhs => rw [hdecomp]
        funext j; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [show w = u.ofLp from rfl, h1]
      funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he := congrFun (hSymm.mulVec_eigenvectorBasis k) j
      simp only [Pi.smul_apply, smul_eq_mul] at he
      change inner ℝ (b k) u * M.mulVec (hSymm.eigenvectorBasis k).ofLp j =
        lam k * inner ℝ (b k) u * (hSymm.eigenvectorBasis k).ofLp j
      rw [he]; ring
    constructor
    · rw [hMu]
      calc dotProduct w (∑ k : Fin d, (lam k * inner ℝ (b k) u) • (b k : Fin d → ℝ))
          = ∑ k : Fin d, (lam k * inner ℝ (b k) u) * dotProduct w (b k) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k : Fin d, lam k * dotProduct (b k) w ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hi : inner ℝ (b k) u = dotProduct (b k) w := by
              simp [u, PiLp.inner_apply, dotProduct, mul_comm]
            rw [hi, dotProduct_comm w]; ring
    · have h := b.sum_sq_norm_inner_right u
      have hu : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_congr rfl fun j _ => by simp [u, Real.norm_eq_abs, sq_abs]).trans hw
      rw [hu] at h; rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1; simp [u, PiLp.inner_apply, dotProduct, mul_comm]
  -- Existence of `kpos` and `kneg` via Rayleigh quotient on `u_+` and `u_-`
  have hex_pos : ∃ k : Fin d, |lam k - 1| ≤ ε := by
    have hus := sigVec_normSq hpq (s := 1) (by norm_num)
    have ⟨hspec_q, hparseval⟩ := hrayleigh (sigVec p q 1) hus
    have hq_ge : 1 - ε ≤ dotProduct (sigVec p q 1) (M.mulVec (sigVec p q 1)) := by
      have hdiff := hpert (sigVec p q 1)
      rw [hus, mul_one] at hdiff
      have hcs := dotProduct_le_vecNorm_mul (sigVec p q 1) ((M - targetMat p q).mulVec (sigVec p q 1))
      have hn1 : vecNorm (sigVec p q 1) = 1 := by unfold vecNorm; rw [hus, Real.sqrt_one]
      have hn2 : vecNorm ((M - targetMat p q).mulVec (sigVec p q 1)) ≤ ε := by
        unfold vecNorm; calc Real.sqrt _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdiff
          _ = ε := Real.sqrt_sq hε0
      have hbd : |dotProduct (sigVec p q 1) ((M - targetMat p q).mulVec (sigVec p q 1))| ≤ ε := by
        rw [hn1, one_mul] at hcs; exact hcs.trans hn2
      have hE : dotProduct (sigVec p q 1) ((targetMat p q).mulVec (sigVec p q 1)) = 1 := by
        rw [targetMat_mulVec_sigVec hpq (by norm_num)]
        simpa [dotProduct, vecNormSq, sq] using hus
      rw [Matrix.sub_mulVec, dotProduct_sub, hE] at hbd
      linarith [(abs_le.mp hbd).1]
    by_contra hnone; push_neg at hnone
    have hle_all : ∀ k : Fin d, lam k ≤ ε := fun k => by
      rcases hspec_loc k with h1 | h2 | h3
      · linarith [hnone k]
      · have := (abs_le.mp h2).2; linarith
      · exact (abs_le.mp h3).2
    have hsum_le : ∑ k : Fin d, lam k * dotProduct (b k) (sigVec p q 1) ^ 2 ≤ ε := by
      calc ∑ k, lam k * dotProduct (b k) (sigVec p q 1) ^ 2
          ≤ ∑ k, ε * dotProduct (b k) (sigVec p q 1) ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hle_all k) (sq_nonneg _)
        _ = ε * ∑ k, dotProduct (b k) (sigVec p q 1) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = ε := by rw [hparseval, mul_one]
    linarith
  have hex_neg : ∃ k : Fin d, |lam k + 1| ≤ ε := by
    have hus := sigVec_normSq hpq (s := -1) (by norm_num)
    have ⟨hspec_q, hparseval⟩ := hrayleigh (sigVec p q (-1)) hus
    have hq_le : dotProduct (sigVec p q (-1)) (M.mulVec (sigVec p q (-1))) ≤ -1 + ε := by
      have hdiff := hpert (sigVec p q (-1))
      rw [hus, mul_one] at hdiff
      have hcs := dotProduct_le_vecNorm_mul (sigVec p q (-1)) ((M - targetMat p q).mulVec (sigVec p q (-1)))
      have hn1 : vecNorm (sigVec p q (-1)) = 1 := by unfold vecNorm; rw [hus, Real.sqrt_one]
      have hn2 : vecNorm ((M - targetMat p q).mulVec (sigVec p q (-1))) ≤ ε := by
        unfold vecNorm; calc Real.sqrt _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdiff
          _ = ε := Real.sqrt_sq hε0
      have hbd : |dotProduct (sigVec p q (-1)) ((M - targetMat p q).mulVec (sigVec p q (-1)))| ≤ ε := by
        rw [hn1, one_mul] at hcs; exact hcs.trans hn2
      have hE : dotProduct (sigVec p q (-1)) ((targetMat p q).mulVec (sigVec p q (-1))) = -1 := by
        rw [targetMat_mulVec_sigVec hpq (by norm_num)]
        have hdot : dotProduct (sigVec p q (-1)) (fun j => (-1 : ℝ) * sigVec p q (-1) j) =
            -vecNormSq (sigVec p q (-1)) := by
          unfold dotProduct vecNormSq
          calc ∑ j, sigVec p q (-1) j * ((-1 : ℝ) * sigVec p q (-1) j)
              = ∑ j, -(sigVec p q (-1) j ^ 2) := Finset.sum_congr rfl fun j _ => by ring
            _ = -(∑ j, sigVec p q (-1) j ^ 2) := by rw [Finset.sum_neg_distrib]
        rw [hdot, hus]
      rw [Matrix.sub_mulVec, dotProduct_sub, hE] at hbd
      linarith [(abs_le.mp hbd).2]
    by_contra hnone; push_neg at hnone
    have hge_all : ∀ k : Fin d, -ε ≤ lam k := fun k => by
      rcases hspec_loc k with h1 | h2 | h3
      · have := (abs_le.mp h1).1; linarith
      · linarith [hnone k]
      · exact (abs_le.mp h3).1
    have hsum_ge : -ε ≤ ∑ k : Fin d, lam k * dotProduct (b k) (sigVec p q (-1)) ^ 2 := by
      calc -ε = (-ε) * ∑ k, dotProduct (b k) (sigVec p q (-1)) ^ 2 := by rw [hparseval, mul_one]
        _ = ∑ k, (-ε) * dotProduct (b k) (sigVec p q (-1)) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ k, lam k * dotProduct (b k) (sigVec p q (-1)) ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hge_all k) (sq_nonneg _)
    linarith
  obtain ⟨kpos, hkpos⟩ := hex_pos
  obtain ⟨kneg, hkneg⟩ := hex_neg
  have hkne : kpos ≠ kneg := by
    intro h; subst h
    have h1 := (abs_le.mp hkpos).1
    have h2 := (abs_le.mp hkneg).2
    linarith
  obtain ⟨spos, hspos, hpos_dist, hpos_c2⟩ := halign kpos 1 (Or.inl rfl) hkpos
  obtain ⟨sneg, hsneg, hneg_dist, hneg_c2⟩ := halign kneg (-1) (Or.inr rfl) (by simpa [sub_neg_eq_add] using hkneg)
  have hbulk_eig : ∀ k : Fin d, k ≠ kpos → k ≠ kneg → |lam k| ≤ ε := by
    intro k hk1 hk2
    rcases hspec_loc k with h1 | h2 | h3
    · exfalso
      obtain ⟨_, _, _, hc2⟩ := halign k 1 (Or.inl rfl) h1
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (sigVec p q 1)
      have hparseval := b.sum_sq_norm_inner_right u
      have hu : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_congr rfl fun j _ => by simp [u, Real.norm_eq_abs, sq_abs]).trans
          (sigVec_normSq hpq (s := 1) (by norm_num))
      rw [hu] at hparseval
      have htwo' : ‖inner ℝ (b kpos) u‖ ^ 2 + ‖inner ℝ (b k) u‖ ^ 2 ≤ 1 := by
        have hsub : ({kpos, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          (f := fun j => ‖inner ℝ (b j) u‖ ^ 2)
        rw [Finset.sum_pair hk1.symm, hparseval] at hs; exact hs
      have hi1 : ‖inner ℝ (b kpos) u‖ ^ 2 = dotProduct (b kpos) (sigVec p q 1) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]; congr 1; simp [u, PiLp.inner_apply, dotProduct, mul_comm]
      have hi2 : ‖inner ℝ (b k) u‖ ^ 2 = dotProduct (b k) (sigVec p q 1) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]; congr 1; simp [u, PiLp.inner_apply, dotProduct, mul_comm]
      rw [hi1, hi2] at htwo'
      nlinarith
    · exfalso
      obtain ⟨_, _, _, hc2⟩ := halign k (-1) (Or.inr rfl) (by simpa [sub_neg_eq_add] using h2)
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (sigVec p q (-1))
      have hparseval := b.sum_sq_norm_inner_right u
      have hu : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_congr rfl fun j _ => by simp [u, Real.norm_eq_abs, sq_abs]).trans
          (sigVec_normSq hpq (s := -1) (by norm_num))
      rw [hu] at hparseval
      have htwo' : ‖inner ℝ (b kneg) u‖ ^ 2 + ‖inner ℝ (b k) u‖ ^ 2 ≤ 1 := by
        have hsub : ({kneg, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          (f := fun j => ‖inner ℝ (b j) u‖ ^ 2)
        rw [Finset.sum_pair hk2.symm, hparseval] at hs; exact hs
      have hi1 : ‖inner ℝ (b kneg) u‖ ^ 2 = dotProduct (b kneg) (sigVec p q (-1)) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]; congr 1; simp [u, PiLp.inner_apply, dotProduct, mul_comm]
      have hi2 : ‖inner ℝ (b k) u‖ ^ 2 = dotProduct (b k) (sigVec p q (-1)) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]; congr 1; simp [u, PiLp.inner_apply, dotProduct, mul_comm]
      rw [hi1, hi2] at htwo'
      nlinarith
    · exact h3
  exact ⟨kpos, kneg, spos, sneg, hkne, hspos, hsneg, hkpos, hkneg, hpos_dist, hneg_dist, hbulk_eig⟩

/-! ### Part 8 (Stage 2): Phase 1 Good-Event Definition & Deterministic Guarantees -/

set_option maxHeartbeats 1200000 in
/-- Exact uniform initialization-count tail bounds via Hoeffding & Chernoff (`s = 1`):
for `m ≥ 8 log d`, `m_+ ∈ [m/4, 3m/4]` and `n_+, n_- ≥ m/16` fail with prob `≤ 6 * d^{-3/4}`! -/
theorem init_good_neuron_counts_tail {d m : ℕ} (hd : 2 ≤ d)
    (hm : 8 * Real.log (d : ℝ) ≤ (m : ℝ)) {p q : Fin d} (hpq : p ≠ q) :
    let mPos := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false)).card
    let nGoodP := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false ∧ z.2 r p = z.2 r q)).card
    let nGoodM := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = true ∧ z.2 r p ≠ z.2 r q)).card
    (d35InitCodeMeas d m).real
      {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ) ∨
           (nGoodP z : ℝ) < (m : ℝ) / 16 ∨ (nGoodM z : ℝ) < (m : ℝ) / 16} ≤
      6 * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
  intro mPos nGoodP nGoodM
  haveI := d35InitCodeMeas_isProb d m
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hmeas_real : ∀ (P : (Fin m → Bool) × (Fin m → Fin d → Bool) → Prop) [DecidablePred P],
      (d35InitCodeMeas d m).real {z | P z} =
        ((Finset.univ.filter P).card : ℝ) /
          (Fintype.card ((Fin m → Bool) × (Fin m → Fin d → Bool)) : ℝ) := by
    intro P _; rw [d35InitCodeMeas, MeasureTheory.measureReal_def, MeasureTheory.Measure.smul_apply,
      smul_eq_mul, MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      div_eq_inv_mul]
    congr 2
    exact congrArg Finset.card (by ext z; simp)
  -- Bound `mPos < m/4 ∨ mPos > 3m/4` using `rademacher_linear_tail`
  have hmPos_tail : (d35InitCodeMeas d m).real
      {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ)} ≤
      2 * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hrad := TheoryLab.Support.rademacher_linear_tail (d := m) (fun _ => (1 : ℝ))
      (t := (m : ℝ) / 2) (by positivity)
    have hsum_eq : ∀ α : Fin m → Bool,
        ∑ r : Fin m, (1 : ℝ) * sgnB (α r) =
        2 * ((Finset.univ.filter (fun r : Fin m => α r = false)).card : ℝ) - (m : ℝ) := by
      intro α
      have h1 : ∀ r : Fin m, sgnB (α r) = (if α r = false then (2 : ℝ) else 0) - 1 := fun r => by
        cases α r <;> norm_num [sgnB]
      simp_rw [one_mul, h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_filter]
      simp [mul_comm]
    have hbij : (d35InitCodeMeas d m).real
        {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ)} =
        ((Finset.univ.filter (fun α : Fin m → Bool =>
          (m : ℝ) / 2 < |∑ r : Fin m, (1 : ℝ) * sgnB (α r)|)).card : ℝ) / (2 : ℝ) ^ m := by
      classical
      rw [hmeas_real]
      have hcard_tot : (Fintype.card ((Fin m → Bool) × (Fin m → Fin d → Bool)) : ℝ) =
          (2 : ℝ) ^ m * ((2 : ℝ) ^ d) ^ m := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
      have hcard_num : (Finset.univ.filter (fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
          (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ))).card =
          (Finset.univ.filter (fun α : Fin m → Bool =>
            (m : ℝ) / 2 < |∑ r : Fin m, (1 : ℝ) * sgnB (α r)|)).card *
          Fintype.card (Fin m → Fin d → Bool) := by
        rw [← Finset.card_univ (α := Fin m → Fin d → Bool), ← Finset.card_product]
        refine Finset.card_bij (fun z _ => z) ?_ (fun _ _ _ _ h => h) ?_
        · intro ⟨α, ω⟩ h
          have hp := (Finset.mem_filter.mp h).2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          rw [hsum_eq, lt_abs]; rcases hp with h1 | h2 <;> [right; left] <;> simp only [mPos] at * <;> linarith
        · intro ⟨α, ω⟩ h
          have hp := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
          refine ⟨(α, ω), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hsum_eq, lt_abs] at hp; rcases hp with h1 | h2 <;> [right; left] <;> simp only [mPos] at * <;> linarith
      rw [hcard_num, hcard_tot, Nat.cast_mul]
      have hcw : (Fintype.card (Fin m → Fin d → Bool) : ℝ) = ((2 : ℝ) ^ d) ^ m := by
        simp [Fintype.card_pi, Fintype.card_bool]
      rw [hcw]; field_simp [(by positivity : (0 : ℝ) < ((2 : ℝ) ^ d) ^ m).ne']
    rw [hbij]
    refine hrad.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.rpow_def_of_pos hd_pos]
    apply Real.exp_le_exp.mpr
    by_cases hm0 : m = 0
    · subst hm0
      have hlp : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      simp at hm; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hsimp : -(((m : ℝ) / 2) ^ 2) / (2 * ∑ _r : Fin m, (1 : ℝ) ^ 2) = -(m : ℝ) / 8 := by
      simp; field_simp [hm_pos.ne']; ring
    rw [hsimp]; linarith
  -- Chernoff bound for `Bin(m, 1/4) < m/16` (used for both `nGoodP` and `nGoodM`)
  have hchernoff : ∀ (ind : Bool → (Fin d → Bool) → Bool),
      (∀ z : Fin m → Bool × (Fin d → Bool), True) →
      ((Finset.univ.filter (fun p_pair : Bool × (Fin d → Bool) =>
        ind p_pair.1 p_pair.2 = true)).card : ℝ) /
        (Fintype.card (Bool × (Fin d → Bool)) : ℝ) = 1 / 4 →
      ((Finset.univ.filter (fun f : Fin m → Bool × (Fin d → Bool) =>
        ((Finset.univ.filter (fun r : Fin m => ind (f r).1 (f r).2 = true)).card : ℝ) <
          (m : ℝ) / 16)).card : ℝ) /
        ((Fintype.card (Bool × (Fin d → Bool)) : ℝ) ^ m) ≤
        (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
    intro ind _ hprob14
    set c : ℝ := (Fintype.card (Bool × (Fin d → Bool)) : ℝ)
    have hc_pos : 0 < c := by positivity
    let B := Finset.univ.filter (fun f : Fin m → Bool × (Fin d → Bool) =>
      ((Finset.univ.filter (fun r : Fin m => ind (f r).1 (f r).2 = true)).card : ℝ) < (m : ℝ) / 16)
    have h1_mgf : c⁻¹ * ∑ x : Bool × (Fin d → Bool),
        Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0)) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      have hcnt : ∑ x : Bool × (Fin d → Bool),
          Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0)) =
          ((Finset.univ.filter (fun x : Bool × (Fin d → Bool) => ind x.1 x.2 = true)).card : ℝ) *
            Real.exp (-1) +
          (c - ((Finset.univ.filter (fun x : Bool × (Fin d → Bool) => ind x.1 x.2 = true)).card : ℝ)) := by
        have ht : ∀ x : Bool × (Fin d → Bool),
            Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0)) =
            1 + (if ind x.1 x.2 = true then Real.exp (-1) - 1 else 0) := fun x => by
          by_cases h : ind x.1 x.2 = true <;> simp [h]
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change c + _ = _; ring
      have hp14 : c⁻¹ * ((Finset.univ.filter (fun x : Bool × (Fin d → Bool) => ind x.1 x.2 = true)).card : ℝ) = 1 / 4 := by
        rwa [← div_eq_inv_mul]
      rw [hcnt, mul_add, mul_sub, ← mul_assoc, hp14, inv_mul_cancel₀ hc_pos.ne']
      have he_m1 : Real.exp (-1) ≤ 3 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 3 / 8)]
        linarith [Real.exp_one_gt_d9]
      have he_16 : (27 / 32 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        have hup : Real.exp (1 / 6 : ℝ) ≤ 32 / 27 := by
          have hb := (abs_le.mp (Real.exp_bound (show |(1 / 6 : ℝ)| ≤ 1 by norm_num) (n := 3) (by norm_num))).2
          norm_num [Finset.sum_range_succ, Nat.factorial] at hb
          linarith
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num : (0 : ℝ) < 27 / 32) (Real.exp_pos _)]
        norm_num; exact hup
      linarith
    have hprod_eq : ∑ f : Fin m → Bool × (Fin d → Bool),
        Real.exp (-(∑ r : Fin m, (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0))) =
        (∑ x : Bool × (Fin d → Bool), Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0))) ^ m := by
      suffices h : ∀ r : ℕ, ∑ f : Fin r → Bool × (Fin d → Bool),
          Real.exp (-(∑ i : Fin r, (if ind (f i).1 (f i).2 = true then (1 : ℝ) else 0))) =
          (∑ x : Bool × (Fin d → Bool), Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0))) ^ r from h m
      intro r
      induction r with
      | zero => simp
      | succ k ih =>
        let e : ((Bool × (Fin d → Bool)) × (Fin k → Bool × (Fin d → Bool))) ≃
            (Fin (k + 1) → Bool × (Fin d → Bool)) :=
          { toFun := fun ⟨x, f⟩ => Fin.cons x f
            invFun := fun f => (f 0, Fin.tail f)
            left_inv := fun ⟨x, f⟩ => by ext <;> simp [Fin.tail]
            right_inv := fun f => Fin.cons_self_tail f }
        calc ∑ f : Fin (k + 1) → Bool × (Fin d → Bool),
              Real.exp (-(∑ r : Fin (k + 1), (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0)))
            = ∑ xf : (Bool × (Fin d → Bool)) × (Fin k → Bool × (Fin d → Bool)),
                Real.exp (-(if ind xf.1.1 xf.1.2 = true then (1 : ℝ) else 0)) *
                Real.exp (-(∑ r : Fin k, (if ind (xf.2 r).1 (xf.2 r).2 = true then (1 : ℝ) else 0))) := by
              rw [← Equiv.sum_comp e]
              refine Finset.sum_congr rfl fun ⟨x, f⟩ _ => ?_
              simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_add, Real.exp_add]
          _ = (∑ x : Bool × (Fin d → Bool), Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0))) *
                ∑ f : Fin k → Bool × (Fin d → Bool),
                  Real.exp (-(∑ r : Fin k, (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0))) := by
              rw [Fintype.sum_prod_type]
              calc ∑ x : Bool × (Fin d → Bool),
                    ∑ f : Fin k → Bool × (Fin d → Bool),
                      Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0)) *
                      Real.exp (-(∑ r : Fin k, (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0)))
                  = ∑ x : Bool × (Fin d → Bool),
                      Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0)) *
                      ∑ f : Fin k → Bool × (Fin d → Bool),
                        Real.exp (-(∑ r : Fin k, (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0))) :=
                    Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
                _ = _ := (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [ih, pow_succ']
    have hmark : ((B.card : ℝ) / c ^ m) * Real.exp (-((m : ℝ) / 16)) ≤
        Real.exp (-(m : ℝ) / 6) := by
      have hs : ∑ _f ∈ B, Real.exp (-((m : ℝ) / 16)) ≤
          ∑ f : Fin m → Bool × (Fin d → Bool),
            Real.exp (-(∑ r : Fin m, (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0))) := by
        calc ∑ _f ∈ B, Real.exp (-((m : ℝ) / 16))
            ≤ ∑ f ∈ B, Real.exp (-(∑ r : Fin m, (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0))) := by
              refine Finset.sum_le_sum fun f hf => Real.exp_le_exp.mpr ?_
              have hlt := (Finset.mem_filter.mp hf).2
              have hsum_f : ∑ r : Fin m, (if ind (f r).1 (f r).2 = true then (1 : ℝ) else 0) =
                  ((Finset.univ.filter (fun r : Fin m => ind (f r).1 (f r).2 = true)).card : ℝ) := by
                rw [← Finset.sum_filter]; simp
              rw [hsum_f]; linarith
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      rw [Finset.sum_const, nsmul_eq_mul, hprod_eq] at hs
      have hdiv := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ (c ^ m)⁻¹)
      have hpow : (c ^ m)⁻¹ * (∑ x : Bool × (Fin d → Bool),
          Real.exp (-(if ind x.1 x.2 = true then (1 : ℝ) else 0))) ^ m ≤ Real.exp (-(m : ℝ) / 6) := by
        rw [← inv_pow, ← mul_pow]
        calc _ ≤ (Real.exp (-(1 / 6 : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) h1_mgf m
          _ = Real.exp (-(m : ℝ) / 6) := by rw [← Real.exp_nat_mul]; congr 1; ring
      calc ((B.card : ℝ) / c ^ m) * Real.exp (-((m : ℝ) / 16))
          = (c ^ m)⁻¹ * ((B.card : ℝ) * Real.exp (-((m : ℝ) / 16))) := by ring
        _ ≤ Real.exp (-(m : ℝ) / 6) := hdiv.trans hpow
    have hm_exp := mul_le_mul_of_nonneg_right hmark (Real.exp_pos ((m : ℝ) / 16)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hm_exp
    refine hm_exp.trans ?_
    rw [Real.rpow_def_of_pos hd_pos]
    apply Real.exp_le_exp.mpr
    linarith
  have h14_p : ((Finset.univ.filter (fun x : Bool × (Fin d → Bool) =>
      (!x.1 && (x.2 p == x.2 q)) = true)).card : ℝ) /
      (Fintype.card (Bool × (Fin d → Bool)) : ℝ) = 1 / 4 := by
    let e := Equiv.piSplitAt p (fun _ : Fin d => Bool)
    have hcard_w : (Finset.univ.filter (fun w : Fin d → Bool => w p = w q)).card * 2 =
        Fintype.card (Fin d → Bool) := by
      let fl : (Fin d → Bool) ≃ (Fin d → Bool) :=
        { toFun := fun w => Function.update w p (!(w p))
          invFun := fun w => Function.update w p (!(w p))
          left_inv := fun w => by ext j; by_cases h : j = p <;> simp [h]
          right_inv := fun w => by ext j; by_cases h : j = p <;> simp [h] }
      have hdisj : Disjoint (Finset.univ.filter (fun w : Fin d → Bool => w p = w q))
          (Finset.univ.filter (fun w : Fin d → Bool => w p ≠ w q)) := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      have heq_c : (Finset.univ.filter (fun w : Fin d → Bool => w p = w q)).card =
          (Finset.univ.filter (fun w : Fin d → Bool => w p ≠ w q)).card :=
        Finset.card_bij (fun w _ => fl w)
          (fun w hw => by
            have h := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp [fl, Function.update_of_ne hpq.symm, h])
          (fun _ _ _ _ h => fl.injective h)
          (fun w hw => ⟨fl w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp hw).2
            cases hp : w p <;> cases hq : w q <;> simp [fl, Function.update_of_ne hpq.symm, hp, hq] at h ⊢⟩,
            fl.apply_symm_apply w⟩)
      have htot := Finset.card_union_of_disjoint hdisj
      have huniv : Finset.univ.filter (fun w : Fin d → Bool => w p = w q) ∪
          Finset.univ.filter (fun w : Fin d → Bool => w p ≠ w q) = Finset.univ := by
        ext w; simp [em]
      rw [huniv, Finset.card_univ, ← heq_c] at htot; omega
    have hcard_pair : (Finset.univ.filter (fun x : Bool × (Fin d → Bool) =>
        (!x.1 && (x.2 p == x.2 q)) = true)).card =
        (Finset.univ.filter (fun w : Fin d → Bool => w p = w q)).card :=
      Finset.card_bij (fun x _ => x.2)
        (fun x hx => by
          have h := (Finset.mem_filter.mp hx).2
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
        (fun x₁ hx₁ x₂ hx₂ h => by
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 h2
          exact Prod.ext (h1.1.trans h2.1.symm) h)
        (fun w hw => ⟨(false, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [(Finset.mem_filter.mp hw).2]⟩, rfl⟩)
    rw [hcard_pair, Fintype.card_prod, Fintype.card_bool]
    have htot : (Fintype.card (Fin d → Bool) : ℝ) =
        2 * ((Finset.univ.filter (fun w : Fin d → Bool => w p = w q)).card : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hcard_w; push_cast at this; linarith
    push_cast; rw [htot]
    have hpos : (0 : ℝ) < (Finset.univ.filter (fun w : Fin d → Bool => w p = w q)).card := by
      have hcw_pos : 0 < Fintype.card (Fin d → Bool) := Fintype.card_pos
      have : 0 < (Finset.univ.filter (fun w : Fin d → Bool => w p = w q)).card := by omega
      exact_mod_cast this
    field_simp [hpos.ne']; ring
  have h14_m : ((Finset.univ.filter (fun x : Bool × (Fin d → Bool) =>
      (x.1 && (x.2 p != x.2 q)) = true)).card : ℝ) /
      (Fintype.card (Bool × (Fin d → Bool)) : ℝ) = 1 / 4 := by
    let fl : (Bool × (Fin d → Bool)) ≃ (Bool × (Fin d → Bool)) :=
      { toFun := fun ⟨b, w⟩ => (!b, Function.update w p (!(w p)))
        invFun := fun ⟨b, w⟩ => (!b, Function.update w p (!(w p)))
        left_inv := fun ⟨b, w⟩ => by ext <;> simp
        right_inv := fun ⟨b, w⟩ => by ext <;> simp }
    have heq_c : (Finset.univ.filter (fun x : Bool × (Fin d → Bool) =>
        (x.1 && (x.2 p != x.2 q)) = true)).card =
        (Finset.univ.filter (fun x : Bool × (Fin d → Bool) =>
        (!x.1 && (x.2 p == x.2 q)) = true)).card :=
      Finset.card_bij (fun x _ => fl x)
        (fun ⟨b, w⟩ hx => by
          have h := (Finset.mem_filter.mp hx).2
          simp only [Bool.and_eq_true, bne_iff_ne] at h
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [fl, Equiv.coe_fn_mk, Bool.and_eq_true, Bool.not_eq_true', Bool.not_not,
            beq_iff_eq, Function.update_self, Function.update_of_ne hpq.symm]
          refine ⟨h.1, ?_⟩
          cases hp : w p <;> cases hq : w q <;> simp_all)
        (fun _ _ _ _ h => fl.injective h)
        (fun ⟨b, w⟩ hx => by
          have h := (Finset.mem_filter.mp hx).2
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
          refine ⟨fl (b, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fl.apply_symm_apply _⟩
          simp only [fl, Equiv.coe_fn_mk, Bool.and_eq_true, bne_iff_ne, Function.update_self,
            Function.update_of_ne hpq.symm, h.1, Bool.not_false, true_and, h.2]
          cases w q <;> decide)
    rw [heq_c, h14_p]
  let eZip : ((Fin m → Bool) × (Fin m → Fin d → Bool)) ≃ (Fin m → Bool × (Fin d → Bool)) :=
    { toFun := fun ⟨α, ω⟩ r => (α r, ω r)
      invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hgp_tail : (d35InitCodeMeas d m).real {z | (nGoodP z : ℝ) < (m : ℝ) / 16} ≤
      (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hc := hchernoff (fun b w => !b && (w p == w q)) (fun _ => trivial) h14_p
    rw [hmeas_real]
    have hnum : (Finset.univ.filter (fun z => (nGoodP z : ℝ) < (m : ℝ) / 16)).card =
        (Finset.univ.filter (fun f : Fin m → Bool × (Fin d → Bool) =>
          ((Finset.univ.filter (fun r => (!((f r).1) && ((f r).2 p == (f r).2 q)) = true)).card : ℝ) <
            (m : ℝ) / 16)).card :=
      Finset.card_bij (fun z _ => eZip z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hz).2
          simpa [nGoodP, eZip, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h⟩)
        (fun _ _ _ _ h => eZip.injective h)
        (fun f hf => ⟨eZip.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hf).2
          simpa [nGoodP, eZip, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using h⟩,
          eZip.apply_symm_apply f⟩)
    have hden : (Fintype.card ((Fin m → Bool) × (Fin m → Fin d → Bool)) : ℝ) =
        (Fintype.card (Bool × (Fin d → Bool)) : ℝ) ^ m := by
      have := Fintype.card_congr eZip
      rw [Fintype.card_pi] at this; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    rw [hnum, hden]; exact hc
  have hgm_tail : (d35InitCodeMeas d m).real {z | (nGoodM z : ℝ) < (m : ℝ) / 16} ≤
      (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hc := hchernoff (fun b w => b && (w p != w q)) (fun _ => trivial) h14_m
    rw [hmeas_real]
    have hnum : (Finset.univ.filter (fun z => (nGoodM z : ℝ) < (m : ℝ) / 16)).card =
        (Finset.univ.filter (fun f : Fin m → Bool × (Fin d → Bool) =>
          ((Finset.univ.filter (fun r => (((f r).1) && ((f r).2 p != (f r).2 q)) = true)).card : ℝ) <
            (m : ℝ) / 16)).card :=
      Finset.card_bij (fun z _ => eZip z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hz).2
          simpa [nGoodM, eZip, Bool.and_eq_true, bne_iff_ne] using h⟩)
        (fun _ _ _ _ h => eZip.injective h)
        (fun f hf => ⟨eZip.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hf).2
          simpa [nGoodM, eZip, Bool.and_eq_true, bne_iff_ne] using h⟩,
          eZip.apply_symm_apply f⟩)
    have hden : (Fintype.card ((Fin m → Bool) × (Fin m → Fin d → Bool)) : ℝ) =
        (Fintype.card (Bool × (Fin d → Bool)) : ℝ) ^ m := by
      have := Fintype.card_congr eZip
      rw [Fintype.card_pi] at this; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    rw [hnum, hden]; exact hc
  have hunion : (d35InitCodeMeas d m).real
      {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ) ∨
           (nGoodP z : ℝ) < (m : ℝ) / 16 ∨ (nGoodM z : ℝ) < (m : ℝ) / 16} ≤
      (d35InitCodeMeas d m).real {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ)} +
      (d35InitCodeMeas d m).real {z | (nGoodP z : ℝ) < (m : ℝ) / 16} +
      (d35InitCodeMeas d m).real {z | (nGoodM z : ℝ) < (m : ℝ) / 16} := by
    have hsub : {z : (Fin m → Bool) × (Fin m → Fin d → Bool) |
        (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ) ∨
        (nGoodP z : ℝ) < (m : ℝ) / 16 ∨ (nGoodM z : ℝ) < (m : ℝ) / 16} ⊆
        ({z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ)} ∪
         {z | (nGoodP z : ℝ) < (m : ℝ) / 16}) ∪
        {z | (nGoodM z : ℝ) < (m : ℝ) / 16} := by
      intro z hz
      rcases hz with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact (MeasureTheory.measureReal_mono hsub).trans
      ((MeasureTheory.measureReal_union_le _ _).trans
        (add_le_add_left (MeasureTheory.measureReal_union_le _ _) _))
  linarith [Real.rpow_nonneg hd_pos.le (-(3 / 4 : ℝ))]

/-- Concrete `L²`-bound on a single-neuron empirical operator error:
If `‖hatSigma - I‖_op ≤ ε`, then for ANY `r : Fin n → ℝ`,
`‖(1/n) ∑_l r_l x_l‖₂ ≤ √(1 + ε) * √((1/n) ∑_l r_l²)`. -/
lemma emp_vec_norm_le {d n : ℕ} (hn : 1 ≤ n) (S : Fin n → Fin d → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    (c : Fin n → ℝ) :
    vecNorm (fun j => (n : ℝ)⁻¹ * ∑ l : Fin n, c l * sgnB (S l j)) ≤
      Real.sqrt (1 + ε) * Real.sqrt ((n : ℝ)⁻¹ * ∑ l : Fin n, c l ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set g : Fin d → ℝ := fun j => (n : ℝ)⁻¹ * ∑ l : Fin n, c l * sgnB (S l j)
  have hgn : vecNormSq g ≤ (1 + ε) * ((n : ℝ)⁻¹ * ∑ l : Fin n, c l ^ 2) := by
    have hdot : vecNormSq g = (n : ℝ)⁻¹ * ∑ l : Fin n, c l * dotProduct g (xVec (S l)) := by
      calc vecNormSq g = ∑ j : Fin d, g j * ((n : ℝ)⁻¹ * ∑ l : Fin n, c l * sgnB (S l j)) := by
            unfold vecNormSq; exact Finset.sum_congr rfl fun j _ => by rw [sq]
        _ = ∑ j : Fin d, ∑ l : Fin n, (n : ℝ)⁻¹ * (c l * (g j * sgnB (S l j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, mul_comm (g j) (n : ℝ)⁻¹, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin n, ∑ j : Fin d, (n : ℝ)⁻¹ * (c l * (g j * sgnB (S l j))) := Finset.sum_comm
        _ = (n : ℝ)⁻¹ * ∑ l : Fin n, c l * dotProduct g (xVec (S l)) := by
            simp only [dotProduct, xVec, Finset.mul_sum]
    have hquad_g : (n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct g (xVec (S l)) ^ 2 ≤ (1 + ε) * vecNormSq g := by
      have heq : (n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct g (xVec (S l)) ^ 2 =
          dotProduct g ((TheoryLab.Support.empQuadMat (fun _ => 1) S).mulVec g) := by
        calc (n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct g (xVec (S l)) ^ 2
            = ∑ l : Fin n, ∑ i : Fin d, ∑ j : Fin d,
                (n : ℝ)⁻¹ * ((g i * sgnB (S l i)) * (g j * sgnB (S l j))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
              simp only [dotProduct, xVec, sq, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin n,
                (n : ℝ)⁻¹ * ((g i * sgnB (S l i)) * (g j * sgnB (S l j))) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = dotProduct g ((TheoryLab.Support.empQuadMat (fun _ => 1) S).mulVec g) := by
              simp only [dotProduct, Matrix.mulVec, TheoryLab.Support.empQuadMat, one_mul,
                Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun l _ => by ring
      rw [heq]
      have hdiff : dotProduct g ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec g) ≤
          ε * vecNormSq g := by
        have hcs := dotProduct_le_vecNorm_mul g ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec g)
        have h2 : vecNorm ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec g) ≤ ε * vecNorm g := by
          unfold vecNorm
          calc Real.sqrt _ ≤ Real.sqrt (ε ^ 2 * vecNormSq g) := Real.sqrt_le_sqrt (hSig g)
            _ = ε * Real.sqrt (vecNormSq g) := by
                rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
        calc _ ≤ vecNorm g * vecNorm _ := (abs_le.mp hcs).2
          _ ≤ vecNorm g * (ε * vecNorm g) := mul_le_mul_of_nonneg_left h2 (vecNorm_nonneg g)
          _ = ε * vecNorm g ^ 2 := by ring
          _ = ε * vecNormSq g := by rw [vecNorm_sq]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec] at hdiff
      have hgg : dotProduct g g = vecNormSq g := by simp [dotProduct, vecNormSq, sq]
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      c (fun l => dotProduct g (xVec (S l)))
    have hsq : vecNormSq g ^ 2 ≤ ((1 + ε) * ((n : ℝ)⁻¹ * ∑ l, c l ^ 2)) * vecNormSq g := by
      conv_lhs => rw [hdot]
      calc ((n : ℝ)⁻¹ * ∑ l, c l * dotProduct g (xVec (S l))) ^ 2
          = (n : ℝ)⁻¹ ^ 2 * (∑ l, c l * dotProduct g (xVec (S l))) ^ 2 := by ring
        _ ≤ (n : ℝ)⁻¹ ^ 2 * ((∑ l, c l ^ 2) * ∑ l, dotProduct g (xVec (S l)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((n : ℝ)⁻¹ * ∑ l, c l ^ 2) * ((n : ℝ)⁻¹ * ∑ l, dotProduct g (xVec (S l)) ^ 2) := by ring
        _ ≤ ((n : ℝ)⁻¹ * ∑ l, c l ^ 2) * ((1 + ε) * vecNormSq g) :=
            mul_le_mul_of_nonneg_left hquad_g (by positivity)
        _ = _ := by ring
    by_cases hg0 : vecNormSq g = 0
    · rw [hg0]; positivity
    have hg_pos : 0 < vecNormSq g := lt_of_le_of_ne (vecNormSq_nonneg g) (Ne.symm hg0)
    nlinarith
  unfold vecNorm
  calc Real.sqrt (vecNormSq g)
      ≤ Real.sqrt ((1 + ε) * ((n : ℝ)⁻¹ * ∑ l, c l ^ 2)) := Real.sqrt_le_sqrt hgn
    _ = Real.sqrt (1 + ε) * Real.sqrt ((n : ℝ)⁻¹ * ∑ l, c l ^ 2) :=
        Real.sqrt_mul (by linarith) _

/-- Deterministic empirical matrix perturbation: deleting sample `i` shifts operator norm by `≤ d/n`. -/
lemma empQuadMat_loo_diff_normSq_le {d n : ℕ} (hn : 1 ≤ n)
    (χ : (Fin d → Bool) → ℝ) (hχ : ∀ x, |χ x| = 1)
    (S : Fin n → Fin d → Bool) (i : Fin n) (u : Fin d → ℝ) :
    let loo : Matrix (Fin d) (Fin d) ℝ :=
      fun a b => (n : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i, χ (S l) * sgnB (S l a) * sgnB (S l b)
    vecNormSq ((TheoryLab.Support.empQuadMat χ S - loo).mulVec u) ≤
      ((d : ℝ) / (n : ℝ)) ^ 2 * vecNormSq u := by
  intro loo
  have hdiff : ∀ j : Fin d, ((TheoryLab.Support.empQuadMat χ S - loo).mulVec u) j =
      (n : ℝ)⁻¹ * χ (S i) * dotProduct u (xVec (S i)) * sgnB (S i j) := by
    intro j
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
      TheoryLab.Support.empQuadMat, loo, xVec]
    calc ∑ k : Fin d, ((n : ℝ)⁻¹ * ∑ l, χ (S l) * sgnB (S l j) * sgnB (S l k) -
            (n : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i, χ (S l) * sgnB (S l j) * sgnB (S l k)) * u k
        = ∑ k : Fin d, (n : ℝ)⁻¹ * (χ (S i) * sgnB (S i j) * sgnB (S i k) * u k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_sub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          ring
      _ = (n : ℝ)⁻¹ * χ (S i) * (∑ k : Fin d, u k * sgnB (S i k)) * sgnB (S i j) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
  unfold vecNormSq
  simp_rw [hdiff]
  have h1 : ∑ j : Fin d, ((n : ℝ)⁻¹ * χ (S i) * dotProduct u (xVec (S i)) * sgnB (S i j)) ^ 2 =
      ((n : ℝ)⁻¹ ^ 2 * dotProduct u (xVec (S i)) ^ 2) * (d : ℝ) := by
    have hχ2 : χ (S i) ^ 2 = 1 := by rw [← sq_abs, hχ, one_pow]
    calc ∑ j : Fin d, ((n : ℝ)⁻¹ * χ (S i) * dotProduct u (xVec (S i)) * sgnB (S i j)) ^ 2
        = ∑ j : Fin d, (n : ℝ)⁻¹ ^ 2 * dotProduct u (xVec (S i)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          calc _ = (n : ℝ)⁻¹ ^ 2 * χ (S i) ^ 2 * dotProduct u (xVec (S i)) ^ 2 * sgnB (S i j) ^ 2 := by ring
            _ = _ := by rw [hχ2, sgnB_sq]; ring
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h1]
  have hcs := dotProduct_le_vecNorm_mul u (xVec (S i))
  have hdp2 : dotProduct u (xVec (S i)) ^ 2 ≤ vecNormSq u * (d : ℝ) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq, vecNormSq_xVec] at h
    exact h
  have : ((n : ℝ)⁻¹ ^ 2 * dotProduct u (xVec (S i)) ^ 2) * (d : ℝ) ≤
      ((n : ℝ)⁻¹ ^ 2 * (vecNormSq u * (d : ℝ))) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdp2 (by positivity)) (by positivity)
  exact this.trans_eq (by unfold vecNormSq; rw [inv_pow, div_pow, div_eq_mul_inv]; ring)

/-- Symmetry (`IsHermitian`) of `empQuadMat χ S` over `ℝ`. -/
lemma d35_empQuadMat_isHermitian {d n : ℕ} (χ : (Fin d → Bool) → ℝ)
    (S : Fin n → Fin d → Bool) :
    (TheoryLab.Support.empQuadMat χ S).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, TheoryLab.Support.empQuadMat]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact leave-one-out eigenvector stability (no external Davis–Kahan needed):
if `M` and `Mloo` (dropping sample `i`) are symmetric, `‖M - E_{pq}‖_op ≤ ε`,
`‖Mloo - E_{pq}‖_op ≤ 2 ε` with `0 ≤ ε < 1/9`, `v` is an eigenvector of `M` aligned with `u_s`
within `3 ε`, `v_loo` is an eigenvector of `Mloo` aligned with `u_s` within `6 ε`, and
`|⟨v_loo, x_i⟩| ≤ 2`, then `‖v - v_loo‖₂ ≤ 6 √d / n`. -/
lemma d35_eig_loo_diff_le {d n : ℕ} (hn : 1 ≤ n) {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool) (i : Fin n)
    {M Mloo : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hMeq : M = TheoryLab.Support.empQuadMat (walsh {p, q}) S)
    (hMloo_eq : Mloo = fun a b => (n : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
      walsh {p, q} (S l) * sgnB (S l a) * sgnB (S l b))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 9)
    {ks : Fin d} {sg : ℝ} (hsg : sg = 1 ∨ sg = -1)
    (hlam_other : ∀ k : Fin d, k ≠ ks → |s * hM.eigenvalues k| ≤ ε ∨ |s * hM.eigenvalues k + 1| ≤ ε)
    (hv_dist : vecNorm (fun j => sg * hM.eigenvectorBasis ks j - sigVec p q s j) ≤ 3 * ε)
    {v_loo : Fin d → ℝ} {lam_loo : ℝ}
    (hv_loo_eig : Mloo.mulVec v_loo = fun j => lam_loo * v_loo j)
    (hv_loo_norm : vecNormSq v_loo = 1)
    (hlam_loo : |s * lam_loo - 1| ≤ 2 * ε)
    (hv_loo_dist : vecNorm (fun j => v_loo j - sigVec p q s j) ≤ 6 * ε)
    (hv_loo_ip : |dotProduct v_loo (xVec (S i))| ≤ 2) :
    vecNorm (fun j => sg * hM.eigenvectorBasis ks j - v_loo j) ≤
      6 * Real.sqrt (d : ℝ) / (n : ℝ) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let b := hM.eigenvectorBasis
  let vs : Fin d → ℝ := fun j => sg * b ks j
  have hbnorm : ∀ k : Fin d, vecNormSq (b k) = 1 := fun k => by
    have hsq : ‖b k‖ ^ 2 = 1 := by rw [b.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    exact (Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]).symm.trans hsq
  have hvs_norm : vecNormSq vs = 1 := by
    unfold vecNormSq vs; simp_rw [mul_pow, hsg2, one_mul]; exact hbnorm ks
  have hdiff_normSq : vecNormSq ((M - Mloo).mulVec v_loo) ≤ 4 * (d : ℝ) / (n : ℝ) ^ 2 := by
    have hdiff : ∀ j : Fin d, ((M - Mloo).mulVec v_loo) j =
        (n : ℝ)⁻¹ * walsh {p, q} (S i) * dotProduct v_loo (xVec (S i)) * sgnB (S i j) := by
      intro j
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct, hMeq, hMloo_eq,
        TheoryLab.Support.empQuadMat, xVec]
      calc ∑ k : Fin d, ((n : ℝ)⁻¹ * ∑ l, walsh {p, q} (S l) * sgnB (S l j) * sgnB (S l k) -
              (n : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
                walsh {p, q} (S l) * sgnB (S l j) * sgnB (S l k)) * v_loo k
          = ∑ k : Fin d, (n : ℝ)⁻¹ * (walsh {p, q} (S i) * sgnB (S i j) * sgnB (S i k) * v_loo k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_sub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            ring
        _ = (n : ℝ)⁻¹ * walsh {p, q} (S i) * (∑ k : Fin d, v_loo k * sgnB (S i k)) * sgnB (S i j) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
    unfold vecNormSq; simp_rw [hdiff]
    have hχ2 : walsh {p, q} (S i) ^ 2 = 1 := by
      rw [walsh, Finset.prod_pair hpq, mul_pow, sgnB_sq, sgnB_sq, one_mul]
    have hsum : ∑ j : Fin d,
        ((n : ℝ)⁻¹ * walsh {p, q} (S i) * dotProduct v_loo (xVec (S i)) * sgnB (S i j)) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * dotProduct v_loo (xVec (S i)) ^ 2 * (d : ℝ) := by
      calc _ = ∑ _j : Fin d, (n : ℝ)⁻¹ ^ 2 * dotProduct v_loo (xVec (S i)) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by
              calc _ = (n : ℝ)⁻¹ ^ 2 * walsh {p, q} (S i) ^ 2 *
                      dotProduct v_loo (xVec (S i)) ^ 2 * sgnB (S i j) ^ 2 := by ring
                _ = _ := by rw [hχ2, sgnB_sq]; ring
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum]
    have hip2 : dotProduct v_loo (xVec (S i)) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hv_loo_ip 2; rw [sq_abs] at this; linarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hip2 (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹ ^ 2)) (Nat.cast_nonneg d)
    linarith [show (n : ℝ)⁻¹ ^ 2 * 4 * (d : ℝ) = 4 * (d : ℝ) / (n : ℝ) ^ 2 by ring]
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v_loo
  let r_vec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((M - Mloo).mulVec v_loo)
  have hparseval_u : ∑ k : Fin d, dotProduct (b k) v_loo ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right u
    have hu : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_congr rfl fun j _ => by simp [u, Real.norm_eq_abs, sq_abs]).trans hv_loo_norm
    rw [hu] at h; rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]; congr 1
    simp [u, PiLp.inner_apply, dotProduct, mul_comm]
  have hparseval_r : ∑ k : Fin d, dotProduct (b k) ((M - Mloo).mulVec v_loo) ^ 2 =
      vecNormSq ((M - Mloo).mulVec v_loo) := by
    have h := b.sum_sq_norm_inner_right r_vec
    have hr : ‖r_vec‖ ^ 2 = vecNormSq ((M - Mloo).mulVec v_loo) := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by simp [r_vec, Real.norm_eq_abs, sq_abs]
    rw [hr] at h; rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]; congr 1
    simp [r_vec, PiLp.inner_apply, dotProduct, mul_comm]
  have hcoeff : ∀ k : Fin d, dotProduct (b k) ((M - Mloo).mulVec v_loo) =
      (hM.eigenvalues k - lam_loo) * dotProduct (b k) v_loo := by
    intro k
    have hsym : dotProduct (b k) (M.mulVec v_loo) = hM.eigenvalues k * dotProduct (b k) v_loo := by
      have h1 : dotProduct (b k) (M.mulVec v_loo) = dotProduct (M.mulVec (b k)) v_loo := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        have hma : M a c = M c a := by
          have := congrFun (congrFun hM a) c
          exact Eq.symm (by simpa [Matrix.conjTranspose_apply, star_trivial] using this)
        rw [hma]; ring
      rw [h1, hM.mulVec_eigenvectorBasis k]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Matrix.sub_mulVec, dotProduct_sub, hsym, hv_loo_eig]
    have : dotProduct (b k) (fun j => lam_loo * v_loo j) = lam_loo * dotProduct (b k) v_loo := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  have htail : ∑ k ∈ Finset.univ.erase ks, dotProduct (b k) v_loo ^ 2 ≤ 16 * (d : ℝ) / (n : ℝ) ^ 2 := by
    have hsum_le : (1 / 4 : ℝ) * ∑ k ∈ Finset.univ.erase ks, dotProduct (b k) v_loo ^ 2 ≤
        vecNormSq ((M - Mloo).mulVec v_loo) := by
      rw [← hparseval_r, Finset.mul_sum]
      calc ∑ k ∈ Finset.univ.erase ks, (1 / 4 : ℝ) * dotProduct (b k) v_loo ^ 2
          ≤ ∑ k ∈ Finset.univ.erase ks, dotProduct (b k) ((M - Mloo).mulVec v_loo) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [hcoeff k, mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hkne : k ≠ ks := (Finset.mem_erase.mp hk).1
            have hgap : (1 / 2 : ℝ) ≤ |hM.eigenvalues k - lam_loo| := by
              have hsg_eq : |hM.eigenvalues k - lam_loo| = |s * hM.eigenvalues k - s * lam_loo| := by
                rw [← mul_sub, abs_mul]; rcases hs with rfl | rfl <;> simp
              rw [hsg_eq]
              have hll := (abs_le.mp hlam_loo).1
              rcases hlam_other k hkne with h1 | h2
              · have := (abs_le.mp h1).2
                exact (by linarith : (1 / 2 : ℝ) ≤ s * lam_loo - s * hM.eigenvalues k).trans
                  (by rw [abs_sub_comm]; exact le_abs_self _)
              · have := (abs_le.mp h2).2
                exact (by linarith : (1 / 2 : ℝ) ≤ s * lam_loo - s * hM.eigenvalues k).trans
                  (by rw [abs_sub_comm]; exact le_abs_self _)
            have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hgap 2
            rw [sq_abs] at hsq; linarith
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h16 : 4 * (4 * (d : ℝ) / (n : ℝ) ^ 2) = 16 * (d : ℝ) / (n : ℝ) ^ 2 := by ring
    linarith [hdiff_normSq, h16]
  have hdp_pos : 0 ≤ dotProduct vs v_loo := by
    have hus : vecNormSq (sigVec p q s) = 1 := sigVec_normSq hpq hs2
    have hun : vecNorm (sigVec p q s) = 1 := by unfold vecNorm; rw [hus, Real.sqrt_one]
    have h1 : |dotProduct (fun j => vs j - sigVec p q s j) (sigVec p q s)| ≤ 3 * ε :=
      (dotProduct_le_vecNorm_mul _ _).trans (by rw [hun, mul_one]; exact hv_dist)
    have h2 : |dotProduct vs (fun j => v_loo j - sigVec p q s j)| ≤ 6 * ε :=
      (dotProduct_le_vecNorm_mul _ _).trans (by
        rw [show vecNorm vs = 1 by unfold vecNorm; rw [hvs_norm, Real.sqrt_one], one_mul]
        exact hv_loo_dist)
    have hexp : dotProduct vs v_loo =
        1 + dotProduct (fun j => vs j - sigVec p q s j) (sigVec p q s) +
            dotProduct vs (fun j => v_loo j - sigVec p q s j) := by
      unfold dotProduct vecNormSq at *; simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      have hss : ∑ j, sigVec p q s j * sigVec p q s j = 1 := by simpa [sq] using hus
      linarith
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  have hdp_sq : 1 - dotProduct vs v_loo ^ 2 ≤ 16 * (d : ℝ) / (n : ℝ) ^ 2 := by
    have h1 : dotProduct vs v_loo ^ 2 = dotProduct (b ks) v_loo ^ 2 := by
      have : dotProduct vs v_loo = sg * dotProduct (b ks) v_loo := by
        simp only [vs, dotProduct, mul_assoc, ← Finset.mul_sum]
      rw [this, mul_pow, hsg2, one_mul]
    rw [h1]
    have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin d => dotProduct (b k) v_loo ^ 2)
      (Finset.mem_univ ks)
    rw [hparseval_u] at hsplit; linarith [htail]
  have hdp_le1 : dotProduct vs v_loo ≤ 1 := by
    have h := (abs_le.mp (dotProduct_le_vecNorm_mul vs v_loo)).2
    unfold vecNorm at h; rwa [hvs_norm, hv_loo_norm, Real.sqrt_one, mul_one] at h
  have hdist_sq : vecNormSq (fun j => vs j - v_loo j) ≤ (6 * Real.sqrt (d : ℝ) / (n : ℝ)) ^ 2 := by
    have hexp : vecNormSq (fun j => vs j - v_loo j) =
        vecNormSq vs + vecNormSq v_loo - 2 * dotProduct vs v_loo := by
      unfold vecNormSq dotProduct; simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hvs_norm, hv_loo_norm]
    have h1 : 1 - dotProduct vs v_loo ≤ 1 - dotProduct vs v_loo ^ 2 := by nlinarith
    have hsq_rhs : (6 * Real.sqrt (d : ℝ) / (n : ℝ)) ^ 2 = 36 * (d : ℝ) / (n : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    rw [hsq_rhs]
    have hnn : 0 ≤ (d : ℝ) / (n : ℝ) ^ 2 := by positivity
    have ha : 16 * (d : ℝ) / (n : ℝ) ^ 2 = 16 * ((d : ℝ) / (n : ℝ) ^ 2) := by ring
    have hb : 36 * (d : ℝ) / (n : ℝ) ^ 2 = 36 * ((d : ℝ) / (n : ℝ) ^ 2) := by ring
    linarith
  unfold vecNorm
  calc Real.sqrt (vecNormSq (fun j => vs j - v_loo j))
      ≤ Real.sqrt ((6 * Real.sqrt (d : ℝ) / (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hdist_sq
    _ = 6 * Real.sqrt (d : ℝ) / (n : ℝ) := Real.sqrt_sq (by positivity)

/-! ### Part 8 (Stage 2): Full-Batch Reused-Sample Phase 1 Power-Iteration Tracking -/

/-- Exact single-step identity for Phase 1 weight GD:
`w_r(t+1) = (1/2) w_r(t) + s_r M̂ w_r(t) + (1/2 n) ∑_l s_r y_l R(w_r(t)ᵀ x_l) x_l
           - (1/2 n) ∑_l s_r f_t(x_l) σ'(w_r(t)ᵀ x_l) x_l`,
where `R(z) = σ'(z) - 2 z` and `s_r = d² a_r`. -/
private lemma gdPhase1Step_eigen_expand {d m n : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (s : Fin m → ℝ) (ha : ∀ r, a r = ((d : ℝ) ^ 2)⁻¹ * s r)
    (W : Fin m → Fin d → ℝ) (r : Fin m) (j : Fin d) :
    gdPhase1Step S p q a W r j =
      (1 / 2 : ℝ) * W r j + s r * ((TheoryLab.Support.empQuadMat (walsh {p, q}) S).mulVec (W r)) j +
      (1 / 2 : ℝ) * (n : ℝ)⁻¹ * ∑ l : Fin n,
        s r * (walsh {p, q} (S l) * (deriv gatedTanh (linPre (W r) (S l)) - 2 * linPre (W r) (S l)) -
          netEval a W (S l) * deriv gatedTanh (linPre (W r) (S l))) * sgnB (S l j) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  unfold gdPhase1Step empGradW
  rw [ha r]
  have hcoeff : ((1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ^ 2) * ((((d : ℝ) ^ 2)⁻¹ * s r) / ((m : ℝ) * (n : ℝ))) =
      (1 / 2 : ℝ) * (n : ℝ)⁻¹ * s r := by field_simp [hm_ne, hd_ne]
  rw [← mul_assoc, hcoeff]
  have hM : s r * ((TheoryLab.Support.empQuadMat (walsh {p, q}) S).mulVec (W r)) j =
      (1 / 2 : ℝ) * (n : ℝ)⁻¹ * ∑ l : Fin n,
        s r * (walsh {p, q} (S l) * (2 * linPre (W r) (S l))) * sgnB (S l j) := by
    simp only [Matrix.mulVec, dotProduct, TheoryLab.Support.empQuadMat, linPre, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hM, show (1 / 2 : ℝ) * (n : ℝ)⁻¹ * s r *
        ∑ l : Fin n, (netEval a W (S l) - walsh {p, q} (S l)) *
          deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j) =
      (1 / 2 : ℝ) * (n : ℝ)⁻¹ * ∑ l : Fin n,
        s r * (netEval a W (S l) - walsh {p, q} (S l)) *
          deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j) by
      rw [mul_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring]
  simp only [add_assoc]
  congr 1
  rw [sub_eq_add_neg, show -((1 / 2 : ℝ) * (n : ℝ)⁻¹ * ∑ l : Fin n,
      s r * (netEval a W (S l) - walsh {p, q} (S l)) *
        deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j)) =
    (1 / 2 : ℝ) * (n : ℝ)⁻¹ * ∑ l : Fin n,
      -(s r * (netEval a W (S l) - walsh {p, q} (S l)) *
        deriv gatedTanh (linPre (W r) (S l)) * sgnB (S l j)) by
      rw [Finset.sum_neg_distrib]; ring]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; congr 1; exact Finset.sum_congr rfl fun l _ => by ring

set_option maxHeartbeats 4000000 in
/-- Exact Phase 1 full-batch multi-neuron tracking theorem in the empirical eigenbasis of `M̂`:
with `a_r = d⁻² s_r`, `w_{r,j}^{(0)} = s_init(d) sgnB(ω_{r,j})`, `λ_w = 1/2`, `η_w = (1/2) m d²`,
and `T₁ = ⌈10 log d⌉₊`, for ALL `d ≥ exp(20000)` under the good event `(E_Sigma, E_M, E_eig_ip, E_init_ip)`:
1. Every neuron `r` satisfies `|⟨w_r(T₁), v_{s_r}⟩| ≤ 3 e^{1800} d^{-1/2}` and
   `‖w_r(T₁) - ⟨w_r(T₁), v_{s_r}⟩ v_{s_r}‖₂ ≤ 8000 e^{5400} d^{-3/2}`;
2. Every good neuron (`sgn(ω_{r,p} ω_{r,q}) = s_r`) satisfies
   `(1/2) e^{-1800} d^{-1/2} ≤ |⟨w_r(T₁), v_{s_r}⟩|`. -/
theorem d35_phase1_full_gd_tracking {d m n : ℕ}
    (hd_large : Real.exp 20000 ≤ (d : ℝ)) (hm : 1 ≤ m)
    (hn : (d : ℝ) * (Real.log (d : ℝ)) ^ 2 ≤ (n : ℝ))
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (z : (Fin m → Bool) × (Fin m → Fin d → Bool))
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    {kpos kneg : Fin d} {spos sneg : ℝ}
    (hkne : kpos ≠ kneg) (hspos : spos = 1 ∨ spos = -1) (hsneg : sneg = 1 ∨ sneg = -1)
    (hM_herm : (TheoryLab.Support.empQuadMat (walsh {p, q}) S).IsHermitian)
    (hlam_p : |hM_herm.eigenvalues kpos - 1| ≤ ε)
    (hlam_m : |hM_herm.eigenvalues kneg + 1| ≤ ε)
    (hlam_bulk : ∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hM_herm.eigenvalues k| ≤ ε)
    (hvp_ip : ∀ l : Fin n,
      |dotProduct (fun j => spos * hM_herm.eigenvectorBasis kpos j) (xVec (S l))| ≤ 2)
    (hvm_ip : ∀ l : Fin n,
      |dotProduct (fun j => sneg * hM_herm.eigenvectorBasis kneg j) (xVec (S l))| ≤ 2)
    (hinit_p : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)| ≤ 2 * d35InitWeightScale d)
    (hinit_m : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)| ≤ 2 * d35InitWeightScale d)
    (hinit_good_p : ∀ r : Fin m, z.1 r = false → z.2 r p = z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)|)
    (hinit_good_m : ∀ r : Fin m, z.1 r = true → z.2 r p ≠ z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)|) :
    let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
    let a₀ := (d35InitEmbed d m z).1
    let W₀ := (d35InitEmbed d m z).2
    let W₁ := phase1Traj S p q a₀ W₀ T₁
    let vp : Fin d → ℝ := fun j => spos * hM_herm.eigenvectorBasis kpos j
    let vm : Fin d → ℝ := fun j => sneg * hM_herm.eigenvectorBasis kneg j
    (∀ r : Fin m,
      let vs := if z.1 r = false then vp else vm
      let α := dotProduct (W₁ r) vs
      |α| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - α * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ))) ∧
    (∀ r : Fin m,
      (z.1 r = false ∧ z.2 r p = z.2 r q) ∨ (z.1 r = true ∧ z.2 r p ≠ z.2 r q) →
      let vs := if z.1 r = false then vp else vm
      (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |dotProduct (W₁ r) vs|) := by
  intro T₁ a₀ W₀ W₁ vp vm
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hd_large
  have hd_ge1 : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
    exact_mod_cast this
  have hlog_ge : (20000 : ℝ) ≤ Real.log (d : ℝ) := by
    calc (20000 : ℝ) = Real.log (Real.exp 20000) := (Real.log_exp _).symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (Real.exp_pos _) hd_large
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_le : ε ≤ 1 / 50 := by rw [hε_eq, div_le_iff₀ hlog_pos]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hn_ge1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
    have : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith
    exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (n : ℝ))
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_d_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hT₁_lo : 10 * Real.log (d : ℝ) ≤ (T₁ : ℝ) := Nat.le_ceil _
  have hT₁_hi : (T₁ : ℝ) ≤ 10 * Real.log (d : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  set s_init : ℝ := d35InitWeightScale d
  have hs_init_pos : 0 < s_init := by unfold s_init d35InitWeightScale; positivity
  let b := hM_herm.eigenvectorBasis
  let M := TheoryLab.Support.empQuadMat (walsh {p, q}) S
  set M_env : ℕ → ℝ := fun t => (3 / 2 + ε) ^ t * s_init
  have hM_env_pos : ∀ t, 0 < M_env t := fun t => by positivity
  have hpow_hi : (3 / 2 + ε) ^ T₁ ≤ Real.exp 1800 * (3 / 2 : ℝ) ^ T₁ := by
    have hfac : (3 / 2 + ε) ^ T₁ = (1 + (2 / 3 : ℝ) * ε) ^ T₁ * (3 / 2 : ℝ) ^ T₁ := by
      rw [← mul_pow]; congr 1; ring
    rw [hfac]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 + (2 / 3 : ℝ) * ε) ^ T₁
        ≤ (Real.exp ((2 / 3 : ℝ) * ε)) ^ T₁ :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((2 / 3 : ℝ) * ε)]) T₁
      _ = Real.exp ((T₁ : ℝ) * ((2 / 3 : ℝ) * ε)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1800 := Real.exp_le_exp.mpr (by
          rw [hε_eq]
          have : (T₁ : ℝ) * ((2 / 3 : ℝ) * (256 / Real.log (d : ℝ))) ≤
              (10 * Real.log (d : ℝ) + 1) * ((2 / 3 : ℝ) * (256 / Real.log (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hT₁_hi (by positivity)
          have heq : (10 * Real.log (d : ℝ) + 1) * ((2 / 3 : ℝ) * (256 / Real.log (d : ℝ))) =
              5120 / 3 + 512 / (3 * Real.log (d : ℝ)) := by field_simp [hlog_pos.ne']; ring
          rw [heq] at this
          have htiny : 512 / (3 * Real.log (d : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith)
  have hpow_lo : Real.exp (-1800) * (3 / 2 : ℝ) ^ T₁ ≤ (3 / 2 - ε) ^ T₁ := by
    have hfac : (3 / 2 - ε) ^ T₁ = (1 - (2 / 3 : ℝ) * ε) ^ T₁ * (3 / 2 : ℝ) ^ T₁ := by
      rw [← mul_pow]; congr 1; ring
    rw [hfac]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1m : Real.exp (-(7 / 10 : ℝ) * ε) ≤ 1 - (2 / 3 : ℝ) * ε := by
      have h := Real.exp_bound (show |-(7 / 10 : ℝ) * ε| ≤ 1 by rw [abs_le]; constructor <;> linarith)
        (n := 2) (by norm_num)
      have hb := (abs_le.mp h).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      rw [mul_pow, sq_abs] at hb
      have hε2 : ε ^ 2 ≤ ε / 50 := by nlinarith [hε_pos, hε_le]
      rw [show -(7 / 10 : ℝ) * ε = -(7 / 10 * ε) by ring]
      linarith [hb, hε2, hε_pos]
    calc Real.exp (-1800)
        ≤ Real.exp ((T₁ : ℝ) * (-(7 / 10 : ℝ) * ε)) := Real.exp_le_exp.mpr (by
          rw [hε_eq]
          have : (10 * Real.log (d : ℝ) + 1) * (-(7 / 10 : ℝ) * (256 / Real.log (d : ℝ))) ≤
              (T₁ : ℝ) * (-(7 / 10 : ℝ) * (256 / Real.log (d : ℝ))) :=
            mul_le_mul_of_nonpos_right hT₁_hi (by
              have h0 : 0 ≤ 256 / Real.log (d : ℝ) := by positivity
              linarith)
          have heq : (10 * Real.log (d : ℝ) + 1) * (-(7 / 10 : ℝ) * (256 / Real.log (d : ℝ))) =
              -1792 - 179.2 / Real.log (d : ℝ) := by field_simp [hlog_pos.ne']; ring
          rw [heq] at this
          have htiny : 179.2 / Real.log (d : ℝ) ≤ 1 := by
            rw [div_le_one hlog_pos]; linarith
          linarith)
      _ = (Real.exp (-(7 / 10 : ℝ) * ε)) ^ T₁ := Real.exp_nat_mul _ _
      _ ≤ (1 - (2 / 3 : ℝ) * ε) ^ T₁ := pow_le_pow_left₀ (Real.exp_pos _).le h1m T₁
  have hM_env_le : ∀ t ≤ T₁, M_env t ≤ Real.exp 1800 / Real.sqrt (d : ℝ) := fun t ht => by
    calc M_env t ≤ M_env T₁ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) ht) hs_init_pos.le
      _ ≤ (Real.exp 1800 * (3 / 2 : ℝ) ^ T₁) * s_init :=
          mul_le_mul_of_nonneg_right hpow_hi hs_init_pos.le
      _ = Real.exp 1800 / Real.sqrt (d : ℝ) := by
          unfold s_init d35InitWeightScale
          change Real.exp 1800 * (3 / 2 : ℝ) ^ T₁ * (((3 / 2 : ℝ) ^ T₁) * Real.sqrt (d : ℝ))⁻¹ = _
          field_simp [hsqrt_d_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 3 / 2) T₁).ne']
  have h32_ge_d4 : (d : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ T₁ := by
    have hlog32 : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      have h : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
        have hb := (abs_le.mp (Real.exp_bound (show |(2 / 5 : ℝ)| ≤ 1 by norm_num)
          (n := 4) (by norm_num))).2
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
      calc (2 / 5 : ℝ) = Real.log (Real.exp (2 / 5)) := (Real.log_exp _).symm
        _ ≤ Real.log (3 / 2) := Real.log_le_log (Real.exp_pos _) h
    calc (d : ℝ) ^ 4 = Real.exp (4 * Real.log (d : ℝ)) := by
          rw [show (4 : ℝ) * Real.log (d : ℝ) = (4 : ℕ) * Real.log (d : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hd_pos]
      _ ≤ Real.exp ((T₁ : ℝ) * Real.log (3 / 2)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (3 / 2 : ℝ) ^ T₁ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hd3_sinit2 : (d : ℝ) ^ 3 * s_init ^ 2 ≤ (d : ℝ)⁻¹ := by
    unfold s_init d35InitWeightScale
    rw [inv_pow, mul_pow, hsqrt_d_sq,
      show (d : ℝ) ^ 3 * (((3 / 2 : ℝ) ^ T₁) ^ 2 * (d : ℝ))⁻¹ =
        (d : ℝ) ^ 2 / ((3 / 2 : ℝ) ^ T₁) ^ 2 by field_simp [hd_pos.ne'],
      div_le_iff₀ (by positivity)]
    have h8 : (d : ℝ) ^ 8 ≤ ((3 / 2 : ℝ) ^ T₁) ^ 2 := by
      simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) h32_ge_d4 2
    have hd38 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 8 :=
      pow_le_pow_right₀ (by exact_mod_cast hd_ge1) (by norm_num)
    calc (d : ℝ) ^ 2 = (d : ℝ)⁻¹ * (d : ℝ) ^ 3 := by field_simp [hd_pos.ne']
      _ ≤ (d : ℝ)⁻¹ * ((3 / 2 : ℝ) ^ T₁) ^ 2 :=
          mul_le_mul_of_nonneg_left (hd38.trans h8) (by positivity)
  have hT₁_dinv : (T₁ : ℝ) * (d : ℝ)⁻¹ ≤ (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hlog8 : Real.log (d : ℝ) ≤ 8 * (d : ℝ) ^ (1 / 8 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (1 / 8 : ℝ))
      rw [Real.log_rpow hd_pos] at this; linarith
    have h88 : (88 : ℝ) ≤ (d : ℝ) ^ (1 / 8 : ℝ) := by
      have he : Real.exp 2500 ≤ (d : ℝ) ^ (1 / 8 : ℝ) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hd_large (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.exp_mul] at this; norm_num at this; exact this
      linarith [Real.add_one_le_exp (2500 : ℝ)]
    have hT₁_q : (T₁ : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 8 : ℝ) := by linarith
      calc (T₁ : ℝ) ≤ 88 * (d : ℝ) ^ (1 / 8 : ℝ) := by linarith
        _ ≤ (d : ℝ) ^ (1 / 8 : ℝ) * (d : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h88 (by positivity)
        _ = (d : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
    calc (T₁ : ℝ) * (d : ℝ)⁻¹ ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; exact mul_le_mul_of_nonneg_right hT₁_q (by positivity)
      _ = (d : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hd_pos]; norm_num
  have hbnorm : ∀ k : Fin d, vecNormSq (b k) = 1 := fun k => by
    have hsq : ‖b k‖ ^ 2 = 1 := by rw [b.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    exact (Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]).symm.trans hsq
  have hvp_norm : vecNormSq vp = 1 := by
    unfold vecNormSq vp
    have h2 : spos ^ 2 = 1 := by rcases hspos with rfl | rfl <;> norm_num
    simp_rw [mul_pow, h2, one_mul]; exact hbnorm kpos
  have hvm_norm : vecNormSq vm = 1 := by
    unfold vecNormSq vm
    have h2 : sneg ^ 2 = 1 := by rcases hsneg with rfl | rfl <;> norm_num
    simp_rw [mul_pow, h2, one_mul]; exact hbnorm kneg
  have hb_orth : ∀ k₁ k₂ : Fin d, k₁ ≠ k₂ → dotProduct (b k₁) (b k₂) = 0 := fun k₁ k₂ h => by
    have hi : inner ℝ (b k₁) (b k₂) = 0 := b.orthonormal.2 h
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hi
  let Qbulk : (Fin d → ℝ) → (Fin d → ℝ) := fun v j =>
    v j - dotProduct v vp * vp j - dotProduct v vm * vm j
  have hQbulk_eq_sum : ∀ v : Fin d → ℝ, ∀ j : Fin d,
      Qbulk v j = ∑ k ∈ (Finset.univ.erase kpos).erase kneg, dotProduct v (b k) * b k j := by
    intro v j
    let u_e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hrepr : v j = ∑ k : Fin d, dotProduct v (b k) * b k j := by
      have h := congrFun (congrArg WithLp.ofLp (b.sum_repr' u_e)) j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h
      calc v j = u_e.ofLp j := rfl
        _ = ∑ k : Fin d, inner ℝ (b k) u_e * b k j := h.symm
        _ = ∑ k : Fin d, dotProduct v (b k) * b k j :=
            Finset.sum_congr rfl fun k _ => by simp [u_e, PiLp.inner_apply, dotProduct, mul_comm]
    have hsp : dotProduct v vp * vp j = dotProduct v (b kpos) * b kpos j := by
      have h2 : spos ^ 2 = 1 := by rcases hspos with rfl | rfl <;> norm_num
      have hd : dotProduct v vp = spos * dotProduct v (b kpos) := by
        simp only [vp, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd]; simp only [vp]; calc _ = spos ^ 2 * (dotProduct v (b kpos) * b kpos j) := by ring
        _ = _ := by rw [h2, one_mul]
    have hsm : dotProduct v vm * vm j = dotProduct v (b kneg) * b kneg j := by
      have h2 : sneg ^ 2 = 1 := by rcases hsneg with rfl | rfl <;> norm_num
      have hd : dotProduct v vm = sneg * dotProduct v (b kneg) := by
        simp only [vm, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd]; simp only [vm]; calc _ = sneg ^ 2 * (dotProduct v (b kneg) * b kneg j) := by ring
        _ = _ := by rw [h2, one_mul]
    have hmem : kneg ∈ Finset.univ.erase kpos := Finset.mem_erase.mpr ⟨hkne.symm, Finset.mem_univ _⟩
    have hsplit : ∑ k : Fin d, dotProduct v (b k) * b k j =
        dotProduct v (b kpos) * b kpos j + dotProduct v (b kneg) * b kneg j +
        ∑ k ∈ (Finset.univ.erase kpos).erase kneg, dotProduct v (b k) * b k j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kpos),
        ← Finset.add_sum_erase (Finset.univ.erase kpos) _ hmem]; ring
    simp only [Qbulk, hsp, hsm, hrepr, hsplit]; ring
  have hQbulk_normSq : ∀ v : Fin d → ℝ,
      vecNormSq (Qbulk v) = ∑ k ∈ (Finset.univ.erase kpos).erase kneg, dotProduct v (b k) ^ 2 := by
    intro v; unfold vecNormSq; simp_rw [hQbulk_eq_sum]
    calc ∑ j : Fin d, (∑ k ∈ (Finset.univ.erase kpos).erase kneg, dotProduct v (b k) * b k j) ^ 2
        = ∑ j : Fin d, ∑ k₁ ∈ (Finset.univ.erase kpos).erase kneg,
            ∑ k₂ ∈ (Finset.univ.erase kpos).erase kneg,
              (dotProduct v (b k₁) * b k₁ j) * (dotProduct v (b k₂) * b k₂ j) := by
          exact Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = ∑ k₁ ∈ (Finset.univ.erase kpos).erase kneg,
            ∑ k₂ ∈ (Finset.univ.erase kpos).erase kneg,
              ∑ j : Fin d, (dotProduct v (b k₁) * b k₁ j) * (dotProduct v (b k₂) * b k₂ j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
      _ = ∑ k₁ ∈ (Finset.univ.erase kpos).erase kneg,
          ∑ k₂ ∈ (Finset.univ.erase kpos).erase kneg,
            dotProduct v (b k₁) * dotProduct v (b k₂) * dotProduct (b k₁) (b k₂) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          have hdp_eq : dotProduct (b k₁) (b k₂) = ∑ j : Fin d, b k₁ j * b k₂ j := rfl
          rw [hdp_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k ∈ (Finset.univ.erase kpos).erase kneg, dotProduct v (b k) ^ 2 := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          rw [Finset.sum_eq_single k₁]
          · have h1 : dotProduct (b k₁) (b k₁) = 1 := by simpa [vecNormSq, dotProduct, sq] using hbnorm k₁
            rw [h1]; ring
          · intro k₂ _ hne; rw [hb_orth k₁ k₂ hne.symm, mul_zero]
          · intro h; exact absurd hk₁ h
  have hQbulk_le : ∀ v : Fin d → ℝ, vecNorm (Qbulk v) ≤ vecNorm v := fun v => by
    apply Real.sqrt_le_sqrt; rw [hQbulk_normSq]
    let u_e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hp := b.sum_sq_norm_inner_right u_e
    have hu : ‖u_e‖ ^ 2 = vecNormSq v := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by simp [u_e, Real.norm_eq_abs, sq_abs]
    rw [hu] at hp; rw [← hp]
    calc _ ≤ ∑ k : Fin d, dotProduct v (b k) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = _ := Finset.sum_congr rfl fun k _ => by
          simp [u_e, PiLp.inner_apply, dotProduct, mul_comm]
  have hM_dp : ∀ (v : Fin d → ℝ) (k : Fin d),
      dotProduct (M.mulVec v) (b k) = hM_herm.eigenvalues k * dotProduct v (b k) := fun v k => by
    have hsym : dotProduct (M.mulVec v) (b k) = dotProduct v (M.mulVec (b k)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      have hma : M a c = M c a := by
        have := congrFun (congrFun hM_herm a) c
        exact Eq.symm (by simpa [Matrix.conjTranspose_apply, star_trivial] using this)
      rw [hma]; ring
    rw [hsym, hM_herm.mulVec_eigenvectorBasis k]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hQbulk_lin_le : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ v : Fin d → ℝ,
      vecNorm (Qbulk (fun j => (1 / 2 : ℝ) * v j + s * M.mulVec v j)) ≤
        (55 / 100 : ℝ) * vecNorm (Qbulk v) := by
    intro s hs v
    have hsq : vecNormSq (Qbulk (fun j => (1 / 2 : ℝ) * v j + s * M.mulVec v j)) ≤
        (55 / 100 : ℝ) ^ 2 * vecNormSq (Qbulk v) := by
      rw [hQbulk_normSq, hQbulk_normSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hne_m : k ≠ kneg := (Finset.mem_erase.mp hk).1
      have hne_p : k ≠ kpos := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hdp : dotProduct (fun j => (1 / 2 : ℝ) * v j + s * M.mulVec v j) (b k) =
          ((1 / 2 : ℝ) + s * hM_herm.eigenvalues k) * dotProduct v (b k) := by
        calc ∑ j : Fin d, ((1 / 2 : ℝ) * v j + s * M.mulVec v j) * b k j
            = (1 / 2 : ℝ) * dotProduct v (b k) + s * dotProduct (M.mulVec v) (b k) := by
              simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          _ = ((1 / 2 : ℝ) + s * hM_herm.eigenvalues k) * dotProduct v (b k) := by
              rw [hM_dp v k]; ring
      rw [hdp, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hlam := hlam_bulk k hne_p hne_m
      have habs : |(1 / 2 : ℝ) + s * hM_herm.eigenvalues k| ≤ 55 / 100 := by
        have h1 : |s * hM_herm.eigenvalues k| ≤ ε := by
          rw [abs_mul]; rcases hs with rfl | rfl <;> simpa using hlam
        calc |(1 / 2 : ℝ) + s * hM_herm.eigenvalues k|
            ≤ |(1 / 2 : ℝ)| + |s * hM_herm.eigenvalues k| := abs_add_le _ _
          _ = 1 / 2 + |s * hM_herm.eigenvalues k| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ 1 / 2 + ε := by linarith [h1]
          _ ≤ 55 / 100 := by linarith [hε_le]
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at h
    unfold vecNorm
    calc Real.sqrt _ ≤ Real.sqrt ((55 / 100 : ℝ) ^ 2 * vecNormSq (Qbulk v)) := Real.sqrt_le_sqrt hsq
      _ = (55 / 100 : ℝ) * Real.sqrt (vecNormSq (Qbulk v)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  let s_of : Fin m → ℝ := fun r => sgnB (z.1 r)
  let vs_of : Fin m → Fin d → ℝ := fun r => if z.1 r = false then vp else vm
  let vo_of : Fin m → Fin d → ℝ := fun r => if z.1 r = false then vm else vp
  let lam_s : Fin m → ℝ := fun r =>
    (1 / 2 : ℝ) + s_of r * (if z.1 r = false then hM_herm.eigenvalues kpos else hM_herm.eigenvalues kneg)
  let lam_o : Fin m → ℝ := fun r =>
    (1 / 2 : ℝ) + s_of r * (if z.1 r = false then hM_herm.eigenvalues kneg else hM_herm.eigenvalues kpos)
  have hlam_s_bd : ∀ r : Fin m, (3 / 2 : ℝ) - ε ≤ lam_s r ∧ lam_s r ≤ (3 / 2 : ℝ) + ε := fun r => by
    unfold lam_s s_of; cases hz : z.1 r
    · simp only [sgnB, Bool.false_eq_true, ite_false, ite_true, one_mul]
      have := abs_le.mp hlam_p; constructor <;> linarith
    · simp only [sgnB, ite_true, Bool.true_eq_false, ite_false, neg_one_mul]
      have := abs_le.mp hlam_m; constructor <;> linarith
  have hlam_o_bd : ∀ r : Fin m, |lam_o r| ≤ 55 / 100 := fun r => by
    unfold lam_o s_of; cases hz : z.1 r
    · simp only [sgnB, Bool.false_eq_true, ite_false, ite_true, one_mul]
      have := abs_le.mp hlam_m; rw [abs_le]; constructor <;> linarith
    · simp only [sgnB, ite_true, Bool.true_eq_false, ite_false, neg_one_mul]
      have := abs_le.mp hlam_p; rw [abs_le]; constructor <;> linarith
  have hlin_vs : ∀ r : Fin m, ∀ v : Fin d → ℝ,
      dotProduct (fun j => (1 / 2 : ℝ) * v j + s_of r * M.mulVec v j) (vs_of r) =
        lam_s r * dotProduct v (vs_of r) := fun r v => by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    cases hz : z.1 r
    · simp only [vs_of, lam_s, s_of, hz, Bool.false_eq_true, ite_false, ite_true, vp, sgnB, one_mul]
      have h1 : ∑ x, M.mulVec v x * (spos * b kpos x) = spos * dotProduct (M.mulVec v) (b kpos) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x, v x * (spos * b kpos x) = spos * dotProduct v (b kpos) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, hM_dp v kpos]; ring
    · simp only [vs_of, lam_s, s_of, hz, ite_true, Bool.true_eq_false, ite_false, vm, sgnB, neg_one_mul]
      have h1 : ∑ x, M.mulVec v x * (sneg * b kneg x) = sneg * dotProduct (M.mulVec v) (b kneg) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x, v x * (sneg * b kneg x) = sneg * dotProduct v (b kneg) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, hM_dp v kneg]; ring
  have hlin_vo : ∀ r : Fin m, ∀ v : Fin d → ℝ,
      dotProduct (fun j => (1 / 2 : ℝ) * v j + s_of r * M.mulVec v j) (vo_of r) =
        lam_o r * dotProduct v (vo_of r) := fun r v => by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    cases hz : z.1 r
    · simp only [vo_of, lam_o, s_of, hz, Bool.false_eq_true, ite_false, ite_true, vm, sgnB, one_mul]
      have h1 : ∑ x, M.mulVec v x * (sneg * b kneg x) = sneg * dotProduct (M.mulVec v) (b kneg) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x, v x * (sneg * b kneg x) = sneg * dotProduct v (b kneg) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, hM_dp v kneg]; ring
    · simp only [vo_of, lam_o, s_of, hz, ite_true, Bool.true_eq_false, ite_false, vp, sgnB, neg_one_mul]
      have h1 : ∑ x, M.mulVec v x * (spos * b kpos x) = spos * dotProduct (M.mulVec v) (b kpos) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x, v x * (spos * b kpos x) = spos * dotProduct v (b kpos) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, hM_dp v kpos]; ring
  have hind : ∀ t ≤ T₁, ∀ r : Fin m,
      let w := phase1Traj S p q a₀ W₀ t r
      |dotProduct w (vs_of r) - lam_s r ^ t * dotProduct (W₀ r) (vs_of r)| ≤
        1100 * (t : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t ∧
      |dotProduct w (vo_of r)| ≤
        (55 / 100 : ℝ) ^ t * (2 * s_init) + 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t ∧
      vecNorm (Qbulk w) ≤
        (55 / 100 : ℝ) ^ t * (Real.sqrt (d : ℝ) * s_init) + 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by
    intro t
    induction t with
    | zero =>
      intro _ r
      simp only [phase1Traj, pow_zero, one_mul, sub_self, abs_zero, Nat.cast_zero, mul_zero, zero_mul,
        le_refl, true_and]
      refine ⟨?_, ?_⟩
      · cases hz : z.1 r
        · simpa [vo_of, hz] using (hinit_m r).trans (by
            linarith [show 0 ≤ 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env 0 by positivity])
        · simpa [vo_of, hz] using (hinit_p r).trans (by
            linarith [show 0 ≤ 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env 0 by positivity])
      · have hw0 : vecNorm (W₀ r) = Real.sqrt (d : ℝ) * s_init := by
          unfold vecNorm vecNormSq W₀ d35InitEmbed
          have : ∑ j : Fin d, (s_init * sgnB (z.2 r j)) ^ 2 = (d : ℝ) * s_init ^ 2 := by
            simp_rw [mul_pow, sgnB_sq, mul_one, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          rw [show (∑ j : Fin d, (d35InitWeightScale d * sgnB (z.2 r j)) ^ 2) = (d : ℝ) * s_init ^ 2 from this,
            Real.sqrt_mul hd_pos.le, Real.sqrt_sq hs_init_pos.le]
        exact (hQbulk_le (W₀ r)).trans (by
          linarith [hw0, show 0 ≤ 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env 0 by positivity])
    | succ t ih =>
      intro ht1 r
      have ht : t ≤ T₁ := Nat.le_of_succ_le ht1
      have hMt : M_env t ≤ Real.exp 1800 / Real.sqrt (d : ℝ) := hM_env_le t ht
      have hMt_sq : M_env t ^ 2 ≤ Real.exp 3600 * (d : ℝ)⁻¹ := by
        have h := pow_le_pow_left₀ (hM_env_pos t).le hMt 2
        rw [div_pow, ← Real.exp_nat_mul, hsqrt_d_sq] at h
        norm_num at h
        simpa [div_eq_mul_inv] using h
      have hsd_large : Real.exp 10000 ≤ Real.sqrt (d : ℝ) := by
        rw [show Real.sqrt (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
        have := Real.rpow_le_rpow (Real.exp_pos _).le hd_large (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.exp_mul] at this; norm_num at this; exact this
      have hE_t_le : 1100 * (t : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ ≤ 1 / 2 := by
        have h1 : (t : ℝ) * (d : ℝ)⁻¹ ≤ (d : ℝ) ^ (-(3 / 4 : ℝ)) :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)).trans hT₁_dinv
        have h2 : 2200 * Real.exp 3600 ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
          have he : Real.exp 15000 ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
            have := Real.rpow_le_rpow (Real.exp_pos _).le hd_large (by norm_num : (0 : ℝ) ≤ 3 / 4)
            rw [← Real.exp_mul] at this; norm_num at this; exact this
          have h3 : (2200 : ℝ) * Real.exp 3600 ≤ Real.exp 15000 := by
            calc (2200 : ℝ) * Real.exp 3600 ≤ Real.exp 10000 * Real.exp 3600 :=
                  mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (10000 : ℝ)]) (Real.exp_pos _).le
              _ = Real.exp 13600 := by rw [← Real.exp_add]; norm_num
              _ ≤ Real.exp 15000 := Real.exp_le_exp.mpr (by norm_num)
          exact h3.trans he
        calc 1100 * (t : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹
            = 1100 * Real.exp 3600 * ((t : ℝ) * (d : ℝ)⁻¹) := by ring
          _ ≤ 1100 * Real.exp 3600 * (d : ℝ) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / 2 := by rw [mul_assoc, ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hpre_bd : ∀ (r' : Fin m) (l : Fin n),
          |linPre (phase1Traj S p q a₀ W₀ t r') (S l)| ≤
            7 * M_env t + 2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init := by
        intro r' l
        obtain ⟨hα', hβ', hρ'⟩ := ih ht r'
        set w' := phase1Traj S p q a₀ W₀ t r'
        have hdecomp : ∀ j, w' j = dotProduct w' (vs_of r') * vs_of r' j +
            dotProduct w' (vo_of r') * vo_of r' j + Qbulk w' j := fun j => by
          unfold Qbulk; cases hz : z.1 r' <;> simp [vs_of, vo_of, hz] <;> ring
        have hlin_eq : linPre w' (S l) =
            dotProduct w' (vs_of r') * dotProduct (vs_of r') (xVec (S l)) +
            dotProduct w' (vo_of r') * dotProduct (vo_of r') (xVec (S l)) +
            dotProduct (Qbulk w') (xVec (S l)) := by
          calc linPre w' (S l) = ∑ j : Fin d,
                (dotProduct w' (vs_of r') * vs_of r' j +
                 dotProduct w' (vo_of r') * vo_of r' j + Qbulk w' j) * xVec (S l) j := by
                rw [linPre_eq_dot]; exact Finset.sum_congr rfl fun j _ => by rw [hdecomp j]
            _ = _ := by
                simp only [add_mul, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
                congr 1
                · congr 1
                  · exact Finset.sum_congr rfl fun j _ => by ring
                  · exact Finset.sum_congr rfl fun j _ => by ring
        have hα_abs : |dotProduct w' (vs_of r')| ≤ (5 / 2 : ℝ) * M_env t := by
          have hi0 : |dotProduct (W₀ r') (vs_of r')| ≤ 2 * s_init := by
            cases hz : z.1 r'
            · simpa [vs_of, hz] using hinit_p r'
            · simpa [vs_of, hz] using hinit_m r'
          have hlam_pow : |lam_s r' ^ t| * |dotProduct (W₀ r') (vs_of r')| ≤ 2 * M_env t := by
            rw [abs_pow, abs_of_pos (by linarith [(hlam_s_bd r').1])]
            have hp := pow_le_pow_left₀ (by linarith [(hlam_s_bd r').1]) (hlam_s_bd r').2 t
            calc _ ≤ (3 / 2 + ε) ^ t * (2 * s_init) := mul_le_mul hp hi0 (abs_nonneg _) (by positivity)
              _ = 2 * M_env t := by ring
          have htri : |dotProduct w' (vs_of r')| ≤
              |dotProduct w' (vs_of r') - lam_s r' ^ t * dotProduct (W₀ r') (vs_of r')| +
              |lam_s r' ^ t| * |dotProduct (W₀ r') (vs_of r')| := by
            rw [← abs_mul]
            calc _ = |(dotProduct w' (vs_of r') - _) + _| := by congr 1; ring
              _ ≤ _ := abs_add_le _ _
          have hE_M := mul_le_mul_of_nonneg_right hE_t_le (hM_env_pos t).le
          linarith
        have hv_ip_s : |dotProduct (vs_of r') (xVec (S l))| ≤ 2 := by
          cases hz : z.1 r'
          · simp only [vs_of, hz, ite_true]; exact hvp_ip l
          · simp only [vs_of, hz, Bool.true_eq_false, ite_false]; exact hvm_ip l
        have hv_ip_o : |dotProduct (vo_of r') (xVec (S l))| ≤ 2 := by
          cases hz : z.1 r'
          · simp only [vo_of, hz, ite_true]; exact hvm_ip l
          · simp only [vo_of, hz, Bool.true_eq_false, ite_false]; exact hvp_ip l
        have hρ_ip : |dotProduct (Qbulk w') (xVec (S l))| ≤ vecNorm (Qbulk w') * Real.sqrt (d : ℝ) := by
          have := dotProduct_le_vecNorm_mul (Qbulk w') (xVec (S l))
          rwa [show vecNorm (xVec (S l)) = Real.sqrt (d : ℝ) by unfold vecNorm; rw [vecNormSq_xVec]] at this
        have hE_rem_sd : 9000 * Real.exp 3600 * (d : ℝ)⁻¹ * Real.sqrt (d : ℝ) ≤ 1 := by
          have h1 : (9000 : ℝ) * Real.exp 3600 ≤ Real.exp 10000 := by
            calc _ ≤ Real.exp 6400 * Real.exp 3600 := by
                  have h64 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6400) 3
                  norm_num [Finset.sum_range_succ, Nat.factorial] at h64
                  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
              _ = Real.exp 10000 := by rw [← Real.exp_add]; norm_num
          calc 9000 * Real.exp 3600 * (d : ℝ)⁻¹ * Real.sqrt (d : ℝ)
              = 9000 * Real.exp 3600 / Real.sqrt (d : ℝ) := by field_simp [hsqrt_d_pos.ne']; rw [hsqrt_d_sq]
            _ ≤ 1 := by rw [div_le_one hsqrt_d_pos]; linarith
        have hsd1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd_ge1)
        rw [hlin_eq]
        have htri : |dotProduct w' (vs_of r') * dotProduct (vs_of r') (xVec (S l)) +
              dotProduct w' (vo_of r') * dotProduct (vo_of r') (xVec (S l)) +
              dotProduct (Qbulk w') (xVec (S l))| ≤
            |dotProduct w' (vs_of r')| * 2 + |dotProduct w' (vo_of r')| * 2 +
            vecNorm (Qbulk w') * Real.sqrt (d : ℝ) := by
          have ht1 := (abs_add_le (dotProduct w' (vs_of r') * dotProduct (vs_of r') (xVec (S l)) +
              dotProduct w' (vo_of r') * dotProduct (vo_of r') (xVec (S l)))
              (dotProduct (Qbulk w') (xVec (S l)))).trans
            (add_le_add (abs_add_le (dotProduct w' (vs_of r') * dotProduct (vs_of r') (xVec (S l)))
              (dotProduct w' (vo_of r') * dotProduct (vo_of r') (xVec (S l)))) le_rfl)
          rw [abs_mul, abs_mul] at ht1
          have h1 := mul_le_mul_of_nonneg_left hv_ip_s (abs_nonneg (dotProduct w' (vs_of r')))
          have h2 := mul_le_mul_of_nonneg_left hv_ip_o (abs_nonneg (dotProduct w' (vo_of r')))
          linarith
        have hrem_bd : (2 + Real.sqrt (d : ℝ)) * (3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) ≤ M_env t := by
          have h3 : (2 + Real.sqrt (d : ℝ)) * (3000 * Real.exp 3600 * (d : ℝ)⁻¹) ≤ 1 := by
            calc _ ≤ (3 * Real.sqrt (d : ℝ)) * (3000 * Real.exp 3600 * (d : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 9000 * Real.exp 3600 * (d : ℝ)⁻¹ * Real.sqrt (d : ℝ) := by ring
              _ ≤ 1 := hE_rem_sd
          calc (2 + Real.sqrt (d : ℝ)) * (3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t)
              = ((2 + Real.sqrt (d : ℝ)) * (3000 * Real.exp 3600 * (d : ℝ)⁻¹)) * M_env t := by ring
            _ ≤ 1 * M_env t := mul_le_mul_of_nonneg_right h3 (hM_env_pos t).le
            _ = M_env t := one_mul _
        have hsd_sq : (55 / 100 : ℝ) ^ t * (Real.sqrt (d : ℝ) * s_init) * Real.sqrt (d : ℝ) =
            (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init := by
          calc _ = (55 / 100 : ℝ) ^ t * (Real.sqrt (d : ℝ) ^ 2) * s_init := by ring
            _ = _ := by rw [hsqrt_d_sq]; ring
        have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
        have hterm2 : (55 / 100 : ℝ) ^ t * (2 * s_init) * 2 ≤ (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init := by
          have h0 : (0 : ℝ) ≤ (55 / 100 : ℝ) ^ t * s_init := by positivity
          calc (55 / 100 : ℝ) ^ t * (2 * s_init) * 2 = 4 * ((55 / 100 : ℝ) ^ t * s_init) := by ring
            _ ≤ (d : ℝ) * ((55 / 100 : ℝ) ^ t * s_init) := mul_le_mul_of_nonneg_right hd_ge4 h0
            _ = (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init := by ring
        have hβ2 := mul_le_mul_of_nonneg_right hβ' (by norm_num : (0 : ℝ) ≤ 2)
        have hρd := mul_le_mul_of_nonneg_right hρ' (Real.sqrt_nonneg (d : ℝ))
        have hM0 := (hM_env_pos t).le
        linarith
      set w := phase1Traj S p q a₀ W₀ t r
      set c_rem : Fin n → ℝ := fun l =>
        (1 / 2 : ℝ) * (s_of r * (walsh {p, q} (S l) *
          (deriv gatedTanh (linPre w (S l)) - 2 * linPre w (S l)) -
          netEval a₀ (phase1Traj S p q a₀ W₀ t) (S l) * deriv gatedTanh (linPre w (S l))))
      set rem_vec : Fin d → ℝ := fun j => (n : ℝ)⁻¹ * ∑ l : Fin n, c_rem l * sgnB (S l j)
      have hc_tight : ∀ l : Fin n, |c_rem l| ≤ 1000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by
        intro l
        set z_abs := 7 * M_env t + 2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init
        have hzl : |linPre w (S l)| ≤ z_abs := hpre_bd r l
        have hz_small : z_abs ≤ 1 := by
          have h1 : 7 * M_env t ≤ 1 / 2 := by
            have hsd : 14 * Real.exp 1800 ≤ Real.sqrt (d : ℝ) := by
              have : (14 : ℝ) * Real.exp 1800 ≤ Real.exp 10000 := by
                calc (14 : ℝ) * Real.exp 1800 ≤ Real.exp 8200 * Real.exp 1800 :=
                      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (8200 : ℝ)]) (Real.exp_pos _).le
                  _ = Real.exp 10000 := by rw [← Real.exp_add]; norm_num
              exact this.trans hsd_large
            calc 7 * M_env t ≤ 7 * (Real.exp 1800 / Real.sqrt (d : ℝ)) :=
                  mul_le_mul_of_nonneg_left hMt (by norm_num)
              _ = 7 * Real.exp 1800 / Real.sqrt (d : ℝ) := by ring
              _ ≤ 1 / 2 := by rw [div_le_iff₀ hsqrt_d_pos]; linarith
          have h2 : 2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init ≤ 1 / 2 := by
            have hp1 : (55 / 100 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have hs_le : (d : ℝ) * s_init ≤ 1 / 4 := by
              unfold s_init d35InitWeightScale
              rw [mul_inv_le_iff₀ (by positivity)]
              have hsd : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd_ge1)
              have hd4 : (4 : ℝ) * (d : ℝ) ≤ (d : ℝ) ^ 4 := by
                have hd4' : (4 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
                calc (4 : ℝ) * (d : ℝ) ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hd4' hd_pos.le
                  _ = (d : ℝ) ^ 2 := by ring
                  _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
              calc (d : ℝ) ≤ (1 / 4 : ℝ) * (d : ℝ) ^ 4 := by linarith
                _ ≤ (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ T₁ := mul_le_mul_of_nonneg_left h32_ge_d4 (by norm_num)
                _ ≤ (1 / 4 : ℝ) * ((3 / 2 : ℝ) ^ T₁ * Real.sqrt (d : ℝ)) :=
                    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hsd) (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hp1 (by positivity : 0 ≤ 2 * (d : ℝ) * s_init)
            have hrew : 2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init = (55 / 100 : ℝ) ^ t * (2 * (d : ℝ) * s_init) := by ring
            rw [hrew]; linarith only [hmul, hs_le]
          dsimp only [z_abs]; linarith only [h1, h2]
        have hz_cube : z_abs ^ 3 ≤ 1380 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by
          have hcub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 2 * a ^ 3 + 64 * b ^ 3 := fun a b ha hb => by
            by_cases h : a ≤ 4 * b
            · have hdiff : 2 * a ^ 3 + 64 * b ^ 3 - (a + b) ^ 3 =
                  a ^ 3 + (4 * b - a) * (3 * a * b) + 3 * b ^ 2 * (21 * b - 5 * a) := by ring
              have h1 : 0 ≤ a ^ 3 := pow_nonneg ha 3
              have h2 : 0 ≤ (4 * b - a) * (3 * a * b) := mul_nonneg (by linarith) (by positivity)
              have h3 : 0 ≤ 3 * b ^ 2 * (21 * b - 5 * a) := mul_nonneg (by positivity) (by linarith)
              linarith
            · have h4 : 4 * b ≤ a := le_of_not_ge h
              have hq : 0 ≤ a ^ 2 - 3 * a * b - 3 * b ^ 2 := by
                nlinarith only [mul_le_mul_of_nonneg_right h4 hb, mul_le_mul_of_nonneg_right h4 ha, sq_nonneg b]
              nlinarith only [ha, mul_nonneg ha hq, pow_nonneg hb 3]
          have h1 := hcub (7 * M_env t) (2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init)
            (by positivity) (by positivity)
          have ht1 : (7 * M_env t) ^ 3 ≤ 343 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by
            calc (7 * M_env t) ^ 3 = 343 * M_env t ^ 2 * M_env t := by ring
              _ ≤ 343 * (Real.exp 3600 * (d : ℝ)⁻¹) * M_env t :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMt_sq (by norm_num)) (hM_env_pos t).le
              _ = 343 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by ring
          have ht2 : (2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init) ^ 3 ≤ 8 * (d : ℝ)⁻¹ * M_env t := by
            have hp3 : ((55 / 100 : ℝ) ^ t) ^ 3 ≤ (3 / 2 + ε) ^ t := by
              rw [← pow_mul, mul_comm t 3, pow_mul]
              exact pow_le_pow_left₀ (by positivity) (by norm_num; linarith) t
            calc (2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init) ^ 3
                = 8 * ((d : ℝ) ^ 3 * s_init ^ 2) * (((55 / 100 : ℝ) ^ t) ^ 3 * s_init) := by ring
              _ ≤ 8 * (d : ℝ)⁻¹ * ((3 / 2 + ε) ^ t * s_init) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hd3_sinit2 (by norm_num))
                    (mul_le_mul_of_nonneg_right hp3 hs_init_pos.le) (by positivity) (by positivity)
              _ = 8 * (d : ℝ)⁻¹ * M_env t := by ring
          have he1 : (1 : ℝ) ≤ Real.exp 3600 := Real.one_le_exp (by norm_num)
          have hdm : 0 ≤ (d : ℝ)⁻¹ * M_env t := by positivity
          have h32 : (8 : ℝ) * ((d : ℝ)⁻¹ * M_env t) ≤ 8 * Real.exp 3600 * ((d : ℝ)⁻¹ * M_env t) := by
            have h := mul_le_mul_of_nonneg_right he1 hdm
            linarith only [h]
          have h2t : 2 * (7 * M_env t) ^ 3 ≤ 686 * (Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) := by
            linarith only [ht1]
          have h64t : 64 * (2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init) ^ 3 ≤
              512 * (Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) := by
            linarith only [ht2, h32]
          have hnonneg : 0 ≤ Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by positivity
          calc z_abs ^ 3
              ≤ 2 * (7 * M_env t) ^ 3 + 64 * (2 * (d : ℝ) * (55 / 100 : ℝ) ^ t * s_init) ^ 3 := h1
            _ ≤ 686 * (Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) +
                512 * (Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) := add_le_add h2t h64t
            _ = 1198 * (Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) := by ring
            _ ≤ 1380 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by linarith only [hnonneg]
        have hR_bd : |deriv gatedTanh (linPre w (S l)) - 2 * linPre w (S l)| ≤
            (4 / 3 : ℝ) * z_abs ^ 3 :=
          (gatedTanh_deriv_lin_approx_bound _).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzl 3) (by norm_num))
        have hf_bd : |netEval a₀ (phase1Traj S p q a₀ W₀ t) (S l)| ≤ ((d : ℝ) ^ 2)⁻¹ * z_abs ^ 2 := by
          unfold netEval
          have hsum_le : |∑ r' : Fin m, a₀ r' * gatedTanh (linPre (phase1Traj S p q a₀ W₀ t r') (S l))| ≤
              (m : ℝ) * (((d : ℝ) ^ 2)⁻¹ * z_abs ^ 2) := by
            calc _ ≤ ∑ r' : Fin m, |a₀ r' * gatedTanh (linPre (phase1Traj S p q a₀ W₀ t r') (S l))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r' : Fin m, ((d : ℝ) ^ 2)⁻¹ * z_abs ^ 2 := Finset.sum_le_sum fun r' _ => by
                  rw [abs_mul]
                  have ha' : |a₀ r'| = ((d : ℝ) ^ 2)⁻¹ := by
                    unfold a₀ d35InitEmbed; rw [abs_mul, abs_of_pos (by positivity)]
                    have : |sgnB (z.1 r')| = 1 := by cases z.1 r' <;> norm_num [sgnB]
                    rw [this, mul_one]
                  rw [ha', abs_of_nonneg (gatedTanh_nonneg _)]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hq := (gatedTanh_quad_approx_bound (linPre (phase1Traj S p q a₀ W₀ t r') (S l))).1
                  have hl2 := pow_le_pow_left₀ (abs_nonneg _) (hpre_bd r' l) 2
                  rw [sq_abs] at hl2; linarith
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ)⁻¹)]
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          calc _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (((d : ℝ) ^ 2)⁻¹ * z_abs ^ 2)) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
        have hσ'_bd : |deriv gatedTanh (linPre w (S l))| ≤ 4 * z_abs := by
          have h1 := gatedTanh_deriv_lin_approx_bound (linPre w (S l))
          have hz1 : |linPre w (S l)| ≤ 1 := hzl.trans hz_small
          have htri : |deriv gatedTanh (linPre w (S l))| ≤ 2 * |linPre w (S l)| + (4 / 3 : ℝ) * |linPre w (S l)| ^ 3 := by
            calc _ = |(deriv gatedTanh (linPre w (S l)) - 2 * linPre w (S l)) + 2 * linPre w (S l)| := by congr 1; ring
              _ ≤ |deriv gatedTanh (linPre w (S l)) - 2 * linPre w (S l)| + |2 * linPre w (S l)| := abs_add_le _ _
              _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          have hsq1 : |linPre w (S l)| ^ 2 ≤ 1 := by
            have h : |linPre w (S l)| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz1 2
            rwa [one_pow] at h
          have hcub1 : |linPre w (S l)| ^ 3 ≤ |linPre w (S l)| := by
            calc |linPre w (S l)| ^ 3 = |linPre w (S l)| * |linPre w (S l)| ^ 2 := by ring
              _ ≤ |linPre w (S l)| * 1 := mul_le_mul_of_nonneg_left hsq1 (abs_nonneg _)
              _ = |linPre w (S l)| := mul_one _
          have hz_nn : 0 ≤ z_abs := by positivity
          linarith
        have hs1 : |s_of r| = 1 := by unfold s_of; cases z.1 r <;> norm_num [sgnB]
        have hw1 : |walsh {p, q} (S l)| = 1 := by
          rw [walsh, Finset.prod_pair hpq, abs_mul]
          have ha : ∀ b : Bool, |sgnB b| = 1 := fun b => by cases b <;> norm_num [sgnB]
          rw [ha, ha, mul_one]
        have hd2_le : 4 * ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 10 := by
          have : (40 : ℝ) ≤ (d : ℝ) ^ 2 := by
            have : (7 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
            nlinarith
          rw [show 4 * ((d : ℝ) ^ 2)⁻¹ = 4 / (d : ℝ) ^ 2 by ring, div_le_iff₀ (by positivity)]
          linarith
        simp only [c_rem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hs1, one_mul]
        have hsub := abs_sub (walsh {p, q} (S l) * (deriv gatedTanh (linPre w (S l)) - 2 * linPre w (S l)))
          (netEval a₀ (phase1Traj S p q a₀ W₀ t) (S l) * deriv gatedTanh (linPre w (S l)))
        rw [abs_mul, hw1, one_mul, abs_mul] at hsub
        have hfσ : |netEval a₀ (phase1Traj S p q a₀ W₀ t) (S l)| * |deriv gatedTanh (linPre w (S l))| ≤
            4 * ((d : ℝ) ^ 2)⁻¹ * z_abs ^ 3 := by
          calc _ ≤ (((d : ℝ) ^ 2)⁻¹ * z_abs ^ 2) * (4 * z_abs) :=
                mul_le_mul hf_bd hσ'_bd (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have hz3_nn : 0 ≤ z_abs ^ 3 := by positivity
        nlinarith
      have hrem_tight : vecNorm rem_vec ≤ 1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by
        have h1 := emp_vec_norm_le hn_ge1 S hε_pos.le hSig c_rem
        have hsqrt_c : Real.sqrt ((n : ℝ)⁻¹ * ∑ l : Fin n, c_rem l ^ 2) ≤
            1000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by
          set B := 1000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t
          have hsum_le : (n : ℝ)⁻¹ * ∑ l : Fin n, c_rem l ^ 2 ≤ B ^ 2 := by
            calc _ ≤ (n : ℝ)⁻¹ * ∑ _l : Fin n, B ^ 2 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => by
                    have h := pow_le_pow_left₀ (abs_nonneg _) (hc_tight l) 2; rwa [sq_abs] at h) (by positivity)
              _ = B ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
          calc _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hsum_le
            _ = B := Real.sqrt_sq (by positivity)
        have hs1e : Real.sqrt (1 + ε) ≤ 11 / 10 := by
          calc Real.sqrt (1 + ε) ≤ Real.sqrt ((11 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
            _ = 11 / 10 := Real.sqrt_sq (by norm_num)
        calc vecNorm rem_vec
            ≤ (11 / 10 : ℝ) * (1000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) :=
              h1.trans (mul_le_mul hs1e hsqrt_c (Real.sqrt_nonneg _) (by norm_num))
          _ = 1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t := by ring
      have hstep_vec : phase1Traj S p q a₀ W₀ (t + 1) r =
          fun j => ((1 / 2 : ℝ) * w j + s_of r * M.mulVec w j) + rem_vec j := by
        funext j
        change gdPhase1Step S p q a₀ (phase1Traj S p q a₀ W₀ t) r j = _
        rw [gdPhase1Step_eigen_expand hm hd_ge1 S p q a₀ s_of (fun _ => rfl) _ r j]
        simp only [rem_vec, c_rem, M, w, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      obtain ⟨hαt, hβt, hρt⟩ := ih ht r
      have hM_step : M_env (t + 1) = (3 / 2 + ε) * M_env t := by simp only [M_env, pow_succ]; ring
      have hM_ge : M_env t ≤ M_env (t + 1) := by rw [hM_step]; nlinarith [hM_env_pos t]
      have hvs_n : vecNorm (vs_of r) = 1 := by
        cases hz : z.1 r <;> unfold vecNorm <;> simp [vs_of, hz, hvp_norm, hvm_norm]
      have hvo_n : vecNorm (vo_of r) = 1 := by
        cases hz : z.1 r <;> unfold vecNorm <;> simp [vo_of, hz, hvp_norm, hvm_norm]
      refine ⟨?_, ?_, ?_⟩
      · have hdp_step : dotProduct (phase1Traj S p q a₀ W₀ (t + 1) r) (vs_of r) -
            lam_s r ^ (t + 1) * dotProduct (W₀ r) (vs_of r) =
            lam_s r * (dotProduct w (vs_of r) - lam_s r ^ t * dotProduct (W₀ r) (vs_of r)) +
            dotProduct rem_vec (vs_of r) := by
          rw [hstep_vec, show dotProduct (fun j => ((1 / 2 : ℝ) * w j + s_of r * M.mulVec w j) + rem_vec j) (vs_of r) =
            dotProduct (fun j => (1 / 2 : ℝ) * w j + s_of r * M.mulVec w j) (vs_of r) + dotProduct rem_vec (vs_of r) by
              simp [dotProduct, add_mul, Finset.sum_add_distrib], hlin_vs r w, pow_succ]; ring
        rw [hdp_step]
        have hlam_abs : |lam_s r| ≤ 3 / 2 + ε := by
          rw [abs_of_pos (by linarith [(hlam_s_bd r).1])]; exact (hlam_s_bd r).2
        have hr_dp : |dotProduct rem_vec (vs_of r)| ≤ 1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t :=
          (dotProduct_le_vecNorm_mul rem_vec (vs_of r)).trans (by rw [hvs_n, mul_one]; exact hrem_tight)
        calc |lam_s r * (dotProduct w (vs_of r) - lam_s r ^ t * dotProduct (W₀ r) (vs_of r)) + dotProduct rem_vec (vs_of r)|
            ≤ |lam_s r| * |dotProduct w (vs_of r) - lam_s r ^ t * dotProduct (W₀ r) (vs_of r)| + |dotProduct rem_vec (vs_of r)| := by
              simpa [abs_mul] using
                abs_add_le (lam_s r * (dotProduct w (vs_of r) - lam_s r ^ t * dotProduct (W₀ r) (vs_of r)))
                  (dotProduct rem_vec (vs_of r))
          _ ≤ (3 / 2 + ε) * (1100 * (t : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) +
              1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t :=
              add_le_add (mul_le_mul hlam_abs hαt (abs_nonneg _) (by positivity)) hr_dp
          _ ≤ 1100 * (t : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ * M_env (t + 1) +
              1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env (t + 1) := by
              rw [hM_step]; nlinarith [hM_env_pos t]
          _ = 1100 * ((t + 1 : ℕ) : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ * M_env (t + 1) := by
              push_cast; ring
      · have hdp_step : dotProduct (phase1Traj S p q a₀ W₀ (t + 1) r) (vo_of r) =
            lam_o r * dotProduct w (vo_of r) + dotProduct rem_vec (vo_of r) := by
          rw [hstep_vec, show dotProduct (fun j => ((1 / 2 : ℝ) * w j + s_of r * M.mulVec w j) + rem_vec j) (vo_of r) =
            dotProduct (fun j => (1 / 2 : ℝ) * w j + s_of r * M.mulVec w j) (vo_of r) + dotProduct rem_vec (vo_of r) by
              simp [dotProduct, add_mul, Finset.sum_add_distrib], hlin_vo r w]
        rw [hdp_step]
        have hr_dp : |dotProduct rem_vec (vo_of r)| ≤ 1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t :=
          (dotProduct_le_vecNorm_mul rem_vec (vo_of r)).trans (by rw [hvo_n, mul_one]; exact hrem_tight)
        calc |lam_o r * dotProduct w (vo_of r) + dotProduct rem_vec (vo_of r)|
            ≤ |lam_o r| * |dotProduct w (vo_of r)| + |dotProduct rem_vec (vo_of r)| := by
              simpa [abs_mul] using
                abs_add_le (lam_o r * dotProduct w (vo_of r)) (dotProduct rem_vec (vo_of r))
          _ ≤ (55 / 100 : ℝ) * ((55 / 100 : ℝ) ^ t * (2 * s_init) + 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) +
              1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t :=
              add_le_add (mul_le_mul (hlam_o_bd r) hβt (abs_nonneg _) (by norm_num)) hr_dp
          _ ≤ (55 / 100 : ℝ) ^ (t + 1) * (2 * s_init) + 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env (t + 1) := by
              rw [pow_succ]; nlinarith [show 0 ≤ Real.exp 3600 * (d : ℝ)⁻¹ * M_env t by positivity, hM_ge]
      · have hq_add : Qbulk (phase1Traj S p q a₀ W₀ (t + 1) r) =
            fun j => Qbulk (fun k => (1 / 2 : ℝ) * w k + s_of r * M.mulVec w k) j + Qbulk rem_vec j := by
          funext j; rw [hstep_vec]; unfold Qbulk
          simp only [dotProduct, add_mul, Finset.sum_add_distrib]; ring
        rw [hq_add]
        have hs_or : s_of r = 1 ∨ s_of r = -1 := by unfold s_of; cases z.1 r <;> simp [sgnB]
        calc vecNorm _
            ≤ vecNorm (Qbulk (fun k => (1 / 2 : ℝ) * w k + s_of r * M.mulVec w k)) +
              vecNorm (Qbulk rem_vec) := vecNorm_add_le _ _
          _ ≤ (55 / 100 : ℝ) * vecNorm (Qbulk w) + vecNorm rem_vec :=
              add_le_add (hQbulk_lin_le (s_of r) hs_or w) (hQbulk_le rem_vec)
          _ ≤ (55 / 100 : ℝ) * ((55 / 100 : ℝ) ^ t * (Real.sqrt (d : ℝ) * s_init) +
                3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t) +
              1100 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env t :=
              add_le_add (mul_le_mul_of_nonneg_left hρt (by norm_num)) hrem_tight
          _ ≤ (55 / 100 : ℝ) ^ (t + 1) * (Real.sqrt (d : ℝ) * s_init) +
              3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env (t + 1) := by
              rw [pow_succ]; nlinarith [show 0 ≤ Real.exp 3600 * (d : ℝ)⁻¹ * M_env t by positivity, hM_ge]
  have hMT₁ : M_env T₁ ≤ Real.exp 1800 / Real.sqrt (d : ℝ) := hM_env_le T₁ (le_refl _)
  have h55_tiny : (55 / 100 : ℝ) ^ T₁ * (Real.sqrt (d : ℝ) * s_init) ≤
      Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
    have hlog_ratio : (1 : ℝ) ≤ Real.log ((3 / 2 : ℝ) / (55 / 100 : ℝ)) := by
      have : Real.exp 1 ≤ (3 / 2 : ℝ) / (55 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) this
    have hratio : ((55 / 100 : ℝ) / (3 / 2 : ℝ)) ^ T₁ ≤ (d : ℝ) ^ (-10 : ℝ) := by
      rw [show ((55 / 100 : ℝ) / (3 / 2 : ℝ)) = ((3 / 2 : ℝ) / (55 / 100 : ℝ))⁻¹ by field_simp,
        inv_pow, Real.rpow_def_of_pos hd_pos,
        show (Real.exp (Real.log (d : ℝ) * -10)) = (Real.exp (10 * Real.log (d : ℝ)))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring]
      apply inv_anti₀ (Real.exp_pos _)
      calc Real.exp (10 * Real.log (d : ℝ))
          ≤ Real.exp ((T₁ : ℝ) * Real.log ((3 / 2 : ℝ) / (55 / 100 : ℝ))) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = ((3 / 2 : ℝ) / (55 / 100 : ℝ)) ^ T₁ := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc (55 / 100 : ℝ) ^ T₁ * (Real.sqrt (d : ℝ) * s_init)
        = ((55 / 100 : ℝ) / (3 / 2 : ℝ)) ^ T₁ := by
          unfold s_init d35InitWeightScale
          change (55 / 100 : ℝ) ^ T₁ * (Real.sqrt (d : ℝ) * ((3 / 2 : ℝ) ^ T₁ * Real.sqrt (d : ℝ))⁻¹) = _
          rw [mul_inv, show Real.sqrt (d : ℝ) * (((3 / 2 : ℝ) ^ T₁)⁻¹ * (Real.sqrt (d : ℝ))⁻¹) =
            ((3 / 2 : ℝ) ^ T₁)⁻¹ by
              rw [← mul_assoc, mul_comm (Real.sqrt (d : ℝ)), mul_assoc, mul_inv_cancel₀ hsqrt_d_pos.ne', mul_one],
            ← inv_pow, ← mul_pow, ← div_eq_mul_inv]
      _ ≤ (d : ℝ) ^ (-10 : ℝ) := hratio
      _ ≤ (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_ge1) (by norm_num)
      _ = 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
          rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hd_pos,
            Real.rpow_neg_one, Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
          field_simp [hd_pos.ne', hsqrt_d_pos.ne']
      _ ≤ Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) :=
          div_le_div_of_nonneg_right (Real.one_le_exp (by norm_num)) (by positivity)
  have hT_tight : 1100 * (T₁ : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * Real.exp (-3600) := by
    have h2 : 2200 * Real.exp 7200 ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
      have he : Real.exp 15000 ≤ (d : ℝ) ^ (3 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hd_large (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.exp_mul] at this; norm_num at this; exact this
      have h3 : (2200 : ℝ) * Real.exp 7200 ≤ Real.exp 15000 := by
        calc (2200 : ℝ) * Real.exp 7200 ≤ Real.exp 7800 * Real.exp 7200 :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (7800 : ℝ)]) (Real.exp_pos _).le
          _ = Real.exp 15000 := by rw [← Real.exp_add]; norm_num
      exact h3.trans he
    calc 1100 * (T₁ : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹
        = 1100 * Real.exp 3600 * ((T₁ : ℝ) * (d : ℝ)⁻¹) := by ring
      _ ≤ 1100 * Real.exp 3600 * (d : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hT₁_dinv (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-3600) * (2200 * Real.exp 7200 * (d : ℝ) ^ (-(3 / 4 : ℝ))) := by
          calc 1100 * Real.exp 3600 * (d : ℝ) ^ (-(3 / 4 : ℝ))
              = 1100 * (Real.exp (-3600) * Real.exp 7200) * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
                  rw [← Real.exp_add]; norm_num
            _ = _ := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-3600) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc 2200 * Real.exp 7200 * (d : ℝ) ^ (-(3 / 4 : ℝ))
              ≤ (d : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = 1 := by rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
      _ = _ := mul_one _
  constructor
  · intro r
    obtain ⟨hα, hβ, hρ⟩ := hind T₁ (le_refl _) r
    have hα_hi : |dotProduct (W₁ r) (vs_of r)| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) := by
      have hi0 : |dotProduct (W₀ r) (vs_of r)| ≤ 2 * s_init := by
        cases hz : z.1 r
        · simpa [vs_of, hz] using hinit_p r
        · simpa [vs_of, hz] using hinit_m r
      have hlp : |lam_s r ^ T₁ * dotProduct (W₀ r) (vs_of r)| ≤ 2 * M_env T₁ := by
        rw [abs_mul, abs_pow, abs_of_pos (by linarith [(hlam_s_bd r).1])]
        calc _ ≤ (3 / 2 + ε) ^ T₁ * (2 * s_init) :=
              mul_le_mul (pow_le_pow_left₀ (by linarith [(hlam_s_bd r).1]) (hlam_s_bd r).2 T₁)
                hi0 (abs_nonneg _) (by positivity)
          _ = 2 * M_env T₁ := by ring
      have htri : |dotProduct (W₁ r) (vs_of r)| ≤
          |dotProduct (W₁ r) (vs_of r) - lam_s r ^ T₁ * dotProduct (W₀ r) (vs_of r)| +
          |lam_s r ^ T₁ * dotProduct (W₀ r) (vs_of r)| := by
        calc _ = |(dotProduct (W₁ r) (vs_of r) - _) + _| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      have he1 : (1 / 2 : ℝ) * Real.exp (-3600) ≤ 1 := by
        have := Real.exp_le_one_iff.mpr (by norm_num : (-3600 : ℝ) ≤ 0); linarith
      calc |dotProduct (W₁ r) (vs_of r)|
          ≤ (1100 * (T₁ : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ + 2) * M_env T₁ := by linarith
        _ ≤ 3 * M_env T₁ := mul_le_mul_of_nonneg_right (by linarith) (hM_env_pos T₁).le
        _ ≤ 3 * (Real.exp 1800 / Real.sqrt (d : ℝ)) := mul_le_mul_of_nonneg_left hMT₁ (by norm_num)
        _ = _ := by ring
    have hrem_hi : vecNorm (fun j => W₁ r j - dotProduct (W₁ r) (vs_of r) * vs_of r j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
      have heq : (fun j => W₁ r j - dotProduct (W₁ r) (vs_of r) * vs_of r j) =
          fun j => dotProduct (W₁ r) (vo_of r) * vo_of r j + Qbulk (W₁ r) j := by
        funext j; unfold Qbulk; cases hz : z.1 r <;> simp [vs_of, vo_of, hz] <;> ring
      rw [heq]
      have hvo_n : vecNorm (vo_of r) = 1 := by
        cases hz : z.1 r <;> unfold vecNorm <;> simp [vo_of, hz, hvp_norm, hvm_norm]
      have h1 := vecNorm_add_le (fun j => dotProduct (W₁ r) (vo_of r) * vo_of r j) (Qbulk (W₁ r))
      rw [vecNorm_smul, hvo_n, mul_one] at h1
      have h2_le_sd : (2 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        have : (4 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
        calc (2 : ℝ) = Real.sqrt 4 := by norm_num
          _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt this
      have hb : 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * M_env T₁ ≤
          3000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
        calc _ ≤ 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * (Real.exp 1800 / Real.sqrt (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hMT₁ (by positivity)
          _ = 3000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
              rw [show 3000 * Real.exp 3600 * (d : ℝ)⁻¹ * (Real.exp 1800 / Real.sqrt (d : ℝ)) =
                3000 * (Real.exp 3600 * Real.exp 1800) / ((d : ℝ) * Real.sqrt (d : ℝ)) by
                  field_simp [hd_pos.ne', hsqrt_d_pos.ne'], ← Real.exp_add]; norm_num
      have ha : (55 / 100 : ℝ) ^ T₁ * (2 * s_init) ≤ Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
        calc _ ≤ (55 / 100 : ℝ) ^ T₁ * (Real.sqrt (d : ℝ) * s_init) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le_sd hs_init_pos.le) (by positivity)
          _ ≤ _ := h55_tiny
      have hpos_e : (0 : ℝ) ≤ Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by positivity
      have hrew3 : 3000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) =
          3000 * (Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by ring
      have hrew8 : 8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)) =
          8000 * (Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ))) := by ring
      linarith only [h1, hβ, hρ, ha, hb, h55_tiny, hpos_e, hrew3, hrew8]
    exact ⟨hα_hi, hrem_hi⟩
  · intro r hgood
    obtain ⟨hα, _, _⟩ := hind T₁ (le_refl _) r
    have hi0 : s_init ≤ |dotProduct (W₀ r) (vs_of r)| := by
      rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [vs_of, h1] using hinit_good_p r h1 h2
      · simpa [vs_of, h1] using hinit_good_m r h1 h2
    have hlo_main : Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |lam_s r ^ T₁ * dotProduct (W₀ r) (vs_of r)| := by
      rw [abs_mul, abs_pow, abs_of_pos (by linarith [(hlam_s_bd r).1])]
      calc Real.exp (-1800) / Real.sqrt (d : ℝ)
          = (Real.exp (-1800) * (3 / 2 : ℝ) ^ T₁) * s_init := by
              unfold s_init d35InitWeightScale
              change Real.exp (-1800) / Real.sqrt (d : ℝ) =
                Real.exp (-1800) * (3 / 2 : ℝ) ^ T₁ * ((3 / 2 : ℝ) ^ T₁ * Real.sqrt (d : ℝ))⁻¹
              field_simp [hsqrt_d_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 3 / 2) T₁).ne']
        _ ≤ (3 / 2 - ε) ^ T₁ * s_init := mul_le_mul_of_nonneg_right hpow_lo hs_init_pos.le
        _ ≤ lam_s r ^ T₁ * |dotProduct (W₀ r) (vs_of r)| :=
            mul_le_mul (pow_le_pow_left₀ (by linarith only [hε_le]) (hlam_s_bd r).1 T₁) hi0 hs_init_pos.le
              (pow_nonneg (by linarith only [hε_le, (hlam_s_bd r).1]) T₁)
    have herr_le : 1100 * (T₁ : ℝ) * Real.exp 3600 * (d : ℝ)⁻¹ * M_env T₁ ≤
        (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) := by
      calc _ ≤ ((1 / 2 : ℝ) * Real.exp (-3600)) * (Real.exp 1800 / Real.sqrt (d : ℝ)) :=
            mul_le_mul hT_tight hMT₁ (hM_env_pos T₁).le (by positivity)
        _ = (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) := by
            rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add]; norm_num; ring
    have htri : |lam_s r ^ T₁ * dotProduct (W₀ r) (vs_of r)| ≤
        |dotProduct (W₁ r) (vs_of r)| +
        |dotProduct (W₁ r) (vs_of r) - lam_s r ^ T₁ * dotProduct (W₀ r) (vs_of r)| := by
      calc _ = |dotProduct (W₁ r) (vs_of r) - (dotProduct (W₁ r) (vs_of r) - _)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    dsimp only [vs_of] at htri hlo_main hα
    calc (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ)
        = Real.exp (-1800) / Real.sqrt (d : ℝ) - (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) := by ring
      _ ≤ |lam_s r ^ T₁ * dotProduct (W₀ r) (if z.1 r = false then vp else vm)| -
          |dotProduct (W₁ r) (if z.1 r = false then vp else vm) -
            lam_s r ^ T₁ * dotProduct (W₀ r) (if z.1 r = false then vp else vm)| :=
          sub_le_sub hlo_main (hα.trans herr_le)
      _ ≤ |dotProduct (W₁ r) (if z.1 r = false then vp else vm)| := by linarith only [htri]

/-! ### Part 9 (Stage 2): Phase 2 Rank-2 Readout GD & Population Risk Bound -/

set_option maxHeartbeats 6000000 in
/-- Exact Phase 2 readout convergence & population XOR risk upper bound:
for fixed weights `W₁` aligned to `α_r v_{s_r}` with `|α_r| ≤ 3 e^{1800} d^{-1/2}`,
`‖w_r - α_r v_{s_r}‖₂ ≤ 8000 e^{5400} d^{-3/2}`, at least `m/16` good neurons of each sign
with `|α_r| ≥ (1/2) e^{-1800} d^{-1/2}`, sample covariance `‖Σ̂ - I‖_op ≤ ε`,
eigen-direction sample concentration `|(v_± - u_±)ᵀ x_l| ≤ 1`, and balanced labels
`|(1/n) ∑_l y_l| ≤ ε`, running `T₂` steps of `gdPhase2Step` (`η_a = e^{-7210} m d²`) yields
`bExp_x [(netEval a_{T₂} W₁ x - x_p x_q)²] ≤ 1 / log d` for all `d ≥ exp(exp(exp 10000))`. -/
theorem d35_phase2_readout_risk {d m n T₂ : ℕ}
    (hd_large : Real.exp (Real.exp (Real.exp 10000)) ≤ (d : ℝ))
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hT₂_lo : 2 * Real.log (d : ℝ) - 1 ≤ (T₂ : ℝ))
    (hT₂_hi : (T₂ : ℝ) ≤ 2 * Real.log (d : ℝ) + 1)
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (a₀ : Fin m → ℝ) (ha₀ : ∀ r, |a₀ r| = ((d : ℝ) ^ 2)⁻¹)
    (signR : Fin m → Bool)
    (W₁ : Fin m → Fin d → ℝ)
    (vp vm : Fin d → ℝ)
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hvp_dist : vecNorm (fun j => vp j - sigVec p q 1 j) ≤ 3 * ε)
    (hvm_dist : vecNorm (fun j => vm j - sigVec p q (-1) j) ≤ 3 * ε)
    (hvp_ip : ∀ l : Fin n, |dotProduct (fun j => vp j - sigVec p q 1 j) (xVec (S l))| ≤ 1)
    (hvm_ip : ∀ l : Fin n, |dotProduct (fun j => vm j - sigVec p q (-1) j) (xVec (S l))| ≤ 1)
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    (hy_bal : |(n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)| ≤ ε)
    (hW_upper : ∀ r : Fin m,
      let vs := if signR r = false then vp else vm
      |dotProduct (W₁ r) vs| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - dotProduct (W₁ r) vs * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)))
    (hgood_p : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = false ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vp|)).card : ℝ))
    (hgood_m : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = true ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vm|)).card : ℝ)) :
    bExp (fun x => (netEval (phase2Traj S p q W₁ a₀ T₂) W₁ x - walsh {p, q} x) ^ 2) ≤
      (Real.log (d : ℝ))⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hd_large
  have he10_ge : (20000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 10
    rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
  have hlog_ge_ee10k : Real.exp (Real.exp 10000) ≤ Real.log (d : ℝ) := by
    calc Real.exp (Real.exp 10000) = Real.log (Real.exp (Real.exp (Real.exp 10000))) := (Real.log_exp _).symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (Real.exp_pos _) hd_large
  have hlog_ge : Real.exp (Real.exp 10) ≤ Real.log (d : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 10000))).trans hlog_ge_ee10k
  have hlog_ge_e20k : Real.exp 20000 ≤ Real.log (d : ℝ) :=
    (Real.exp_le_exp.mpr he10_ge).trans hlog_ge
  have hlog_pos : 0 < Real.log (d : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlog_ge_e20k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_d_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_le_1 : ε ≤ 1 / 9 := by
    rw [hε_eq, div_le_iff₀ hlog_pos]; linarith [Real.add_one_le_exp (20000 : ℝ)]
  have hsd_large : Real.exp 20000 ≤ Real.sqrt (d : ℝ) := by
    have h1 : Real.exp 40000 ≤ (d : ℝ) := by
      have h2 := Real.exp_le_exp.mpr he10_ge
      have h40 : (40000 : ℝ) ≤ Real.exp (Real.exp 10) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20000) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith only [hsum, h2]
      have h10k : Real.exp (Real.exp 10) ≤ Real.exp (Real.exp 10000) :=
        Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 10000))
      exact (Real.exp_le_exp.mpr (h40.trans h10k)).trans hd_large
    rw [show Real.sqrt (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
    have := Real.rpow_le_rpow (Real.exp_pos _).le h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.exp_mul] at this; norm_num at this; exact this
  -- Rescaled feature map `Φ(x)_r = (d / √m) σ(w_rᵀ x)` and ideal rank-2 `Φs(x)`
  let s_val : Fin m → ℝ := fun r => if signR r = false then 1 else -1
  let vs_of : Fin m → Fin d → ℝ := fun r => if signR r = false then vp else vm
  let α_of : Fin m → ℝ := fun r => dotProduct (W₁ r) (vs_of r)
  let c_of : Fin m → ℝ := fun r => (d : ℝ) * (gatedTanh (Real.sqrt 2 * α_of r) / 2)
  let pp : Fin m → ℝ := fun r => (Real.sqrt (m : ℝ))⁻¹ * (if signR r = false then c_of r else 0)
  let pm : Fin m → ℝ := fun r => (Real.sqrt (m : ℝ))⁻¹ * (if signR r = true then c_of r else 0)
  let Φ : (Fin d → Bool) → Fin m → ℝ := fun x r => (d : ℝ) / Real.sqrt (m : ℝ) * gatedTanh (linPre (W₁ r) x)
  let Φs : (Fin d → Bool) → Fin m → ℝ := fun x r =>
    (d : ℝ) / Real.sqrt (m : ℝ) * gatedTanh (α_of r * dotProduct (sigVec p q (s_val r)) (xVec x))
  let E : (Fin d → Bool) → Fin m → ℝ := fun x r => Φ x r - Φs x r
  have hΦs_decomp : ∀ x : Fin d → Bool, ∀ r : Fin m,
      Φs x r = (1 + walsh {p, q} x) * pp r + (1 - walsh {p, q} x) * pm r := by
    intro x r
    have hdp : dotProduct (sigVec p q (s_val r)) (xVec x) =
        (Real.sqrt 2)⁻¹ * (sgnB (x p) + s_val r * sgnB (x q)) := by
      unfold dotProduct sigVec xVec
      have hsp : ∑ k : Fin d, ((Real.sqrt 2)⁻¹ *
          ((if k = p then (1 : ℝ) else 0) + s_val r * (if k = q then 1 else 0))) * sgnB (x k) =
          ∑ k ∈ ({p, q} : Finset (Fin d)), ((Real.sqrt 2)⁻¹ *
          ((if k = p then (1 : ℝ) else 0) + s_val r * (if k = q then 1 else 0))) * sgnB (x k) :=
        (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]).symm
      rw [hsp, Finset.sum_pair hpq]; simp [hpq, hpq.symm]; ring
    have h2inv : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      calc (2 : ℝ) * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
            rw [Real.mul_self_sqrt (by norm_num)]
        _ = Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
        _ = Real.sqrt 2 := by rw [mul_inv_cancel₀ hsqrt2_pos.ne', mul_one]
    have h0 : gatedTanh 0 = 0 := gatedTanh_at_zero.1
    have harg_p : α_of r * ((Real.sqrt 2)⁻¹ * 2) = Real.sqrt 2 * α_of r := by
      rw [mul_comm (Real.sqrt 2)⁻¹, h2inv]; ring
    have harg_m : α_of r * ((Real.sqrt 2)⁻¹ * -2) = -(Real.sqrt 2 * α_of r) := by
      rw [show (Real.sqrt 2)⁻¹ * -2 = -((2 : ℝ) * (Real.sqrt 2)⁻¹) by ring, h2inv]; ring
    simp only [Φs, hdp, walsh, Finset.prod_pair hpq, pp, pm, c_of, s_val]
    cases hz : signR r <;> cases hx1 : x p <;> cases hx2 : x q <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, sgnB] <;>
      norm_num [h0, harg_p, harg_m, gatedTanh_even] <;> ring
  have hpp_pm_orth : dotProduct pp pm = 0 := by
    unfold dotProduct pp pm; refine Finset.sum_eq_zero fun r _ => ?_
    cases signR r <;> simp
  have hc_hi : ∀ r : Fin m, 0 ≤ c_of r ∧ c_of r ≤ 18 * Real.exp 3600 := fun r => by
    constructor
    · exact mul_nonneg hd_pos.le (div_nonneg (gatedTanh_nonneg _) (by norm_num))
    · have hα := (hW_upper r).1
      have hsq : gatedTanh (Real.sqrt 2 * α_of r) ≤ 2 * α_of r ^ 2 := by
        have h := (gatedTanh_quad_approx_bound (Real.sqrt 2 * α_of r)).1
        rw [mul_pow, hsqrt2_sq] at h; linarith
      have hα2 : α_of r ^ 2 ≤ 9 * Real.exp 3600 / (d : ℝ) := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hα 2
        rw [sq_abs, div_pow, mul_pow, ← Real.exp_nat_mul, hsqrt_d_sq] at h
        norm_num at h; exact h
      calc c_of r ≤ (d : ℝ) * ((2 * α_of r ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num)) hd_pos.le
        _ = (d : ℝ) * α_of r ^ 2 := by ring
        _ ≤ (d : ℝ) * (9 * Real.exp 3600 / (d : ℝ)) := mul_le_mul_of_nonneg_left hα2 hd_pos.le
        _ = 9 * Real.exp 3600 := by field_simp [hd_pos.ne']
        _ ≤ 18 * Real.exp 3600 := by linarith [Real.exp_pos 3600]
  have hpp_norm_hi : vecNormSq pp ≤ 324 * Real.exp 7200 := by
    unfold vecNormSq pp
    calc ∑ r : Fin m, ((Real.sqrt (m : ℝ))⁻¹ * (if signR r = false then c_of r else 0)) ^ 2
        ≤ ∑ _r : Fin m, ((Real.sqrt (m : ℝ))⁻¹ * (18 * Real.exp 3600)) ^ 2 :=
          Finset.sum_le_sum fun r _ => by
            split_ifs
            · exact pow_le_pow_left₀ (by have := (hc_hi r).1; positivity)
                (mul_le_mul_of_nonneg_left (hc_hi r).2 (by positivity)) 2
            · simp [sq_nonneg]
      _ = 324 * Real.exp 7200 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow, inv_pow, Real.sq_sqrt hm_pos.le, mul_pow, ← Real.exp_nat_mul]
          field_simp [hm_pos.ne']; norm_num
  have hpm_norm_hi : vecNormSq pm ≤ 324 * Real.exp 7200 := by
    unfold vecNormSq pm
    calc ∑ r : Fin m, ((Real.sqrt (m : ℝ))⁻¹ * (if signR r = true then c_of r else 0)) ^ 2
        ≤ ∑ _r : Fin m, ((Real.sqrt (m : ℝ))⁻¹ * (18 * Real.exp 3600)) ^ 2 :=
          Finset.sum_le_sum fun r _ => by
            split_ifs
            · exact pow_le_pow_left₀ (by have := (hc_hi r).1; positivity)
                (mul_le_mul_of_nonneg_left (hc_hi r).2 (by positivity)) 2
            · simp [sq_nonneg]
      _ = 324 * Real.exp 7200 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow, inv_pow, Real.sq_sqrt hm_pos.le, mul_pow, ← Real.exp_nat_mul]
          field_simp [hm_pos.ne']; norm_num
  have hc_lo : ∀ r : Fin m, (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |α_of r| →
      (1 / 6 : ℝ) * Real.exp (-3600) ≤ c_of r := by
    intro r hlo
    have hz_le1 : |Real.sqrt 2 * α_of r| ≤ 1 := by
      have hα := (hW_upper r).1
      rw [abs_mul, abs_of_pos hsqrt2_pos]
      have h1 : (6 : ℝ) * Real.exp 1800 ≤ Real.exp 20000 := by
        calc (6 : ℝ) * Real.exp 1800 ≤ Real.exp 18200 * Real.exp 1800 :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (18200 : ℝ)]) (Real.exp_pos _).le
          _ = Real.exp 20000 := by rw [← Real.exp_add]; norm_num
      calc Real.sqrt 2 * |α_of r| ≤ 2 * (3 * Real.exp 1800 / Real.sqrt (d : ℝ)) :=
            mul_le_mul (by nlinarith) hα (abs_nonneg _) (by norm_num)
        _ = 6 * Real.exp 1800 / Real.sqrt (d : ℝ) := by ring
        _ ≤ 1 := by rw [div_le_iff₀ hsqrt_d_pos]; linarith
    have hgt_lo : (2 / 3 : ℝ) * (Real.sqrt 2 * α_of r) ^ 2 ≤ gatedTanh (Real.sqrt 2 * α_of r) := by
      have h := (gatedTanh_quad_approx_bound (Real.sqrt 2 * α_of r)).2
      have hsq : (Real.sqrt 2 * α_of r) ^ 2 ≤ 1 := by
        have h1 : |Real.sqrt 2 * α_of r| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz_le1 2
        rw [sq_abs, one_pow] at h1; exact h1
      nlinarith
    have hα2 : (1 / 4 : ℝ) * Real.exp (-3600) / (d : ℝ) ≤ α_of r ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hlo 2
      rw [sq_abs, div_pow, mul_pow, ← Real.exp_nat_mul, hsqrt_d_sq] at h
      linarith [show ((1 / 2 : ℝ) ^ 2 * Real.exp ((2 : ℕ) * (-1800 : ℝ))) = (1 / 4 : ℝ) * Real.exp (-3600) by norm_num]
    calc (1 / 6 : ℝ) * Real.exp (-3600)
        = (d : ℝ) * (((2 / 3 : ℝ) * (2 * ((1 / 4 : ℝ) * Real.exp (-3600) / (d : ℝ)))) / 2) := by
            field_simp [hd_pos.ne']; ring
      _ ≤ (d : ℝ) * (((2 / 3 : ℝ) * (2 * α_of r ^ 2)) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
      _ = (d : ℝ) * (((2 / 3 : ℝ) * (Real.sqrt 2 * α_of r) ^ 2) / 2) := by rw [mul_pow, hsqrt2_sq]
      _ ≤ c_of r := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgt_lo (by norm_num)) hd_pos.le
  have hpp_norm_lo : (1 / 576 : ℝ) * Real.exp (-7200) ≤ vecNormSq pp := by
    let G := Finset.univ.filter (fun r : Fin m =>
      signR r = false ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |dotProduct (W₁ r) vp|)
    calc (1 / 576 : ℝ) * Real.exp (-7200)
        = ((m : ℝ) / 16) * ((Real.sqrt (m : ℝ))⁻¹ * ((1 / 6 : ℝ) * Real.exp (-3600))) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hm_pos.le, mul_pow, ← Real.exp_nat_mul,
              show (2 : ℕ) * (-3600 : ℝ) = -7200 by norm_num]
            field_simp [hm_pos.ne']; ring
      _ ≤ (G.card : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * ((1 / 6 : ℝ) * Real.exp (-3600))) ^ 2 :=
          mul_le_mul_of_nonneg_right hgood_p (by positivity)
      _ = ∑ _r ∈ G, ((Real.sqrt (m : ℝ))⁻¹ * ((1 / 6 : ℝ) * Real.exp (-3600))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ G, pp r ^ 2 := Finset.sum_le_sum fun r hr => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
          simp only [pp, h1, ite_true]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hc_lo r (by simpa [α_of, vs_of, h1] using h2)) (by positivity)) 2
      _ ≤ vecNormSq pp := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hpm_norm_lo : (1 / 576 : ℝ) * Real.exp (-7200) ≤ vecNormSq pm := by
    let G := Finset.univ.filter (fun r : Fin m =>
      signR r = true ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |dotProduct (W₁ r) vm|)
    calc (1 / 576 : ℝ) * Real.exp (-7200)
        = ((m : ℝ) / 16) * ((Real.sqrt (m : ℝ))⁻¹ * ((1 / 6 : ℝ) * Real.exp (-3600))) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hm_pos.le, mul_pow, ← Real.exp_nat_mul,
              show (2 : ℕ) * (-3600 : ℝ) = -7200 by norm_num]
            field_simp [hm_pos.ne']; ring
      _ ≤ (G.card : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * ((1 / 6 : ℝ) * Real.exp (-3600))) ^ 2 :=
          mul_le_mul_of_nonneg_right hgood_m (by positivity)
      _ = ∑ _r ∈ G, ((Real.sqrt (m : ℝ))⁻¹ * ((1 / 6 : ℝ) * Real.exp (-3600))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ G, pm r ^ 2 := Finset.sum_le_sum fun r hr => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
          simp only [pm, h1, ite_true]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hc_lo r (by simpa [α_of, vs_of, h1] using h2)) (by positivity)) 2
      _ ≤ vecNormSq pm := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hpp_pos : 0 < vecNormSq pp := lt_of_lt_of_le (by positivity) hpp_norm_lo
  have hpm_pos : 0 < vecNormSq pm := lt_of_lt_of_le (by positivity) hpm_norm_lo
  let bStar : Fin m → ℝ := fun r => (2 * vecNormSq pp)⁻¹ * pp r - (2 * vecNormSq pm)⁻¹ * pm r
  have hbStar_fit : ∀ x : Fin d → Bool, dotProduct bStar (Φs x) = walsh {p, q} x := fun x => by
    have hΦ_vec : dotProduct bStar (Φs x) =
        (1 + walsh {p, q} x) * dotProduct bStar pp + (1 - walsh {p, q} x) * dotProduct bStar pm := by
      unfold dotProduct; conv_lhs => arg 2; ext r; rw [hΦs_decomp x r]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    have hbp : dotProduct bStar pp = 1 / 2 := by
      unfold bStar dotProduct; simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change (2 * vecNormSq pp)⁻¹ * dotProduct pp pp - (2 * vecNormSq pm)⁻¹ * dotProduct pm pp = 1 / 2
      rw [show dotProduct pp pp = vecNormSq pp by simp [dotProduct, vecNormSq, sq],
        dotProduct_comm pm pp, hpp_pm_orth]
      field_simp [hpp_pos.ne']; ring
    have hbm : dotProduct bStar pm = -(1 / 2 : ℝ) := by
      unfold bStar dotProduct; simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change (2 * vecNormSq pp)⁻¹ * dotProduct pp pm - (2 * vecNormSq pm)⁻¹ * dotProduct pm pm = -(1 / 2)
      rw [show dotProduct pm pm = vecNormSq pm by simp [dotProduct, vecNormSq, sq], hpp_pm_orth]
      field_simp [hpm_pos.ne']; ring
    rw [hΦ_vec, hbp, hbm]; ring
  have hbStar_norm : vecNorm bStar ≤ 500 * Real.exp 7200 := by
    have hsq : vecNormSq bStar = (4 * vecNormSq pp)⁻¹ + (4 * vecNormSq pm)⁻¹ := by
      have hexp : ∑ r, ((2 * vecNormSq pp)⁻¹ * pp r - (2 * vecNormSq pm)⁻¹ * pm r) ^ 2 =
          (2 * vecNormSq pp)⁻¹ ^ 2 * vecNormSq pp + (2 * vecNormSq pm)⁻¹ ^ 2 * vecNormSq pm -
          2 * (2 * vecNormSq pp)⁻¹ * (2 * vecNormSq pm)⁻¹ * dotProduct pp pm := by
        unfold vecNormSq dotProduct; simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      change ∑ r, ((2 * vecNormSq pp)⁻¹ * pp r - (2 * vecNormSq pm)⁻¹ * pm r) ^ 2 = _
      rw [hexp, hpp_pm_orth]; field_simp [hpp_pos.ne', hpm_pos.ne']; ring
    have h1 : (4 * vecNormSq pp)⁻¹ ≤ 144 * Real.exp 7200 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hpp_norm_lo (by positivity : (0 : ℝ) ≤ 4 * 144 * Real.exp 7200)
      have heq : 4 * 144 * Real.exp 7200 * ((1 / 576 : ℝ) * Real.exp (-7200)) = 1 := by
        calc _ = Real.exp 7200 * Real.exp (-7200) := by ring
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have h2 : (4 * vecNormSq pm)⁻¹ ≤ 144 * Real.exp 7200 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hpm_norm_lo (by positivity : (0 : ℝ) ≤ 4 * 144 * Real.exp 7200)
      have heq : 4 * 144 * Real.exp 7200 * ((1 / 576 : ℝ) * Real.exp (-7200)) = 1 := by
        calc _ = Real.exp 7200 * Real.exp (-7200) := by ring
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    unfold vecNorm
    calc Real.sqrt (vecNormSq bStar) ≤ Real.sqrt ((500 * Real.exp 7200) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have he1 : (1 : ℝ) ≤ Real.exp 7200 := Real.one_le_exp (by norm_num)
            have : Real.exp 7200 ≤ Real.exp 7200 ^ 2 := by nlinarith
            nlinarith)
      _ = 500 * Real.exp 7200 := Real.sqrt_sq (by positivity)
  have hgt_diff : ∀ z₀ δ : ℝ, |gatedTanh (z₀ + δ) - gatedTanh z₀| ≤ 2 * |z₀| * |δ| + 2 * δ ^ 2 := by
    intro z₀ δ
    have hσ'_bd : ∀ x : ℝ, |deriv gatedTanh x| ≤ 2 * |x| := fun x => by
      rw [(hasDerivAt_gatedTanh x).deriv]
      have hth : |Real.tanh x| ≤ |x| := by
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.tanh)
          (fun t _ => by
            rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
            exact ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').differentiableAt)
          (fun t _ => by
            have hd : HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := by
              rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
              refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').congr_deriv ?_
              have := Real.cosh_sq_sub_sinh_sq t; field_simp [(Real.cosh_pos t).ne']; linarith
            rw [hd.deriv, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos (Real.cosh_pos t) 2)),
              inv_le_one_iff₀]; right; nlinarith [Real.one_le_cosh t])
          convex_univ (Set.mem_univ 0) (Set.mem_univ x)
        simpa [Real.norm_eq_abs, Real.tanh_zero] using hmvt
      have hsc : (Real.cosh x ^ 2)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; nlinarith [Real.one_le_cosh x]
      calc |Real.tanh x + x * (Real.cosh x ^ 2)⁻¹|
          ≤ |Real.tanh x| + |x| * (Real.cosh x ^ 2)⁻¹ := by
            have h := abs_add_le (Real.tanh x) (x * (Real.cosh x ^ 2)⁻¹)
            rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (Real.cosh_pos x) 2))] at h
            exact h
        _ ≤ |x| + |x| * 1 := add_le_add hth (mul_le_mul_of_nonneg_left hsc (abs_nonneg _))
        _ = 2 * |x| := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 2 * (|z₀| + |δ|))
      (fun t _ => (hasDerivAt_gatedTanh t).differentiableAt)
      (s := Set.uIcc z₀ (z₀ + δ))
      (fun t ht => by
        rw [Real.norm_eq_abs]
        have hdist : |t - z₀| ≤ |δ| := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
            rcases le_or_gt 0 δ with hd0 | hd0
          · rw [abs_of_nonneg hd0]; constructor <;> linarith
          · rw [abs_of_neg hd0]; constructor <;> linarith
          · rw [abs_of_nonneg hd0]; constructor <;> linarith
          · rw [abs_of_neg hd0]; constructor <;> linarith
        have ht_le : |t| ≤ |z₀| + |δ| := by
          calc |t| = |(t - z₀) + z₀| := by congr 1; ring
            _ ≤ |t - z₀| + |z₀| := abs_add_le _ _
            _ ≤ |z₀| + |δ| := by linarith
        exact (hσ'_bd t).trans (by linarith))
      (convex_uIcc z₀ (z₀ + δ)) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    nlinarith [sq_abs δ]
  have hrem_tiny : 64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) ≤ ε ^ 2 := by
    have hK : 64 * 10 ^ 6 * Real.exp 10800 ≤ Real.exp 11000 := by
      calc _ ≤ Real.exp 200 * Real.exp 10800 := by
            have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 20
            rw [← Real.exp_nat_mul] at h2; norm_num at h2
            have h3 := Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 200)
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp 11000 := by rw [← Real.exp_add]; norm_num
    have hL : (Real.log (d : ℝ)) ^ 2 ≤ 16 * Real.sqrt (d : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hd_pos] at this
      have hsq := pow_le_pow_left₀ hlog_pos.le (by linarith : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ)) 2
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hd_pos.le] at hsq
      rw [Real.sqrt_eq_rpow]
      norm_num at hsq ⊢
      exact hsq
    have hsqd : 16 * Real.exp 11000 ≤ Real.sqrt (d : ℝ) := by
      have : (16 : ℝ) * Real.exp 11000 ≤ Real.exp 20000 := by
        calc _ ≤ Real.exp 9000 * Real.exp 11000 :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (9000 : ℝ)]) (Real.exp_pos _).le
          _ = Real.exp 20000 := by rw [← Real.exp_add]; norm_num
      exact this.trans hsd_large
    rw [hε_eq, div_pow, div_le_div_iff₀ hd_pos (by positivity)]
    calc 64 * 10 ^ 6 * Real.exp 10800 * (Real.log (d : ℝ)) ^ 2
        ≤ Real.exp 11000 * (16 * Real.sqrt (d : ℝ)) := mul_le_mul hK hL (by positivity) (by positivity)
      _ = (16 * Real.exp 11000) * Real.sqrt (d : ℝ) := by ring
      _ ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_right hsqd (by positivity)
      _ = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      _ ≤ 256 ^ 2 * (d : ℝ) := by linarith
  have hE_pt_bound : ∀ (r : Fin m) (x : Fin d → Bool),
      let α := α_of r
      let u_s := sigVec p q (s_val r)
      let dv : Fin d → ℝ := fun j => vs_of r j - u_s j
      let w_rem : Fin d → ℝ := fun j => W₁ r j - α * vs_of r j
      E x r ^ 2 ≤ ((d : ℝ) ^ 2 / (m : ℝ)) *
        (32 * α ^ 2 * (α ^ 2 * dotProduct dv (xVec x) ^ 2 + dotProduct w_rem (xVec x) ^ 2) +
         64 * (α ^ 4 * dotProduct dv (xVec x) ^ 4 + dotProduct w_rem (xVec x) ^ 4)) := by
    intro r x α u_s dv w_rem
    have hlin : linPre (W₁ r) x = α * dotProduct u_s (xVec x) +
        (α * dotProduct dv (xVec x) + dotProduct w_rem (xVec x)) := by
      simp only [linPre_eq_dot, dotProduct, dv, w_rem]
      rw [show (∑ j, W₁ r j * xVec x j) = ∑ j, (α * u_s j + (α * (vs_of r j - u_s j) + (W₁ r j - α * vs_of r j))) * xVec x j from
        Finset.sum_congr rfl fun _ _ => by ring]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    set δ := α * dotProduct dv (xVec x) + dotProduct w_rem (xVec x)
    have hgt := hgt_diff (α * dotProduct u_s (xVec x)) δ
    have hz02 : (α * dotProduct u_s (xVec x)) ^ 2 ≤ 2 * α ^ 2 := by
      have h := sigVec_dot_xVec_abs_le hpq (show s_val r = 1 ∨ s_val r = -1 by
        dsimp only [s_val]; cases signR r <;> simp) x
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2; rw [sq_abs, hsqrt2_sq] at hsq
      rw [mul_pow]; have := mul_le_mul_of_nonneg_left hsq (sq_nonneg α); linarith
    have hδ2 : δ ^ 2 ≤ 2 * (α ^ 2 * dotProduct dv (xVec x) ^ 2 + dotProduct w_rem (xVec x) ^ 2) := by
      nlinarith [sq_nonneg (α * dotProduct dv (xVec x) - dotProduct w_rem (xVec x))]
    have hδ4 : δ ^ 4 ≤ 8 * (α ^ 4 * dotProduct dv (xVec x) ^ 4 + dotProduct w_rem (xVec x) ^ 4) := by
      have h := pow_le_pow_left₀ (sq_nonneg _) hδ2 2
      nlinarith [sq_nonneg (α ^ 2 * dotProduct dv (xVec x) ^ 2 - dotProduct w_rem (xVec x) ^ 2)]
    have hE_eq : E x r ^ 2 = ((d : ℝ) ^ 2 / (m : ℝ)) *
        (gatedTanh (linPre (W₁ r) x) - gatedTanh (α * dotProduct u_s (xVec x))) ^ 2 := by
      simp only [E, Φ, Φs]; rw [← mul_sub, mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
    rw [hE_eq, hlin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hgt 2; rw [sq_abs] at h1
    have h2 : (2 * |α * dotProduct u_s (xVec x)| * |δ| + 2 * δ ^ 2) ^ 2 ≤
        8 * (α * dotProduct u_s (xVec x)) ^ 2 * δ ^ 2 + 8 * δ ^ 4 := by
      nlinarith [sq_nonneg (|α * dotProduct u_s (xVec x)| * |δ| - δ ^ 2),
        sq_abs (α * dotProduct u_s (xVec x)), sq_abs δ]
    have ha1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ 16 * α ^ 2)
    have ha2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz02 (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg δ)
    linarith
  have hα2_d : ∀ r : Fin m, (d : ℝ) * α_of r ^ 2 ≤ 9 * Real.exp 3600 := fun r => by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hW_upper r).1 2
    rw [sq_abs, div_pow, mul_pow, ← Real.exp_nat_mul, hsqrt_d_sq] at h
    have := mul_le_mul_of_nonneg_left h hd_pos.le
    have hrew : (d : ℝ) * (9 * Real.exp 3600 / (d : ℝ)) = 9 * Real.exp 3600 := by field_simp [hd_pos.ne']
    linarith
  have hrem_pt : ∀ (r : Fin m) (x : Fin d → Bool),
      dotProduct (fun j => W₁ r j - α_of r * vs_of r j) (xVec x) ^ 2 ≤
        64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) ^ 2 := fun r x => by
    have hcs := dotProduct_le_vecNorm_mul (fun j => W₁ r j - α_of r * vs_of r j) (xVec x)
    have h1 : |dotProduct (fun j => W₁ r j - α_of r * vs_of r j) (xVec x)| ≤
        8000 * Real.exp 5400 / (d : ℝ) := by
      calc _ ≤ vecNorm _ * Real.sqrt (d : ℝ) := by
            rwa [show vecNorm (xVec x) = Real.sqrt (d : ℝ) by unfold vecNorm; rw [vecNormSq_xVec]] at hcs
        _ ≤ (8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ))) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right (hW_upper r).2 (Real.sqrt_nonneg _)
        _ = 8000 * Real.exp 5400 / (d : ℝ) := by field_simp [hsqrt_d_pos.ne', hd_pos.ne']
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, div_pow, mul_pow, ← Real.exp_nat_mul] at hsq
    norm_num at hsq ⊢; exact hsq
  -- Empirical error: `(1/n) ∑_l ‖E(S l)‖₂² ≤ 80000 exp(7200) ε²`
  have hE_emp_sq : (n : ℝ)⁻¹ * ∑ l : Fin n, vecNormSq (E (S l)) ≤ 80000 * Real.exp 7200 * ε ^ 2 := by
    rw [show ∑ l : Fin n, vecNormSq (E (S l)) = ∑ r : Fin m, ∑ l : Fin n, E (S l) r ^ 2 from Finset.sum_comm,
      Finset.mul_sum]
    have hper_r : ∀ r : Fin m, (n : ℝ)⁻¹ * ∑ l : Fin n, E (S l) r ^ 2 ≤
        80000 * Real.exp 7200 * ε ^ 2 / (m : ℝ) := fun r => by
      set dv : Fin d → ℝ := fun j => vs_of r j - sigVec p q (s_val r) j
      set w_rem : Fin d → ℝ := fun j => W₁ r j - α_of r * vs_of r j
      have hdv_norm : vecNorm dv ≤ 3 * ε := by
        cases hz : signR r <;> simp [dv, vs_of, s_val, hz, hvp_dist, hvm_dist]
      have hdv_ip : ∀ l : Fin n, |dotProduct dv (xVec (S l))| ≤ 1 := fun l => by
        cases hz : signR r <;> simp [dv, vs_of, s_val, hz, hvp_ip l, hvm_ip l]
      have hdv_sq_emp : (n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct dv (xVec (S l)) ^ 2 ≤ 10 * ε ^ 2 := by
        have heq : (n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct dv (xVec (S l)) ^ 2 =
            dotProduct dv ((TheoryLab.Support.empQuadMat (fun _ => 1) S).mulVec dv) := by
          simp only [dotProduct, Matrix.mulVec, TheoryLab.Support.empQuadMat, xVec, one_mul, Finset.mul_sum]
          calc ∑ l : Fin n, (n : ℝ)⁻¹ * (∑ j, dv j * sgnB (S l j)) ^ 2
              = ∑ l : Fin n, (n : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
                  (dv i * sgnB (S l i)) * (dv j * sgnB (S l j)) := by
                refine Finset.sum_congr rfl fun l _ => ?_; congr 1; rw [sq, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
            _ = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin n,
                  (n : ℝ)⁻¹ * ((dv i * sgnB (S l i)) * (dv j * sgnB (S l j))) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ => by ring
        rw [heq]
        have hcs := dotProduct_le_vecNorm_mul dv ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec dv)
        have hop : vecNorm ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec dv) ≤ ε * vecNorm dv := by
          unfold vecNorm; calc Real.sqrt _ ≤ Real.sqrt (ε ^ 2 * vecNormSq dv) := Real.sqrt_le_sqrt (hSig dv)
            _ = ε * Real.sqrt (vecNormSq dv) := by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
        have hcs' : dotProduct dv ((TheoryLab.Support.empQuadMat (fun _ => 1) S).mulVec dv) - vecNormSq dv ≤
            vecNorm dv * vecNorm ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec dv) := by
          have hdd : dotProduct dv dv = vecNormSq dv := by simp [dotProduct, vecNormSq, sq]
          have h := (abs_le.mp hcs).2
          rw [show dv ⬝ᵥ (TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec dv =
              dv ⬝ᵥ (TheoryLab.Support.empQuadMat (fun _ => 1) S).mulVec dv - vecNormSq dv by
            rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hdd]] at h
          exact h
        have hdiff : dotProduct dv ((TheoryLab.Support.empQuadMat (fun _ => 1) S).mulVec dv) - vecNormSq dv ≤
            ε * vecNormSq dv := by
          calc _ ≤ vecNorm dv * vecNorm ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec dv) := hcs'
            _ ≤ vecNorm dv * (ε * vecNorm dv) := mul_le_mul_of_nonneg_left hop (vecNorm_nonneg dv)
            _ = ε * vecNormSq dv := by rw [← vecNorm_sq dv]; ring
        have hdvn2 : vecNormSq dv ≤ 9 * ε ^ 2 := by
          have h := pow_le_pow_left₀ (vecNorm_nonneg dv) hdv_norm 2
          rw [vecNorm_sq] at h; linarith only [h]
        have hsum_bd : (1 + ε) * vecNormSq dv ≤ (10 / 9 : ℝ) * (9 * ε ^ 2) :=
          mul_le_mul (by linarith only [hε_le_1]) hdvn2 (vecNormSq_nonneg dv) (by norm_num)
        linarith only [hdiff, hsum_bd]
      have hdv4_emp : (n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct dv (xVec (S l)) ^ 4 ≤ 10 * ε ^ 2 := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)).trans hdv_sq_emp
        have h1 : dotProduct dv (xVec (S l)) ^ 2 ≤ 1 := by
          have h := pow_le_pow_left₀ (abs_nonneg _) (hdv_ip l) 2
          rw [sq_abs, one_pow] at h; exact h
        calc dotProduct dv (xVec (S l)) ^ 4
            = dotProduct dv (xVec (S l)) ^ 2 * dotProduct dv (xVec (S l)) ^ 2 := by ring
          _ ≤ 1 * dotProduct dv (xVec (S l)) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = dotProduct dv (xVec (S l)) ^ 2 := one_mul _
      have hrem2_emp : (d : ℝ) * ((n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct w_rem (xVec (S l)) ^ 2) ≤ ε ^ 2 := by
        calc _ ≤ (d : ℝ) * (64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
              calc _ ≤ (n : ℝ)⁻¹ * ∑ _l : Fin n, (64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hrem_pt r (S l)) (by positivity)
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
          _ = 64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) := by field_simp [hd_pos.ne']
          _ ≤ ε ^ 2 := hrem_tiny
      have hrem4_emp : (d : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct w_rem (xVec (S l)) ^ 4) ≤ ε ^ 2 := by
        have hpt4 : ∀ l : Fin n, (d : ℝ) ^ 2 * dotProduct w_rem (xVec (S l)) ^ 4 ≤ ε ^ 2 := fun l => by
          have h1 : (d : ℝ) * dotProduct w_rem (xVec (S l)) ^ 2 ≤ ε ^ 2 := by
            have h := mul_le_mul_of_nonneg_left (hrem_pt r (S l)) hd_pos.le
            have hrew : (d : ℝ) * (64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) ^ 2) =
                64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) := by field_simp [hd_pos.ne']
            linarith [hrem_tiny]
          have hε1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_le_1]
          calc (d : ℝ) ^ 2 * dotProduct w_rem (xVec (S l)) ^ 4
              = ((d : ℝ) * dotProduct w_rem (xVec (S l)) ^ 2) ^ 2 := by ring
            _ ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = ε ^ 2 * ε ^ 2 := by ring
            _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg ε)
            _ = ε ^ 2 := mul_one _
        calc _ = (n : ℝ)⁻¹ * ∑ l : Fin n, (d : ℝ) ^ 2 * dotProduct w_rem (xVec (S l)) ^ 4 := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (n : ℝ)⁻¹ * ∑ _l : Fin n, ε ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hpt4 l) (by positivity)
          _ = ε ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      calc (n : ℝ)⁻¹ * ∑ l : Fin n, E (S l) r ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ l : Fin n, ((d : ℝ) ^ 2 / (m : ℝ)) *
              (32 * α_of r ^ 2 * (α_of r ^ 2 * dotProduct dv (xVec (S l)) ^ 2 + dotProduct w_rem (xVec (S l)) ^ 2) +
               64 * (α_of r ^ 4 * dotProduct dv (xVec (S l)) ^ 4 + dotProduct w_rem (xVec (S l)) ^ 4)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hE_pt_bound r (S l)) (by positivity)
        _ = (m : ℝ)⁻¹ * (
              32 * ((d : ℝ) * α_of r ^ 2) ^ 2 * ((n : ℝ)⁻¹ * ∑ l, dotProduct dv (xVec (S l)) ^ 2) +
              32 * ((d : ℝ) * α_of r ^ 2) * ((d : ℝ) * ((n : ℝ)⁻¹ * ∑ l, dotProduct w_rem (xVec (S l)) ^ 2)) +
              64 * ((d : ℝ) * α_of r ^ 2) ^ 2 * ((n : ℝ)⁻¹ * ∑ l, dotProduct dv (xVec (S l)) ^ 4) +
              64 * ((d : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ l, dotProduct w_rem (xVec (S l)) ^ 4))) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp [hm_pos.ne', hn_pos.ne']; ring
        _ ≤ (m : ℝ)⁻¹ * (80000 * Real.exp 7200 * ε ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdα4 : ((d : ℝ) * α_of r ^ 2) ^ 2 ≤ 81 * Real.exp 7200 := by
              have h := pow_le_pow_left₀ (by positivity) (hα2_d r) 2
              calc ((d : ℝ) * α_of r ^ 2) ^ 2 ≤ (9 * Real.exp 3600) ^ 2 := h
                _ = 81 * Real.exp 7200 := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
            have he1 : Real.exp 3600 ≤ Real.exp 7200 := Real.exp_le_exp.mpr (by norm_num)
            have he2 : (1 : ℝ) ≤ Real.exp 7200 := Real.one_le_exp (by norm_num)
            have hA := mul_le_mul hdα4 hdv_sq_emp (by positivity) (by positivity)
            have hB := mul_le_mul (hα2_d r) hrem2_emp (by positivity) (by positivity)
            have hC := mul_le_mul hdα4 hdv4_emp (by positivity) (by positivity)
            have hA' : ((d : ℝ) * α_of r ^ 2) ^ 2 * ((n : ℝ)⁻¹ * ∑ l, dotProduct dv (xVec (S l)) ^ 2) ≤
                810 * Real.exp 7200 * ε ^ 2 := by linarith only [hA]
            have hB' : (d : ℝ) * α_of r ^ 2 * ((d : ℝ) * ((n : ℝ)⁻¹ * ∑ l, dotProduct w_rem (xVec (S l)) ^ 2)) ≤
                9 * Real.exp 7200 * ε ^ 2 := by
              have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 9)) (sq_nonneg ε)
              linarith only [hB, hle]
            have hC' : ((d : ℝ) * α_of r ^ 2) ^ 2 * ((n : ℝ)⁻¹ * ∑ l, dotProduct dv (xVec (S l)) ^ 4) ≤
                810 * Real.exp 7200 * ε ^ 2 := by linarith only [hC]
            have h4' : (d : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ l, dotProduct w_rem (xVec (S l)) ^ 4) ≤
                Real.exp 7200 * ε ^ 2 := by
              have hle := mul_le_mul_of_nonneg_right he2 (sq_nonneg ε)
              linarith only [hrem4_emp, hle]
            have hpos : 0 ≤ Real.exp 7200 * ε ^ 2 := by positivity
            linarith only [hA', hB', hC', h4', hpos]
        _ = 80000 * Real.exp 7200 * ε ^ 2 / (m : ℝ) := by ring
    have := Finset.sum_le_sum (s := Finset.univ) fun r _ => hper_r r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_pos.ne'] at this
    exact this
  -- Population error: `bExp_x [‖E x‖₂²] ≤ 80000 exp(7200) ε²`
  have hE_pop_sq : bExp (fun x => vecNormSq (E x)) ≤ 80000 * Real.exp 7200 * ε ^ 2 := by
    have hsw : bExp (fun x => vecNormSq (E x)) = ∑ r : Fin m, bExp (fun x => E x r ^ 2) := by
      unfold bExp vecNormSq; rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsw]
    have hper_r : ∀ r : Fin m, bExp (fun x => E x r ^ 2) ≤ 80000 * Real.exp 7200 * ε ^ 2 / (m : ℝ) := fun r => by
      set dv : Fin d → ℝ := fun j => vs_of r j - sigVec p q (s_val r) j
      set w_rem : Fin d → ℝ := fun j => W₁ r j - α_of r * vs_of r j
      have hdv2 : ∑ j, dv j ^ 2 ≤ 9 * ε ^ 2 := by
        have h : vecNorm dv ≤ 3 * ε := by cases hz : signR r <;> simp [dv, vs_of, s_val, hz, hvp_dist, hvm_dist]
        have h2 := pow_le_pow_left₀ (vecNorm_nonneg dv) h 2
        rw [vecNorm_sq] at h2; unfold vecNormSq at h2; linarith
      have hrem2_pt : ∀ x, (d : ℝ) * dotProduct w_rem (xVec x) ^ 2 ≤ ε ^ 2 := fun x => by
        have h := mul_le_mul_of_nonneg_left (hrem_pt r x) hd_pos.le
        have hrew : (d : ℝ) * (64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) ^ 2) =
            64 * 10 ^ 6 * Real.exp 10800 / (d : ℝ) := by field_simp [hd_pos.ne']
        linarith [hrem_tiny]
      have hrem4_pt : ∀ x, (d : ℝ) ^ 2 * dotProduct w_rem (xVec x) ^ 4 ≤ ε ^ 2 := fun x => by
        have hε1 : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_le_1]
        calc (d : ℝ) ^ 2 * dotProduct w_rem (xVec x) ^ 4
            = ((d : ℝ) * dotProduct w_rem (xVec x) ^ 2) ^ 2 := by ring
          _ ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (hrem2_pt x) 2
          _ = ε ^ 2 * ε ^ 2 := by ring
          _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg ε)
          _ = ε ^ 2 := mul_one _
      calc bExp (fun x => E x r ^ 2)
          ≤ bExp (fun x => ((d : ℝ) ^ 2 / (m : ℝ)) *
              (32 * α_of r ^ 2 * (α_of r ^ 2 * linPre dv x ^ 2 + dotProduct w_rem (xVec x) ^ 2) +
               64 * (α_of r ^ 4 * linPre dv x ^ 4 + dotProduct w_rem (xVec x) ^ 4))) :=
            bExp_mono fun x => hE_pt_bound r x
        _ = (m : ℝ)⁻¹ * (
              32 * ((d : ℝ) * α_of r ^ 2) ^ 2 * bExp (fun x => linPre dv x ^ 2) +
              32 * ((d : ℝ) * α_of r ^ 2) * bExp (fun x => (d : ℝ) * dotProduct w_rem (xVec x) ^ 2) +
              64 * ((d : ℝ) * α_of r ^ 2) ^ 2 * bExp (fun x => linPre dv x ^ 4) +
              64 * bExp (fun x => (d : ℝ) ^ 2 * dotProduct w_rem (xVec x) ^ 4)) := by
            simp_rw [mul_add, ← mul_assoc]
            simp only [bExp_add, bExp_smul]; field_simp [hm_pos.ne']; ring
        _ ≤ (m : ℝ)⁻¹ * (80000 * Real.exp 7200 * ε ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : bExp (fun x => linPre dv x ^ 2) ≤ 9 * ε ^ 2 := by rw [bExp_linPre_sq]; exact hdv2
            have h2 : bExp (fun x => linPre dv x ^ 4) ≤ 729 * ε ^ 4 := by
              refine (bExp_linPre_four_le dv).trans ?_
              have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hdv2 2
              calc 9 * (∑ j, dv j ^ 2) ^ 2 ≤ 9 * (9 * ε ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
                _ = 729 * ε ^ 4 := by ring
            have h3 : bExp (fun x => (d : ℝ) * dotProduct w_rem (xVec x) ^ 2) ≤ ε ^ 2 := by
              have := bExp_mono hrem2_pt; rwa [bExp_const] at this
            have h4 : bExp (fun x => (d : ℝ) ^ 2 * dotProduct w_rem (xVec x) ^ 4) ≤ ε ^ 2 := by
              have := bExp_mono hrem4_pt; rwa [bExp_const] at this
            have hdα4 : ((d : ℝ) * α_of r ^ 2) ^ 2 ≤ 81 * Real.exp 7200 := by
              have h := pow_le_pow_left₀ (by positivity) (hα2_d r) 2
              calc ((d : ℝ) * α_of r ^ 2) ^ 2 ≤ (9 * Real.exp 3600) ^ 2 := h
                _ = 81 * Real.exp 7200 := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
            have he1 : Real.exp 3600 ≤ Real.exp 7200 := Real.exp_le_exp.mpr (by norm_num)
            have he2 : (1 : ℝ) ≤ Real.exp 7200 := Real.one_le_exp (by norm_num)
            have hε4' : 729 * ε ^ 4 ≤ 10 * ε ^ 2 := by
              have h100 : ε ≤ 1 / 100 := by
                have he10k : (10001 : ℝ) ≤ Real.exp 10000 := by linarith only [Real.add_one_le_exp (10000 : ℝ)]
                have he20k : (25600 : ℝ) ≤ Real.exp 20000 := by
                  have hsq : Real.exp 20000 = Real.exp 10000 * Real.exp 10000 := by
                    rw [← Real.exp_add]; norm_num
                  rw [hsq]; nlinarith only [he10k]
                rw [hε_eq, div_le_iff₀ hlog_pos]; linarith only [hlog_ge_e20k, he20k]
              have hsq : ε ^ 2 ≤ 1 / 10000 := by nlinarith only [hε_pos, h100]
              nlinarith only [hsq, sq_nonneg ε]
            have h2'' : bExp (fun x => linPre dv x ^ 4) ≤ 10 * ε ^ 2 := h2.trans hε4'
            have hA : ((d : ℝ) * α_of r ^ 2) ^ 2 * bExp (fun x => linPre dv x ^ 2) ≤
                729 * Real.exp 7200 * ε ^ 2 := by
              have h := mul_le_mul hdα4 h1 (bExp_nonneg fun _ => sq_nonneg _) (by positivity)
              linarith only [h]
            have hB : (d : ℝ) * α_of r ^ 2 * bExp (fun x => (d : ℝ) * dotProduct w_rem (xVec x) ^ 2) ≤
                9 * Real.exp 7200 * ε ^ 2 := by
              have h := mul_le_mul (hα2_d r) h3 (bExp_nonneg fun _ => by positivity) (by positivity)
              have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 9)) (sq_nonneg ε)
              linarith only [h, hle]
            have hC' : ((d : ℝ) * α_of r ^ 2) ^ 2 * bExp (fun x => linPre dv x ^ 4) ≤
                810 * Real.exp 7200 * ε ^ 2 := by
              have h := mul_le_mul hdα4 h2'' (bExp_nonneg fun _ => by positivity) (by positivity)
              linarith only [h]
            have h4' : bExp (fun x => (d : ℝ) ^ 2 * dotProduct w_rem (xVec x) ^ 4) ≤
                Real.exp 7200 * ε ^ 2 := by
              have hle := mul_le_mul_of_nonneg_right he2 (sq_nonneg ε)
              linarith only [h4, hle]
            have hpos : 0 ≤ Real.exp 7200 * ε ^ 2 := by positivity
            linarith only [hA, hB, hC', h4', hpos]
        _ = 80000 * Real.exp 7200 * ε ^ 2 / (m : ℝ) := by ring
    have := Finset.sum_le_sum (s := Finset.univ) fun r _ => hper_r r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_pos.ne'] at this
    exact this
  -- Rank-2 Phase 2 GD recursion in rescaled readout `b_t = a_t / (d √m)`
  set α_a : ℝ := Real.exp (-7210)
  have hα_a_pos : 0 < α_a := Real.exp_pos _
  let b_traj : ℕ → Fin m → ℝ := fun t r =>
    ((d : ℝ) * Real.sqrt (m : ℝ))⁻¹ * phase2Traj S p q W₁ a₀ t r
  have hb_net : ∀ t x, netEval (phase2Traj S p q W₁ a₀ t) W₁ x = dotProduct (b_traj t) (Φ x) := by
    intro t x; unfold netEval dotProduct b_traj Φ
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    have hsm2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    field_simp [hd_pos.ne', hsqrt_m_pos.ne', hm_pos.ne']; rw [hsm2]; ring
  have hb_step : ∀ t r, b_traj (t + 1) r =
      b_traj t r - α_a * ((n : ℝ)⁻¹ * ∑ l : Fin n,
        (dotProduct (b_traj t) (Φ (S l)) - walsh {p, q} (S l)) * Φ (S l) r) := by
    intro t r
    simp only [b_traj, phase2Traj, gdPhase2Step, empGradA, hb_net]
    have h1 : ((d : ℝ) * Real.sqrt (m : ℝ))⁻¹ *
        (phase2Traj S p q W₁ a₀ t r - (α_a * (m : ℝ) * (d : ℝ) ^ 2) *
          (((m : ℝ) * (n : ℝ))⁻¹ * ∑ l : Fin n,
            (dotProduct (b_traj t) (Φ (S l)) - walsh {p, q} (S l)) * gatedTanh (linPre (W₁ r) (S l)))) =
      ((d : ℝ) * Real.sqrt (m : ℝ))⁻¹ * phase2Traj S p q W₁ a₀ t r -
        α_a * ((n : ℝ)⁻¹ * ∑ l : Fin n,
          (dotProduct (b_traj t) (Φ (S l)) - walsh {p, q} (S l)) *
            ((d : ℝ) / Real.sqrt (m : ℝ) * gatedTanh (linPre (W₁ r) (S l)))) := by
      simp only [Finset.mul_sum, mul_sub]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      have hsm2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      field_simp [hd_pos.ne', hsqrt_m_pos.ne', hm_pos.ne', hn_pos.ne']
    exact h1
  set fp : ℝ := (1 + (n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)) / 2
  set fm : ℝ := (1 - (n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)) / 2
  have hfp_bd : 1 / 4 ≤ fp ∧ fp ≤ 3 / 4 := by
    have h := abs_le.mp hy_bal; dsimp only [fp]; constructor <;> linarith only [h.1, h.2, hε_le_1]
  have hfm_bd : 1 / 4 ≤ fm ∧ fm ≤ 3 / 4 := by
    have h := abs_le.mp hy_bal; dsimp only [fm]; constructor <;> linarith only [h.1, h.2, hε_le_1]
  set lam_p : ℝ := 4 * α_a * fp * vecNormSq pp
  set lam_m : ℝ := 4 * α_a * fm * vecNormSq pm
  set c_min : ℝ := Real.exp (-14420)
  have hlam_p_bd : c_min ≤ lam_p ∧ lam_p ≤ 1 / 2 := by
    constructor
    · calc c_min = Real.exp (-14420) := rfl
        _ ≤ Real.exp (-14410) / 576 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 576), mul_comm]
            calc 576 * Real.exp (-14420) ≤ Real.exp 10 * Real.exp (-14420) :=
                  mul_le_mul_of_nonneg_right (by linarith only [he10_ge]) (Real.exp_pos _).le
              _ = Real.exp (-14410) := by rw [← Real.exp_add]; norm_num
        _ = 4 * α_a * (1 / 4) * ((1 / 576 : ℝ) * Real.exp (-7200)) := by
            simp only [α_a]
            calc Real.exp (-14410) / 576
                = (Real.exp (-7210) * Real.exp (-7200)) / 576 := by rw [← Real.exp_add]; norm_num
              _ = 4 * Real.exp (-7210) * (1 / 4) * ((1 / 576 : ℝ) * Real.exp (-7200)) := by ring
        _ ≤ lam_p := mul_le_mul (mul_le_mul_of_nonneg_left hfp_bd.1 (by positivity))
            hpp_norm_lo (by positivity) (mul_nonneg (by positivity) (by linarith only [hfp_bd.1]))
    · calc lam_p ≤ 4 * α_a * (3 / 4) * (324 * Real.exp 7200) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfp_bd.2 (by positivity))
              hpp_norm_hi (vecNormSq_nonneg _) (by positivity)
        _ = 972 * Real.exp (-10) := by
            simp only [α_a]
            rw [show 4 * Real.exp (-7210) * (3 / 4) * (324 * Real.exp 7200) =
              972 * (Real.exp (-7210) * Real.exp 7200) by ring, ← Real.exp_add]; norm_num
        _ ≤ 1 / 2 := by
            rw [Real.exp_neg, show 972 * (Real.exp 10)⁻¹ = 972 / Real.exp 10 by ring,
              div_le_iff₀ (Real.exp_pos _)]; linarith [he10_ge]
  have hlam_m_bd : c_min ≤ lam_m ∧ lam_m ≤ 1 / 2 := by
    constructor
    · calc c_min = Real.exp (-14420) := rfl
        _ ≤ Real.exp (-14410) / 576 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 576), mul_comm]
            calc 576 * Real.exp (-14420) ≤ Real.exp 10 * Real.exp (-14420) :=
                  mul_le_mul_of_nonneg_right (by linarith only [he10_ge]) (Real.exp_pos _).le
              _ = Real.exp (-14410) := by rw [← Real.exp_add]; norm_num
        _ = 4 * α_a * (1 / 4) * ((1 / 576 : ℝ) * Real.exp (-7200)) := by
            simp only [α_a]
            calc Real.exp (-14410) / 576
                = (Real.exp (-7210) * Real.exp (-7200)) / 576 := by rw [← Real.exp_add]; norm_num
              _ = 4 * Real.exp (-7210) * (1 / 4) * ((1 / 576 : ℝ) * Real.exp (-7200)) := by ring
        _ ≤ lam_m := mul_le_mul (mul_le_mul_of_nonneg_left hfm_bd.1 (by positivity))
            hpm_norm_lo (by positivity) (mul_nonneg (by positivity) (by linarith only [hfm_bd.1]))
    · calc lam_m ≤ 4 * α_a * (3 / 4) * (324 * Real.exp 7200) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfm_bd.2 (by positivity))
              hpm_norm_hi (vecNormSq_nonneg _) (by positivity)
        _ = 972 * Real.exp (-10) := by
            simp only [α_a]
            rw [show 4 * Real.exp (-7210) * (3 / 4) * (324 * Real.exp 7200) =
              972 * (Real.exp (-7210) * Real.exp 7200) by ring, ← Real.exp_add]; norm_num
        _ ≤ 1 / 2 := by
            rw [Real.exp_neg, show 972 * (Real.exp 10)⁻¹ = 972 / Real.exp 10 by ring,
              div_le_iff₀ (Real.exp_pos _)]; linarith [he10_ge]
  -- Exact action of `G*` on `v : Fin m → ℝ`: `(G* v) = 4 fp ⟨v, pp⟩ pp + 4 fm ⟨v, pm⟩ pm`
  have hGstar_eq : ∀ (v : Fin m → ℝ) (r : Fin m),
      (n : ℝ)⁻¹ * ∑ l : Fin n, dotProduct v (Φs (S l)) * Φs (S l) r =
        4 * fp * dotProduct v pp * pp r + 4 * fm * dotProduct v pm * pm r := by
    intro v r
    have h1 : ∀ l : Fin n, dotProduct v (Φs (S l)) * Φs (S l) r =
        ((1 + walsh {p, q} (S l)) ^ 2) * (dotProduct v pp * pp r) +
        ((1 - walsh {p, q} (S l)) ^ 2) * (dotProduct v pm * pm r) := fun l => by
      have hy2 : walsh {p, q} (S l) ^ 2 = 1 := by
        rw [walsh, Finset.prod_pair hpq, mul_pow, sgnB_sq, sgnB_sq, one_mul]
      have hvp : dotProduct v (Φs (S l)) =
          (1 + walsh {p, q} (S l)) * dotProduct v pp + (1 - walsh {p, q} (S l)) * dotProduct v pm := by
        unfold dotProduct; conv_lhs => arg 2; ext k; rw [hΦs_decomp (S l) k]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hvp, hΦs_decomp (S l) r]
      have hcross : (1 + walsh {p, q} (S l)) * (1 - walsh {p, q} (S l)) = 0 := by linarith [hy2]
      calc _ = (1 + walsh {p, q} (S l)) ^ 2 * (dotProduct v pp * pp r) +
            (1 - walsh {p, q} (S l)) ^ 2 * (dotProduct v pm * pm r) +
            ((1 + walsh {p, q} (S l)) * (1 - walsh {p, q} (S l))) *
              (dotProduct v pp * pm r + dotProduct v pm * pp r) := by ring
        _ = _ := by rw [hcross]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
    have hfp_eq : (n : ℝ)⁻¹ * ∑ l : Fin n, (1 + walsh {p, q} (S l)) ^ 2 = 4 * fp := by
      have : ∀ l : Fin n, (1 + walsh {p, q} (S l)) ^ 2 = 2 * (1 + walsh {p, q} (S l)) := fun l => by
        have hy2 : walsh {p, q} (S l) ^ 2 = 1 := by
          rw [walsh, Finset.prod_pair hpq, mul_pow, sgnB_sq, sgnB_sq, one_mul]
        linarith
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, fp]
      field_simp [hn_pos.ne']; ring
    have hfm_eq : (n : ℝ)⁻¹ * ∑ l : Fin n, (1 - walsh {p, q} (S l)) ^ 2 = 4 * fm := by
      have : ∀ l : Fin n, (1 - walsh {p, q} (S l)) ^ 2 = 2 * (1 - walsh {p, q} (S l)) := fun l => by
        have hy2 : walsh {p, q} (S l) ^ 2 = 1 := by
          rw [walsh, Finset.prod_pair hpq, mul_pow, sgnB_sq, sgnB_sq, one_mul]
        linarith
      simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, fm]
      field_simp [hn_pos.ne']; ring
    rw [← mul_assoc (n : ℝ)⁻¹, hfp_eq, ← mul_assoc (n : ℝ)⁻¹, hfm_eq]; ring
  -- Empirical error vector bound `‖g_err(Δ)‖₂ ≤ K_g ε (‖Δ‖₂ + 1)` via Cauchy–Schwarz
  set K_g : ℝ := Real.exp 15000
  have hΦs_emp_sq : (n : ℝ)⁻¹ * ∑ l : Fin n, vecNormSq (Φs (S l)) ≤ 1300 * Real.exp 7200 := by
    -- Use the tighter exact orthogonality: `Φs(S l) = 2 pp` or `2 pm`, so `‖Φs‖² ≤ 4 max(‖pp‖², ‖pm‖²)`!
    have hpt_tight : ∀ l : Fin n, vecNormSq (Φs (S l)) ≤ 1296 * Real.exp 7200 := fun l => by
      have hval : walsh {p, q} (S l) = 1 ∨ walsh {p, q} (S l) = -1 := by
        rw [walsh, Finset.prod_pair hpq]; cases S l p <;> cases S l q <;> simp [sgnB]
      rcases hval with h1 | h1
      · have : Φs (S l) = fun r => 2 * pp r := funext fun r => by rw [hΦs_decomp, h1]; ring
        rw [this]; unfold vecNormSq; simp_rw [mul_pow, ← Finset.mul_sum]
        norm_num; unfold vecNormSq at hpp_norm_hi; linarith only [hpp_norm_hi]
      · have : Φs (S l) = fun r => 2 * pm r := funext fun r => by rw [hΦs_decomp, h1]; ring
        rw [this]; unfold vecNormSq; simp_rw [mul_pow, ← Finset.mul_sum]
        norm_num; unfold vecNormSq at hpm_norm_hi; linarith only [hpm_norm_hi]
    calc _ ≤ (n : ℝ)⁻¹ * ∑ _l : Fin n, (1296 * Real.exp 7200) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hpt_tight l) (by positivity)
      _ = 1296 * Real.exp 7200 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ ≤ 1300 * Real.exp 7200 := by linarith [Real.exp_pos 7200]
  have havg_vec_norm : ∀ (a_fn : Fin n → ℝ) (v_fn : Fin n → Fin m → ℝ),
      vecNorm (fun r => (n : ℝ)⁻¹ * ∑ l : Fin n, a_fn l * v_fn l r) ≤
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l : Fin n, a_fn l ^ 2) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l : Fin n, vecNormSq (v_fn l)) := fun a_fn v_fn => by
    have hsq : vecNormSq (fun r => (n : ℝ)⁻¹ * ∑ l : Fin n, a_fn l * v_fn l r) ≤
        ((n : ℝ)⁻¹ * ∑ l : Fin n, a_fn l ^ 2) * ((n : ℝ)⁻¹ * ∑ l : Fin n, vecNormSq (v_fn l)) := by
      unfold vecNormSq
      calc ∑ r : Fin m, ((n : ℝ)⁻¹ * ∑ l : Fin n, a_fn l * v_fn l r) ^ 2
          ≤ ∑ r : Fin m, ((n : ℝ)⁻¹ ^ 2 * ((∑ l, a_fn l ^ 2) * ∑ l, v_fn l r ^ 2)) :=
            Finset.sum_le_sum fun r _ => by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
        _ = ((n : ℝ)⁻¹ * ∑ l, a_fn l ^ 2) * ((n : ℝ)⁻¹ * ∑ l, ∑ r, v_fn l r ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; ring
    unfold vecNorm
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hsq
  have hΔ_err_norm : ∀ Δ : Fin m → ℝ,
      vecNorm (fun r => (n : ℝ)⁻¹ * ∑ l : Fin n,
        (dotProduct Δ (E (S l)) * Φ (S l) r + dotProduct Δ (Φs (S l)) * E (S l) r +
         dotProduct bStar (E (S l)) * Φ (S l) r)) ≤ K_g * ε * (vecNorm Δ + 1) := fun Δ => by
    let g_err : Fin m → ℝ := fun r => (n : ℝ)⁻¹ * ∑ l : Fin n,
      (dotProduct Δ (E (S l)) * Φ (S l) r + dotProduct Δ (Φs (S l)) * E (S l) r +
       dotProduct bStar (E (S l)) * Φ (S l) r)
    change vecNorm g_err ≤ _
    have hsplit : g_err = fun r =>
        ((n : ℝ)⁻¹ * ∑ l, dotProduct Δ (E (S l)) * E (S l) r) +
        ((n : ℝ)⁻¹ * ∑ l, dotProduct Δ (E (S l)) * Φs (S l) r) +
        ((n : ℝ)⁻¹ * ∑ l, dotProduct Δ (Φs (S l)) * E (S l) r) +
        ((n : ℝ)⁻¹ * ∑ l, dotProduct bStar (E (S l)) * E (S l) r) +
        ((n : ℝ)⁻¹ * ∑ l, dotProduct bStar (E (S l)) * Φs (S l) r) := by
      funext r; dsimp only [g_err]
      simp only [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      have hΦ_eq : Φ (S l) r = E (S l) r + Φs (S l) r := by dsimp only [E]; ring
      rw [hΦ_eq]; ring
    have hE_s : Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) ≤ 300 * Real.exp 3600 * ε := by
      calc _ ≤ Real.sqrt (80000 * Real.exp 7200 * ε ^ 2) := Real.sqrt_le_sqrt hE_emp_sq
        _ ≤ Real.sqrt ((300 * Real.exp 3600 * ε) ^ 2) := Real.sqrt_le_sqrt (by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; norm_num
            nlinarith [sq_nonneg ε, Real.exp_pos 7200])
        _ = 300 * Real.exp 3600 * ε := Real.sqrt_sq (by positivity)
    have hΦs_s : Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (Φs (S l))) ≤ 40 * Real.exp 3600 := by
      calc _ ≤ Real.sqrt (1300 * Real.exp 7200) := Real.sqrt_le_sqrt hΦs_emp_sq
        _ ≤ Real.sqrt ((40 * Real.exp 3600) ^ 2) := Real.sqrt_le_sqrt (by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num; linarith [Real.exp_pos 7200])
        _ = 40 * Real.exp 3600 := Real.sqrt_sq (by positivity)
    have hdp_s : ∀ (v : Fin m → ℝ) (F : Fin n → Fin m → ℝ),
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l, dotProduct v (F l) ^ 2) ≤
          vecNorm v * Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (F l)) := fun v F => by
      have hsq : (n : ℝ)⁻¹ * ∑ l, dotProduct v (F l) ^ 2 ≤
          vecNormSq v * ((n : ℝ)⁻¹ * ∑ l, vecNormSq (F l)) := by
        rw [show vecNormSq v * ((n : ℝ)⁻¹ * ∑ l, vecNormSq (F l)) =
          (n : ℝ)⁻¹ * ∑ l, vecNormSq v * vecNormSq (F l) by rw [← Finset.mul_sum]; ring]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => by
          have h := pow_le_pow_left₀ (abs_nonneg _) (dotProduct_le_vecNorm_mul v (F l)) 2
          rwa [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq] at h) (by positivity)
      rw [show vecNorm v * Real.sqrt _ = Real.sqrt (vecNormSq v * _) by
        unfold vecNorm; rw [← Real.sqrt_mul (vecNormSq_nonneg v)]]
      exact Real.sqrt_le_sqrt hsq
    let t1 : Fin m → ℝ := fun r => (n : ℝ)⁻¹ * ∑ l, dotProduct Δ (E (S l)) * E (S l) r
    let t2 : Fin m → ℝ := fun r => (n : ℝ)⁻¹ * ∑ l, dotProduct Δ (E (S l)) * Φs (S l) r
    let t3 : Fin m → ℝ := fun r => (n : ℝ)⁻¹ * ∑ l, dotProduct Δ (Φs (S l)) * E (S l) r
    let t4 : Fin m → ℝ := fun r => (n : ℝ)⁻¹ * ∑ l, dotProduct bStar (E (S l)) * E (S l) r
    let t5 : Fin m → ℝ := fun r => (n : ℝ)⁻¹ * ∑ l, dotProduct bStar (E (S l)) * Φs (S l) r
    have h1 : vecNorm t1 ≤ vecNorm Δ * Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) :=
      (havg_vec_norm (fun l => dotProduct Δ (E (S l))) (fun l => E (S l))).trans
        (mul_le_mul_of_nonneg_right (hdp_s Δ (fun l => E (S l))) (Real.sqrt_nonneg _))
    have h2 : vecNorm t2 ≤ vecNorm Δ * Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (Φs (S l))) :=
      (havg_vec_norm (fun l => dotProduct Δ (E (S l))) (fun l => Φs (S l))).trans
        (mul_le_mul_of_nonneg_right (hdp_s Δ (fun l => E (S l))) (Real.sqrt_nonneg _))
    have h3 : vecNorm t3 ≤ vecNorm Δ * Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (Φs (S l))) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) :=
      (havg_vec_norm (fun l => dotProduct Δ (Φs (S l))) (fun l => E (S l))).trans
        (mul_le_mul_of_nonneg_right (hdp_s Δ (fun l => Φs (S l))) (Real.sqrt_nonneg _))
    have h4 : vecNorm t4 ≤ vecNorm bStar * Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) :=
      (havg_vec_norm (fun l => dotProduct bStar (E (S l))) (fun l => E (S l))).trans
        (mul_le_mul_of_nonneg_right (hdp_s bStar (fun l => E (S l))) (Real.sqrt_nonneg _))
    have h5 : vecNorm t5 ≤ vecNorm bStar * Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (E (S l))) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ l, vecNormSq (Φs (S l))) :=
      (havg_vec_norm (fun l => dotProduct bStar (E (S l))) (fun l => Φs (S l))).trans
        (mul_le_mul_of_nonneg_right (hdp_s bStar (fun l => E (S l))) (Real.sqrt_nonneg _))
    have hsplit' : g_err = fun r => t1 r + t2 r + t3 r + t4 r + t5 r := hsplit
    rw [hsplit']
    have htri : vecNorm (fun r => t1 r + t2 r + t3 r + t4 r + t5 r) ≤
        vecNorm t1 + vecNorm t2 + vecNorm t3 + vecNorm t4 + vecNorm t5 := by
      have ha := vecNorm_add_le (fun r => t1 r + t2 r + t3 r + t4 r) t5
      have hb := vecNorm_add_le (fun r => t1 r + t2 r + t3 r) t4
      have hc := vecNorm_add_le (fun r => t1 r + t2 r) t3
      have hd := vecNorm_add_le t1 t2
      linarith only [ha, hb, hc, hd]
    have hK_big : 10 ^ 8 * Real.exp 14400 ≤ K_g := by
      have he : (10 ^ 8 : ℝ) ≤ Real.exp 600 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 20
        rw [← Real.exp_nat_mul] at h2; norm_num at h2
        linarith [Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 600)]
      calc _ ≤ Real.exp 600 * Real.exp 14400 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
        _ = K_g := by simp only [K_g]; rw [← Real.exp_add]; norm_num
    have he36 : Real.exp 3600 * Real.exp 3600 = Real.exp 7200 := by rw [← Real.exp_add]; norm_num
    have he72_sq : Real.exp 7200 * Real.exp 7200 = Real.exp 14400 := by rw [← Real.exp_add]; norm_num
    have he1 : ε ≤ 1 := hε_le_1.trans (by norm_num)
    have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, he1]
    have h1b : vecNorm Δ * (300 * Real.exp 3600 * ε) * (300 * Real.exp 3600 * ε) ≤
        90000 * Real.exp 7200 * ε * vecNorm Δ := by
      calc vecNorm Δ * (300 * Real.exp 3600 * ε) * (300 * Real.exp 3600 * ε)
          = 90000 * (Real.exp 3600 * Real.exp 3600) * ε ^ 2 * vecNorm Δ := by ring
        _ = 90000 * Real.exp 7200 * ε ^ 2 * vecNorm Δ := by rw [he36]
        _ = (90000 * Real.exp 7200 * vecNorm Δ) * ε ^ 2 := by ring
        _ ≤ (90000 * Real.exp 7200 * vecNorm Δ) * ε :=
            mul_le_mul_of_nonneg_left hε2
              (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (vecNorm_nonneg Δ))
        _ = 90000 * Real.exp 7200 * ε * vecNorm Δ := by ring
    have h2b : vecNorm Δ * (300 * Real.exp 3600 * ε) * (40 * Real.exp 3600) =
        12000 * Real.exp 7200 * ε * vecNorm Δ := by
      calc vecNorm Δ * (300 * Real.exp 3600 * ε) * (40 * Real.exp 3600)
          = 12000 * (Real.exp 3600 * Real.exp 3600) * ε * vecNorm Δ := by ring
        _ = 12000 * Real.exp 7200 * ε * vecNorm Δ := by rw [he36]
    have h4b : vecNorm bStar * (300 * Real.exp 3600 * ε) * (300 * Real.exp 3600 * ε) ≤
        45 * 10 ^ 6 * Real.exp 14400 * ε := by
      calc vecNorm bStar * (300 * Real.exp 3600 * ε) * (300 * Real.exp 3600 * ε)
          = vecNorm bStar * (90000 * (Real.exp 3600 * Real.exp 3600) * ε ^ 2) := by ring
        _ = vecNorm bStar * (90000 * Real.exp 7200 * ε ^ 2) := by rw [he36]
        _ ≤ (500 * Real.exp 7200) * (90000 * Real.exp 7200 * ε ^ 2) :=
            mul_le_mul_of_nonneg_right hbStar_norm
              (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg ε))
        _ = 45 * 10 ^ 6 * (Real.exp 7200 * Real.exp 7200) * ε ^ 2 := by ring
        _ = (45 * 10 ^ 6 * Real.exp 14400) * ε ^ 2 := by rw [he72_sq]
        _ ≤ (45 * 10 ^ 6 * Real.exp 14400) * ε :=
            mul_le_mul_of_nonneg_left hε2 (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    have h5b : vecNorm bStar * (300 * Real.exp 3600 * ε) * (40 * Real.exp 3600) ≤
        6 * 10 ^ 6 * Real.exp 14400 * ε := by
      calc vecNorm bStar * (300 * Real.exp 3600 * ε) * (40 * Real.exp 3600)
          = vecNorm bStar * (12000 * (Real.exp 3600 * Real.exp 3600) * ε) := by ring
        _ = vecNorm bStar * (12000 * Real.exp 7200 * ε) := by rw [he36]
        _ ≤ (500 * Real.exp 7200) * (12000 * Real.exp 7200 * ε) :=
            mul_le_mul_of_nonneg_right hbStar_norm
              (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hε_pos.le)
        _ = 6 * 10 ^ 6 * (Real.exp 7200 * Real.exp 7200) * ε := by ring
        _ = 6 * 10 ^ 6 * Real.exp 14400 * ε := by rw [he72_sq]
    have he72 : Real.exp 7200 ≤ Real.exp 14400 := Real.exp_le_exp.mpr (by norm_num)
    have hE_rhs_nn : 0 ≤ 300 * Real.exp 3600 * ε :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hε_pos.le
    have hΦ_rhs_nn : 0 ≤ 40 * Real.exp 3600 := mul_nonneg (by norm_num) (Real.exp_pos _).le
    have h1' := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE_s (vecNorm_nonneg _)) hE_s
      (Real.sqrt_nonneg _) (mul_nonneg (vecNorm_nonneg _) hE_rhs_nn))
    have h2' := h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE_s (vecNorm_nonneg _)) hΦs_s
      (Real.sqrt_nonneg _) (mul_nonneg (vecNorm_nonneg _) hE_rhs_nn))
    have h3' := h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hΦs_s (vecNorm_nonneg _)) hE_s
      (Real.sqrt_nonneg _) (mul_nonneg (vecNorm_nonneg _) hΦ_rhs_nn))
    have h4' := h4.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE_s (vecNorm_nonneg _)) hE_s
      (Real.sqrt_nonneg _) (mul_nonneg (vecNorm_nonneg _) hE_rhs_nn))
    have h5' := h5.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE_s (vecNorm_nonneg _)) hΦs_s
      (Real.sqrt_nonneg _) (mul_nonneg (vecNorm_nonneg _) hE_rhs_nn))
    have h3b : vecNorm Δ * (40 * Real.exp 3600) * (300 * Real.exp 3600 * ε) =
        12000 * Real.exp 7200 * ε * vecNorm Δ := by
      calc vecNorm Δ * (40 * Real.exp 3600) * (300 * Real.exp 3600 * ε)
          = 12000 * (Real.exp 3600 * Real.exp 3600) * ε * vecNorm Δ := by ring
        _ = 12000 * Real.exp 7200 * ε * vecNorm Δ := by rw [he36]
    have h123_le : 114000 * Real.exp 7200 * ε * vecNorm Δ ≤
        114000 * Real.exp 14400 * ε * vecNorm Δ := by
      calc 114000 * Real.exp 7200 * ε * vecNorm Δ
          = Real.exp 7200 * (114000 * ε * vecNorm Δ) := by ring
        _ ≤ Real.exp 14400 * (114000 * ε * vecNorm Δ) :=
            mul_le_mul_of_nonneg_right he72
              (mul_nonneg (mul_nonneg (by norm_num) hε_pos.le) (vecNorm_nonneg Δ))
        _ = 114000 * Real.exp 14400 * ε * vecNorm Δ := by ring
    calc vecNorm (fun r => t1 r + t2 r + t3 r + t4 r + t5 r)
        ≤ vecNorm t1 + vecNorm t2 + vecNorm t3 + vecNorm t4 + vecNorm t5 := htri
      _ ≤ 90000 * Real.exp 7200 * ε * vecNorm Δ +
          12000 * Real.exp 7200 * ε * vecNorm Δ +
          12000 * Real.exp 7200 * ε * vecNorm Δ +
          45 * 10 ^ 6 * Real.exp 14400 * ε +
          6 * 10 ^ 6 * Real.exp 14400 * ε := by
          linarith only [h1', h1b, h2', h2b, h3', h3b, h4', h4b, h5', h5b]
      _ = 114000 * Real.exp 7200 * ε * vecNorm Δ + 51 * 10 ^ 6 * Real.exp 14400 * ε := by ring
      _ ≤ 114000 * Real.exp 14400 * ε * vecNorm Δ + 51 * 10 ^ 6 * Real.exp 14400 * ε := by
          linarith only [h123_le]
      _ = (114000 * vecNorm Δ + 51 * 10 ^ 6) * (Real.exp 14400 * ε) := by ring
      _ ≤ (10 ^ 8 * (vecNorm Δ + 1)) * (Real.exp 14400 * ε) :=
          mul_le_mul_of_nonneg_right (by linarith only [vecNorm_nonneg Δ])
            (mul_nonneg (Real.exp_pos _).le hε_pos.le)
      _ = (10 ^ 8 * Real.exp 14400) * (ε * (vecNorm Δ + 1)) := by ring
      _ ≤ K_g * (ε * (vecNorm Δ + 1)) :=
          mul_le_mul_of_nonneg_right hK_big
            (mul_nonneg hε_pos.le (add_nonneg (vecNorm_nonneg Δ) zero_le_one))
      _ = K_g * ε * (vecNorm Δ + 1) := by ring
  -- Contraction of `I - α_a G*` in `ℓ₂`
  have hI_G_nonexp : ∀ v : Fin m → ℝ,
      vecNorm (fun r => v r - α_a * (4 * fp * dotProduct v pp * pp r + 4 * fm * dotProduct v pm * pm r)) ≤
        vecNorm v := fun v => by
    apply Real.sqrt_le_sqrt
    have hsq : vecNormSq (fun r => v r - α_a * (4 * fp * dotProduct v pp * pp r + 4 * fm * dotProduct v pm * pm r)) =
        vecNormSq v - lam_p * (2 - lam_p) * dotProduct v pp ^ 2 / vecNormSq pp -
        lam_m * (2 - lam_m) * dotProduct v pm ^ 2 / vecNormSq pm := by
      set cp := 4 * α_a * fp * dotProduct v pp
      set cm := 4 * α_a * fm * dotProduct v pm
      have hsub : (fun r => v r - α_a * (4 * fp * dotProduct v pp * pp r + 4 * fm * dotProduct v pm * pm r)) =
          fun r => v r - cp * pp r - cm * pm r := funext fun r => by simp only [cp, cm]; ring
      rw [hsub]; unfold vecNormSq
      have hexp : ∑ r, (v r - cp * pp r - cm * pm r) ^ 2 =
          vecNormSq v + cp ^ 2 * vecNormSq pp + cm ^ 2 * vecNormSq pm -
          2 * cp * dotProduct v pp - 2 * cm * dotProduct v pm + 2 * cp * cm * dotProduct pp pm := by
        unfold vecNormSq dotProduct; simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, hpp_pm_orth]; simp only [cp, cm, lam_p, lam_m]
      rw [show (∑ x, pp x ^ 2) = vecNormSq pp from rfl,
          show (∑ x, pm x ^ 2) = vecNormSq pm from rfl,
          show (∑ x, v x ^ 2) = vecNormSq v from rfl]
      field_simp [hpp_pos.ne', hpm_pos.ne']; ring
    rw [hsq]
    have h1 : 0 ≤ lam_p * (2 - lam_p) * dotProduct v pp ^ 2 / vecNormSq pp :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith [hlam_p_bd.1, Real.exp_pos (-14420)]) (by linarith [hlam_p_bd.2])) (sq_nonneg _)) hpp_pos.le
    have h2 : 0 ≤ lam_m * (2 - lam_m) * dotProduct v pm ^ 2 / vecNormSq pm :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith [hlam_m_bd.1, Real.exp_pos (-14420)]) (by linarith [hlam_m_bd.2])) (sq_nonneg _)) hpm_pos.le
    linarith
  -- Error recursion for `Δ_t = b_traj t - bStar`
  let Δ : ℕ → Fin m → ℝ := fun t r => b_traj t r - bStar r
  have hΔ_step : ∀ t r,
      Δ (t + 1) r = (Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r + 4 * fm * dotProduct (Δ t) pm * pm r)) -
        α_a * ((n : ℝ)⁻¹ * ∑ l : Fin n,
          (dotProduct (Δ t) (E (S l)) * Φ (S l) r + dotProduct (Δ t) (Φs (S l)) * E (S l) r +
           dotProduct bStar (E (S l)) * Φ (S l) r)) := fun t r => by
    simp only [Δ, hb_step t r, ← hGstar_eq (Δ t) r]
    have hres : ∀ l : Fin n, dotProduct (b_traj t) (Φ (S l)) - walsh {p, q} (S l) =
        dotProduct (Δ t) (Φs (S l)) + dotProduct (Δ t) (E (S l)) + dotProduct bStar (E (S l)) := fun l => by
      rw [← hbStar_fit (S l)]
      unfold dotProduct Δ E; simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]; ring
    simp_rw [hres]
    have hsum_eq : ∑ l : Fin n, (dotProduct (Δ t) (Φs (S l)) + dotProduct (Δ t) (E (S l)) +
        dotProduct bStar (E (S l))) * Φ (S l) r =
        ∑ l : Fin n, dotProduct (Δ t) (Φs (S l)) * Φs (S l) r +
        ∑ l : Fin n, (dotProduct (Δ t) (E (S l)) * Φ (S l) r + dotProduct (Δ t) (Φs (S l)) * E (S l) r +
          dotProduct bStar (E (S l)) * Φ (S l) r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp only [E]; ring
    rw [hsum_eq, mul_add]; ring
  -- Uniform norm bound `‖Δ_t‖₂ ≤ M_b` for ALL `t ≤ T₂`
  set M_b : ℝ := Real.exp (768 * α_a * K_g) * (501 * Real.exp 7200)
  have hΔ_norm_le : ∀ t ≤ T₂, vecNorm (Δ t) + 1 ≤ Real.exp ((t : ℝ) * (α_a * K_g * ε)) * (501 * Real.exp 7200) := by
    intro t
    induction t with
    | zero =>
      intro _; simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      have hb0 : vecNorm (b_traj 0) ≤ 1 := by
        unfold b_traj phase2Traj vecNorm vecNormSq
        have hsum : ∑ r : Fin m, (((d : ℝ) * Real.sqrt (m : ℝ))⁻¹ * a₀ r) ^ 2 = (d : ℝ) ^ (-6 : ℤ) := by
          calc _ = ∑ _r : Fin m, ((d : ℝ) * Real.sqrt (m : ℝ))⁻¹ ^ 2 * (((d : ℝ) ^ 2)⁻¹) ^ 2 :=
                Finset.sum_congr rfl fun r _ => by rw [mul_pow, ← sq_abs (a₀ r), ha₀ r]
            _ = (d : ℝ) ^ (-6 : ℤ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  inv_pow, mul_pow, Real.sq_sqrt hm_pos.le, zpow_neg]
                field_simp [hm_pos.ne', hd_pos.ne']
        rw [hsum]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := (Real.one_le_exp (Real.exp_pos _).le).trans hd_large
        calc Real.sqrt ((d : ℝ) ^ (-6 : ℤ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by
              rw [zpow_neg, inv_le_one_iff₀]; right; exact one_le_pow₀ hd1)
          _ = 1 := Real.sqrt_one
      have h0 : vecNorm (Δ 0) ≤ vecNorm (b_traj 0) + vecNorm bStar := vecNorm_sub_le_sum _ _
      have he2 : (2 : ℝ) ≤ Real.exp 7200 := by linarith only [Real.add_one_le_exp (7200 : ℝ)]
      linarith only [h0, hb0, hbStar_norm, he2]
    | succ t ih =>
      intro ht1
      have hprev := ih (Nat.le_of_succ_le ht1)
      set g_err : Fin m → ℝ := fun k => (n : ℝ)⁻¹ * ∑ l : Fin n,
        (dotProduct (Δ t) (E (S l)) * Φ (S l) k + dotProduct (Δ t) (Φs (S l)) * E (S l) k +
         dotProduct bStar (E (S l)) * Φ (S l) k)
      have hstep : Δ (t + 1) = fun r =>
          (Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r + 4 * fm * dotProduct (Δ t) pm * pm r)) -
          α_a * g_err r := funext fun r => hΔ_step t r
      have h1 : vecNorm (Δ (t + 1)) ≤ vecNorm (Δ t) + α_a * (K_g * ε * (vecNorm (Δ t) + 1)) := by
        rw [hstep]
        calc _ ≤ vecNorm _ + vecNorm (fun r => α_a * g_err r) := vecNorm_sub_le_sum _ _
          _ ≤ vecNorm (Δ t) + α_a * vecNorm g_err := by
              rw [vecNorm_smul, abs_of_pos hα_a_pos]; exact add_le_add (hI_G_nonexp (Δ t)) le_rfl
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hΔ_err_norm (Δ t)) hα_a_pos.le)
      calc vecNorm (Δ (t + 1)) + 1
          ≤ (1 + α_a * K_g * ε) * (vecNorm (Δ t) + 1) := by linarith
        _ ≤ Real.exp (α_a * K_g * ε) * (Real.exp ((t : ℝ) * (α_a * K_g * ε)) * (501 * Real.exp 7200)) :=
            mul_le_mul (by linarith only [Real.add_one_le_exp (α_a * K_g * ε)]) hprev
              (add_nonneg (vecNorm_nonneg _) (by norm_num)) (Real.exp_pos _).le
        _ = Real.exp (((t + 1 : ℕ) : ℝ) * (α_a * K_g * ε)) * (501 * Real.exp 7200) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hΔ_unif : ∀ t ≤ T₂, vecNorm (Δ t) + 1 ≤ M_b := fun t ht => by
    refine (hΔ_norm_le t ht).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
    have hT₂_ε : (T₂ : ℝ) * ε ≤ 768 := by
      have : (T₂ : ℝ) ≤ 3 * Real.log (d : ℝ) := by linarith only [hT₂_hi, hlog_ge_e20k, Real.add_one_le_exp (20000 : ℝ)]
      calc _ ≤ (3 * Real.log (d : ℝ)) * (256 / Real.log (d : ℝ)) := by
            rw [hε_eq]; exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = 768 := by field_simp [hlog_pos.ne']; ring
    calc (t : ℝ) * (α_a * K_g * ε) ≤ (T₂ : ℝ) * (α_a * K_g * ε) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
      _ = α_a * K_g * ((T₂ : ℝ) * ε) := by ring
      _ ≤ 768 * α_a * K_g := by nlinarith [show 0 ≤ α_a * K_g by positivity]
  -- Projection contraction along `p̂_+ = pp / ‖pp‖` and `p̂_- = pm / ‖pm‖`
  set herr : ℝ := α_a * K_g * ε * M_b
  have hproj_rec : ∀ (u : Fin m → ℝ) (lam : ℝ),
      vecNorm u = 1 → c_min ≤ lam → lam ≤ 1 / 2 →
      (∀ t, dotProduct (fun r => Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r +
        4 * fm * dotProduct (Δ t) pm * pm r)) u = (1 - lam) * dotProduct (Δ t) u) →
      ∀ t ≤ T₂, |dotProduct (Δ t) u| ≤ (1 - c_min) ^ t * M_b + herr / c_min := by
    intro u lam hu hlo hhi hact t
    have hc_pos : 0 < c_min := Real.exp_pos _
    have hc_le : c_min ≤ 1 / 2 := hlo.trans hhi
    induction t with
    | zero =>
      intro _; simp only [pow_zero, one_mul]
      have h0 : |dotProduct (Δ 0) u| ≤ M_b :=
        (dotProduct_le_vecNorm_mul (Δ 0) u).trans (by rw [hu, mul_one]; linarith only [hΔ_unif 0 (Nat.zero_le _)])
      linarith only [h0, div_nonneg (show 0 ≤ herr by positivity) hc_pos.le]
    | succ t ih =>
      intro ht1
      have hprev := ih (Nat.le_of_succ_le ht1)
      set g_err : Fin m → ℝ := fun k => (n : ℝ)⁻¹ * ∑ l : Fin n,
        (dotProduct (Δ t) (E (S l)) * Φ (S l) k + dotProduct (Δ t) (Φs (S l)) * E (S l) k +
         dotProduct bStar (E (S l)) * Φ (S l) k)
      have hdp : dotProduct (Δ (t + 1)) u = (1 - lam) * dotProduct (Δ t) u - α_a * dotProduct g_err u := by
        have hstep : Δ (t + 1) = fun r =>
            (Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r + 4 * fm * dotProduct (Δ t) pm * pm r)) -
            α_a * g_err r := funext fun r => hΔ_step t r
        rw [hstep, show dotProduct (fun r =>
            (Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r + 4 * fm * dotProduct (Δ t) pm * pm r)) -
            α_a * g_err r) u =
            dotProduct (fun r =>
              Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r + 4 * fm * dotProduct (Δ t) pm * pm r)) u -
            α_a * dotProduct g_err u by
          unfold dotProduct; simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum], hact t]
      have hg_bd : |α_a * dotProduct g_err u| ≤ herr := by
        rw [abs_mul, abs_of_pos hα_a_pos]
        calc α_a * |dotProduct g_err u| ≤ α_a * vecNorm g_err :=
              mul_le_mul_of_nonneg_left ((dotProduct_le_vecNorm_mul _ _).trans (by rw [hu, mul_one])) hα_a_pos.le
          _ ≤ α_a * (K_g * ε * (vecNorm (Δ t) + 1)) :=
              mul_le_mul_of_nonneg_left (hΔ_err_norm (Δ t)) hα_a_pos.le
          _ ≤ α_a * (K_g * ε * M_b) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΔ_unif t (Nat.le_of_succ_le ht1)) (by positivity)) hα_a_pos.le
          _ = herr := by ring
      rw [hdp]
      calc |(1 - lam) * dotProduct (Δ t) u - α_a * dotProduct g_err u|
          ≤ (1 - lam) * |dotProduct (Δ t) u| + |α_a * dotProduct g_err u| := by
            simpa [abs_mul, abs_of_nonneg (by linarith only [hhi] : 0 ≤ 1 - lam)] using abs_sub ((1 - lam) * dotProduct (Δ t) u) (α_a * dotProduct g_err u)
        _ ≤ (1 - c_min) * ((1 - c_min) ^ t * M_b + herr / c_min) + herr :=
            add_le_add (mul_le_mul (by linarith) hprev (abs_nonneg _) (by linarith)) hg_bd
        _ = (1 - c_min) ^ (t + 1) * M_b + herr / c_min := by
            rw [pow_succ]; field_simp [hc_pos.ne']; ring
  let up : Fin m → ℝ := fun r => (vecNorm pp)⁻¹ * pp r
  let um : Fin m → ℝ := fun r => (vecNorm pm)⁻¹ * pm r
  have hup_n : vecNorm up = 1 := by
    have hp : 0 < vecNorm pp := Real.sqrt_pos.mpr hpp_pos
    rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hum_n : vecNorm um = 1 := by
    have hm' : 0 < vecNorm pm := Real.sqrt_pos.mpr hpm_pos
    rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hm'), inv_mul_cancel₀ hm'.ne']
  have hΔp := hproj_rec up lam_p hup_n hlam_p_bd.1 hlam_p_bd.2 (fun t => by
    have h1 : dotProduct pp up = vecNorm pp := by
      simp only [up, dotProduct, mul_left_comm, ← Finset.mul_sum]
      change (vecNorm pp)⁻¹ * dotProduct pp pp = _
      rw [show dotProduct pp pp = vecNormSq pp by simp [dotProduct, vecNormSq, sq], ← vecNorm_sq pp]
      field_simp [(Real.sqrt_pos.mpr hpp_pos).ne']
    have h2 : dotProduct pm up = 0 := by
      simp only [up, dotProduct, mul_left_comm, ← Finset.mul_sum]
      change (vecNorm pp)⁻¹ * dotProduct pm pp = 0
      rw [dotProduct_comm pm pp, hpp_pm_orth, mul_zero]
    have h3 : dotProduct (Δ t) up = (vecNorm pp)⁻¹ * dotProduct (Δ t) pp := by
      simp only [up, dotProduct, mul_left_comm, ← Finset.mul_sum]
    rw [show dotProduct (fun r => Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r + 4 * fm * dotProduct (Δ t) pm * pm r)) up =
        dotProduct (Δ t) up - α_a * (4 * fp * dotProduct (Δ t) pp * dotProduct pp up +
          4 * fm * dotProduct (Δ t) pm * dotProduct pm up) by
      unfold dotProduct; simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]]
    have hp : 0 < vecNorm pp := Real.sqrt_pos.mpr hpp_pos
    rw [h1, h2, h3, show lam_p = 4 * α_a * fp * vecNormSq pp from rfl, ← vecNorm_sq pp]
    field_simp [hp.ne']; ring) T₂ (le_refl _)
  have hΔm := hproj_rec um lam_m hum_n hlam_m_bd.1 hlam_m_bd.2 (fun t => by
    have h1 : dotProduct pm um = vecNorm pm := by
      simp only [um, dotProduct, mul_left_comm, ← Finset.mul_sum]
      change (vecNorm pm)⁻¹ * dotProduct pm pm = _
      rw [show dotProduct pm pm = vecNormSq pm by simp [dotProduct, vecNormSq, sq], ← vecNorm_sq pm]
      field_simp [(Real.sqrt_pos.mpr hpm_pos).ne']
    have h2 : dotProduct pp um = 0 := by
      simp only [um, dotProduct, mul_left_comm, ← Finset.mul_sum]
      change (vecNorm pm)⁻¹ * dotProduct pp pm = 0
      rw [hpp_pm_orth, mul_zero]
    have h3 : dotProduct (Δ t) um = (vecNorm pm)⁻¹ * dotProduct (Δ t) pm := by
      simp only [um, dotProduct, mul_left_comm, ← Finset.mul_sum]
    rw [show dotProduct (fun r => Δ t r - α_a * (4 * fp * dotProduct (Δ t) pp * pp r + 4 * fm * dotProduct (Δ t) pm * pm r)) um =
        dotProduct (Δ t) um - α_a * (4 * fp * dotProduct (Δ t) pp * dotProduct pp um +
          4 * fm * dotProduct (Δ t) pm * dotProduct pm um) by
      unfold dotProduct; simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]]
    have hm' : 0 < vecNorm pm := Real.sqrt_pos.mpr hpm_pos
    rw [h1, h2, h3, show lam_m = 4 * α_a * fm * vecNormSq pm from rfl, ← vecNorm_sq pm]
    field_simp [hm'.ne']; ring) T₂ (le_refl _)
  -- Final population risk assembly: `R(f_{θ_T}) ≤ O(1 / log² d) ≤ 1 / log d`!
  have hlog_dom : (16 * (M_b ^ 2 * (80000 * Real.exp 7200 * 256 ^ 2) +
      (80 * Real.exp 3600) ^ 2 * (2 * (Real.exp 1 * M_b) + 2 * (α_a * K_g * 256 * M_b / c_min)) ^ 2)) ≤
      Real.log (d : ℝ) := by
    have hMb_le : M_b ≤ Real.exp (Real.exp 8500) := by
      simp only [M_b, α_a, K_g]
      have h1 : 768 * Real.exp (-7210) * Real.exp 15000 = 768 * Real.exp 7790 := by
        rw [mul_assoc, ← Real.exp_add]; norm_num
      rw [h1]
      have h2 : 768 * Real.exp 7790 + 7220 ≤ Real.exp 8500 := by
        have h768 : (768 : ℝ) ≤ Real.exp 10 := by linarith [he10_ge]
        have : 768 * Real.exp 7790 ≤ Real.exp 7800 := by
          calc _ ≤ Real.exp 10 * Real.exp 7790 := mul_le_mul_of_nonneg_right h768 (Real.exp_pos _).le
            _ = Real.exp 7800 := by rw [← Real.exp_add]; norm_num
        have : (7220 : ℝ) ≤ Real.exp 7800 := by linarith [Real.add_one_le_exp (7800 : ℝ)]
        calc 768 * Real.exp 7790 + 7220 ≤ 2 * Real.exp 7800 := by linarith
          _ ≤ Real.exp 700 * Real.exp 7800 := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (700 : ℝ)]) (Real.exp_pos _).le
          _ = Real.exp 8500 := by rw [← Real.exp_add]; norm_num
      calc Real.exp (768 * Real.exp 7790) * (501 * Real.exp 7200)
          ≤ Real.exp (768 * Real.exp 7790) * (Real.exp 20 * Real.exp 7200) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
              have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 10
              rw [← Real.exp_nat_mul] at h2; norm_num at h2
              linarith [Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 20)]) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (768 * Real.exp 7790 + 7220) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Real.exp 8500) := Real.exp_le_exp.mpr h2
    have he8500_le : Real.exp (4 * Real.exp 8500) ≤ Real.log (d : ℝ) := by
      refine (Real.exp_le_exp.mpr ?_).trans hlog_ge_ee10k
      calc 4 * Real.exp 8500 ≤ Real.exp 1500 * Real.exp 8500 :=
            mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1500 : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp 10000 := by rw [← Real.exp_add]; norm_num
    have hK1 : M_b ^ 2 * (80000 * Real.exp 7200 * 256 ^ 2) ≤ (1 / 32 : ℝ) * Real.exp (4 * Real.exp 8500) := by
      have hc : (32 * 80000 * 256 ^ 2 : ℝ) * Real.exp 7200 ≤ Real.exp (Real.exp 8500) := by
        calc _ ≤ Real.exp 1000 * Real.exp 7200 := mul_le_mul_of_nonneg_right (by
              have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 30
              rw [← Real.exp_nat_mul] at h2; norm_num at h2
              linarith [Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 1000)]) (Real.exp_pos _).le
          _ = Real.exp 8200 := by rw [← Real.exp_add]; norm_num
          _ ≤ Real.exp (Real.exp 8500) := Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (8500 : ℝ)])
      have hMb2 : M_b ^ 2 ≤ Real.exp (2 * Real.exp 8500) := by
        have := pow_le_pow_left₀ (by positivity) hMb_le 2
        rwa [← Real.exp_nat_mul] at this
      have he1 : (1 : ℝ) ≤ Real.exp (Real.exp 8500) := Real.one_le_exp (Real.exp_pos _).le
      calc _ = (1 / 32 : ℝ) * (M_b ^ 2 * ((32 * 80000 * 256 ^ 2 : ℝ) * Real.exp 7200)) := by ring
        _ ≤ (1 / 32 : ℝ) * (Real.exp (2 * Real.exp 8500) * Real.exp (Real.exp 8500)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hMb2 hc (by positivity) (by positivity)) (by norm_num)
        _ = (1 / 32 : ℝ) * Real.exp (3 * Real.exp 8500) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Real.exp_pos 8500])) (by norm_num)
    have hK2 : (80 * Real.exp 3600) ^ 2 * (2 * (Real.exp 1 * M_b) + 2 * (α_a * K_g * 256 * M_b / c_min)) ^ 2 ≤
        (1 / 32 : ℝ) * Real.exp (4 * Real.exp 8500) := by
      have hfac : α_a * K_g * 256 / c_min ≤ Real.exp 23000 := by
        simp only [α_a, K_g, c_min]
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg,
          show Real.exp (-7210) * Real.exp 15000 * 256 * Real.exp 14420 =
            256 * (Real.exp (-7210) * Real.exp 15000 * Real.exp 14420) by ring,
          ← Real.exp_add, ← Real.exp_add]
        calc 256 * Real.exp (-7210 + 15000 + 14420) ≤ Real.exp 790 * Real.exp 22210 := by
              norm_num; exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (790 : ℝ)]) (Real.exp_pos _).le
          _ = Real.exp 23000 := by rw [← Real.exp_add]; norm_num
      have hbr : 2 * (Real.exp 1 * M_b) + 2 * (α_a * K_g * 256 * M_b / c_min) ≤ 4 * Real.exp 23000 * M_b := by
        have h1 : Real.exp 1 ≤ Real.exp 23000 := Real.exp_le_exp.mpr (by norm_num)
        have h2 : α_a * K_g * 256 * M_b / c_min = (α_a * K_g * 256 / c_min) * M_b := by ring
        rw [h2]; nlinarith [show 0 ≤ M_b by positivity]
      have hsq : (80 * Real.exp 3600) ^ 2 * (4 * Real.exp 23000 * M_b) ^ 2 ≤
          (1 / 32 : ℝ) * Real.exp (4 * Real.exp 8500) := by
        have hc : (32 * 80 ^ 2 * 4 ^ 2 : ℝ) * Real.exp 53200 ≤ Real.exp (Real.exp 8500) := by
          have he500 : (32 * 80 ^ 2 * 4 ^ 2 : ℝ) ≤ Real.exp 500 := by
            have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 20
            rw [← Real.exp_nat_mul] at h2; norm_num at h2
            linarith [Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 500)]
          have h54k : (53700 : ℝ) ≤ Real.exp 8500 := by
            have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 20
            rw [← Real.exp_nat_mul] at h2; norm_num at h2
            linarith [Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 8500)]
          calc _ ≤ Real.exp 500 * Real.exp 53200 := mul_le_mul_of_nonneg_right he500 (Real.exp_pos _).le
            _ = Real.exp 53700 := by rw [← Real.exp_add]; norm_num
            _ ≤ Real.exp (Real.exp 8500) := Real.exp_le_exp.mpr h54k
        have hMb2 : M_b ^ 2 ≤ Real.exp (2 * Real.exp 8500) := by
          have := pow_le_pow_left₀ (by positivity) hMb_le 2
          rwa [← Real.exp_nat_mul] at this
        calc (80 * Real.exp 3600) ^ 2 * (4 * Real.exp 23000 * M_b) ^ 2
            = (1 / 32 : ℝ) * (M_b ^ 2 * ((32 * 80 ^ 2 * 4 ^ 2 : ℝ) * Real.exp 53200)) := by
              have he : Real.exp 3600 ^ 2 * Real.exp 23000 ^ 2 = Real.exp 53200 := by
                rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
              calc _ = (1 / 32 : ℝ) * (M_b ^ 2 * ((32 * 80 ^ 2 * 4 ^ 2 : ℝ) * (Real.exp 3600 ^ 2 * Real.exp 23000 ^ 2))) := by ring
                _ = _ := by rw [he]
          _ ≤ (1 / 32 : ℝ) * (Real.exp (2 * Real.exp 8500) * Real.exp (Real.exp 8500)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hMb2 hc (by positivity) (by positivity)) (by norm_num)
          _ = (1 / 32 : ℝ) * Real.exp (3 * Real.exp 8500) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Real.exp_pos 8500])) (by norm_num)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbr 2) (by positivity)).trans hsq
    linarith
  have hdec_pow : (1 - c_min) ^ T₂ ≤ Real.exp 1 * (Real.log (d : ℝ))⁻¹ := by
    have hc_log : 1 ≤ 2 * c_min * Real.log (d : ℝ) := by
      have : Real.exp 15000 ≤ Real.log (d : ℝ) :=
        (Real.exp_le_exp.mpr (by linarith [he10_ge])).trans hlog_ge
      calc (1 : ℝ) = Real.exp (-14420) * Real.exp 14420 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ 2 * c_min * Real.log (d : ℝ) := by
            simp only [c_min]
            have : Real.exp 14420 ≤ Real.log (d : ℝ) := (Real.exp_le_exp.mpr (by norm_num)).trans this
            nlinarith [Real.exp_pos (-14420)]
    have hloglog : Real.log (Real.log (d : ℝ)) ≤ 2 * c_min * Real.log (d : ℝ) - c_min := by
      -- Actually `log(log d) ≤ 14420 + c_min log d - 1`, and `14420 ≤ c_min log d - c_min` since `log d ≥ e^{20000}`!
      have hx : 0 < c_min * Real.log (d : ℝ) := mul_pos (Real.exp_pos _) hlog_pos
      have h2 := Real.log_le_sub_one_of_pos hx
      rw [Real.log_mul (Real.exp_pos _).ne' hlog_pos.ne', Real.log_exp] at h2
      have h3 : (14420 : ℝ) ≤ c_min * Real.log (d : ℝ) := by
        have h15 : Real.exp 20000 ≤ Real.log (d : ℝ) := hlog_ge_e20k
        calc (14420 : ℝ) ≤ Real.exp 5580 := by linarith only [he10_ge, Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 5580)]
          _ = Real.exp (-14420) * Real.exp 20000 := by rw [← Real.exp_add]; norm_num
          _ ≤ c_min * Real.log (d : ℝ) := mul_le_mul_of_nonneg_left h15 (Real.exp_pos _).le
      have hc1 : c_min ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith only [h2, h3, hc1, hlog_pos]
    calc (1 - c_min) ^ T₂
        ≤ (Real.exp (-c_min)) ^ T₂ := pow_le_pow_left₀ (by linarith only [hlam_p_bd.1, hlam_p_bd.2])
            (by linarith only [Real.add_one_le_exp (-c_min)]) T₂
      _ = Real.exp (-(T₂ : ℝ) * c_min) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (1 - Real.log (Real.log (d : ℝ))) := Real.exp_le_exp.mpr (by
            have hTmul : 2 * c_min * Real.log (d : ℝ) - c_min ≤ (T₂ : ℝ) * c_min := by
              calc 2 * c_min * Real.log (d : ℝ) - c_min
                  = (2 * Real.log (d : ℝ) - 1) * c_min := by ring
                _ ≤ (T₂ : ℝ) * c_min := mul_le_mul_of_nonneg_right hT₂_lo (Real.exp_pos _).le
            linarith only [hTmul, hloglog])
      _ = Real.exp 1 * (Real.log (d : ℝ))⁻¹ := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hlog_pos]
  -- Assemble `bExp_x [(netEval a_{T₂} W₁ x - y(x))²] ≤ 1 / log d`
  -- tight `2 M_b` bound below
  have hbT_norm2 : vecNorm (b_traj T₂) ≤ 2 * M_b := by
    have h1 := vecNorm_add_le (Δ T₂) bStar
    have hsum : (fun r => Δ T₂ r + bStar r) = b_traj T₂ := funext fun r => by simp [Δ]
    rw [hsum] at h1
    have hM_ge : 501 * Real.exp 7200 ≤ M_b :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
    linarith only [h1, hbStar_norm, hΔ_unif T₂ (le_refl _), hM_ge, Real.exp_pos 7200]
  have hpt_risk : ∀ x : Fin d → Bool,
      (netEval (phase2Traj S p q W₁ a₀ T₂) W₁ x - walsh {p, q} x) ^ 2 ≤
        2 * (vecNormSq (b_traj T₂) * vecNormSq (E x)) +
        2 * (dotProduct (Δ T₂) (Φs x)) ^ 2 := fun x => by
    rw [hb_net T₂ x, ← hbStar_fit x]
    have hsp : dotProduct (b_traj T₂) (Φ x) - dotProduct bStar (Φs x) =
        dotProduct (b_traj T₂) (E x) + dotProduct (Δ T₂) (Φs x) := by
      unfold dotProduct Δ E; simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsp]
    have hcs : dotProduct (b_traj T₂) (E x) ^ 2 ≤ vecNormSq (b_traj T₂) * vecNormSq (E x) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (dotProduct_le_vecNorm_mul (b_traj T₂) (E x)) 2
      rwa [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq] at h
    nlinarith only [hcs, sq_nonneg (dotProduct (b_traj T₂) (E x) - dotProduct (Δ T₂) (Φs x))]
  have hterm2_pt : ∀ x : Fin d → Bool,
      (dotProduct (Δ T₂) (Φs x)) ^ 2 ≤
        ((80 * Real.exp 3600) * (2 * (Real.exp 1 * M_b) +
          2 * (α_a * K_g * 256 * M_b / c_min)) * (Real.log (d : ℝ))⁻¹) ^ 2 := fun x => by
    have hpp_n : vecNorm pp ≤ 18 * Real.exp 3600 := by
      unfold vecNorm; calc Real.sqrt (vecNormSq pp) ≤ Real.sqrt ((18 * Real.exp 3600) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; exact hpp_norm_hi)
        _ = 18 * Real.exp 3600 := Real.sqrt_sq (by positivity)
    have hpm_n : vecNorm pm ≤ 18 * Real.exp 3600 := by
      unfold vecNorm; calc Real.sqrt (vecNormSq pm) ≤ Real.sqrt ((18 * Real.exp 3600) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; exact hpm_norm_hi)
        _ = 18 * Real.exp 3600 := Real.sqrt_sq (by positivity)
    have hdp_eq : dotProduct (Δ T₂) (Φs x) =
        (1 + walsh {p, q} x) * (vecNorm pp * dotProduct (Δ T₂) up) +
        (1 - walsh {p, q} x) * (vecNorm pm * dotProduct (Δ T₂) um) := by
      have hp1 : vecNorm pp * dotProduct (Δ T₂) up = dotProduct (Δ T₂) pp := by
        have hp_pos : 0 < vecNorm pp := Real.sqrt_pos.mpr hpp_pos
        rw [show dotProduct (Δ T₂) up = (vecNorm pp)⁻¹ * dotProduct (Δ T₂) pp by
          unfold dotProduct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by dsimp only [up]; ring,
          ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      have hm1 : vecNorm pm * dotProduct (Δ T₂) um = dotProduct (Δ T₂) pm := by
        have hm_pos' : 0 < vecNorm pm := Real.sqrt_pos.mpr hpm_pos
        rw [show dotProduct (Δ T₂) um = (vecNorm pm)⁻¹ * dotProduct (Δ T₂) pm by
          unfold dotProduct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by dsimp only [um]; ring,
          ← mul_assoc, mul_inv_cancel₀ hm_pos'.ne', one_mul]
      rw [hp1, hm1]; unfold dotProduct
      conv_lhs => arg 2; ext r; rw [hΦs_decomp x r]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    have hval : walsh {p, q} x = 1 ∨ walsh {p, q} x = -1 := by
      rw [walsh, Finset.prod_pair hpq]; cases x p <;> cases x q <;> simp [sgnB]
    have hM_nn : 0 ≤ M_b := by positivity
    have hdec_M : (1 - c_min) ^ T₂ * M_b ≤ Real.exp 1 * M_b * (Real.log (d : ℝ))⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hdec_pow hM_nn
      calc (1 - c_min) ^ T₂ * M_b ≤ Real.exp 1 * (Real.log (d : ℝ))⁻¹ * M_b := h1
        _ = Real.exp 1 * M_b * (Real.log (d : ℝ))⁻¹ := by ring
    have herr_eq : herr / c_min = (α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by
      simp only [herr, hε_eq]; ring
    have hbound : |dotProduct (Δ T₂) up| ≤
        (Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by
      calc |dotProduct (Δ T₂) up|
          ≤ (1 - c_min) ^ T₂ * M_b + herr / c_min := hΔp
        _ ≤ Real.exp 1 * M_b * (Real.log (d : ℝ))⁻¹ +
            (α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by
            rw [herr_eq]; linarith only [hdec_M]
        _ = (Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by ring
    have hbound_m : |dotProduct (Δ T₂) um| ≤
        (Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by
      calc |dotProduct (Δ T₂) um|
          ≤ (1 - c_min) ^ T₂ * M_b + herr / c_min := hΔm
        _ ≤ Real.exp 1 * M_b * (Real.log (d : ℝ))⁻¹ +
            (α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by
            rw [herr_eq]; linarith only [hdec_M]
        _ = (Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by ring
    have hB_nn : 0 ≤ (Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹ := by
      positivity
    have habs : |dotProduct (Δ T₂) (Φs x)| ≤
        (80 * Real.exp 3600) * (2 * (Real.exp 1 * M_b) +
          2 * (α_a * K_g * 256 * M_b / c_min)) * (Real.log (d : ℝ))⁻¹ := by
      rw [hdp_eq]
      rcases hval with h1 | h1 <;> rw [h1] <;> norm_num [abs_mul, abs_of_nonneg (vecNorm_nonneg _)]
      · have hm := mul_le_mul hpp_n hbound (abs_nonneg _) (by positivity)
        have hstep : 0 ≤ Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹) :=
          mul_nonneg (Real.exp_pos _).le hB_nn
        calc 2 * (vecNorm pp * |dotProduct (Δ T₂) up|)
            ≤ 2 * (18 * Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹)) := by
              linarith only [hm]
          _ = 36 * (Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹)) := by ring
          _ ≤ 160 * (Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹)) := by
              linarith only [hstep]
          _ = (80 * Real.exp 3600) * (2 * (Real.exp 1 * M_b) +
                2 * (α_a * K_g * 256 * M_b / c_min)) * (Real.log (d : ℝ))⁻¹ := by ring
      · have hm := mul_le_mul hpm_n hbound_m (abs_nonneg _) (by positivity)
        have hstep : 0 ≤ Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹) :=
          mul_nonneg (Real.exp_pos _).le hB_nn
        calc 2 * (vecNorm pm * |dotProduct (Δ T₂) um|)
            ≤ 2 * (18 * Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹)) := by
              linarith only [hm]
          _ = 36 * (Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹)) := by ring
          _ ≤ 160 * (Real.exp 3600 * ((Real.exp 1 * M_b + α_a * K_g * 256 * M_b / c_min) * (Real.log (d : ℝ))⁻¹)) := by
              linarith only [hstep]
          _ = (80 * Real.exp 3600) * (2 * (Real.exp 1 * M_b) +
                2 * (α_a * K_g * 256 * M_b / c_min)) * (Real.log (d : ℝ))⁻¹ := by ring
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
  -- Finish: `bExp ≤ (16 * (...) / (log d)²) ≤ 1 / log d`!
  have hbT_sq : vecNormSq (b_traj T₂) ≤ 4 * M_b ^ 2 := by
    have h := pow_le_pow_left₀ (vecNorm_nonneg _) hbT_norm2 2
    rw [vecNorm_sq] at h; linarith only [h]
  calc bExp (fun x => (netEval (phase2Traj S p q W₁ a₀ T₂) W₁ x - walsh {p, q} x) ^ 2)
      ≤ bExp (fun x => 2 * (vecNormSq (b_traj T₂) * vecNormSq (E x)) +
          2 * ((80 * Real.exp 3600) * (2 * (Real.exp 1 * M_b) +
            2 * (α_a * K_g * 256 * M_b / c_min)) * (Real.log (d : ℝ))⁻¹) ^ 2) :=
        bExp_mono fun x => (hpt_risk x).trans (by linarith only [hterm2_pt x])
    _ = 2 * vecNormSq (b_traj T₂) * bExp (fun x => vecNormSq (E x)) +
        2 * ((80 * Real.exp 3600) * (2 * (Real.exp 1 * M_b) +
          2 * (α_a * K_g * 256 * M_b / c_min)) * (Real.log (d : ℝ))⁻¹) ^ 2 := by
        simp_rw [← mul_assoc]; rw [bExp_add, bExp_smul, bExp_smul, bExp_const]
    _ ≤ 2 * (4 * M_b ^ 2) * (80000 * Real.exp 7200 * ε ^ 2) +
        2 * ((80 * Real.exp 3600) * (2 * (Real.exp 1 * M_b) +
          2 * (α_a * K_g * 256 * M_b / c_min)) * (Real.log (d : ℝ))⁻¹) ^ 2 := by
        exact add_le_add (mul_le_mul (by linarith only [hbT_sq]) hE_pop_sq
          (bExp_nonneg fun _ => vecNormSq_nonneg _)
          (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg M_b)))) le_rfl
    _ = (8 * (M_b ^ 2 * (80000 * Real.exp 7200 * 256 ^ 2)) +
        2 * ((80 * Real.exp 3600) ^ 2 * (2 * (Real.exp 1 * M_b) +
          2 * (α_a * K_g * 256 * M_b / c_min)) ^ 2)) * (Real.log (d : ℝ))⁻¹ ^ 2 := by
        rw [hε_eq]; field_simp [hlog_pos.ne']; ring
    _ ≤ Real.log (d : ℝ) * (Real.log (d : ℝ))⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hlog_dom,
          show 0 ≤ M_b ^ 2 * (80000 * Real.exp 7200 * 256 ^ 2) by positivity,
          show 0 ≤ (80 * Real.exp 3600) ^ 2 * (2 * (Real.exp 1 * M_b) + 2 * (α_a * K_g * 256 * M_b / c_min)) ^ 2 by positivity])
          (by positivity)
    _ = (Real.log (d : ℝ))⁻¹ := by field_simp [hlog_pos.ne']

/-! ### Part 10 (Stage 2): Joint End-to-End High-Probability XOR Separation Theorem & Witness -/

/-- Helper: uniform probability on a finite product space `S × z` splits as average over `S`
of the uniform probability over `z`. -/
private lemma card_filter_prod_le_of_forall {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : α → β → Prop) [DecidablePred fun x : α × β => P x.1 x.2]
    [∀ a, DecidablePred (P a)] {B : ℝ}
    (h : ∀ a : α, ((Finset.univ.filter (P a)).card : ℝ) / (Fintype.card β : ℝ) ≤ B) :
    ((Finset.univ.filter (fun x : α × β => P x.1 x.2)).card : ℝ) /
      (Fintype.card (α × β) : ℝ) ≤ B := by
  have hB0 : 0 ≤ B := by
    have ha := Classical.arbitrary α
    exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (h ha)
  by_cases hb0 : Fintype.card β = 0
  · simp [Fintype.card_prod, hb0, hB0]
  have hsum : ((Finset.univ.filter (fun x : α × β => P x.1 x.2)).card : ℝ) =
      ∑ a : α, ((Finset.univ.filter (P a)).card : ℝ) := by
    have : (Finset.univ.filter (fun x : α × β => P x.1 x.2)).card =
        ∑ a : α, (Finset.univ.filter (P a)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
    exact_mod_cast this
  rw [hsum, Fintype.card_prod, Nat.cast_mul]
  have hbd : ∑ a : α, ((Finset.univ.filter (P a)).card : ℝ) ≤
      ∑ _a : α, B * (Fintype.card β : ℝ) :=
    Finset.sum_le_sum fun a _ => (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb0)).mp (h a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbd
  have ha0 : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hpos : 0 < (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ha0) (by exact_mod_cast Nat.pos_of_ne_zero hb0)
  rw [div_le_iff₀ hpos]; linarith

open Classical in
set_option maxHeartbeats 6000000 in
/-- **Flagship Theorem (`d35_stage2_xor_separation`) — End-to-End Finite-Sample Nonlinear XOR
Separation Beyond the Initial Tangent Class**:
For ALL sufficiently large `d`, with `m = ⌈8 log d⌉₊`, `n = ⌈d log² d⌉₊`, `T = ⌈12 log d⌉₊`
(split `T₁ = ⌈10 log d⌉₊`, `T₂ = T - T₁`), any distinct pair `p ≠ q : Fin d`, and the
coordinate-exchangeable initialization `θ₀ = d35InitEmbed d m z` under the joint uniform law
on `(S, z) ∈ ({±1}^d)^n × Ω_init`:
with probability at least `1 - d^{-1/4}`, the 2-phase reused-sample full-batch GD trajectory
`θ_T = d35FullTraj S p q T₁ T₂ θ₀.1 θ₀.2` achieves population XOR risk `≤ 1 / log d`,
while **every** predictor `g` in the entire initial affine tangent space `T₀(θ₀)` has
population XOR risk `≥ 1 - 1 / log d`! -/
theorem d35_stage2_xor_separation :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (p q : Fin d), p ≠ q →
      let m := ⌈8 * Real.log (d : ℝ)⌉₊
      let n := ⌈(d : ℝ) * (Real.log (d : ℝ)) ^ 2⌉₊
      let T := ⌈12 * Real.log (d : ℝ)⌉₊
      let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
      let T₂ := T - T₁
      let Ω_S := Fin n → Fin d → Bool
      let Ω_z := (Fin m → Bool) × (Fin m → Fin d → Bool)
      let bad : Set (Ω_S × Ω_z) := {sz |
        ¬(let θ₀ := d35InitEmbed d m sz.2
          let θT := d35FullTraj sz.1 p q T₁ T₂ θ₀.1 θ₀.2
          bExp (fun x => (netEval θT.1 θT.2 x - walsh {p, q} x) ^ 2) ≤ (Real.log (d : ℝ))⁻¹ ∧
          ∀ g : (Fin d → Bool) → ℝ,
            toL2 g ∈ initTangentSubspace gatedTanh θ₀ →
            1 - (Real.log (d : ℝ))⁻¹ ≤ bExp (fun x => (g x - walsh {p, q} x) ^ 2))}
      (((Finset.univ.filter (fun sz : Ω_S × Ω_z => sz ∈ bad)).card : ℝ) /
        (Fintype.card (Ω_S × Ω_z) : ℝ)) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
  refine ⟨Nat.ceil (Real.exp (Real.exp (Real.exp 10000))), ?_⟩
  intro d hd p q hpq m n T T₁ T₂ Ω_S Ω_z bad
  classical
  have hd_large : Real.exp (Real.exp (Real.exp 10000)) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hd_large
  have he10_ge : (20000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 10
    rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
  have hlog_ge_ee10k : Real.exp (Real.exp 10000) ≤ Real.log (d : ℝ) := by
    calc Real.exp (Real.exp 10000) = Real.log (Real.exp (Real.exp (Real.exp 10000))) := (Real.log_exp _).symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (Real.exp_pos _) hd_large
  have hlog_ge : Real.exp (Real.exp 10) ≤ Real.log (d : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 10000))).trans hlog_ge_ee10k
  have hlog_ge_e20k : Real.exp 20000 ≤ Real.log (d : ℝ) :=
    (Real.exp_le_exp.mpr he10_ge).trans hlog_ge
  have hlog_ge_20k : (20000 : ℝ) ≤ Real.log (d : ℝ) :=
    (by linarith [Real.add_one_le_exp (20000 : ℝ)] : (20000 : ℝ) ≤ Real.exp 20000).trans hlog_ge_e20k
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have hd_e20k : Real.exp 20000 ≤ (d : ℝ) := by
    have h1 : (20000 : ℝ) ≤ Real.exp (Real.exp 10) := by
      linarith only [Real.add_one_le_exp (20000 : ℝ), Real.exp_le_exp.mpr he10_ge]
    have h2 : Real.exp (Real.exp 10) ≤ Real.exp (Real.exp 10000) :=
      Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 10000))
    exact (Real.exp_le_exp.mpr (h1.trans h2)).trans hd_large
  have hd_ge_1216_4 : 1216 ^ 4 ≤ d := by
    have : ((1216 : ℝ) ^ 4) ≤ Real.exp 20000 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 30
      rw [← Real.exp_nat_mul] at h2; norm_num at h2
      linarith [Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 20000)]
    exact_mod_cast (this.trans hd_e20k)
  have hm_lo : 8 * Real.log (d : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_hi : (m : ℝ) ≤ 9 * Real.log (d : ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * Real.log (d : ℝ))).le; linarith
  have hm_ge1 : 1 ≤ m := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  have hn_lo : (d : ℝ) * (Real.log (d : ℝ)) ^ 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hn_hi : (n : ℝ) ≤ 2 * (d : ℝ) * (Real.log (d : ℝ)) ^ 2 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (d : ℝ) * (Real.log (d : ℝ)) ^ 2)).le
    have h2 : (1 : ℝ) ≤ (d : ℝ) * (Real.log (d : ℝ)) ^ 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
      nlinarith
    linarith
  have hn_ge1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
    exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (n : ℝ))
  have hT₁_le_T : T₁ ≤ T := Nat.ceil_mono (by linarith)
  have hT₂_lo : 2 * Real.log (d : ℝ) - 1 ≤ (T₂ : ℝ) := by
    have h1 : 12 * Real.log (d : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
    have h2 : (T₁ : ℝ) ≤ 10 * Real.log (d : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hsub : (T₂ : ℝ) = (T : ℝ) - (T₁ : ℝ) := Nat.cast_sub hT₁_le_T
    linarith
  have hT₂_hi : (T₂ : ℝ) ≤ 2 * Real.log (d : ℝ) + 1 := by
    have h1 : (T : ℝ) ≤ 12 * Real.log (d : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 10 * Real.log (d : ℝ) ≤ (T₁ : ℝ) := Nat.le_ceil _
    have hsub : (T₂ : ℝ) = (T : ℝ) - (T₁ : ℝ) := Nat.cast_sub hT₁_le_T
    linarith
  set ε : ℝ := 256 / Real.log (d : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le_1e3 : ε ≤ 1 / 1000 := by
    rw [show ε = 256 / Real.log (d : ℝ) from rfl, div_le_iff₀ hlog_pos]
    have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20000) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have hε_le_256 : ε ≤ 256 := hε_le_1e3.trans (by norm_num)
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlog_sqrt_eps : 36 * Real.sqrt (Real.log (d : ℝ)) * ε ≤ 1 / 4 := by
    have h1 : 36 * Real.sqrt (Real.log (d : ℝ)) * ε = 9216 / Real.sqrt (Real.log (d : ℝ)) := by
      simp only [ε]; field_simp [(Real.sqrt_pos.mpr hlog_pos).ne']
      rw [Real.sq_sqrt hlog_pos.le]; ring
    rw [h1, div_le_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
    have hsq : 36864 ≤ Real.sqrt (Real.log (d : ℝ)) := by
      have : (36864 : ℝ) ^ 2 ≤ Real.exp 20000 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 30
        rw [← Real.exp_nat_mul] at h2; norm_num at h2
        linarith [Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 20000)]
      calc (36864 : ℝ) = Real.sqrt (36864 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (Real.log (d : ℝ)) := Real.sqrt_le_sqrt (this.trans hlog_ge_e20k)
    linarith
  have hd_n_tiny : 6 * (d : ℝ) / (n : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by exact_mod_cast hn_ge1 : (0 : ℝ) < n)]
    have hlog2 : (24 : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith [hlog_ge_20k]
    have : 24 * (d : ℝ) ≤ (d : ℝ) * (Real.log (d : ℝ)) ^ 2 := by nlinarith
    linarith
  have hdn_le_eps : (d : ℝ) / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast hn_ge1 : (0 : ℝ) < n)]
    have h1 : (d : ℝ) ≤ ε * ((d : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
      simp only [ε]
      calc (d : ℝ) ≤ (256 * Real.log (d : ℝ)) * (d : ℝ) := by nlinarith
        _ = (256 / Real.log (d : ℝ)) * ((d : ℝ) * (Real.log (d : ℝ)) ^ 2) := by
            field_simp [hlog_pos.ne']
    exact h1.trans (mul_le_mul_of_nonneg_left hn_lo hε_pos.le)
  -- Helper: canonical aligned eigenvectors for any symmetric `M` with `‖M - E_{pq}‖ ≤ η < 1/4`
  have hpick_eig : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (η : ℝ),
      0 ≤ η → η < 1 / 4 →
      (∀ u : Fin d → ℝ, vecNormSq ((M - targetMat p q).mulVec u) ≤ η ^ 2 * vecNormSq u) →
      ∃ (vp vm : Fin d → ℝ) (lp lm : ℝ),
        M.mulVec vp = (fun j => lp * vp j) ∧ M.mulVec vm = (fun j => lm * vm j) ∧
        vecNormSq vp = 1 ∧ vecNormSq vm = 1 ∧
        |lp - 1| ≤ η ∧ |lm + 1| ≤ η ∧
        vecNorm (fun j => vp j - sigVec p q 1 j) ≤ 3 * η ∧
        vecNorm (fun j => vm j - sigVec p q (-1) j) ≤ 3 * η := by
    intro M hM η hη0 hη1 hp
    obtain ⟨kp, km, sp, sm, _, hsp, hsm, hlp, hlm, hdp, hdm, _⟩ :=
      targetMat_symm_perturbation_spectrum hpq hM hη0 hη1 hp
    have hsp2 : sp ^ 2 = 1 := by rcases hsp with rfl | rfl <;> norm_num
    have hsm2 : sm ^ 2 = 1 := by rcases hsm with rfl | rfl <;> norm_num
    have hbn : ∀ k : Fin d, vecNormSq (hM.eigenvectorBasis k) = 1 := fun k => by
      have hsq : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      exact (Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]).symm.trans hsq
    refine ⟨fun j => sp * hM.eigenvectorBasis kp j, fun j => sm * hM.eigenvectorBasis km j,
      hM.eigenvalues kp, hM.eigenvalues km, ?_, ?_, ?_, ?_, hlp, hlm, hdp, hdm⟩
    · funext j; simp only [Matrix.mulVec, dotProduct, mul_left_comm, ← Finset.mul_sum]
      have := congrFun (hM.mulVec_eigenvectorBasis kp) j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [this]
    · funext j; simp only [Matrix.mulVec, dotProduct, mul_left_comm, ← Finset.mul_sum]
      have := congrFun (hM.mulVec_eigenvectorBasis km) j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [this]
    · unfold vecNormSq; simp_rw [mul_pow, hsp2, one_mul]; exact hbn kp
    · unfold vecNormSq; simp_rw [mul_pow, hsm2, one_mul]; exact hbn km
  -- Pure LOO matrix `MlooOf S i` (depends ONLY on `S` at indices `l ≠ i`!)
  let MlooOf : Ω_S → Fin n → Matrix (Fin d) (Fin d) ℝ := fun S i a b =>
    (n : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i, walsh {p, q} (S l) * sgnB (S l a) * sgnB (S l b)
  let Mloo_herm : ∀ S i, (MlooOf S i).IsHermitian := fun S i => by
    ext a b; simp only [Matrix.conjTranspose_apply, star_trivial, MlooOf]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  let isGoodLoo : Ω_S → Fin n → Prop := fun S i =>
    ∀ u : Fin d → ℝ, vecNormSq ((MlooOf S i - targetMat p q).mulVec u) ≤ (2 * ε) ^ 2 * vecNormSq u
  let looVp : Ω_S → Fin n → Fin d → ℝ := fun S i =>
    if h : isGoodLoo S i then
      (hpick_eig (MlooOf S i) (Mloo_herm S i) (2 * ε) (by positivity) (by linarith) h).choose
    else sigVec p q 1
  let looVm : Ω_S → Fin n → Fin d → ℝ := fun S i =>
    if h : isGoodLoo S i then
      (hpick_eig (MlooOf S i) (Mloo_herm S i) (2 * ε) (by positivity) (by linarith) h).choose_spec.choose
    else sigVec p q (-1)
  have hloo_dv_norm : ∀ S i,
      vecNorm (fun j => looVp S i j - sigVec p q 1 j) ≤ 6 * ε ∧
      vecNorm (fun j => looVm S i j - sigVec p q (-1) j) ≤ 6 * ε := fun S i => by
    by_cases h : isGoodLoo S i
    · simp only [looVp, looVm, dif_pos h]
      obtain ⟨_, _, _, _, _, _, hdp, hdm⟩ :=
        (hpick_eig (MlooOf S i) (Mloo_herm S i) (2 * ε) (by positivity) (by linarith) h).choose_spec.choose_spec.choose_spec.choose_spec
      exact ⟨by linarith, by linarith⟩
    · simp [looVp, looVm, dif_neg h, vecNorm, vecNormSq]; positivity
  -- Helper: measure of bad event via finite union bound
  have hcard_S : (Fintype.card Ω_S : ℝ) = ((2 : ℝ) ^ d) ^ n := by
    simp [Ω_S, Fintype.card_pi, Fintype.card_bool]
  have hcard_z : (Fintype.card Ω_z : ℝ) = (2 : ℝ) ^ m * ((2 : ℝ) ^ d) ^ m := by
    simp [Ω_z, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
  -- Define the 6 concrete bad events on `Ω_S × Ω_z`
  let E1 : Ω_S × Ω_z → Prop := fun sz =>
    ∃ g : (Fin d → Bool) → ℝ,
      toL2 g ∈ initTangentSubspace gatedTanh (d35InitEmbed d m sz.2) ∧
      bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹
  let E2 : Ω_S × Ω_z → Prop := fun sz =>
    ((Finset.univ.filter (fun r : Fin m => sz.2.1 r = false)).card : ℝ) < (m : ℝ) / 4 ∨
    (3 * (m : ℝ)) / 4 < ((Finset.univ.filter (fun r : Fin m => sz.2.1 r = false)).card : ℝ) ∨
    ((Finset.univ.filter (fun r : Fin m => sz.2.1 r = false ∧ sz.2.2 r p = sz.2.2 r q)).card : ℝ) < (m : ℝ) / 16 ∨
    ((Finset.univ.filter (fun r : Fin m => sz.2.1 r = true ∧ sz.2.2 r p ≠ sz.2.2 r q)).card : ℝ) < (m : ℝ) / 16
  let E3 : Ω_S × Ω_z → Prop := fun sz =>
    (∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) sz.1 - 1).mulVec u)) ∨
    (∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
      vecNormSq ((TheoryLab.Support.empQuadMat (walsh {p, q}) sz.1 - targetMat p q).mulVec u))
  let E4 : Ω_S × Ω_z → Prop := fun sz =>
    ε < |(n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (sz.1 l)|
  let E5 : Ω_S × Ω_z → Prop := fun sz =>
    ∃ i : Fin n,
      6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
        |dotProduct (fun j => looVp sz.1 i j - sigVec p q 1 j) (xVec (sz.1 i))| ∨
      6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
        |dotProduct (fun j => looVm sz.1 i j - sigVec p q (-1) j) (xVec (sz.1 i))|
  let isGoodM : Ω_S → Prop := fun S =>
    ∀ u : Fin d → ℝ, vecNormSq ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u) ≤
      ε ^ 2 * vecNormSq u
  -- Wait: for E6 use the canonical `fullVp S`, `fullVm S` chosen deterministically from `S` only!
  let fullSpec : ∀ S (h : isGoodM S), _ := fun S h =>
    targetMat_symm_perturbation_spectrum hpq (d35_empQuadMat_isHermitian (walsh {p, q}) S)
      hε_pos.le (by linarith) h
  let fullKpos : Ω_S → Fin d := fun S => if h : isGoodM S then (fullSpec S h).choose else p
  let fullKneg : Ω_S → Fin d := fun S => if h : isGoodM S then (fullSpec S h).choose_spec.choose else q
  let fullSpos : Ω_S → ℝ := fun S => if h : isGoodM S then (fullSpec S h).choose_spec.choose_spec.choose else 1
  let fullSneg : Ω_S → ℝ := fun S => if h : isGoodM S then (fullSpec S h).choose_spec.choose_spec.choose_spec.choose else 1
  let fullVp : Ω_S → Fin d → ℝ := fun S j =>
    fullSpos S * (d35_empQuadMat_isHermitian (walsh {p, q}) S).eigenvectorBasis (fullKpos S) j
  let fullVm : Ω_S → Fin d → ℝ := fun S j =>
    fullSneg S * (d35_empQuadMat_isHermitian (walsh {p, q}) S).eigenvectorBasis (fullKneg S) j
  let E6c : Ω_S × Ω_z → Prop := fun sz =>
    isGoodM sz.1 ∧
    ∃ r : Fin m,
      1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q, sgnB (sz.2.2 r j) * (fullVp sz.1 j - sigVec p q 1 j)| ∨
      1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q, sgnB (sz.2.2 r j) * (fullVm sz.1 j - sigVec p q (-1) j)|
  -- Prove `bad ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6c` deterministically!
  have hsub : ∀ sz : Ω_S × Ω_z, sz ∈ bad →
      E1 sz ∨ E2 sz ∨ E3 sz ∨ E4 sz ∨ E5 sz ∨ E6c sz := by
    intro ⟨S, z⟩ hbad
    by_contra hnone; push_neg at hnone
    rcases hnone with ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩
    simp only [E1, not_exists, not_and, not_lt] at hE1
    simp only [E2, not_or, not_lt] at hE2
    simp only [E3, not_or, not_exists, not_lt] at hE3
    simp only [E4, not_lt] at hE4
    simp only [E5, not_exists, not_or, not_lt] at hE5
    have hSig : ∀ u : Fin d → ℝ,
        vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤ ε ^ 2 * vecNormSq u := hE3.1
    have hMgood : isGoodM S := hE3.2
    have hE6' : ∀ r : Fin m,
        |∑ j ∈ (Finset.univ.erase p).erase q, sgnB (z.2 r j) * (fullVp S j - sigVec p q 1 j)| ≤ 1 / 8 ∧
        |∑ j ∈ (Finset.univ.erase p).erase q, sgnB (z.2 r j) * (fullVm S j - sigVec p q (-1) j)| ≤ 1 / 8 := by
      intro r
      constructor <;> by_contra h <;> exact hE6 ⟨hMgood, r, by
        first | exact Or.inl (lt_of_not_ge h) | exact Or.inr (lt_of_not_ge h)⟩
    -- Extract spectral data of `M̂`
    have hspec_all := (fullSpec S hMgood).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hkne, hsp, hsm, hlp, hlm, hdp, hdm, hbulk⟩ := hspec_all
    have hkp_eq : fullKpos S = (fullSpec S hMgood).choose := by simp [fullKpos, dif_pos hMgood]
    have hkm_eq : fullKneg S = (fullSpec S hMgood).choose_spec.choose := by simp [fullKneg, dif_pos hMgood]
    have hsp_eq : fullSpos S = (fullSpec S hMgood).choose_spec.choose_spec.choose := by simp [fullSpos, dif_pos hMgood]
    have hsm_eq : fullSneg S = (fullSpec S hMgood).choose_spec.choose_spec.choose_spec.choose := by
      simp [fullSneg, dif_pos hMgood]
    let hM_h := d35_empQuadMat_isHermitian (walsh {p, q}) S
    have hvp_eq : fullVp S = fun j => fullSpos S * hM_h.eigenvectorBasis (fullKpos S) j := rfl
    have hvm_eq : fullVm S = fun j => fullSneg S * hM_h.eigenvectorBasis (fullKneg S) j := rfl
    -- Deduce `|(fullVp S - u_+)ᵀ x_l| ≤ 1/2` and `|fullVp Sᵀ x_l| ≤ 2` via `d35_eig_loo_diff_le`!
    have hloo_good : ∀ i : Fin n, isGoodLoo S i := fun i u => by
      have h1 := hMgood u
      have h2 := empQuadMat_loo_diff_normSq_le hn_ge1 (walsh {p, q}) (fun x => by
        rw [walsh, Finset.prod_pair hpq, abs_mul]
        have ha : ∀ b : Bool, |sgnB b| = 1 := fun b => by cases b <;> norm_num [sgnB]
        rw [ha, ha, mul_one]) S i u
      have htri := vecNorm_add_le
        ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u)
        ((MlooOf S i - TheoryLab.Support.empQuadMat (walsh {p, q}) S).mulVec u)
      have hsum : (fun j => (TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u j +
          (MlooOf S i - TheoryLab.Support.empQuadMat (walsh {p, q}) S).mulVec u j) =
          (MlooOf S i - targetMat p q).mulVec u := funext fun j => by
        simp [Matrix.sub_mulVec]
      rw [hsum] at htri
      have hn1 : vecNorm ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u) ≤ ε * vecNorm u := by
        calc vecNorm _ = Real.sqrt (vecNormSq _) := rfl
          _ ≤ Real.sqrt (ε ^ 2 * vecNormSq u) := Real.sqrt_le_sqrt h1
          _ = ε * vecNorm u := by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]; rfl
      have hn2 : vecNorm ((MlooOf S i - TheoryLab.Support.empQuadMat (walsh {p, q}) S).mulVec u) ≤ ε * vecNorm u := by
        have hneg : vecNorm ((MlooOf S i - TheoryLab.Support.empQuadMat (walsh {p, q}) S).mulVec u) =
            vecNorm ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - MlooOf S i).mulVec u) := by
          unfold vecNorm vecNormSq; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
        rw [hneg]
        calc vecNorm _ = Real.sqrt (vecNormSq _) := rfl
          _ ≤ Real.sqrt (((d : ℝ) / (n : ℝ)) ^ 2 * vecNormSq u) := Real.sqrt_le_sqrt h2
          _ = ((d : ℝ) / (n : ℝ)) * vecNorm u := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; rfl
          _ ≤ ε * vecNorm u := mul_le_mul_of_nonneg_right hdn_le_eps (vecNorm_nonneg u)
      have hsq : vecNorm ((MlooOf S i - targetMat p q).mulVec u) ^ 2 ≤ (2 * ε * vecNorm u) ^ 2 :=
        pow_le_pow_left₀ (vecNorm_nonneg _) (htri.trans (by linarith)) 2
      rw [vecNorm_sq, mul_pow, vecNorm_sq] at hsq
      exact hsq
    have hlog_sqrt_eps' : 6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) ≤ 1 / 4 := by linarith [hlog_sqrt_eps]
    have hvp_diff_half : ∀ i : Fin n, |dotProduct (fun j => fullVp S j - sigVec p q 1 j) (xVec (S i))| ≤ 1 / 2 := by
      intro i
      have hgi := hloo_good i
      let hs_eig := hpick_eig (MlooOf S i) (Mloo_herm S i) (2 * ε) (by positivity) (by linarith) hgi
      have hloo_eq : looVp S i = hs_eig.choose := by simp [looVp, dif_pos hgi]
      obtain ⟨h_eig, _, h_n, _, h_lp, _, h_d, _⟩ := hs_eig.choose_spec.choose_spec.choose_spec.choose_spec
      have hloo_ip_dv : |dotProduct (fun j => looVp S i j - sigVec p q 1 j) (xVec (S i))| ≤ 1 / 4 :=
        (hE5 i).1.trans hlog_sqrt_eps'
      have hloo_ip : |dotProduct (looVp S i) (xVec (S i))| ≤ 2 := by
        have hus := sigVec_dot_xVec_abs_le hpq (Or.inl rfl) (S i)
        have htri : |dotProduct (looVp S i) (xVec (S i))| ≤
            |dotProduct (sigVec p q 1) (xVec (S i))| +
            |dotProduct (fun j => looVp S i j - sigVec p q 1 j) (xVec (S i))| := by
          have : dotProduct (looVp S i) (xVec (S i)) =
              dotProduct (sigVec p q 1) (xVec (S i)) +
              dotProduct (fun j => looVp S i j - sigVec p q 1 j) (xVec (S i)) := by
            unfold dotProduct; simp only [sub_mul, Finset.sum_sub_distrib]; ring
          rw [this]; exact abs_add_le _ _
        have hs2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hdiff_v := d35_eig_loo_diff_le hn_ge1 hpq S i hM_h rfl rfl (Or.inl rfl) hε_pos.le (by linarith)
        (ks := fullKpos S) (sg := fullSpos S)
        (by rw [hsp_eq]; exact hsp)
        (fun k hk => by
          rw [hkp_eq] at hk
          by_cases hkm : k = (fullSpec S hMgood).choose_spec.choose
          · right; subst hkm; simpa using hlm
          · left; simpa using hbulk k hk hkm)
        (by rw [hsp_eq, hkp_eq]; exact hdp)
        (v_loo := looVp S i)
        (by rw [hloo_eq]; exact h_eig)
        (by rw [hloo_eq]; exact h_n)
        (by simpa [sub_eq_add_neg] using h_lp)
        (by rw [hloo_eq]; linarith)
        hloo_ip
      have hcs : |dotProduct (fun j => fullVp S j - looVp S i j) (xVec (S i))| ≤ 1 / 4 := by
        calc _ ≤ vecNorm (fun j => fullVp S j - looVp S i j) * Real.sqrt (d : ℝ) := by
              have := dotProduct_le_vecNorm_mul (fun j => fullVp S j - looVp S i j) (xVec (S i))
              rwa [show vecNorm (xVec (S i)) = Real.sqrt (d : ℝ) by unfold vecNorm; rw [vecNormSq_xVec]] at this
          _ ≤ (6 * Real.sqrt (d : ℝ) / (n : ℝ)) * Real.sqrt (d : ℝ) :=
              mul_le_mul_of_nonneg_right (by simpa [hvp_eq] using hdiff_v) (Real.sqrt_nonneg _)
          _ = 6 * (d : ℝ) / (n : ℝ) := by
              rw [show (6 * Real.sqrt (d : ℝ) / (n : ℝ)) * Real.sqrt (d : ℝ) =
                6 * Real.sqrt (d : ℝ) ^ 2 / (n : ℝ) by ring, Real.sq_sqrt hd_pos.le]
          _ ≤ 1 / 4 := hd_n_tiny
      have hsum : dotProduct (fun j => fullVp S j - sigVec p q 1 j) (xVec (S i)) =
          dotProduct (fun j => fullVp S j - looVp S i j) (xVec (S i)) +
          dotProduct (fun j => looVp S i j - sigVec p q 1 j) (xVec (S i)) := by
        unfold dotProduct; simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hsum]; linarith [abs_add_le (dotProduct (fun j => fullVp S j - looVp S i j) (xVec (S i)))
        (dotProduct (fun j => looVp S i j - sigVec p q 1 j) (xVec (S i)))]
    have hvm_diff_half : ∀ i : Fin n, |dotProduct (fun j => fullVm S j - sigVec p q (-1) j) (xVec (S i))| ≤ 1 / 2 := by
      intro i
      have hgi := hloo_good i
      let hs_eig := hpick_eig (MlooOf S i) (Mloo_herm S i) (2 * ε) (by positivity) (by linarith) hgi
      have hloo_eq : looVm S i = hs_eig.choose_spec.choose := by simp [looVm, dif_pos hgi]
      obtain ⟨_, h_eig, _, h_n, _, h_lm, _, h_d⟩ := hs_eig.choose_spec.choose_spec.choose_spec.choose_spec
      have hloo_ip_dv : |dotProduct (fun j => looVm S i j - sigVec p q (-1) j) (xVec (S i))| ≤ 1 / 4 :=
        (hE5 i).2.trans hlog_sqrt_eps'
      have hloo_ip : |dotProduct (looVm S i) (xVec (S i))| ≤ 2 := by
        have hus := sigVec_dot_xVec_abs_le hpq (Or.inr rfl) (S i)
        have htri : |dotProduct (looVm S i) (xVec (S i))| ≤
            |dotProduct (sigVec p q (-1)) (xVec (S i))| +
            |dotProduct (fun j => looVm S i j - sigVec p q (-1) j) (xVec (S i))| := by
          have : dotProduct (looVm S i) (xVec (S i)) =
              dotProduct (sigVec p q (-1)) (xVec (S i)) +
              dotProduct (fun j => looVm S i j - sigVec p q (-1) j) (xVec (S i)) := by
            unfold dotProduct; simp only [sub_mul, Finset.sum_sub_distrib]; ring
          rw [this]; exact abs_add_le _ _
        have hs2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hdiff_v := d35_eig_loo_diff_le hn_ge1 hpq S i hM_h rfl rfl (Or.inr rfl) hε_pos.le (by linarith)
        (ks := fullKneg S) (sg := fullSneg S)
        (by rw [hsm_eq]; exact hsm)
        (fun k hk => by
          rw [hkm_eq] at hk
          by_cases hkp : k = (fullSpec S hMgood).choose
          · right; subst hkp; simp only [neg_one_mul]
            rw [show -hM_h.eigenvalues (fullSpec S hMgood).choose + 1 =
              -(hM_h.eigenvalues (fullSpec S hMgood).choose - 1) by ring, abs_neg]
            exact hlp
          · left; simpa [abs_neg] using hbulk k hkp hk)
        (by rw [hsm_eq, hkm_eq]; exact hdm)
        (v_loo := looVm S i)
        (by rw [hloo_eq]; exact h_eig)
        (by rw [hloo_eq]; exact h_n)
        (by simp only [neg_one_mul]
            rw [show -hs_eig.choose_spec.choose_spec.choose_spec.choose - 1 =
              -(hs_eig.choose_spec.choose_spec.choose_spec.choose + 1) by ring, abs_neg]
            exact h_lm)
        (by rw [hloo_eq]; linarith)
        hloo_ip
      have hcs : |dotProduct (fun j => fullVm S j - looVm S i j) (xVec (S i))| ≤ 1 / 4 := by
        calc _ ≤ vecNorm (fun j => fullVm S j - looVm S i j) * Real.sqrt (d : ℝ) := by
              have := dotProduct_le_vecNorm_mul (fun j => fullVm S j - looVm S i j) (xVec (S i))
              rwa [show vecNorm (xVec (S i)) = Real.sqrt (d : ℝ) by unfold vecNorm; rw [vecNormSq_xVec]] at this
          _ ≤ (6 * Real.sqrt (d : ℝ) / (n : ℝ)) * Real.sqrt (d : ℝ) :=
              mul_le_mul_of_nonneg_right (by simpa [hvm_eq] using hdiff_v) (Real.sqrt_nonneg _)
          _ = 6 * (d : ℝ) / (n : ℝ) := by
              rw [show (6 * Real.sqrt (d : ℝ) / (n : ℝ)) * Real.sqrt (d : ℝ) =
                6 * Real.sqrt (d : ℝ) ^ 2 / (n : ℝ) by ring, Real.sq_sqrt hd_pos.le]
          _ ≤ 1 / 4 := hd_n_tiny
      have hsum : dotProduct (fun j => fullVm S j - sigVec p q (-1) j) (xVec (S i)) =
          dotProduct (fun j => fullVm S j - looVm S i j) (xVec (S i)) +
          dotProduct (fun j => looVm S i j - sigVec p q (-1) j) (xVec (S i)) := by
        unfold dotProduct; simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hsum]; linarith [abs_add_le (dotProduct (fun j => fullVm S j - looVm S i j) (xVec (S i)))
        (dotProduct (fun j => looVm S i j - sigVec p q (-1) j) (xVec (S i)))]
    have hvp_diff_ip : ∀ i : Fin n, |dotProduct (fun j => fullVp S j - sigVec p q 1 j) (xVec (S i))| ≤ 1 :=
      fun i => (hvp_diff_half i).trans (by norm_num)
    have hvm_diff_ip : ∀ i : Fin n, |dotProduct (fun j => fullVm S j - sigVec p q (-1) j) (xVec (S i))| ≤ 1 :=
      fun i => (hvm_diff_half i).trans (by norm_num)
    have hvp_ip_2 : ∀ l : Fin n, |dotProduct (fullVp S) (xVec (S l))| ≤ 2 := fun l => by
      have hus := sigVec_dot_xVec_abs_le hpq (Or.inl rfl) (S l)
      have hdh := hvp_diff_half l
      have : dotProduct (fullVp S) (xVec (S l)) = dotProduct (sigVec p q 1) (xVec (S l)) +
          dotProduct (fun j => fullVp S j - sigVec p q 1 j) (xVec (S l)) := by
        unfold dotProduct; simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [this]; have hs2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith only [hus, hdh, hs2, abs_add_le (dotProduct (sigVec p q 1) (xVec (S l)))
        (dotProduct (fun j => fullVp S j - sigVec p q 1 j) (xVec (S l)))]
    have hvm_ip_2 : ∀ l : Fin n, |dotProduct (fullVm S) (xVec (S l))| ≤ 2 := fun l => by
      have hus := sigVec_dot_xVec_abs_le hpq (Or.inr rfl) (S l)
      have hdh := hvm_diff_half l
      have : dotProduct (fullVm S) (xVec (S l)) = dotProduct (sigVec p q (-1)) (xVec (S l)) +
          dotProduct (fun j => fullVm S j - sigVec p q (-1) j) (xVec (S l)) := by
        unfold dotProduct; simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [this]; have hs2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith only [hus, hdh, hs2, abs_add_le (dotProduct (sigVec p q (-1)) (xVec (S l)))
        (dotProduct (fun j => fullVm S j - sigVec p q (-1) j) (xVec (S l)))]
    -- Init inner-product bounds from `hE6'`
    have hinit_ip_split : ∀ (v : Fin d → ℝ) (s : ℝ) (ω : Fin d → Bool),
        (s = 1 ∨ s = -1) →
        vecNorm (fun j => v j - sigVec p q s j) ≤ 3 * ε →
        |∑ j ∈ (Finset.univ.erase p).erase q, sgnB (ω j) * (v j - sigVec p q s j)| ≤ 1 / 8 →
        |dotProduct (fun j => d35InitWeightScale d * sgnB (ω j)) (fun j => v j - sigVec p q s j)| ≤
          (1 / 4 : ℝ) * d35InitWeightScale d := by
      intro v s ω _ hvd hbulk_ip
      have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
      have hcoord : ∀ j : Fin d, |v j - sigVec p q s j| ≤ 3 * ε := fun j => by
        have h1 : (v j - sigVec p q s j) ^ 2 ≤ vecNormSq (fun k => v k - sigVec p q s k) :=
          Finset.single_le_sum (f := fun k => (v k - sigVec p q s k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 := pow_le_pow_left₀ (vecNorm_nonneg _) hvd 2; rw [vecNorm_sq] at h2
        nlinarith only [h1, h2, hε_pos, sq_abs (v j - sigVec p q s j), abs_nonneg (v j - sigVec p q s j)]
      have hmem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩
      have hsum : dotProduct (fun j => d35InitWeightScale d * sgnB (ω j)) (fun j => v j - sigVec p q s j) =
          d35InitWeightScale d * (sgnB (ω p) * (v p - sigVec p q s p) +
            sgnB (ω q) * (v q - sigVec p q s q) +
            ∑ j ∈ (Finset.univ.erase p).erase q, sgnB (ω j) * (v j - sigVec p q s j)) := by
        unfold dotProduct; simp only [mul_assoc, ← Finset.mul_sum]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase (Finset.univ.erase p) _ hmem]; ring
      rw [hsum, abs_mul, abs_of_pos hs_pos]
      have ha : ∀ b : Bool, |sgnB b| = 1 := fun b => by cases b <;> norm_num [sgnB]
      have hp1 : |sgnB (ω p) * (v p - sigVec p q s p)| ≤ 3 * ε := by rw [abs_mul, ha, one_mul]; exact hcoord p
      have hq1 : |sgnB (ω q) * (v q - sigVec p q s q)| ≤ 3 * ε := by rw [abs_mul, ha, one_mul]; exact hcoord q
      have htri := (abs_add_le
        (sgnB (ω p) * (v p - sigVec p q s p) + sgnB (ω q) * (v q - sigVec p q s q))
        (∑ j ∈ (Finset.univ.erase p).erase q, sgnB (ω j) * (v j - sigVec p q s j))).trans
        (add_le_add_left (abs_add_le _ _) _)
      have hε_small : 6 * ε + 1 / 8 ≤ 1 / 4 := by linarith
      have htot : |sgnB (ω p) * (v p - sigVec p q s p) + sgnB (ω q) * (v q - sigVec p q s q) +
          ∑ j ∈ (Finset.univ.erase p).erase q, sgnB (ω j) * (v j - sigVec p q s j)| ≤ 1 / 4 := by
        linarith only [htri, hp1, hq1, hbulk_ip, hε_small]
      have hmul := mul_le_mul_of_nonneg_left htot hs_pos.le
      linarith only [hmul]
    have hinit_p : ∀ r : Fin m,
        |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVp S)| ≤ 2 * d35InitWeightScale d := by
      intro r
      have h1 := hinit_ip_split (fullVp S) 1 (z.2 r) (Or.inl rfl) (by rw [hvp_eq, hsp_eq, hkp_eq]; exact hdp) (hE6' r).1
      have h2 : |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1)| ≤
          Real.sqrt 2 * d35InitWeightScale d := by
        have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
        rw [show dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1) =
          d35InitWeightScale d * dotProduct (sigVec p q 1) (xVec (z.2 r)) by
            unfold dotProduct xVec; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
          abs_mul, abs_of_pos hs_pos]
        linarith [mul_le_mul_of_nonneg_left (sigVec_dot_xVec_abs_le hpq (Or.inl rfl) (z.2 r)) hs_pos.le]
      have hsum : dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVp S) =
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1) +
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVp S j - sigVec p q 1 j) := by
        unfold dotProduct; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsum]; have hs2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
      have htri := abs_add_le (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1))
        (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVp S j - sigVec p q 1 j))
      have h2' : |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1)| ≤
          (3 / 2 : ℝ) * d35InitWeightScale d :=
        h2.trans (mul_le_mul_of_nonneg_right hs2 hs_pos.le)
      linarith only [htri, h1, h2', hs_pos]
    have hinit_m : ∀ r : Fin m,
        |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVm S)| ≤ 2 * d35InitWeightScale d := by
      intro r
      have h1 := hinit_ip_split (fullVm S) (-1) (z.2 r) (Or.inr rfl) (by rw [hvm_eq, hsm_eq, hkm_eq]; exact hdm) (hE6' r).2
      have h2 : |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1))| ≤
          Real.sqrt 2 * d35InitWeightScale d := by
        have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
        rw [show dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1)) =
          d35InitWeightScale d * dotProduct (sigVec p q (-1)) (xVec (z.2 r)) by
            unfold dotProduct xVec; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
          abs_mul, abs_of_pos hs_pos]
        linarith [mul_le_mul_of_nonneg_left (sigVec_dot_xVec_abs_le hpq (Or.inr rfl) (z.2 r)) hs_pos.le]
      have hsum : dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVm S) =
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1)) +
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVm S j - sigVec p q (-1) j) := by
        unfold dotProduct; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsum]; have hs2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
      have htri := abs_add_le (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1)))
        (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVm S j - sigVec p q (-1) j))
      have h2' : |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1))| ≤
          (3 / 2 : ℝ) * d35InitWeightScale d :=
        h2.trans (mul_le_mul_of_nonneg_right hs2 hs_pos.le)
      linarith only [htri, h1, h2', hs_pos]
    have hinit_gp : ∀ r : Fin m, z.1 r = false → z.2 r p = z.2 r q →
        d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVp S)| := by
      intro r _ heq
      have h1 := hinit_ip_split (fullVp S) 1 (z.2 r) (Or.inl rfl) (by rw [hvp_eq, hsp_eq, hkp_eq]; exact hdp) (hE6' r).1
      have h2 : |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1)| =
          Real.sqrt 2 * d35InitWeightScale d := by
        have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
        rw [show dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1) =
          d35InitWeightScale d * ((Real.sqrt 2)⁻¹ * (sgnB (z.2 r p) + sgnB (z.2 r q))) by
            unfold dotProduct sigVec; simp only [mul_assoc, ← Finset.mul_sum]
            congr 1; rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin d))) fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]]
            rw [Finset.sum_pair hpq]; simp [hpq, hpq.symm]; ring,
          abs_mul, abs_of_pos hs_pos, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
        have hab : |sgnB (z.2 r p) + sgnB (z.2 r q)| = 2 := by
          rw [heq]; cases z.2 r q <;> norm_num [sgnB]
        rw [hab, show (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 by
          have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith]; ring
      have hsum : dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q 1) =
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVp S) -
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVp S j - sigVec p q 1 j) := by
        unfold dotProduct; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      have htri := abs_sub (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVp S))
        (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVp S j - sigVec p q 1 j))
      rw [← hsum, h2] at htri
      have hs2 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
      have h2' : (5 / 4 : ℝ) * d35InitWeightScale d ≤ Real.sqrt 2 * d35InitWeightScale d :=
        mul_le_mul_of_nonneg_right hs2 hs_pos.le
      linarith only [htri, h1, h2', hs_pos]
    have hinit_gm : ∀ r : Fin m, z.1 r = true → z.2 r p ≠ z.2 r q →
        d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVm S)| := by
      intro r _ hne
      have h1 := hinit_ip_split (fullVm S) (-1) (z.2 r) (Or.inr rfl) (by rw [hvm_eq, hsm_eq, hkm_eq]; exact hdm) (hE6' r).2
      have h2 : |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1))| =
          Real.sqrt 2 * d35InitWeightScale d := by
        have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
        rw [show dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1)) =
          d35InitWeightScale d * ((Real.sqrt 2)⁻¹ * (sgnB (z.2 r p) - sgnB (z.2 r q))) by
            unfold dotProduct sigVec; simp only [mul_assoc, ← Finset.mul_sum]
            congr 1; rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin d))) fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]]
            rw [Finset.sum_pair hpq]; simp [hpq, hpq.symm]; ring,
          abs_mul, abs_of_pos hs_pos, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
        have hab : |sgnB (z.2 r p) - sgnB (z.2 r q)| = 2 := by
          cases hp1 : z.2 r p <;> cases hq1 : z.2 r q
          · exact absurd (hp1.trans hq1.symm) hne
          · simp only [sgnB]; norm_num
          · simp only [sgnB]; norm_num
          · exact absurd (hp1.trans hq1.symm) hne
        rw [hab, show (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 by
          have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith]; ring
      have hsum : dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (sigVec p q (-1)) =
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVm S) -
          dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVm S j - sigVec p q (-1) j) := by
        unfold dotProduct; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      have htri := abs_sub (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fullVm S))
        (dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j)) (fun j => fullVm S j - sigVec p q (-1) j))
      rw [← hsum, h2] at htri
      have hs2 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hs_pos : 0 < d35InitWeightScale d := by unfold d35InitWeightScale; positivity
      have h2' : (5 / 4 : ℝ) * d35InitWeightScale d ≤ Real.sqrt 2 * d35InitWeightScale d :=
        mul_le_mul_of_nonneg_right hs2 hs_pos.le
      linarith only [htri, h1, h2', hs_pos]
    -- Invoke Phase 1 and Phase 2!
    have hP1 := d35_phase1_full_gd_tracking hd_e20k hm_ge1 hn_lo hpq S z ε rfl hSig
      (by rwa [hkp_eq, hkm_eq]) (by rwa [hsp_eq]) (by rwa [hsm_eq]) hM_h
      (by rwa [hkp_eq]) (by rwa [hkm_eq]) (by intro k hk1 hk2; rw [hkp_eq] at hk1; rw [hkm_eq] at hk2; exact hbulk k hk1 hk2)
      hvp_ip_2 hvm_ip_2 hinit_p hinit_m hinit_gp hinit_gm
    have hgood_p_card : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
        z.1 r = false ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
          |dotProduct (phase1Traj S p q (d35InitEmbed d m z).1 (d35InitEmbed d m z).2 T₁ r) (fullVp S)|)).card : ℝ) := by
      refine hE2.2.2.1.trans (Nat.cast_le.mpr (Finset.card_le_card fun r hr => ?_))
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simpa [h1] using hP1.2 r (Or.inl ⟨h1, h2⟩)⟩
    have hgood_m_card : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
        z.1 r = true ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
          |dotProduct (phase1Traj S p q (d35InitEmbed d m z).1 (d35InitEmbed d m z).2 T₁ r) (fullVm S)|)).card : ℝ) := by
      refine hE2.2.2.2.trans (Nat.cast_le.mpr (Finset.card_le_card fun r hr => ?_))
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simpa [h1] using hP1.2 r (Or.inr ⟨h1, h2⟩)⟩
    have hrisk := d35_phase2_readout_risk hd_large hm_ge1 hn_ge1 hT₂_lo hT₂_hi hpq S
      (d35InitEmbed d m z).1
      (fun r => by unfold d35InitEmbed; rw [abs_mul, abs_of_pos (by positivity)]
                   have : |sgnB (z.1 r)| = 1 := by cases z.1 r <;> norm_num [sgnB]
                   rw [this, mul_one])
      z.1 (phase1Traj S p q (d35InitEmbed d m z).1 (d35InitEmbed d m z).2 T₁)
      (fullVp S) (fullVm S) ε rfl
      (by rw [hvp_eq, hsp_eq, hkp_eq]; exact hdp) (by rw [hvm_eq, hsm_eq, hkm_eq]; exact hdm)
      hvp_diff_ip hvm_diff_ip hSig hE4 hP1.1 hgood_p_card hgood_m_card
    exact hbad ⟨hrisk, hE1⟩
  -- Bound each of the 6 bad-event probabilities!
  have hP1 : ((Finset.univ.filter E1).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) ≤
      1216 * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    haveI := d35InitMeas_isProb d m
    haveI := d35InitCodeMeas_isProb d m
    have haesm : ∀ f : ((Fin m → ℝ) × (Fin m → Fin d → ℝ)) → ℝ,
        MeasureTheory.AEStronglyMeasurable f (d35InitMeas d m) := fun f => by
      have hfin : (Set.range (d35InitEmbed d m)).Finite := Set.finite_range _
      let g : ((Fin m → ℝ) × (Fin m → Fin d → ℝ)) → ℝ :=
        fun ω => ∑ ω₀ ∈ hfin.toFinset, Set.indicator {ω₀} (fun _ => f ω₀) ω
      have hg_eq : g = ∑ ω₀ ∈ hfin.toFinset, Set.indicator {ω₀} (fun _ => f ω₀) :=
        funext fun ω => by simp [g]
      have hg_sm : MeasureTheory.StronglyMeasurable g := by
        rw [hg_eq]
        exact Finset.stronglyMeasurable_sum _ fun ω₀ _ =>
          MeasureTheory.stronglyMeasurable_const.indicator (measurableSet_singleton ω₀)
      refine hg_sm.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ ω ∂(d35InitMeas d m), ω ∈ Set.range (d35InitEmbed d m) := by
        rw [MeasureTheory.ae_iff,
          show {a | a ∉ Set.range (d35InitEmbed d m)} = (Set.range (d35InitEmbed d m))ᶜ from rfl,
          d35InitMeas,
          MeasureTheory.Measure.map_apply (measurable_of_finite _) hfin.measurableSet.compl]
        have hempty : d35InitEmbed d m ⁻¹' (Set.range (d35InitEmbed d m))ᶜ = ∅ := by
          ext z; simp
        simp [hempty]
      filter_upwards [hae] with ω hω
      simp only [g]
      rw [Finset.sum_eq_single ω]
      · simp
      · intro ω₀ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
      · intro hnot; exact absurd (hfin.mem_toFinset.mpr hω) hnot
    have hmark := tangent_class_xor_risk_markov_bound (σ := gatedTanh)
      (d35InitMeas_exchangeable d m)
      (fun _ _ => haesm _)
      hpq (inv_pos.mpr hlog_pos)
    have hprob_le : ((Finset.univ.filter (fun z : Ω_z =>
        ∃ g : (Fin d → Bool) → ℝ, toL2 g ∈ initTangentSubspace gatedTanh (d35InitEmbed d m z) ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹)).card : ℝ) /
        (Fintype.card Ω_z : ℝ) ≤
        (d35InitMeas d m).real {ω | ∃ g : (Fin d → Bool) → ℝ,
          toL2 g ∈ initTangentSubspace gatedTanh ω ∧
          bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹} := by
      haveI := d35InitMeas_isProb d m
      haveI := d35InitCodeMeas_isProb d m
      have hle_enn := MeasureTheory.Measure.le_map_apply (μ := d35InitCodeMeas d m)
        (measurable_of_finite (d35InitEmbed d m)).aemeasurable
        {ω | ∃ g : (Fin d → Bool) → ℝ, toL2 g ∈ initTangentSubspace gatedTanh ω ∧
          bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹}
      have hle_r := ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hle_enn
      change (d35InitCodeMeas d m).real _ ≤ (d35InitMeas d m).real _ at hle_r
      refine le_trans ?_ hle_r
      rw [d35InitCodeMeas, MeasureTheory.measureReal_def, MeasureTheory.Measure.smul_apply,
        smul_eq_mul, MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        div_eq_inv_mul]
      exact le_of_eq (by congr 2; exact congrArg Finset.card (by ext z; simp))
    have h1 := card_filter_prod_le_of_forall (α := Ω_S) (β := Ω_z) (fun _ z =>
      ∃ g : (Fin d → Bool) → ℝ, toL2 g ∈ initTangentSubspace gatedTanh (d35InitEmbed d m z) ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹)
      (fun _ => hprob_le.trans hmark)
    refine h1.trans ?_
    have hnum_le : ((1 + m * (d + 1) : ℕ) : ℝ) ≤ 19 * (d : ℝ) * Real.log (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith only [hd_e20k, Real.add_one_le_exp (20000 : ℝ)]
      have hl1 : (1 : ℝ) ≤ Real.log (d : ℝ) := by linarith only [hlog_ge_20k]
      push_cast
      nlinarith only [hm_hi, hd1, hl1]
    have hden_ge : (d : ℝ) ^ 2 / 4 ≤ ((d.choose 2 : ℕ) : ℝ) := by
      have h2 : 2 * d.choose 2 = d * (d - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      have hc : (2 : ℝ) * ((d.choose 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        have := congrArg (fun k : ℕ => (k : ℝ)) h2
        push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at this; exact this
      nlinarith [show (4 : ℝ) ≤ (d : ℝ) by linarith [Real.add_one_le_exp (20000 : ℝ)]]
    have hlog_rpow : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hd_pos] at this; linarith
    have hsqrt_le : (Real.log (d : ℝ)) ^ 2 ≤ 16 * (d : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq := pow_le_pow_left₀ hlog_pos.le hlog_rpow 2
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hd_pos.le] at hsq
      norm_num at hsq; exact hsq
    rw [div_inv_eq_mul]
    calc (((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)) * Real.log (d : ℝ)
        ≤ ((19 * (d : ℝ) * Real.log (d : ℝ)) / ((d : ℝ) ^ 2 / 4)) * Real.log (d : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge) hlog_pos.le
      _ = 76 * (Real.log (d : ℝ)) ^ 2 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
      _ ≤ 76 * (16 * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hd_pos.le
      _ = 1216 * ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = 1216 * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hd_pos]; norm_num
  have hP2 : ((Finset.univ.filter E2).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) ≤
      6 * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have ht := init_good_neuron_counts_tail (d := d) (m := m) (by omega) hm_lo hpq
    have hprob_eq : ((Finset.univ.filter (fun z : Ω_z => E2 (fun _ _ => false, z))).card : ℝ) /
        (Fintype.card Ω_z : ℝ) =
        (d35InitCodeMeas d m).real {z | E2 (fun _ _ => false, z)} := by
      rw [d35InitCodeMeas, MeasureTheory.measureReal_def, MeasureTheory.Measure.smul_apply,
        smul_eq_mul, MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        div_eq_inv_mul]
      congr 2; exact congrArg Finset.card (by ext z; simp)
    exact card_filter_prod_le_of_forall (fun _ z => E2 (fun _ _ => false, z))
      (fun _ => by rw [hprob_eq]; exact ht)
  have hP3 : ((Finset.univ.filter E3).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) ≤
      4 * Real.exp (-(d : ℝ)) := by
    have h1 := TheoryLab.Support.sample_quad_matrix_opNorm_tail (d := d) hn_ge1 (fun _ => 1)
      (fun _ => by norm_num) hε_pos hε_le_256
    rw [expQuadMat_one_eq_one] at h1
    have h2 := TheoryLab.Support.sample_quad_matrix_opNorm_tail (d := d) hn_ge1 (walsh {p, q})
      (fun x => by rw [walsh, Finset.prod_pair hpq, abs_mul]
                   have ha : ∀ b : Bool, |sgnB b| = 1 := fun b => by cases b <;> norm_num [sgnB]
                   rw [ha, ha, mul_one]) hε_pos hε_le_256
    rw [expQuadMat_xor_eq_target hpq] at h2
    -- Clean union bound with `4 * exp(-d)`!
    have h9e' : (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) ≤ Real.exp (-(d : ℝ)) := by
      have hnε : 4 * (d : ℝ) ≤ (n : ℝ) * ε ^ 2 / 16384 := by
        calc 4 * (d : ℝ) = ((d : ℝ) * (Real.log (d : ℝ)) ^ 2) * (256 / Real.log (d : ℝ)) ^ 2 / 16384 := by
              field_simp [hlog_pos.ne']; ring
          _ ≤ _ := by
              simp only [ε]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hn_lo (sq_nonneg _)) (by norm_num)
      have he3 : (9 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 3
        rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
      calc (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384)
          ≤ Real.exp (3 * (d : ℝ)) * Real.exp (-4 * (d : ℝ)) := mul_le_mul
            (by calc (9 : ℝ) ^ d ≤ (Real.exp 3) ^ d := pow_le_pow_left₀ (by norm_num) he3 d
                  _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-(d : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hS : ((Finset.univ.filter (fun S : Ω_S => E3 (S, (fun _ => false, fun _ _ => false)))).card : ℝ) /
        (Fintype.card Ω_S : ℝ) ≤ 4 * Real.exp (-(d : ℝ)) := by
      have hu := Finset.card_union_le
        (Finset.univ.filter (fun S : Ω_S => ∃ u, ε ^ 2 * vecNormSq u <
          vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u)))
        (Finset.univ.filter (fun S : Ω_S => ∃ u, ε ^ 2 * vecNormSq u <
          vecNormSq ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u)))
      have hsub3 : Finset.univ.filter (fun S : Ω_S => E3 (S, (fun _ => false, fun _ _ => false))) ⊆
          Finset.univ.filter (fun S : Ω_S => ∃ u, ε ^ 2 * vecNormSq u <
            vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u)) ∪
          Finset.univ.filter (fun S : Ω_S => ∃ u, ε ^ 2 * vecNormSq u <
            vecNormSq ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u)) := by
        intro S hS; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E3] at hS ⊢
        exact hS
      have hc_le : ((Finset.univ.filter (fun S : Ω_S => E3 (S, (fun _ => false, fun _ _ => false)))).card : ℝ) ≤
          ((Finset.univ.filter (fun S : Ω_S => ∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
            vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u))).card : ℝ) +
          ((Finset.univ.filter (fun S : Ω_S => ∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
            vecNormSq ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub3).trans hu
      rw [hcard_S, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h1 h2
      have h9m := mul_le_mul_of_nonneg_left h9e' (by positivity : (0 : ℝ) ≤ 4 * ((2 : ℝ) ^ d) ^ n)
      calc ((Finset.univ.filter (fun S : Ω_S => E3 (S, (fun _ => false, fun _ _ => false)))).card : ℝ)
          ≤ ((Finset.univ.filter (fun S : Ω_S => ∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
              vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u))).card : ℝ) +
            ((Finset.univ.filter (fun S : Ω_S => ∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
              vecNormSq ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u))).card : ℝ) := hc_le
        _ ≤ 2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) * ((2 : ℝ) ^ d) ^ n +
            2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) * ((2 : ℝ) ^ d) ^ n := by
            have h1' : ((Finset.univ.filter (fun S : Ω_S => ∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
                vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u))).card : ℝ) ≤
                2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) * ((2 : ℝ) ^ d) ^ n := h1
            have h2' : ((Finset.univ.filter (fun S : Ω_S => ∃ u : Fin d → ℝ, ε ^ 2 * vecNormSq u <
                vecNormSq ((TheoryLab.Support.empQuadMat (walsh {p, q}) S - targetMat p q).mulVec u))).card : ℝ) ≤
                2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) * ((2 : ℝ) ^ d) ^ n := h2
            linarith only [h1', h2']
        _ = 4 * ((2 : ℝ) ^ d) ^ n * ((9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384)) := by ring
        _ ≤ 4 * ((2 : ℝ) ^ d) ^ n * Real.exp (-(d : ℝ)) := h9m
        _ = 4 * Real.exp (-(d : ℝ)) * ((2 : ℝ) ^ d) ^ n := by ring
    have hswap := card_filter_prod_le_of_forall (α := Ω_z) (β := Ω_S)
      (fun _ S => E3 (S, (fun _ => false, fun _ _ => false))) (fun _ => hS)
    have heq_swap : ((Finset.univ.filter E3).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) =
        ((Finset.univ.filter (fun x : Ω_z × Ω_S => E3 (x.2, (fun _ => false, fun _ _ => false)))).card : ℝ) /
        (Fintype.card (Ω_z × Ω_S) : ℝ) := by
      congr 1
      · exact_mod_cast Finset.card_bij (fun (x : Ω_S × Ω_z) _ => (x.2, x.1))
          (fun x hx => by simpa [E3] using hx) (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun x hx => ⟨(x.2, x.1), by simpa [E3] using hx, rfl⟩)
      · exact_mod_cast Fintype.card_congr (Equiv.prodComm Ω_S Ω_z)
    rw [heq_swap]
    exact hswap.trans (by linarith [Real.exp_le_exp.mpr (by linarith : -(d : ℝ) ≤ -(d : ℝ))])
  have hP4 : ((Finset.univ.filter E4).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) ≤
      2 * (d : ℝ) ^ (-10 : ℝ) := by
    have hrad := TheoryLab.Support.rademacher_linear_tail (d := n) (fun _ => (1 : ℝ))
      (t := (n : ℝ) * ε) (by positivity)
    have hcard_eq : (Finset.univ.filter (fun S : Ω_S => ε < |(n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)|)).card *
        (2 ^ n) = (Finset.univ.filter (fun y : Fin n → Bool => (n : ℝ) * ε < |∑ l : Fin n, (1 : ℝ) * sgnB (y l)|)).card *
        Fintype.card Ω_S := by
      -- Exact bijection: `y l = xor (S l p) (S l q)` gives `sgnB (y l) = walsh {p, q} (S l)`,
      -- each fiber has identical cardinality `2^{n (d - 1)}`!
      have hfib : ∀ y : Fin n → Bool,
          (Finset.univ.filter (fun S : Ω_S => ∀ l : Fin n, (S l p != S l q) = y l)).card =
            (2 ^ (d - 1)) ^ n := fun y => by
        let e : (Fin n → (Fin d → Bool)) ≃ (Fin n → Bool × ({j : Fin d // j ≠ p} → Bool)) :=
          Equiv.piCongrRight fun _ =>
            { toFun := fun x => (x p, fun j => x j.1)
              invFun := fun ⟨b, f⟩ j => if h : j = p then b else f ⟨j, h⟩
              left_inv := fun x => funext fun j => by by_cases h : j = p <;> simp [h]
              right_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (funext fun ⟨j, h⟩ => by simp [h]) }
        have hc : (Finset.univ.filter (fun S : Ω_S => ∀ l : Fin n, (S l p != S l q) = y l)).card =
            (Finset.univ.filter (fun g : Fin n → Bool × ({j : Fin d // j ≠ p} → Bool) =>
              ∀ l : Fin n, ((g l).1 != (g l).2 ⟨q, hpq.symm⟩) = y l)).card :=
          Finset.card_bij (fun S _ => e S)
            (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => by
              simpa [e] using (Finset.mem_filter.mp hS).2 l⟩)
            (fun _ _ _ _ h => e.injective h)
            (fun g hg => ⟨e.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => by
              simpa [e, hpq.symm] using (Finset.mem_filter.mp hg).2 l⟩, e.apply_symm_apply g⟩)
        rw [hc]
        let e2 : {g : Fin n → ({j : Fin d // j ≠ p} → Bool) // True} ≃
            {g : Fin n → Bool × ({j : Fin d // j ≠ p} → Bool) //
              ∀ l : Fin n, ((g l).1 != (g l).2 ⟨q, hpq.symm⟩) = y l} :=
          { toFun := fun ⟨f, _⟩ => ⟨fun l => (xor (y l) (f l ⟨q, hpq.symm⟩), f l), fun l => by
              dsimp only; cases hy : y l <;> cases hf : f l ⟨q, hpq.symm⟩ <;> simp [hy, hf]⟩
            invFun := fun ⟨g, _⟩ => ⟨fun l => (g l).2, trivial⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨g, hg⟩ => Subtype.ext (funext fun l => Prod.ext (by
              dsimp only
              have hl := hg l
              cases h1 : (g l).1 <;> cases h2 : (g l).2 ⟨q, hpq.symm⟩ <;> cases h3 : y l <;>
                simp_all) rfl) }
        have htot := Fintype.card_congr e2
        simp only [Fintype.card_subtype_true, Fintype.card_subtype, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
          Fintype.card_coe, Finset.card_univ] at htot
        have hcard_sub : Fintype.card {j : Fin d // j ≠ p} = d - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        simpa [hcard_sub] using htot.symm
      have hpart : (Finset.univ.filter (fun S : Ω_S => ε < |(n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)|)).card =
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => (n : ℝ) * ε < |∑ l : Fin n, (1 : ℝ) * sgnB (y l)|),
            (Finset.univ.filter (fun S : Ω_S => ∀ l : Fin n, (S l p != S l q) = y l)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          have hwy : ∀ l : Fin n, walsh {p, q} (S l) = sgnB (S l p != S l q) := fun l => by
            rw [walsh, Finset.prod_pair hpq]; cases S l p <;> cases S l q <;> norm_num [sgnB]
          constructor
          · intro h; refine ⟨fun l => S l p != S l q, ?_, fun _ => rfl⟩
            simp_rw [one_mul, ← hwy]
            rw [abs_mul, abs_of_pos (inv_pos.mpr (by exact_mod_cast hn_ge1 : (0 : ℝ) < n))] at h
            rwa [inv_mul_eq_div, lt_div_iff₀' (by exact_mod_cast hn_ge1 : (0 : ℝ) < n)] at h
          · rintro ⟨y, hy, hSy⟩
            simp_rw [hwy, hSy]
            rw [abs_mul, abs_of_pos (inv_pos.mpr (by exact_mod_cast hn_ge1 : (0 : ℝ) < n)),
              inv_mul_eq_div, lt_div_iff₀' (by exact_mod_cast hn_ge1 : (0 : ℝ) < n)]
            simpa using hy
        · intro y₁ _ y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]; intro S _ h1 h2
          exact hne (funext fun l => (h1 l).symm.trans (h2 l))
      rw [hpart]; simp_rw [hfib, Finset.sum_const, smul_eq_mul]
      have hcard_eq_tot : Fintype.card Ω_S = (2 ^ (d - 1)) ^ n * 2 ^ n := by
        simp only [Ω_S, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_bool, ← mul_pow, ← pow_succ]
        congr 2; omega
      rw [hcard_eq_tot]; ring
    have hS : ((Finset.univ.filter (fun S : Ω_S => E4 (S, (fun _ => false, fun _ _ => false)))).card : ℝ) /
        (Fintype.card Ω_S : ℝ) ≤ 2 * (d : ℝ) ^ (-10 : ℝ) := by
      have hcast : ((Finset.univ.filter (fun S : Ω_S => E4 (S, (fun _ => false, fun _ _ => false)))).card : ℝ) /
          (Fintype.card Ω_S : ℝ) =
          ((Finset.univ.filter (fun y : Fin n → Bool => (n : ℝ) * ε < |∑ l : Fin n, (1 : ℝ) * sgnB (y l)|)).card : ℝ) /
          (2 : ℝ) ^ n := by
        have h := congrArg (fun k : ℕ => (k : ℝ)) hcard_eq; push_cast at h
        have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hSp : (0 : ℝ) < (Fintype.card Ω_S : ℝ) := by rw [hcard_S]; positivity
        rw [div_eq_div_iff hSp.ne' h2p.ne']; linarith only [h]
      rw [hcast]; refine hrad.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [Real.rpow_def_of_pos hd_pos]; apply Real.exp_le_exp.mpr
      have hsum : ∑ _l : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
      rw [hsum]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
      have : -(((n : ℝ) * ε) ^ 2) / (2 * (n : ℝ)) = -(n : ℝ) * ε ^ 2 / 2 := by
        field_simp [hn_pos.ne']
      rw [this]
      have hge : 10 * Real.log (d : ℝ) ≤ (n : ℝ) * ε ^ 2 / 2 := by
        have h1 : 32768 * (d : ℝ) ≤ (n : ℝ) * ε ^ 2 / 2 := by
          calc 32768 * (d : ℝ) = ((d : ℝ) * (Real.log (d : ℝ)) ^ 2) * (256 / Real.log (d : ℝ)) ^ 2 / 2 := by
                field_simp [hlog_pos.ne']; ring
            _ ≤ _ := by
                simp only [ε]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hn_lo (sq_nonneg _)) (by norm_num)
        have h2 : Real.log (d : ℝ) ≤ (d : ℝ) := (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
        linarith
      linarith
    have hswap := card_filter_prod_le_of_forall (α := Ω_z) (β := Ω_S)
      (fun _ S => E4 (S, (fun _ => false, fun _ _ => false))) (fun _ => hS)
    have heq_swap : ((Finset.univ.filter E4).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) =
        ((Finset.univ.filter (fun x : Ω_z × Ω_S => E4 (x.2, (fun _ => false, fun _ _ => false)))).card : ℝ) /
        (Fintype.card (Ω_z × Ω_S) : ℝ) := by
      congr 1
      · exact_mod_cast Finset.card_bij (fun (x : Ω_S × Ω_z) _ => (x.2, x.1))
          (fun x hx => by simpa [E4] using hx) (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun x hx => ⟨(x.2, x.1), by simpa [E4] using hx, rfl⟩)
      · exact_mod_cast Fintype.card_congr (Equiv.prodComm Ω_S Ω_z)
    rw [heq_swap]; exact hswap
  have hP5 : ((Finset.univ.filter E5).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) ≤
      8 * (d : ℝ) ^ (-16 : ℝ) := by
    have hper_i : ∀ (i : Fin n) (s_flag : Bool),
        let dvOf : Ω_S → Fin d → ℝ := fun S j =>
          (if s_flag = false then looVp S i j - sigVec p q 1 j else looVm S i j - sigVec p q (-1) j)
        ((Finset.univ.filter (fun S : Ω_S =>
          6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) < |dotProduct (dvOf S) (xVec (S i))|)).card : ℝ) /
          (Fintype.card Ω_S : ℝ) ≤ 2 * (d : ℝ) ^ (-18 : ℝ) := by
      intro i s_flag dvOf
      -- Split `S` into `(S i, S_{-i})` via `Equiv.piSplitAt i`
      let e := Equiv.piSplitAt i (fun _ : Fin n => Fin d → Bool)
      have hcard_split : (Finset.univ.filter (fun S : Ω_S =>
          6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) < |dotProduct (dvOf S) (xVec (S i))|)).card =
          ∑ Srest : ∀ l : {l : Fin n // l ≠ i}, Fin d → Bool,
            (Finset.univ.filter (fun xi : Fin d → Bool =>
              6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
                |dotProduct (dvOf (e.symm (xi, Srest))) (xVec xi)|)).card := by
        simp only [Finset.card_filter]
        rw [← Equiv.sum_comp e.symm]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Srest _ => Finset.sum_congr rfl fun xi _ => by
          simp [e]
      have hindep : ∀ (Srest : ∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) (xi₁ xi₂ : Fin d → Bool),
          dvOf (e.symm (xi₁, Srest)) = dvOf (e.symm (xi₂, Srest)) := by
        intro Srest xi₁ xi₂
        have hMeq : MlooOf (e.symm (xi₁, Srest)) i = MlooOf (e.symm (xi₂, Srest)) i := by
          ext a b; simp only [MlooOf]; congr 1; refine Finset.sum_congr rfl fun l hl => ?_
          have hne : l ≠ i := (Finset.mem_erase.mp hl).1
          have hS : e.symm (xi₁, Srest) l = e.symm (xi₂, Srest) l := by
            simp [e, Equiv.piSplitAt, hne]
          rw [hS]
        have hpair : looVp (e.symm (xi₁, Srest)) i = looVp (e.symm (xi₂, Srest)) i ∧
            looVm (e.symm (xi₁, Srest)) i = looVm (e.symm (xi₂, Srest)) i := by
          have haux : ∀ (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) (hh1 : M₁.IsHermitian) (hh2 : M₂.IsHermitian),
              M₁ = M₂ →
              let g1 := ∀ u : Fin d → ℝ, vecNormSq ((M₁ - targetMat p q).mulVec u) ≤ (2 * ε) ^ 2 * vecNormSq u
              let g2 := ∀ u : Fin d → ℝ, vecNormSq ((M₂ - targetMat p q).mulVec u) ≤ (2 * ε) ^ 2 * vecNormSq u
              (if h : g1 then (hpick_eig M₁ hh1 (2 * ε) (by positivity) (by linarith) h).choose else sigVec p q 1) =
              (if h : g2 then (hpick_eig M₂ hh2 (2 * ε) (by positivity) (by linarith) h).choose else sigVec p q 1) ∧
              (if h : g1 then (hpick_eig M₁ hh1 (2 * ε) (by positivity) (by linarith) h).choose_spec.choose else sigVec p q (-1)) =
              (if h : g2 then (hpick_eig M₂ hh2 (2 * ε) (by positivity) (by linarith) h).choose_spec.choose else sigVec p q (-1)) := by
            intro M₁ M₂ hh1 hh2 hM; subst hM; exact ⟨rfl, rfl⟩
          exact haux _ _ (Mloo_herm (e.symm (xi₁, Srest)) i) (Mloo_herm (e.symm (xi₂, Srest)) i) hMeq
        funext j; dsimp only [dvOf]; cases s_flag <;> simp only [hpair.1, hpair.2]
      have hfib_bd : ∀ Srest : ∀ l : {l : Fin n // l ≠ i}, Fin d → Bool,
          ((Finset.univ.filter (fun xi : Fin d → Bool =>
            6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
              |dotProduct (dvOf (e.symm (xi, Srest))) (xVec xi)|)).card : ℝ) / (2 : ℝ) ^ d ≤
          2 * (d : ℝ) ^ (-18 : ℝ) := fun Srest => by
        let x0 : Fin d → Bool := fun _ => false
        let v := dvOf (e.symm (x0, Srest))
        have hvn : ∑ j : Fin d, v j ^ 2 ≤ (6 * ε) ^ 2 := by
          have hv_bd : vecNorm v ≤ 6 * ε := by
            simp only [v, dvOf]; cases s_flag
            · exact (hloo_dv_norm _ i).1
            · exact (hloo_dv_norm _ i).2
          have := pow_le_pow_left₀ (vecNorm_nonneg v) hv_bd 2; rwa [vecNorm_sq] at this
        have hcongr : Finset.univ.filter (fun xi : Fin d → Bool =>
            6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
              |dotProduct (dvOf (e.symm (xi, Srest))) (xVec xi)|) =
            Finset.univ.filter (fun xi : Fin d → Bool =>
              6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) < |∑ j : Fin d, v j * sgnB (xi j)|) := by
          ext xi; simp [hindep Srest xi x0, v, dotProduct, xVec]
        rw [hcongr]
        by_cases hvs0 : ∑ j : Fin d, v j ^ 2 = 0
        · have hv0 : ∀ j : Fin d, v j = 0 := fun j =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp hvs0 j (Finset.mem_univ j))
          have hempty : Finset.univ.filter (fun xi : Fin d → Bool =>
              6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) < |∑ j : Fin d, v j * sgnB (xi j)|) = ∅ := by
            ext xi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
            simp_rw [hv0, zero_mul, Finset.sum_const_zero, abs_zero]; positivity
          rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
        have hv_pos : 0 < ∑ j : Fin d, v j ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hvs0)
        have hrad := TheoryLab.Support.rademacher_linear_tail (d := d) v
          (t := 6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε)) (by positivity)
        refine hrad.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [Real.rpow_def_of_pos hd_pos]; apply Real.exp_le_exp.mpr
        have hnum : (6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε)) ^ 2 =
            36 * Real.log (d : ℝ) * (6 * ε) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le]; ring
        rw [hnum, neg_div, show Real.log (d : ℝ) * -18 = -(18 * Real.log (d : ℝ)) by ring,
          neg_le_neg_iff, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hvn (by positivity : 0 ≤ 36 * Real.log (d : ℝ))
        linarith only [hmul]
      rw [hcard_S]
      have hsum_le : ((Finset.univ.filter (fun S : Ω_S =>
          6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) < |dotProduct (dvOf S) (xVec (S i))|)).card : ℝ) ≤
          ∑ _Srest : ∀ l : {l : Fin n // l ≠ i}, Fin d → Bool, (2 * (d : ℝ) ^ (-18 : ℝ)) * (2 : ℝ) ^ d := by
        rw [hcard_split, Nat.cast_sum]
        exact Finset.sum_le_sum fun Srest _ => (div_le_iff₀ (by positivity)).mp (hfib_bd Srest)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
      have hc_rest : (Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) : ℝ) * (2 : ℝ) ^ d =
          ((2 : ℝ) ^ d) ^ n := by
        have h1 : Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) = (2 ^ d) ^ (n - 1) := by
          simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]
          rw [Fintype.card_subtype_compl, Fintype.card_fin,
            show Fintype.card {l : Fin n // l = i} = 1 from
              Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩,
            Fintype.card_fin]
        exact_mod_cast (by rw [h1, ← pow_succ, show n - 1 + 1 = n by omega] :
          Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) * 2 ^ d = (2 ^ d) ^ n)
      rw [div_le_iff₀ (by positivity)]
      calc ((Finset.univ.filter (fun S : Ω_S =>
              6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) < |dotProduct (dvOf S) (xVec (S i))|)).card : ℝ)
          ≤ (Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) : ℝ) *
              (2 * (d : ℝ) ^ (-18 : ℝ) * (2 : ℝ) ^ d) := hsum_le
        _ = 2 * (d : ℝ) ^ (-18 : ℝ) *
              ((Fintype.card (∀ l : {l : Fin n // l ≠ i}, Fin d → Bool) : ℝ) * (2 : ℝ) ^ d) := by ring
        _ = 2 * (d : ℝ) ^ (-18 : ℝ) * ((2 : ℝ) ^ d) ^ n := by rw [hc_rest]
    have hS : ((Finset.univ.filter (fun S : Ω_S => E5 (S, (fun _ => false, fun _ _ => false)))).card : ℝ) /
        (Fintype.card Ω_S : ℝ) ≤ 8 * (d : ℝ) ^ (-16 : ℝ) := by
      have hsub5 : Finset.univ.filter (fun S : Ω_S => E5 (S, (fun _ => false, fun _ _ => false))) ⊆
          Finset.univ.biUnion fun i : Fin n =>
            Finset.univ.filter (fun S : Ω_S => 6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
              |dotProduct (fun j => looVp S i j - sigVec p q 1 j) (xVec (S i))|) ∪
            Finset.univ.filter (fun S : Ω_S => 6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
              |dotProduct (fun j => looVm S i j - sigVec p q (-1) j) (xVec (S i))|) := by
        intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E5,
          Finset.mem_biUnion, Finset.mem_union] at hS ⊢; exact hS
      have hle : ((Finset.univ.filter (fun S : Ω_S => E5 (S, (fun _ => false, fun _ _ => false)))).card : ℝ) ≤
          (n : ℝ) * (4 * (d : ℝ) ^ (-18 : ℝ) * (Fintype.card Ω_S : ℝ)) := by
        have hc := (Finset.card_le_card hsub5).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _))
        have hcr : ((Finset.univ.filter (fun S : Ω_S => E5 (S, (fun _ => false, fun _ _ => false)))).card : ℝ) ≤
            ∑ i : Fin n,
            (((Finset.univ.filter (fun S : Ω_S => 6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
              |dotProduct (fun j => looVp S i j - sigVec p q 1 j) (xVec (S i))|)).card : ℝ) +
             ((Finset.univ.filter (fun S : Ω_S => 6 * Real.sqrt (Real.log (d : ℝ)) * (6 * ε) <
              |dotProduct (fun j => looVm S i j - sigVec p q (-1) j) (xVec (S i))|)).card : ℝ)) := by
          exact_mod_cast hc
        refine hcr.trans ?_
        calc _ ≤ ∑ _i : Fin n, (4 * (d : ℝ) ^ (-18 : ℝ) * (Fintype.card Ω_S : ℝ)) :=
              Finset.sum_le_sum fun i _ => by
                have h1 := (div_le_iff₀ (by rw [hcard_S]; positivity)).mp (hper_i i false)
                have h2 := (div_le_iff₀ (by rw [hcard_S]; positivity)).mp (hper_i i true)
                rw [show (4 : ℝ) * (d : ℝ) ^ (-18 : ℝ) * (Fintype.card Ω_S : ℝ) =
                    2 * (d : ℝ) ^ (-18 : ℝ) * (Fintype.card Ω_S : ℝ) +
                    2 * (d : ℝ) ^ (-18 : ℝ) * (Fintype.card Ω_S : ℝ) by ring]
                refine add_le_add ?_ ?_
                · refine (Nat.cast_le.mpr (Finset.card_le_card fun S hS => ?_)).trans h1
                  rw [Finset.mem_filter] at hS ⊢
                  exact ⟨hS.1, by simpa using hS.2⟩
                · refine (Nat.cast_le.mpr (Finset.card_le_card fun S hS => ?_)).trans h2
                  rw [Finset.mem_filter] at hS ⊢
                  exact ⟨hS.1, by simpa using hS.2⟩
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_le_iff₀ (by rw [hcard_S]; positivity)]
      have hn_le_d2 : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
        have hlog2 : (Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hd_pos] at this
          have hlog_le : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by linarith only [this]
          have hsq := pow_le_pow_left₀ hlog_pos.le hlog_le 2
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hd_pos.le] at hsq
          norm_num at hsq
          have hd2 : (16 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
            have h := Real.rpow_le_rpow (Real.exp_pos _).le hd_e20k (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [← Real.exp_mul] at h; norm_num at h; linarith only [h, Real.add_one_le_exp (10000 : ℝ)]
          calc (Real.log (d : ℝ)) ^ 2 ≤ 16 * (d : ℝ) ^ (1 / 2 : ℝ) := hsq
            _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hd2 (by positivity)
            _ = (d : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_left hlog2 hd_pos.le
        linarith only [hn_hi, hmul]
      calc _ ≤ (2 * (d : ℝ) ^ 2) * (4 * (d : ℝ) ^ (-18 : ℝ) * (Fintype.card Ω_S : ℝ)) :=
            hle.trans (mul_le_mul_of_nonneg_right hn_le_d2 (by positivity))
        _ = 8 * ((d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ (-18 : ℝ)) * (Fintype.card Ω_S : ℝ) := by
            rw [show (d : ℝ) ^ (2 : ℝ) = (d : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (d : ℝ) 2]; ring
        _ = 8 * (d : ℝ) ^ (-16 : ℝ) * (Fintype.card Ω_S : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
    have hswap := card_filter_prod_le_of_forall (α := Ω_z) (β := Ω_S)
      (fun _ S => E5 (S, (fun _ => false, fun _ _ => false))) (fun _ => hS)
    have heq_swap : ((Finset.univ.filter E5).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) =
        ((Finset.univ.filter (fun x : Ω_z × Ω_S => E5 (x.2, (fun _ => false, fun _ _ => false)))).card : ℝ) /
        (Fintype.card (Ω_z × Ω_S) : ℝ) := by
      congr 1
      · exact_mod_cast Finset.card_bij (fun (x : Ω_S × Ω_z) _ => (x.2, x.1))
          (fun x hx => by simpa [E5] using hx) (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun x hx => ⟨(x.2, x.1), by simpa [E5] using hx, rfl⟩)
      · exact_mod_cast Fintype.card_congr (Equiv.prodComm Ω_S Ω_z)
    rw [heq_swap]; exact hswap
  have hP6 : ((Finset.univ.filter E6c).card : ℝ) / (Fintype.card (Ω_S × Ω_z) : ℝ) ≤
      36 * Real.log (d : ℝ) * (d : ℝ) ^ (-10 : ℝ) := by
    refine card_filter_prod_le_of_forall (fun S z => E6c (S, z)) fun S => ?_
    by_cases hM : isGoodM S
    · have hspec := (fullSpec S hM).choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨_, _, _, _, _, hdp, hdm, _⟩ := hspec
      have hper_r : ∀ (r : Fin m) (dv : Fin d → ℝ), vecNorm dv ≤ 3 * ε →
          ((Finset.univ.filter (fun z : Ω_z =>
            1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q, sgnB (z.2 r j) * dv j|)).card : ℝ) /
            (Fintype.card Ω_z : ℝ) ≤ 2 * (d : ℝ) ^ (-10 : ℝ) := by
        intro r dv hdv
        let v_bulk : Fin d → ℝ := fun j => if j = p ∨ j = q then 0 else dv j
        have hsum_eq : ∀ ω : Fin d → Bool,
            ∑ j ∈ (Finset.univ.erase p).erase q, sgnB (ω j) * dv j =
              ∑ j : Fin d, v_bulk j * sgnB (ω j) := fun ω => by
          rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ.erase p).erase q)) fun j _ hj => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hj
            simp [v_bulk, hj.symm]]
          exact Finset.sum_congr rfl fun j hj => by
            have hne_q : j ≠ q := (Finset.mem_erase.mp hj).1
            have hne_p : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [v_bulk, hne_p, hne_q, mul_comm]
        have hvn : ∑ j : Fin d, v_bulk j ^ 2 ≤ 9 * ε ^ 2 := by
          calc _ ≤ vecNormSq dv := Finset.sum_le_sum fun j _ => by unfold v_bulk; split_ifs <;> simp [sq_nonneg]
            _ ≤ (3 * ε) ^ 2 := by have := pow_le_pow_left₀ (vecNorm_nonneg dv) hdv 2; rwa [vecNorm_sq] at this
            _ = 9 * ε ^ 2 := by ring
        have hω : ((Finset.univ.filter (fun ω : Fin d → Bool =>
            1 / 8 < |∑ j : Fin d, v_bulk j * sgnB (ω j)|)).card : ℝ) / (2 : ℝ) ^ d ≤
            2 * (d : ℝ) ^ (-10 : ℝ) := by
          by_cases hv0 : ∑ j : Fin d, v_bulk j ^ 2 = 0
          · have hvb0 : ∀ j : Fin d, v_bulk j = 0 := fun j =>
              sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v_bulk k))).mp hv0 j (Finset.mem_univ j))
            have hempty : Finset.univ.filter (fun ω : Fin d → Bool =>
                1 / 8 < |∑ j : Fin d, v_bulk j * sgnB (ω j)|) = ∅ := by
              ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
              simp_rw [hvb0, zero_mul, Finset.sum_const_zero, abs_zero]; norm_num
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
          have hv_pos : 0 < ∑ j : Fin d, v_bulk j ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
          have hrad := TheoryLab.Support.rademacher_linear_tail (d := d) v_bulk (t := 1 / 8) (by norm_num)
          refine hrad.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          rw [Real.rpow_def_of_pos hd_pos]; apply Real.exp_le_exp.mpr
          rw [neg_div, show Real.log (d : ℝ) * -10 = -(10 * Real.log (d : ℝ)) by ring,
            neg_le_neg_iff, le_div_iff₀ (by positivity)]
          have hcap : 10 * Real.log (d : ℝ) * (2 * (9 * ε ^ 2)) ≤ (1 / 8 : ℝ) ^ 2 := by
            simp only [ε]
            rw [show 10 * Real.log (d : ℝ) * (2 * (9 * (256 / Real.log (d : ℝ)) ^ 2)) =
              180 * 256 ^ 2 / Real.log (d : ℝ) by field_simp [hlog_pos.ne']; ring,
              div_le_iff₀ hlog_pos]
            have hconst : (180 * 256 ^ 2 * 64 : ℝ) ≤ Real.exp 20000 := by
              have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) h1.le 30
              rw [← Real.exp_nat_mul] at h2; norm_num at h2
              linarith only [h2, Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 20000)]
            linarith only [hconst, hlog_ge_e20k]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvn (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans hcap
        -- Pull back from `ω : Fin d → Bool` to `z : Ω_z` (coordinate `r`)
        let e := Equiv.piSplitAt r (fun _ : Fin m => Fin d → Bool)
        have hc : (Finset.univ.filter (fun z : Ω_z =>
            1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q, sgnB (z.2 r j) * dv j|)).card =
            Fintype.card (Fin m → Bool) *
            Fintype.card (∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool) *
            (Finset.univ.filter (fun ω : Fin d → Bool =>
              1 / 8 < |∑ j : Fin d, v_bulk j * sgnB (ω j)|)).card := by
          simp_rw [hsum_eq]
          rw [Finset.card_filter, Fintype.sum_prod_type]; dsimp only
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
          congr 1; rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          have : ∑ ω : Fin d → Bool, ∑ rest : ∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool,
              (if 1 / 8 < |∑ j : Fin d, v_bulk j * sgnB (e.symm (ω, rest) r j)| then 1 else 0) =
              ∑ ω : Fin d → Bool, Fintype.card (∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool) *
                (if 1 / 8 < |∑ j : Fin d, v_bulk j * sgnB (ω j)| then 1 else 0) :=
            Finset.sum_congr rfl fun ω _ => by
              simp [e, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          rw [this, ← Finset.mul_sum, Finset.card_filter]
        have htot : (Fintype.card Ω_z : ℝ) =
            (Fintype.card (Fin m → Bool) : ℝ) *
            (Fintype.card (∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool) : ℝ) * (2 : ℝ) ^ d := by
          have h1 : Fintype.card (∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool) = (2 ^ d) ^ (m - 1) := by
            simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]
            rw [Fintype.card_subtype_compl, Fintype.card_fin,
              show Fintype.card {r' : Fin m // r' = r} = 1 from
                Fintype.card_eq_one_iff.mpr ⟨⟨r, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩,
              Fintype.card_fin]
          rw [hcard_z, h1]; simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_bool, Fintype.card_fin]
          exact_mod_cast (by rw [mul_assoc, ← pow_succ, show m - 1 + 1 = m by omega] :
            2 ^ m * (2 ^ d) ^ m = 2 ^ m * (2 ^ d) ^ (m - 1) * 2 ^ d)
        rw [hc, Nat.cast_mul, Nat.cast_mul, htot]
        have hc1 : (0 : ℝ) < (Fintype.card (Fin m → Bool) : ℝ) := by positivity
        have hc2 : (0 : ℝ) < (Fintype.card (∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool) : ℝ) := by positivity
        rw [show (Fintype.card (Fin m → Bool) : ℝ) * (Fintype.card (∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool) : ℝ) *
            ((Finset.univ.filter (fun ω : Fin d → Bool => 1 / 8 < |∑ j, v_bulk j * sgnB (ω j)|)).card : ℝ) /
            ((Fintype.card (Fin m → Bool) : ℝ) * (Fintype.card (∀ r' : {r' : Fin m // r' ≠ r}, Fin d → Bool) : ℝ) * (2 : ℝ) ^ d) =
          ((Finset.univ.filter (fun ω : Fin d → Bool => 1 / 8 < |∑ j, v_bulk j * sgnB (ω j)|)).card : ℝ) / (2 : ℝ) ^ d by
          field_simp [hc1.ne', hc2.ne']]
        exact hω
      have hsub6 : Finset.univ.filter (fun z : Ω_z => E6c (S, z)) ⊆
          Finset.univ.biUnion fun r : Fin m =>
            Finset.univ.filter (fun z : Ω_z => 1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q,
              sgnB (z.2 r j) * (fullVp S j - sigVec p q 1 j)|) ∪
            Finset.univ.filter (fun z : Ω_z => 1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q,
              sgnB (z.2 r j) * (fullVm S j - sigVec p q (-1) j)|) := by
        intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E6c,
          Finset.mem_biUnion, Finset.mem_union] at hz ⊢; exact hz.2
      have hcr : ((Finset.univ.filter (fun z : Ω_z => E6c (S, z))).card : ℝ) ≤
          ∑ r : Fin m, (((Finset.univ.filter (fun z : Ω_z => 1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q,
            sgnB (z.2 r j) * (fullVp S j - sigVec p q 1 j)|)).card : ℝ) +
          ((Finset.univ.filter (fun z : Ω_z => 1 / 8 < |∑ j ∈ (Finset.univ.erase p).erase q,
            sgnB (z.2 r j) * (fullVm S j - sigVec p q (-1) j)|)).card : ℝ)) := by
        exact_mod_cast (Finset.card_le_card hsub6).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _))
      have hz_pos : (0 : ℝ) < (Fintype.card Ω_z : ℝ) := by rw [hcard_z]; positivity
      rw [div_le_iff₀ hz_pos]
      refine hcr.trans ?_
      calc _ ≤ ∑ _r : Fin m, (4 * (d : ℝ) ^ (-10 : ℝ) * (Fintype.card Ω_z : ℝ)) :=
            Finset.sum_le_sum fun r _ => by
              have h1 := (div_le_iff₀ hz_pos).mp (hper_r r (fun j => fullVp S j - sigVec p q 1 j)
                (by simpa [fullVp, fullSpos, fullKpos, dif_pos hM] using hdp))
              have h2 := (div_le_iff₀ hz_pos).mp (hper_r r (fun j => fullVm S j - sigVec p q (-1) j)
                (by simpa [fullVm, fullSneg, fullKneg, dif_pos hM] using hdm))
              linarith
        _ = (m : ℝ) * (4 * (d : ℝ) ^ (-10 : ℝ) * (Fintype.card Ω_z : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (9 * Real.log (d : ℝ)) * (4 * (d : ℝ) ^ (-10 : ℝ) * (Fintype.card Ω_z : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_hi (by positivity)
        _ = 36 * Real.log (d : ℝ) * (d : ℝ) ^ (-10 : ℝ) * (Fintype.card Ω_z : ℝ) := by ring
    · have hempty : Finset.univ.filter (fun z : Ω_z => E6c (S, z)) = ∅ := by
        ext z; simp [E6c, hM]
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  -- Union bound over all 6 bad events ≤ `d^{-1/4}`!
  have htot_pos : (0 : ℝ) < (Fintype.card (Ω_S × Ω_z) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, hcard_S, hcard_z]; positivity
  have hunion : ((Finset.univ.filter (fun sz : Ω_S × Ω_z => sz ∈ bad)).card : ℝ) ≤
      ((Finset.univ.filter E1).card : ℝ) + ((Finset.univ.filter E2).card : ℝ) +
      ((Finset.univ.filter E3).card : ℝ) + ((Finset.univ.filter E4).card : ℝ) +
      ((Finset.univ.filter E5).card : ℝ) + ((Finset.univ.filter E6c).card : ℝ) := by
    have hs : Finset.univ.filter (fun sz : Ω_S × Ω_z => sz ∈ bad) ⊆
        Finset.univ.filter E1 ∪ Finset.univ.filter E2 ∪ Finset.univ.filter E3 ∪
        Finset.univ.filter E4 ∪ Finset.univ.filter E5 ∪ Finset.univ.filter E6c := by
      intro sz h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h ⊢
      rcases hsub sz h with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inl (Or.inl (Or.inr h4))
      · exact Or.inl (Or.inr h5)
      · exact Or.inr h6
    exact_mod_cast (Finset.card_le_card hs).trans (by
      have := Finset.card_union_le (Finset.univ.filter E1 ∪ Finset.univ.filter E2 ∪ Finset.univ.filter E3 ∪
        Finset.univ.filter E4 ∪ Finset.univ.filter E5) (Finset.univ.filter E6c)
      have := Finset.card_union_le (Finset.univ.filter E1 ∪ Finset.univ.filter E2 ∪ Finset.univ.filter E3 ∪
        Finset.univ.filter E4) (Finset.univ.filter E5)
      have := Finset.card_union_le (Finset.univ.filter E1 ∪ Finset.univ.filter E2 ∪ Finset.univ.filter E3)
        (Finset.univ.filter E4)
      have := Finset.card_union_le (Finset.univ.filter E1 ∪ Finset.univ.filter E2) (Finset.univ.filter E3)
      have := Finset.card_union_le (Finset.univ.filter E1) (Finset.univ.filter E2)
      omega)
  rw [div_le_iff₀ htot_pos] at hP1 hP2 hP3 hP4 hP5 hP6 ⊢
  have hsum_bd :
      1216 * (d : ℝ) ^ (-(1 / 2 : ℝ)) + 6 * (d : ℝ) ^ (-(3 / 4 : ℝ)) +
      4 * Real.exp (-(d : ℝ)) + 2 * (d : ℝ) ^ (-10 : ℝ) +
      8 * (d : ℝ) ^ (-16 : ℝ) + 36 * Real.log (d : ℝ) * (d : ℝ) ^ (-10 : ℝ) ≤
      (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith [Real.add_one_le_exp (20000 : ℝ)]
    have hpow4 : (1272 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le hd_e20k (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.exp_mul] at this; norm_num at this
      linarith [Real.add_one_le_exp (5000 : ℝ)]
    have ht1 : (d : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have ht2 : Real.exp (-(d : ℝ)) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hd_pos]; apply Real.exp_le_exp.mpr
      have := Real.log_le_sub_one_of_pos hd_pos; linarith
    have ht3 : (d : ℝ) ^ (-10 : ℝ) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have ht4 : (d : ℝ) ^ (-16 : ℝ) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    have ht5 : Real.log (d : ℝ) * (d : ℝ) ^ (-10 : ℝ) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hlog : Real.log (d : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; linarith [Real.log_le_sub_one_of_pos hd_pos]
      calc _ ≤ (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-10 : ℝ) := mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = (d : ℝ) ^ (-9 : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
        _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    calc _ ≤ 1272 * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
      _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow4 (by positivity)
      _ = (d : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hd_pos]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hsum_bd htot_pos.le
  linarith only [hunion, hP1, hP2, hP3, hP4, hP5, hP6, hmul]

/-- Concrete regression witness for `D35` Stage 2 primitives:
1. Exact partial-derivative checks `hasDerivAt_empLoss_A/W` and `gdPhase1Step` identity on `(d, m, n) = (2, 1, 1)`;
2. Exact Phase 1 map monotonicity & contraction at `γ = 1/4` (`F(1/4) ≥ 19/60 > 1/4`);
3. Exact `expQuadMat_one_eq_one` and `expQuadMat_xor_eq_target` on `d = 2` (`p = 0, q = 1`). -/
theorem d35_stage2_witness :
    TheoryLab.Support.expQuadMat (d := 2) (fun _ => 1) = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    TheoryLab.Support.expQuadMat (walsh {(0 : Fin 2), 1}) = targetMat (0 : Fin 2) 1 ∧
    (19 / 60 : ℝ) ≤ (3 / 5 : ℝ) * (1 / 4 : ℝ) + (1 / 5 : ℝ) * deriv gatedTanh (2 * (1 / 4 : ℝ)) ∧
    gatedTanh (1 / 2) ≥ 1 / 5 ∧
    (∀ (S : Fin 1 → Fin 2 → Bool) (a : Fin 1 → ℝ) (W : Fin 1 → Fin 2 → ℝ),
      HasDerivAt (fun t : ℝ => empLoss S 0 1 (Function.update a 0 t) W)
        (empGradA S 0 1 a W 0) (a 0) ∧
      HasDerivAt (fun t : ℝ => empLoss S 0 1 a (Function.update W 0 (Function.update (W 0) 0 t)))
        (empGradW S 0 1 a W 0 0) (W 0 0)) := by
  refine ⟨expQuadMat_one_eq_one 2, expQuadMat_xor_eq_target (by decide), ?_, gatedTanh_half_ge, ?_⟩
  · have h := gatedTanh_phase1_map_bounds.1 (1 / 4) (by norm_num) (le_refl _); linarith
  · intro S a W; exact ⟨hasDerivAt_empLoss_A S 0 1 a W 0, hasDerivAt_empLoss_W S 0 1 a W 0 0⟩

end TheoryLab.NNSubRiemannian.D35
