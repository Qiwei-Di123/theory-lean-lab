import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A47ExpanderMixingAlonBoppanaAndResistance
import TheoryLab.NNSubRiemannian.A51BooleanFourierHypercontractivityAndArrow
import TheoryLab.NNSubRiemannian.A52RKHSZaslavskyTropicalAndJL
import TheoryLab.NNSubRiemannian.A55SheafCayleyQRTensorAndFrames
import TheoryLab.NNSubRiemannian.A56HyperbolicQuaternionStiefelChebyshev
import TheoryLab.NNSubRiemannian.A57SSMTustinLovaszOMPKruskalFFT
import TheoryLab.NNSubRiemannian.O55SMWBFGSSinkhornCubicEllipsoid

/-!
# A58 (`A-22`): Full Kruskal (1977) CP-Tensor Uniqueness, Sharp Hyperbolic Gromov Constants
# & `SO(3)` Quaternion Surjectivity, Batson–Spielman–Srivastava (2012) Twice-Ramanujan Spectral
# Sparsifier, KKL (1988) Max-Influence & Chernoff–Sub-Gaussian Johnson–Lindenstrauss

Opens Tier-22 Pillar `A` (256th Lean file), closing gaps across `A-13`, `A-16`, `A-17`, `A-20`,
and `A-21`:

1. **`kruskal_full_uniqueness_theorem`** (`A58 × A57`, closing `A-21`'s `R = 2` gap):
   Over **any** field `K` (finite or infinite, arbitrary characteristic — via `FractionRing K[X]`
   base change and a self-contained combinatorial packing proof of Kruskal's Permutation Lemma!),
   if `HasKRank A kA`, `HasKRank B kB`, `HasKRank C kC` with `kA, kB, kC ≤ R` and
   `2 * R + 2 ≤ kA + kB + kC`, and `[[A, B, C]] = [[A', B', C']]`, then `(A', B', C')` equals
   `(A, B, C)` up to a single column permutation `π : Equiv.Perm (Fin R)` and diagonal scalings
   `α, β, γ : Fin R → K` with `α r * β r * γ r = 1`.
2. **`hyperbolic_sharp_gromov_and_so3_surjectivity`** (`A58 × A56`, closing both `A-20` gaps):
   - Sharp **4-point** Gromov hyperbolicity `δ_4pt = log 2` of `ℍ^d` for **all** `d : ℕ`
     (tightening `A56`'s `2 log 2`), via a direct visual-metric proof
     `exp(-(x | y)_o) ≤ exp(-(x | z)_o) + exp(-(z | y)_o)` using Euclidean Ptolemy + inversion,
     together with ideal-quadrilateral sharpness for all `d ≥ 2` (`∀ δ < log 2, ¬ IsGromovHyperbolic`).
   - Sharp **Rips thin-triangle** hyperbolicity `δ_thin = log(1 + √2)` of `ℍ^d` for **all** `d : ℕ`
     (every point on geodesic `[u, v]` lies within `log(1 + √2)` of `[u, w] ∪ [v, w]`), together
     with ideal-triangle sharpness for all `d ≥ 2`.
   - Full **surjectivity** of the unit quaternion double cover `quatToMat : S³ → SO(3)`
     (reusing `A55.cayley` and `A56.converse_cayley_rodrigues_and_quaternion_so3`!).
3. **`bss_twice_ramanujan_spectral_sparsifier`** (`A58 × A47 × O55`, closing `A-13` BSS gap):
   - Exact **Batson–Spielman–Srivastava (2012)** barrier-potential theorem: for any `d ≥ 1`,
     `∑ i, v_i v_iᵀ = I_d`, and `ε ∈ (0, 1)`, any `k ≥ ⌈d / ε²⌉` yields nonnegative weights
     `s : Fin m → ℝ` with `|supp s| ≤ k` and `(1 - ε)² I_d ⪯ ∑ s_i v_i v_iᵀ ⪯ (1 + ε)² I_d`,
     proved via `O55`'s rank-1 Sherman–Morrison update and Stieltjes potentials `tr((uI - A)⁻¹)`,
     `tr((A - ℓI)⁻¹)`.
   - Weighted **graph Laplacian spectral sparsifier** corollary reusing `A47.graphLap`,
     `A47.IsWeightedGraph`, and `A47.graphLap_quad_eq_dirichlet`: every nonzero weighted graph on
     `Fin n` admits a subgraph with `≤ ⌈(n - 1) / ε²⌉` edges preserving every quadratic form within
     `[(1 - ε)², (1 + ε)²]`.
4. **`kkl_max_influence_and_jl_chernoff`** (`A58 × A51 × A52`, closing `A-16` & `A-17` gaps):
   - **Talagrand / Kahn–Kalai–Linial (1988)** inequality reusing `A51`'s Boolean Fourier/Poincaré
     and small-set expansion `Stab_{1/3}(1_A) ≤ μ^{3/2}`: `I[f] ≥ (1/8) Var(f) log(1 / max_i Inf_i(f))`
     and `∃ i, Inf_i(f) ≥ (1/16) Var(f) (log n / n)` for all `n ≥ 1` and `f : (Fin n → Bool) → Bool`.
   - **Chernoff sub-Gaussian Johnson–Lindenstrauss** reusing `A52.rademacher_subgaussian_mgf`,
     `A52.rademacher_row_moments`, and `A52.achlioptasNormSq`: 1-row Gaussian-randomized upper MGF
     `≤ exp(s + 2s²)` (`0 ≤ s ≤ 1/4`) & Taylor lower MGF `≤ exp(-s + (3/2)s²)`, two-sided tail
     `≤ 2 exp(-k ε² / 8)`, and `O(ε⁻² log N)` JL embedding existence for `16 log N < k ε²`
     (exponentially improving `A52`'s `O(N² / ε²)` Chebyshev bound!).
5. **`kruskal_gromov_bss_kkl_jl_a58_witness`**: concrete finite witnesses for all four sections.
-/

namespace TheoryLab.NNSubRiemannian.A58

open scoped BigOperators Matrix

/-! ### Section 1: Full Kruskal (1977) CP-Tensor Uniqueness Over Any Field (`A58 × A57`) -/

section Kruskal

/-- Support (Hamming weight) finset of a vector `v : Fin R → K`. -/
private noncomputable def vecSupp {K : Type*} [Zero K] {R : ℕ} (v : Fin R → K) : Finset (Fin R) := by
  classical
  exact Finset.univ.filter fun r => v r ≠ 0

private lemma mem_vecSupp {K : Type*} [Zero K] {R : ℕ} (v : Fin R → K) (r : Fin R) :
    r ∈ vecSupp v ↔ v r ≠ 0 := by
  classical
  simp [vecSupp]

/-- Existence of a `K`-linear functional separating a nonzero vector from `0`. -/
private lemma exists_functional_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[K] K, φ v = 1 := by
  let L : Submodule K V := Submodule.span K ({v} : Set V)
  let φ0 : K →ₗ[K] V := LinearMap.toSpanSingleton K V v
  have hinj : Function.Injective φ0 := fun a b h => by
    have : (a - b) • v = 0 := by rw [sub_smul]; change φ0 a - φ0 b = 0; rw [h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)
  have hrange : LinearMap.range φ0 = L := by
    ext w; simp [φ0, L, Submodule.mem_span_singleton]
  let eL : K ≃ₗ[K] L := LinearEquiv.ofBijective
    (φ0.codRestrict L fun a => by rw [← hrange]; exact ⟨a, rfl⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h),
     fun ⟨w, hw⟩ => by
       rw [← hrange] at hw
       obtain ⟨a, rfl⟩ := hw
       exact ⟨a, Subtype.ext rfl⟩⟩
  obtain ⟨φ, hφ⟩ := eL.symm.toLinearMap.exists_extend
  refine ⟨φ, ?_⟩
  have hmem : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
  have h1 : φ v = eL.symm ⟨v, hmem⟩ := LinearMap.congr_fun hφ ⟨v, hmem⟩
  rw [h1]
  apply eL.injective
  rw [eL.apply_symm_apply]
  apply Subtype.ext
  change v = φ0 1
  simp [φ0]

/-- Separating a vector outside a span in a finite-dimensional coordinate space. -/
private lemma exists_sep_functional {K : Type*} [Field K] {m : ℕ}
    (U : Submodule K (Fin m → K)) {v : Fin m → K} (hv : v ∉ U) :
    ∃ x : Fin m → K, (∀ w ∈ U, x ⬝ᵥ w = 0) ∧ x ⬝ᵥ v = 1 := by
  have hq : U.mkQ v ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero U).mp h)
  obtain ⟨ψ, hψ⟩ := exists_functional_eq_one (K := K) hq
  let φ : (Fin m → K) →ₗ[K] K := ψ.comp U.mkQ
  let x : Fin m → K := fun i => φ (Pi.single i 1)
  have hdot : ∀ w : Fin m → K, x ⬝ᵥ w = φ w := fun w => by
    have hw : w = ∑ i : Fin m, w i • (Pi.single i (1 : K) : Fin m → K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    simp only [dotProduct, x, map_smul, smul_eq_mul, mul_comm]
  refine ⟨x, fun w hw => ?_, ?_⟩
  · rw [hdot w]
    change ψ (U.mkQ w) = 0
    change ψ (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hw, map_zero]
  · rw [hdot v]; exact hψ

/-- Column linear independence is preserved under any field extension `K → L`. -/
private lemma linearIndependent_map_field {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} {ι : Type*} (v : ι → Fin m → K)
    (hv : LinearIndependent K v) :
    LinearIndependent L (fun j i => algebraMap K L (v j i)) := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro s c hrel j0 hj0
  by_contra hc0
  obtain ⟨φ, hφ1⟩ := exists_functional_eq_one (K := K) hc0
  have hKrel : ∑ j ∈ s, φ (c j) • v j = 0 := by
    ext i
    have hi := congrFun hrel i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    have hphi := congrArg φ hi
    rw [map_sum, map_zero] at hphi
    convert hphi using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : c j * algebraMap K L (v j i) = (v j i) • c j := by
      rw [Algebra.smul_def, mul_comm]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  exact one_ne_zero (hφ1.symm.trans (hv s (fun j => φ (c j)) hKrel j0 hj0))

/-- Lifting `HasKRank` along any field extension `K → L`. -/
private lemma hasKRank_map_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m R k : ℕ} (A : Matrix (Fin m) (Fin R) K) (hA : A57.HasKRank A k) :
    A57.HasKRank (A.map (algebraMap K L)) k := fun S hS =>
  linearIndependent_map_field (fun r : {j : Fin R // j ∈ S} => fun i => A i r.val) (hA S hS)

/-- Avoiding finitely many proper intersections of subspaces using an infinite sequence in `L`. -/
private lemma exists_mem_avoid_subspaces {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (t : ℕ → L) (ht : Function.Injective t)
    (W : Submodule L V) (F : Finset (Submodule L V))
    (hF : ∀ H ∈ F, ¬ W ≤ H) :
    ∃ x ∈ W, ∀ H ∈ F, x ∉ H := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert H F' hHF' ih =>
    obtain ⟨x, hxW, hxF'⟩ := ih (fun H' h' => hF H' (Finset.mem_insert_of_mem h'))
    by_cases hxH : x ∈ H
    · have hnot : ¬ W ≤ H := hF H (Finset.mem_insert_self H F')
      obtain ⟨y, hyW, hyH⟩ := SetLike.not_le_iff_exists.mp hnot
      have hbad : ∀ H' ∈ insert H F', ∃ a0 : L, ∀ a : L, x + a • y ∈ H' → a = a0 := by
        intro H' hH'
        by_cases hH'eq : H' = H
        · subst hH'eq
          refine ⟨0, fun a ha => ?_⟩
          have hay : a • y ∈ H' := by
            have := H'.sub_mem ha hxH
            simpa using this
          by_cases ha0 : a = 0
          · exact ha0
          · exfalso; apply hyH
            have := H'.smul_mem a⁻¹ hay
            simpa [smul_smul, ha0] using this
        · have hmemF' : H' ∈ F' := (Finset.mem_insert.mp hH').resolve_left hH'eq
          have hxnot : x ∉ H' := hxF' H' hmemF'
          by_cases hex : ∃ a0 : L, x + a0 • y ∈ H'
          · obtain ⟨a0, ha0⟩ := hex
            refine ⟨a0, fun a ha => ?_⟩
            by_contra hne
            have hsub : (a - a0) • y ∈ H' := by
              have := H'.sub_mem ha ha0
              rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
            have hyH' : y ∈ H' := by
              have := H'.smul_mem (a - a0)⁻¹ hsub
              simpa [smul_smul, sub_ne_zero.mpr hne] using this
            have hxH' : x ∈ H' := by
              have := H'.sub_mem ha0 (H'.smul_mem a0 hyH')
              simpa using this
            exact hxnot hxH'
          · push_neg at hex
            exact ⟨0, fun a ha => (hex a ha).elim⟩
      choose badF hbadF using fun H' : {H' // H' ∈ insert H F'} => hbad H'.val H'.property
      let badSet : Finset L := Finset.univ.image badF
      have hsub : ∃ n : ℕ, t n ∉ badSet := by
        by_contra hall; push_neg at hall
        have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (badSet.card + 1))))
          (fun i => t i.val)
          (fun i _ => hall i.val)
          (fun i _ j _ h => Fin.ext (ht h))
        simp [Finset.card_fin] at hle
      obtain ⟨n, hn⟩ := hsub
      refine ⟨x + t n • y, W.add_mem hxW (W.smul_mem (t n) hyW), fun H' hH' hmem => ?_⟩
      have heq := hbadF ⟨H', hH'⟩ (t n) hmem
      exact hn (heq ▸ Finset.mem_image_of_mem badF (Finset.mem_univ (⟨H', hH'⟩ : {H' // H' ∈ insert H F'})))
    · refine ⟨x, hxW, fun H' hH' => ?_⟩
      rcases Finset.mem_insert.mp hH' with rfl | h'
      · exact hxH
      · exact hxF' H' h'

/-- Elementary rank lower bound for `A * diag(v) * Bᵀ` from Kruskal ranks of `A` and `B`. -/
private lemma rank_bound_diag_supp {L : Type*} [Field L] {m₁ m₂ R kA kB : ℕ}
    (A : Matrix (Fin m₁) (Fin R) L) (B : Matrix (Fin m₂) (Fin R) L)
    (hA : A57.HasKRank A kA) (hB : A57.HasKRank B kB)
    (v : Fin R → L) (v' : Fin R → L)
    (A' : Matrix (Fin m₁) (Fin R) L) (B' : Matrix (Fin m₂) (Fin R) L)
    (hM : ∀ i j, ∑ r : Fin R, v r * A i r * B j r = ∑ r : Fin R, v' r * A' i r * B' j r)
    (hkAR : kA ≤ R) (hkBR : kB ≤ R)
    (hcap : (vecSupp v').card < kA + kB - R) (hsum : R ≤ kA + kB) :
    (vecSupp v).card ≤ (vecSupp v').card := by
  classical
  set S := vecSupp v
  set S' := vecSupp v'
  -- The linear map M : (Fin m₂ → L) →ₗ[L] (Fin m₁ → L), (M w)_i = ∑_j M_{ij} w_j
  let M : (Fin m₂ → L) →ₗ[L] (Fin m₁ → L) :=
    (Matrix.mulVecLin (fun i j => ∑ r : Fin R, v r * A i r * B j r))
  -- Upper bound: finrank (range M) ≤ S'.card
  have hupper : Module.finrank L (LinearMap.range M) ≤ S'.card := by
    let U' : Submodule L (Fin m₁ → L) := Submodule.span L ((fun r : {r // r ∈ S'} => fun i => A' i r.val) '' Set.univ)
    have hle : LinearMap.range M ≤ U' := by
      rintro _ ⟨w, rfl⟩
      have hvec : M w = ∑ r ∈ S', (v' r * ∑ j : Fin m₂, B' j r * w j) • (fun i => A' i r) := by
        ext i
        change ∑ j : Fin m₂, (∑ r : Fin R, v r * A i r * B j r) * w j = _
        simp_rw [hM i]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hdrop : ∑ r : Fin R, ∑ j : Fin m₂, v' r * A' i r * B' j r * w j =
            ∑ r ∈ S', ∑ j : Fin m₂, v' r * A' i r * B' j r * w j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          have hv0 : v' r = 0 := not_not.mp (by rwa [mem_vecSupp] at hr)
          simp [hv0]
        rw [hdrop]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hvec]
      refine U'.sum_mem fun r hr => U'.smul_mem _ (Submodule.subset_span ⟨⟨r, hr⟩, Set.mem_univ _, rfl⟩)
    calc Module.finrank L (LinearMap.range M)
        ≤ Module.finrank L U' := Submodule.finrank_mono hle
      _ ≤ (S'.image fun r i => A' i r).card := by
          have hset : U' = Submodule.span L ((S'.image fun r i => A' i r : Finset (Fin m₁ → L)) : Set (Fin m₁ → L)) := by
            dsimp [U']; congr 1; ext w; simp
          rw [hset]; exact finrank_span_finset_le_card _
      _ ≤ S'.card := Finset.card_image_le
  -- Lower bound: finrank (range M) ≥ min S.card (kA + kB - R)
  have hlower : min S.card (kA + kB - R) ≤ Module.finrank L (LinearMap.range M) := by
    let colA : {r // r ∈ S} → (Fin m₁ → L) := fun r i => A i r.val
    let colB : {r // r ∈ S} → (Fin m₂ → L) := fun r j => B j r.val
    let fA : ({r // r ∈ S} → L) →ₗ[L] (Fin m₁ → L) :=
      { toFun := fun c i => ∑ r : {r // r ∈ S}, v r.val * A i r.val * c r
        map_add' := fun c d => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a c => by ext i; simp [Finset.mul_sum, mul_left_comm, mul_comm] }
    let fB : (Fin m₂ → L) →ₗ[L] ({r // r ∈ S} → L) :=
      { toFun := fun w r => ∑ j : Fin m₂, B j r.val * w j
        map_add' := fun w u => by ext r; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a w => by ext r; simp [Finset.mul_sum, mul_left_comm, mul_comm] }
    have hcomp : M = fA.comp fB := LinearMap.ext fun w => funext fun i => by
      change ∑ j : Fin m₂, (∑ r : Fin R, v r * A i r * B j r) * w j =
        ∑ r : {r // r ∈ S}, v r.val * A i r.val * (∑ j : Fin m₂, B j r.val * w j)
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hdrop : ∑ r : Fin R, ∑ j : Fin m₂, v r * A i r * B j r * w j =
          ∑ r ∈ S, ∑ j : Fin m₂, v r * A i r * B j r * w j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        have hv0 : v r = 0 := not_not.mp (by rwa [mem_vecSupp] at hr)
        simp [hv0]
      rw [hdrop, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    -- Pick maximal linearly independent subsets SA, SB ⊆ S of sizes min(|S|, kA), min(|S|, kB)
    have hrankA : min S.card kA ≤ Module.finrank L (LinearMap.range fA) := by
      obtain ⟨TA, hTA_sub, hTA_card⟩ := Finset.exists_subset_card_eq (min_le_left S.card kA)
      have hli := hA TA (hTA_card.le.trans (min_le_right _ _))
      have hli_fA : LinearIndependent L (fun r : {j // j ∈ TA} => fA (Pi.single ⟨r.val, hTA_sub r.property⟩ 1)) := by
        rw [linearIndependent_iff'] at hli ⊢
        intro t c hrel r0 hr0
        have hzero : ∑ r ∈ t, (c r * v r.val) • colA ⟨r.val, hTA_sub r.property⟩ = 0 := by
          ext i
          have hi := congrFun hrel i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fA,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, colA] at hi ⊢
          convert hi using 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsum_single : ∑ x : {r // r ∈ S}, v x.val * A i x.val *
              (if x = ⟨r.val, hTA_sub r.property⟩ then (1 : L) else 0) =
              v r.val * A i r.val := by
            rw [Finset.sum_eq_single ⟨r.val, hTA_sub r.property⟩]
            · simp
            · intro b _ hb; simp [hb]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [hsum_single]; ring
        have hcv := hli t (fun r => c r * v r.val) hzero r0 hr0
        exact (mul_eq_zero.mp hcv).resolve_right ((mem_vecSupp v r0.val).mp (hTA_sub r0.property))
      let img := Submodule.span L (Set.range (fun r : {j // j ∈ TA} => fA (Pi.single ⟨r.val, hTA_sub r.property⟩ 1)))
      have hle_img : img ≤ LinearMap.range fA := Submodule.span_le.mpr (by
        rintro _ ⟨r, rfl⟩; exact ⟨_, rfl⟩)
      calc min S.card kA = TA.card := hTA_card.symm
        _ = Fintype.card {j // j ∈ TA} := by simp
        _ = Module.finrank L img := (finrank_span_eq_card hli_fA).symm
        _ ≤ Module.finrank L (LinearMap.range fA) := Submodule.finrank_mono hle_img
    have hrankB : min S.card kB ≤ Module.finrank L (LinearMap.range fB) := by
      obtain ⟨TB, hTB_sub, hTB_card⟩ := Finset.exists_subset_card_eq (min_le_left S.card kB)
      have hli := hB TB (hTB_card.le.trans (min_le_right _ _))
      -- Dual vectors show projection to TB is surjective, hence finrank (range fB) ≥ |TB|
      let projTB : ({r // r ∈ S} → L) →ₗ[L] ({j // j ∈ TB} → L) :=
        { toFun := fun c r => c ⟨r.val, hTB_sub r.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsurj : Function.Surjective (projTB.comp fB) := by
        intro target
        have hspan_sep : ∀ r0 : {j // j ∈ TB},
            (fun j => B j r0.val) ∉ Submodule.span L
              ((fun r : {j // j ∈ TB} => fun j => B j r.val) '' {r | r ≠ r0}) := by
          intro r0 hmem
          rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
          obtain ⟨l, hl_supp, hl_eq⟩ := hmem
          let c : {j // j ∈ TB} → L := fun r => if r = r0 then 1 else -l r
          have hrel : ∑ r : {j // j ∈ TB}, c r • (fun j => B j r.val) = 0 := by
            ext j
            have hj := congrFun hl_eq j
            simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c] at hj ⊢
            have hl0 : l r0 = 0 := by
              by_contra hne
              have : r0 ∈ l.support := Finsupp.mem_support_iff.mpr hne
              have := hl_supp this; exact this rfl
            have hsum_l : ∑ x ∈ l.support, l x * B j x.val = ∑ x : {j // j ∈ TB}, l x * B j x.val :=
              Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
                simp [Finsupp.notMem_support_iff.mp hx]
            rw [hsum_l] at hj
            have hsplit : ∑ x : {j // j ∈ TB}, (if x = r0 then (1 : L) else -l x) * B j x.val =
                B j r0.val - ∑ x : {j // j ∈ TB}, l x * B j x.val := by
              have : ∑ x : {j // j ∈ TB}, (if x = r0 then (1 : L) else -l x) * B j x.val =
                  ∑ x : {j // j ∈ TB}, ((if x = r0 then (1 : L) else 0) * B j x.val - l x * B j x.val) :=
                Finset.sum_congr rfl fun x _ => by
                  by_cases hx : x = r0 <;> simp [hx, hl0]
              rw [this, Finset.sum_sub_distrib]
              simp
            rw [hsplit, hj, sub_self]
          have h1 := Fintype.linearIndependent_iff.mp hli c hrel r0
          simp [c] at h1
        have hdual : ∀ r0 : {j // j ∈ TB}, ∃ w : Fin m₂ → L,
            (∀ r : {j // j ∈ TB}, r ≠ r0 → w ⬝ᵥ (fun j => B j r.val) = 0) ∧
            w ⬝ᵥ (fun j => B j r0.val) = 1 := fun r0 => by
          obtain ⟨w, hw0, hw1⟩ := exists_sep_functional _ (hspan_sep r0)
          exact ⟨w, fun r hr => hw0 _ (Submodule.subset_span ⟨r, hr, rfl⟩), hw1⟩
        choose wB hwB0 hwB1 using hdual
        refine ⟨∑ r0 : {j // j ∈ TB}, target r0 • wB r0, ?_⟩
        ext r
        simp only [LinearMap.comp_apply, projTB, fB, LinearMap.coe_mk, AddHom.coe_mk]
        have : ∑ j : Fin m₂, B j r.val * (∑ r0 : {j // j ∈ TB}, target r0 • wB r0) j =
            ∑ r0 : {j // j ∈ TB}, target r0 * (wB r0 ⬝ᵥ (fun j => B j r.val)) := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, dotProduct]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun j _ => by ring
        rw [this, Finset.sum_eq_single r]
        · rw [hwB1 r, mul_one]
        · intro r0 _ hr0; rw [hwB0 r0 r hr0.symm, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      calc min S.card kB = TB.card := hTB_card.symm
        _ = Module.finrank L ({j // j ∈ TB} → L) := by simp
        _ = Module.finrank L (LinearMap.range (projTB.comp fB)) := by
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
        _ ≤ Module.finrank L (LinearMap.range fB) := by
            have := LinearMap.finrank_range_le (projTB.domRestrict (LinearMap.range fB))
            have hreq : LinearMap.range (projTB.domRestrict (LinearMap.range fB)) =
                LinearMap.range (projTB.comp fB) := by
              ext y; simp [LinearMap.mem_range]
            rw [hreq] at this; exact this
    -- Rank-nullity on fA restricted to range fB
    have hkerA : Module.finrank L (LinearMap.ker fA) + Module.finrank L (LinearMap.range fA) = S.card := by
      have := LinearMap.finrank_range_add_finrank_ker fA
      simp only [Module.finrank_pi, Fintype.card_coe] at this
      linarith
    let fAr : LinearMap.range fB →ₗ[L] (Fin m₁ → L) := fA.domRestrict (LinearMap.range fB)
    have hrange_eq : LinearMap.range fAr = LinearMap.range M := by
      ext y; simp [fAr, hcomp, LinearMap.mem_range]
    have hrn : Module.finrank L (LinearMap.range fAr) + Module.finrank L (LinearMap.ker fAr) =
        Module.finrank L (LinearMap.range fB) := LinearMap.finrank_range_add_finrank_ker fAr
    have hker_le : Module.finrank L (LinearMap.ker fAr) ≤ Module.finrank L (LinearMap.ker fA) := by
      let inc : LinearMap.ker fAr →ₗ[L] LinearMap.ker fA :=
        { toFun := fun x => ⟨x.val.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective fun x y h =>
        Subtype.ext (Subtype.ext (show (inc x).val = (inc y).val from congrArg Subtype.val h))
    rw [← hrange_eq]
    have hS_le_R : S.card ≤ R := by simpa using Finset.card_le_univ S
    omega
  omega

/-- Key combinatorial packing bound powering Kruskal's Permutation Lemma for all `3 ≤ k < R`:
if `ℳ` is a family of subsets of `Fin R` with `2 ≤ |M| ≤ k - 1` and `∀ M₁ ≠ M₂ ∈ ℳ, k + 1 ≤ |M₁ ∪ M₂|`,
then the number of `(k - 1)`-subsets containing some `M ∈ ℳ` is strictly less than `C(R - 1, k - 2)`. -/
private lemma kruskal_packing_lt {R k : ℕ} (hk : 3 ≤ k) (hR : k < R)
    (ℳ : Finset (Finset (Fin R)))
    (hsz_lo : ∀ M ∈ ℳ, 2 ≤ M.card)
    (hsz_hi : ∀ M ∈ ℳ, M.card ≤ k - 1)
    (hunion : ∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, M₁ ≠ M₂ → k + 1 ≤ (M₁ ∪ M₂).card) :
    ((Finset.univ.powersetCard (k - 1)).filter fun V => ∃ M ∈ ℳ, M ⊆ V).card <
      Nat.choose (R - 1) (k - 2) := by
  classical
  set ℱ := (Finset.univ.powersetCard (k - 1)).filter fun V => ∃ M ∈ ℳ, M ⊆ V
  -- Bound 0: for any M of size s ≤ k - 1, #{V of size k-1 : M ⊆ V} = C(R - s, k - 1 - s)
  have hcover_M : ∀ M : Finset (Fin R), M.card ≤ k - 1 →
      ((Finset.univ.powersetCard (k - 1)).filter (fun V => M ⊆ V)).card =
        Nat.choose (R - M.card) (k - 1 - M.card) := by
    intro M hM
    let e : {V : Finset (Fin R) // V ∈ (Finset.univ.powersetCard (k - 1)).filter (fun V => M ⊆ V)} ≃
        {T : Finset (Fin R) // T ∈ (Finset.univ \ M).powersetCard (k - 1 - M.card)} :=
      { toFun := fun ⟨V, hV⟩ =>
          ⟨V \ M, by
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hV
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl M),
              by rw [Finset.card_sdiff_of_subset hV.2, hV.1]⟩⟩
        invFun := fun ⟨T, hT⟩ =>
          ⟨T ∪ M, by
            rw [Finset.mem_powersetCard] at hT
            have hdisj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
              (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxM
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hT.2]; omega, Finset.subset_union_right⟩⟩
        left_inv := fun ⟨V, hV⟩ => Subtype.ext (by
          simp only [Finset.mem_filter] at hV; exact Finset.sdiff_union_of_subset hV.2)
        right_inv := fun ⟨T, hT⟩ => Subtype.ext (by
          rw [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint T M := Finset.disjoint_left.mpr fun x hxT hxM =>
            (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxM
          exact Finset.union_sdiff_cancel_right hdisj) }
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ M),
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  -- Exact equality |ℱ| = ∑ M ∈ ℳ, C(R - |M|, k - 1 - |M|)
  have hℱ_eq : ℱ.card = ∑ M ∈ ℳ, Nat.choose (R - M.card) (k - 1 - M.card) := by
    have hbi : ℱ = ℳ.biUnion fun M => (Finset.univ.powersetCard (k - 1)).filter (fun V => M ⊆ V) := by
      ext V; simp only [ℱ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun ⟨hVc, M, hM, hMV⟩ => ⟨M, hM, hVc, hMV⟩, fun ⟨M, hM, hVc, hMV⟩ => ⟨hVc, M, hM, hMV⟩⟩
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun M hM => hcover_M M (hsz_hi M hM)
    · intro M₁ hM₁ M₂ hM₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro V hV₁ hV₂
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hV₁ hV₂
      have hu : M₁ ∪ M₂ ⊆ V := Finset.union_subset hV₁.2 hV₂.2
      have := Finset.card_le_card hu
      have := hunion M₁ hM₁ M₂ hM₂ hne
      omega
  -- Monotonicity: C(R - s, k - 1 - s) ≤ C(R - 2, k - 3) for 2 ≤ s ≤ k - 1 < R
  have hchoose_anti : ∀ s, 2 ≤ s → s ≤ k - 1 →
      Nat.choose (R - s) (k - 1 - s) ≤ Nat.choose (R - 2) (k - 3) := by
    intro s hs2 hsk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs2
    induction d with
    | zero => simp [Nat.sub_sub]
    | succ d ih =>
      have h1 : Nat.choose (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1))) ≤
          Nat.choose (R - (2 + d)) (k - 1 - (2 + d)) := by
        rw [show R - (2 + d) = (R - (2 + (d + 1))) + 1 by omega,
            show k - 1 - (2 + d) = (k - 1 - (2 + (d + 1))) + 1 by omega,
            Nat.choose_succ_succ]
        omega
      exact h1.trans (ih (by omega) (by omega))
  -- Trivial cases |ℳ| = 0, |ℳ| = 1
  by_cases hM0 : ℳ = ∅
  · rw [hℱ_eq, hM0, Finset.sum_empty]
    exact Nat.choose_pos (by omega)
  have hMne : ℳ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM0
  by_cases hM1 : ℳ.card = 1
  · obtain ⟨M0, rfl⟩ := Finset.card_eq_one.mp hM1
    rw [hℱ_eq, Finset.sum_singleton]
    calc Nat.choose (R - M0.card) (k - 1 - M0.card)
        ≤ Nat.choose (R - 2) (k - 3) := hchoose_anti _ (hsz_lo M0 (Finset.mem_singleton_self _))
          (hsz_hi M0 (Finset.mem_singleton_self _))
      _ < Nat.choose (R - 2) (k - 3) + Nat.choose (R - 2) (k - 2) :=
          Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
      _ = Nat.choose (R - 1) (k - 2) := by
          rw [show R - 1 = (R - 2) + 1 by omega, show k - 2 = (k - 3) + 1 by omega,
              Nat.choose_succ_succ]
  -- Now |ℳ| ≥ 2; pick M0 minimizing |M|
  obtain ⟨M0, hM0_mem, hM0_min⟩ := Finset.exists_min_image ℳ Finset.card hMne
  set s := M0.card
  have hs2 : 2 ≤ s := hsz_lo M0 hM0_mem
  have hsk : s ≤ k - 1 := hsz_hi M0 hM0_mem
  set ℳ' := ℳ.erase M0
  have hsum_split : ℱ.card = Nat.choose (R - s) (k - 1 - s) +
      ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - 1 - M.card) := by
    rw [hℱ_eq, ← Finset.add_sum_erase _ _ hM0_mem]
  have hM'_ge_t : ∀ M ∈ ℳ', max s (k + 1 - s) ≤ M.card := fun M hM => by
    have hMmem : M ∈ ℳ := Finset.mem_of_mem_erase hM
    have hne : M0 ≠ M := (Finset.ne_of_mem_erase hM).symm
    have h1 : s ≤ M.card := hM0_min M hMmem
    have h2 : (M0 ∪ M).card ≤ M0.card + M.card := Finset.card_union_le M0 M
    have h3 : k + 1 ≤ (M0 ∪ M).card := hunion M0 hM0_mem M hMmem hne
    exact max_le h1 (by omega)
  -- (E)-packing: (k-2)-subsets E with |M \ E| = 1 are disjoint across ℳ!
  have hpack_E : ∑ M ∈ ℳ, M.card * Nat.choose (R - M.card) (k - 1 - M.card) ≤
      Nat.choose R (k - 2) := by
    let ℬ : Finset (Fin R) → Finset (Finset (Fin R)) := fun M =>
      (Finset.univ.powersetCard (k - 2)).filter fun E => (M \ E).card = 1
    have hcard_B : ∀ M : Finset (Fin R), M.card ≤ k - 1 →
        (ℬ M).card = M.card * Nat.choose (R - M.card) (k - 1 - M.card) := by
      intro M hM
      have hbi : ℬ M = M.biUnion fun x =>
          ((Finset.univ \ M).powersetCard (k - 1 - M.card)).image (fun T => T ∪ (M.erase x)) := by
        ext E
        simp only [ℬ, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hEc, hdiff⟩
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
          have hxM : x ∈ M := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
          refine ⟨x, hxM, E \ M, ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl M), ?_⟩, ?_⟩
          · have hME : M.erase x ⊆ E := fun y hy => by
              by_contra hyE
              have : y ∈ M \ E := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hy, hyE⟩
              rw [hx, Finset.mem_singleton] at this
              exact (Finset.ne_of_mem_erase hy) this
            have hdisj : Disjoint (E \ M) (M.erase x) := Finset.disjoint_left.mpr fun y h1 h2 =>
              (Finset.mem_sdiff.mp h1).2 (Finset.mem_of_mem_erase h2)
            have hun : (E \ M) ∪ (M.erase x) = E := by
              ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro (⟨hE, _⟩ | ⟨_, hM'⟩)
                · exact hE
                · exact hME (Finset.mem_erase.mpr ⟨by assumption, hM'⟩)
              · intro hyE
                by_cases hyM : y ∈ M
                · right; refine ⟨fun hyx => (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2 (hyx ▸ hyE), hyM⟩
                · left; exact ⟨hyE, hyM⟩
            have hcard_un : (E \ M).card + (M.erase x).card = E.card := by
              rw [← Finset.card_union_of_disjoint hdisj, hun]
            rw [Finset.card_erase_of_mem hxM, hEc] at hcard_un
            have : 1 ≤ M.card := Finset.card_pos.mpr ⟨x, hxM⟩
            omega
          · ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · rintro (⟨hE, _⟩ | ⟨hyx, hyM⟩)
              · exact hE
              · by_contra hyE
                have : y ∈ M \ E := Finset.mem_sdiff.mpr ⟨hyM, hyE⟩
                rw [hx, Finset.mem_singleton] at this
                exact hyx this
            · intro hyE
              by_cases hyM : y ∈ M
              · right; exact ⟨fun hyx => (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2 (hyx ▸ hyE), hyM⟩
              · left; exact ⟨hyE, hyM⟩
        · rintro ⟨x, hxM, T, ⟨hTsub, hTc⟩, rfl⟩
          have hdisj : Disjoint T (M.erase x) := Finset.disjoint_left.mpr fun y hyT hyM =>
            (Finset.mem_sdiff.mp (hTsub hyT)).2 (Finset.mem_of_mem_erase hyM)
          have hxT : x ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 hxM
          refine ⟨?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hTc, Finset.card_erase_of_mem hxM]
            have : 1 ≤ M.card := Finset.card_pos.mpr ⟨x, hxM⟩
            omega
          · have hsd : M \ (T ∪ M.erase x) = {x} := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hyM, hnot⟩
                push_neg at hnot
                by_contra hyx
                exact hnot.2 hyx hyM
              · rintro rfl; exact ⟨hxM, fun h => h.elim hxT (fun h' => h'.1 rfl)⟩
            rw [hsd, Finset.card_singleton]
      rw [hbi, Finset.card_biUnion]
      · calc ∑ x ∈ M, (((Finset.univ \ M).powersetCard (k - 1 - M.card)).image (fun T => T ∪ M.erase x)).card
            = ∑ _x ∈ M, Nat.choose (R - M.card) (k - 1 - M.card) := by
              refine Finset.sum_congr rfl fun x hxM => ?_
              rw [Finset.card_image_of_injOn]
              · simp [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ M)]
              · intro T₁ hT₁ T₂ hT₂ heq
                rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
                have hd1 : Disjoint T₁ (M.erase x) := Finset.disjoint_left.mpr fun y hy1 hy2 =>
                  (Finset.mem_sdiff.mp (hT₁.1 hy1)).2 (Finset.mem_of_mem_erase hy2)
                have hd2 : Disjoint T₂ (M.erase x) := Finset.disjoint_left.mpr fun y hy1 hy2 =>
                  (Finset.mem_sdiff.mp (hT₂.1 hy1)).2 (Finset.mem_of_mem_erase hy2)
                calc T₁ = (T₁ ∪ M.erase x) \ M.erase x := (Finset.union_sdiff_cancel_right hd1).symm
                  _ = (T₂ ∪ M.erase x) \ M.erase x := congrArg (· \ M.erase x) heq
                  _ = T₂ := Finset.union_sdiff_cancel_right hd2
          _ = M.card * Nat.choose (R - M.card) (k - 1 - M.card) := by simp
      · intro x₁ hx₁ x₂ hx₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro E hE₁ hE₂
        simp only [Finset.mem_image, Finset.mem_powersetCard] at hE₁ hE₂
        obtain ⟨T₁, ⟨hT₁, _⟩, rfl⟩ := hE₁
        obtain ⟨T₂, ⟨hT₂, _⟩, heq⟩ := hE₂
        have : x₁ ∈ T₁ ∪ M.erase x₁ := heq.symm ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hx₁⟩)
        rcases Finset.mem_union.mp this with hx₁T | hx₁M
        · exact (Finset.mem_sdiff.mp (hT₁ hx₁T)).2 hx₁
        · exact (Finset.mem_erase.mp hx₁M).1 rfl
    have hdisj_B : Set.PairwiseDisjoint (ℳ : Set (Finset (Fin R))) ℬ := by
      intro M₁ hM₁ M₂ hM₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro E hE₁ hE₂
      simp only [ℬ, Finset.mem_filter, Finset.mem_powersetCard] at hE₁ hE₂
      have hsub : M₁ ∪ M₂ ⊆ E ∪ (M₁ \ E) ∪ (M₂ \ E) := fun x hx => by
        by_cases hxE : x ∈ E
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxE)
        · rcases Finset.mem_union.mp hx with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, hxE⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, hxE⟩)
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hge := hunion M₁ hM₁ M₂ hM₂ hne
      omega
    calc ∑ M ∈ ℳ, M.card * Nat.choose (R - M.card) (k - 1 - M.card)
        = ∑ M ∈ ℳ, (ℬ M).card := Finset.sum_congr rfl fun M hM => (hcard_B M (hsz_hi M hM)).symm
      _ = (ℳ.biUnion ℬ).card := (Finset.card_biUnion hdisj_B).symm
      _ ≤ (Finset.univ.powersetCard (k - 2)).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun M _ => Finset.filter_subset _ _)
      _ = Nat.choose R (k - 2) := by simp [Finset.card_powersetCard]
  -- (T)-packing: k-subsets T containing M are disjoint across ℳ!
  have hpack_T : ∑ M ∈ ℳ, Nat.choose (R - M.card) (k - M.card) ≤ Nat.choose R k := by
    let 𝒯 : Finset (Fin R) → Finset (Finset (Fin R)) := fun M =>
      (Finset.univ.powersetCard k).filter fun T => M ⊆ T
    have hcard_T : ∀ M : Finset (Fin R), M.card ≤ k →
        (𝒯 M).card = Nat.choose (R - M.card) (k - M.card) := by
      intro M hM
      let e : {T : Finset (Fin R) // T ∈ 𝒯 M} ≃
          {U : Finset (Fin R) // U ∈ (Finset.univ \ M).powersetCard (k - M.card)} :=
        { toFun := fun ⟨T, hT⟩ =>
            ⟨T \ M, by
              simp only [𝒯, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
              rw [Finset.mem_powersetCard]
              exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl M),
                by rw [Finset.card_sdiff_of_subset hT.2, hT.1]⟩⟩
          invFun := fun ⟨U, hU⟩ =>
            ⟨U ∪ M, by
              rw [Finset.mem_powersetCard] at hU
              have hd : Disjoint U M := Finset.disjoint_left.mpr fun x hxU hxM =>
                (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxM
              simp only [𝒯, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
              exact ⟨by rw [Finset.card_union_of_disjoint hd, hU.2]; omega, Finset.subset_union_right⟩⟩
          left_inv := fun ⟨T, hT⟩ => Subtype.ext (by
            simp only [𝒯, Finset.mem_filter] at hT; exact Finset.sdiff_union_of_subset hT.2)
          right_inv := fun ⟨U, hU⟩ => Subtype.ext (by
            rw [Finset.mem_powersetCard] at hU
            have hd : Disjoint U M := Finset.disjoint_left.mpr fun x hxU hxM =>
              (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxM
            exact Finset.union_sdiff_cancel_right hd) }
      have hc := Fintype.card_congr e
      simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ M),
        Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hdisj_T : Set.PairwiseDisjoint (ℳ : Set (Finset (Fin R))) 𝒯 := by
      intro M₁ hM₁ M₂ hM₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      simp only [𝒯, Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
      have := Finset.card_le_card (Finset.union_subset hT₁.2 hT₂.2)
      have := hunion M₁ hM₁ M₂ hM₂ hne
      omega
    calc ∑ M ∈ ℳ, Nat.choose (R - M.card) (k - M.card)
        = ∑ M ∈ ℳ, (𝒯 M).card := Finset.sum_congr rfl fun M hM =>
            (hcard_T M ((hsz_hi M hM).trans (by omega))).symm
      _ = (ℳ.biUnion 𝒯).card := (Finset.card_biUnion hdisj_T).symm
      _ ≤ (Finset.univ.powersetCard k).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun M _ => Finset.filter_subset _ _)
      _ = Nat.choose R k := by simp [Finset.card_powersetCard]
  -- Case s = 2: direct 1-line bound via Fin R \ M0!
  by_cases hs_eq2 : s = 2
  · have hM'_sub : ∀ M ∈ ℳ', M.card = k - 1 ∧ Disjoint M M0 := fun M hM => by
      have hge := hM'_ge_t M hM
      have hhi := hsz_hi M (Finset.mem_of_mem_erase hM)
      have hmc : M.card = k - 1 := by omega
      have hu := hunion M0 hM0_mem M (Finset.mem_of_mem_erase hM) (Finset.ne_of_mem_erase hM).symm
      have hdisj : Disjoint M M0 := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        have hM0c : M0.card = 2 := hs_eq2
        have := Finset.card_union_add_card_inter M M0
        rw [Finset.union_comm] at this
        omega
      exact ⟨hmc, hdisj⟩
    have hM'_card : (k - 1) * ℳ'.card ≤ Nat.choose (R - 2) (k - 2) := by
      let ℰ : Finset (Fin R) → Finset (Finset (Fin R)) := fun M =>
        ((Finset.univ \ M0).powersetCard (k - 2)).filter fun E => E ⊆ M
      have hcard_E : ∀ M ∈ ℳ', (ℰ M).card = k - 1 := fun M hM => by
        obtain ⟨hmc, hdisj⟩ := hM'_sub M hM
        have hMsub : M ⊆ Finset.univ \ M0 := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
        have heq : ℰ M = M.powersetCard (k - 2) := by
          ext E; simp only [ℰ, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
            fun ⟨hsub, hc⟩ => ⟨⟨hsub.trans hMsub, hc⟩, hsub⟩⟩
        rw [heq, Finset.card_powersetCard, hmc, show k - 1 = (k - 2) + 1 by omega,
            Nat.choose_succ_self_right]
      have hdisj_E : Set.PairwiseDisjoint (ℳ' : Set (Finset (Fin R))) ℰ := by
        intro M₁ hM₁ M₂ hM₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro E hE₁ hE₂
        simp only [ℰ, Finset.mem_filter, Finset.mem_powersetCard] at hE₁ hE₂
        have hc1 := (hM'_sub M₁ hM₁).1
        have hc2 := (hM'_sub M₂ hM₂).1
        have hE_sub : E ⊆ M₁ ∩ M₂ := Finset.subset_inter hE₁.2 hE₂.2
        have := Finset.card_le_card hE_sub
        have := Finset.card_union_add_card_inter M₁ M₂
        have := hunion M₁ (Finset.mem_of_mem_erase hM₁) M₂ (Finset.mem_of_mem_erase hM₂) hne
        omega
      calc (k - 1) * ℳ'.card = ∑ _M ∈ ℳ', (k - 1) := by simp [mul_comm]
        _ = ∑ M ∈ ℳ', (ℰ M).card := Finset.sum_congr rfl fun M hM => (hcard_E M hM).symm
        _ = (ℳ'.biUnion ℰ).card := (Finset.card_biUnion hdisj_E).symm
        _ ≤ ((Finset.univ \ M0).powersetCard (k - 2)).card :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun M _ => Finset.filter_subset _ _)
        _ = Nat.choose (R - 2) (k - 2) := by
            simp [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ M0), s, hs_eq2]
    have hb_eq : ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - 1 - M.card) = ℳ'.card := by
      calc ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - 1 - M.card)
          = ∑ _M ∈ ℳ', 1 := Finset.sum_congr rfl fun M hM => by
              rw [(hM'_sub M hM).1]; simp
        _ = ℳ'.card := by simp
    have hlt_b : ℳ'.card < Nat.choose (R - 2) (k - 2) := by
      have hpos : 0 < Nat.choose (R - 2) (k - 2) := Nat.choose_pos (by omega)
      nlinarith
    rw [hsum_split, hb_eq, hs_eq2, show k - 1 - 2 = k - 3 by omega]
    calc Nat.choose (R - 2) (k - 3) + ℳ'.card
        < Nat.choose (R - 2) (k - 3) + Nat.choose (R - 2) (k - 2) := by omega
      _ = Nat.choose (R - 1) (k - 2) := by
          rw [show R - 1 = (R - 2) + 1 by omega, show k - 2 = (k - 3) + 1 by omega,
              Nat.choose_succ_succ]
  -- Now 3 ≤ s ≤ k - 1 and k < R
  have hs3 : 3 ≤ s := by omega
  set a := Nat.choose (R - s) (k - 1 - s)
  set b := ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - 1 - M.card)
  set t := max s (k + 1 - s)
  set rhs := Nat.choose (R - 1) (k - 2)
  have hRHS_pos : 0 < rhs := Nat.choose_pos (by omega)
  have hEbnd : s * a + t * b ≤ Nat.choose R (k - 2) := by
    rw [← Finset.add_sum_erase _ _ hM0_mem] at hpack_E
    have hmul : t * b ≤ ∑ M ∈ ℳ', M.card * Nat.choose (R - M.card) (k - 1 - M.card) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun M hM => Nat.mul_le_mul_right _ (hM'_ge_t M hM)
    exact (Nat.add_le_add_left hmul _).trans hpack_E
  -- Helper binomial identities over ℝ
  have hE_id : (R - k + 2 : ℝ) * (Nat.choose R (k - 2) : ℝ) = (R : ℝ) * (rhs : ℝ) := by
    have h1 : Nat.choose R (k - 2) * (R - (k - 2)) = R * Nat.choose (R - 1) (k - 2) := by
      have h3 : ∀ n r : ℕ, r ≤ n → 1 ≤ n → Nat.choose n r * (n - r) = n * Nat.choose (n - 1) r := by
        intro n r hr hn
        by_cases heq : r = n
        · rw [heq]; simp [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
        · have hfac_pos : 0 < r.factorial * (n - 1 - r).factorial :=
            Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (n - 1 - r))
          refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
          have hl : Nat.choose n r * (n - r) * (r.factorial * (n - 1 - r).factorial) = n.factorial := by
            have hf : (n - r) * (n - 1 - r).factorial = (n - r).factorial := by
              rw [show n - r = (n - 1 - r) + 1 by omega, Nat.factorial_succ]
            calc Nat.choose n r * (n - r) * (r.factorial * (n - 1 - r).factorial)
                = Nat.choose n r * r.factorial * ((n - r) * (n - 1 - r).factorial) := by ring
              _ = Nat.choose n r * r.factorial * (n - r).factorial := by rw [hf]
              _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hr
          have hr' : n * Nat.choose (n - 1) r * (r.factorial * (n - 1 - r).factorial) = n.factorial := by
            calc n * Nat.choose (n - 1) r * (r.factorial * (n - 1 - r).factorial)
                = n * (Nat.choose (n - 1) r * r.factorial * (n - 1 - r).factorial) := by ring
              _ = n * (n - 1).factorial := by rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
              _ = n.factorial := by
                have hfac : n.factorial = n * (n - 1).factorial := by
                  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
                  simp [Nat.factorial_succ]
                exact hfac.symm
          exact hl.trans hr'.symm
      exact h3 R (k - 2) (by omega) (by omega)
    have hcast : ((Nat.choose R (k - 2) * (R - (k - 2)) : ℕ) : ℝ) = ((R * rhs : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [show k - 2 ≤ R by omega] at hcast
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    rw [hk2] at hcast
    linarith
  have hT_id : (k : ℝ) * (k - 1 : ℝ) * (Nat.choose R k : ℝ) =
      (R : ℝ) * (R - k + 1 : ℝ) * (rhs : ℝ) := by
    have h1 := Nat.choose_succ_right_eq R (k - 1)
    have h3 : k * (k - 1) * Nat.choose R k = R * (R - k + 1) * rhs := by
      have ha : (k - 1) * Nat.choose R (k - 1) = R * Nat.choose (R - 1) (k - 2) := by
        have := Nat.add_one_mul_choose_eq (R - 1) (k - 2)
        rw [show R - 1 + 1 = R by omega, show k - 2 + 1 = k - 1 by omega] at this
        linarith
      have hb : k * Nat.choose R k = (R - k + 1) * Nat.choose R (k - 1) := by
        rw [show k - 1 + 1 = k by omega, show R - (k - 1) = R - k + 1 by omega] at h1
        linarith
      calc k * (k - 1) * Nat.choose R k = (k - 1) * (k * Nat.choose R k) := by ring
        _ = (k - 1) * ((R - k + 1) * Nat.choose R (k - 1)) := by rw [hb]
        _ = (R - k + 1) * ((k - 1) * Nat.choose R (k - 1)) := by ring
        _ = (R - k + 1) * (R * rhs) := by rw [ha]
        _ = R * (R - k + 1) * rhs := by ring
    have hcast : ((k * (k - 1) * Nat.choose R k : ℕ) : ℝ) = ((R * (R - k + 1) * rhs : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast [show 1 ≤ k by omega, show k ≤ R by omega] at hcast
    linarith
  -- Case 1: k + 1 ≤ 2 * s (so t = s)
  rw [hsum_split]
  change a + b < rhs
  suffices hreal : (a : ℝ) + (b : ℝ) < (rhs : ℝ) by exact_mod_cast hreal
  by_cases h2s : k + 1 ≤ 2 * s
  · have ht_eq : t = s := max_eq_left (by omega)
    by_cases hR2k : R < 2 * k
    · have hT : (R - k + 1 : ℝ) * ((a : ℝ) + (b : ℝ)) ≤ (k - s : ℝ) * (Nat.choose R k : ℝ) := by
        have hraw : (R - k + 1) * (a + b) ≤ (k - s) * Nat.choose R k := by
          calc (R - k + 1) * (a + b)
              = (R - k + 1) * a + (R - k + 1) * b := by ring
            _ ≤ (k - s) * Nat.choose (R - s) (k - s) +
                (k - s) * ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - M.card) := by
                have hrel_m : ∀ m : ℕ, m ≤ k - 1 →
                    (R - k + 1) * Nat.choose (R - m) (k - 1 - m) =
                      (k - m) * Nat.choose (R - m) (k - m) := fun m hm => by
                  have h1 := Nat.choose_succ_right_eq (R - m) (k - 1 - m)
                  rw [show k - 1 - m + 1 = k - m by omega,
                      show R - m - (k - 1 - m) = R - k + 1 by omega] at h1
                  linarith
                rw [hrel_m s hsk, Finset.mul_sum, Finset.mul_sum]
                refine Nat.add_le_add_left (Finset.sum_le_sum fun M hM => ?_) _
                rw [hrel_m M.card (hsz_hi M (Finset.mem_of_mem_erase hM))]
                exact Nat.mul_le_mul_right _ (by have := hM'_ge_t M hM; omega)
            _ = (k - s) * (Nat.choose (R - s) (k - s) +
                ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - M.card)) := by ring
            _ ≤ (k - s) * Nat.choose R k := Nat.mul_le_mul_left _ (by
                rw [← Finset.add_sum_erase _ _ hM0_mem] at hpack_T; exact hpack_T)
        have hcast : (((R - k + 1) * (a + b) : ℕ) : ℝ) ≤ (((k - s) * Nat.choose R k : ℕ) : ℝ) := by
          exact_mod_cast hraw
        push_cast [show k ≤ R by omega, show s ≤ k by omega] at hcast
        exact hcast
      have hpos1 : (0 : ℝ) < (R - k + 1 : ℝ) := by linarith [show (k : ℝ) < R by exact_mod_cast hR]
      have hpos2 : (0 : ℝ) < (k : ℝ) * (k - 1 : ℝ) := by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hlt_coeff : (R : ℝ) * (k - s : ℝ) < (k : ℝ) * (k - 1 : ℝ) := by
        have hR' : (R : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hR2k
        have hks : 2 * (k - s : ℝ) ≤ (k - 1 : ℝ) := by
          have : 2 * (k - s) ≤ k - 1 := by omega
          have hcast : ((2 * (k - s) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast [show s ≤ k by omega, show 1 ≤ k by omega] at hcast
          exact hcast
        have hks_pos : (0 : ℝ) < (k - s : ℝ) := by
          linarith [show (s : ℝ) < k by exact_mod_cast (show s < k by omega)]
        nlinarith
      have hrhs_p : (0 : ℝ) < rhs := by exact_mod_cast hRHS_pos
      have hmul : (R - k + 1 : ℝ) * ((k : ℝ) * (k - 1 : ℝ)) * ((a : ℝ) + (b : ℝ)) <
          (R - k + 1 : ℝ) * ((k : ℝ) * (k - 1 : ℝ)) * (rhs : ℝ) := by
        calc (R - k + 1 : ℝ) * ((k : ℝ) * (k - 1 : ℝ)) * ((a : ℝ) + (b : ℝ))
            = (k : ℝ) * (k - 1 : ℝ) * ((R - k + 1 : ℝ) * ((a : ℝ) + (b : ℝ))) := by ring
          _ ≤ (k : ℝ) * (k - 1 : ℝ) * ((k - s : ℝ) * (Nat.choose R k : ℝ)) :=
              mul_le_mul_of_nonneg_left hT hpos2.le
          _ = (k - s : ℝ) * ((k : ℝ) * (k - 1 : ℝ) * (Nat.choose R k : ℝ)) := by ring
          _ = (k - s : ℝ) * ((R : ℝ) * (R - k + 1 : ℝ) * (rhs : ℝ)) := by rw [hT_id]
          _ = (R - k + 1 : ℝ) * ((R : ℝ) * (k - s : ℝ)) * (rhs : ℝ) := by ring
          _ < (R - k + 1 : ℝ) * ((k : ℝ) * (k - 1 : ℝ)) * (rhs : ℝ) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_coeff hpos1) hrhs_p
      exact lt_of_mul_lt_mul_left hmul (mul_pos hpos1 hpos2).le
    · have hE : (s : ℝ) * ((a : ℝ) + (b : ℝ)) ≤ (Nat.choose R (k - 2) : ℝ) := by
        have : s * (a + b) ≤ Nat.choose R (k - 2) := by
          rw [mul_add]; rw [ht_eq] at hEbnd; exact hEbnd
        exact_mod_cast this
      have hRk : (2 : ℝ) * (k : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (show 2 * k ≤ R by omega)
      have hposE : (0 : ℝ) < (R - k + 2 : ℝ) := by linarith
      have hs3' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
      have hrhs_p : (0 : ℝ) < rhs := by exact_mod_cast hRHS_pos
      have hrat : (R : ℝ) < (s : ℝ) * (R - k + 2 : ℝ) := by
        have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hstep1 : (R : ℝ) < 3 * (R - k + 2 : ℝ) := by linarith [hRk, hk3']
        have hstep2 : 3 * (R - k + 2 : ℝ) ≤ (s : ℝ) * (R - k + 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hs3' hposE.le
        exact hstep1.trans_le hstep2
      have h1 : (R - k + 2 : ℝ) * ((s : ℝ) * ((a : ℝ) + (b : ℝ))) ≤ (R : ℝ) * (rhs : ℝ) :=
        (mul_le_mul_of_nonneg_left hE hposE.le).trans_eq hE_id
      have h2 : (R : ℝ) * (rhs : ℝ) < (s : ℝ) * (R - k + 2 : ℝ) * (rhs : ℝ) :=
        mul_lt_mul_of_pos_right hrat hrhs_p
      have h3 : (s : ℝ) * (R - k + 2 : ℝ) * ((a : ℝ) + (b : ℝ)) =
          (R - k + 2 : ℝ) * ((s : ℝ) * ((a : ℝ) + (b : ℝ))) := by ring
      have hmul : (s : ℝ) * (R - k + 2 : ℝ) * ((a : ℝ) + (b : ℝ)) <
          (s : ℝ) * (R - k + 2 : ℝ) * (rhs : ℝ) := (h3.trans_le h1).trans_lt h2
      have hsp : (0 : ℝ) < (s : ℝ) := by linarith [hs3']
      exact lt_of_mul_lt_mul_left hmul (mul_pos hsp hposE).le
  · -- Case 2: 3 ≤ s and 2 * s ≤ k (so k ≥ 6, t = k + 1 - s ≥ 4)
    have h2s_le : 2 * s ≤ k := by omega
    have ht_eq : t = k + 1 - s := max_eq_right (by omega)
    have hrel_m : ∀ m : ℕ, m ≤ k - 1 →
        (R - k + 1) * Nat.choose (R - m) (k - 1 - m) = (k - m) * Nat.choose (R - m) (k - m) := by
      intro m hm
      have h1 := Nat.choose_succ_right_eq (R - m) (k - 1 - m)
      rw [show k - 1 - m + 1 = k - m by omega,
          show R - m - (k - 1 - m) = R - k + 1 by omega] at h1
      linarith
    by_cases hR_le : R ≤ 2 * k - 2
    · have hTb : (R - k + 1 : ℝ) * (b : ℝ) ≤
          (s - 1 : ℝ) * ((Nat.choose R k : ℝ) - (Nat.choose (R - s) (k - s) : ℝ)) := by
        have hraw : (R - k + 1) * b + (s - 1) * Nat.choose (R - s) (k - s) ≤
            (s - 1) * Nat.choose R k := by
          rw [← Finset.add_sum_erase _ _ hM0_mem] at hpack_T
          have h2 : (R - k + 1) * b ≤ (s - 1) * ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - M.card) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun M hM => ?_
            rw [hrel_m M.card (hsz_hi M (Finset.mem_of_mem_erase hM))]
            exact Nat.mul_le_mul_right _ (by have := hM'_ge_t M hM; omega)
          calc (R - k + 1) * b + (s - 1) * Nat.choose (R - s) (k - s)
              ≤ (s - 1) * ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - M.card) +
                (s - 1) * Nat.choose (R - s) (k - s) := by omega
            _ = (s - 1) * (Nat.choose (R - s) (k - s) +
                ∑ M ∈ ℳ', Nat.choose (R - M.card) (k - M.card)) := by ring
            _ ≤ (s - 1) * Nat.choose R k := Nat.mul_le_mul_left _ hpack_T
        have hcast : (((R - k + 1) * b + (s - 1) * Nat.choose (R - s) (k - s) : ℕ) : ℝ) ≤
            (((s - 1) * Nat.choose R k : ℕ) : ℝ) := by exact_mod_cast hraw
        push_cast [show k ≤ R by omega, show 1 ≤ s by omega] at hcast
        linarith
      have ha_tel : (k : ℝ) * (k - 1 : ℝ) * (a : ℝ) ≤
          (k - s : ℝ) * (k - s + 1 : ℝ) * (rhs : ℝ) := by
        have hnat : ∀ j : ℕ, 2 ≤ j → j ≤ k - 1 →
            k * (k - 1) * Nat.choose (R - j) (k - 1 - j) ≤
              (k - j) * (k - j + 1) * rhs := by
          intro j hj2 hjk
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
          induction d with
          | zero =>
            simp only [add_zero, show k - 1 - 2 = k - 3 by omega,
              show k - 2 + 1 = k - 1 by omega]
            have hrel : (R - 1) * Nat.choose (R - 2) (k - 3) = (k - 2) * rhs := by
              have := Nat.add_one_mul_choose_eq (R - 2) (k - 3)
              rw [show R - 2 + 1 = R - 1 by omega, show k - 3 + 1 = k - 2 by omega] at this
              linarith
            have hkR : k ≤ R - 1 := by omega
            have := Nat.mul_le_mul_right (Nat.choose (R - 2) (k - 3)) hkR
            nlinarith
          | succ d ih =>
            have hprev := ih (by omega) (by omega)
            have hrel : (R - (2 + d)) * Nat.choose (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1))) =
                (k - 1 - (2 + d)) * Nat.choose (R - (2 + d)) (k - 1 - (2 + d)) := by
              have := Nat.add_one_mul_choose_eq (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1)))
              rw [show R - (2 + (d + 1)) + 1 = R - (2 + d) by omega,
                  show k - 1 - (2 + (d + 1)) + 1 = k - 1 - (2 + d) by omega] at this
              linarith
            have h1 : (k - (2 + d) + 1) * Nat.choose (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1))) ≤
                (k - (2 + (d + 1))) * Nat.choose (R - (2 + d)) (k - 1 - (2 + d)) := by
              have hlt : k - (2 + d) + 1 ≤ R - (2 + d) := by omega
              have hmul := Nat.mul_le_mul_right (Nat.choose (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1)))) hlt
              rw [hrel] at hmul
              have : k - 1 - (2 + d) = k - (2 + (d + 1)) := by omega
              rw [this] at hmul; exact hmul
            have hpos_m : 0 < k - (2 + d) + 1 := by omega
            nlinarith
        have hcast : ((k * (k - 1) * a : ℕ) : ℝ) ≤ (((k - s) * (k - s + 1) * rhs : ℕ) : ℝ) := by
          exact_mod_cast hnat s hs2 hsk
        push_cast [show 1 ≤ k by omega, show s ≤ k by omega] at hcast
        exact hcast
      have hUs : (R - k + 1 : ℝ) * (a : ℝ) = (k - s : ℝ) * (Nat.choose (R - s) (k - s) : ℝ) := by
        have hcast : (((R - k + 1) * a : ℕ) : ℝ) = (((k - s) * Nat.choose (R - s) (k - s) : ℕ) : ℝ) := by
          exact_mod_cast hrel_m s hsk
        push_cast [show k ≤ R by omega, show s ≤ k by omega] at hcast
        exact hcast
      have hks_pos : (0 : ℝ) < (k - s : ℝ) := by
        linarith [show (s : ℝ) < k by exact_mod_cast (show s < k by omega)]
      have hpos1 : (0 : ℝ) < (R - k + 1 : ℝ) := by
        linarith [show (k : ℝ) < R by exact_mod_cast hR]
      have hpos2 : (0 : ℝ) < (k : ℝ) * (k - 1 : ℝ) := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hk12s : (0 : ℝ) ≤ (k + 1 - 2 * s : ℝ) := by
        linarith [show (2 * s : ℝ) ≤ k by exact_mod_cast h2s_le]
      have h1 : (R - k + 1 : ℝ) * (k - s : ℝ) * ((a : ℝ) + (b : ℝ)) ≤
          (s - 1 : ℝ) * (k - s : ℝ) * (Nat.choose R k : ℝ) +
            (R - k + 1 : ℝ) * (k + 1 - 2 * s : ℝ) * (a : ℝ) := by
        have htb' := mul_le_mul_of_nonneg_left hTb hks_pos.le
        linear_combination htb' + (s - 1 : ℝ) * hUs
      have h2 : (R - k + 1 : ℝ) * ((k - s : ℝ) * (k : ℝ) * (k - 1 : ℝ) * ((a : ℝ) + (b : ℝ))) ≤
          (R - k + 1 : ℝ) * (((R : ℝ) * (s - 1 : ℝ) + (k - s + 1 : ℝ) * (k + 1 - 2 * s : ℝ)) *
            (k - s : ℝ) * (rhs : ℝ)) := by
        calc (R - k + 1 : ℝ) * ((k - s : ℝ) * (k : ℝ) * (k - 1 : ℝ) * ((a : ℝ) + (b : ℝ)))
            = (k : ℝ) * (k - 1 : ℝ) * ((R - k + 1 : ℝ) * (k - s : ℝ) * ((a : ℝ) + (b : ℝ))) := by ring
          _ ≤ (k : ℝ) * (k - 1 : ℝ) * ((s - 1 : ℝ) * (k - s : ℝ) * (Nat.choose R k : ℝ) +
                (R - k + 1 : ℝ) * (k + 1 - 2 * s : ℝ) * (a : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hpos2.le
          _ = (s - 1 : ℝ) * (k - s : ℝ) * ((k : ℝ) * (k - 1 : ℝ) * (Nat.choose R k : ℝ)) +
                (R - k + 1 : ℝ) * (k + 1 - 2 * s : ℝ) * ((k : ℝ) * (k - 1 : ℝ) * (a : ℝ)) := by ring
          _ ≤ (s - 1 : ℝ) * (k - s : ℝ) * ((R : ℝ) * (R - k + 1 : ℝ) * (rhs : ℝ)) +
                (R - k + 1 : ℝ) * (k + 1 - 2 * s : ℝ) * ((k - s : ℝ) * (k - s + 1 : ℝ) * (rhs : ℝ)) := by
              rw [hT_id]
              exact add_le_add_left (mul_le_mul_of_nonneg_left ha_tel (mul_nonneg hpos1.le hk12s)) _
          _ = _ := by ring
      have hcomb : (k - s : ℝ) * (k : ℝ) * (k - 1 : ℝ) * ((a : ℝ) + (b : ℝ)) ≤
          ((R : ℝ) * (s - 1 : ℝ) + (k - s + 1 : ℝ) * (k + 1 - 2 * s : ℝ)) *
            (k - s : ℝ) * (rhs : ℝ) := le_of_mul_le_mul_left h2 hpos1
      have hgap : (R : ℝ) * (s - 1 : ℝ) + (k - s + 1 : ℝ) * (k + 1 - 2 * s : ℝ) <
          (k : ℝ) * (k - 1 : ℝ) := by
        have hR' : (R : ℝ) ≤ 2 * (k : ℝ) - 2 := by
          have : (R : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := by exact_mod_cast hR_le
          push_cast [show 2 ≤ 2 * k by omega] at this; exact this
        have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
        have h2s' : 2 * (s : ℝ) ≤ k := by exact_mod_cast h2s_le
        have hdiff : 0 < ((s : ℝ) - 1) * ((k : ℝ) - 2 * s + 3) := by
          exact mul_pos (by linarith) (by linarith)
        have hstep : (R : ℝ) * (s - 1 : ℝ) ≤ (2 * (k : ℝ) - 2) * (s - 1 : ℝ) :=
          mul_le_mul_of_nonneg_right hR' (by linarith)
        linarith
      have hrhs_p : (0 : ℝ) < rhs := by exact_mod_cast hRHS_pos
      have hlt_all : (k - s : ℝ) * (k : ℝ) * (k - 1 : ℝ) * ((a : ℝ) + (b : ℝ)) <
          (k - s : ℝ) * (k : ℝ) * (k - 1 : ℝ) * (rhs : ℝ) :=
        hcomb.trans_lt (by
          have := mul_lt_mul_of_pos_right hgap (mul_pos hks_pos hrhs_p)
          linarith)
      exact lt_of_mul_lt_mul_left hlt_all (by positivity)
    · have hR_ge : 2 * k - 1 ≤ R := by omega
      have ha_half : (2 : ℝ) ^ (s - 1) * (a : ℝ) ≤ (rhs : ℝ) := by
        have hnat : ∀ j : ℕ, 2 ≤ j → j ≤ k - 1 →
            2 ^ (j - 1) * Nat.choose (R - j) (k - 1 - j) ≤ rhs := by
          intro j hj2 hjk
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
          induction d with
          | zero =>
            simp only [add_zero, show 2 - 1 = 1 by omega, pow_one, show k - 1 - 2 = k - 3 by omega]
            have hrel : (R - 1) * Nat.choose (R - 2) (k - 3) = (k - 2) * rhs := by
              have := Nat.add_one_mul_choose_eq (R - 2) (k - 3)
              rw [show R - 2 + 1 = R - 1 by omega, show k - 3 + 1 = k - 2 by omega] at this
              linarith
            have hle2 : 2 * (k - 2) ≤ R - 1 := by omega
            have hpos_R1 : 0 < R - 1 := by omega
            nlinarith
          | succ d ih =>
            have hprev := ih (by omega) (by omega)
            have hrel : (R - (2 + d)) * Nat.choose (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1))) =
                (k - 1 - (2 + d)) * Nat.choose (R - (2 + d)) (k - 1 - (2 + d)) := by
              have := Nat.add_one_mul_choose_eq (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1)))
              rw [show R - (2 + (d + 1)) + 1 = R - (2 + d) by omega,
                  show k - 1 - (2 + (d + 1)) + 1 = k - 1 - (2 + d) by omega] at this
              linarith
            have hle2 : 2 * (k - 1 - (2 + d)) ≤ R - (2 + d) := by omega
            have hstep : 2 * Nat.choose (R - (2 + (d + 1))) (k - 1 - (2 + (d + 1))) ≤
                Nat.choose (R - (2 + d)) (k - 1 - (2 + d)) := by
              have hpos_r : 0 < R - (2 + d) := by omega
              nlinarith
            rw [show 2 + (d + 1) - 1 = (2 + d - 1) + 1 by omega, pow_succ]
            nlinarith
        exact_mod_cast hnat s hs2 hsk
      have h4a : 4 * (a : ℝ) ≤ (rhs : ℝ) := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
          have : 4 ≤ 2 ^ (s - 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        nlinarith [ha_half, show (0 : ℝ) ≤ a by positivity]
      have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 4 ≤ t by omega)
      have hE : (t : ℝ) * ((a : ℝ) + (b : ℝ)) ≤ (Nat.choose R (k - 2) : ℝ) + (t - s : ℝ) * (a : ℝ) := by
        have hcast : (s : ℝ) * a + (t : ℝ) * b ≤ Nat.choose R (k - 2) := by exact_mod_cast hEbnd
        linarith
      have hR_ge' : (2 * k - 1 : ℝ) ≤ (R : ℝ) := by
        have : ((2 * k - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR_ge
        push_cast [show 1 ≤ 2 * k by omega] at this; exact this
      have hrhs_p : (0 : ℝ) < rhs := by exact_mod_cast hRHS_pos
      have hC_lt : (Nat.choose R (k - 2) : ℝ) < 2 * (rhs : ℝ) := by
        have hposE : (0 : ℝ) < R - k + 2 := by linarith
        have hm : (R - k + 2 : ℝ) * (Nat.choose R (k - 2) : ℝ) < (R - k + 2 : ℝ) * (2 * (rhs : ℝ)) := by
          rw [hE_id]; exact by
            have : (R : ℝ) < 2 * (R - k + 2 : ℝ) := by linarith
            linarith [mul_lt_mul_of_pos_right this hrhs_p]
        exact lt_of_mul_lt_mul_left hm hposE.le
      have hts_nn : (0 : ℝ) ≤ (t - s : ℝ) := by
        linarith [show (s : ℝ) ≤ t by exact_mod_cast (le_max_left s (k + 1 - s))]
      have hta_le : (t : ℝ) * ((a : ℝ) + (b : ℝ)) < (t : ℝ) * (rhs : ℝ) := by
        have hts_a : (t - s : ℝ) * (a : ℝ) ≤ (t - s : ℝ) * (rhs : ℝ) / 4 := by
          have := mul_le_mul_of_nonneg_left h4a hts_nn; linarith
        have hst_bound : 2 + (t - s) / 4 ≤ (t : ℝ) := by
          have hs3' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
          linarith
        calc (t : ℝ) * ((a : ℝ) + (b : ℝ))
            ≤ (Nat.choose R (k - 2) : ℝ) + (t - s : ℝ) * (a : ℝ) := hE
          _ < 2 * (rhs : ℝ) + (t - s : ℝ) * (rhs : ℝ) / 4 := by linarith
          _ = (2 + (t - s) / 4) * (rhs : ℝ) := by ring
          _ ≤ (t : ℝ) * (rhs : ℝ) := mul_le_mul_of_nonneg_right hst_bound hrhs_p.le
      exact lt_of_mul_lt_mul_left hta_le (by linarith)

/-- Kruskal's Permutation Lemma over an infinite field (given an injective sequence `t : ℕ → L`):
if `C` has Kruskal rank `≥ kC` (`2 ≤ kC ≤ R`) and `ω(C'ᵀ x) ≤ R - kC + 1 → ω(Cᵀ x) ≤ ω(C'ᵀ x)`,
then `C'` is a column permutation and nonzero diagonal rescaling of `C`. -/
private lemma kruskal_permutation_lemma_inf {L : Type*} [Field L]
    (t : ℕ → L) (ht : Function.Injective t)
    {m R kC : ℕ} (hk2 : 2 ≤ kC) (hkR : kC ≤ R)
    (C C' : Matrix (Fin m) (Fin R) L)
    (hC : A57.HasKRank C kC)
    (hdom : ∀ x : Fin m → L,
      (vecSupp (fun r => x ⬝ᵥ fun i => C' i r)).card ≤ R - kC + 1 →
      (vecSupp (fun r => x ⬝ᵥ fun i => C i r)).card ≤
        (vecSupp (fun r => x ⬝ᵥ fun i => C' i r)).card) :
    ∃ (π : Equiv.Perm (Fin R)) (γ : Fin R → L),
      (∀ r, γ r ≠ 0) ∧ ∀ i r, C' i r = γ r * C i (π r) := by
  classical
  let colC : Fin R → (Fin m → L) := fun r i => C i r
  let colC' : Fin R → (Fin m → L) := fun r i => C' i r
  have hsub_card : ∀ W : Submodule L (Fin m → L),
      Module.finrank L W ≤ kC - 1 →
      kC - 1 ≤ (Finset.univ.filter fun r : Fin R => colC' r ∈ W).card →
      (Finset.univ.filter fun r : Fin R => colC' r ∈ W).card ≤
        (Finset.univ.filter fun r : Fin R => colC r ∈ W).card ∧
      (Finset.univ.filter fun r : Fin R => colC r ∈ W).card ≤ Module.finrank L W := by
    intro W hdim hUge
    set U := Finset.univ.filter fun r : Fin R => colC' r ∈ W
    set V := Finset.univ.filter fun r : Fin R => colC r ∈ W
    have hVle : V.card ≤ Module.finrank L W := by
      by_contra hgt; push_neg at hgt
      have hle_kC : Module.finrank L W + 1 ≤ kC := by omega
      have hle_V : Module.finrank L W + 1 ≤ V.card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle_V
      have hli := hC T (hTcard.le.trans hle_kC)
      have hli_W : LinearIndependent L (fun r : {j // j ∈ T} =>
          (⟨colC r.val, (Finset.mem_filter.mp (hTsub r.property)).2⟩ : W)) := by
        rw [linearIndependent_iff'] at hli ⊢
        intro s c hrel r0 hr0
        exact hli s c (by simpa [colC] using congrArg Subtype.val hrel) r0 hr0
      have hcard_le := hli_W.fintype_card_le_finrank
      simp [hTcard] at hcard_le
    let Wperp : Submodule L (Fin m → L) :=
      { carrier := {x | ∀ w ∈ W, x ⬝ᵥ w = 0}
        add_mem' := fun hx hy w hw => by rw [add_dotProduct, hx w hw, hy w hw, add_zero]
        zero_mem' := fun _ _ => zero_dotProduct _
        smul_mem' := fun a x hx w hw => by rw [smul_dotProduct, hx w hw, smul_zero] }
    let Hsub : Fin R → Submodule L (Fin m → L) := fun r =>
      { carrier := {x | x ⬝ᵥ colC r = 0}
        add_mem' := fun {a b} hx hy => show (a + b) ⬝ᵥ colC r = 0 by rw [add_dotProduct, hx, hy, add_zero]
        zero_mem' := zero_dotProduct _
        smul_mem' := fun a {x} hx => show (a • x) ⬝ᵥ colC r = 0 by rw [smul_dotProduct, hx, smul_zero] }
    let F : Finset (Submodule L (Fin m → L)) := (Finset.univ \ V).image Hsub
    have havoid : ∀ H ∈ F, ¬ Wperp ≤ H := by
      intro H hH hle
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hH
      have hnotW : colC r ∉ W := fun hw =>
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hw⟩)
      obtain ⟨x, hxW, hx1⟩ := exists_sep_functional W hnotW
      exact one_ne_zero (hx1.symm.trans (hle hxW))
    obtain ⟨x, hxW, hxF⟩ := exists_mem_avoid_subspaces t ht Wperp F havoid
    have hsup' : vecSupp (fun r => x ⬝ᵥ colC' r) ⊆ Finset.univ \ U := fun r hr =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun hrU =>
        (mem_vecSupp _ r).mp hr (hxW (colC' r) (Finset.mem_filter.mp hrU).2)⟩
    have hsup'_card : (vecSupp (fun r => x ⬝ᵥ colC' r)).card ≤ R - U.card := by
      calc (vecSupp (fun r => x ⬝ᵥ colC' r)).card
          ≤ (Finset.univ \ U).card := Finset.card_le_card hsup'
        _ = R - U.card := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ U)]
    have hsup_eq : vecSupp (fun r => x ⬝ᵥ colC r) = Finset.univ \ V := by
      ext r; simp only [mem_vecSupp, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hne hrV; exact hne (hxW (colC r) (Finset.mem_filter.mp hrV).2)
      · intro hnotV heq
        exact hxF (Hsub r) (Finset.mem_image_of_mem Hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnotV⟩)) heq
    have hdom_x := hdom x (hsup'_card.trans (by omega))
    have hdom_le : R - V.card ≤ R - U.card := by
      have := hdom_x.trans hsup'_card
      rwa [hsup_eq, Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ, Fintype.card_fin] at this
    have hUleR : U.card ≤ R := by simpa using Finset.card_le_univ U
    have hVleR : V.card ≤ R := by simpa using Finset.card_le_univ V
    exact ⟨by omega, hVle⟩
  have hS_bij : ∀ S : Finset (Fin R), S.card = kC - 1 →
      let W := Submodule.span L (Set.range fun r : {j // j ∈ S} => colC' r.val)
      let V := Finset.univ.filter fun r : Fin R => colC r ∈ W
      V.card = kC - 1 ∧
      Module.finrank L W = kC - 1 ∧
      (Finset.univ.filter fun r : Fin R => colC' r ∈ W) = S ∧
      W = Submodule.span L (Set.range fun r : {j // j ∈ V} => colC r.val) := by
    intro S hScard
    set W := Submodule.span L (Set.range fun r : {j // j ∈ S} => colC' r.val)
    set U := Finset.univ.filter fun r : Fin R => colC' r ∈ W
    set V := Finset.univ.filter fun r : Fin R => colC r ∈ W
    have hSU : S ⊆ U := fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩⟩
    have hUge : kC - 1 ≤ U.card := hScard.symm.le.trans (Finset.card_le_card hSU)
    have hdim_le : Module.finrank L W ≤ kC - 1 := by
      have hset : W = Submodule.span L ((S.image colC' : Finset (Fin m → L)) : Set (Fin m → L)) := by
        dsimp [W]; congr 1; ext v; simp
      rw [hset]
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans hScard.le)
    obtain ⟨hUV, hVdim⟩ := hsub_card W hdim_le hUge
    have hVcard : V.card = kC - 1 := le_antisymm (hVdim.trans hdim_le) (hUge.trans hUV)
    have hdim_eq : Module.finrank L W = kC - 1 := le_antisymm hdim_le (hVcard ▸ hVdim)
    have hUeq : U = S := (Finset.eq_of_subset_of_card_le hSU (le_trans (hUV.trans hVcard.le) hScard.symm.le)).symm
    have hspan_V : Submodule.span L (Set.range fun r : {j // j ∈ V} => colC r.val) = W := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · exact Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact (Finset.mem_filter.mp r.property).2)
      · rw [finrank_span_eq_card (hC V (by omega))]; simp [hVcard, hdim_eq]
    exact ⟨hVcard, hdim_eq, hUeq, hspan_V.symm⟩
  -- Deduce LinearIndependent on any (kC - 1)-subset directly from finrank = card!
  have hli_of_card : ∀ (S : Finset (Fin R)),
      Module.finrank L (Submodule.span L (Set.range fun r : {j // j ∈ S} => colC' r.val)) = S.card →
      LinearIndependent L (fun r : {j // j ∈ S} => colC' r.val) := fun S hdim => by
    let f : ({j // j ∈ S} → L) →ₗ[L] Submodule.span L (Set.range fun r : {j // j ∈ S} => colC' r.val) :=
      (Fintype.linearCombination L (fun r : {j // j ∈ S} => colC' r.val)).codRestrict _
        (fun c => by
          rw [Fintype.linearCombination_apply]
          exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
    have hsurj : Function.Surjective f := fun ⟨w, hw⟩ => by
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw
      obtain ⟨c, rfl⟩ := hw
      refine ⟨c, Subtype.ext ?_⟩
      change Fintype.linearCombination L _ c = c.sum fun i a => a • colC' i.val
      rw [Fintype.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    have hfeq : Module.finrank L ({j // j ∈ S} → L) =
        Module.finrank L (Submodule.span L (Set.range fun r : {j // j ∈ S} => colC' r.val)) := by
      simp [hdim]
    have hinj : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfeq).mpr hsurj
    rw [Fintype.linearIndependent_iff]
    intro c hrel
    have hfc : f c = f 0 := Subtype.ext (by
      show (Fintype.linearCombination L (fun r : {j // j ∈ S} => colC' r.val)) c =
        (Fintype.linearCombination L (fun r : {j // j ∈ S} => colC' r.val)) 0
      rw [map_zero, Fintype.linearCombination_apply]; exact hrel)
    have hc0 : c = 0 := hinj hfc
    intro r; exact congrFun hc0 r
  -- Deduce HasKRank C' kC!
  have hC'_krank : A57.HasKRank C' kC := fun S hScard => by
    by_cases heq : S.card = kC
    · obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      set S1 := S.erase j0
      have hS1c : S1.card = kC - 1 := by rw [Finset.card_erase_of_mem hj0, heq]
      obtain ⟨_, hdim1, hU1, _⟩ := hS_bij S1 hS1c
      set W1 := Submodule.span L (Set.range fun r : {j // j ∈ S1} => colC' r.val)
      have hj0_not : colC' j0 ∉ W1 := fun hm => by
        have : j0 ∈ Finset.univ.filter (fun r : Fin R => colC' r ∈ W1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hm⟩
        rw [hU1] at this; exact (Finset.notMem_erase j0 S) this
      have hli1 := hli_of_card S1 (by rwa [hS1c])
      rw [Fintype.linearIndependent_iff] at hli1 ⊢
      intro c hrel r
      have hsum_split : ∑ x : {j // j ∈ S}, c x • colC' x.val =
          c ⟨j0, hj0⟩ • colC' j0 + ∑ x : {j // j ∈ S1},
            c ⟨x.val, Finset.mem_of_mem_erase x.property⟩ • colC' x.val := by
        have h1 : ∑ x ∈ S, (if h : x ∈ S then c ⟨x, h⟩ • colC' x else 0) =
            ∑ x : {j // j ∈ S}, c x • colC' x.val := by
          rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun x _ => by simp [x.property]
        have h2 : ∑ x ∈ S1, (if h : x ∈ S then c ⟨x, h⟩ • colC' x else 0) =
            ∑ x : {j // j ∈ S1}, c ⟨x.val, Finset.mem_of_mem_erase x.property⟩ • colC' x.val := by
          rw [← Finset.sum_attach S1]; exact Finset.sum_congr rfl fun x _ => by
            simp [Finset.mem_of_mem_erase x.property]
        rw [← h1, ← h2, ← Finset.add_sum_erase _ _ hj0]; simp [hj0, S1]
      have hc0 : c ⟨j0, hj0⟩ = 0 := by
        by_contra hne
        rw [hsum_split] at hrel
        have hneg : -(∑ x : {j // j ∈ S1}, c ⟨x.val, Finset.mem_of_mem_erase x.property⟩ • colC' x.val) ∈ W1 :=
          W1.neg_mem (W1.sum_mem fun x _ => W1.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩))
        have hmem := W1.smul_mem (c ⟨j0, hj0⟩)⁻¹ ((eq_neg_of_add_eq_zero_left hrel) ▸ hneg)
        exact hj0_not (by simpa [smul_smul, hne] using hmem)
      by_cases hreq : r.val = j0
      · have : r = ⟨j0, hj0⟩ := Subtype.ext hreq; rwa [this]
      · have hrS1 : r.val ∈ S1 := Finset.mem_erase.mpr ⟨hreq, r.property⟩
        rw [hsum_split, hc0, zero_smul, zero_add] at hrel
        exact hli1 (fun x => c ⟨x.val, Finset.mem_of_mem_erase x.property⟩) hrel ⟨r.val, hrS1⟩
    · have hle1 : S.card ≤ kC - 1 := by omega
      have hcard_le : kC - 1 ≤ (Finset.univ : Finset (Fin R)).card := by simp; omega
      obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hle1 hcard_le
      obtain ⟨_, hdim', _, _⟩ := hS_bij S' hS'card
      have hli' := hli_of_card S' (by rwa [hS'card])
      exact hli'.comp (fun r : {j // j ∈ S} => ⟨r.val, hSS' r.property⟩)
        (fun a b h => Subtype.ext (congrArg (fun x : {j // j ∈ S'} => x.val) h))
  let Vmap : Finset (Fin R) → Finset (Fin R) := fun S =>
    Finset.univ.filter fun r : Fin R => colC r ∈ Submodule.span L (Set.range fun j : {j // j ∈ S} => colC' j.val)
  have hV_inj : ∀ S₁ S₂ : Finset (Fin R), S₁.card = kC - 1 → S₂.card = kC - 1 →
      Vmap S₁ = Vmap S₂ → S₁ = S₂ := fun S₁ S₂ h1 h2 heq => by
    obtain ⟨_, _, hU1, hsp1⟩ := hS_bij S₁ h1
    obtain ⟨_, _, hU2, hsp2⟩ := hS_bij S₂ h2
    have hW_eq : Submodule.span L (Set.range fun j : {j // j ∈ S₁} => colC' j.val) =
        Submodule.span L (Set.range fun j : {j // j ∈ S₂} => colC' j.val) := by
      rw [hsp1, hsp2]; dsimp only [Vmap] at heq; rw [heq]
    calc S₁ = Finset.univ.filter (fun r => colC' r ∈ Submodule.span L (Set.range fun j : {j // j ∈ S₁} => colC' j.val)) := hU1.symm
      _ = Finset.univ.filter (fun r => colC' r ∈ Submodule.span L (Set.range fun j : {j // j ∈ S₂} => colC' j.val)) := by rw [hW_eq]
      _ = S₂ := hU2
  have hex_match : ∀ j : Fin R, ∃ r : Fin R, ∃ γ : L, γ ≠ 0 ∧ ∀ i, C' i j = γ * C i r := by
    intro j
    have hQne : colC' j ≠ 0 :=
      (hC'_krank {j} (by simp; omega)).ne_zero ⟨j, Finset.mem_singleton_self j⟩
    have hcoline : ∃ r : Fin R, colC' j ∈ Submodule.span L ({colC r} : Set (Fin m → L)) := by
      by_contra hno; push_neg at hno
      by_cases hk_eq2 : kC = 2
      · obtain ⟨hVc, _, _, hsp⟩ := hS_bij {j} (by simp [hk_eq2])
        rw [hk_eq2] at hVc
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hVc
        have hmem : colC' j ∈ Submodule.span L (Set.range fun x : {x // x ∈ Vmap {j}} => colC x.val) := by
          rw [← hsp]; exact Submodule.subset_span ⟨⟨j, Finset.mem_singleton_self j⟩, rfl⟩
        have hspan_eq : Submodule.span L (Set.range fun x : {x // x ∈ Vmap {j}} => colC x.val) =
            Submodule.span L ({colC r} : Set (Fin m → L)) := by
          congr 1; ext v; simp [Vmap, hr, eq_comm]
        exact hno r (hspan_eq ▸ hmem)
      have hk3 : 3 ≤ kC := by omega
      let star : Finset (Finset (Fin R)) :=
        (Finset.univ.powersetCard (kC - 1)).filter fun S => j ∈ S
      have hstar_card : star.card = Nat.choose (R - 1) (kC - 2) := by
        let e : {S : Finset (Fin R) // S ∈ star} ≃
            {T : Finset (Fin R) // T ∈ (Finset.univ.erase j).powersetCard (kC - 2)} :=
          { toFun := fun ⟨S, hS⟩ => ⟨S.erase j, by
              simp only [star, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
              rw [Finset.mem_powersetCard]
              exact ⟨Finset.erase_subset_erase j (Finset.subset_univ S),
                by rw [Finset.card_erase_of_mem hS.2, hS.1]; omega⟩⟩
            invFun := fun ⟨T, hT⟩ => ⟨insert j T, by
              rw [Finset.mem_powersetCard] at hT
              have hjT : j ∉ T := fun h => (Finset.notMem_erase j _) (hT.1 h)
              simp only [star, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
              exact ⟨by rw [Finset.card_insert_of_notMem hjT, hT.2]; omega, Finset.mem_insert_self j T⟩⟩
            left_inv := fun ⟨S, hS⟩ => Subtype.ext (Finset.insert_erase (Finset.mem_filter.mp hS).2)
            right_inv := fun ⟨T, hT⟩ => Subtype.ext (Finset.erase_insert (fun h =>
              (Finset.notMem_erase j _) ((Finset.mem_powersetCard.mp hT).1 h))) }
        have hc := Fintype.card_congr e
        simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      let inSpan : Finset (Fin R) → Prop := fun M =>
        colC' j ∈ Submodule.span L (Set.range fun r : {r // r ∈ M} => colC r.val)
      let ℳ : Finset (Finset (Fin R)) := Finset.univ.filter fun M =>
        M.card ≤ kC - 1 ∧ inSpan M ∧ ∀ M' ⊂ M, ¬ inSpan M'
      have hsz_lo : ∀ M ∈ ℳ, 2 ≤ M.card := fun M hM => by
        simp only [ℳ, Finset.mem_filter, Finset.mem_univ, true_and] at hM
        by_contra hlt; push_neg at hlt
        interval_cases hm : M.card
        · have := Finset.card_eq_zero.mp hm; subst this
          have h := hM.2.1; dsimp only [inSpan] at h
          have hem : (Set.range fun r : {r // r ∈ (∅ : Finset (Fin R))} => colC r.val) = ∅ := by ext v; simp
          rw [hem, Submodule.span_empty, Submodule.mem_bot] at h; exact hQne h
        · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hm
          have : colC' j ∈ Submodule.span L ({colC r} : Set (Fin m → L)) := by
            have := hM.2.1; dsimp [inSpan] at this
            convert this using 2; ext v; simp [eq_comm]
          exact hno r this
      have hsz_hi : ∀ M ∈ ℳ, M.card ≤ kC - 1 := fun M hM => (Finset.mem_filter.mp hM).2.1
      have hunion : ∀ M₁ ∈ ℳ, ∀ M₂ ∈ ℳ, M₁ ≠ M₂ → kC + 1 ≤ (M₁ ∪ M₂).card := by
        intro M₁ hM₁ M₂ hM₂ hne
        by_contra hlt; push_neg at hlt
        have hexp : ∀ M ∈ ℳ, ∃ α : Fin R → L, (∀ r, r ∉ M → α r = 0) ∧
            (∀ r ∈ M, α r ≠ 0) ∧ ∑ r : Fin R, α r • colC r = colC' j := fun M hM => by
          have hm := (Finset.mem_filter.mp hM).2
          have hmem := hm.2.1
          dsimp only [inSpan] at hmem; rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
          obtain ⟨c, hc⟩ := hmem
          let α : Fin R → L := fun r => if hr : r ∈ M then c ⟨r, hr⟩ else 0
          refine ⟨α, fun r hr => by simp [α, hr], fun r hr => ?_, ?_⟩
          · intro hα0
            apply hm.2.2 (M.erase r) (Finset.erase_ssubset hr)
            dsimp [inSpan]; rw [← hc]
            have hcr0 : c ⟨r, hr⟩ = 0 := by simpa [α, hr] using hα0
            have hsum : ∑ x : {x // x ∈ M}, c x • colC x.val =
                ∑ x : {x // x ∈ M.erase r}, c ⟨x.val, Finset.mem_of_mem_erase x.property⟩ • colC x.val := by
              have hs1 : ∑ x ∈ M, (if hx : x ∈ M then c ⟨x, hx⟩ • colC x else 0) =
                  ∑ x : {x // x ∈ M}, c x • colC x.val := by
                rw [← Finset.sum_attach M]; exact Finset.sum_congr rfl fun x _ => by simp [x.property]
              have hs2 : ∑ x ∈ M.erase r, (if hx : x ∈ M then c ⟨x, hx⟩ • colC x else 0) =
                  ∑ x : {x // x ∈ M.erase r}, c ⟨x.val, Finset.mem_of_mem_erase x.property⟩ • colC x.val := by
                rw [← Finset.sum_attach (M.erase r)]
                exact Finset.sum_congr rfl fun x _ => by simp [Finset.mem_of_mem_erase x.property]
              rw [← hs1, ← hs2, ← Finset.add_sum_erase _ _ hr]; simp [hr, hcr0]
            have : (c.sum fun i a => a • colC i.val) = ∑ x : {x // x ∈ M}, c x • colC x.val :=
              Finsupp.sum_fintype _ _ (by simp)
            rw [this, hsum]
            exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
          · rw [← hc, Finsupp.sum_fintype _ _ (by simp)]; symm
            rw [← Finset.sum_subset (Finset.subset_univ M) (fun r _ hr => by simp [α, hr]),
                ← Finset.sum_attach M]
            exact Finset.sum_congr rfl fun x _ => by simp [α, x.property]
        obtain ⟨α₁, hα₁_out, hα₁_in, hsum₁⟩ := hexp M₁ hM₁
        obtain ⟨α₂, hα₂_out, hα₂_in, hsum₂⟩ := hexp M₂ hM₂
        have hli := hC (M₁ ∪ M₂) (by omega)
        have hrel : ∑ r : {r // r ∈ M₁ ∪ M₂}, (α₁ r.val - α₂ r.val) • colC r.val = 0 := by
          have hs : ∀ α : Fin R → L, (∀ r, r ∉ M₁ ∪ M₂ → α r = 0) →
              ∑ r : {r // r ∈ M₁ ∪ M₂}, α r.val • colC r.val = ∑ r : Fin R, α r • colC r := fun α hout => by
            rw [Finset.sum_coe_sort (M₁ ∪ M₂) (fun r => α r • colC r)]
            exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [hout r hr]
          have h1s := hs α₁ (fun r hr => hα₁_out r (fun h => hr (Finset.mem_union_left _ h)))
          have h2s := hs α₂ (fun r hr => hα₂_out r (fun h => hr (Finset.mem_union_right _ h)))
          simp_rw [sub_smul, Finset.sum_sub_distrib, h1s, h2s, hsum₁, hsum₂, sub_self]
        have hdiff_zero := Fintype.linearIndependent_iff.mp hli (fun r => α₁ r.val - α₂ r.val) hrel
        apply hne; ext r; constructor
        · intro hr1; by_contra hr2
          have := hdiff_zero ⟨r, Finset.mem_union_left _ hr1⟩
          dsimp only at this; rw [hα₂_out r hr2, sub_zero] at this; exact hα₁_in r hr1 this
        · intro hr2; by_contra hr1
          have := hdiff_zero ⟨r, Finset.mem_union_right _ hr2⟩
          dsimp only at this; rw [hα₁_out r hr1, zero_sub, neg_eq_zero] at this; exact hα₂_in r hr2 this
      set ℱ := (Finset.univ.powersetCard (kC - 1)).filter fun V => ∃ M ∈ ℳ, M ⊆ V
      have hmaps : ∀ S ∈ star, Vmap S ∈ ℱ := fun S hS => by
        simp only [star, Finset.mem_filter, Finset.mem_powersetCard] at hS
        obtain ⟨hVc, _, _, hsp⟩ := hS_bij S hS.1.2
        have hinv : inSpan (Vmap S) := by
          dsimp [inSpan]; rw [← hsp]
          exact Submodule.subset_span ⟨⟨j, hS.2⟩, rfl⟩
        let cands := (Vmap S).powerset.filter inSpan
        have hcne : cands.Nonempty := ⟨Vmap S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hinv⟩⟩
        obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image cands Finset.card hcne
        simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hMmem
        have hMinM : M ∈ ℳ := by
          simp only [ℳ, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(Finset.card_le_card hMmem.1).trans hVc.le, hMmem.2, fun M' hM'ss hM'sp => ?_⟩
          have hM'c : M' ∈ cands := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (hM'ss.subset.trans hMmem.1), hM'sp⟩
          have := hMmin M' hM'c; have := Finset.card_lt_card hM'ss; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hVc⟩, ⟨M, hMinM, hMmem.1⟩⟩
      have hle_F : star.card ≤ ℱ.card :=
        Finset.card_le_card_of_injOn Vmap hmaps (fun S₁ h₁ S₂ h₂ heq =>
          hV_inj S₁ S₂ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).2
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).2 heq)
      rw [hstar_card] at hle_F
      by_cases hkR_eq : kC = R
      · subst hkR_eq
        have hM_le1 : ℳ.card ≤ 1 := by
          by_contra hgt; push_neg at hgt
          obtain ⟨M₁, h₁, M₂, h₂, hne⟩ := Finset.one_lt_card.mp hgt
          have hu := hunion M₁ h₁ M₂ h₂ hne
          have hle : (M₁ ∪ M₂).card ≤ kC := by simpa using Finset.card_le_univ (M₁ ∪ M₂)
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hM_le1 with hc0 | hc1
        · have hem : ℳ = ∅ := Finset.card_eq_zero.mp hc0
          have : ℱ = ∅ := by ext V; simp [ℱ, hem]
          rw [this, Finset.card_empty] at hle_F
          have := Nat.choose_pos (by omega : kC - 2 ≤ kC - 1); omega
        · obtain ⟨M0, hM0⟩ := Finset.card_eq_one.mp hc1
          have hs2 : 2 ≤ M0.card := hsz_lo M0 (hM0 ▸ Finset.mem_singleton_self _)
          have hmaps2 : ∀ V ∈ ℱ, ∃ r ∈ Finset.univ.filter (fun r : Fin kC => r ∉ M0), V = Finset.univ.erase r := by
            intro V hV
            simp only [ℱ, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hM0] at hV
            have hcompl : (Finset.univ \ V).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ V), hV.1, Finset.card_univ, Fintype.card_fin]; omega
            obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcompl
            have hrV : r ∉ V := (Finset.mem_sdiff.mp (hr ▸ Finset.mem_singleton_self r)).2
            obtain ⟨M, hMeq, hMV⟩ := hV.2
            have hMeq' : M = M0 := Finset.mem_singleton.mp hMeq; subst hMeq'
            refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun hrM => hrV (hMV hrM)⟩, ?_⟩
            ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro hxV hxr; exact hrV (hxr ▸ hxV)
            · intro hxr; by_contra hxV
              have : x ∈ Finset.univ \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxV⟩
              rw [hr, Finset.mem_singleton] at this; exact hxr this
          have hF_le : ℱ.card ≤ (Finset.univ.filter fun r : Fin kC => r ∉ M0).card :=
            Finset.card_le_card_of_injOn (fun V => if h : (Finset.univ \ V).card = 1 then
                Classical.choose (Finset.card_eq_one.mp h) else j)
              (fun V hV => by
                obtain ⟨r, hr, hVeq⟩ := hmaps2 V hV
                have hsd : Finset.univ \ V = {r} := by
                  rw [hVeq]; ext x; simp
                have hc : (Finset.univ \ V).card = 1 := by rw [hsd, Finset.card_singleton]
                dsimp only; rw [dif_pos hc]
                have hr' : Classical.choose (Finset.card_eq_one.mp hc) = r := by
                  have hm : Classical.choose (Finset.card_eq_one.mp hc) ∈ Finset.univ \ V :=
                    (Classical.choose_spec (Finset.card_eq_one.mp hc)) ▸ Finset.mem_singleton_self _
                  rw [hsd, Finset.mem_singleton] at hm; exact hm
                rwa [hr'])
              (fun V₁ hV₁ V₂ hV₂ heq => by
                obtain ⟨r₁, _, hV₁eq⟩ := hmaps2 V₁ hV₁
                obtain ⟨r₂, _, hV₂eq⟩ := hmaps2 V₂ hV₂
                have hsd1 : Finset.univ \ V₁ = {r₁} := by rw [hV₁eq]; ext x; simp
                have hsd2 : Finset.univ \ V₂ = {r₂} := by rw [hV₂eq]; ext x; simp
                have hc1 : (Finset.univ \ V₁).card = 1 := by rw [hsd1, Finset.card_singleton]
                have hc2 : (Finset.univ \ V₂).card = 1 := by rw [hsd2, Finset.card_singleton]
                dsimp only at heq; rw [dif_pos hc1, dif_pos hc2] at heq
                have hr1 : Classical.choose (Finset.card_eq_one.mp hc1) = r₁ := by
                  have hm : Classical.choose (Finset.card_eq_one.mp hc1) ∈ Finset.univ \ V₁ :=
                    (Classical.choose_spec (Finset.card_eq_one.mp hc1)) ▸ Finset.mem_singleton_self _
                  rw [hsd1, Finset.mem_singleton] at hm; exact hm
                have hr2 : Classical.choose (Finset.card_eq_one.mp hc2) = r₂ := by
                  have hm : Classical.choose (Finset.card_eq_one.mp hc2) ∈ Finset.univ \ V₂ :=
                    (Classical.choose_spec (Finset.card_eq_one.mp hc2)) ▸ Finset.mem_singleton_self _
                  rw [hsd2, Finset.mem_singleton] at hm; exact hm
                rw [hV₁eq, hV₂eq, ← hr1, ← hr2, heq])
          have hcard_c : (Finset.univ.filter fun r : Fin kC => r ∉ M0).card = kC - M0.card := by
            have : (Finset.univ.filter fun r : Fin kC => r ∉ M0) = Finset.univ \ M0 := by ext r; simp
            rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ M0), Finset.card_univ, Fintype.card_fin]
          have hch : Nat.choose (kC - 1) (kC - 2) = kC - 1 := by
            rw [show kC - 1 = (kC - 2) + 1 by omega, Nat.choose_succ_self_right]
          have hle2 := (hle_F.trans hF_le).trans hcard_c.le
          rw [hch] at hle2
          have hM0_le : M0.card ≤ kC := by simpa using Finset.card_le_univ M0
          have hsub : kC - M0.card ≤ kC - 2 := Nat.sub_le_sub_left hs2 kC
          omega
      · have hlt_F := kruskal_packing_lt hk3 (by omega) ℳ hsz_lo hsz_hi hunion
        omega
    obtain ⟨r, hr⟩ := hcoline
    rw [Submodule.mem_span_singleton] at hr
    obtain ⟨γ, hγ⟩ := hr
    have hγ0 : γ ≠ 0 := fun h0 => hQne (by rw [← hγ, h0, zero_smul])
    exact ⟨r, γ, hγ0, fun i => (congrFun hγ i).symm⟩
  choose π0 γ hγ0 hC'eq using hex_match
  have hπ_inj : Function.Injective π0 := fun j₁ j₂ heq => by
    by_contra hne
    have hli := hC'_krank {j₁, j₂} (by rw [Finset.card_pair hne]; omega)
    have hrel : (γ j₂) • colC' j₁ + (-(γ j₁)) • colC' j₂ = 0 := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colC']
      rw [hC'eq j₁ i, hC'eq j₂ i, heq]; ring
    have hc := Fintype.linearIndependent_iff.mp hli
      (fun r => if r.val = j₁ then γ j₂ else -γ j₁)
      (by
        rw [Finset.sum_coe_sort ({j₁, j₂} : Finset (Fin R))
          (fun r => (if r = j₁ then γ j₂ else -γ j₁) • colC' r), Finset.sum_pair hne]
        simpa [Ne.symm hne] using hrel)
      ⟨j₁, Finset.mem_insert_self j₁ _⟩
    simp at hc; exact hγ0 j₂ hc
  exact ⟨Equiv.ofBijective π0 (Finite.injective_iff_bijective.mp hπ_inj), γ, hγ0, fun i r => hC'eq r i⟩

/-- **Theorem 1 (`A58` / `A-22` — Full Kruskal 1977 CP-Tensor Uniqueness Over ANY Field `K`,
Generalizing `A57`'s `R = 2` Result!)**:
For any field `K` (finite or infinite, arbitrary characteristic), any mode sizes `m₁, m₂, m₃ : ℕ`,
rank `R : ℕ`, and factorizations `(A, B, C)` and `(A', B', C')` generating the same 3-way tensor,
if `HasKRank A kA`, `HasKRank B kB`, `HasKRank C kC` with `kA, kB, kC ≤ R` and
`2 * R + 2 ≤ kA + kB + kC`, then there exist a column permutation `π : Equiv.Perm (Fin R)` and
nonzero scalings `α, β, γ : Fin R → K` with `α r * β r * γ r = 1` such that
`A' = A P_π D_α`, `B' = B P_π D_β`, `C' = C P_π D_γ`. -/
theorem kruskal_full_uniqueness_theorem.{u} :
    ∀ {K : Type u} [Field K] {m₁ m₂ m₃ R kA kB kC : ℕ}
      (A A' : Matrix (Fin m₁) (Fin R) K)
      (B B' : Matrix (Fin m₂) (Fin R) K)
      (C C' : Matrix (Fin m₃) (Fin R) K),
      kA ≤ R → kB ≤ R → kC ≤ R →
      A57.HasKRank A kA → A57.HasKRank B kB → A57.HasKRank C kC →
      2 * R + 2 ≤ kA + kB + kC →
      (∀ i j k, ∑ r : Fin R, A i r * B j r * C k r = ∑ r : Fin R, A' i r * B' j r * C' k r) →
      ∃ (π : Equiv.Perm (Fin R)) (α β γ : Fin R → K),
        (∀ r : Fin R, α r * β r * γ r = 1) ∧
        (∀ i r, A' i r = α r * A i (π r)) ∧
        (∀ j r, B' j r = β r * B j (π r)) ∧
        (∀ k r, C' k r = γ r * C k (π r)) := by
  intro K _ m₁ m₂ m₃ R kA kB kC A A' B B' C C' hkAR hkBR hkCR hA hB hC hsum hT
  have hkA2 : 2 ≤ kA := by omega
  have hkB2 : 2 ≤ kB := by omega
  have hkC2 : 2 ≤ kC := by omega
  let L := FractionRing (Polynomial K)
  let ι : K →+* L := (algebraMap (Polynomial K) L).comp Polynomial.C
  letI : Algebra K L := ι.toAlgebra
  have hι_inj : Function.Injective ι := fun a b h =>
    Polynomial.C_injective (IsFractionRing.injective (Polynomial K) L h)
  let tSeq : ℕ → L := fun n => algebraMap (Polynomial K) L (Polynomial.X ^ n)
  have ht_inj : Function.Injective tSeq := fun a b h => by
    have h1 := IsFractionRing.injective (Polynomial K) L h
    have h2 := congrArg Polynomial.natDegree h1
    simpa [Polynomial.natDegree_X_pow] using h2
  have hperm_mode : ∀ {p₁ p₂ p₃ kp₁ kp₂ kp₃ : ℕ}
      (X X' : Matrix (Fin p₁) (Fin R) K)
      (Y Y' : Matrix (Fin p₂) (Fin R) K)
      (Z Z' : Matrix (Fin p₃) (Fin R) K),
      kp₁ ≤ R → kp₂ ≤ R → kp₃ ≤ R →
      A57.HasKRank X kp₁ → A57.HasKRank Y kp₂ → A57.HasKRank Z kp₃ →
      2 * R + 2 ≤ kp₁ + kp₂ + kp₃ →
      (∀ i j k, ∑ r : Fin R, X i r * Y j r * Z k r = ∑ r : Fin R, X' i r * Y' j r * Z' k r) →
      ∃ (π : Equiv.Perm (Fin R)) (γ : Fin R → K),
        (∀ r, γ r ≠ 0) ∧ ∀ k r, Z' k r = γ r * Z k (π r) := by
    intro p₁ p₂ p₃ kp₁ kp₂ kp₃ X X' Y Y' Z Z' h1R h2R h3R hX hY hZ hks hXYZ
    let XL := X.map (algebraMap K L); let XL' := X'.map (algebraMap K L)
    let YL := Y.map (algebraMap K L); let YL' := Y'.map (algebraMap K L)
    let ZL := Z.map (algebraMap K L); let ZL' := Z'.map (algebraMap K L)
    have hdom : ∀ x : Fin p₃ → L,
        (vecSupp (fun r => x ⬝ᵥ fun k => ZL' k r)).card ≤ R - kp₃ + 1 →
        (vecSupp (fun r => x ⬝ᵥ fun k => ZL k r)).card ≤
          (vecSupp (fun r => x ⬝ᵥ fun k => ZL' k r)).card := fun x hx => by
      refine rank_bound_diag_supp XL YL (hasKRank_map_field X hX) (hasKRank_map_field Y hY)
        (fun r => x ⬝ᵥ fun k => ZL k r) (fun r => x ⬝ᵥ fun k => ZL' k r) XL' YL'
        (fun i j => ?_) h1R h2R (by omega) (by omega)
      have hslice : ∀ (U : Matrix (Fin p₁) (Fin R) K) (V : Matrix (Fin p₂) (Fin R) K)
          (W : Matrix (Fin p₃) (Fin R) K),
          ∑ r : Fin R, (x ⬝ᵥ fun k => algebraMap K L (W k r)) *
              algebraMap K L (U i r) * algebraMap K L (V j r) =
            ∑ k : Fin p₃, x k * algebraMap K L (∑ r : Fin R, U i r * V j r * W k r) := by
        intro U V W
        simp only [dotProduct, map_sum, map_mul, Finset.mul_sum]
        calc ∑ r : Fin R, (∑ k : Fin p₃, x k * algebraMap K L (W k r)) *
              algebraMap K L (U i r) * algebraMap K L (V j r)
            = ∑ r : Fin R, ∑ k : Fin p₃, x k * (algebraMap K L (U i r) * algebraMap K L (V j r) * algebraMap K L (W k r)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := Finset.sum_comm
      simpa [XL, XL', YL, YL', ZL, ZL'] using (hslice X Y Z).trans
        ((Finset.sum_congr rfl fun k _ => by rw [hXYZ i j k]).trans (hslice X' Y' Z').symm)
    obtain ⟨π, γL, hγL0, hZL'⟩ := kruskal_permutation_lemma_inf tSeq ht_inj (by omega) h3R
      ZL ZL' (hasKRank_map_field Z hZ) hdom
    have hdesc : ∀ r : Fin R, ∃ c : K, c ≠ 0 ∧ ∀ k, Z' k r = c * Z k (π r) := fun r => by
      have hcol_ne : ∃ k0 : Fin p₃, Z k0 (π r) ≠ 0 := by
        by_contra hall; push_neg at hall
        exact (hZ {π r} (by simp; omega)).ne_zero ⟨π r, Finset.mem_singleton_self _⟩ (funext hall)
      obtain ⟨k0, hk0⟩ := hcol_ne
      refine ⟨Z' k0 r / Z k0 (π r), ?_, fun k => ?_⟩
      · intro h0
        have hz : Z' k0 r = 0 := (div_eq_zero_iff.mp h0).resolve_right hk0
        have heq := hZL' k0 r
        simp only [ZL, ZL', Matrix.map_apply, hz, map_zero] at heq
        exact (mul_eq_zero.mp heq.symm).elim (hγL0 r) (fun h => hk0 (hι_inj (by simpa [ι] using h)))
      · apply hι_inj
        have heq1 := hZL' k r
        have heq0 := hZL' k0 r
        simp only [ZL, ZL', Matrix.map_apply] at heq1 heq0
        have hγ_eq : γL r = algebraMap K L (Z' k0 r / Z k0 (π r)) := by
          rw [map_div₀]
          have hneL : algebraMap K L (Z k0 (π r)) ≠ 0 := fun h => hk0 (hι_inj (by simpa [ι] using h))
          rw [eq_div_iff hneL]; exact heq0.symm
        rw [hγ_eq] at heq1
        simpa [map_mul] using heq1
    choose γ hγ0 hZ' using hdesc
    exact ⟨π, γ, hγ0, fun k r => hZ' r k⟩
  obtain ⟨πA, α0, hα0, hA'0⟩ := hperm_mode B B' C C' A A' hkBR hkCR hkAR hB hC hA (by omega)
    (fun j k i => by simpa [mul_assoc, mul_comm, mul_left_comm] using hT i j k)
  obtain ⟨πB, β0, hβ0, hB'0⟩ := hperm_mode C C' A A' B B' hkCR hkAR hkBR hC hA hB (by omega)
    (fun k i j => by simpa [mul_assoc, mul_comm, mul_left_comm] using hT i j k)
  obtain ⟨πC, γ, hγ0, hC'⟩ := hperm_mode A A' B B' C C' hkAR hkBR hkCR hA hB hC hsum hT
  let σ : Equiv.Perm (Fin R) := πC.symm.trans πA
  let τ : Equiv.Perm (Fin R) := πC.symm.trans πB
  let cAB : Fin R → K := fun r => α0 (πC.symm r) * β0 (πC.symm r) * γ (πC.symm r)
  have hcAB0 : ∀ r, cAB r ≠ 0 := fun r => mul_ne_zero (mul_ne_zero (hα0 _) (hβ0 _)) (hγ0 _)
  have hrel : ∀ i j k, ∑ r : Fin R, A i r * B j r * C k r =
      ∑ r : Fin R, cAB r * A i (σ r) * B j (τ r) * C k r := fun i j k => by
    rw [hT i j k]
    calc ∑ r : Fin R, A' i r * B' j r * C' k r
        = ∑ r : Fin R, (α0 r * β0 r * γ r) * A i (πA r) * B j (πB r) * C k (πC r) :=
          Finset.sum_congr rfl fun r _ => by rw [hA'0 i r, hB'0 j r, hC' k r]; ring
      _ = ∑ r : Fin R, cAB r * A i (σ r) * B j (τ r) * C k r := by
          rw [← Equiv.sum_comp πC.symm]
          exact Finset.sum_congr rfl fun r _ => by simp [cAB, σ, τ]
  have hsep_col : ∀ {p kp : ℕ} (M : Matrix (Fin p) (Fin R) K) (U : Finset (Fin R)) (r0 : Fin R),
      A57.HasKRank M kp → r0 ∈ U → U.card ≤ kp →
      ∃ u : Fin p → K, (∀ r ∈ U.erase r0, u ⬝ᵥ (fun i => M i r) = 0) ∧
        u ⬝ᵥ (fun i => M i r0) = 1 := fun {p kp} M U r0 hM hr0U hUk => by
    have hli := hM U hUk
    have hnot : (fun i => M i r0) ∉
        Submodule.span K (Set.range fun r : {r // r ∈ U.erase r0} => fun i => M i r.val) := by
      intro hmem; rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hrel0 : ∑ r : {r // r ∈ U},
          (if r.val = r0 then (1 : K) else if hr : r.val ∈ U.erase r0 then -c ⟨r.val, hr⟩ else 0) •
            (fun i => M i r.val) = 0 := by
        ext i; have hi := congrFun hc i
        rw [Finsupp.sum_fintype _ _ (by simp)] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        rw [Finset.sum_coe_sort U (fun x => (if x = r0 then (1 : K) else if hr : x ∈ U.erase r0 then -c ⟨x, hr⟩ else 0) * M i x), ← Finset.add_sum_erase U _ hr0U]
        simp only [ite_true, one_mul]
        have hrest : ∑ x ∈ U.erase r0,
            (if x = r0 then (1 : K) else if hr : x ∈ U.erase r0 then -c ⟨x, hr⟩ else 0) * M i x =
            -(∑ x : {r // r ∈ U.erase r0}, c x * M i x.val) := by
          rw [← Finset.sum_attach (U.erase r0), ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ => by
            simp [Finset.ne_of_mem_erase x.property, x.property]
        rw [hrest, hi, add_neg_cancel]
      have h1 := Fintype.linearIndependent_iff.mp hli _ hrel0 ⟨r0, hr0U⟩; simp at h1
    obtain ⟨u, hu0, hu1⟩ := exists_sep_functional _ hnot
    exact ⟨u, fun r hr => hu0 _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩), hu1⟩
  have hslice_sep : ∀ (r0 : Fin R) (S : Finset (Fin R)), r0 ∈ S → S.card = R - kC + 1 →
      ∃ x : Fin m₃ → K,
        (∀ r, r ∉ S → x ⬝ᵥ (fun k => C k r) = 0) ∧
        x ⬝ᵥ (fun k => C k r0) = 1 := fun r0 S hr0 hSc => by
    have hnot : r0 ∉ Finset.univ \ S := fun h => (Finset.mem_sdiff.mp h).2 hr0
    have hcomp_c : (insert r0 (Finset.univ \ S)).card = kC := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hSc]; omega
    obtain ⟨x, hx0, hx1⟩ := hsep_col C (insert r0 (Finset.univ \ S)) r0 hC (Finset.mem_insert_self _ _) hcomp_c.le
    refine ⟨x, fun r hr => hx0 r ?_, hx1⟩
    have hrne : r ≠ r0 := fun h => hr (h ▸ hr0)
    exact Finset.mem_erase.mpr ⟨hrne, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩)⟩
  have hσ_id : ∀ r0 : Fin R, σ r0 = r0 := by
    intro r0; by_contra hne
    have hcard_avail : R - kC ≤ ((Finset.univ.erase r0).erase (σ r0)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcard_avail
    set S := insert r0 J
    have hr0J : r0 ∉ J := fun h => (Finset.notMem_erase r0 _) (Finset.mem_of_mem_erase (hJsub h))
    have hσS : σ r0 ∉ S := fun hm => by
      rcases Finset.mem_insert.mp hm with h | h
      · exact hne h
      · exact (Finset.notMem_erase (σ r0) _) (hJsub h)
    have hScard : S.card = R - kC + 1 := by rw [Finset.card_insert_of_notMem hr0J, hJcard]
    obtain ⟨x, hx0, hx1⟩ := hslice_sep r0 S (Finset.mem_insert_self _ _) hScard
    set v : Fin R → K := fun r => x ⬝ᵥ fun k => C k r
    set U := vecSupp v
    have hUS : U ⊆ S := fun r hr => by by_contra hnot; exact (mem_vecSupp v r).mp hr (hx0 r hnot)
    have hr0U : r0 ∈ U := (mem_vecSupp v r0).mpr (by rw [show v r0 = 1 from hx1]; exact one_ne_zero)
    have hUcard : U.card ≤ R - kC + 1 := (Finset.card_le_card hUS).trans hScard.le
    have hMx : ∀ i j, ∑ r ∈ U, v r * A i r * B j r = ∑ r ∈ U, cAB r * v r * A i (σ r) * B j (τ r) := by
      intro i j
      have hcon : ∀ (f : Fin R → Fin m₁ → K) (g : Fin R → Fin m₂ → K) (w : Fin R → K),
          ∑ k : Fin m₃, x k * (∑ r : Fin R, f r i * g r j * C k r * w r) =
            ∑ r ∈ U, w r * v r * f r i * g r j := fun f g w => by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have : ∑ r : Fin R, ∑ k : Fin m₃, x k * (f r i * g r j * C k r * w r) =
            ∑ r : Fin R, w r * v r * f r i * g r j := Finset.sum_congr rfl fun r _ => by
          simp only [v, dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]; symm
        exact Finset.sum_subset (Finset.subset_univ U) fun r _ hr => by
          have hv0 : v r = 0 := not_not.mp (by rwa [mem_vecSupp] at hr); simp [hv0]
      have hl := hcon (fun r i => A i r) (fun r j => B j r) (fun _ => 1)
      have hr := hcon (fun r i => A i (σ r)) (fun r j => B j (τ r)) cAB
      have hmid : ∑ k : Fin m₃, x k * (∑ r : Fin R, A i r * B j r * C k r * 1) =
          ∑ k : Fin m₃, x k * (∑ r : Fin R, A i (σ r) * B j (τ r) * C k r * cAB r) :=
        Finset.sum_congr rfl fun k _ => congrArg (x k * ·) (by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hrel i j k)
      simpa using hl.symm.trans (hmid.trans hr)
    have hτU_card : (U.image τ).card ≤ kB := (Finset.card_image_le (f := τ) (s := U)).trans (by omega)
    obtain ⟨w, hw0, hw1⟩ := hsep_col B (U.image τ) (τ r0) hB (Finset.mem_image_of_mem τ hr0U) hτU_card
    have hcomb : (cAB r0 * v r0) • (fun i => A i (σ r0)) =
        ∑ r ∈ U, (v r * (w ⬝ᵥ fun j => B j r)) • (fun i => A i r) := by
      ext i
      have hsum_eq := Finset.sum_congr (rfl : Finset.univ = Finset.univ)
        (fun j (_ : j ∈ Finset.univ) => congrArg (w j * ·) (hMx i j))
      simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum_eq ⊢
      rw [Finset.sum_comm] at hsum_eq; conv_rhs at hsum_eq => rw [Finset.sum_comm]
      have hL : ∑ r ∈ U, ∑ j : Fin m₂, w j * (v r * A i r * B j r) =
          ∑ r ∈ U, v r * (w ⬝ᵥ fun j => B j r) * A i r := Finset.sum_congr rfl fun r _ => by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hR : ∑ r ∈ U, ∑ j : Fin m₂, w j * (cAB r * v r * A i (σ r) * B j (τ r)) =
          cAB r0 * v r0 * A i (σ r0) := by
        rw [Finset.sum_eq_single r0]
        · have : ∑ j : Fin m₂, w j * (cAB r0 * v r0 * A i (σ r0) * B j (τ r0)) =
              cAB r0 * v r0 * A i (σ r0) * (w ⬝ᵥ fun j => B j (τ r0)) := by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, hw1, mul_one]
        · intro r hrU hrne
          have hzr : w ⬝ᵥ (fun j => B j (τ r)) = 0 := hw0 (τ r) (Finset.mem_erase.mpr
            ⟨fun h => hrne (τ.injective h), Finset.mem_image_of_mem τ hrU⟩)
          have : ∑ j : Fin m₂, w j * (cAB r * v r * A i (σ r) * B j (τ r)) =
              cAB r * v r * A i (σ r) * (w ⬝ᵥ fun j => B j (τ r)) := by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, hzr, mul_zero]
        · intro hm; exact (hm hr0U).elim
      rw [hL, hR] at hsum_eq; exact hsum_eq.symm
    have hσ_not_U : σ r0 ∉ U := fun hm => hσS (hUS hm)
    have hli_A := hA (insert (σ r0) U) (by rw [Finset.card_insert_of_notMem hσ_not_U]; omega)
    have hrelA : ∑ r : {r // r ∈ insert (σ r0) U},
        (if r.val = σ r0 then cAB r0 * v r0 else -(v r.val * (w ⬝ᵥ fun j => B j r.val))) •
          (fun i => A i r.val) = 0 := by
      ext i; have hi := congrFun hcomb i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [Finset.sum_coe_sort (insert (σ r0) U) (fun x => (if x = σ r0 then cAB r0 * v r0 else -(v x * (w ⬝ᵥ fun j => B j x))) * A i x), Finset.sum_insert hσ_not_U]; simp only [ite_true]
      have hrest : ∑ x ∈ U, (if x = σ r0 then cAB r0 * v r0 else -(v x * (w ⬝ᵥ fun j => B j x))) * A i x =
          -(∑ x ∈ U, v x * (w ⬝ᵥ fun j => B j x) * A i x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x hx => by
          have hxne : x ≠ σ r0 := fun h => hσ_not_U (h ▸ hx); simp [hxne]
      rw [hrest, ← hi, add_neg_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hli_A _ hrelA ⟨σ r0, Finset.mem_insert_self _ _⟩
    simp only [ite_true] at h0
    exact (mul_eq_zero.mp h0).elim (hcAB0 r0) ((mem_vecSupp v r0).mp hr0U)
  have hτ_id : ∀ r0 : Fin R, τ r0 = r0 := by
    intro r0; by_contra hne
    have hcard_avail : R - kC ≤ ((Finset.univ.erase r0).erase (τ r0)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcard_avail
    set S := insert r0 J
    have hr0J : r0 ∉ J := fun h => (Finset.notMem_erase r0 _) (Finset.mem_of_mem_erase (hJsub h))
    have hScard : S.card = R - kC + 1 := by rw [Finset.card_insert_of_notMem hr0J, hJcard]
    obtain ⟨x, hx0, hx1⟩ := hslice_sep r0 S (Finset.mem_insert_self _ _) hScard
    set v : Fin R → K := fun r => x ⬝ᵥ fun k => C k r
    set U := vecSupp v
    have hUS : U ⊆ S := fun r hr => by by_contra hnot; exact (mem_vecSupp v r).mp hr (hx0 r hnot)
    have hr0U : r0 ∈ U := (mem_vecSupp v r0).mpr (by rw [show v r0 = 1 from hx1]; exact one_ne_zero)
    have hUcard : U.card ≤ R - kC + 1 := (Finset.card_le_card hUS).trans hScard.le
    have hMx : ∀ i j, ∑ r ∈ U, v r * A i r * B j r = ∑ r ∈ U, cAB r * v r * A i r * B j (τ r) := by
      intro i j
      have hcon : ∀ (g : Fin R → Fin m₂ → K) (w : Fin R → K),
          ∑ k : Fin m₃, x k * (∑ r : Fin R, A i r * g r j * C k r * w r) =
            ∑ r ∈ U, w r * v r * A i r * g r j := fun g w => by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have : ∑ r : Fin R, ∑ k : Fin m₃, x k * (A i r * g r j * C k r * w r) =
            ∑ r : Fin R, w r * v r * A i r * g r j := Finset.sum_congr rfl fun r _ => by
          simp only [v, dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]; symm
        exact Finset.sum_subset (Finset.subset_univ U) fun r _ hr => by
          have hv0 : v r = 0 := not_not.mp (by rwa [mem_vecSupp] at hr); simp [hv0]
      have hl := hcon (fun r j => B j r) (fun _ => 1)
      have hr := hcon (fun r j => B j (τ r)) cAB
      have hmid : ∑ k : Fin m₃, x k * (∑ r : Fin R, A i r * B j r * C k r * 1) =
          ∑ k : Fin m₃, x k * (∑ r : Fin R, A i r * B j (τ r) * C k r * cAB r) :=
        Finset.sum_congr rfl fun k _ => congrArg (x k * ·) (by
          simpa [hσ_id, mul_assoc, mul_comm, mul_left_comm] using hrel i j k)
      simpa using hl.symm.trans (hmid.trans hr)
    obtain ⟨u, hu0, hu1⟩ := hsep_col A U r0 hA hr0U (by omega)
    have hcomb : (cAB r0 * v r0) • (fun j => B j (τ r0)) = (v r0) • (fun j => B j r0) := by
      ext j
      have hsum_eq := Finset.sum_congr (rfl : Finset.univ = Finset.univ)
        (fun i (_ : i ∈ Finset.univ) => congrArg (u i * ·) (hMx i j))
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul] at hsum_eq ⊢
      rw [Finset.sum_comm] at hsum_eq; conv_rhs at hsum_eq => rw [Finset.sum_comm]
      have hL : ∑ r ∈ U, ∑ i : Fin m₁, u i * (v r * A i r * B j r) = v r0 * B j r0 := by
        rw [Finset.sum_eq_single r0]
        · have : ∑ i : Fin m₁, u i * (v r0 * A i r0 * B j r0) =
              v r0 * B j r0 * (u ⬝ᵥ fun i => A i r0) := by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hu1, mul_one]
        · intro r hrU hrne
          have : ∑ i : Fin m₁, u i * (v r * A i r * B j r) =
              v r * B j r * (u ⬝ᵥ fun i => A i r) := by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hu0 r (Finset.mem_erase.mpr ⟨hrne, hrU⟩), mul_zero]
        · intro hm; exact (hm hr0U).elim
      have hR : ∑ r ∈ U, ∑ i : Fin m₁, u i * (cAB r * v r * A i r * B j (τ r)) =
          cAB r0 * v r0 * B j (τ r0) := by
        rw [Finset.sum_eq_single r0]
        · have : ∑ i : Fin m₁, u i * (cAB r0 * v r0 * A i r0 * B j (τ r0)) =
              cAB r0 * v r0 * B j (τ r0) * (u ⬝ᵥ fun i => A i r0) := by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hu1, mul_one]
        · intro r hrU hrne
          have : ∑ i : Fin m₁, u i * (cAB r * v r * A i r * B j (τ r)) =
              cAB r * v r * B j (τ r) * (u ⬝ᵥ fun i => A i r) := by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hu0 r (Finset.mem_erase.mpr ⟨hrne, hrU⟩), mul_zero]
        · intro hm; exact (hm hr0U).elim
      rw [hL, hR] at hsum_eq; exact hsum_eq.symm
    have hli_B := hB {r0, τ r0} (by rw [Finset.card_pair (Ne.symm hne)]; exact hkB2)
    have hrelB : (cAB r0 * v r0) • (fun j => B j (τ r0)) + (-(v r0)) • (fun j => B j r0) = 0 := by
      ext j; have := congrFun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linear_combination this
    have hc := Fintype.linearIndependent_iff.mp hli_B
      (fun r => if r.val = τ r0 then cAB r0 * v r0 else -v r0)
      (by
        rw [Finset.sum_coe_sort ({r0, τ r0} : Finset (Fin R))
          (fun r => (if r = τ r0 then cAB r0 * v r0 else -v r0) • (fun j => B j r)),
          Finset.sum_pair (Ne.symm hne)]
        simp only [Ne.symm hne, ite_false, ite_true]; rw [add_comm]; exact hrelB)
      ⟨τ r0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    simp only [ite_true] at hc
    exact (mul_eq_zero.mp hc).elim (hcAB0 r0) ((mem_vecSupp v r0).mp hr0U)
  have hcAB_one : ∀ r0 : Fin R, cAB r0 = 1 := by
    intro r0
    have hcard_avail : R - kC ≤ (Finset.univ.erase r0).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcard_avail
    set S := insert r0 J
    have hr0J : r0 ∉ J := fun h => (Finset.notMem_erase r0 _) (hJsub h)
    have hScard : S.card = R - kC + 1 := by rw [Finset.card_insert_of_notMem hr0J, hJcard]
    obtain ⟨x, hx0, hx1⟩ := hslice_sep r0 S (Finset.mem_insert_self _ _) hScard
    set v : Fin R → K := fun r => x ⬝ᵥ fun k => C k r
    set U := vecSupp v
    have hUS : U ⊆ S := fun r hr => by by_contra hnot; exact (mem_vecSupp v r).mp hr (hx0 r hnot)
    have hr0U : r0 ∈ U := (mem_vecSupp v r0).mpr (by rw [show v r0 = 1 from hx1]; exact one_ne_zero)
    have hUcard : U.card ≤ R - kC + 1 := (Finset.card_le_card hUS).trans hScard.le
    have hMx : ∀ i j, ∑ r ∈ U, v r * (1 - cAB r) * A i r * B j r = 0 := fun i j => by
      have hcon : ∑ k : Fin m₃, x k * (∑ r : Fin R, (1 - cAB r) * A i r * B j r * C k r) =
          ∑ r ∈ U, v r * (1 - cAB r) * A i r * B j r := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have : ∑ r : Fin R, ∑ k : Fin m₃, x k * ((1 - cAB r) * A i r * B j r * C k r) =
            ∑ r : Fin R, v r * (1 - cAB r) * A i r * B j r := Finset.sum_congr rfl fun r _ => by
          simp only [v, dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]; symm
        exact Finset.sum_subset (Finset.subset_univ U) fun r _ hr => by
          have hv0 : v r = 0 := not_not.mp (by rwa [mem_vecSupp] at hr); simp [hv0]
      rw [← hcon]; refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : ∑ r : Fin R, (1 - cAB r) * A i r * B j r * C k r = 0 := by
        have h1 := hrel i j k
        have : ∑ r : Fin R, (1 - cAB r) * A i r * B j r * C k r =
            (∑ r : Fin R, A i r * B j r * C k r) - ∑ r : Fin R, cAB r * A i r * B j r * C k r := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [this]; simpa [hσ_id, hτ_id] using sub_eq_zero.mpr h1
      rw [h0, mul_zero]
    obtain ⟨u, hu0, hu1⟩ := hsep_col A U r0 hA hr0U (by omega)
    have hBne : ∃ j0 : Fin m₂, B j0 r0 ≠ 0 := by
      by_contra hall; push_neg at hall
      exact (hB {r0} (by simp; omega)).ne_zero ⟨r0, Finset.mem_singleton_self r0⟩ (funext hall)
    obtain ⟨j0, hj0⟩ := hBne
    have h0 : ∑ i : Fin m₁, u i * (∑ r ∈ U, v r * (1 - cAB r) * A i r * B j0 r) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hMx i j0, mul_zero]
    simp_rw [Finset.mul_sum] at h0; rw [Finset.sum_comm] at h0
    rw [Finset.sum_eq_single r0] at h0
    · have : ∑ i : Fin m₁, u i * (v r0 * (1 - cAB r0) * A i r0 * B j0 r0) =
          v r0 * (1 - cAB r0) * B j0 r0 * (u ⬝ᵥ fun i => A i r0) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hu1, mul_one, show v r0 = 1 from hx1, one_mul] at h0
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hj0)).symm
    · intro r hrU hrne
      have : ∑ i : Fin m₁, u i * (v r * (1 - cAB r) * A i r * B j0 r) =
          v r * (1 - cAB r) * B j0 r * (u ⬝ᵥ fun i => A i r) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hu0 r (Finset.mem_erase.mpr ⟨hrne, hrU⟩), mul_zero]
    · intro hm; exact (hm hr0U).elim
  refine ⟨πC, α0, β0, γ, fun r => by simpa [cAB] using hcAB_one (πC r),
    fun i r => by rw [hA'0 i r, show πA r = πC r by simpa [σ] using hσ_id (πC r)],
    fun j r => by rw [hB'0 j r, show πB r = πC r by simpa [τ] using hτ_id (πC r)], hC'⟩

end Kruskal

/-! ### Section 2: Sharp Hyperbolic Gromov Constants (`δ_4pt = log 2`, `δ_thin = log(1 + √2)`)
    & Quaternion `S³ → SO(3)` Surjectivity (`A58 × A56`) -/

section HyperbolicSO3

private def eSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i ^ 2

private noncomputable def eDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)

private noncomputable def vRho1 {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  eDist x y / ((1 + Real.sqrt (eSq x)) * (1 + Real.sqrt (eSq y)))

private noncomputable def vRho2 {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y) /
    ((1 + Real.sqrt (eSq x)) * (1 + Real.sqrt (eSq y)))

private lemma eDist_triangle {d : ℕ} (x y z : Fin d → ℝ) :
    eDist x y ≤ eDist x z + eDist z y := by
  have hcs : ∑ i : Fin d, (x i - z i) * (z i - y i) ≤ eDist x z * eDist z y := by
    have h1 := Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i - z i) (fun i => z i - y i))
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hexp : ∑ i : Fin d, (x i - y i) ^ 2 =
      ∑ i : Fin d, (x i - z i) ^ 2 + ∑ i : Fin d, (z i - y i) ^ 2 +
        2 * ∑ i : Fin d, (x i - z i) * (z i - y i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq_le : ∑ i : Fin d, (x i - y i) ^ 2 ≤ (eDist x z + eDist z y) ^ 2 := by
    have hxz : eDist x z ^ 2 = ∑ i : Fin d, (x i - z i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hzy : eDist z y ^ 2 = ∑ i : Fin d, (z i - y i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hexp, add_sq, hxz, hzy]; linarith
  calc eDist x y ≤ Real.sqrt ((eDist x z + eDist z y) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = eDist x z + eDist z y := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma eDist_inv {d : ℕ} (x y : Fin d → ℝ) (hx : 0 < eSq x) (hy : 0 < eSq y) :
    eDist (fun i => x i / eSq x) (fun i => y i / eSq y) =
      eDist x y / (Real.sqrt (eSq x) * Real.sqrt (eSq y)) := by
  have hsq : ∑ i : Fin d, (x i / eSq x - y i / eSq y) ^ 2 =
      (∑ i : Fin d, (x i - y i) ^ 2) / (eSq x * eSq y) := by
    have hL : ∑ i : Fin d, (x i / eSq x - y i / eSq y) ^ 2 =
        1 / eSq x - 2 * (∑ i : Fin d, x i * y i) / (eSq x * eSq y) + 1 / eSq y := by
      have : ∑ i : Fin d, (x i / eSq x - y i / eSq y) ^ 2 =
          (∑ i : Fin d, x i ^ 2) / eSq x ^ 2 -
            2 * (∑ i : Fin d, x i * y i) / (eSq x * eSq y) +
            (∑ i : Fin d, y i ^ 2) / eSq y ^ 2 := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by field_simp [hx.ne', hy.ne']; ring
      rw [this]; change eSq x / eSq x ^ 2 - _ + eSq y / eSq y ^ 2 = _
      field_simp [hx.ne', hy.ne']
    have hR : ∑ i : Fin d, (x i - y i) ^ 2 = eSq x - 2 * (∑ i : Fin d, x i * y i) + eSq y := by
      simp only [eSq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR]; field_simp [hx.ne', hy.ne']; ring
  unfold eDist
  rw [hsq, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_mul hx.le]

private lemma eDist_le_aBall {d : ℕ} (x y : Fin d → ℝ) (hx : eSq x < 1) (hy : eSq y < 1) :
    eDist x y ≤ Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y) := by
  apply Real.sqrt_le_sqrt
  have h1 : ∑ i : Fin d, (x i - y i) ^ 2 = eSq x - 2 * (∑ i : Fin d, x i * y i) + eSq y := by
    simp only [eSq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]; nlinarith

private lemma aBall_eq_norm_mul_inv {d : ℕ} (x y : Fin d → ℝ) (hy : 0 < eSq y) :
    Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y) =
      Real.sqrt (eSq y) * eDist x (fun i => y i / eSq y) := by
  rw [eDist, ← Real.sqrt_mul hy.le]; congr 1
  have h : ∑ i : Fin d, (x i - y i / eSq y) ^ 2 =
      eSq x - 2 * (∑ i : Fin d, x i * y i) / eSq y + (∑ i : Fin d, y i ^ 2) / eSq y ^ 2 := by
    unfold eSq
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp [hy.ne']; ring
  rw [h]; change _ = eSq y * (eSq x - 2 * (∑ i, x i * y i) / eSq y + eSq y / eSq y ^ 2)
  field_simp [hy.ne']; ring

private lemma visual_metric_triangle {d : ℕ} (x y z : Fin d → ℝ)
    (hx : eSq x < 1) (hy : eSq y < 1) (hz : eSq z < 1) :
    vRho1 x y + vRho2 x y ≤ (vRho1 x z + vRho2 x z) + (vRho1 z y + vRho2 z y) := by
  have hx_nn : 0 ≤ eSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy_nn : 0 ≤ eSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz_nn : 0 ≤ eSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set nx := Real.sqrt (eSq x); set ny := Real.sqrt (eSq y); set nz := Real.sqrt (eSq z)
  set axy := Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y)
  set axz := Real.sqrt (1 - 2 * (∑ i : Fin d, x i * z i) + eSq x * eSq z)
  set azy := Real.sqrt (1 - 2 * (∑ i : Fin d, z i * y i) + eSq z * eSq y)
  have hptol0 : eDist x y * nz ≤ eDist x z * ny + eDist z y * nx := by
    by_cases hz0 : eSq z = 0
    · simp only [nz, hz0, Real.sqrt_zero, mul_zero]; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hz_pos : 0 < eSq z := lt_of_le_of_ne hz_nn (Ne.symm hz0)
    by_cases hx0 : eSq x = 0
    · have hxeq : ∀ i, x i = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp hx0 i (Finset.mem_univ i))
      have hdxy : eDist x y = ny := by simp [eDist, ny, eSq, hxeq]
      have hdxz : eDist x z = nz := by simp [eDist, nz, eSq, hxeq]
      rw [hdxy, hdxz, show nx = 0 by simp [nx, hx0]]; linarith
    have hx_pos : 0 < eSq x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
    by_cases hy0 : eSq y = 0
    · have hyeq : ∀ i, y i = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y j)).mp hy0 i (Finset.mem_univ i))
      have hdxy : eDist x y = nx := by simp [eDist, nx, eSq, hyeq]
      have hdzy : eDist z y = nz := by simp [eDist, nz, eSq, hyeq]
      rw [hdxy, hdzy, show ny = 0 by simp [ny, hy0]]; linarith
    have hy_pos : 0 < eSq y := lt_of_le_of_ne hy_nn (Ne.symm hy0)
    have htri := eDist_triangle (fun i => x i / eSq x) (fun i => y i / eSq y) (fun i => z i / eSq z)
    rw [eDist_inv x y hx_pos hy_pos, eDist_inv x z hx_pos hz_pos, eDist_inv z y hz_pos hy_pos] at htri
    have hmul := mul_le_mul_of_nonneg_right htri (show 0 ≤ nx * ny * nz by positivity)
    have h1 : eDist x y / (nx * ny) * (nx * ny * nz) = eDist x y * nz := by
      have hnx0 : nx ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hny0 : ny ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
      field_simp [hnx0, hny0]
    have h2 : (eDist x z / (nx * nz) + eDist z y / (nz * ny)) * (nx * ny * nz) = eDist x z * ny + eDist z y * nx := by
      have hnx0 : nx ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hny0 : ny ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
      have hnz0 : nz ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
      field_simp [hnx0, hny0, hnz0]
    linarith [h1, h2, hmul]
  have hrho1 : vRho1 x y ≤ vRho1 x z + vRho1 z y := by
    have hsum : eDist x y * (1 + nz) ≤ eDist x z * (1 + ny) + eDist z y * (1 + nx) := by
      linarith [eDist_triangle x y z, hptol0]
    have hd1 : 0 < 1 + nx := by positivity
    have hd2 : 0 < 1 + ny := by positivity
    have hd3 : 0 < 1 + nz := by positivity
    change eDist x y / ((1 + nx) * (1 + ny)) ≤
      eDist x z / ((1 + nx) * (1 + nz)) + eDist z y / ((1 + nz) * (1 + ny))
    have h := div_le_div_of_nonneg_right hsum (show 0 ≤ (1 + nx) * (1 + ny) * (1 + nz) by positivity)
    convert h using 1 <;> field_simp [hd1.ne', hd2.ne', hd3.ne']
  have h2a : axy ≤ ny * eDist x z + azy := by
    by_cases hy0 : eSq y = 0
    · have hyeq : ∀ i, y i = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y j)).mp hy0 i (Finset.mem_univ i))
      rw [show axy = 1 by simp [axy, eSq, hyeq], show azy = 1 by simp [azy, eSq, hyeq],
          show ny = 0 by simp [ny, hy0]]; norm_num
    have hy_pos : 0 < eSq y := lt_of_le_of_ne hy_nn (Ne.symm hy0)
    have hmul := mul_le_mul_of_nonneg_left (eDist_triangle x (fun i => y i / eSq y) z) (Real.sqrt_nonneg (eSq y))
    rw [mul_add, ← aBall_eq_norm_mul_inv x y hy_pos, ← aBall_eq_norm_mul_inv z y hy_pos] at hmul
    exact hmul
  have h2b : nz * axy ≤ nx * azy + eDist x z := by
    by_cases hz0 : eSq z = 0
    · rw [show nz = 0 by simp [nz, hz0], zero_mul]; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hz_pos : 0 < eSq z := lt_of_le_of_ne hz_nn (Ne.symm hz0)
    by_cases hx0 : eSq x = 0
    · have hxeq : ∀ i, x i = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp hx0 i (Finset.mem_univ i))
      rw [show axy = 1 by simp [axy, eSq, hxeq], show eDist x z = nz by simp [eDist, nz, eSq, hxeq],
          show nx = 0 by simp [nx, hx0]]; linarith
    have hx_pos : 0 < eSq x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
    have ht := eDist_triangle y (fun i => x i / eSq x) (fun i => z i / eSq z)
    have hswap : eDist (fun i => z i / eSq z) (fun i => x i / eSq x) =
        eDist (fun i => x i / eSq x) (fun i => z i / eSq z) := by
      unfold eDist; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hswap, eDist_inv x z hx_pos hz_pos] at ht
    have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ nx * nz by positivity)
    have hsym_ax : nx * eDist y (fun i => x i / eSq x) = axy := by
      rw [← aBall_eq_norm_mul_inv y x hx_pos]; dsimp [axy]; congr 1
      have hcomm : ∑ i : Fin d, y i * x i = ∑ i : Fin d, x i * y i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    have hsym_az : nz * eDist y (fun i => z i / eSq z) = azy := by
      rw [← aBall_eq_norm_mul_inv y z hz_pos]; dsimp [azy]; congr 1
      have hcomm : ∑ i : Fin d, y i * z i = ∑ i : Fin d, z i * y i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    have hL : nx * nz * eDist y (fun i => x i / eSq x) = nz * axy := by
      calc nx * nz * eDist y (fun i => x i / eSq x) = nz * (nx * eDist y (fun i => x i / eSq x)) := by ring
        _ = nz * axy := by rw [hsym_ax]
    have hR1 : nx * nz * eDist y (fun i => z i / eSq z) = nx * azy := by
      calc nx * nz * eDist y (fun i => z i / eSq z) = nx * (nz * eDist y (fun i => z i / eSq z)) := by ring
        _ = nx * azy := by rw [hsym_az]
    have hR2 : nx * nz * (eDist x z / (nx * nz)) = eDist x z :=
      mul_div_cancel₀ _ (mul_ne_zero (Real.sqrt_pos.mpr hx_pos).ne' (Real.sqrt_pos.mpr hz_pos).ne')
    rw [mul_add, hL, hR1, hR2] at hmul; exact hmul
  have hrho2 : vRho2 x y ≤ vRho2 x z + vRho2 z y := by
    have hsum : axy * (1 + nz) ≤ axz * (1 + ny) + azy * (1 + nx) := by
      nlinarith [h2a, h2b, eDist_le_aBall x z hx hz, show (0 : ℝ) ≤ ny by positivity]
    have hd1 : 0 < 1 + nx := by positivity
    have hd2 : 0 < 1 + ny := by positivity
    have hd3 : 0 < 1 + nz := by positivity
    change axy / ((1 + nx) * (1 + ny)) ≤
      axz / ((1 + nx) * (1 + nz)) + azy / ((1 + nz) * (1 + ny))
    have h := div_le_div_of_nonneg_right hsum (show 0 ≤ (1 + nx) * (1 + ny) * (1 + nz) by positivity)
    convert h using 1 <;> field_simp [hd1.ne', hd2.ne', hd3.ne']
  linarith

/-- Exact formula `exp(-(x | y)_0) = vRho1 x y + vRho2 x y` on `𝔹^d`. -/
private lemma exp_neg_gp_eq_vRho {d : ℕ} (x y : Fin d → ℝ) (hx : eSq x < 1) (hy : eSq y < 1) :
    Real.exp ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
        A56.poincareDist (fun _ => 0) y) / 2) = vRho1 x y + vRho2 x y := by
  have hx_nn : 0 ≤ eSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy_nn : 0 ≤ eSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set nx := Real.sqrt (eSq x); set ny := Real.sqrt (eSq y)
  have hnx1 : nx < 1 := by
    calc nx < Real.sqrt 1 := Real.sqrt_lt_sqrt hx_nn hx
      _ = 1 := Real.sqrt_one
  have hny1 : ny < 1 := by
    calc ny < Real.sqrt 1 := Real.sqrt_lt_sqrt hy_nn hy
      _ = 1 := Real.sqrt_one
  have hnx_sq : nx ^ 2 = eSq x := Real.sq_sqrt hx_nn
  have hny_sq : ny ^ 2 = eSq y := Real.sq_sqrt hy_nn
  have h1x : 0 < 1 - eSq x := by linarith
  have h1y : 0 < 1 - eSq y := by linarith
  have hexp0 : ∀ z : Fin d → ℝ, eSq z < 1 →
      Real.exp (A56.poincareDist (fun _ => 0) z) =
        (1 + Real.sqrt (eSq z)) / (1 - Real.sqrt (eSq z)) := fun z hz => by
    have hznn : 0 ≤ eSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnz_sq : Real.sqrt (eSq z) ^ 2 = eSq z := Real.sq_sqrt hznn
    have hnz1 : Real.sqrt (eSq z) < 1 := by
      calc Real.sqrt (eSq z) < Real.sqrt 1 := Real.sqrt_lt_sqrt hznn hz
        _ = 1 := Real.sqrt_one
    have harg : 1 + 2 * (∑ i : Fin d, (0 - z i) ^ 2) / ((1 - ∑ i : Fin d, (0 : ℝ) ^ 2) * (1 - eSq z)) =
        (1 + eSq z) / (1 - eSq z) := by
      rw [show ∑ i : Fin d, (0 - z i) ^ 2 = eSq z by simp [eSq]]; simp
      field_simp [show (1 - eSq z) ≠ 0 by linarith]; ring
    have hsq_eq : ((1 + eSq z) / (1 - eSq z)) ^ 2 - 1 = (2 * Real.sqrt (eSq z) / (1 - eSq z)) ^ 2 := by
      field_simp [show (1 - eSq z) ≠ 0 by linarith]; rw [hnz_sq]; ring
    have hpos_arg : 0 < (1 + eSq z) / (1 - eSq z) + 2 * Real.sqrt (eSq z) / (1 - eSq z) := by
      have : 0 < 1 - eSq z := by linarith
      positivity
    unfold A56.poincareDist A56.arcoshR
    rw [show 1 + 2 * (∑ i : Fin d, (0 - z i) ^ 2) /
          ((1 - ∑ i : Fin d, (0 : ℝ) ^ 2) * (1 - ∑ i : Fin d, z i ^ 2)) =
          (1 + eSq z) / (1 - eSq z) from harg,
        hsq_eq, Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)),
        Real.exp_log hpos_arg, ← add_div,
        show 1 + eSq z + 2 * Real.sqrt (eSq z) = (1 + Real.sqrt (eSq z)) ^ 2 by nlinarith [hnz_sq],
        show 1 - eSq z = (1 - Real.sqrt (eSq z)) * (1 + Real.sqrt (eSq z)) by nlinarith [hnz_sq]]
    field_simp [show 1 + Real.sqrt (eSq z) ≠ 0 by positivity, show 1 - Real.sqrt (eSq z) ≠ 0 by linarith]
  have hexp_xy : Real.exp (A56.poincareDist x y / 2) =
      (eDist x y + Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y)) /
        Real.sqrt ((1 - eSq x) * (1 - eSq y)) := by
    set C := 1 + 2 * (∑ i : Fin d, (x i - y i) ^ 2) / ((1 - eSq x) * (1 - eSq y))
    have hsq_exp : (Real.exp (A56.poincareDist x y / 2)) ^ 2 = C + Real.sqrt (C ^ 2 - 1) := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (A56.poincareDist x y / 2) = A56.poincareDist x y by push_cast; ring]
      unfold A56.poincareDist A56.arcoshR
      have hC1 : 1 ≤ C := by
        have : 0 ≤ 2 * (∑ i : Fin d, (x i - y i) ^ 2) / ((1 - eSq x) * (1 - eSq y)) :=
          div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
        linarith
      have hposC : 0 < C + Real.sqrt (C ^ 2 - 1) := by linarith [hC1, Real.sqrt_nonneg (C ^ 2 - 1)]
      exact Real.exp_log hposC
    have hsq_rhs : ((eDist x y + Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y)) /
        Real.sqrt ((1 - eSq x) * (1 - eSq y))) ^ 2 = C + Real.sqrt (C ^ 2 - 1) := by
      set d2 := ∑ i : Fin d, (x i - y i) ^ 2
      set D := (1 - eSq x) * (1 - eSq y)
      set a2 := 1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y
      have hD_pos : 0 < D := by positivity
      have hd2_eq : d2 = eSq x - 2 * (∑ i : Fin d, x i * y i) + eSq y := by
        simp only [d2, eSq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have ha2_eq : a2 = d2 + D := by dsimp [a2, D]; rw [hd2_eq]; ring
      have hd2_nn : 0 ≤ d2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have ha2_nn : 0 ≤ a2 := by rw [ha2_eq]; linarith
      have hC_sq : C ^ 2 - 1 = 4 * d2 * a2 / D ^ 2 := by
        dsimp [C]; rw [ha2_eq]; field_simp [hD_pos.ne']; ring
      unfold eDist
      rw [div_pow, Real.sq_sqrt hD_pos.le, add_sq, Real.sq_sqrt hd2_nn, Real.sq_sqrt ha2_nn,
          hC_sq, Real.sqrt_div (by positivity), Real.sqrt_sq hD_pos.le,
          show 4 * d2 * a2 = (2 * (Real.sqrt d2 * Real.sqrt a2)) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt hd2_nn, Real.sq_sqrt ha2_nn]; ring,
          Real.sqrt_sq (by positivity)]
      dsimp [C]; rw [ha2_eq]; field_simp [hD_pos.ne']; ring
    calc Real.exp (A56.poincareDist x y / 2)
        = Real.sqrt ((Real.exp (A56.poincareDist x y / 2)) ^ 2) := (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ = Real.sqrt (((eDist x y + Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y)) /
            Real.sqrt ((1 - eSq x) * (1 - eSq y))) ^ 2) := by rw [hsq_exp, hsq_rhs]
      _ = _ := Real.sqrt_sq (div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hsq_eq : (Real.exp ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
      A56.poincareDist (fun _ => 0) y) / 2)) ^ 2 = (vRho1 x y + vRho2 x y) ^ 2 := by
    rw [← Real.exp_nat_mul,
        show (2 : ℕ) * ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
          A56.poincareDist (fun _ => 0) y) / 2) =
          2 * (A56.poincareDist x y / 2) - A56.poincareDist (fun _ => 0) x -
            A56.poincareDist (fun _ => 0) y by push_cast; ring,
        Real.exp_sub, Real.exp_sub, show 2 * (A56.poincareDist x y / 2) =
          (2 : ℕ) * (A56.poincareDist x y / 2) by push_cast; ring,
        Real.exp_nat_mul, hexp_xy, hexp0 x hx, hexp0 y hy]
    change ((eDist x y + Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y)) /
        Real.sqrt ((1 - eSq x) * (1 - eSq y))) ^ 2 /
      ((1 + nx) / (1 - nx)) / ((1 + ny) / (1 - ny)) =
      (eDist x y / ((1 + nx) * (1 + ny)) +
        Real.sqrt (1 - 2 * (∑ i : Fin d, x i * y i) + eSq x * eSq y) / ((1 + nx) * (1 + ny))) ^ 2
    rw [div_pow, Real.sq_sqrt (by positivity),
        show 1 - eSq x = (1 - nx) * (1 + nx) by nlinarith [hnx_sq],
        show 1 - eSq y = (1 - ny) * (1 + ny) by nlinarith [hny_sq]]
    field_simp [show 1 - nx ≠ 0 by linarith, show 1 + nx ≠ 0 by positivity,
      show 1 - ny ≠ 0 by linarith, show 1 + ny ≠ 0 by positivity]
  calc Real.exp ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
        A56.poincareDist (fun _ => 0) y) / 2)
      = Real.sqrt ((Real.exp ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
          A56.poincareDist (fun _ => 0) y) / 2)) ^ 2) := (Real.sqrt_sq (Real.exp_pos _).le).symm
    _ = Real.sqrt ((vRho1 x y + vRho2 x y) ^ 2) := by rw [hsq_eq]
    _ = vRho1 x y + vRho2 x y := Real.sqrt_sq (by unfold vRho1 vRho2 eDist; positivity)

/-- Hyperboloid geodesic segment point (normalized positive combination of `u, v ∈ ℍ^d`). -/
noncomputable def hypGeodPt {d : ℕ} (u v : Fin (d + 1) → ℝ) (s : ℝ) : Fin (d + 1) → ℝ :=
  let c := fun i => (1 - s) * u i + s * v i
  fun i => c i / Real.sqrt (-A56.lorentzInner c c)

private lemma det_one_add_so3 (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRtR : Rᵀ * R = 1) (hdet : R.det = 1) :
    (1 + R).det = 2 * (1 + R.trace) := by
  have hadj : R.adjugate = Rᵀ := by
    have hmul : R.adjugate * R = 1 := by have := Matrix.adjugate_mul R; rwa [hdet, one_smul] at this
    calc R.adjugate = R.adjugate * (R * Rᵀ) := by
            rw [Matrix.mul_eq_one_comm.mp hRtR, Matrix.mul_one]
      _ = (R.adjugate * R) * Rᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = Rᵀ := by rw [hmul, Matrix.one_mul]
  have hc00 : R 1 1 * R 2 2 - R 1 2 * R 2 1 = R 0 0 := by
    have := congrFun (congrFun hadj 0) 0
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at this; linarith
  have hc11 : R 0 0 * R 2 2 - R 0 2 * R 2 0 = R 1 1 := by
    have := congrFun (congrFun hadj 1) 1
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at this; linarith
  have hc22 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = R 2 2 := by
    have := congrFun (congrFun hadj 2) 2
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at this; linarith
  have hd : R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1) -
      R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0) +
      R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0) = 1 := by rw [Matrix.det_fin_three] at hdet; linarith
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.add_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  linear_combination hc00 + hc11 + hc22 + hd

private lemma quat_surj_of_trace_gt (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRtR : Rᵀ * R = 1) (hdet : R.det = 1) (htr : 0 < 1 + R.trace) :
    ∃ q : A56.Quat4, A56.qNormSq q = 1 ∧ A56.quatToMat q = R := by
  have hUdet : IsUnit (1 + R).det := by
    rw [det_one_add_so3 R hRtR hdet]; exact isUnit_iff_ne_zero.mpr (by linarith)
  have hU : IsUnit (1 + R) := (Matrix.isUnit_iff_isUnit_det (1 + R)).mpr hUdet
  obtain ⟨hAskew, h1A, hinv, _⟩ := A56.converse_cayley_rodrigues_and_quaternion_so3.1 R hRtR hU
  obtain ⟨u, hu, _⟩ := A56.converse_cayley_rodrigues_and_quaternion_so3.2.2.1 (A55.cayley R) hAskew
  set s2 := 1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
  have hs2_pos : 0 < s2 := by positivity
  set s := Real.sqrt s2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
  refine ⟨(1 / s, -u 0 / s, -u 1 / s, -u 2 / s), ?_, ?_⟩
  · unfold A56.qNormSq; field_simp [hs_pos.ne']; linarith [Real.sq_sqrt hs2_pos.le]
  · have hq_mul : A56.quatToMat (1 / s, -u 0 / s, -u 1 / s, -u 2 / s) * (1 + A56.hat3 u) =
        1 - A56.hat3 u := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      have hsq : s ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
      fin_cases i <;> fin_cases j <;>
        simp only [A56.quatToMat, A56.hat3, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
        (field_simp [hs_pos.ne']; rw [hsq]; dsimp [s2]; ring)
    have hUAdet : IsUnit (1 + A56.hat3 u).det := by
      rw [hu]; exact (Matrix.isUnit_iff_isUnit_det _).mp h1A
    calc A56.quatToMat (1 / s, -u 0 / s, -u 1 / s, -u 2 / s)
        = (A56.quatToMat (1 / s, -u 0 / s, -u 1 / s, -u 2 / s) * (1 + A56.hat3 u)) *
            (1 + A56.hat3 u)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUAdet, Matrix.mul_one]
      _ = (1 - A56.hat3 u) * (1 + A56.hat3 u)⁻¹ := by rw [hq_mul]
      _ = A55.cayley (A55.cayley R) := by rw [hu]; rfl
      _ = R := hinv

/-- **Theorem 2 (`A58` / `A-22` — Closing BOTH `A56` / `A-20` Gaps!)**:
1. Sharp **4-point** Gromov hyperbolicity `δ_4pt = log 2` on `ℍ^d` for ALL `d : ℕ` (halving `A56`'s `2 log 2`).
2. Ideal-quadrilateral sharpness of `δ_4pt = log 2` for ALL `d ≥ 2`.
3. Sharp **Rips thin-triangle** constant `δ_thin = log(1 + √2)` on `ℍ^d` for ALL `d : ℕ`.
4. Ideal-triangle sharpness of `δ_thin = log(1 + √2)` for ALL `d ≥ 2`.
5. Full **surjectivity** of `quatToMat : S³ → SO(3)` (closing `A56`'s gap!). -/
theorem hyperbolic_sharp_gromov_and_so3_surjectivity :
    (∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      A56.IsHyperboloid u → A56.IsHyperboloid v →
      A56.IsHyperboloid z → A56.IsHyperboloid w →
      A56.hypDist u z + A56.hypDist v w ≤
        max (A56.hypDist u v + A56.hypDist z w) (A56.hypDist u w + A56.hypDist z v) +
          2 * Real.log 2) ∧
    (∀ {d : ℕ} (_hd : 2 ≤ d) (δ : ℝ), δ < Real.log 2 →
      ∃ u v z w : Fin (d + 1) → ℝ,
        A56.IsHyperboloid u ∧ A56.IsHyperboloid v ∧
        A56.IsHyperboloid z ∧ A56.IsHyperboloid w ∧
        max (A56.hypDist u v + A56.hypDist z w) (A56.hypDist u w + A56.hypDist z v) + 2 * δ <
          A56.hypDist u z + A56.hypDist v w) ∧
    (∀ {d : ℕ} (u v w : Fin (d + 1) → ℝ) (s : ℝ),
      A56.IsHyperboloid u → A56.IsHyperboloid v → A56.IsHyperboloid w →
      0 ≤ s → s ≤ 1 →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        (A56.hypDist (hypGeodPt u v s) (hypGeodPt u w t) ≤ Real.log (1 + Real.sqrt 2) ∨
         A56.hypDist (hypGeodPt u v s) (hypGeodPt v w t) ≤ Real.log (1 + Real.sqrt 2))) ∧
    (∀ {d : ℕ} (_hd : 2 ≤ d) (δ : ℝ), δ < Real.log (1 + Real.sqrt 2) →
      ∃ u v w : Fin (d + 1) → ℝ,
        A56.IsHyperboloid u ∧ A56.IsHyperboloid v ∧ A56.IsHyperboloid w ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          δ < A56.hypDist (hypGeodPt u v (1 / 2)) (hypGeodPt u w t) ∧
          δ < A56.hypDist (hypGeodPt u v (1 / 2)) (hypGeodPt v w t)) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 →
      ∃ q : A56.Quat4, A56.qNormSq q = 1 ∧ A56.quatToMat q = R) := by
  have hboost_eq : ∀ {d : ℕ} (p : Fin (d + 1) → ℝ), A56.IsHyperboloid p →
      ∃ L : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ),
        (∀ a b, A56.lorentzInner (L a) (L b) = A56.lorentzInner a b) ∧
        (∀ a, A56.IsHyperboloid a → A56.IsHyperboloid (L a)) ∧
        (∀ a b c, L (fun i => c * a i + b i) = fun i => c * L a i + L b i) ∧
        L p = Fin.cons 1 (fun _ => 0) := by
    intro d p hp
    set e0 : Fin (d + 1) → ℝ := Fin.cons 1 (fun _ => 0)
    by_cases hpe : p = e0
    · exact ⟨id, fun _ _ => rfl, fun _ h => h, fun _ _ _ => rfl, hpe⟩
    let w : Fin (d + 1) → ℝ := fun i => p i - e0 i
    have hww_eq : A56.lorentzInner w w = 2 * (p 0 - 1) := by
      unfold A56.lorentzInner w e0
      have hp1 : -(p 0 * p 0) + ∑ i : Fin d, p i.succ * p i.succ = -1 := hp.1
      simp only [Fin.cons_zero, Fin.cons_succ, sub_zero]; linarith
    have hp0_gt : 1 < p 0 := by
      have hp1 : ∑ i : Fin d, p i.succ ^ 2 = p 0 ^ 2 - 1 := by
        have := hp.1; unfold A56.lorentzInner at this
        have : ∑ i : Fin d, p i.succ * p i.succ = ∑ i : Fin d, p i.succ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => (sq _).symm
        linarith
      have hnn : 0 ≤ ∑ i : Fin d, p i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne (by nlinarith [hp.2]) fun heq => hpe ?_
      have hsum0 : ∑ i : Fin d, p i.succ ^ 2 = 0 := by rw [hp1, ← heq]; norm_num
      ext i; refine Fin.cases (by simp [e0, ← heq]) (fun j => ?_) i
      simp only [e0, Fin.cons_succ]
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (p k.succ)).mp hsum0 j (Finset.mem_univ j))
    have hww_pos : 0 < A56.lorentzInner w w := by linarith
    let L : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun a i =>
      a i - (2 * A56.lorentzInner a w / A56.lorentzInner w w) * w i
    have hlin : ∀ a b, ∀ c : ℝ, A56.lorentzInner (fun i => c * a i + b i) w =
        c * A56.lorentzInner a w + A56.lorentzInner b w := fun a b c => by
      unfold A56.lorentzInner; simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring
    have hisom : ∀ a b, A56.lorentzInner (L a) (L b) = A56.lorentzInner a b := fun a b => by
      set α := 2 * A56.lorentzInner a w / A56.lorentzInner w w
      set β := 2 * A56.lorentzInner b w / A56.lorentzInner w w
      have hexp : A56.lorentzInner (L a) (L b) =
          A56.lorentzInner a b - α * A56.lorentzInner w b - β * A56.lorentzInner a w +
            α * β * A56.lorentzInner w w := by
        unfold A56.lorentzInner L
        change -( (a 0 - α * w 0) * (b 0 - β * w 0) ) +
            ∑ i : Fin d, (a i.succ - α * w i.succ) * (b i.succ - β * w i.succ) =
          (-(a 0 * b 0) + ∑ i : Fin d, a i.succ * b i.succ) -
          α * (-(w 0 * b 0) + ∑ i : Fin d, w i.succ * b i.succ) -
          β * (-(a 0 * w 0) + ∑ i : Fin d, a i.succ * w i.succ) +
          α * β * (-(w 0 * w 0) + ∑ i : Fin d, w i.succ * w i.succ)
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        have h1 : ∑ i : Fin d, a i.succ * (β * w i.succ) = ∑ i : Fin d, β * (a i.succ * w i.succ) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have h2 : ∑ i : Fin d, α * w i.succ * b i.succ = ∑ i : Fin d, α * (w i.succ * b i.succ) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have h3 : ∑ i : Fin d, α * w i.succ * (β * w i.succ) = ∑ i : Fin d, α * (β * (w i.succ * w i.succ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2, h3]
        have h3' : ∑ i : Fin d, α * (β * (w i.succ * w i.succ)) = α * β * ∑ i : Fin d, w i.succ * w i.succ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h3', ← Finset.mul_sum, ← Finset.mul_sum]; ring
      have hcomm : A56.lorentzInner w b = A56.lorentzInner b w := by
        unfold A56.lorentzInner; congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hexp, hcomm]; dsimp [α, β]; field_simp [hww_pos.ne']; ring
    have hLp : L p = e0 := by
      have hpw : A56.lorentzInner p w = p 0 - 1 := by
        unfold A56.lorentzInner w e0
        have hp1 : -(p 0 * p 0) + ∑ i : Fin d, p i.succ * p i.succ = -1 := hp.1
        simp only [Fin.cons_zero, Fin.cons_succ, sub_zero]; linarith
      ext i; dsimp [L]; rw [hpw, hww_eq, div_self (by linarith : 2 * (p 0 - 1) ≠ 0), one_mul]
      dsimp [w]; ring
    have hpres : ∀ a, A56.IsHyperboloid a → A56.IsHyperboloid (L a) := fun a ha => by
      refine ⟨by rw [hisom, ha.1], ?_⟩
      have hrev := (A56.hyperbolic_lorentz_poincare_and_gromov.1 a p a ha hp ha).1
      have hdot : -A56.lorentzInner (L a) e0 = L a 0 := by simp [A56.lorentzInner, e0]
      rw [← hLp, hisom] at hdot; linarith
    exact ⟨L, hisom, hpres, fun a b c => by ext i; dsimp [L]; rw [hlin]; ring, hLp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Sharp 4-point Gromov hyperbolicity δ_4pt = log 2
    intro d u v z w hu hv hz hw
    obtain ⟨L, hisom, hpres, _, hLw⟩ := hboost_eq w hw
    have hd_eq : ∀ a b, A56.hypDist (L a) (L b) = A56.hypDist a b := fun a b => by
      simp [A56.hypDist, hisom]
    let x := A56.lorentzToPoincare (L u)
    let y := A56.lorentzToPoincare (L v)
    let q := A56.lorentzToPoincare (L z)
    have hxb : eSq x < 1 := (A56.hyperbolic_lorentz_poincare_and_gromov.2.1 (L u) (hpres u hu)).1
    have hyb : eSq y < 1 := (A56.hyperbolic_lorentz_poincare_and_gromov.2.1 (L v) (hpres v hv)).1
    have hqb : eSq q < 1 := (A56.hyperbolic_lorentz_poincare_and_gromov.2.1 (L z) (hpres z hz)).1
    have h0b : eSq (fun _ : Fin d => (0 : ℝ)) < 1 := by simp [eSq]
    have hp0 : A56.poincareToLorentz (fun _ : Fin d => (0 : ℝ)) = Fin.cons 1 (fun _ => 0) := by
      ext i; refine Fin.cases (by simp [A56.poincareToLorentz]) (fun j => by simp [A56.poincareToLorentz]) i
    have hdp : ∀ a b, A56.IsHyperboloid a → A56.IsHyperboloid b →
        A56.hypDist a b = A56.poincareDist (A56.lorentzToPoincare (L a)) (A56.lorentzToPoincare (L b)) :=
      fun a b ha hb => by
        rw [← hd_eq a b]
        have h1 := A56.hyperbolic_lorentz_poincare_and_gromov.2.1 (L a) (hpres a ha)
        have h2 := A56.hyperbolic_lorentz_poincare_and_gromov.2.1 (L b) (hpres b hb)
        have h3 := (A56.hyperbolic_lorentz_poincare_and_gromov.2.2.1 _ _ h1.1 h2.1).2.2
        rwa [h1.2, h2.2] at h3
    have hdp0 : ∀ a, A56.IsHyperboloid a →
        A56.hypDist a w = A56.poincareDist (fun _ => 0) (A56.lorentzToPoincare (L a)) := fun a ha => by
      rw [← hd_eq a w, hLw, ← hp0]
      have h1 := A56.hyperbolic_lorentz_poincare_and_gromov.2.1 (L a) (hpres a ha)
      have h3 := (A56.hyperbolic_lorentz_poincare_and_gromov.2.2.1 _ _ h0b h1.1).2.2
      rw [h1.2] at h3
      have hsym : A56.hypDist (L a) (A56.poincareToLorentz (fun _ => 0)) =
          A56.hypDist (A56.poincareToLorentz (fun _ => 0)) (L a) := by
        unfold A56.hypDist A56.lorentzInner; congr 3
        · ring
        · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rwa [hsym]
    have htri := visual_metric_triangle x q y hxb hqb hyb
    rw [← exp_neg_gp_eq_vRho x q hxb hqb, ← exp_neg_gp_eq_vRho x y hxb hyb,
        ← exp_neg_gp_eq_vRho y q hyb hqb] at htri
    have hmax : Real.exp ((A56.poincareDist x q - A56.poincareDist (fun _ => 0) x -
          A56.poincareDist (fun _ => 0) q) / 2) ≤
        2 * max (Real.exp ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
          A56.poincareDist (fun _ => 0) y) / 2))
          (Real.exp ((A56.poincareDist y q - A56.poincareDist (fun _ => 0) y -
          A56.poincareDist (fun _ => 0) q) / 2)) := by
      linarith [le_max_left (Real.exp ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
          A56.poincareDist (fun _ => 0) y) / 2))
        (Real.exp ((A56.poincareDist y q - A56.poincareDist (fun _ => 0) y -
          A56.poincareDist (fun _ => 0) q) / 2)),
        le_max_right (Real.exp ((A56.poincareDist x y - A56.poincareDist (fun _ => 0) x -
          A56.poincareDist (fun _ => 0) y) / 2))
        (Real.exp ((A56.poincareDist y q - A56.poincareDist (fun _ => 0) y -
          A56.poincareDist (fun _ => 0) q) / 2))]
    have hlog := Real.log_le_log (Real.exp_pos _) hmax
    rw [Real.log_exp, Real.log_mul (by norm_num) (lt_max_of_lt_left (Real.exp_pos _)).ne'] at hlog
    rw [hdp u z hu hz, hdp u v hu hv, hdp z v hz hv, hdp0 u hu, hdp0 v hv, hdp0 z hz]
    have hsym : A56.poincareDist q y = A56.poincareDist y q := by
      unfold A56.poincareDist
      rw [show ∑ i : Fin d, (q i - y i) ^ 2 = ∑ i : Fin d, (y i - q i) ^ 2 from
        Finset.sum_congr rfl fun _ _ => by ring]
      rw [mul_comm (1 - ∑ i : Fin d, q i ^ 2)]
    rw [hsym]
    change A56.poincareDist x q + A56.poincareDist (fun _ => 0) y ≤
      max (A56.poincareDist x y + A56.poincareDist (fun _ => 0) q)
        (A56.poincareDist (fun _ => 0) x + A56.poincareDist y q) + 2 * Real.log 2
    rcases le_total
        (A56.poincareDist x y - A56.poincareDist (fun _ => 0) x - A56.poincareDist (fun _ => 0) y)
        (A56.poincareDist y q - A56.poincareDist (fun _ => 0) y - A56.poincareDist (fun _ => 0) q) with hle | hle
    · rw [max_eq_right (Real.exp_le_exp.mpr (by linarith)), Real.log_exp] at hlog
      linarith [le_max_right (A56.poincareDist x y + A56.poincareDist (fun _ => 0) q)
        (A56.poincareDist (fun _ => 0) x + A56.poincareDist y q)]
    · rw [max_eq_left (Real.exp_le_exp.mpr (by linarith)), Real.log_exp] at hlog
      linarith [le_max_left (A56.poincareDist x y + A56.poincareDist (fun _ => 0) q)
        (A56.poincareDist (fun _ => 0) x + A56.poincareDist y q)]
  · -- (2) Ideal-quadrilateral sharpness of δ_4pt = log 2 for ALL d ≥ 2
    intro d hd δ hδ
    have h2ed : 1 < 2 * Real.exp (-δ) := by
      have := Real.exp_lt_exp.mpr hδ; rw [Real.exp_log (by norm_num)] at this
      have : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos δ]
    set η := Real.sqrt (2 * Real.exp (-δ)) - 1
    have hη_pos : 0 < η := by
      have : (1 : ℝ) < Real.sqrt (2 * Real.exp (-δ)) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (2 * Real.exp (-δ)) := Real.sqrt_lt_sqrt (by norm_num) h2ed
      dsimp [η]; linarith
    set R := max 0 (-Real.log η) + 1
    have hR_pos : 0 < R := by linarith [le_max_left (0 : ℝ) (-Real.log η)]
    have hR_big : (1 + Real.exp (-2 * R)) ^ 2 < 2 * Real.exp (-δ) := by
      have h1 : -R < Real.log η := by linarith [le_max_right (0 : ℝ) (-Real.log η)]
      have h2 : Real.exp (-2 * R) < η := by
        calc Real.exp (-2 * R) < Real.exp (-R) := Real.exp_lt_exp.mpr (by linarith)
          _ < Real.exp (Real.log η) := Real.exp_lt_exp.mpr h1
          _ = η := Real.exp_log hη_pos
      have h3 : 1 + Real.exp (-2 * R) < Real.sqrt (2 * Real.exp (-δ)) := by dsimp [η] at h2; linarith
      calc (1 + Real.exp (-2 * R)) ^ 2 < Real.sqrt (2 * Real.exp (-δ)) ^ 2 :=
            sq_lt_sq' (by linarith [Real.exp_pos (-2 * R), Real.sqrt_nonneg (2 * Real.exp (-δ))]) h3
        _ = 2 * Real.exp (-δ) := Real.sq_sqrt (by positivity)
    let e1 : Fin (d + 1) → ℝ := fun i => if i.val = 1 then 1 else 0
    let e2 : Fin (d + 1) → ℝ := fun i => if i.val = 2 then 1 else 0
    let mkPt (s1 s2 : ℝ) : Fin (d + 1) → ℝ := fun i =>
      if i.val = 0 then Real.cosh R else Real.sinh R * (s1 * e1 i + s2 * e2 i)
    have hdot : ∀ s1 s2 t1 t2 : ℝ,
        -A56.lorentzInner (mkPt s1 s2) (mkPt t1 t2) =
          Real.cosh R ^ 2 - (s1 * t1 + s2 * t2) * Real.sinh R ^ 2 := fun s1 s2 t1 t2 => by
      unfold A56.lorentzInner mkPt
      have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      have hsum : ∑ i : Fin d,
          (Real.sinh R * (s1 * e1 i.succ + s2 * e2 i.succ)) *
          (Real.sinh R * (t1 * e1 i.succ + t2 * e2 i.succ)) =
          (s1 * t1 + s2 * t2) * Real.sinh R ^ 2 := by
        rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01
          (fun i _ hne => by
            have hn0 : i.val ≠ 0 := fun h => hne.1 (Fin.ext h)
            have hn1 : i.val ≠ 1 := fun h => hne.2 (Fin.ext h)
            simp [e1, e2, Fin.val_succ, show i.val + 1 ≠ 1 by omega, show i.val + 1 ≠ 2 by omega])
          (fun hm => (hm (Finset.mem_univ _)).elim) (fun hm => (hm (Finset.mem_univ _)).elim)]
        simp only [e1, e2, Fin.val_succ, ↓reduceIte, zero_add, one_ne_zero, mul_one, mul_zero,
          show (1 + 1 : ℕ) ≠ 1 by omega, show (0 + 1 : ℕ) ≠ 2 by omega,
          show (1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl, add_zero]; ring
      have hsum' : ∑ i : Fin d,
          (if i.val + 1 = 0 then Real.cosh R else Real.sinh R * (s1 * e1 i.succ + s2 * e2 i.succ)) *
          (if i.val + 1 = 0 then Real.cosh R else Real.sinh R * (t1 * e1 i.succ + t2 * e2 i.succ)) =
          (s1 * t1 + s2 * t2) * Real.sinh R ^ 2 := by simpa [Nat.succ_ne_zero] using hsum
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ]; rw [hsum']; ring
    have hcosh_mk : ∀ s1 s2 : ℝ, s1 ^ 2 + s2 ^ 2 = 1 → A56.IsHyperboloid (mkPt s1 s2) := fun s1 s2 hs =>
      ⟨by have h1 := hdot s1 s2 s1 s2; rw [show s1 * s1 + s2 * s2 = 1 by nlinarith [hs], one_mul] at h1; linarith [Real.cosh_sq_sub_sinh_sq R],
       by simp [mkPt, Real.cosh_pos]⟩
    refine ⟨mkPt 1 0, mkPt 0 1, mkPt (-1) 0, mkPt 0 (-1),
      hcosh_mk 1 0 (by norm_num), hcosh_mk 0 1 (by norm_num),
      hcosh_mk (-1) 0 (by norm_num), hcosh_mk 0 (-1) (by norm_num), ?_⟩
    have hd_diag : ∀ s1 s2 : ℝ, s1 ^ 2 + s2 ^ 2 = 1 →
        A56.hypDist (mkPt s1 s2) (mkPt (-s1) (-s2)) = 2 * R := fun s1 s2 hs => by
      rw [A56.hypDist, hdot, show Real.cosh R ^ 2 - (s1 * -s1 + s2 * -s2) * Real.sinh R ^ 2 =
        Real.cosh (2 * R) by rw [show 2 * R = R + R by ring, Real.cosh_add, show s1 * -s1 + s2 * -s2 = -1 by nlinarith [hs]]; ring]
      unfold A56.arcoshR
      rw [show Real.cosh (2 * R) ^ 2 - 1 = Real.sinh (2 * R) ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq (2 * R)],
          Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (by linarith)), Real.cosh_add_sinh, Real.log_exp]
    have hd_side : ∀ a b c e : ℝ, a * c + b * e = 0 →
        A56.hypDist (mkPt a b) (mkPt c e) ≤ Real.log (2 * Real.cosh R ^ 2) := fun a b c e h0 => by
      rw [A56.hypDist, hdot, h0, zero_mul, sub_zero]; unfold A56.arcoshR
      apply Real.log_le_log (by nlinarith [Real.cosh_pos R, Real.sqrt_nonneg ((Real.cosh R ^ 2) ^ 2 - 1)])
      have hsq : Real.sqrt ((Real.cosh R ^ 2) ^ 2 - 1) ≤ Real.cosh R ^ 2 := by
        calc Real.sqrt ((Real.cosh R ^ 2) ^ 2 - 1) ≤ Real.sqrt ((Real.cosh R ^ 2) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = Real.cosh R ^ 2 := Real.sqrt_sq (by positivity)
      linarith
    have hside_eq : max (A56.hypDist (mkPt 1 0) (mkPt 0 1) + A56.hypDist (mkPt (-1) 0) (mkPt 0 (-1)))
        (A56.hypDist (mkPt 1 0) (mkPt 0 (-1)) + A56.hypDist (mkPt (-1) 0) (mkPt 0 1)) ≤
        2 * Real.log (2 * Real.cosh R ^ 2) :=
      max_le (by linarith [hd_side 1 0 0 1 (by norm_num), hd_side (-1) 0 0 (-1) (by norm_num)])
             (by linarith [hd_side 1 0 0 (-1) (by norm_num), hd_side (-1) 0 0 1 (by norm_num)])
    have hcos_sq : 2 * Real.cosh R ^ 2 = Real.exp (2 * R) / 2 * (1 + Real.exp (-2 * R)) ^ 2 := by
      rw [Real.cosh_eq, show (Real.exp R + Real.exp (-R)) / 2 =
        Real.exp R / 2 * (1 + Real.exp (-2 * R)) by
        rw [mul_add, mul_one, show Real.exp R / 2 * Real.exp (-2 * R) = (Real.exp R * Real.exp (-2 * R)) / 2 by ring,
            show Real.exp R * Real.exp (-2 * R) = Real.exp (-R) by rw [← Real.exp_add]; congr 1; ring]; ring,
        mul_pow, div_pow, ← Real.exp_nat_mul]; push_cast; ring
    have hlt_exp : 2 * Real.cosh R ^ 2 * Real.exp δ < Real.exp (2 * R) := by
      rw [hcos_sq]
      have hmul : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (2 * R)]
    have hlog_lt := Real.log_lt_log (by positivity) hlt_exp
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog_lt
    have hd1 := hd_diag 1 0 (by norm_num)
    have hd2 := hd_diag 0 1 (by norm_num)
    simp only [neg_zero] at hd1 hd2
    rw [hd1, hd2]; linarith
  · -- (3) Sharp Rips thin-triangle constant δ_thin = log(1 + √2) on ℍ^d for ALL d : ℕ
    intro d u v w s hu hv hw hs0 hs1
    set p := hypGeodPt u v s
    have hhyp_comb : ∀ (a b : Fin (d + 1) → ℝ) (α : ℝ),
        A56.IsHyperboloid a → A56.IsHyperboloid b → 0 ≤ α → α ≤ 1 →
        A56.IsHyperboloid (hypGeodPt a b α) ∧
        0 < -A56.lorentzInner (fun i => (1 - α) * a i + α * b i) (fun i => (1 - α) * a i + α * b i) := by
      intro a b α ha hb hα0 hα1
      let c := fun i => (1 - α) * a i + α * b i
      have hrev : A56.lorentzInner a b ≤ -1 := (A56.hyperbolic_lorentz_poincare_and_gromov.1 a b a ha hb ha).1
      have hcc : -A56.lorentzInner c c =
          (1 - α) ^ 2 + α ^ 2 + 2 * (1 - α) * α * (-A56.lorentzInner a b) := by
        unfold A56.lorentzInner c
        have ha1 : -(a 0 * a 0) + ∑ i : Fin d, a i.succ * a i.succ = -1 := ha.1
        have hb1 : -(b 0 * b 0) + ∑ i : Fin d, b i.succ * b i.succ = -1 := hb.1
        have hexp : ∑ i : Fin d, ((1 - α) * a i.succ + α * b i.succ) *
            ((1 - α) * a i.succ + α * b i.succ) =
            (1 - α) ^ 2 * ∑ i : Fin d, a i.succ * a i.succ +
            α ^ 2 * ∑ i : Fin d, b i.succ * b i.succ +
            2 * (1 - α) * α * ∑ i : Fin d, a i.succ * b i.succ := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hexp]
        change -((1 - α) * a 0 + α * b 0) * ((1 - α) * a 0 + α * b 0) + _ = _; linear_combination (1 - α) ^ 2 * ha1 + α ^ 2 * hb1
      have hcc_pos : 0 < -A56.lorentzInner c c := by
        rw [hcc]
        have h2 : 0 < (1 - α) ^ 2 + α ^ 2 := by nlinarith
        have h3 : 0 ≤ 2 * (1 - α) * α * (-A56.lorentzInner a b) :=
          mul_nonneg (mul_nonneg (by linarith) hα0) (by linarith)
        linarith
      have hc0_pos : 0 < c 0 := by
        dsimp [c]; rcases eq_or_lt_of_le hα0 with rfl | hp
        · simp [ha.2]
        · linarith [mul_nonneg (sub_nonneg.mpr hα1) ha.2.le, mul_pos hp hb.2]
      refine ⟨⟨?_, div_pos hc0_pos (Real.sqrt_pos.mpr hcc_pos)⟩, hcc_pos⟩
      unfold hypGeodPt; change A56.lorentzInner (fun i => c i / Real.sqrt (-A56.lorentzInner c c)) _ = -1
      have hscale : A56.lorentzInner (fun i => c i / Real.sqrt (-A56.lorentzInner c c))
          (fun i => c i / Real.sqrt (-A56.lorentzInner c c)) =
          A56.lorentzInner c c / (Real.sqrt (-A56.lorentzInner c c)) ^ 2 := by
        unfold A56.lorentzInner
        set s0 := Real.sqrt (-(-(c 0 * c 0) + ∑ i : Fin d, c i.succ * c i.succ))
        have hd : ∀ x y : ℝ, x / s0 * (y / s0) = x * y / s0 ^ 2 := fun _ _ => by ring
        simp_rw [hd, ← Finset.sum_div]; ring
      rw [hscale, Real.sq_sqrt hcc_pos.le]; field_simp [hcc_pos.ne']
    have hp_hyp : A56.IsHyperboloid p := (hhyp_comb u v s hu hv hs0 hs1).1
    obtain ⟨L, hisom, hpres, hLlin, hLp⟩ := hboost_eq p hp_hyp
    have hLgeod : ∀ (a b : Fin (d + 1) → ℝ) (α : ℝ),
        A56.IsHyperboloid a → A56.IsHyperboloid b → 0 ≤ α → α ≤ 1 →
        L (hypGeodPt a b α) = hypGeodPt (L a) (L b) α := fun a b α _ _ _ _ => by
      have hL0 : L (fun _ => 0) = fun _ => 0 := by
        have h := hLlin (fun _ => 0) (fun _ => 0) 1
        ext i; have hi := congrFun h i; simp only [one_mul, add_zero] at hi; linarith
      have hscale : ∀ x : Fin (d + 1) → ℝ, ∀ k : ℝ, L (fun i => k * x i) = fun i => k * L x i :=
        fun x k => by simpa [hL0] using hLlin x (fun _ => 0) k
      let c := fun i => (1 - α) * a i + α * b i
      have hLc : L c = fun i => (1 - α) * L a i + α * L b i := by
        simpa [c, hscale b α] using hLlin a (fun i => α * b i) (1 - α)
      unfold hypGeodPt
      rw [show (fun i => c i / Real.sqrt (-A56.lorentzInner c c)) =
          fun i => (Real.sqrt (-A56.lorentzInner c c))⁻¹ * c i by ext i; ring,
          hscale, hLc]
      ext i; dsimp only [c]; rw [show -A56.lorentzInner (fun j => (1 - α) * L a j + α * L b j)
        (fun j => (1 - α) * L a j + α * L b j) = -A56.lorentzInner c c from by
          rw [← hLc, hisom]]; exact rfl
      ext i; ring
    let u' := L u; let v' := L v; let w' := L w
    have hu' := hpres u hu; have hv' := hpres v hv; have hw' := hpres w hw
    have hspat_zero : ∀ i : Fin d, (1 - s) * u' i.succ + s * v' i.succ = 0 := fun i => by
      have heq := congrFun (hLp.symm.trans (hLgeod u v s hu hv hs0 hs1)) i.succ
      simp only [Fin.cons_succ, hypGeodPt] at heq
      exact (div_eq_zero_iff.mp heq.symm).resolve_right (Real.sqrt_pos.mpr (hhyp_comb u' v' s hu' hv' hs0 hs1).2).ne'
    set su := ∑ i : Fin d, u' i.succ * w' i.succ
    set sv := ∑ i : Fin d, v' i.succ * w' i.succ
    have hsu_sv : (1 - s) * su + s * sv = 0 := by
      dsimp [su, sv]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by linear_combination w' i.succ * hspat_zero i
    have hkey : ∀ (a : Fin (d + 1) → ℝ), A56.IsHyperboloid a →
        (∑ i : Fin d, a i.succ * w' i.succ) ≤ 0 →
        let t := a 0 / (a 0 + w' 0)
        0 ≤ t ∧ t ≤ 1 ∧ hypGeodPt a w' t 0 ≤ Real.sqrt 2 := fun a ha hdot_le => by
      set t := a 0 / (a 0 + w' 0)
      have ha0 : 0 < a 0 := ha.2; have hw0 : 0 < w' 0 := hw'.2
      have ht0 : 0 ≤ t := div_nonneg ha0.le (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨ht0, ht1, ?_⟩
      let c := fun i => (1 - t) * a i + t * w' i
      have hcc_pos : 0 < -A56.lorentzInner c c := (hhyp_comb a w' t ha hw' ht0 ht1).2
      have h1mt : 1 - t = w' 0 / (a 0 + w' 0) := by dsimp [t]; field_simp [show a 0 + w' 0 ≠ 0 by linarith]; ring
      have hc0 : c 0 = 2 * a 0 * w' 0 / (a 0 + w' 0) := by
        dsimp [c]; rw [h1mt]; dsimp [t]; field_simp [show a 0 + w' 0 ≠ 0 by linarith]; ring
      have hcc : -A56.lorentzInner c c =
          ((w' 0) ^ 2 + (a 0) ^ 2 + 2 * a 0 * w' 0 * (a 0 * w' 0 - ∑ i : Fin d, a i.succ * w' i.succ)) /
            (a 0 + w' 0) ^ 2 := by
        unfold A56.lorentzInner c
        have ha1 : -(a 0 * a 0) + ∑ i : Fin d, a i.succ * a i.succ = -1 := ha.1
        have hw1 : -(w' 0 * w' 0) + ∑ i : Fin d, w' i.succ * w' i.succ = -1 := hw'.1
        have hexp : ∑ i : Fin d, ((1 - t) * a i.succ + t * w' i.succ) *
            ((1 - t) * a i.succ + t * w' i.succ) =
            (1 - t) ^ 2 * ∑ i : Fin d, a i.succ * a i.succ +
            t ^ 2 * ∑ i : Fin d, w' i.succ * w' i.succ +
            2 * (1 - t) * t * ∑ i : Fin d, a i.succ * w' i.succ := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, h1mt]; dsimp [t]; field_simp [show a 0 + w' 0 ≠ 0 by linarith]
        linear_combination (w' 0) ^ 2 * ha1 + (a 0) ^ 2 * hw1
      have hsq_le : (c 0 / Real.sqrt (-A56.lorentzInner c c)) ^ 2 ≤ 2 := by
        rw [div_pow, Real.sq_sqrt hcc_pos.le, div_le_iff₀ hcc_pos, hc0, hcc, div_pow, mul_div_assoc',
            div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (a 0 + w' 0) ^ 2)]
        nlinarith [hdot_le, show 0 < a 0 * w' 0 by positivity]
      calc hypGeodPt a w' t 0 = c 0 / Real.sqrt (-A56.lorentzInner c c) := rfl
        _ = Real.sqrt ((c 0 / Real.sqrt (-A56.lorentzInner c c)) ^ 2) :=
            (Real.sqrt_sq (div_nonneg (by rw [hc0]; positivity) (Real.sqrt_nonneg _))).symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq_le
    have hlog_eq : A56.arcoshR (Real.sqrt 2) = Real.log (1 + Real.sqrt 2) := by
      unfold A56.arcoshR
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, add_comm]
    have hdist_e0 : ∀ q : Fin (d + 1) → ℝ, A56.IsHyperboloid q → q 0 ≤ Real.sqrt 2 →
        A56.hypDist (Fin.cons 1 (fun _ => 0)) q ≤ Real.log (1 + Real.sqrt 2) := fun q hq hq0 => by
      rw [A56.hypDist, show -A56.lorentzInner (Fin.cons 1 (fun _ => 0)) q = q 0 by simp [A56.lorentzInner], ← hlog_eq]
      have hge1 : 1 ≤ q 0 := by
        have := (A56.hyperbolic_lorentz_poincare_and_gromov.1 (Fin.cons 1 (fun _ => 0)) q q
          ⟨by simp [A56.lorentzInner], by simp⟩ hq hq).1
        simp only [A56.lorentzInner, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul] at this; linarith
      unfold A56.arcoshR
      apply Real.log_le_log (by linarith [Real.sqrt_nonneg (q 0 ^ 2 - 1)])
      have : q 0 ^ 2 - 1 ≤ Real.sqrt 2 ^ 2 - 1 := by
        have hq2 := mul_le_mul hq0 hq0 (by linarith) (Real.sqrt_nonneg 2); nlinarith
      linarith [Real.sqrt_le_sqrt this]
    by_cases hsu : su ≤ 0
    · obtain ⟨ht0, ht1, hle⟩ := hkey u' hu' hsu
      refine ⟨u' 0 / (u' 0 + w' 0), ht0, ht1, Or.inl ?_⟩
      rw [← show A56.hypDist (L p) (L (hypGeodPt u w (u' 0 / (u' 0 + w' 0)))) =
          A56.hypDist p (hypGeodPt u w (u' 0 / (u' 0 + w' 0))) by simp [A56.hypDist, hisom],
          hLp, hLgeod u w _ hu hw ht0 ht1]
      exact hdist_e0 _ (hhyp_comb u' w' _ hu' hw' ht0 ht1).1 hle
    · have hsv : sv ≤ 0 := by
        by_contra hgt; push_neg at hgt; push_neg at hsu
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · linarith
        · nlinarith [hsu_sv]
      obtain ⟨ht0, ht1, hle⟩ := hkey v' hv' hsv
      refine ⟨v' 0 / (v' 0 + w' 0), ht0, ht1, Or.inr ?_⟩
      rw [← show A56.hypDist (L p) (L (hypGeodPt v w (v' 0 / (v' 0 + w' 0)))) =
          A56.hypDist p (hypGeodPt v w (v' 0 / (v' 0 + w' 0))) by simp [A56.hypDist, hisom],
          hLp, hLgeod v w _ hv hw ht0 ht1]
      exact hdist_e0 _ (hhyp_comb v' w' _ hv' hw' ht0 ht1).1 hle
  · -- (4) Ideal-triangle sharpness of δ_thin = log(1 + √2) for ALL d ≥ 2
    intro d hd δ hδ
    set Δ := Real.log (1 + Real.sqrt 2)
    have hΔ_pos : 0 < Δ := Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
    have hlim_pos : 0 < 2 - Real.cosh (max δ 0) ^ 2 := by
      have h1 : Real.cosh (max δ 0) < Real.cosh Δ := by
        rcases le_total δ 0 with h | h
        · rw [max_eq_right h, Real.cosh_zero]; exact Real.one_lt_cosh.mpr hΔ_pos.ne'
        · rw [max_eq_left h]
          exact Real.cosh_lt_cosh.mpr (by rw [abs_of_nonneg h, abs_of_pos hΔ_pos]; exact hδ)
      have hcΔ : Real.cosh Δ = Real.sqrt 2 := by
        rw [Real.cosh_eq, show Real.exp Δ = 1 + Real.sqrt 2 from Real.exp_log (by positivity),
            Real.exp_neg, show Real.exp Δ = 1 + Real.sqrt 2 from Real.exp_log (by positivity)]
        field_simp [show 1 + Real.sqrt 2 ≠ 0 by positivity]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hcΔ] at h1
      nlinarith [(Real.cosh_pos (max δ 0)).le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    set M := Real.cosh (max δ 0) ^ 2
    set R := Real.log (2 * (Real.sqrt (1 / (2 - M)) + 1))
    have hR_sq : 1 / (2 - M) < Real.cosh R ^ 2 := by
      have harg : 0 < 2 * (Real.sqrt (1 / (2 - M)) + 1) := by positivity
      have hexp : Real.exp R = 2 * (Real.sqrt (1 / (2 - M)) + 1) := Real.exp_log harg
      have hcosh_gt : Real.sqrt (1 / (2 - M)) < Real.cosh R := by
        rw [Real.cosh_eq, hexp]; linarith [Real.exp_pos (-R)]
      calc 1 / (2 - M) = Real.sqrt (1 / (2 - M)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < Real.cosh R ^ 2 := pow_lt_pow_left₀ hcosh_gt (Real.sqrt_nonneg _) (by norm_num)
    let e1 : Fin (d + 1) → ℝ := fun i => if i.val = 1 then 1 else 0
    let e2 : Fin (d + 1) → ℝ := fun i => if i.val = 2 then 1 else 0
    let mkPt (s1 s2 : ℝ) : Fin (d + 1) → ℝ := fun i =>
      if i.val = 0 then Real.cosh R else Real.sinh R * (s1 * e1 i + s2 * e2 i)
    have hdot : ∀ s1 s2 t1 t2 : ℝ,
        A56.lorentzInner (mkPt s1 s2) (mkPt t1 t2) =
          -(Real.cosh R ^ 2) + (s1 * t1 + s2 * t2) * Real.sinh R ^ 2 := fun s1 s2 t1 t2 => by
      unfold A56.lorentzInner mkPt
      have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      have hsum : ∑ i : Fin d, (Real.sinh R * (s1 * e1 i.succ + s2 * e2 i.succ)) *
          (Real.sinh R * (t1 * e1 i.succ + t2 * e2 i.succ)) = (s1 * t1 + s2 * t2) * Real.sinh R ^ 2 := by
        rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ h01
          (fun i _ hne => by
            have hn0 : i.val ≠ 0 := fun h => hne.1 (Fin.ext h)
            have hn1 : i.val ≠ 1 := fun h => hne.2 (Fin.ext h)
            simp [e1, e2, Fin.val_succ, show i.val + 1 ≠ 1 by omega, show i.val + 1 ≠ 2 by omega])
          (fun hm => (hm (Finset.mem_univ _)).elim) (fun hm => (hm (Finset.mem_univ _)).elim)]
        simp only [e1, e2, Fin.val_succ, ↓reduceIte, zero_add, one_ne_zero, mul_one, mul_zero,
          show (1 + 1 : ℕ) ≠ 1 by omega, show (0 + 1 : ℕ) ≠ 2 by omega,
          show (1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl, add_zero]; ring
      have hsum' : ∑ i : Fin d,
          (if i.val + 1 = 0 then Real.cosh R else Real.sinh R * (s1 * e1 i.succ + s2 * e2 i.succ)) *
          (if i.val + 1 = 0 then Real.cosh R else Real.sinh R * (t1 * e1 i.succ + t2 * e2 i.succ)) =
          (s1 * t1 + s2 * t2) * Real.sinh R ^ 2 := by simpa [Nat.succ_ne_zero] using hsum
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ]; rw [hsum']; ring
    have hcosh_mk : ∀ s1 s2 : ℝ, s1 ^ 2 + s2 ^ 2 = 1 → A56.IsHyperboloid (mkPt s1 s2) := fun s1 s2 hs =>
      ⟨by have h1 := hdot s1 s2 s1 s2; rw [show s1 * s1 + s2 * s2 = 1 by nlinarith [hs], one_mul] at h1; linarith [Real.cosh_sq_sub_sinh_sq R],
       by simp [mkPt, Real.cosh_pos]⟩
    have hmid : hypGeodPt (mkPt 1 0) (mkPt (-1) 0) (1 / 2) = Fin.cons 1 (fun _ => 0) := by
      have hc : (fun i => (1 - (1 / 2 : ℝ)) * mkPt 1 0 i + (1 / 2 : ℝ) * mkPt (-1) 0 i) =
          fun i => if i.val = 0 then Real.cosh R else 0 := by
        ext i; dsimp [mkPt]; by_cases h0 : i.val = 0 <;> simp [h0] <;> ring
      have hcc : -A56.lorentzInner (fun i => if i.val = 0 then Real.cosh R else 0)
          (fun i => if i.val = 0 then Real.cosh R else 0) = Real.cosh R ^ 2 := by
        unfold A56.lorentzInner; simp [Nat.succ_ne_zero, sq]
      ext i; unfold hypGeodPt; rw [hc, hcc, Real.sqrt_sq (Real.cosh_pos R).le]
      refine Fin.cases (by simp [div_self (Real.cosh_pos R).ne']) (fun j => by simp [Nat.succ_ne_zero]) i
    have hcheck : ∀ s1 : ℝ, s1 ^ 2 = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        δ < A56.hypDist (Fin.cons 1 (fun _ => 0)) (hypGeodPt (mkPt s1 0) (mkPt 0 1) t) :=
      fun s1 hs1 t ht0 ht1 => by
        let c := fun i => (1 - t) * mkPt s1 0 i + t * mkPt 0 1 i
        have hc0 : c 0 = Real.cosh R := by dsimp [c, mkPt]; ring
        have hcc : -A56.lorentzInner c c = (1 - t) ^ 2 + t ^ 2 + 2 * (1 - t) * t * Real.cosh R ^ 2 := by
          unfold A56.lorentzInner c
          have h1 := (hcosh_mk s1 0 (by linarith)).1
          have h2 := (hcosh_mk 0 1 (by norm_num)).1
          have h0 := hdot s1 0 0 1; norm_num at h0
          unfold A56.lorentzInner at h1 h2 h0
          have hexp : ∑ i : Fin d, ((1 - t) * mkPt s1 0 i.succ + t * mkPt 0 1 i.succ) *
              ((1 - t) * mkPt s1 0 i.succ + t * mkPt 0 1 i.succ) =
              (1 - t) ^ 2 * ∑ i : Fin d, mkPt s1 0 i.succ * mkPt s1 0 i.succ +
              t ^ 2 * ∑ i : Fin d, mkPt 0 1 i.succ * mkPt 0 1 i.succ +
              2 * (1 - t) * t * ∑ i : Fin d, mkPt s1 0 i.succ * mkPt 0 1 i.succ := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          change -((1 - t) * mkPt s1 0 0 + t * mkPt 0 1 0) * ((1 - t) * mkPt s1 0 0 + t * mkPt 0 1 0) + _ = _
          linear_combination (1 - t) ^ 2 * h1 + t ^ 2 * h2 + 2 * (1 - t) * t * h0
        have hcc_pos : 0 < -A56.lorentzInner c c := by
          rw [hcc]
          have hsq : 0 < (1 - t) ^ 2 + t ^ 2 := by
            by_cases ht : t = 0
            · subst ht; norm_num
            · linarith [sq_nonneg (1 - t), sq_pos_of_ne_zero ht]
          linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * (1 - t)) ht0) (sq_nonneg (Real.cosh R))]
        have hcc_le : -A56.lorentzInner c c ≤ 1 + Real.cosh R ^ 2 / 2 := by
          rw [hcc]
          have h1 : (1 - t) ^ 2 + t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
          have h2 : 2 * (1 - t) * t ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * t - 1)]
          have h3 : 2 * (1 - t) * t * Real.cosh R ^ 2 ≤ (1 / 2) * Real.cosh R ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          linarith
        have hq0_gt : Real.cosh (max δ 0) < hypGeodPt (mkPt s1 0) (mkPt 0 1) t 0 := by
          have hsq : M < (c 0 / Real.sqrt (-A56.lorentzInner c c)) ^ 2 := by
            rw [hc0, div_pow, Real.sq_sqrt hcc_pos.le, lt_div_iff₀ hcc_pos]
            nlinarith [hR_sq, hlim_pos, hcc_le, show 0 ≤ M by positivity]
          calc Real.cosh (max δ 0) = Real.sqrt M := (Real.sqrt_sq (Real.cosh_pos _).le).symm
            _ < Real.sqrt ((c 0 / Real.sqrt (-A56.lorentzInner c c)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
            _ = c 0 / Real.sqrt (-A56.lorentzInner c c) := Real.sqrt_sq (by rw [hc0]; positivity)
        rw [A56.hypDist, show -A56.lorentzInner (Fin.cons 1 (fun _ => 0)) _ =
          hypGeodPt (mkPt s1 0) (mkPt 0 1) t 0 by simp [A56.lorentzInner]]
        set q0 := hypGeodPt (mkPt s1 0) (mkPt 0 1) t 0
        have hge1 : 1 ≤ q0 := (Real.one_le_cosh _).trans hq0_gt.le
        have hcosh_lt : Real.cosh (max δ 0) < Real.cosh (A56.arcoshR q0) := by
          have hinv : (q0 + Real.sqrt (q0 ^ 2 - 1))⁻¹ = q0 - Real.sqrt (q0 ^ 2 - 1) :=
            inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (show 0 ≤ q0 ^ 2 - 1 by nlinarith)])
          have hc_eq : Real.cosh (A56.arcoshR q0) = q0 := by
            rw [Real.cosh_eq, A56.arcoshR, Real.exp_log (by linarith [Real.sqrt_nonneg (q0 ^ 2 - 1)]),
                Real.exp_neg, Real.exp_log (by linarith [Real.sqrt_nonneg (q0 ^ 2 - 1)]), hinv]; ring
          rwa [hc_eq]
        have hlt_max : max δ 0 < A56.arcoshR q0 := by
          by_contra hle; push_neg at hle
          have hnn : 0 ≤ A56.arcoshR q0 := Real.log_nonneg (by linarith [Real.sqrt_nonneg (q0 ^ 2 - 1)])
          linarith [Real.strictMonoOn_cosh.monotoneOn hnn (le_max_right δ 0) hle]
        exact (le_max_left δ 0).trans_lt hlt_max
    exact ⟨mkPt 1 0, mkPt (-1) 0, mkPt 0 1,
      hcosh_mk 1 0 (by norm_num), hcosh_mk (-1) 0 (by norm_num), hcosh_mk 0 1 (by norm_num),
      fun t ht0 ht1 => by rw [hmid]; exact ⟨hcheck 1 (by norm_num) t ht0 ht1, hcheck (-1) (by norm_num) t ht0 ht1⟩⟩
  · -- (5) Full surjectivity S³ → SO(3)!
    intro R hRtR hdet
    have hsum : (1 + R.trace) + (1 + (A56.quatToMat (0, 1, 0, 0) * R).trace) +
        (1 + (A56.quatToMat (0, 0, 1, 0) * R).trace) +
        (1 + (A56.quatToMat (0, 0, 0, 1) * R).trace) = 4 := by
      simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, A56.quatToMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_fin_one, Fin.isValue]; ring
    have hred : ∀ (p : A56.Quat4), A56.qNormSq p = 1 →
        A56.quatToMat p * A56.quatToMat p = 1 →
        0 < 1 + (A56.quatToMat p * R).trace →
        ∃ q : A56.Quat4, A56.qNormSq q = 1 ∧ A56.quatToMat q = R := fun p hp hpp htr => by
      obtain ⟨hpt, hpd, _⟩ := A56.converse_cayley_rodrigues_and_quaternion_so3.2.2.2.2.1 p hp
      have hSO : (A56.quatToMat p * R)ᵀ * (A56.quatToMat p * R) = 1 ∧
          (A56.quatToMat p * R).det = 1 :=
        ⟨by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A56.quatToMat p)ᵀ,
              hpt, Matrix.one_mul, hRtR],
         by rw [Matrix.det_mul, hpd, hdet, one_mul]⟩
      obtain ⟨q', hq'n, hq'm⟩ := quat_surj_of_trace_gt _ hSO.1 hSO.2 htr
      have hhom := A56.converse_cayley_rodrigues_and_quaternion_so3.2.2.2.1 p q'
      refine ⟨A56.qMul p q', by rw [hhom.1, hp, hq'n, one_mul], ?_⟩
      rw [hhom.2, hq'm, ← Matrix.mul_assoc, hpp, Matrix.one_mul]
    by_cases h0 : 0 < 1 + R.trace
    · exact quat_surj_of_trace_gt R hRtR hdet h0
    · by_cases h1 : 0 < 1 + (A56.quatToMat (0, 1, 0, 0) * R).trace
      · exact hred (0, 1, 0, 0) (by norm_num [A56.qNormSq])
          (by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
                norm_num [A56.quatToMat]) h1
      · by_cases h2 : 0 < 1 + (A56.quatToMat (0, 0, 1, 0) * R).trace
        · exact hred (0, 0, 1, 0) (by norm_num [A56.qNormSq])
            (by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
                  norm_num [A56.quatToMat]) h2
        · exact hred (0, 0, 0, 1) (by norm_num [A56.qNormSq])
            (by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
                  norm_num [A56.quatToMat]) (by linarith)

end HyperbolicSO3

/-! ### Section 3: Batson–Spielman–Srivastava (2012) Twice-Ramanujan Spectral Sparsifier
    (`A58 × A47 × O55`) -/

section BSS

private def qf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  x ⬝ᵥ M.mulVec x

private def IsSPD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M.IsHermitian ∧ ∀ x : Fin d → ℝ, x ≠ 0 → 0 < qf M x

private lemma spd_inv_props {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSPD M) :
    IsUnit M ∧ (∀ i : Fin d, 0 < hM.1.eigenvalues i) ∧
    IsSPD M⁻¹ ∧
    M⁻¹.trace = ∑ i : Fin d, (hM.1.eigenvalues i)⁻¹ ∧
    (M⁻¹ * M⁻¹).trace = ∑ i : Fin d, (hM.1.eigenvalues i)⁻¹ ^ 2 ∧
    (∀ x v : Fin d → ℝ, (x ⬝ᵥ v) ^ 2 ≤ qf M x * qf M⁻¹ v) := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hM.1.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hUUt : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hM.1.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hspec : M = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
    simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hM.1.spectral_theorem
  have heig : ∀ i : Fin d, 0 < hM.1.eigenvalues i := fun i => by
    let e := U.mulVec (Pi.single i 1)
    have hUte : Uᵀ.mulVec e = Pi.single i 1 := by change Uᵀ.mulVec (U.mulVec (Pi.single i 1)) = Pi.single i 1; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    have he_ne : e ≠ 0 := fun h0 => by
      have := congrFun hUte.symm i; rw [h0] at this; simp at this
    have hq : qf M e = hM.1.eigenvalues i := by
      unfold qf; nth_rw 1 [hspec]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUte,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUte]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith [hM.2 e he_ne]
  have hDinv_mul : Matrix.diagonal hM.1.eigenvalues * Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (heig i).ne'
  have hdet_pos : 0 < M.det := by
    rw [hspec]
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (U.det * _), ← mul_assoc, ← Matrix.det_mul,
      hUtU, Matrix.det_one, one_mul, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => heig i
  have hU_M : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hMinv_eq : M⁻¹ = U * Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc M * (U * Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal hM.1.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹)) * Uᵀ := by
          nth_rw 1 [hspec]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by rw [hUtU, Matrix.mul_one, hDinv_mul]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hMinv_sym : M⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hMinv_eq]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hMinv_pd : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < qf M⁻¹ x := fun x hx => by
    let y := Uᵀ.mulVec x
    have hy_ne : y ≠ 0 := fun h0 => hx (by
      have := congrArg U.mulVec h0; simpa [y, Matrix.mulVec_mulVec, hUUt] using this)
    have hq : qf M⁻¹ x = ∑ i : Fin d, (hM.1.eigenvalues i)⁻¹ * y i ^ 2 := by
      unfold qf; rw [hMinv_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [y, dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq]; obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (inv_nonneg.mpr (heig i).le) (sq_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (inv_pos.mpr (heig i0)) (sq_pos_of_ne_zero hi0)⟩
  have htr1 : M⁻¹.trace = ∑ i : Fin d, (hM.1.eigenvalues i)⁻¹ := by
    rw [hMinv_eq, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have htr2 : (M⁻¹ * M⁻¹).trace = ∑ i : Fin d, (hM.1.eigenvalues i)⁻¹ ^ 2 := by
    rw [hMinv_eq, show (U * Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹) * Uᵀ) *
        (U * Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹) * Uᵀ) =
        U * (Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹) * (Uᵀ * U) *
          Matrix.diagonal (fun i => (hM.1.eigenvalues i)⁻¹)) * Uᵀ by simp only [Matrix.mul_assoc],
      hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_mul_cycle, hUtU,
      Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hcs : ∀ x v : Fin d → ℝ, (x ⬝ᵥ v) ^ 2 ≤ qf M x * qf M⁻¹ v := fun x v => by
    let y := Uᵀ.mulVec x; let z := Uᵀ.mulVec v
    have hxy : x ⬝ᵥ v = y ⬝ᵥ z := by
      change x ⬝ᵥ v = (Uᵀ.mulVec x) ⬝ᵥ (Uᵀ.mulVec v)
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec, dotProduct_comm]
    have hqx : qf M x = ∑ i : Fin d, hM.1.eigenvalues i * y i ^ 2 := by
      unfold qf; nth_rw 1 [hspec]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [y, dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
    have hqv : qf M⁻¹ v = ∑ i : Fin d, (hM.1.eigenvalues i)⁻¹ * z i ^ 2 := by
      unfold qf; rw [hMinv_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [z, dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hxy, hqx, hqv, show y ⬝ᵥ z = ∑ i : Fin d, (Real.sqrt (hM.1.eigenvalues i) * y i) *
        ((Real.sqrt (hM.1.eigenvalues i))⁻¹ * z i) from Finset.sum_congr rfl fun i _ => by
          field_simp [(Real.sqrt_pos.mpr (heig i)).ne']]
    calc (∑ i : Fin d, (Real.sqrt (hM.1.eigenvalues i) * y i) *
            ((Real.sqrt (hM.1.eigenvalues i))⁻¹ * z i)) ^ 2
        ≤ (∑ i : Fin d, (Real.sqrt (hM.1.eigenvalues i) * y i) ^ 2) *
          (∑ i : Fin d, ((Real.sqrt (hM.1.eigenvalues i))⁻¹ * z i) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : Fin d, hM.1.eigenvalues i * y i ^ 2) *
          (∑ i : Fin d, (hM.1.eigenvalues i)⁻¹ * z i ^ 2) := by
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
          · rw [mul_pow, Real.sq_sqrt (heig i).le]
          · rw [mul_pow, inv_pow, Real.sq_sqrt (heig i).le]
  exact ⟨hU_M, heig, ⟨hMinv_sym, hMinv_pd⟩, htr1, htr2, hcs⟩

private lemma trace_inv_shift {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSPD M)
    {δ : ℝ} (hδ : ∀ i : Fin d, 0 < hM.1.eigenvalues i + δ) :
    IsSPD (M + δ • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (M + δ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.trace =
      ∑ i : Fin d, (hM.1.eigenvalues i + δ)⁻¹ ∧
    ((M + δ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
      (M + δ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).trace =
      ∑ i : Fin d, (hM.1.eigenvalues i + δ)⁻¹ ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hM.1.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hUUt : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hM.1.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hspec : M = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
    simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hM.1.spectral_theorem
  have hspec' : M + δ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      U * Matrix.diagonal (fun i => hM.1.eigenvalues i + δ) * Uᵀ := by
    have h1 : δ • (1 : Matrix (Fin d) (Fin d) ℝ) = U * Matrix.diagonal (fun _ => δ) * Uᵀ := by
      rw [show Matrix.diagonal (fun _ : Fin d => δ) = δ • (1 : Matrix (Fin d) (Fin d) ℝ) by
        ext i j; by_cases h : i = j <;> simp [h]]
      simp [Matrix.mul_smul, Matrix.smul_mul, hUUt]
    nth_rw 1 [hspec]; rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hsym : (M + δ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hspec']
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hpd : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < qf (M + δ • 1) x := fun x hx => by
    let y := Uᵀ.mulVec x
    have hy_ne : y ≠ 0 := fun h0 => hx (by
      have := congrArg U.mulVec h0; simpa [y, Matrix.mulVec_mulVec, hUUt] using this)
    have hq : qf (M + δ • 1) x = ∑ i : Fin d, (hM.1.eigenvalues i + δ) * y i ^ 2 := by
      unfold qf; rw [hspec', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [y, dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq]; obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hδ i).le (sq_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (hδ i0) (sq_pos_of_ne_zero hi0)⟩
  have hinv_eq : (M + δ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      U * Matrix.diagonal (fun i => (hM.1.eigenvalues i + δ)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (M + δ • 1) * (U * Matrix.diagonal (fun i => (hM.1.eigenvalues i + δ)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i => hM.1.eigenvalues i + δ) * (Uᵀ * U) *
            Matrix.diagonal (fun i => (hM.1.eigenvalues i + δ)⁻¹)) * Uᵀ := by
          rw [hspec']; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hδ i).ne'
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have htr1 : (M + δ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.trace =
      ∑ i : Fin d, (hM.1.eigenvalues i + δ)⁻¹ := by
    rw [hinv_eq, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have htr2 : ((M + δ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
      (M + δ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).trace =
      ∑ i : Fin d, (hM.1.eigenvalues i + δ)⁻¹ ^ 2 := by
    rw [hinv_eq, show (U * Matrix.diagonal (fun i => (hM.1.eigenvalues i + δ)⁻¹) * Uᵀ) *
        (U * Matrix.diagonal (fun i => (hM.1.eigenvalues i + δ)⁻¹) * Uᵀ) =
        U * (Matrix.diagonal (fun i => (hM.1.eigenvalues i + δ)⁻¹) * (Uᵀ * U) *
          Matrix.diagonal (fun i => (hM.1.eigenvalues i + δ)⁻¹)) * Uᵀ by simp only [Matrix.mul_assoc],
      hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_mul_cycle, hUtU,
      Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  exact ⟨⟨hsym, hpd⟩, htr1, htr2⟩

private lemma bss_barrier_step {d m : ℕ} (hd : 1 ≤ d)
    (v : Fin m → Fin d → ℝ)
    (hiso : ∑ i : Fin m, Matrix.vecMulVec (v i) (v i) = 1)
    {δU δL εU εL u ℓ : ℝ}
    (hδU : 0 < δU) (hδL : 0 < δL) (hεU : 0 < εU) (hεL : 0 < εL)
    (hδLεL : δL * εL < 1) (hgap : εU + εL ≤ 1 / δL - 1 / δU)
    (A : Matrix (Fin d) (Fin d) ℝ) (s : Fin m → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i)
    (hA_eq : A = ∑ i : Fin m, s i • Matrix.vecMulVec (v i) (v i))
    (hAu : IsSPD (u • 1 - A)) (hAℓ : IsSPD (A - ℓ • 1))
    (hΦu : (u • 1 - A)⁻¹.trace ≤ εU) (hΦℓ : (A - ℓ • 1)⁻¹.trace ≤ εL) :
    ∃ (i : Fin m) (t : ℝ), 0 < t ∧
      let A' := A + t • Matrix.vecMulVec (v i) (v i)
      let s' := Function.update s i (s i + t)
      (∀ j, 0 ≤ s' j) ∧
      A' = ∑ j : Fin m, s' j • Matrix.vecMulVec (v j) (v j) ∧
      IsSPD ((u + δU) • 1 - A') ∧ IsSPD (A' - (ℓ + δL) • 1) ∧
      ((u + δU) • 1 - A')⁻¹.trace ≤ (u • 1 - A)⁻¹.trace ∧
      (A' - (ℓ + δL) • 1)⁻¹.trace ≤ (A - ℓ • 1)⁻¹.trace := by
  classical
  obtain ⟨_, hlam_pos, _, htrU0, _, _⟩ := spd_inv_props hAu
  obtain ⟨_, hμ_pos, _, htrL0, _, _⟩ := spd_inv_props hAℓ
  have hMu_eq : (u + δU) • (1 : Matrix (Fin d) (Fin d) ℝ) - A = (u • 1 - A) + δU • 1 := by
    rw [add_smul]; abel
  obtain ⟨hMu_spd, htrMu1, htrMu2⟩ := trace_inv_shift hAu (fun j => add_pos (hlam_pos j) hδU)
  rw [← hMu_eq] at hMu_spd htrMu1 htrMu2
  have hμ_gt : ∀ j : Fin d, δL < hAℓ.1.eigenvalues j := fun j => by
    have hinv_le : (hAℓ.1.eigenvalues j)⁻¹ ≤ εL :=
      (Finset.single_le_sum (fun r _ => inv_nonneg.mpr (hμ_pos r).le) (Finset.mem_univ j)).trans
        (htrL0.symm.le.trans hΦℓ)
    have h1 : 1 ≤ hAℓ.1.eigenvalues j * εL := by
      calc (1 : ℝ) = hAℓ.1.eigenvalues j * (hAℓ.1.eigenvalues j)⁻¹ := (mul_inv_cancel₀ (hμ_pos j).ne').symm
        _ ≤ hAℓ.1.eigenvalues j * εL := mul_le_mul_of_nonneg_left hinv_le (hμ_pos j).le
    nlinarith
  have hMℓ_eq : A - (ℓ + δL) • (1 : Matrix (Fin d) (Fin d) ℝ) = (A - ℓ • 1) + (-δL) • 1 := by
    rw [add_smul, neg_smul]; abel
  obtain ⟨hMℓ_spd, htrMℓ1, htrMℓ2⟩ := trace_inv_shift hAℓ (fun j => by change 0 < hAℓ.1.eigenvalues j + -δL; linarith [hμ_gt j])
  rw [← hMℓ_eq] at hMℓ_spd htrMℓ1 htrMℓ2
  set Mu := (u + δU) • (1 : Matrix (Fin d) (Fin d) ℝ) - A
  set Mℓ := A - (ℓ + δL) • (1 : Matrix (Fin d) (Fin d) ℝ)
  set ΔU := (u • 1 - A)⁻¹.trace - Mu⁻¹.trace
  set ΔL := Mℓ⁻¹.trace - (A - ℓ • 1)⁻¹.trace
  have hΔU_pos : 0 < ΔU := by
    dsimp [ΔU]; rw [htrU0, htrMu1, ← Finset.sum_sub_distrib]
    exact Finset.sum_pos (fun j _ => by
      linarith [inv_strictAnti₀ (hlam_pos j) (show hAu.1.eigenvalues j < hAu.1.eigenvalues j + δU by linarith)])
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hΔL_pos : 0 < ΔL := by
    dsimp [ΔL]; rw [htrMℓ1, htrL0, ← Finset.sum_sub_distrib]
    exact Finset.sum_pos (fun j _ => by
      linarith [inv_strictAnti₀ (show 0 < hAℓ.1.eigenvalues j + -δL by linarith [hμ_gt j])
        (show hAℓ.1.eigenvalues j + -δL < hAℓ.1.eigenvalues j by linarith)])
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Umat : Matrix (Fin d) (Fin d) ℝ := (1 / ΔU) • (Mu⁻¹ * Mu⁻¹) + Mu⁻¹
  let Lmat : Matrix (Fin d) (Fin d) ℝ := (1 / ΔL) • (Mℓ⁻¹ * Mℓ⁻¹) - Mℓ⁻¹
  have htrU_le : Umat.trace ≤ 1 / δU + εU := by
    have h1 : (Mu⁻¹ * Mu⁻¹).trace / ΔU ≤ 1 / δU := by
      rw [div_le_div_iff₀ hΔU_pos hδU, one_mul, htrMu2]
      dsimp [ΔU]; rw [htrU0, htrMu1, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hp1 := hlam_pos j; have hp2 : 0 < hAu.1.eigenvalues j + δU := by linarith
      field_simp [hp1.ne', hp2.ne']; nlinarith
    dsimp [Umat]
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        show 1 / ΔU * (Mu⁻¹ * Mu⁻¹).trace = (Mu⁻¹ * Mu⁻¹).trace / ΔU by ring]
    linarith
  have htrL_ge : 1 / δL - εL ≤ Lmat.trace := by
    have hcs_ineq : (1 / δL - εL) * ΔL ≤ (Mℓ⁻¹ * Mℓ⁻¹).trace - ΔL * Mℓ⁻¹.trace := by
      let aj : Fin d → ℝ := fun j => (hAℓ.1.eigenvalues j + -δL)⁻¹
      let bj : Fin d → ℝ := fun j => (hAℓ.1.eigenvalues j)⁻¹
      have haj : ∀ j, 0 < aj j := fun j => inv_pos.mpr (by linarith [hμ_gt j])
      have hbj : ∀ j, 0 < bj j := fun j => inv_pos.mpr (hμ_pos j)
      have hab : ∀ j, aj j - bj j = δL * (aj j * bj j) := fun j => by
        dsimp [aj, bj]
        field_simp [show hAℓ.1.eigenvalues j + -δL ≠ 0 by linarith [hμ_gt j], (hμ_pos j).ne']; ring
      have hsum_b : ∑ j : Fin d, bj j ≤ εL := by simpa [bj, ← htrL0] using hΦℓ
      have hsum_c : ΔL = δL * ∑ j : Fin d, aj j * bj j := by
        dsimp [ΔL]; rw [htrMℓ1, htrL0, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hab j
      have hsum_a : Mℓ⁻¹.trace = (∑ j : Fin d, bj j) + ΔL := by dsimp [ΔL]; rw [htrL0]; ring
      have hsum_a2 : (Mℓ⁻¹ * Mℓ⁻¹).trace - ∑ j : Fin d, aj j * bj j =
          δL * ∑ j : Fin d, aj j ^ 2 * bj j := by
        rw [htrMℓ2, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          change aj j ^ 2 - aj j * bj j = δL * (aj j ^ 2 * bj j); linear_combination aj j * hab j
      have hCS : (∑ j : Fin d, aj j * bj j) ^ 2 ≤
          (∑ j : Fin d, aj j ^ 2 * bj j) * (∑ j : Fin d, bj j) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j => aj j * Real.sqrt (bj j)) (fun j => Real.sqrt (bj j))
        convert this using 1
        · congr 1; exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, Real.mul_self_sqrt (hbj j).le]
        · congr 1
          · exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hbj j).le]
          · exact Finset.sum_congr rfl fun j _ => (Real.sq_sqrt (hbj j).le).symm
      have hmain : δL * (∑ j : Fin d, aj j * bj j) ^ 2 ≤ δL * ∑ j : Fin d, aj j ^ 2 * bj j := by
        have hnn : 0 ≤ ∑ j : Fin d, aj j ^ 2 * bj j :=
          Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hbj j).le
        have h1 : (∑ j : Fin d, aj j * bj j) ^ 2 ≤ (∑ j : Fin d, aj j ^ 2 * bj j) * εL :=
          hCS.trans (mul_le_mul_of_nonneg_left hsum_b hnn)
        have h2 : δL * (∑ j : Fin d, aj j * bj j) ^ 2 ≤ (δL * εL) * (∑ j : Fin d, aj j ^ 2 * bj j) :=
          (mul_le_mul_of_nonneg_left h1 hδL.le).trans_eq (by ring)
        exact h2.trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hδLεL.le hnn)
      have h1dL : (1 / δL) * ΔL = ∑ j : Fin d, aj j * bj j := by
        rw [hsum_c]; field_simp [hδL.ne']
      have hstep : (Mℓ⁻¹ * Mℓ⁻¹).trace - ΔL * Mℓ⁻¹.trace =
          (1 / δL - ∑ j : Fin d, bj j) * ΔL + (δL * ∑ j : Fin d, aj j ^ 2 * bj j - ΔL ^ 2) := by
        rw [hsum_a, show (Mℓ⁻¹ * Mℓ⁻¹).trace = ∑ j : Fin d, aj j * bj j + δL * ∑ j : Fin d, aj j ^ 2 * bj j by linarith [hsum_a2],
            ← h1dL]; ring
      have hnonneg : 0 ≤ δL * ∑ j : Fin d, aj j ^ 2 * bj j - ΔL ^ 2 := by
        have hsq : ΔL ^ 2 = δL ^ 2 * (∑ j : Fin d, aj j * bj j) ^ 2 := by rw [hsum_c]; ring
        rw [hsq]
        have hmul := mul_le_mul_of_nonneg_left hmain hδL.le
        have hmul2 : δL ^ 2 * (∑ j : Fin d, aj j * bj j) ^ 2 ≤ δL * (δL * ∑ j : Fin d, aj j ^ 2 * bj j) := by
          linarith [hmul]
        linarith [hmain]
      have hlow : (1 / δL - εL) * ΔL ≤ (1 / δL - ∑ j : Fin d, bj j) * ΔL :=
        mul_le_mul_of_nonneg_right (by linarith [hsum_b]) hΔL_pos.le
      linarith
    dsimp [Lmat]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        show 1 / ΔL * (Mℓ⁻¹ * Mℓ⁻¹).trace = (Mℓ⁻¹ * Mℓ⁻¹).trace / ΔL by ring]
    have := div_le_div_of_nonneg_right hcs_ineq hΔL_pos.le
    rw [mul_div_cancel_right₀ _ hΔL_pos.ne', sub_div, mul_div_cancel_left₀ _ hΔL_pos.ne'] at this
    linarith
  have htr_diff : 0 ≤ (Lmat - Umat).trace := by rw [Matrix.trace_sub]; linarith
  have hsum_qf : ∑ i : Fin m, qf (Lmat - Umat) (v i) = (Lmat - Umat).trace := by
    have : ∀ i : Fin m, qf (Lmat - Umat) (v i) = ((Lmat - Umat) * Matrix.vecMulVec (v i) (v i)).trace :=
      fun i => by
        simp only [qf, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.vecMulVec_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [this, ← Matrix.trace_sum, ← Matrix.mul_sum, hiso, Matrix.mul_one]
  have hex_i : ∃ i : Fin m, v i ≠ 0 ∧ 0 ≤ qf (Lmat - Umat) (v i) := by
    by_contra hno; push_neg at hno
    have hex_nz : ∃ i0 : Fin m, v i0 ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
        rw [← hiso]; exact Finset.sum_eq_zero fun i _ => by ext a b; simp [Matrix.vecMulVec_apply, hall i]
      have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩; simp at this
    obtain ⟨i0, hi0⟩ := hex_nz
    have hsum_neg : ∑ i : Fin m, qf (Lmat - Umat) (v i) < ∑ _i : Fin m, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => by
        by_cases hv : v i = 0
        · simp [qf, hv]
        · exact (hno i hv).le) ⟨i0, Finset.mem_univ i0, hno i0 hi0⟩
    simp at hsum_neg; linarith
  obtain ⟨i, hvi_ne, hvi_ge⟩ := hex_i
  obtain ⟨hU_Mu, _, hMuinv_spd, _, _, hcs_Mu⟩ := spd_inv_props hMu_spd
  obtain ⟨hU_Mℓ, _, hMℓinv_spd, _, _, _⟩ := spd_inv_props hMℓ_spd
  have hMuinv_t : Mu⁻¹ᵀ = Mu⁻¹ := by
    have := hMuinv_spd.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hMℓinv_t : Mℓ⁻¹ᵀ = Mℓ⁻¹ := by
    have := hMℓinv_spd.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hqf_sq : ∀ (M : Matrix (Fin d) (Fin d) ℝ), Mᵀ = M →
      qf (M * M) (v i) = (M.mulVec (v i)) ⬝ᵥ (M.mulVec (v i)) := fun M hMs => by
    unfold qf; rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hMs, dotProduct_comm]
  have hqfU_eq : qf Umat (v i) = (1 / ΔU) * qf (Mu⁻¹ * Mu⁻¹) (v i) + qf Mu⁻¹ (v i) := by
    simp [Umat, qf, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hqfL_eq : qf Lmat (v i) = (1 / ΔL) * qf (Mℓ⁻¹ * Mℓ⁻¹) (v i) - qf Mℓ⁻¹ (v i) := by
    simp [Lmat, qf, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hqf_sq_pos : 0 < qf (Mu⁻¹ * Mu⁻¹) (v i) := by
    rw [hqf_sq Mu⁻¹ hMuinv_t]
    have hne : Mu⁻¹.mulVec (v i) ≠ 0 := fun h0 => hvi_ne (by
      have := congrArg Mu.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_Mu),
          Matrix.one_mulVec, Matrix.mulVec_zero] at this; exact this)
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨j0, Finset.mem_univ j0, mul_self_pos.mpr hj0⟩
  have hqfU_pos : 0 < qf Umat (v i) := by
    rw [hqfU_eq]; linarith [hMuinv_spd.2 (v i) hvi_ne, mul_pos (show 0 < 1 / ΔU by positivity) hqf_sq_pos]
  set t := (qf Umat (v i))⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hqfU_pos
  have hUL : qf Umat (v i) ≤ qf Lmat (v i) := by
    have : qf (Lmat - Umat) (v i) = qf Lmat (v i) - qf Umat (v i) := by simp [qf, Matrix.sub_mulVec]
    linarith
  have hdenU_pos : 0 < 1 - t * qf Mu⁻¹ (v i) := by
    have hlt : qf Mu⁻¹ (v i) < qf Umat (v i) := by
      rw [hqfU_eq]; linarith [mul_pos (show 0 < 1 / ΔU by positivity) hqf_sq_pos]
    have : t * qf Mu⁻¹ (v i) < 1 := by dsimp [t]; rw [inv_mul_lt_iff₀ hqfU_pos]; linarith
    linarith
  have hdenL_pos : 0 < 1 + t * qf Mℓ⁻¹ (v i) := by
    have := hMℓinv_spd.2 (v i) hvi_ne; positivity
  have hSM_U := (O55.sherman_morrison_woodbury_and_bfgs.2.1 Mu ((-t) • v i) (v i) hU_Mu
    (by
      have : 1 + v i ⬝ᵥ Mu⁻¹.mulVec ((-t) • v i) = 1 - t * qf Mu⁻¹ (v i) := by
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, qf]; ring
      rw [this]; exact hdenU_pos.ne')).2.1
  have hSM_L := (O55.sherman_morrison_woodbury_and_bfgs.2.1 Mℓ (t • v i) (v i) hU_Mℓ
    (by
      have : 1 + v i ⬝ᵥ Mℓ⁻¹.mulVec (t • v i) = 1 + t * qf Mℓ⁻¹ (v i) := by
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, qf]
      rw [this]; exact hdenL_pos.ne')).2.1
  refine ⟨i, t, ht_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; by_cases h : j = i
    · subst h; simp; linarith [hs_nn j]
    · simp [h, hs_nn j]
  · rw [hA_eq]
    rw [show Function.update s i (s i + t) = fun j => s j + if j = i then t else 0 by
      ext j; by_cases h : j = i <;> simp [h]]
    simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have heq : (u + δU) • (1 : Matrix (Fin d) (Fin d) ℝ) - (A + t • Matrix.vecMulVec (v i) (v i)) =
        Mu - t • Matrix.vecMulVec (v i) (v i) := by dsimp [Mu]; abel
    rw [heq]; refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, show Muᵀ = Mu by
          have := hMu_spd.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this]
      ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
    · have hq : qf (Mu - t • Matrix.vecMulVec (v i) (v i)) x = qf Mu x - t * (x ⬝ᵥ v i) ^ 2 := by
        simp only [qf, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
        congr 1; congr 1; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [hq]; nlinarith [hMu_spd.2 x hx, hcs_Mu x (v i), hdenU_pos]
  · have heq : A + t • Matrix.vecMulVec (v i) (v i) - (ℓ + δL) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        Mℓ + t • Matrix.vecMulVec (v i) (v i) := by dsimp [Mℓ]; abel
    rw [heq]; refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
        Matrix.transpose_smul, show Mℓᵀ = Mℓ by
          have := hMℓ_spd.1; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this]
      ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
    · have hq : qf (Mℓ + t • Matrix.vecMulVec (v i) (v i)) x = qf Mℓ x + t * (x ⬝ᵥ v i) ^ 2 := by
        simp only [qf, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
        congr 1; congr 1; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [hq]; linarith [hMℓ_spd.2 x hx, mul_nonneg ht_pos.le (sq_nonneg (x ⬝ᵥ v i))]
  · have heq : (u + δU) • (1 : Matrix (Fin d) (Fin d) ℝ) - (A + t • Matrix.vecMulVec (v i) (v i)) =
        Mu + Matrix.vecMulVec ((-t) • v i) (v i) := by ext a b; simp [Mu, Matrix.vecMulVec_apply]; ring
    rw [heq, hSM_U, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have htr_vv : (Matrix.vecMulVec (Mu⁻¹.mulVec ((-t) • v i)) (Mu⁻¹ᵀ.mulVec (v i))).trace =
        -t * qf (Mu⁻¹ * Mu⁻¹) (v i) := by
      rw [hMuinv_t, Matrix.mulVec_smul, hqf_sq Mu⁻¹ hMuinv_t]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hden_eq : 1 + v i ⬝ᵥ Mu⁻¹.mulVec ((-t) • v i) = 1 - t * qf Mu⁻¹ (v i) := by
      simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, qf]; ring
    rw [htr_vv, hden_eq]
    have hbound : t * qf (Mu⁻¹ * Mu⁻¹) (v i) / (1 - t * qf Mu⁻¹ (v i)) ≤ ΔU := by
      rw [div_le_iff₀ hdenU_pos]
      have htq : t * qf Umat (v i) = 1 := inv_mul_cancel₀ hqfU_pos.ne'
      have hmul := congrArg (ΔU * t * ·) hqfU_eq
      field_simp [hΔU_pos.ne'] at hmul; nlinarith [htq]
    linarith [show (1 - t * qf Mu⁻¹ (v i))⁻¹ * (-t * qf (Mu⁻¹ * Mu⁻¹) (v i)) =
      -(t * qf (Mu⁻¹ * Mu⁻¹) (v i) / (1 - t * qf Mu⁻¹ (v i))) by ring]
  · have heq : A + t • Matrix.vecMulVec (v i) (v i) - (ℓ + δL) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        Mℓ + Matrix.vecMulVec (t • v i) (v i) := by ext a b; simp [Mℓ, Matrix.vecMulVec_apply]; ring
    rw [heq, hSM_L, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have htr_vv : (Matrix.vecMulVec (Mℓ⁻¹.mulVec (t • v i)) (Mℓ⁻¹ᵀ.mulVec (v i))).trace =
        t * qf (Mℓ⁻¹ * Mℓ⁻¹) (v i) := by
      rw [hMℓinv_t, Matrix.mulVec_smul, hqf_sq Mℓ⁻¹ hMℓinv_t]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hden_eq : 1 + v i ⬝ᵥ Mℓ⁻¹.mulVec (t • v i) = 1 + t * qf Mℓ⁻¹ (v i) := by
      simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, qf]
    rw [htr_vv, hden_eq]
    have hbound : ΔL ≤ t * qf (Mℓ⁻¹ * Mℓ⁻¹) (v i) / (1 + t * qf Mℓ⁻¹ (v i)) := by
      rw [le_div_iff₀ hdenL_pos]
      have htq : t * qf Umat (v i) = 1 := inv_mul_cancel₀ hqfU_pos.ne'
      have hmul := congrArg (ΔL * t * ·) hqfL_eq
      field_simp [hΔL_pos.ne'] at hmul; nlinarith [hUL, ht_pos]
    linarith [show (1 + t * qf Mℓ⁻¹ (v i))⁻¹ * (t * qf (Mℓ⁻¹ * Mℓ⁻¹) (v i)) =
      t * qf (Mℓ⁻¹ * Mℓ⁻¹) (v i) / (1 + t * qf Mℓ⁻¹ (v i)) by ring]

/-- **Theorem 3 (`A58` / `A-22` — Batson–Spielman–Srivastava 2012 Twice-Ramanujan Spectral Sparsifier,
Reusing `O55` Sherman–Morrison & `A47.graphLap`, Closing `A-13`'s BSS Gap!)**. -/
theorem bss_twice_ramanujan_spectral_sparsifier :
    (∀ {d m k : ℕ} (v : Fin m → Fin d → ℝ) (ε : ℝ),
      1 ≤ d → 0 < ε → ε < 1 → (d : ℝ) / ε ^ 2 ≤ (k : ℝ) →
      (∑ i : Fin m, Matrix.vecMulVec (v i) (v i) = 1) →
      ∃ s : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ s i) ∧
        (Finset.univ.filter fun i : Fin m => s i ≠ 0).card ≤ k ∧
        ∀ x : Fin d → ℝ,
          (1 - ε) ^ 2 * (x ⬝ᵥ x) ≤ (∑ i : Fin m, s i * (v i ⬝ᵥ x) ^ 2) ∧
          (∑ i : Fin m, s i * (v i ⬝ᵥ x) ^ 2) ≤ (1 + ε) ^ 2 * (x ⬝ᵥ x)) ∧
    (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ),
      A47.IsWeightedGraph W → 0 < ε → ε < 1 →
      ∃ W' : Matrix (Fin n) (Fin n) ℝ,
        A47.IsWeightedGraph W' ∧
        (∀ u v : Fin n, 0 < W' u v → 0 < W u v) ∧
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ 0 < W' p.1 p.2).card : ℝ) ≤
          Nat.ceil (((n - 1 : ℕ) : ℝ) / ε ^ 2) ∧
        ∀ x : Fin n → ℝ,
          (1 - ε) ^ 2 * (x ⬝ᵥ (A47.graphLap W).mulVec x) ≤ x ⬝ᵥ (A47.graphLap W').mulVec x ∧
          x ⬝ᵥ (A47.graphLap W').mulVec x ≤ (1 + ε) ^ 2 * (x ⬝ᵥ (A47.graphLap W).mulVec x)) := by
  classical
  have hbss : ∀ {d m k : ℕ} (v : Fin m → Fin d → ℝ) (ε : ℝ),
      1 ≤ d → 0 < ε → ε < 1 → (d : ℝ) / ε ^ 2 ≤ (k : ℝ) →
      (∑ i : Fin m, Matrix.vecMulVec (v i) (v i) = 1) →
      ∃ s : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ s i) ∧
        (Finset.univ.filter fun i : Fin m => s i ≠ 0).card ≤ k ∧
        ∀ x : Fin d → ℝ,
          (1 - ε) ^ 2 * (x ⬝ᵥ x) ≤ (∑ i : Fin m, s i * (v i ⬝ᵥ x) ^ 2) ∧
          (∑ i : Fin m, s i * (v i ⬝ᵥ x) ^ 2) ≤ (1 + ε) ^ 2 * (x ⬝ᵥ x) := by
    intro d m k v ε hd hε0 hε1 hk hiso
    set q : ℝ := (k : ℝ) / (d : ℝ)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hq_ge : 1 / ε ^ 2 ≤ q := by
      dsimp [q]; rw [div_le_div_iff₀ (by positivity) hd_pos]; rw [div_le_iff₀ (by positivity)] at hk; linarith
    have hq_gt1 : 1 < q := by
      have : 1 < 1 / ε ^ 2 := by rw [one_lt_div (by positivity)]; nlinarith
      linarith
    set sq := Real.sqrt q
    have hsq_gt1 : 1 < sq := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt q := Real.sqrt_lt_sqrt (by norm_num) hq_gt1
    have hsq_sq : sq ^ 2 = q := Real.sq_sqrt (by linarith)
    have hinv_le : 1 / sq ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : 1 ≤ ε ^ 2 * q := by rw [div_le_iff₀ (by positivity)] at hq_ge; linarith
      nlinarith [hsq_sq, show 0 < ε * sq by positivity]
    set δL : ℝ := 1
    set δU : ℝ := (sq + 1) / (sq - 1)
    set εL : ℝ := 1 / sq
    set εU : ℝ := (sq - 1) / (sq * (sq + 1))
    have hδL : 0 < δL := by norm_num
    have hδU : 0 < δU := div_pos (by linarith) (by linarith)
    have hεL : 0 < εL := div_pos (by norm_num) (by linarith)
    have hεU : 0 < εU := div_pos (by linarith) (by positivity)
    have hδLεL : δL * εL < 1 := by dsimp [δL, εL]; rw [one_mul, div_lt_one (by linarith)]; exact hsq_gt1
    have hgap : εU + εL ≤ 1 / δL - 1 / δU := by
      dsimp [δL, δU, εL, εU]
      field_simp [show sq ≠ 0 by linarith, show sq + 1 ≠ 0 by linarith, show sq - 1 ≠ 0 by linarith]
      have hsq0 : sq ≠ 0 := by linarith
      have hsqp : sq + 1 ≠ 0 := by linarith
      field_simp [hsq0, hsqp]; linarith
    set u0 : ℝ := (d : ℝ) / εU
    set ℓ0 : ℝ := -(d : ℝ) / εL
    have hiter : ∀ t : ℕ, ∃ s : Fin m → ℝ,
        (∀ i, 0 ≤ s i) ∧ (Finset.univ.filter fun i : Fin m => s i ≠ 0).card ≤ t ∧
        let A := ∑ i : Fin m, s i • Matrix.vecMulVec (v i) (v i)
        IsSPD ((u0 + t * δU) • 1 - A) ∧ IsSPD (A - (ℓ0 + t * δL) • 1) ∧
        ((u0 + t * δU) • 1 - A)⁻¹.trace ≤ εU ∧
        (A - (ℓ0 + t * δL) • 1)⁻¹.trace ≤ εL := by
      intro t; induction t with
      | zero =>
        refine ⟨fun _ => 0, fun _ => le_refl 0, by simp, ?_, ?_, ?_, ?_⟩
        · have heq : (u0 + ((0 : ℕ) : ℝ) * δU) • (1 : Matrix (Fin d) (Fin d) ℝ) -
              ∑ i : Fin m, (0 : ℝ) • Matrix.vecMulVec (v i) (v i) = u0 • 1 := by simp
          rw [heq]; refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp,
            fun x hx => ?_⟩
          simp only [qf, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hx
          exact mul_pos (div_pos hd_pos hεU)
            (Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨j0, Finset.mem_univ j0, mul_self_pos.mpr hj0⟩)
        · have heq : (∑ i : Fin m, (0 : ℝ) • Matrix.vecMulVec (v i) (v i)) -
              (ℓ0 + ((0 : ℕ) : ℝ) * δL) • (1 : Matrix (Fin d) (Fin d) ℝ) = (-ℓ0) • 1 := by simp
          rw [heq]; refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp,
            fun x hx => ?_⟩
          simp only [qf, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hx
          have hneg : 0 < -ℓ0 := by dsimp [ℓ0]; rw [neg_div, neg_neg]; positivity
          exact mul_pos hneg
            (Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨j0, Finset.mem_univ j0, mul_self_pos.mpr hj0⟩)
        · have heq : (u0 + ((0 : ℕ) : ℝ) * δU) • (1 : Matrix (Fin d) (Fin d) ℝ) -
              ∑ i : Fin m, (0 : ℝ) • Matrix.vecMulVec (v i) (v i) = u0 • 1 := by simp
          have hinv : (u0 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = u0⁻¹ • 1 :=
            Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by positivity : u0 ≠ 0), one_smul, Matrix.one_mul])
          rw [heq, hinv]; simp [Matrix.trace_smul, smul_eq_mul, u0, hεU.ne', hd_pos.ne']
        · have heq : (∑ i : Fin m, (0 : ℝ) • Matrix.vecMulVec (v i) (v i)) -
              (ℓ0 + ((0 : ℕ) : ℝ) * δL) • (1 : Matrix (Fin d) (Fin d) ℝ) = (-ℓ0) • 1 := by simp
          have hneg : 0 < -ℓ0 := by dsimp [ℓ0]; rw [neg_div, neg_neg]; positivity
          have hinv : ((-ℓ0) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (-ℓ0)⁻¹ • 1 :=
            Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hneg.ne', one_smul, Matrix.one_mul])
          rw [heq, hinv]; simp [Matrix.trace_smul, smul_eq_mul, ℓ0, neg_div, hεL.ne', hd_pos.ne']
      | succ t ih =>
        obtain ⟨s, hs_nn, hs_card, hAu, hAℓ, hΦu, hΦℓ⟩ := ih
        set A := ∑ i : Fin m, s i • Matrix.vecMulVec (v i) (v i)
        obtain ⟨i, dt, _, hs'_nn, hA'_eq, hAu', hAℓ', hΦu', hΦℓ'⟩ :=
          bss_barrier_step hd v hiso hδU hδL hεU hεL hδLεL hgap A s hs_nn rfl hAu hAℓ hΦu hΦℓ
        refine ⟨Function.update s i (s i + dt), hs'_nn, ?_, ?_, ?_, ?_, ?_⟩
        · have hsub : (Finset.univ.filter fun j => Function.update s i (s i + dt) j ≠ 0) ⊆
              insert i (Finset.univ.filter fun j => s j ≠ 0) := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_cases h : j = i
            · subst h; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [h] using hj⟩)
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
        · rw [show u0 + ((t + 1 : ℕ) : ℝ) * δU = (u0 + (t : ℝ) * δU) + δU by push_cast; ring, ← hA'_eq]; exact hAu'
        · rw [show ℓ0 + ((t + 1 : ℕ) : ℝ) * δL = (ℓ0 + (t : ℝ) * δL) + δL by push_cast; ring, ← hA'_eq]; exact hAℓ'
        · rw [show u0 + ((t + 1 : ℕ) : ℝ) * δU = (u0 + (t : ℝ) * δU) + δU by push_cast; ring, ← hA'_eq]; exact hΦu'.trans hΦu
        · rw [show ℓ0 + ((t + 1 : ℕ) : ℝ) * δL = (ℓ0 + (t : ℝ) * δL) + δL by push_cast; ring, ← hA'_eq]; exact hΦℓ'.trans hΦℓ
    obtain ⟨s, hs_nn, hs_card, hAu, hAℓ, _, _⟩ := hiter k
    set α : ℝ := (sq - 1) / ((d : ℝ) * q * sq)
    have hα_pos : 0 < α := div_pos (by linarith) (by positivity)
    have hℓ_eq : α * (ℓ0 + (k : ℝ) * δL) = (1 - 1 / sq) ^ 2 := by
      have hk_eq : (k : ℝ) = (d : ℝ) * q := by dsimp [q]; field_simp [hd_pos.ne']
      rw [hk_eq]; dsimp [α, ℓ0, εL, δL]
      have hsq0 : sq ≠ 0 := by linarith
      have hq0 : q ≠ 0 := by linarith
      field_simp [hd_pos.ne', hsq0, hq0]
      rw [← hsq_sq]; ring
    have hu_eq : α * (u0 + (k : ℝ) * δU) = (1 + 1 / sq) ^ 2 := by
      have hk_eq : (k : ℝ) = (d : ℝ) * q := by dsimp [q]; field_simp [hd_pos.ne']
      rw [hk_eq]; dsimp [α, u0, εU, δU]
      have hsq0 : sq ≠ 0 := by linarith
      have hsqm : sq - 1 ≠ 0 := by linarith
      have hsqp : sq + 1 ≠ 0 := by linarith
      have hq0 : q ≠ 0 := by linarith
      field_simp [hd_pos.ne', hsq0, hsqm, hsqp, hq0]
      rw [← hsq_sq]; ring
    refine ⟨fun i => α * s i, fun i => mul_nonneg hα_pos.le (hs_nn i), ?_, fun x => ?_⟩
    · rw [show (Finset.univ.filter fun i : Fin m => α * s i ≠ 0) =
          (Finset.univ.filter fun i : Fin m => s i ≠ 0) by ext i; simp [mul_ne_zero_iff, hα_pos.ne']]
      exact hs_card
    · have hsum_eq : ∑ i : Fin m, α * s i * (v i ⬝ᵥ x) ^ 2 =
          α * qf (∑ i : Fin m, s i • Matrix.vecMulVec (v i) (v i)) x := by
        unfold qf
        simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hvv : x ⬝ᵥ (Matrix.vecMulVec (v i) (v i)).mulVec x = (v i ⬝ᵥ x) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [hvv]; ring
      rw [hsum_eq]
      have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun j _ => mul_self_nonneg _
      by_cases hx0 : x = 0
      · subst hx0; simp [qf]
      · have hlo := hAℓ.2 x hx0; have hhi := hAu.2 x hx0
        simp only [qf, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at hlo hhi
        have hsq_pos : 0 < 1 / sq := div_pos one_pos (by linarith)
        have h1 : (1 - ε) ^ 2 ≤ (1 - 1 / sq) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h2 : (1 + 1 / sq) ^ 2 ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hlo' := mul_le_mul_of_nonneg_left hlo.le hα_pos.le
        have hhi' := mul_le_mul_of_nonneg_left hhi.le hα_pos.le
        have hL_bd : (1 - 1 / sq) ^ 2 * (x ⬝ᵥ x) ≤ α * qf (∑ i : Fin m, s i • Matrix.vecMulVec (v i) (v i)) x := by
          rw [← hℓ_eq]; linarith
        have hU_bd : α * qf (∑ i : Fin m, s i • Matrix.vecMulVec (v i) (v i)) x ≤ (1 + 1 / sq) ^ 2 * (x ⬝ᵥ x) := by
          rw [← hu_eq]; linarith
        exact ⟨(mul_le_mul_of_nonneg_right h1 hxx_nn).trans hL_bd,
               hU_bd.trans (mul_le_mul_of_nonneg_right h2 hxx_nn)⟩
  refine ⟨hbss, ?_⟩
  · intro n W ε hW hε0 hε1
    have hL_herm : (A47.graphLap W).IsHermitian := A47.graphLap_isHermitian hW
    let U : Matrix (Fin n) (Fin n) ℝ := (hL_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hUtU : Uᵀ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hL_herm.eigenvectorUnitary.prop
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hUUt : U * Uᵀ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp hL_herm.eigenvectorUnitary.prop
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hspec : A47.graphLap W = U * Matrix.diagonal hL_herm.eigenvalues * Uᵀ := by
      simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
        RCLike.ofReal_real_eq_id] using hL_herm.spectral_theorem
    have heig_nn : ∀ i : Fin n, 0 ≤ hL_herm.eigenvalues i := fun i => by
      let e := U.mulVec (Pi.single i 1)
      have hUte : Uᵀ.mulVec e = Pi.single i 1 := by change Uᵀ.mulVec (U.mulVec (Pi.single i 1)) = Pi.single i 1; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      have hq : e ⬝ᵥ (A47.graphLap W).mulVec e = hL_herm.eigenvalues i := by
        nth_rw 1 [hspec]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUte,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUte]
        simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
      rw [← hq]; exact A47.graphLap_psd hW e
    let posIdx : Finset (Fin n) := Finset.univ.filter fun i => 0 < hL_herm.eigenvalues i
    by_cases hpos_emp : posIdx = ∅
    · have hL0 : A47.graphLap W = 0 := by
        rw [hspec]
        have hD0 : Matrix.diagonal hL_herm.eigenvalues = 0 := by
          ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
            have hnot : i ∉ posIdx := by simp [hpos_emp]
            linarith [not_lt.mp (by simpa [posIdx] using hnot), heig_nn i]
          · simp [h]
        rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
      refine ⟨0, ⟨fun _ _ => le_refl 0, fun _ _ => rfl, fun _ => rfl⟩,
        fun _ _ h => (lt_irrefl 0 h).elim, by simp, fun x => ?_⟩
      have hLW' : A47.graphLap (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext i j; simp [A47.graphLap]
      simp only [hL0, hLW', Matrix.zero_mulVec, dotProduct_zero, mul_zero, le_refl, and_self]
    have hr_pos : 1 ≤ posIdx.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hpos_emp)
    have hn_pos : 1 ≤ n := by have := Finset.card_le_univ posIdx; simp at this; omega
    have hr_le : posIdx.card ≤ n - 1 := by
      have h1ker : (A47.graphLap W).mulVec (fun _ => 1) = 0 := by
        ext u; rw [A47.graphLap_mulVec_entry]; simp
      have hpos_card : posIdx.card < n := by
        by_contra hge; push_neg at hge
        have hall : ∀ i : Fin n, 0 < hL_herm.eigenvalues i := fun i =>
          (Finset.mem_filter.mp ((Finset.eq_univ_of_card (by
            have := Finset.card_le_univ posIdx; simp at this; omega)) ▸ Finset.mem_univ i)).2
        let y := Uᵀ.mulVec (fun _ => 1)
        have hq : ∑ i : Fin n, hL_herm.eigenvalues i * y i ^ 2 = 0 := by
          have h0 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (A47.graphLap W).mulVec (fun _ => 1) = 0 := by
            rw [h1ker, dotProduct_zero]
          rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
          simpa [y, dotProduct, Matrix.mulVec_diagonal, mul_assoc, mul_comm, mul_left_comm, sq] using h0
        have hy0 : y = 0 := funext fun i => sq_eq_zero_iff.mp ((mul_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (heig_nn j) (sq_nonneg _)).mp hq
            i (Finset.mem_univ i))).resolve_left (hall i).ne')
        have h10 : (fun _ : Fin n => (1 : ℝ)) = 0 := by
          have := congrArg U.mulVec hy0; simpa [y, Matrix.mulVec_mulVec, hUUt] using this
        have := congrFun h10 ⟨0, by omega⟩; norm_num at this
      omega
    set r := posIdx.card
    let ePos : Fin r ≃ {i : Fin n // i ∈ posIdx} := (Fintype.equivFinOfCardEq (by simp [r])).symm
    let edges : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
    let eEdge : Fin edges.card ≃ {p : Fin n × Fin n // p ∈ edges} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let vVec : Fin edges.card → Fin r → ℝ := fun e a =>
      let p := (eEdge e).val; let i := (ePos a).val
      Real.sqrt (W p.1 p.2) * (Real.sqrt (hL_herm.eigenvalues i))⁻¹ * (U p.1 i - U p.2 i)
    have hiso : ∑ e : Fin edges.card, Matrix.vecMulVec (vVec e) (vVec e) = 1 := by
      ext a b; rw [Matrix.sum_apply, Matrix.one_apply]
      set ia := (ePos a).val; set ib := (ePos b).val
      have hlama : 0 < hL_herm.eigenvalues ia := (Finset.mem_filter.mp (ePos a).property).2
      have hlamb : 0 < hL_herm.eigenvalues ib := (Finset.mem_filter.mp (ePos b).property).2
      have hdir : (fun u => U u ia) ⬝ᵥ (A47.graphLap W).mulVec (fun u => U u ib) =
          if a = b then hL_herm.eigenvalues ia else 0 := by
        have hUte : ∀ j : Fin n, Uᵀ.mulVec (fun u => U u j) = Pi.single j 1 := fun j => by
          ext k; simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.single_apply]
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUtU k) j
        nth_rw 1 [hspec]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUte ib,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUte ia]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
        by_cases hab : a = b
        · subst hab; simp [ia]
        · simp [hab, show ia ≠ ib from fun h => hab (ePos.injective (Subtype.ext h))]
      have hpair : ∑ e : Fin edges.card, W (eEdge e).val.1 (eEdge e).val.2 *
          (U (eEdge e).val.1 ia - U (eEdge e).val.2 ia) *
          (U (eEdge e).val.1 ib - U (eEdge e).val.2 ib) =
          (fun u => U u ia) ⬝ᵥ (A47.graphLap W).mulVec (fun u => U u ib) := by
        have hpol : ∀ x y : Fin n → ℝ,
            x ⬝ᵥ (A47.graphLap W).mulVec y =
              (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * (x u - x v) * (y u - y v) := fun x y => by
          have h1 := A47.graphLap_quad_eq_dirichlet hW (fun u => x u + y u)
          have h2 := A47.graphLap_quad_eq_dirichlet hW (fun u => x u - y u)
          have hsym : x ⬝ᵥ (A47.graphLap W).mulVec y = y ⬝ᵥ (A47.graphLap W).mulVec x := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                show (A47.graphLap W)ᵀ = A47.graphLap W from A47.graphLap_symm hW, dotProduct_comm]
          have hL : (fun u => x u + y u) ⬝ᵥ (A47.graphLap W).mulVec (fun u => x u + y u) -
              (fun u => x u - y u) ⬝ᵥ (A47.graphLap W).mulVec (fun u => x u - y u) =
              4 * (x ⬝ᵥ (A47.graphLap W).mulVec y) := by
            change (x + y) ⬝ᵥ (A47.graphLap W).mulVec (x + y) -
              (x - y) ⬝ᵥ (A47.graphLap W).mulVec (x - y) = _
            rw [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
                dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_sub, hsym]; ring
          have hR : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * (x u + y u - (x v + y v)) ^ 2 -
              (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * (x u - y u - (x v - y v)) ^ 2 =
              2 * ∑ u : Fin n, ∑ v : Fin n, W u v * (x u - x v) * (y u - y v) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
            have : ∀ u : Fin n, (∑ v : Fin n, W u v * (x u + y u - (x v + y v)) ^ 2 -
                ∑ v : Fin n, W u v * (x u - y u - (x v - y v)) ^ 2) =
                4 * ∑ v : Fin n, W u v * (x u - x v) * (y u - y v) := fun u => by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => by ring
            simp_rw [this, ← Finset.mul_sum]; ring
          linarith
        rw [hpol, show ∑ u : Fin n, ∑ v : Fin n, W u v * (U u ia - U v ia) * (U u ib - U v ib) = ∑ p : Fin n × Fin n, W p.1 p.2 * (U p.1 ia - U p.2 ia) * (U p.1 ib - U p.2 ib) from (Fintype.sum_prod_type _).symm]
        have htri : ∑ p : Fin n × Fin n, W p.1 p.2 * (U p.1 ia - U p.2 ia) * (U p.1 ib - U p.2 ib) =
            ∑ p ∈ edges, W p.1 p.2 * (U p.1 ia - U p.2 ia) * (U p.1 ib - U p.2 ib) +
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
              W p.1 p.2 * (U p.1 ia - U p.2 ia) * (U p.1 ib - U p.2 ib) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
          congr 1
          refine Finset.sum_subset (fun p hp => by simp at hp ⊢; exact hp.le) fun p hp hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp hnot
          have : p.1 = p.2 := le_antisymm hnot hp; simp [this]
        have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
            W p.1 p.2 * (U p.1 ia - U p.2 ia) * (U p.1 ib - U p.2 ib) =
            ∑ p ∈ edges, W p.1 p.2 * (U p.1 ia - U p.2 ia) * (U p.1 ib - U p.2 ib) :=
          Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => by simpa [edges] using hp)
            (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp_all)
            (fun q hq => ⟨(q.2, q.1), by simpa [edges] using hq, rfl⟩)
            (fun p _ => by rw [hW.2.1 p.1 p.2]; ring)
        rw [htri, hsw, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
            ← Finset.sum_coe_sort edges, ← Equiv.sum_comp eEdge]
      have hterm : ∑ e : Fin edges.card, Matrix.vecMulVec (vVec e) (vVec e) a b =
          (Real.sqrt (hL_herm.eigenvalues ia))⁻¹ * (Real.sqrt (hL_herm.eigenvalues ib))⁻¹ *
            ∑ e : Fin edges.card, W (eEdge e).val.1 (eEdge e).val.2 *
              (U (eEdge e).val.1 ia - U (eEdge e).val.2 ia) *
              (U (eEdge e).val.1 ib - U (eEdge e).val.2 ib) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Matrix.vecMulVec_apply, vVec]
        calc _ = Real.sqrt (W (eEdge e).val.1 (eEdge e).val.2) ^ 2 *
              ((Real.sqrt (hL_herm.eigenvalues ia))⁻¹ * (Real.sqrt (hL_herm.eigenvalues ib))⁻¹ *
                ((U (eEdge e).val.1 ia - U (eEdge e).val.2 ia) *
                 (U (eEdge e).val.1 ib - U (eEdge e).val.2 ib))) := by ring
          _ = _ := by rw [Real.sq_sqrt (hW.1 _ _)]; ring
      rw [hterm, hpair, hdir]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        field_simp [(Real.sqrt_pos.mpr hlama).ne']
        exact Real.sq_sqrt hlama.le
      · simp [hab]
    set k := Nat.ceil (((n - 1 : ℕ) : ℝ) / ε ^ 2)
    have hk_ge : (r : ℝ) / ε ^ 2 ≤ (k : ℝ) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hr_le) (by positivity)).trans (Nat.le_ceil _)
    obtain ⟨s, hs_nn, hs_card, hs_spec⟩ := hbss vVec ε hr_pos hε0 hε1 hk_ge hiso
    let W' : Matrix (Fin n) (Fin n) ℝ := fun u v =>
      if h : (u, v) ∈ edges then s (eEdge.symm ⟨(u, v), h⟩) * W u v
      else if h2 : (v, u) ∈ edges then s (eEdge.symm ⟨(v, u), h2⟩) * W u v
      else 0
    have hW'_valid : A47.IsWeightedGraph W' := by
      refine ⟨fun u v => by dsimp [W']; split_ifs <;> positivity [hs_nn _, hW.1 u v],
        fun u v => ?_, fun u => by simp [W', edges]⟩
      dsimp [W']
      by_cases h1 : (u, v) ∈ edges
      · have h2 : (v, u) ∉ edges := by
          simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢; omega
        simp [h1, h2, hW.2.1 u v]
      · by_cases h2 : (v, u) ∈ edges <;> simp [h1, h2, hW.2.1 u v]
    refine ⟨W', hW'_valid, fun u v hpos => ?_, ?_, fun x => ?_⟩
    · dsimp [W'] at hpos; split_ifs at hpos with h1 h2
      · by_contra hle; push_neg at hle; linarith [mul_nonpos_of_nonneg_of_nonpos (hs_nn _) hle]
      · by_contra hle; push_neg at hle; linarith [mul_nonpos_of_nonneg_of_nonpos (hs_nn _) hle]
      · linarith
    · have hsub : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ 0 < W' p.1 p.2) ⊆
          (Finset.univ.filter fun e : Fin edges.card => s e ≠ 0).image (fun e => (eEdge e).val) :=
        fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hpe : p ∈ edges := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.1⟩
          refine Finset.mem_image.mpr ⟨eEdge.symm ⟨p, hpe⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs0 => ?_⟩, by simp⟩
          have := hp.2; dsimp [W'] at this; rw [dif_pos hpe, hs0, zero_mul] at this; linarith
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hs_card)
    · let y : Fin r → ℝ := fun a =>
        Real.sqrt (hL_herm.eigenvalues (ePos a).val) * (Uᵀ.mulVec x) (ePos a).val
      have hy_sq : y ⬝ᵥ y = x ⬝ᵥ (A47.graphLap W).mulVec x := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hR : (Uᵀ.mulVec x) ⬝ᵥ (Matrix.diagonal hL_herm.eigenvalues).mulVec (Uᵀ.mulVec x) =
            ∑ i : Fin n, hL_herm.eigenvalues i * (Uᵀ.mulVec x i) ^ 2 := by
          simp [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hR]
        have hdrop : ∑ i : Fin n, hL_herm.eigenvalues i * (Uᵀ.mulVec x i) ^ 2 =
            ∑ i ∈ posIdx, hL_herm.eigenvalues i * (Uᵀ.mulVec x i) ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          simp [le_antisymm (not_lt.mp (by simpa [posIdx] using hi)) (heig_nn i)]
        rw [hdrop, ← Finset.sum_coe_sort posIdx, ← Equiv.sum_comp ePos]
        exact Finset.sum_congr rfl fun a _ => by
          dsimp [y]; rw [mul_pow, Real.sq_sqrt (Finset.mem_filter.mp (ePos a).property).2.le]; ring
      have hvy_eq : ∀ e : Fin edges.card,
          vVec e ⬝ᵥ y = Real.sqrt (W (eEdge e).val.1 (eEdge e).val.2) *
            (x (eEdge e).val.1 - x (eEdge e).val.2) := fun e => by
        set p := (eEdge e).val
        have hterm : vVec e ⬝ᵥ y = Real.sqrt (W p.1 p.2) *
            ∑ i ∈ posIdx, (U p.1 i - U p.2 i) * (Uᵀ.mulVec x) i := by
          rw [← Finset.sum_coe_sort posIdx, ← Equiv.sum_comp ePos, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hlamp : 0 < hL_herm.eigenvalues (ePos a).val := (Finset.mem_filter.mp (ePos a).property).2
          dsimp [vVec, y]; field_simp [(Real.sqrt_pos.mpr hlamp).ne']
        by_cases hWp : W p.1 p.2 = 0
        · rw [hterm, hWp, Real.sqrt_zero, zero_mul, zero_mul]
        · have hadd0 : ∑ i ∈ posIdx, (U p.1 i - U p.2 i) * (Uᵀ.mulVec x) i =
              ∑ i : Fin n, (U p.1 i - U p.2 i) * (Uᵀ.mulVec x) i :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
              have hz : hL_herm.eigenvalues i = 0 :=
                le_antisymm (not_lt.mp (by simpa [posIdx] using hi)) (heig_nn i)
              let ui := fun u => U u i
              have hq0 : ui ⬝ᵥ (A47.graphLap W).mulVec ui = 0 := by
                have hUte : Uᵀ.mulVec ui = Pi.single i 1 := by
                  ext k; simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.single_apply, ui]
                  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUtU k) i
                nth_rw 1 [hspec]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUte,
                    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUte]
                simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hz]
              rw [A47.graphLap_quad_eq_dirichlet hW ui] at hq0
              have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ =>
                Finset.sum_nonneg fun v _ => mul_nonneg (hW.1 u v) (sq_nonneg _))).mp
                (by linarith) p.1 (Finset.mem_univ _)
              have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
                mul_nonneg (hW.1 p.1 v) (sq_nonneg _))).mp hu0 p.2 (Finset.mem_univ _)
              simp [ui, sq_eq_zero_iff.mp ((mul_eq_zero.mp hv0).resolve_left hWp)]
          rw [hterm, hadd0]; congr 1
          have hUx : ∀ u : Fin n, ∑ i : Fin n, U u i * (Uᵀ.mulVec x) i = x u := fun u => by
            simpa [Matrix.mulVec, dotProduct] using congrFun
              (show U.mulVec (Uᵀ.mulVec x) = x by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]) u
          calc ∑ i : Fin n, (U p.1 i - U p.2 i) * (Uᵀ.mulVec x) i
              = ∑ i : Fin n, U p.1 i * (Uᵀ.mulVec x) i - ∑ i : Fin n, U p.2 i * (Uᵀ.mulVec x) i := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = x p.1 - x p.2 := by rw [hUx p.1, hUx p.2]
      have hquad' : ∑ e : Fin edges.card, s e * (vVec e ⬝ᵥ y) ^ 2 =
          x ⬝ᵥ (A47.graphLap W').mulVec x := by
        rw [A47.graphLap_quad_eq_dirichlet hW'_valid x, (Fintype.sum_prod_type _).symm]
        have htri : ∑ p : Fin n × Fin n, W' p.1 p.2 * (x p.1 - x p.2) ^ 2 =
            ∑ p ∈ edges, W' p.1 p.2 * (x p.1 - x p.2) ^ 2 +
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
              W' p.1 p.2 * (x p.1 - x p.2) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
          congr 1
          refine Finset.sum_subset (fun p hp => by simp at hp ⊢; exact hp.le) fun p hp hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp hnot
          have : p.1 = p.2 := le_antisymm hnot hp; simp [this]
        have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
            W' p.1 p.2 * (x p.1 - x p.2) ^ 2 =
            ∑ p ∈ edges, W' p.1 p.2 * (x p.1 - x p.2) ^ 2 :=
          Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => by simpa [edges] using hp)
            (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp_all)
            (fun q hq => ⟨(q.2, q.1), by simpa [edges] using hq, rfl⟩)
            (fun p _ => by rw [hW'_valid.2.1 p.1 p.2]; ring)
        rw [htri, hsw, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
            ← Finset.sum_coe_sort edges, ← Equiv.sum_comp eEdge]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hvy_eq e, mul_pow, Real.sq_sqrt (hW.1 _ _)]
        dsimp [W']; rw [dif_pos (eEdge e).property, eEdge.symm_apply_apply]; ring
      simpa [hy_sq, hquad'] using hs_spec y

end BSS

/-! ### Section 4: KKL (1988) Max-Influence & Chernoff–Sub-Gaussian JL (`A58 × A51 × A52`) -/

section KKLJL

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg' : ∀ t : ℝ, HasDerivAt g (t - 1 + Real.exp (-t)) t := fun t => by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub (hasDerivAt_neg t).exp
    convert hd using 1; ring
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun t => (hg' t).differentiableAt)
    (fun t => by rw [(hg' t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have := hg_mono hu
  simp only [g, neg_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_zero, sub_self] at this
  linarith

private lemma inv_sqrt_one_sub_two_le_exp {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    (Real.sqrt (1 - 2 * s))⁻¹ ≤ Real.exp (s + 2 * s ^ 2) := by
  let f : ℝ → ℝ := fun t => t + 2 * t ^ 2 + (1 / 2 : ℝ) * Real.log (1 - 2 * t)
  have hf' : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt f (1 + 4 * t - 1 / (1 - 2 * t)) t := fun t ht => by
    have hpos : 0 < 1 - 2 * t := by linarith [ht.2]
    have hlin : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
    have hd := ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).const_mul 2)).add
      ((hlin.log hpos.ne').const_mul (1 / 2 : ℝ))
    convert hd using 1; field_simp [hpos.ne']; ring
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hmem := interior_subset ht
        rw [(hf' t hmem).deriv]
        have hpos : 0 < 1 - 2 * t := by linarith [hmem.2]
        rw [show 1 + 4 * t - 1 / (1 - 2 * t) = 2 * t * (1 - 4 * t) / (1 - 2 * t) by
          rw [eq_div_iff hpos.ne', sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; ring]
        exact div_nonneg (mul_nonneg (by linarith [hmem.1]) (by linarith [hmem.2])) hpos.le)
  have hf_nn : 0 ≤ f s := by
    have := hmono ⟨le_refl 0, by norm_num⟩ ⟨hs0, hs1⟩ hs0; simpa [f] using this
  have hpos : 0 < 1 - 2 * s := by linarith
  calc (Real.sqrt (1 - 2 * s))⁻¹
      = Real.exp (Real.log ((Real.sqrt (1 - 2 * s))⁻¹)) :=
        (Real.exp_log (inv_pos.mpr (Real.sqrt_pos.mpr hpos))).symm
    _ = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * s)) := by
        rw [Real.log_inv, Real.log_sqrt hpos.le]; ring
    _ ≤ Real.exp (s + 2 * s ^ 2) := Real.exp_le_exp.mpr (by dsimp [f] at hf_nn; linarith)

private lemma rademacher_sq_mgf_upper {d : ℕ} (x : Fin d → ℝ)
    (hx : ∑ j : Fin d, x j ^ 2 = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    ((1 : ℝ) / (2 : ℝ) ^ d) *
      ∑ r : Fin d → Bool, Real.exp (s * (∑ j : Fin d, A52.rSign (r j) * x j) ^ 2) ≤
      Real.exp (s + 2 * s ^ 2) := by
  have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hgauss_shift : ∀ c : ℝ,
      Real.exp (c ^ 2 / 2) = (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ g : ℝ, Real.exp (-(1 / 2 : ℝ) * g ^ 2 + c * g) := fun c => by
    have hcongr : (fun g : ℝ => Real.exp (-(1 / 2 : ℝ) * g ^ 2 + c * g)) =
        fun g : ℝ => Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (g - c) ^ 2) := funext fun g => by
      rw [← Real.exp_add]; congr 1; ring
    rw [hcongr, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun g : ℝ => Real.exp (-(1 / 2 : ℝ) * g ^ 2)) c,
        integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    field_simp [hsqrt2pi_pos.ne']
  have hint_shift : ∀ c : ℝ,
      MeasureTheory.Integrable (fun g : ℝ => Real.exp (-(1 / 2 : ℝ) * g ^ 2 + c * g)) := fun c => by
    have hcongr : (fun g : ℝ => Real.exp (-(1 / 2 : ℝ) * g ^ 2 + c * g)) =
        fun g : ℝ => Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (g - c) ^ 2) := funext fun g => by
      rw [← Real.exp_add]; congr 1; ring
    rw [hcongr]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right c).const_mul _
  have hb_pos : 0 < (1 - 2 * s) / 2 := by linarith
  have hLHS_int : ((1 : ℝ) / (2 : ℝ) ^ d) *
      ∑ r : Fin d → Bool, Real.exp (s * (∑ j : Fin d, A52.rSign (r j) * x j) ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ g : ℝ, Real.exp (-(1 / 2 : ℝ) * g ^ 2) *
          (((1 : ℝ) / (2 : ℝ) ^ d) *
            ∑ r : Fin d → Bool, Real.exp ((Real.sqrt (2 * s) * g) * ∑ j : Fin d, A52.rSign (r j) * x j)) := by
    have hrw : ∀ r : Fin d → Bool,
        Real.exp (s * (∑ j : Fin d, A52.rSign (r j) * x j) ^ 2) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ g : ℝ, Real.exp (-(1 / 2 : ℝ) * g ^ 2 +
              (Real.sqrt (2 * s) * ∑ j : Fin d, A52.rSign (r j) * x j) * g) := fun r => by
      rw [← hgauss_shift (Real.sqrt (2 * s) * ∑ j : Fin d, A52.rSign (r j) * x j)]
      congr 1; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    simp_rw [hrw, ← Finset.mul_sum]
    rw [← MeasureTheory.integral_finset_sum Finset.univ (fun r _ => hint_shift _)]
    calc ((1 : ℝ) / (2 : ℝ) ^ d) * ((Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ g : ℝ, ∑ r : Fin d → Bool, Real.exp (-(1 / 2 : ℝ) * g ^ 2 +
            (Real.sqrt (2 * s) * ∑ j : Fin d, A52.rSign (r j) * x j) * g))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (((1 : ℝ) / (2 : ℝ) ^ d) *
          ∫ g : ℝ, ∑ r : Fin d → Bool, Real.exp (-(1 / 2 : ℝ) * g ^ 2 +
            (Real.sqrt (2 * s) * ∑ j : Fin d, A52.rSign (r j) * x j) * g)) := by ring
      _ = _ := by
          rw [← MeasureTheory.integral_const_mul]; congr 1; congr 1; ext g
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by rw [Real.exp_add]; ring_nf
  have hpointwise : ∀ g : ℝ,
      Real.exp (-(1 / 2 : ℝ) * g ^ 2) *
        (((1 : ℝ) / (2 : ℝ) ^ d) *
          ∑ r : Fin d → Bool, Real.exp ((Real.sqrt (2 * s) * g) * ∑ j : Fin d, A52.rSign (r j) * x j)) ≤
      Real.exp (-((1 - 2 * s) / 2) * g ^ 2) := fun g => by
    have hmgf := A52.rademacher_subgaussian_mgf x (Real.sqrt (2 * s) * g)
    have hle := hmgf.1.le.trans hmgf.2
    rw [hx, mul_one, mul_pow, Real.sq_sqrt (by linarith)] at hle
    calc Real.exp (-(1 / 2 : ℝ) * g ^ 2) * _
        ≤ Real.exp (-(1 / 2 : ℝ) * g ^ 2) * Real.exp (2 * s * g ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (-((1 - 2 * s) / 2) * g ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hint_lhs : MeasureTheory.Integrable (fun g : ℝ =>
      Real.exp (-(1 / 2 : ℝ) * g ^ 2) *
        (((1 : ℝ) / (2 : ℝ) ^ d) *
          ∑ r : Fin d → Bool, Real.exp ((Real.sqrt (2 * s) * g) * ∑ j : Fin d, A52.rSign (r j) * x j))) := by
    have : (fun g : ℝ => Real.exp (-(1 / 2 : ℝ) * g ^ 2) *
        (((1 : ℝ) / (2 : ℝ) ^ d) *
          ∑ r : Fin d → Bool, Real.exp ((Real.sqrt (2 * s) * g) * ∑ j : Fin d, A52.rSign (r j) * x j))) =
        fun g : ℝ => ((1 : ℝ) / (2 : ℝ) ^ d) *
          ∑ r : Fin d → Bool, Real.exp (-(1 / 2 : ℝ) * g ^ 2 +
            (Real.sqrt (2 * s) * ∑ j : Fin d, A52.rSign (r j) * x j) * g) := funext fun g => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [Real.exp_add]; ring_nf
    rw [this]
    exact (MeasureTheory.integrable_finset_sum Finset.univ fun r _ => hint_shift _).const_mul _
  rw [hLHS_int]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * ∫ g : ℝ, _
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ g : ℝ, Real.exp (-((1 - 2 * s) / 2) * g ^ 2) :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.integral_mono hint_lhs (integrable_exp_neg_mul_sq hb_pos) hpointwise)
          (inv_nonneg.mpr hsqrt2pi_pos.le)
    _ = (Real.sqrt (1 - 2 * s))⁻¹ := by
        rw [integral_gaussian ((1 - 2 * s) / 2),
            show Real.pi / ((1 - 2 * s) / 2) = 2 * Real.pi / (1 - 2 * s) by field_simp [show 1 - 2 * s ≠ 0 by linarith],
            Real.sqrt_div (by positivity)]
        field_simp [hsqrt2pi_pos.ne', (Real.sqrt_pos.mpr (by linarith : 0 < 1 - 2 * s)).ne']
    _ ≤ Real.exp (s + 2 * s ^ 2) := inv_sqrt_one_sub_two_le_exp hs0 hs1

private lemma rademacher_prod_expect {k d : ℕ} (g : (Fin d → Bool) → ℝ) :
    ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * ∑ R : Fin k → Fin d → Bool, ∏ i : Fin k, g (R i) =
      (((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, g r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (Fin d → Bool) × (Fin k → Fin d → Bool) ≃ (Fin (k + 1) → Fin d → Bool) :=
      { toFun := fun ⟨r, R'⟩ => Fin.cons r R'
        invFun := fun R => (R 0, Fin.tail R)
        left_inv := fun ⟨r, R'⟩ => by ext <;> simp [Fin.tail]
        right_inv := fun R => Fin.cons_self_tail R }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [Fin.prod_univ_succ, e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [pow_succ, pow_succ, ← ih]; ring

/-- **Theorem 4 (`A58` / `A-22` — KKL 1988 Max-Influence & Chernoff–Sub-Gaussian JL,
Closing `A-16` / `A51` & `A-17` / `A52` Gaps!)**. -/
theorem kkl_max_influence_and_jl_chernoff :
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool), 1 ≤ n →
      let g : (Fin n → Bool) → ℝ := fun x => A51.sgnB (f x)
      (0 < A51.bVar g →
        ∃ δ : ℝ, (∀ i : Fin n, A51.bInf i g ≤ δ) ∧ (∃ i : Fin n, A51.bInf i g = δ) ∧
          (1 / 8 : ℝ) * A51.bVar g * Real.log (1 / δ) ≤ A51.bTotalInf g) ∧
      (∃ i : Fin n, (1 / 16 : ℝ) * A51.bVar g * (Real.log (n : ℝ) / (n : ℝ)) ≤ A51.bInf i g)) ∧
    (∀ {k d : ℕ} (x : Fin d → ℝ) (ε : ℝ),
      1 ≤ k → 0 < ε → ε ≤ 1 →
      ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) *
        ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
          ε * (∑ j : Fin d, x j ^ 2) < |A52.achlioptasNormSq R x - ∑ j : Fin d, x j ^ 2|).card : ℝ) ≤
        2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)) ∧
    (∀ {N d k : ℕ} (x : Fin N → Fin d → ℝ) (ε : ℝ),
      1 ≤ N → 1 ≤ k → 0 < ε → ε ≤ 1 →
      16 * Real.log (N : ℝ) < (k : ℝ) * ε ^ 2 →
      ∃ R : Fin k → Fin d → Bool, ∀ i j : Fin N,
        (1 - ε) * (∑ r : Fin d, (x i r - x j r) ^ 2) ≤ A52.achlioptasNormSq R (fun r => x i r - x j r) ∧
        A52.achlioptasNormSq R (fun r => x i r - x j r) ≤ (1 + ε) * (∑ r : Fin d, (x i r - x j r) ^ 2)) := by
  classical
  have htal_kkl : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool), 1 ≤ n →
      let g : (Fin n → Bool) → ℝ := fun x => A51.sgnB (f x)
      (0 < A51.bVar g →
        ∃ δ : ℝ, (∀ i : Fin n, A51.bInf i g ≤ δ) ∧ (∃ i : Fin n, A51.bInf i g = δ) ∧
          (1 / 8 : ℝ) * A51.bVar g * Real.log (1 / δ) ≤ A51.bTotalInf g) ∧
      (∃ i : Fin n, (1 / 16 : ℝ) * A51.bVar g * (Real.log (n : ℝ) / (n : ℝ)) ≤ A51.bInf i g) := by
    intro n f hn g
    have hvar_nn : 0 ≤ A51.bVar g := A51.bExp_nonneg fun x => sq_nonneg _
    have hvar_le1 : A51.bVar g ≤ 1 := by
      have h1 : A51.bVar g = A51.bExp (fun x => g x ^ 2) - (A51.bExp g) ^ 2 := by
        unfold A51.bVar
        have heq : (fun x => (g x - A51.bExp g) ^ 2) =
            fun x => g x ^ 2 + (-2 * A51.bExp g) * g x + (A51.bExp g) ^ 2 := funext fun x => by ring
        rw [heq, A51.bExp_add, A51.bExp_add, A51.bExp_smul, A51.bExp_const]; ring
      rw [h1, show (fun x => g x ^ 2) = fun _ => 1 from funext fun x => A51.sgnB_sq (f x), A51.bExp_const]
      nlinarith [sq_nonneg (A51.bExp g)]
    obtain ⟨im, _, him_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun i => A51.bInf i g) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set δ := A51.bInf im g
    have htal : 0 < A51.bVar g → (1 / 8 : ℝ) * A51.bVar g * Real.log (1 / δ) ≤ A51.bTotalInf g := by
      intro hVpos
      set V := A51.bVar g; set I := A51.bTotalInf g
      have hI_ge_V : V ≤ I := A51.boolean_fourier_parseval_and_poincare.2.2.2.2.2.2.1 g
      have hI_pos : 0 < I := lt_of_lt_of_le hVpos hI_ge_V
      have hI_le : I ≤ (n : ℝ) * δ :=
        (Finset.sum_le_sum fun i _ => him_max i (Finset.mem_univ i)).trans_eq (by simp)
      have hδ_pos : 0 < δ := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        nlinarith
      have hcoord : ∀ i : Fin n,
          ∑ S : Finset (Fin n), (if i ∈ S then (1 / 3 : ℝ) ^ (S.card - 1) * A51.bHat g S ^ 2 else 0) ≤
            Real.sqrt (A51.bInf i g ^ 3) := fun i => by
        let Ai : Finset (Fin n → Bool) := Finset.univ.filter fun x => A51.bDeriv i g x ≠ 0
        let indAi : (Fin n → Bool) → ℝ := fun x => if x ∈ Ai then 1 else 0
        have habs_deriv : ∀ x : Fin n → Bool, |A51.bDeriv i g x| = indAi x := fun x => by
          have hd : A51.bDeriv i g x = (g (A51.setCoord i x false) - g (A51.setCoord i x true)) / 2 := rfl
          have hd_eval : ∀ b0 b1 : Bool,
              f (A51.setCoord i x false) = b0 → f (A51.setCoord i x true) = b1 →
              A51.bDeriv i g x = (A51.sgnB b0 - A51.sgnB b1) / 2 := fun b0 b1 h0 h1 => by
            rw [hd]; simp [g, h0, h1]
          cases hf0 : f (A51.setCoord i x false) <;> cases hf1 : f (A51.setCoord i x true)
          · have h0 : A51.bDeriv i g x = 0 := by rw [hd_eval false false hf0 hf1]; norm_num [A51.sgnB]
            simp [indAi, Ai, h0]
          · have h0 : A51.bDeriv i g x = 1 := by rw [hd_eval false true hf0 hf1]; norm_num [A51.sgnB]
            simp [indAi, Ai, h0]
          · have h0 : A51.bDeriv i g x = -1 := by rw [hd_eval true false hf0 hf1]; norm_num [A51.sgnB]
            simp [indAi, Ai, h0]
          · have h0 : A51.bDeriv i g x = 0 := by rw [hd_eval true true hf0 hf1]; norm_num [A51.sgnB]
            simp [indAi, Ai, h0]
        have hmu_eq : (Ai.card : ℝ) / (2 : ℝ) ^ n = A51.bInf i g := by
          unfold A51.bInf A51.bExp; rw [div_eq_inv_mul]; congr 1
          have : ∑ x : Fin n → Bool, A51.bDeriv i g x ^ 2 = ∑ x : Fin n → Bool, indAi x :=
            Finset.sum_congr rfl fun x _ => by
              rw [← sq_abs, habs_deriv x]; dsimp [indAi]; split_ifs <;> norm_num
          rw [this]; simp [indAi]
        have hstab_le : A51.noiseStab (1 / 3) (A51.bDeriv i g) ≤ A51.noiseStab (1 / 3) indAi := by
          unfold A51.noiseStab A51.bInner A51.bExp
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
          rw [A51.noise_stability_and_bonami_hypercontractivity.1 (1 / 3) (A51.bDeriv i g) x,
              A51.noise_stability_and_bonami_hypercontractivity.1 (1 / 3) indAi x,
              Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ => ?_
          have hk_nn := (A51.noise_stability_and_bonami_hypercontractivity.2.1 (1 / 3) x y
            (by norm_num) (by norm_num)).1
          calc A51.bDeriv i g x * (A51.noiseKernel (1 / 3) x y * A51.bDeriv i g y)
              = A51.noiseKernel (1 / 3) x y * (A51.bDeriv i g y * A51.bDeriv i g x) := by ring
            _ ≤ A51.noiseKernel (1 / 3) x y * (|A51.bDeriv i g y| * |A51.bDeriv i g x|) :=
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by rw [abs_mul])) hk_nn
            _ = indAi x * (A51.noiseKernel (1 / 3) x y * indAi y) := by rw [habs_deriv y, habs_deriv x]; ring
        have hsse : A51.noiseStab (1 / 3) indAi ≤ Real.sqrt (A51.bInf i g ^ 3) := by
          simpa [indAi, hmu_eq] using A51.noise_stability_and_bonami_hypercontractivity.2.2.2.2.2.2 Ai
        have hfour : A51.noiseStab (1 / 3) (A51.bDeriv i g) =
            ∑ S : Finset (Fin n), (if i ∈ S then (1 / 3 : ℝ) ^ (S.card - 1) * A51.bHat g S ^ 2 else 0) := by
          rw [A51.noise_stability_and_bonami_hypercontractivity.2.2.1 (1 / 3) (A51.bDeriv i g)]
          refine Finset.sum_bij_ne_zero (fun T _ _ => insert i T)
            (fun _ _ _ => Finset.mem_univ _)
            (fun T₁ _ h1 T₂ _ h2 heq => by
              have hi1 : i ∉ T₁ := fun hm => by rw [A51.bHat_bDeriv] at h1; simp [hm] at h1
              have hi2 : i ∉ T₂ := fun hm => by rw [A51.bHat_bDeriv] at h2; simp [hm] at h2
              calc T₁ = (insert i T₁).erase i := (Finset.erase_insert hi1).symm
                _ = (insert i T₂).erase i := congrArg (·.erase i) heq
                _ = T₂ := Finset.erase_insert hi2)
            (fun S _ hS => by
              have hiS : i ∈ S := by by_contra h; simp [h] at hS
              refine ⟨S.erase i, Finset.mem_univ _, ?_, Finset.insert_erase hiS⟩
              simp only [hiS, ite_true, ne_eq, mul_eq_zero] at hS
              have hhat : A51.bHat g S ≠ 0 := fun h0 => hS (Or.inr (by rw [h0]; norm_num))
              rw [A51.bHat_bDeriv]; simp [Finset.notMem_erase, Finset.insert_erase hiS, hhat])
            (fun T _ hT => by
              have hiT : i ∉ T := fun hm => by rw [A51.bHat_bDeriv] at hT; simp [hm] at hT
              rw [A51.bHat_bDeriv]; simp [hiT, Finset.card_insert_of_notMem hiT])
        rw [← hfour]; exact hstab_le.trans hsse
      have hsum_all : ∑ S : Finset (Fin n),
          (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * A51.bHat g S ^ 2 ≤ Real.sqrt δ * I := by
        have hl : ∑ i : Fin n, ∑ S : Finset (Fin n),
            (if i ∈ S then (1 / 3 : ℝ) ^ (S.card - 1) * A51.bHat g S ^ 2 else 0) =
            ∑ S : Finset (Fin n), (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * A51.bHat g S ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => by
            simp [Finset.sum_ite, Finset.filter_mem_eq_inter, mul_assoc]
        have hr : ∑ i : Fin n, Real.sqrt (A51.bInf i g ^ 3) ≤ Real.sqrt δ * I := by
          change ∑ i : Fin n, Real.sqrt (A51.bInf i g ^ 3) ≤ Real.sqrt δ * ∑ i : Fin n, A51.bInf i g
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          have hinf_nn : 0 ≤ A51.bInf i g := A51.bExp_nonneg fun _ => sq_nonneg _
          rw [show A51.bInf i g ^ 3 = A51.bInf i g * A51.bInf i g ^ 2 by ring,
              Real.sqrt_mul hinf_nn, Real.sqrt_sq hinf_nn]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (him_max i (Finset.mem_univ i))) hinf_nn
        rw [← hl]; exact (Finset.sum_le_sum fun i _ => hcoord i).trans hr
      have hV_eq : V = ∑ S : Finset (Fin n), if S = ∅ then 0 else A51.bHat g S ^ 2 := by
        have hp := A51.boolean_fourier_parseval_and_poincare.1 g g
        have hv : V = A51.bInner g g - (A51.bHat g ∅) ^ 2 := by
          unfold V A51.bVar A51.bInner
          have hmu : A51.bExp g = A51.bHat g ∅ := by unfold A51.bHat A51.bInner; simp [A51.walsh_empty]
          rw [← hmu]
          have : (fun x => (g x - A51.bExp g) ^ 2) =
              fun x => g x * g x + (-2 * A51.bExp g) * g x + (A51.bExp g) ^ 2 := funext fun x => by ring
          rw [this, A51.bExp_add, A51.bExp_add, A51.bExp_smul, A51.bExp_const]; ring
        rw [hv, hp, show ∑ S : Finset (Fin n), A51.bHat g S * A51.bHat g S =
          ∑ S : Finset (Fin n), A51.bHat g S ^ 2 from Finset.sum_congr rfl fun _ _ => (sq _).symm,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), add_sub_cancel_left,
          ← Finset.add_sum_erase _ (fun S => if S = ∅ then 0 else A51.bHat g S ^ 2) (Finset.mem_univ ∅)]
        simp only [ite_true, zero_add]
        exact Finset.sum_congr rfl fun S hS => by simp [Finset.ne_of_mem_erase hS]
      have hI_eq : I = ∑ S : Finset (Fin n), (S.card : ℝ) * A51.bHat g S ^ 2 :=
        A51.boolean_fourier_parseval_and_poincare.2.2.2.2.2.1 g
      set k := Nat.ceil (2 * I / V)
      have hk_ge2 : 2 ≤ k := by
        exact_mod_cast (show (2 : ℝ) ≤ 2 * I / V by rw [le_div_iff₀ hVpos]; linarith).trans (Nat.le_ceil _)
      have hk_ge : 2 * I / V ≤ (k : ℝ) := Nat.le_ceil _
      have hk_lt : (k : ℝ) - 1 < 2 * I / V := by
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * I / V)]
      have hhigh : ∑ S : Finset (Fin n), (if k < S.card then A51.bHat g S ^ 2 else 0) ≤ V / 2 := by
        have hmarkov : (k : ℝ) * ∑ S : Finset (Fin n), (if k < S.card then A51.bHat g S ^ 2 else 0) ≤ I := by
          rw [Finset.mul_sum, hI_eq]; refine Finset.sum_le_sum fun S _ => ?_
          split_ifs with hlt
          · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (sq_nonneg _)
          · rw [mul_zero]; positivity
        have h2I : 2 * I ≤ (k : ℝ) * V := by rwa [div_le_iff₀ hVpos] at hk_ge
        nlinarith [show (0 : ℝ) < k by exact_mod_cast (by omega : 0 < k)]
      have hlow : (1 / 3 : ℝ) ^ (k - 1) * (V / 2) ≤ Real.sqrt δ * I := by
        have hsplit : V - ∑ S : Finset (Fin n), (if k < S.card then A51.bHat g S ^ 2 else 0) ≤
            ∑ S : Finset (Fin n), (if S ≠ ∅ ∧ S.card ≤ k then A51.bHat g S ^ 2 else 0) := by
          rw [hV_eq, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun S _ => ?_
          by_cases hne0 : S = ∅
          · subst hne0; simp
          · by_cases hle : S.card ≤ k <;> simp [hne0, hle, not_lt.mpr, lt_of_not_ge]
        have hmul_low : (1 / 3 : ℝ) ^ (k - 1) *
            ∑ S : Finset (Fin n), (if S ≠ ∅ ∧ S.card ≤ k then A51.bHat g S ^ 2 else 0) ≤
            ∑ S : Finset (Fin n), (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) * A51.bHat g S ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S _ => ?_
          split_ifs with hcond
          · have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hcond.1)
            have hpow : (1 / 3 : ℝ) ^ (k - 1) ≤ (1 / 3 : ℝ) ^ (S.card - 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hstep : (1 / 3 : ℝ) ^ (k - 1) ≤ (S.card : ℝ) * (1 / 3 : ℝ) ^ (S.card - 1) :=
              hpow.trans (le_mul_of_one_le_left (by positivity) h1)
            exact mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
          · rw [mul_zero]; positivity
        nlinarith [hhigh, hsplit, hmul_low, hsum_all, show (0 : ℝ) < (1 / 3 : ℝ) ^ (k - 1) by positivity]
      have hlog := Real.log_le_log (by positivity) hlow
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_div (by positivity) (by norm_num),
          Real.log_mul (Real.sqrt_pos.mpr hδ_pos).ne' hI_pos.ne',
          Real.log_sqrt hδ_pos.le] at hlog
      have hlog_inv_δ : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      have hlog_IV : Real.log (I / V) ≤ I / V - 1 := Real.log_le_sub_one_of_pos (div_pos hI_pos hVpos)
      rw [Real.log_div hI_pos.ne' hVpos.ne'] at hlog_IV
      have hlog_3_2 : 2 * Real.log 3 + Real.log 2 ≤ 3 := by
        have h18 : (18 : ℝ) < Real.exp 3 := by
          have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          have : (18 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
          linarith
        have hlog18 : Real.log 18 < 3 := (Real.log_lt_log (by norm_num) h18).trans_eq (Real.log_exp 3)
        have : 2 * Real.log 3 + Real.log 2 = Real.log 18 := by
          rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
              Real.log_pow]; norm_num
        linarith
      have hIV_ge1 : 1 ≤ I / V := (one_le_div hVpos).mpr hI_ge_V
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
      rw [hk_cast] at hlog; rw [hlog_inv_δ]
      have hstep : -(Real.log δ) / 2 ≤ 2 * (I / V) * Real.log 3 + (I / V - 1) + Real.log 2 := by
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hmul_k : -((k : ℝ) - 1) * Real.log 3 ≥ -(2 * (I / V)) * Real.log 3 := by
          have hm := mul_le_mul_of_nonneg_right hk_lt.le hlog3_pos.le; linarith
        have hstep1 : -Real.log δ / 2 + Real.log I ≤ ((k : ℝ) - 1) * (-Real.log 3) + Real.log (V / 2) := by
          have hpow : ((k - 1 : ℕ) : ℝ) * Real.log (1 / 3) = ((k : ℝ) - 1) * (-Real.log 3) := by
            rw [hk_cast, one_div, Real.log_inv]
          linarith [hlog, hpow]
        have hlogV2 : Real.log (V / 2) = Real.log V - Real.log 2 := Real.log_div hVpos.ne' (by norm_num)
        linarith [hstep1, hmul_k, hlogV2, hlog_IV]
      have hstep2 : 2 * (I / V) * Real.log 3 + (I / V - 1) + Real.log 2 ≤ 4 * (I / V) := by
        nlinarith [hlog_3_2, hIV_ge1, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hdiv : -Real.log δ ≤ 8 * (I / V) := by linarith
      have := mul_le_mul_of_nonneg_left hdiv hVpos.le
      have hcancel : (I / V) * V = I := div_mul_cancel₀ I hVpos.ne'
      nlinarith [this, hcancel]
    refine ⟨fun hVpos => ⟨δ, fun i => him_max i (Finset.mem_univ i), ⟨im, rfl⟩, htal hVpos⟩, im, ?_⟩
    rcases eq_or_lt_of_le hvar_nn with hV0 | hVpos
    · rw [← hV0]; simp only [mul_zero, zero_mul]; exact A51.bExp_nonneg fun _ => sq_nonneg _
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      by_cases hbig : 1 / Real.sqrt (n : ℝ) ≤ δ
      · have hlogn : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
          rw [Real.log_sqrt hn_pos.le] at this; linarith
        have hrat : Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
          calc Real.log (n : ℝ) * Real.sqrt (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hlogn (Real.sqrt_nonneg _)
            _ = 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
            _ = 2 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
        have h1 : (1 / 16 : ℝ) * A51.bVar g * (Real.log (n : ℝ) / (n : ℝ)) ≤ (1 / 16 : ℝ) * 1 * (2 / Real.sqrt (n : ℝ)) :=
          mul_le_mul (by linarith [hvar_le1]) hrat (div_nonneg (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)) hn_pos.le) (by norm_num)
        have h2 : (1 / 16 : ℝ) * 1 * (2 / Real.sqrt (n : ℝ)) = (1 / 8 : ℝ) * (1 / Real.sqrt (n : ℝ)) := by ring
        linarith
      · push_neg at hbig
        have hI_ge_V : A51.bVar g ≤ A51.bTotalInf g := A51.boolean_fourier_parseval_and_poincare.2.2.2.2.2.2.1 g
        have hI_le : A51.bTotalInf g ≤ (n : ℝ) * δ :=
          (Finset.sum_le_sum fun i _ => him_max i (Finset.mem_univ i)).trans_eq (by simp)
        have hδ_pos : 0 < δ := by nlinarith
        have hlog_ge : Real.log (n : ℝ) / 2 ≤ Real.log (1 / δ) := by
          have hlt : Real.sqrt (n : ℝ) < 1 / δ := by
            rw [lt_div_iff₀ hδ_pos]
            have := mul_lt_mul_of_pos_right hbig (Real.sqrt_pos.mpr hn_pos)
            rw [one_div_mul_cancel (Real.sqrt_pos.mpr hn_pos).ne'] at this; linarith
          have hl := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hlt.le
          rwa [Real.log_sqrt hn_pos.le] at hl
        have hcomb : (1 / 16 : ℝ) * A51.bVar g * Real.log (n : ℝ) ≤ (n : ℝ) * δ := by
          nlinarith [htal hVpos, hlog_ge, hI_le, hVpos]
        rw [show (1 / 16 : ℝ) * A51.bVar g * (Real.log (n : ℝ) / (n : ℝ)) =
          ((1 / 16 : ℝ) * A51.bVar g * Real.log (n : ℝ)) / (n : ℝ) by ring, div_le_iff₀ hn_pos]
        linarith
  have htail : ∀ {k d : ℕ} (x : Fin d → ℝ) (ε : ℝ),
      1 ≤ k → 0 < ε → ε ≤ 1 →
      ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) *
        ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
          ε * (∑ j : Fin d, x j ^ 2) < |A52.achlioptasNormSq R x - ∑ j : Fin d, x j ^ 2|).card : ℝ) ≤
        2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
    intro k d x ε hk hε0 hε1
    set nx2 := ∑ j : Fin d, x j ^ 2
    have hnx2_nn : 0 ≤ nx2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hx0 : nx2 = 0
    · have hxj : ∀ j : Fin d, x j = 0 := fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (x r)).mp hx0 j (Finset.mem_univ j))
      have hempty : (Finset.univ.filter fun R : Fin k → Fin d → Bool =>
          ε * nx2 < |A52.achlioptasNormSq R x - nx2|) = ∅ := by
        ext R; simp [hx0, A52.achlioptasNormSq, hxj]
      rw [hempty]; simp; positivity
    have hnx2_pos : 0 < nx2 := lt_of_le_of_ne hnx2_nn (Ne.symm hx0)
    let y : Fin d → ℝ := fun j => x j / Real.sqrt nx2
    have hy_sq : ∑ j : Fin d, y j ^ 2 = 1 := by
      dsimp [y]; simp_rw [div_pow, Real.sq_sqrt hnx2_nn, ← Finset.sum_div]; exact div_self hnx2_pos.ne'
    have hscale : ∀ R : Fin k → Fin d → Bool,
        A52.achlioptasNormSq R x = nx2 * A52.achlioptasNormSq R y := fun R => by
      unfold A52.achlioptasNormSq; rw [mul_comm nx2, mul_assoc]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j : Fin d, A52.rSign (R i j) * x j =
          Real.sqrt nx2 * ∑ j : Fin d, A52.rSign (R i j) * y j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [y]; field_simp [(Real.sqrt_pos.mpr hnx2_pos).ne']
      rw [this, mul_pow, Real.sq_sqrt hnx2_nn]
    let Z : (Fin d → Bool) → ℝ := fun r => (∑ j : Fin d, A52.rSign (r j) * y j) ^ 2
    have hup : ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) *
        ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
          1 + ε < A52.achlioptasNormSq R y).card : ℝ) ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
      set s := ε / 4
      have hmarkov : Real.exp (s * (k : ℝ) * (1 + ε)) *
          ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
            1 + ε < A52.achlioptasNormSq R y).card : ℝ) ≤
          ∑ R : Fin k → Fin d → Bool, ∏ i : Fin k, Real.exp (s * Z (R i)) := by
        rw [show Real.exp (s * (k : ℝ) * (1 + ε)) *
            ((Finset.univ.filter fun R : Fin k → Fin d → Bool => 1 + ε < A52.achlioptasNormSq R y).card : ℝ) =
            ∑ _R ∈ Finset.univ.filter (fun R : Fin k → Fin d → Bool => 1 + ε < A52.achlioptasNormSq R y),
              Real.exp (s * (k : ℝ) * (1 + ε)) by simp [mul_comm]]
        calc _ ≤ ∑ R ∈ Finset.univ.filter (fun R => 1 + ε < A52.achlioptasNormSq R y),
              ∏ i : Fin k, Real.exp (s * Z (R i)) := Finset.sum_le_sum fun R hR => by
                have hgt := (Finset.mem_filter.mp hR).2
                rw [← Real.exp_sum, ← Finset.mul_sum]; apply Real.exp_le_exp.mpr
                have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
                have : (k : ℝ) * (1 + ε) < ∑ i : Fin k, Z (R i) := by
                  unfold A52.achlioptasNormSq at hgt
                  rwa [one_div_mul_eq_div, lt_div_iff₀ hk_pos, mul_comm] at hgt
                exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε0.le (by norm_num))
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun R => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have hmgf1 := rademacher_sq_mgf_upper y hy_sq (div_nonneg hε0.le (by norm_num)) (by dsimp only [s]; linarith)
      have hstep : Real.exp (s * (k : ℝ) * (1 + ε)) *
          (((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) *
            ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
              1 + ε < A52.achlioptasNormSq R y).card : ℝ)) ≤
          Real.exp ((k : ℝ) * (s + 2 * s ^ 2)) := by
        calc _ = ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * (Real.exp (s * (k : ℝ) * (1 + ε)) * _) := by ring
          _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * ∑ R, ∏ i, Real.exp (s * Z (R i)) :=
              mul_le_mul_of_nonneg_left hmarkov (by positivity)
          _ = (((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r, Real.exp (s * Z r)) ^ k := rademacher_prod_expect _
          _ ≤ (Real.exp (s + 2 * s ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) hmgf1 k
          _ = Real.exp ((k : ℝ) * (s + 2 * s ^ 2)) := (Real.exp_nat_mul _ k).symm
      have hdiv := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-(s * (k : ℝ) * (1 + ε)))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hdiv
      exact hdiv.trans (Real.exp_le_exp.mpr (by dsimp [s]; ring_nf; linarith))
    have hlo : ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) *
        ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
          A52.achlioptasNormSq R y < 1 - ε).card : ℝ) ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
      set s := ε / 3
      have hmgf1 : ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Real.exp (-s * Z r) ≤
          Real.exp (-s + 3 * s ^ 2 / 2) := by
        obtain ⟨hm1, hm2, hm3⟩ := A52.rademacher_row_moments y
        have h2 : ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Z r = 1 := by
          simpa [Z, hy_sq] using hm1
        have h4 : ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Z r ^ 2 ≤ 3 := by
          have hvar : ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, (Z r - 1) ^ 2 =
              2 * (1 - ∑ j : Fin d, y j ^ 4) := by simpa [Z, hy_sq] using hm3
          have hexp : ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, (Z r - 1) ^ 2 =
              ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Z r ^ 2 -
                2 * (((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Z r) + 1 := by
            have : ∀ r, (Z r - 1) ^ 2 = Z r ^ 2 - 2 * Z r + 1 := fun r => by ring
            simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [show ((2 : ℝ) ^ d) ≠ 0 by positivity]
          have hs4 : 0 ≤ ∑ j : Fin d, y j ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
          linarith
        calc ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Real.exp (-s * Z r)
            ≤ ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, (1 - s * Z r + (s * Z r) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => by
                simpa [neg_mul] using exp_neg_le_quad (mul_nonneg (by dsimp [s]; linarith : 0 ≤ s) (sq_nonneg _)))
                (by positivity)
          _ = 1 - s * (((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r, Z r) +
                (s ^ 2 / 2) * (((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r, Z r ^ 2) := by
              simp only [mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              field_simp [show ((2 : ℝ) ^ d) ≠ 0 by positivity]
          _ ≤ 1 - s + 3 * s ^ 2 / 2 := by rw [h2]; nlinarith [h4, show 0 ≤ s ^ 2 by positivity]
          _ ≤ Real.exp (-s + 3 * s ^ 2 / 2) := by linarith [Real.add_one_le_exp (-s + 3 * s ^ 2 / 2)]
      have hmarkov : Real.exp (-s * (k : ℝ) * (1 - ε)) *
          ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
            A52.achlioptasNormSq R y < 1 - ε).card : ℝ) ≤
          ∑ R : Fin k → Fin d → Bool, ∏ i : Fin k, Real.exp (-s * Z (R i)) := by
        rw [show Real.exp (-s * (k : ℝ) * (1 - ε)) *
            ((Finset.univ.filter fun R => A52.achlioptasNormSq R y < 1 - ε).card : ℝ) =
            ∑ _R ∈ Finset.univ.filter (fun R => A52.achlioptasNormSq R y < 1 - ε),
              Real.exp (-s * (k : ℝ) * (1 - ε)) by simp [mul_comm]]
        calc _ ≤ ∑ R ∈ Finset.univ.filter (fun R => A52.achlioptasNormSq R y < 1 - ε),
              ∏ i : Fin k, Real.exp (-s * Z (R i)) := Finset.sum_le_sum fun R hR => by
                have hlt := (Finset.mem_filter.mp hR).2
                rw [← Real.exp_sum, ← Finset.mul_sum]; apply Real.exp_le_exp.mpr
                have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
                have : ∑ i : Fin k, Z (R i) < (k : ℝ) * (1 - ε) := by
                  unfold A52.achlioptasNormSq at hlt
                  rwa [one_div_mul_eq_div, div_lt_iff₀ hk_pos, mul_comm] at hlt
                nlinarith [show 0 < s by dsimp [s]; linarith]
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun R => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have hstep : Real.exp (-s * (k : ℝ) * (1 - ε)) *
          (((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) *
            ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
              A52.achlioptasNormSq R y < 1 - ε).card : ℝ)) ≤
          Real.exp ((k : ℝ) * (-s + 3 * s ^ 2 / 2)) := by
        calc _ = ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * (Real.exp (-s * (k : ℝ) * (1 - ε)) * _) := by ring
          _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * ∑ R, ∏ i, Real.exp (-s * Z (R i)) :=
              mul_le_mul_of_nonneg_left hmarkov (by positivity)
          _ = (((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r, Real.exp (-s * Z r)) ^ k := rademacher_prod_expect _
          _ ≤ (Real.exp (-s + 3 * s ^ 2 / 2)) ^ k := pow_le_pow_left₀ (by positivity) hmgf1 k
          _ = Real.exp ((k : ℝ) * (-s + 3 * s ^ 2 / 2)) := (Real.exp_nat_mul _ k).symm
      have hdiv := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (s * (k : ℝ) * (1 - ε))).le
      rw [← mul_assoc, ← Real.exp_add, show s * (k : ℝ) * (1 - ε) + -s * (k : ℝ) * (1 - ε) = 0 by ring,
          Real.exp_zero, one_mul, ← Real.exp_add] at hdiv
      exact hdiv.trans (Real.exp_le_exp.mpr (by dsimp [s]; nlinarith [show 0 ≤ (k : ℝ) * ε ^ 2 by positivity]))
    have hsub : (Finset.univ.filter fun R : Fin k → Fin d → Bool =>
        ε * nx2 < |A52.achlioptasNormSq R x - nx2|) ⊆
        (Finset.univ.filter fun R => 1 + ε < A52.achlioptasNormSq R y) ∪
        (Finset.univ.filter fun R => A52.achlioptasNormSq R y < 1 - ε) := fun R hR => by
      have hgt := (Finset.mem_filter.mp hR).2
      rw [hscale R, show nx2 * A52.achlioptasNormSq R y - nx2 =
        nx2 * (A52.achlioptasNormSq R y - 1) by ring, abs_mul, abs_of_pos hnx2_pos] at hgt
      rcases lt_abs.mp (by nlinarith : ε < |A52.achlioptasNormSq R y - 1|) with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ R, by linarith⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ R, by linarith⟩)
    have hcard_le : ((Finset.univ.filter fun R : Fin k → Fin d → Bool =>
        ε * nx2 < |A52.achlioptasNormSq R x - nx2|).card : ℝ) ≤
        ((Finset.univ.filter fun R => 1 + ε < A52.achlioptasNormSq R y).card : ℝ) +
        ((Finset.univ.filter fun R => A52.achlioptasNormSq R y < 1 - ε).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := mul_le_mul_of_nonneg_left hcard_le (show (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ d) ^ k by positivity)
    rw [mul_add] at this; linarith
  refine ⟨htal_kkl, htail, ?_⟩
  · intro N d k x ε hN hk hε0 hε1 hlog
    let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2
    let bad : (Fin N × Fin N) → Finset (Fin k → Fin d → Bool) := fun p =>
      Finset.univ.filter fun R =>
        ε * (∑ r : Fin d, (x p.1 r - x p.2 r) ^ 2) <
          |A52.achlioptasNormSq R (fun r => x p.1 r - x p.2 r) - ∑ r : Fin d, (x p.1 r - x p.2 r) ^ 2|
    have hpair_card : 2 * pairs.card = N * (N - 1) := by
      have hdisj : Disjoint pairs (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
      have hsw : (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1).card = pairs.card :=
        Finset.card_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simpa [pairs] using hp)
          (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp_all)
          (fun q hq => ⟨(q.2, q.1), by simpa [pairs] using hq, rfl⟩)
      have hun : pairs ∪ (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1) =
          Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 := by
        ext p; simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_or_gt_iff_ne
      have hoff : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card + N = N * N := by
        have hdiag : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card = N := by
          rw [show (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2) =
              Finset.univ.image fun i : Fin N => (i, i) by ext p; simp [eq_comm],
              Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
              Finset.card_univ, Fintype.card_fin]
        have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin N × Fin N)))
          (p := fun p => p.1 = p.2)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at this; omega
      have hc := Finset.card_union_of_disjoint hdisj; rw [hun, hsw] at hc
      have : N * (N - 1) + N = N * N := by
        obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega); simp; ring
      omega
    have hbad_prob : ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * ((pairs.biUnion bad).card : ℝ) < 1 := by
      calc _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * ∑ p ∈ pairs, ((bad p).card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
        _ = ∑ p ∈ pairs, ((1 : ℝ) / ((2 : ℝ) ^ d) ^ k) * ((bad p).card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ pairs, 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) :=
            Finset.sum_le_sum fun p _ => htail (fun r => x p.1 r - x p.2 r) ε hk hε0 hε1
        _ = (2 * (pairs.card : ℝ)) * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by simp; ring
        _ ≤ (N : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
            have h1 : (2 * pairs.card : ℝ) ≤ (N : ℝ) ^ 2 := by
              have : 2 * pairs.card ≤ N * N := by rw [hpair_card]; exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
              have hc : ((2 * pairs.card : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at hc; linarith
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ < 1 := by
            have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
            rw [show (N : ℝ) ^ 2 = Real.exp (2 * Real.log (N : ℝ)) by
              rw [mul_comm, Real.exp_mul, Real.exp_log hN_pos]; norm_num, ← Real.exp_add]
            exact Real.exp_lt_one_iff.mpr (by linarith)
    have hlt_univ : (pairs.biUnion bad).card < (Finset.univ : Finset (Fin k → Fin d → Bool)).card := by
      have htot : ((Finset.univ : Finset (Fin k → Fin d → Bool)).card : ℝ) = ((2 : ℝ) ^ d) ^ k := by
        simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hreal : ((pairs.biUnion bad).card : ℝ) < ((2 : ℝ) ^ d) ^ k := by
        rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hbad_prob; linarith
      rw [← htot] at hreal; exact_mod_cast hreal
    obtain ⟨R, _, hRnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    refine ⟨R, fun i j => ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle := abs_le.mp (not_lt.mp (show ¬ ε * _ < _ from fun h =>
        hRnot (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ R, h⟩⟩)))
      exact ⟨by linarith, by linarith⟩
    · simp [A52.achlioptasNormSq]
    · have hle := abs_le.mp (not_lt.mp (show ¬ ε * _ < _ from fun h =>
        hRnot (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ R, h⟩⟩)))
      have heq1 : A52.achlioptasNormSq R (fun r => x i r - x j r) =
          A52.achlioptasNormSq R (fun r => x j r - x i r) := by
        unfold A52.achlioptasNormSq; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        have : ∑ r : Fin d, A52.rSign (R a r) * (x i r - x j r) =
            -(∑ r : Fin d, A52.rSign (R a r) * (x j r - x i r)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [this, neg_sq]
      rw [heq1, show ∑ r : Fin d, (x i r - x j r) ^ 2 = ∑ r : Fin d, (x j r - x i r) ^ 2 from
        Finset.sum_congr rfl fun r _ => by ring]
      exact ⟨by linarith, by linarith⟩

end KKLJL

/-! ### Section 5: Concrete Witnesses for All Four Sections -/

/-- **Theorem 5 (`kruskal_gromov_bss_kkl_jl_a58_witness`)**. -/
theorem kruskal_gromov_bss_kkl_jl_a58_witness :
    (2 * 3 + 2 = 3 + 3 + 2 ∧
      let C : Matrix (Fin 2) (Fin 3) (ZMod 2) := ![![1, 0, 1], ![0, 1, 1]];
      A57.HasKRank C 2) ∧
    (let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]];
      Rᵀ * R = 1 ∧ R.det = 1 ∧ (1 + R).det = 0 ∧
      A56.qNormSq (0, 1, 0, 0) = 1 ∧ A56.quatToMat (0, 1, 0, 0) = R ∧
      Real.log 2 < Real.log (1 + Real.sqrt 2)) ∧
    (∃ s : Fin 2 → ℝ, (∀ i, 0 ≤ s i) ∧
      ∀ x : Fin 2 → ℝ,
        (1 / 4 : ℝ) * (x ⬝ᵥ x) ≤ ∑ i : Fin 2, s i * (Pi.single i (1 : ℝ) ⬝ᵥ x) ^ 2 ∧
        ∑ i : Fin 2, s i * (Pi.single i (1 : ℝ) ⬝ᵥ x) ^ 2 ≤ (9 / 4 : ℝ) * (x ⬝ᵥ x)) ∧
    ((∃ i : Fin 3, (1 / 16 : ℝ) * A51.bVar (fun x => A51.sgnB (A51.maj3 x)) *
        (Real.log 3 / 3) ≤ A51.bInf i (fun x => A51.sgnB (A51.maj3 x))) ∧
      16 * Real.log 2 < (45 : ℝ) * (1 / 2 : ℝ) ^ 2) := by
  refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · dsimp only; intro S hS
    rw [Fintype.linearIndependent_iff]; intro c hc r
    let C : Matrix (Fin 2) (Fin 3) (ZMod 2) := ![![1, 0, 1], ![0, 1, 1]]
    have h0 : ∑ x : {j : Fin 3 // j ∈ S}, c x * C 0 x.val = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C] using congrFun hc 0
    have h1 : ∑ x : {j : Fin 3 // j ∈ S}, c x * C 1 x.val = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C] using congrFun hc 1
    have hpair : ∀ (a b : Fin 3) (_ : a ≠ b) (u v : ZMod 2),
        u * C 0 a + v * C 0 b = 0 → u * C 1 a + v * C 1 b = 0 → u = 0 ∧ v = 0 := by
      dsimp only [C]; decide
    have hsingle : ∀ (a : Fin 3) (u : ZMod 2), u * C 0 a = 0 → u * C 1 a = 0 → u = 0 := by
      dsimp only [C]; decide
    interval_cases hsc : S.card
    · exact (by simpa [Finset.card_eq_zero.mp hsc] using r.property : False).elim
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hsc
      have hr : r = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp r.property)
      rw [hr]
      have h0' : c ⟨a, Finset.mem_singleton_self a⟩ * C 0 a = 0 := by
        simpa [Finset.univ_unique] using h0
      have h1' : c ⟨a, Finset.mem_singleton_self a⟩ * C 1 a = 0 := by
        simpa [Finset.univ_unique] using h1
      exact hsingle a _ h0' h1'
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsc
      let f : Fin 3 → ZMod 2 := fun x => if hx : x ∈ ({a, b} : Finset (Fin 3)) then c ⟨x, hx⟩ else 0
      have hf0 : f a * C 0 a + f b * C 0 b = 0 := by
        have := (Finset.sum_coe_sort ({a, b} : Finset (Fin 3)) (fun x => f x * C 0 x)).symm
        rw [Finset.sum_pair hab] at this
        rw [← this]; convert h0 using 1; exact Finset.sum_congr rfl fun x _ => by simp [f, x.property]
      have hf1 : f a * C 1 a + f b * C 1 b = 0 := by
        have := (Finset.sum_coe_sort ({a, b} : Finset (Fin 3)) (fun x => f x * C 1 x)).symm
        rw [Finset.sum_pair hab] at this
        rw [← this]; convert h1 using 1; exact Finset.sum_congr rfl fun x _ => by simp [f, x.property]
      obtain ⟨ha0, hb0⟩ := hpair a b hab (f a) (f b) hf0 hf1
      rcases Finset.mem_insert.mp r.property with hr | hr
      · have hr' : r = ⟨a, Finset.mem_insert_self a _⟩ := Subtype.ext hr
        rw [hr']; simpa [f] using ha0
      · have hr' : r = ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ :=
          Subtype.ext (Finset.mem_singleton.mp hr)
        rw [hr']; simpa [f] using hb0
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, Matrix.one_apply]
  · rw [Matrix.det_fin_three]; simp
  · rw [Matrix.det_fin_three]; simp
  · norm_num [A56.qNormSq]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A56.quatToMat]
  · have hs : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact Real.log_lt_log (by norm_num) (by linarith)
  · obtain ⟨s, hs_nn, _, hs_spec⟩ := bss_twice_ramanujan_spectral_sparsifier.1
      (k := 8) (fun i : Fin 2 => Pi.single i (1 : ℝ)) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by ext a b; rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.one_apply]
          fin_cases a <;> fin_cases b <;> norm_num [Matrix.vecMulVec_apply, Pi.single_apply])
    exact ⟨s, hs_nn, fun x => by
      have h := hs_spec x
      simp only [dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.isValue, ↓reduceIte,
        one_mul, zero_mul, Fin.reduceEq, add_zero, zero_add] at h ⊢
      norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · simpa using (kkl_max_influence_and_jl_chernoff.1 A51.maj3 (by norm_num)).2
  · linarith [Real.log_two_lt_d9]

end TheoryLab.NNSubRiemannian.A58

